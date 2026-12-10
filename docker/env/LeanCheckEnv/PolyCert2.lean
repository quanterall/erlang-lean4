import LeanCheckEnv.PolyCert

/-!
# Reflective certificates that stay small (`PqcfCert.cert2`)

`PqcfCert.norm` expands the whole expression first and sorts once at the end; a power (a + b)^k expands to 2^k
unmerged terms, and the final insertion sort is quadratic, so identities with many powers of sums overflow the
kernel. `norm2` keeps every intermediate result sorted and merged:

- sums: `addF` merges two sorted term lists, combining equal monomials (linear time);
- products: Σ over the terms s of the first factor of (s × the second factor), each a sorted list (multiplying by
  one monomial keeps the order), merged with `addF`;
- powers: repeated products by the base, each one normalised (the small factor drives the product).

Only soundness is needed for a certificate (equal normal forms give equal values), and every step is sound whatever
the fuel: when `addF`'s fuel runs out it falls back to concatenation. The final `norm`'s sort and merge make the form
canonical; on an already sorted list the insertion sort is linear. Every function is structurally recursive.
-/

namespace PqcfCert

section
variable {R : Type*} [CommRing R]

/-- strictly before in the monomial order -/
def ltExp (a b : List ℕ) : Bool := leExp a b && !(a == b)

/-- the merge of two term lists, equal monomials combined; `f` is fuel (at least the total length) -/
def addF : ℕ → List Term → List Term → List Term
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a, [] => a
  | f + 1, s :: a, t :: b =>
    if s.2 = t.2 then (s.1 + t.1, s.2) :: addF f a b
    else if ltExp s.2 t.2 then s :: addF f a (t :: b)
    else t :: addF f (s :: a) b

theorem evalL_addF (ρ : ℕ → R) : ∀ (f : ℕ) (a b : List Term), evalL ρ (addF f a b) = evalL ρ a + evalL ρ b
  | 0, a, b => by simp [addF, evalL_append]
  | _ + 1, [], b => by simp [addF, evalL]
  | _ + 1, s :: a, [] => by simp [addF, evalL]
  | f + 1, s :: a, t :: b => by
      unfold addF
      split
      · next h =>
          simp only [evalL, List.map_cons, List.sum_cons] at *
          rw [← evalL, evalL_addF ρ f a b]
          simp only [evalL, evalT, h]
          push_cast
          ring
      · split
        · rw [evalL, List.map_cons, List.sum_cons, ← evalL, evalL_addF ρ f a (t :: b)]
          simp only [evalL, List.map_cons, List.sum_cons]
          ring
        · rw [evalL, List.map_cons, List.sum_cons, ← evalL, evalL_addF ρ f (s :: a) b]
          simp only [evalL, List.map_cons, List.sum_cons]
          ring

def add2 (a b : List Term) : List Term := addF (a.length + b.length) a b

theorem evalL_add2 (ρ : ℕ → R) (a b : List Term) : evalL ρ (add2 a b) = evalL ρ a + evalL ρ b :=
  evalL_addF ρ _ a b

/-- a product as a sum of shifted copies of the second factor -/
def mul2 : List Term → List Term → List Term
  | [], _ => []
  | s :: a, b => add2 (b.map (mulT s)) (mul2 a b)

theorem evalL_mul2 (ρ : ℕ → R) : ∀ a b : List Term, evalL ρ (mul2 a b) = evalL ρ a * evalL ρ b
  | [], b => by simp [mul2, evalL]
  | s :: a, b => by
      rw [mul2, evalL_add2, evalL_map_mulT, evalL_mul2 ρ a b]
      simp only [evalL, List.map_cons, List.sum_cons]
      ring

/-- powers, the base (usually the smaller list) on the left of each product: mul2 runs over its terms, merging
shifted copies of the running power -/
def pow2 (p : List Term) : ℕ → List Term
  | 0 => [(1, [])]
  | k + 1 => mul2 p (pow2 p k)

theorem evalL_pow2 (ρ : ℕ → R) (p : List Term) : ∀ k : ℕ, evalL ρ (pow2 p k) = evalL ρ p ^ k
  | 0 => by simp [pow2, evalL, evalT, evalMono]
  | k + 1 => by rw [pow2, evalL_mul2, evalL_pow2 ρ p k, pow_succ']

/-- the expansion with every intermediate result merged -/
def expand2 : E → List Term
  | .c n => [(n, [])]
  | .v i => [(1, varExp i)]
  | .add a b => add2 (expand2 a) (expand2 b)
  | .mul a b => mul2 (expand2 a) (expand2 b)
  | .pow a k => pow2 (expand2 a) k

theorem evalL_expand2 (ρ : ℕ → R) : ∀ e : E, evalL ρ (expand2 e) = eval ρ e
  | .c n => by simp [expand2, evalL, evalT, evalMono, eval]
  | .v i => by simp [expand2, evalL, evalT, evalMono_varExp, eval]
  | .add a b => by rw [expand2, evalL_add2, evalL_expand2 ρ a, evalL_expand2 ρ b, eval]
  | .mul a b => by rw [expand2, evalL_mul2, evalL_expand2 ρ a, evalL_expand2 ρ b, eval]
  | .pow a k => by rw [expand2, evalL_pow2, evalL_expand2 ρ a, eval]

/-- the canonical form, computed through `expand2` -/
def norm2 (e : E) : List Term := dropZero (merge (isort (expand2 e)))

theorem evalL_norm2 (ρ : ℕ → R) (e : E) : evalL ρ (norm2 e) = eval ρ e := by
  rw [norm2, evalL_dropZero, evalL_merge, evalL_perm ρ (isort_perm _), evalL_expand2]

/-- the certificate through `norm2`: equal canonical forms give equal values -/
theorem cert2 (a b : E) (h : norm2 a = norm2 b) (ρ : ℕ → R) : eval ρ a = eval ρ b := by
  rw [← evalL_norm2 ρ a, ← evalL_norm2 ρ b, h]

end

end PqcfCert

-- the small check again, through cert2
example (ρ : ℕ → ℚ) :
    PqcfCert.eval ρ (.pow (.add (.v 0) (.v 1)) 2) =
      PqcfCert.eval ρ (.add (.add (.pow (.v 0) 2) (.mul (.c 2) (.mul (.v 0) (.v 1)))) (.pow (.v 1) 2)) :=
  PqcfCert.cert2 _ _ (by decide +kernel) ρ
