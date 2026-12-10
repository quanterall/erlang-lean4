# erlang-lean4

Lean 4 for Erlang/OTP systems. The first part, and the one implemented here, is **lean-check**: proof checking as an
OTP service, a supervised pool of Lean REPL workers with Mathlib behind one function. A later part is in-process
verified kernels (small proven Lean functions called from the BEAM at microsecond latency); it is not implemented
yet.

## lean-check

Lean 4 proof checking for Erlang/OTP: a supervised pool of Lean REPL workers with Mathlib, behind one function.

```erlang
1> lean_check:check(<<"theorem sq (a b : ℚ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring"/utf8>>).
#{status => valid, reason => none, errors => [], elapsed_ms => 412,
  theorems => [#{name => <<"sq">>, axioms => [<<"propext">>, <<"Classical.choice">>, <<"Quot.sound">>]}]}
```

## Goals

- **Certified results for PQCF.** [PQCF](https://github.com/quanterall/pqcf) is a fast, unverified symbolic and
  numeric engine. For an exact result it writes a Lean statement a reader can check by eye and a proof Lean checks
  by machine (`pq_lean`: factorisations, gcds, solutions of linear systems). PQCF stays the solver; Lean is the judge.
- **Proof checking as an OTP service.** A supervised pool of Lean workers with Mathlib, bounded time per check,
  structured verdicts; in-node or from another node over Erlang distribution.
- **Formal proof in eAgent's reasoning** (next). eAgent, part of layer L3 of FVLLMP, will use lean-check as the
  proof checker of its reasoning: when a step of an argument can be stated formally, eAgent writes the Lean statement
  and a proof, lean-check checks it, and the verdict (accepted, or Lean's errors and the goals left open) goes back
  into the reasoning to accept the step or to revise it. The guarantee covers the formal statement, not its reading:
  statements that carry weight in a conclusion are shown for review.
- **Honest assurance.** A verdict states the axioms used and rests on a named trusted base; it says nothing about
  whether a statement says what its author meant.

The full guide, with the PQCF examples and their real output: [docs/guide.md](docs/guide.md).

## Example from PQCF

```erlang
%% PQCF factors x^4 - y^4 and asks lean-check to certify that the factors multiply back
{ok, E} = pq_symbolic:parse(<<"x^4 - y^4">>),
{ok, #{source := Lean, verdict := #{status := valid}}} = pq_lean:factor(E, #{checker => {node, 'lean_check@lc'}}).
```

```lean
theorem pqcf_factor (x y : ℚ) :
    (((x ^ 4) + ((-1) * (y ^ 4))) : ℚ) = (1 * ((1 * x) + ((-1) * y)) * ((1 * x) + (1 * y)) * ((1 * (x ^ 2)) + (1 * (y ^ 2)))) := by
  ring
```

## The verdict

`lean_check:check(Source, Opts)` checks Lean 4 source in a fresh child of the base environment (`import Mathlib`)
and returns a map:

| key | value |
| --- | --- |
| `status` | `valid`, `invalid`, `timeout` or `unavailable` |
| `reason` | `none`, or why not: `{forbidden, Construct}`, `errors`, `sorry`, `{missing_theorem, Name}`, `{axioms_not_approved, [{Theorem, Axiom}]}`, `no_theorem`, `timeout`, `no_worker`, `{worker_crashed, Why}` |
| `theorems` | each theorem checked, with the axioms it depends on (`#print axioms`) |
| `errors` | Lean's errors: `#{line, column, message}` |
| `elapsed_ms` | wall time |

`valid` means: the source passed the screen; Lean reported no error and no `sorry`; every theorem exists and depends
only on the approved axioms (by default Lean's standard `propext`, `Classical.choice`, `Quot.sound`).

Options: `theorems => [Name]` (default: every `theorem` and `lemma` in the source, with their namespaces),
`timeout => Ms` (default 120000), `axioms => [Name]` (the approved axioms), `native_decide => true` (default false:
it adds Lean's compiler to the trusted base, and the axiom it introduces then has to be approved too).

**What `valid` means and what it does not.** Lean checked that the proof proves the statement, from the approved
axioms, with Lean's kernel, Mathlib and this toolchain as the trusted base. It says nothing about whether the
statement says what its author meant: a wrong or weak statement can be proved correctly. Statements need to be read.

## Reflective certificates for large polynomial identities (PqcfCert)

Lean's `ring` tactic builds its proof step by step; on identities between polynomials with hundreds of terms it
does not finish in useful time (a 575-term identity ran for more than 30 minutes, as did `grind`). The base
environment therefore includes `PqcfCert` ([docker/env/LeanCheckEnv/PolyCert.lean](docker/env/LeanCheckEnv/PolyCert.lean)):
polynomial expressions `E` (integer constants, variables, sums, products, powers), their value `eval ρ e` in any
commutative ring, and a canonical form `norm e` (expanded, sorted, equal monomials merged, zeros dropped), with one
theorem proved once:

```lean
theorem PqcfCert.cert (a b : E) (h : norm a = norm b) (ρ : ℕ → R) : eval ρ a = eval ρ b
```

A certificate for a particular identity is then `PqcfCert.cert _ _ (by decide +kernel) ρ`: Lean's kernel computes
both canonical forms and compares them, with no new trust (no `native_decide`, no new axioms). The same 575-term
identity takes about a minute. Every function in PqcfCert is structurally recursive so that the kernel can evaluate
it; the library is compiled and its proofs checked when the image is built.

## Proving a statement, open goals, hints (0.2.0)

Additions requested by the eagent team (FVLLMP), for proofs written by a model in a reasoning loop:

- `lean_check:prove(Statement, Opts)`: a statement without its proof (`theorem t (n : ℕ) : Even (n * (n + 1))`);
  lean-check tries `rfl`, `decide`, `norm_num`, `simp`, `ring`, `omega`, `linarith`, `nlinarith`, `positivity`,
  `field_simp; ring`, `intros; linarith`, `intros; nlinarith` and `exact?` in order and returns the first proof
  (`proof`, `source`, `tried => [#{tactic, result, ms}]`). A search tactic's suggestion (`exact?`: "Try this: exact
  ...") is checked again on its own, so a valid verdict rests on an ordinary proof. Options: `tactics` (from an allowed
  set), `lemmas => [Term]` (hint terms such as `sq_nonneg (x - 3)`, passed to `nlinarith`, `linarith`, `simp`),
  `per_tactic_timeout` (20 s), `search_timeout` (90 s: `exact?` needs about 30 s on full Mathlib), `timeout`,
  `counterexample => true` (when nothing proves it, Mathlib's `plausible` looks for a counterexample:
  `counterexample => <<"n := 2">>`; the verdict stays invalid).
- In an invalid verdict, `goals`: per error and per `sorry`, the goal state at that point, as Lean prints it (at most
  8, each clipped to 2,000 characters); and `hints`: for notation outdated at the pinned versions (`∑ x in s`,
  `λ x,`, `begin ... end`, `nat.`, `assume`, `cases h with`, `{ tac }`), what to write instead.
- `lean_check:syntax_notes()`: a short note (under 1,500 characters) on the notation of the pinned versions, for a
  model's tool description; it is kept with the version pins.
- Per theorem: `status`, `errors`, and `statement`, its type as Lean elaborated it (coercions shown: `↑n`).
- Each check in its own namespace (`isolate`, default true): a theorem named `sq` no longer clashes with Mathlib's;
  names are reported without the prefix.
- `status/0`: checks, valid / invalid / timeout counts, mean and 95th-percentile time, worker restarts, the time since
  the base environment was loaded; one log line per check (status, reason, time, theorem names; not the source).
- An HTTP front (`lean_check_http`, OTP's httpd, off by default): `POST /check`, `POST /prove`, `GET /status`, JSON
  in and out, a bearer token from a file compared in constant time, limits on body size, clients and check time;
  requests cannot approve axioms or enable `native_decide`. Started by the application setting
  `{http, #{port => P, token_file => F}}` (also `bind_address`, `max_body`, `max_clients`, `max_timeout`).

## Definitions, bare propositions (0.3.0)

- `prove(Statement, #{context => Source})`: definitions the statement is about (`def`, `inductive`, `structure`,
  `instance`, helper lemmas), screened and checked together with it. With definitions in the context, tactics that
  unfold them (`simp [f]`, `unfold f at *; split_ifs at * <;> simp_all <;> ...`) and case on their inductive types
  (`intros; cases_type* T <;> decide`) are tried before the usual list.
- A bare proposition (`(6000 : ℚ) / 250 = 24`) is named `lc_prop` (`named` in the verdict) and proved as a theorem.
- The statement is elaborated once first (with `sorry`): one that Lean cannot read ends at once, `invalid`, reason
  `not_a_theorem`, with Lean's errors and hints, instead of after every tactic.
- Mathlib v4.36.0's `deriving Fintype` fails on enumerations (it works on structures): an invalid verdict with that
  error carries a hint (`instance : Fintype T := Fintype.ofList [..] (by intro x; cases x <;> simp)`), and the syntax
  notes say so.

## Certificates that stay small (0.4.0)

`PqcfCert.cert2` (in `docker/env/LeanCheckEnv/PolyCert2.lean`) is a second reflective normaliser for polynomial
identities. It keeps every intermediate result sorted and merged: sums merge sorted term lists, products are sums of
shifted copies, and powers are normalised step by step. Each step's soundness is proved once. The first normaliser
(`cert`) expands everything and sorts once at the end, so a power of a sum, (a + b)^k, produces 2^k unmerged terms. The
SO(32) trace identities (480 roots, sixth powers in 16 variables) exceeded the kernel's recursion with `cert`; with
`cert2` they take 33 s. Use: `PqcfCert.cert2 _ _ (by decide +kernel) ρ`.

0.4.1 multiplies powers with the base on the left (`pow2 p (k+1) = mul2 p (pow2 p k)`): each step merges a few
shifted copies of the running power instead of one copy per term of it. SO(32) now takes 26 s.

The limit is the length of a single normal form, because merging recurses once per term. A sixth power of a sum of
eight variables, 1716 monomials, overflows the kernel's recursion. Such identities have to be split by their
structure; for example, PQCF's zonal certificate proves one term for every degree and sums the terms by induction.

## Untrusted input

A submitted proof is untrusted: Lean can run code while it checks a file. Two lines of defence:

1. **The screen** (`lean_check_screen`): comments and string literals are removed, then the source is rejected if it
   contains a construct that runs or injects code (`#eval`, `#exit`, `#print`, `run_cmd`, `run_tac`, `run_elab`,
   `run_meta`, `elab`, `elab_rules`, `macro`, `macro_rules`, `syntax`, `declare_syntax_cat`, `initialize`,
   `builtin_initialize`, `unsafe`, `implemented_by`, `extern`, `opaque`), an `import` (a check sees only the base
   environment), `set_option` other than `maxHeartbeats` and `maxRecDepth`, or `native_decide` unless allowed.
   This is a deny-list: it narrows what a submission can do, it is not a sandbox.
2. **The container**: run lean-check with no network (`--network none`), a memory limit and a read-only root
   filesystem where possible. A worker that exceeds its time is killed (`kill -9` of the REPL) and restarted.

## Architecture

- `lean_check_worker`: one [Lean REPL](https://github.com/leanprover-community/repl) per worker, behind a port. It
  imports Mathlib once (seconds to minutes) and keeps that environment as the base; each check runs in a fresh child
  of it, so checks never see each other. It restarts after `max_checks` checks (the REPL keeps every environment).
- `lean_check_pool`: hands checks to free workers; callers queue when all are busy.
- `lean_check_sup`: restarts workers that die or time out.

Configuration (application environment): `workers` (default 1; each holds Mathlib in memory), `env_dir` (`/env`),
`repl` (`/repl/.lake/build/bin/repl`), `header` (`import LeanCheckEnv`: Mathlib and PqcfCert), `start_timeout`, `max_checks`.

## Versions (pinned)

| component | version |
| --- | --- |
| Erlang/OTP | 27 (`erlang:27-slim`, Debian 12, by digest) |
| Lean | v4.36.0 |
| Mathlib | tag v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 |
| Lean REPL | tag v4.36.0, commit 1b9fdf8ab81e52ba8651207c07e405129de2ffbe |

## Build and test

```sh
docker build -t lean-check docker          # Lean, the REPL and Mathlib's prebuilt cache: several GB, 10-30 minutes
sh tools/test.sh                           # the screen's tests and the Lean tests, inside the image
```

The Lean tests include the negative fixtures a proof-checking gate must reject (a parse error, `sorry`, a theorem
resting on a non-approved axiom, `implemented_by`, `#eval`, `import`, `native_decide`, a false statement, a missing
theorem) and a timeout with the worker's restart.

## Licence

Apache 2.0.
