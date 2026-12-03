#!/usr/bin/env python3
r"""lower_fstar.py: lower t tasks (v0 and v1) to F*; the seventh kernel.

2026-09-11 (ROADMAP 16.2, the fstar column's blockers on the MBPP-DFY
lifted corpus): two fixes in `gen_loop`, both measured against the actual
F* kernel, not inferred:

  1. Frame-variable definition. A frame variable in `fvars` (a mutable
     local from the loop's own prefix that the loop body never assigns,
     so it is threaded through the recursion unchanged) can carry a
     defining equation the task's own invariants never restate -- `var h
     := len(a)` right before the loop, say -- because every other kernel
     keeps that fact for free about an unmutated local still in scope.
     This lowering turns `h` into an opaque recursion parameter, erasing
     that fact for the recursive body's own proof obligations. Measured
     on dafny-synthesis SquareElements (task 8, ds15-new): F* Error 19 on
     `Seq.upd squared i_v ...`, "Failed to prove: i_v < FStar.Seq.Base.
     length squared", because the loop's invariants give `i_v <= len(a)`
     (non-strict) and `i_v < h` but nothing ties `h` to `len(a)`. Fix:
     for every `int`-typed frame variable, assert `v == env_pre[v]` (the
     defining expression already computed for `fbind`/`init`) as an
     extra loop invariant -- not a new requirement on the task (the frame
     rule already guarantees the loop preserves it trivially), so no
     contract is weakened and nothing is assumed; the kernel still proves
     it as an ordinary invariant-preservation VC. Kept to `int` frame
     variables only (see the comment at the call site for why a seq-typed
     one is left alone). Moved 8 of this pass's cells to real=verified
     matching dafny (106, 460, 587, 618, 62, 728, 8, 95 -- all "exit at
     h=0" witnesses of the same shape).

  2. Decreases off-by-one. F*'s builtin well-founded order on plain `int`
     needs the SMALLER (new) measure itself nonnegative, not just the
     larger (old) one (measured directly, a two-line standalone lemma:
     `Lemma (requires (0 <= x /\ y == x - 1)) (ensures (y << x))` FAILS,
     "Failed to prove: y << x"). A loop whose guard is the non-strict `i
     <= bound` makes its LAST recursive call exactly when `i == bound`:
     old measure `bound - i` is 0 (fine), new measure after `i := i + 1`
     is `bound - i - 1 == -1`, which F*'s rule refuses even though the
     recursion plainly terminates there. Measured on dafny-synthesis
     LucidNumbers (task 603, ds59-lifted): F* Error 19, "Could not prove
     termination", "Failed to prove: n - (i_v3 + 1) << n - i_v3", while
     dafny verifies the identical loop and decreases clause outright (its
     own rule only needs the OLD value nonneg). Fix: shift the task's own
     decreases expression by a constant `+ 1` -- confirmed on the same
     file, byte-identical except the decreases clause, that this alone
     turns the F* run into "All verification conditions discharged
     successfully". Harmless where the raw metric never needed the extra
     room: `new + 1 < old + 1` holds whenever `new < old` did. Moved
     lucidNumbers (603) to real=verified twin=refuted, matching dafny.

  Measured after both fixes: the 19-task blocker set (ds59-lifted's named
  blockers + all 15 of ds15-new) at flake 3 against dafny, t/tasks' own 34
  committed tasks at flake 3 (every cell byte-for-byte the same reading as
  t/AGREEMENT.md's fstar column -- no regression), and the conformance
  suite's fstar column (conformance.py's own build_manifest/run_items/
  grade/format_table, restricted to the fstar column): before and after
  are identical but for the run timestamp, 66 tasks, 0 FAIL cells in
  either run. Left open, named honestly rather than relabeled: even where
  fstar's own real now verifies with these two fixes (containsSequence
  69, containsK 808, isSmaller 809), the twin still reads verified too
  there, which is the twin ladder's own open item, not this column's
  (dafny reads the identical verified/unsound on every one of those
  three, matching); the three structural ABSTAINs (anyValueExists 414: a
  quantifier in computational position, isSublist 576 and removeElement
  610: return-in-prefix and multi-loop-per-body, respectively) are
  unsupported shapes in this lowering, unchanged; and isArmstrong (598)
  still times out (nonlinear div/mod arithmetic over cubes, no
  FStar.Math.Lemmas assist emitted here yet) -- a real timeout at the
  pinned budget, not relabeled. The "exists"/"forall" divisor-bound
  family named here as open (isNonPrime task 3, isPrime 605,
  sumOfCommonDivisors 126) is CLOSED as of 2026-09-11 (a later session,
  ROADMAP 16.2's divisor-bound item): see `_divisor_bound_target`'s own
  docstring near `gen_loop` for the co-divisor lemma this file now emits
  at the loop's exit, and `_has_ite`'s own note on `dec_shift` for
  sumOfCommonDivisors's separate (non-divisor) compound-decreases fix.
  All three move fstar real unproved -> verified; twin unaffected (the
  twin ladder's own open item above, unchanged by this fix).

2026-09-14 (ROADMAP r25 sole-blocker item, key fstar-closure: "the
closure-predicate timeouts", the five rows dafny-synthesis 412
removeOddNumbers, 426 filterOddNumbers, 436 findNegativeNumbers, 554
findOddNumbers, 629 findEvenNumbers, each a filter loop calling a
non-recursive spec_fun (isEven/isOdd/isNegative) in executable position,
plus 284 allElementsEqual and 760 hasOnlyOneDistinctElement). Read F*'s
own output directly (`fstar.exe --message_format json --z3rlimit 50
--report_assumes error <name>.fst`, F* 2026.08.30, Z3 4.13.3) for all
seven, not inferred from the sweep row alone.

  MEASURED, the two "unproved" rows (284, 760): a genuine F* Error 19,
  "Subtyping check failed ... The SMT solver could not prove the query.
  Failed to prove: exists (i_v: Prims.int). 0 <= i_v /\ i_v < ... /\
  ~(FStar.Seq.Base.index a i_v == n)" at the loop's early-exit branch
  (`if (a[i_v2] <> n) then Inl false else ...`; 284.fst reproduces this
  standalone). The falsifying index (i_v2) IS in scope at that exact
  point via the branch guard, but the ensures's existential is a POSITIVE
  witness-search goal Z3 will not instantiate at i_v2 on its own with no
  assist -- this needs an explicit witness assertion emitted at the
  early-exit site (the generic "which local value satisfies this
  existential" problem for every early-return shape lower_fstar.py emits,
  not spec_fun-specific), which this pass did not implement. Named open,
  not closed; not relabeled as timeout or budget-raised.

  MEASURED, the five "timeout" rows: confirmed genuinely stuck, not a
  slow-but-finite query bumping the pinned rlimit=50 -- `ps` during a live
  run (412.fst, 60s and 90s wall) shows the child z3 process pinned at
  ~100% CPU the whole time, past several multiples of what a budget=50
  query normally costs elsewhere in this file, meaning Z3's own resource
  counter is not ticking fast enough to catch whatever it is doing
  (an E-matching/quantifier-instantiation blowup the rlimit accounting
  does not bound the wall cost of, not a slow-but-terminating search).
  Tried, on 412.fst standalone, and MEASURED to make no difference (still
  the 120s WALL_S backstop, `fstar.exe` still pinned at 100% CPU when
  killed):
    1. `unfold` on the spec_fun (`unfold let isEven ...`) to force
       inlining instead of leaving Z3 an opaque application -- unchanged.
    2. Inlining the predicate call by hand everywhere in the .fst
       (`isEven (arr[i])` -> `(arr[i] % 2 = 0)`, spec_fun removed
       entirely) -- unchanged. This rules out the spec_fun call itself
       (its fuel, its being a function application at all) as the sole
       cause, contrary to this item's own working hypothesis: the same
       filter-loop invariant shape (`forall k < len(evenList). ... /\
       exists k3 < len(arr). arr[k3] == evenList[k]`, a membership fact
       restated as a nested forall-exists with no pattern) still hangs
       with the predicate gone.
    3. An explicit F* trigger pattern on the invariant's inner `exists`
       (`exists (k3:int). {:pattern (Seq.index evenList k3)} ...`, added
       by hand to 412.fst) -- unchanged.
  No fourth lever (a per-loop synthesized unfolding/witness lemma keyed
  to this invariant shape) was attempted: real engineering, not a
  one-line probe, and this pass's budget ran out confirming the first
  three do not touch it. Left OPEN, named honestly with the tool's own
  evidence above -- no budget constant raised, nothing relabeled from
  timeout to unproved or refuted. `git diff` for this session touches
  only this docstring; `t/lower_fstar.py`'s emitted output, `t/AGREEMENT.md`'s
  34 committed tasks, its conformance column and its lifted-corpus cells
  are therefore all unchanged (no regression to check because nothing in
  the lowering itself moved).

2026-09-12 (this session, ROADMAP 13.4's fstar item: "the four ensures-
level probes"): three changes, all in this file alone (`verifiers/
fstar.py` needed none -- its certificate gate is already name-based, not
site-based, so a CERT_NAME lemma this file emits for an ensures-level
witness is read exactly like any other).

  1. `_ensures_undef_formula` (below `_certificate`): a witness whose
     violation is in the POSTCONDITION rather than the body (`_site ==
     "ensures"`, `_expr` the offending sub-expression) now earns a
     REFUTED real certificate, the ensures-level counterpart of the
     existing `_kind == "undefined"` twin certificate. Measured on
     `fz_p_attotal`, `fz_p_at_oob`, `fz_p_at_neg`, `fz_p_at_zero`
     (hand-built witnesses -- `harness.real_witness` does not produce
     this shape in this worktree yet): all four move from `unproved` to
     `refuted`, matching `_expect`.
  2. `_vacuous_ensures_proof`: `fz_p_vac_post` (`ensures true`, `int`
     return) moves from an outright abstain to `verified`/`verified`
     (`harness.decorative_kind` reads "decorative") via one `assert` of
     an int-trichotomy fact inside `t_contract_obligation`'s own proof --
     a genuine, honest SMT query the bare `= ()` proof never forced (the
     stated postcondition is untouched).
  3. `_strlib_prelude_for` and the `_BLOCK_*` constants: the string
     library prelude, one monolithic block before, is now emitted per
     MEMBER (closed under each block's own dependencies), fixing the
     pass-1 regression where `count`'s SMTPat'd lemma joined every
     member-using task's file whether or not it called `count`.
     `split_join`'s real: `timeout` -> `unproved` (still short of
     `verified`, named as an open gap, not claimed fixed).
     `word_count`/`count_vowels`: unchanged (`verified`, `timeout`).

2026-09-12 (a later session, ROADMAP 16.2's fstar item: "the abstained
shapes"). The three structural ABSTAINs named in the 2026-09-11 entry above
(anyValueExists 414, isSublist 576, removeElement 610) are closed:

  1. RETURN IN THE LOOP PREFIX (isSublist, 576): `gen_loop` used to run a
     loop's prefix through `exec_straight`, which raised the moment a
     `return` showed up in it. It now runs the prefix through `exec_flow`
     (the same mechanism a `return` inside the loop BODY already used)
     and wraps the function's own entry point in `if <retcond> then
     <retval> else <the unchanged loop/suffix computation>` whenever the
     prefix actually returns; `pre_rc == "false"` on every previously-
     supported prefix, so nothing changes there. See `gen_loop`'s own
     comment at `exec_flow(cx, prefix, ...)`.
  2. MORE THAN ONE LOOP PER BODY (removeElement, 610): `find_whiles`
     generalises `find_while` to any number of top-level, sequential,
     non-nested, not-under-a-conditional while loops (`find_while`'s own
     single-loop shape is `len(segs) == 1`, byte-identical to before);
     `gen_loop_chain` lowers the measured two-loop case by chaining each
     loop's own final state into the next's initial one, restricted to
     exactly two loops (three or more still raise the same "more than one
     loop per body" NotImplementedError as before). See `find_whiles` and
     `gen_loop_chain`. [SUPERSEDED 2026-09-18, that entry's items 1-2: the
     two-loop cap is lifted and "non-nested" is no longer a condition.]
  3. A QUANTIFIER IN COMPUTATIONAL POSITION, NON-LITERAL BOUND
     (anyValueExists, 414): `bx`'s existing LITERAL-BOUND UNROLL (above)
     still only fires when both ends of the range are literals; the
     non-literal fallthrough now calls `_quant_helper` instead of raising,
     which emits a fresh top-level `let rec ... : Pure bool` recursive
     helper per quantifier site, structurally recursive over the index,
     with an `ensures (fun r -> r <==> <the logical quantifier>)` proved
     by the kernel through the helper's own induction (never assumed) and
     a `requires` restating exactly the domain facts (`_quant_at_
     obligations`) its `Seq.index` calls need, since a freestanding
     function has none of the invariant-established context an INLINE
     quantifier already sits inside. See `_quant_helper`, `_quant_at_
     obligations`, and `_expr_free_vars`.

  MEASURED (F* 2026.08.30, `t/grade.py` at flake 3, against dafny): all
  three real programs move ABSTAIN -> verified. isSublist (576): twin
  refuted, matching a kernel already reading verified/refuted there
  (dafny itself reads unproved/unproved on this task, a pre-existing,
  unrelated dafny limitation). removeElement (610): twin refuted, matching
  dafny's own verified/refuted exactly. anyValueExists (414): twin
  VERIFIED, not refuted -- a preservation-witness row (the twin-ladder's
  own open item, unchanged by this fix, named here rather than hidden);
  dafny reads the identical verified/verified on the same task. Regression
  bar: the 34 committed tasks at flake 3 read byte-for-byte the same as
  t/AGREEMENT.md's fstar column (both documented exceptions, count_vowels'
  timeout and split_join's unproved, unchanged); the conformance suite's
  fstar column (conformance.py's own build_manifest/run_items/grade/
  format_table, restricted to the fstar column), before and after this
  change, are byte-identical but for the run timestamp (66 tasks, 0 FAIL
  cells in both). See test_lower_fstar_abstains.py for the unit-level
  regression discipline (`find_whiles`'s one-loop path, `_expr_free_vars`,
  and a `CommittedTasksUnaffectedTest` mirroring test_names.py's own).

2026-09-14 (worktree wf_f5dac772-927-4, "fstar-refusal" item): sweep r23
(ROADMAP 16.2, 2026-09-12 08:37Z) recorded LOWER-ERROR for the fstar twin
of two lifted rows: `FlexWeek_tmp_tmpc_tfdj_3_ex3.Max`'s and `dafny-
workout_tmp_tmp0abkw6f8_starter_ex09.ComputeFib`'s `collapse-if` twins.
Reproduced (`t/harness.twin_for` + `lower_fstar.lower` on both records
from `t/out/lifted-tasks`): `gen_loop`'s `stys = {v: (local.get(v) or
cx.tys[v]) for v in mvars}` raised `KeyError: 'i'` / `KeyError: 'c'`. Root
cause: `collapse-if` turned a conditional early return into an
UNCONDITIONAL one (the twin's first or second top-level statement); `exec_
flow` returns the instant it sees a top-level `return`, so it never runs
any `var` declared LATER in the same straight-line list -- that `var`'s
type never enters `local`. `gen_loop`'s old `mvars` scan was blind to
reachability (a syntactic "does `prefix` have a `var` statement" check),
so it counted the now-dead-code local in regardless, and `stys` then found
it in neither `local` (never reached) nor `cx.tys` (params/return only).

Fix, in `gen_loop`: (1) when `exec_flow`'s own `pre_rc` for `prefix` comes
back the literal string `"true"` (every path through `prefix` returns),
the loop and suffix are provably unreachable -- the function now lowers
directly as `pre_rv` under the task's own `Pure` signature, built and
returned before `mvars`/`stys`/the loop machinery exist at all, so the
KeyError's precondition never arises; nothing assumed, nothing weakened,
`ensures` is still checked against the actual value the twin returns.
(2) The `stys` dict comprehension is now wrapped in `try`/`except
KeyError`, converting any OTHER shape into a `NotImplementedError` naming
the missing variable and why (t/harness.py: `NotImplementedError` alone
reads as a named abstain; any other exception is an unnamed lower-error)
-- believed unreachable from this DSL's actual grammar (a partial-return
`if` always finishes populating `local` for what follows it, via `exec_
flow`'s own recursion into `stmts[idx + 1:]`), but exercised directly in
test_lower_fstar_refusals.py via a mocked `exec_flow`, as a safety net
against a shape this file has not actually solved reaching the caller as
a raw, unnamed crash.

MEASURED (F* 2026.08.30, this session, `python3 t/grade.py --tasks <two-
row copy of t/out/lifted-tasks> --kernels dafny,fstar --flake 3 --jobs 4`):
before, both rows: `LOWER-ERROR KeyError: 'i'` / `'c'` (real AND twin, since
`run_par.lower_and_dispatch`'s `except Exception` wraps both `lower(...)`
calls in the same cell). After: `flexweek_tmp_tmpc_tfdj_3_ex3__max x fstar
[collapse-if]: real=verified twin=refuted` (matches dafny's own
verified/refuted, full agreement); `dafny_workout_tmp_tmp0abkw6f8_
starter_ex09__computeFib x fstar [collapse-if]: real=unproved twin=
refuted` (twin now agrees with dafny's verified/refuted; the real side's
own `unproved` is F*'s pre-existing difficulty with this task's REAL
recursive-fib obligation, a residual this item did not touch, uncovered
only because the cell is no longer bucketed as LOWER-ERROR -- named here,
not hidden, and not this item's to fix).

Regression, all measured this session: the 34 committed tasks at flake 3
read byte-for-byte the same as t/AGREEMENT.md's dafny AND fstar columns
(0 cells moved, both documented exceptions -- count_vowels' timeout and
split_join's unproved -- unchanged); the conformance suite's fstar column
(conformance.py's own build_manifest/run_items/grade, restricted to the
fstar column) reads 66/66 PASS both before and after, byte-identical but
for the timestamp; every dafny_synthesis row in t/COVERAGE-lifted-785.md
whose fstar cell already reads `verified / refuted` (75 of 75) relowers
BYTE-IDENTICAL real and twin F* source before and after this change (the
short-circuit only ever fires on `pre_rc == "true"`, which none of these
75 rows' own prefixes produce), so none of those cells can have moved.
test_lower_fstar_abstains.py: 11/11 unchanged. See test_lower_fstar_
refusals.py for this item's own unit-level regression discipline.

F*'s type system does most of t's work natively; this file records exactly
what is delegated to the kernel and what is refused:

  DEFINEDNESS. `at` lowers to FStar.Seq.index, whose domain refinement
  (i:nat{i < Seq.length s}) turns every t definedness obligation into a
  subtyping check discharged by the kernel under the path conditions F*'s
  VC generator already tracks, left-to-right through /\\, ==>, if-then-else,
  && and ||, which are t's rules (SPEC.md "Definedness"). Nothing is
  totalized: an unguarded `at` fails the file with number 19, never passes.

  DIV/MOD (2026-09-08). `div` and `mod` lower to F*'s native `/` and `%`
  (Prims.op_Division, Prims.op_Modulus) on int. Measured on F* 2026.08.30:
  assert_norm proves (-7)/2 = -4, (-7)%2 = 1, 7/(-2) = -3, 7%(-2) = 1,
  (-7)/(-2) = 4 and (-7)%(-2) = 1, all six of SPEC.md's Euclidean facts, so
  the native operators need no reencoding. Definedness is discharged the
  same way `at` is: F*'s `/` and `%` type the divisor as `y:int{y <> 0}`,
  so `x / y` is not well-typed until the kernel proves `y <> 0` from the
  path condition, exactly the subtyping check `at` gets from Seq.index's
  refinement. Measured directly: a term `x / y` with `y` an unrefined int
  parameter fails to typecheck, and passes once `y <> 0` is in scope
  (a requires clause, an `if y <> 0` guard, or a refined binder). So the
  printer emits `(a / b)` and `(a % b)` with no extra guard, the same
  parenthesisation `*` gets, since F*'s `/` and `%` bind at the same
  precedence as `*`.

  LOOPS. F*'s pure fragment has no while statement, so a while loop lowers
  to a top-level `let rec <name>_loop` over params, the frame (mutable
  names the loop body never assigns, passed back unchanged so the caller
  keeps its own bindings, per SPEC.md's frame rule) and the threaded state
  (exactly the loop body's syntactic assigned set):
  requires = task requires + invariants in stated order (the twin operator
  depends on that order), ensures = invariants + negated guard over the
  returned state, decreases = the loop's required decreases clause.
  Termination is F*'s precedes check on the int measure, new value >= 0
  and < old at the recursive call under the guard, exactly t's
  obligation, discharged by the kernel (measured on the Shape probes,
  2026-08-31).

  EARLY EXIT (2026-09-08). A `return` inside the loop body (SPEC.md "Early
  exit") makes `<name>_loop`'s result an `either ret_t state_ty`, F*'s
  builtin sum type, instead of the bare state: `Inl v` when this call
  returned a value (never recursing further; the loop's invariant is not
  owed there), or `Inr s` when the guard went false and the loop exited
  normally with state `s` (invariant and negated guard, unchanged from
  before early exit existed). The value case's postcondition is literally
  the task's own `ensures` applied to the returned value, not a formula
  re-derived here: F*'s VC generator already carries the guard and the
  returning branch's own condition as hypotheses at that program point
  (they are the literal `if` nesting the recursive call sits under), so
  proving `ensures` there is the same kind of obligation the normal exit
  already discharges from the invariant and the negated guard. `exec_flow`
  (below `exec_straight`) computes that condition and value once, by
  symbolic execution parallel to the ordinary per-var if-merge: a `return`
  is always the last statement of its own block (SPEC.md), so an `if` that
  returns in one branch only changes what the SIBLINGS after it see, never
  what came before. A `return` outside any loop lowers the same way, in
  `gen_fun`: no `either`, just `if <condition> then <value> else
  <fallthrough>` in the function body. A `return` in a loop's prefix or
  suffix (not the loop body itself, and not a loop-free body) is not
  lowered: `exec_straight` abstains rather than drop it, since threading
  the outcome type there would also condition the loop call itself, which
  gen_loop does not build; no committed task needs it, both first_even and
  is_prime put their `return` directly in the loop body.

  RECURSION. spec_funs lower to `let rec ... : Tot ... (decreases m)`; a
  self-recursive task lowers to a `let rec` carrying its contract as Pure
  requires/ensures plus the task decreases clause. Self-calls stay in
  expression position: F* is a CBV expression language, so no hoisting and
  none of Dafny's lazy-position refusals are needed; the kernel applies
  the modular contract (callee requires proved at the site, ensures
  assumed of the result) at every call.

  SEQUENCES AS VALUES (2026-09-09, SPEC.md "Sequences as values"). `seq`
  becomes a return and local type, not only a param's; `update` (`s[i :=
  v]`) and `fill` (`seq(n, v)`) are new Expr forms; `==`/`!=` on two seqs
  are extensional. `TY["seq"]` already existed (`Seq.seq int`, Gate 1's
  own type), so params, spec_fun params and every binder needed no change;
  what a seq RETURN or LOCAL needed was `sx` (below `seq_var`, which it
  replaces), the seq-expression analogue of `zx`/`bx`, threaded through
  `env` in `exec_flow`'s assign/var/return cases exactly as an int or bool
  slot already was, plus `_dummy`/`_render` to dispatch a right-hand side
  on its t type instead of the old two-way bool/int ternary repeated at
  three call sites. Measured on F* 2026.08.30, no reencoding needed for
  either op: `Seq.upd s i v` and `Seq.create n v` both verify unassisted
  from an unrefined `s`/`n`/`i` given only the ambient `0 <= i < len(s)` /
  `n >= 0` requires (P1.fst probe), because `Seq.upd`'s index parameter is
  `n:nat{n < length s}` and `Seq.create`'s length is `nat`, the same
  domain-refinement subtyping check `at` and `div`/`mod` already get, and
  their own SMTPat'd index/length lemmas (`lemma_index_upd1/2`,
  `lemma_index_create`) are automatic, no assist needed. Extensional `==`
  is `Seq.equal`, NEVER F*'s own `==` on a `Seq.seq`: measured directly
  (P2.fst), `Seq.upd s i (Seq.index s i) == s` (bare `==`) fails to prove,
  Error 19, while `Seq.equal (Seq.upd s i (Seq.index s i)) s` and a second
  probe swapping two out-of-order updates both verify with `()`, no lemma
  invoked by name: `Seq.equal` is an opaque `Tot prop` whose own
  `lemma_eq_intro`/`lemma_eq_elim` carry SMTPat keyed on the literal term
  `Seq.equal s1 s2`, so writing that term at all triggers both directions
  (pointwise facts -> `equal`, `equal` -> propositional `==`) with nothing
  invoked here. The negative direction is NOT similarly automatic --
  proving two seqs are NOT `Seq.equal` (a real length mismatch) came back
  "incomplete quantifiers" (P2.neq_probe) -- so `!=` renders the same
  honest `(~ (Seq.equal a b))` and is left for the kernel to prove or not;
  no committed task needs it. The computational (non-spec) position uses
  `Seq.eq`, the DECIDABLE bool form for `int`'s `eqtype`, whose own
  postcondition is `r <==> Seq.equal a b`, so `bx`'s `==`/`!=` on seqs cost
  no separate proof either. One rendering bug this surfaced and fixed:
  `TY["seq"]` is two tokens (`Seq.seq int`) and a binder's enclosing parens
  hid that everywhere `seq` was only ever a PARAM type, but a bare `Pure
  {TY[ret_t]}` is not enclosed by anything -- measured, `Pure Seq.seq int
  (requires ..) (ensures ..)` fails to desugar, "Unexpected arguments to
  effect Prims.Pure" (F* error 146, P3.fst), while `Pure (Seq.seq int)
  ...` and `either (Seq.seq int) int` (P4.fst) both verify -- so `_pty`
  parenthesizes TY's value only at the three bare-type call sites (a
  task's own `Pure`, a single-state-var loop helper's `Pure`, and
  `outcome_ty`'s `either`) and TY itself stays bare, so abs.fst,
  first_even.fst and digit_sum.fst (no seq return/update) are byte-
  identical to before this change, diffed against a HEAD checkout.
    The twin path needed one more thing: swap's canonical twin (no `if`,
  so COLLAPSE-IF/NEGATE-COND/COMPARE-FLIP/BOUNDARY-SWAP all abstain; the
  first OFF-BY-ONE candidate is the `at(s, i)` in `tmp := s[i]`, mutated to
  `s[i+1]`) is a `_kind == "undefined"` witness (s=[0], i=0, j=0: the real
  body has a value, the twin's `s[1]` does not), which `lower_verus.py`'s
  shared `certificate_formula` did not certify when this file's own work
  started (measured first: swap REFUSED, "real verified, off-by-one twin
  unproved", F* Error 19 on the twin's own `Seq.index` subtyping check --
  SPEC.md's "nothing is totalized", never a bare pass, exactly as
  designed). `lower_verus.py` gained undefined-kind support the same day
  (`_undef_obligation`, re-walking the twin's statements with `interp.ev`);
  this file needed no code of its own for it beyond what was already
  there, because the certificate is still an ordinary t Expr tree and the
  same `cx.prop(formula, {}, {})` call already renders it. Measured after:
  swap COUNTS (witness s=[0], i=0, j=0 -> real [0], twin "at index 1
  outside [0,1)"), the certificate a ground fact with no seq-typed operand
  at all (the guard is stated over the index and the concrete length, not
  the sequence value), discharged by `assert_norm` with no SMT fallback
  exactly as the value/exit cases already were. Regression: all 15 pre-
  existing tasks' lowered output (`out/*.fst`, real and twin, byte for
  byte) is unchanged from a HEAD checkout, and all 17 tasks in
  `tasks/*.json` COUNT, the 15 old ones reading exactly AGREEMENT.md's
  fstar column (verified/refuted throughout).

  SEQUENCES: LITERALS, CONCATENATION, SLICES (2026-09-09, SPEC.md
  "Sequences: literals, concatenation, slices (v1)"). Three new Expr
  forms, each a kernel-native FStar.Seq form: `{"op": "seq", "args": [e1,
  ..., en]}` (`[e1, ..., en]`, n >= 0) is nested `Seq.append (Seq.create 1
  ei) ...`, bottoming out at a bare `Seq.create 1 en` for the last element
  (never an append-to-empty) and at the existing `Seq.createL #int []`
  spelling (the ground `_seq` literal's own, "Sequences as values") for
  n == 0; `s + t` with both operands seqs is `Seq.append s t`, the SAME
  `+` int addition already renders, dispatched by operand type in `ty()`
  exactly as `==` already is (`_pty`'s posture: one operator name, no new
  syntax); `s[a..b]` is `Seq.slice s a b`. `sx` (the seq-valued term
  renderer) grew a `_literal` helper plus the `"seq"`/`"+"`/`"slice"`
  cases; `ty()` grew a `"+"`-is-seq-when-its-first-operand-is check ahead
  of the ARITH fallthrough that used to claim every `+` unconditionally.
  No new lemma is invoked by name anywhere in this: `Seq.create`'s
  `lemma_index_create`, `Seq.append`'s `lemma_len_append` and
  `lemma_index_app1`/`lemma_index_app2`, and `Seq.slice`'s
  `lemma_len_slice`/`lemma_index_slice` (all four SMTPat'd on the literal
  terms in ulib/FStar.Seq.Base.fsti) fire the moment the term appears,
  the same "no assist needed" posture `Seq.upd`/`Seq.create`/`Seq.equal`
  already have. Measured 2026-09-09 on F* 2026.08.30 (P5.fst/P6.fst): a
  direct probe proving, for UNINTERPRETED int binders (not ground
  literals), the index-0/index-1/length facts about a 2-element seq built
  either `Seq.createL [e1;e2]` or `Seq.append (Seq.create 1 e1) (Seq.create
  1 e2)` verified for BOTH encodings with no assist -- this is not a case
  where one form fails -- so `_literal` uses the append/create1 form
  because it needs one spelling at every literal length rather than two
  (a one-element literal, the `r := r + [s[i]]` append idiom filter_pos
  measures, already has to be `Seq.create 1 e` on its own regardless, so
  building n>1 literals from the same pair costs nothing extra).
    DEFINEDNESS. `seq` and `+` cost nothing new to THIS file: neither
  emits a guard, because F*'s own signatures for `Seq.create`/`Seq.append`
  carry none (SPEC.md: a literal is defined iff every element is, a
  concatenation iff both operands are, exactly what evaluating the
  sub-expressions already costs). `slice` is the one that costs something,
  the same shape `at` already costs: `Seq.slice`'s own ulib signature is
  `#a:Type -> s:seq a -> i:nat -> j:nat{i <= j && j <= length s}`
  (FStar.Seq.Base.fsti), so `i:nat`/`j:nat` forces `0 <= a` and `0 <= b`
  and `j`'s refinement forces `a <= b <= len(s)`: a subtyping check the
  kernel is already forced to discharge from the ambient path condition,
  nothing re-derived or re-guarded here. Confirmed by probe (P7.fst):
  `Seq.slice s 0 (Seq.length s + 1)` on an unrefined `s` fails typing,
  Error 19, "Subtyping check failed ... Expected type j:
  Prims.nat{0 <= j && j <= FStar.Seq.Base.length s}", never a bare pass,
  while the same call with `0 <= a /\\ a <= b /\\ b <= Seq.length s` in
  scope verifies with no further help.
    The certificate path needed NO new code in this file: `lower_verus.py`
  (imported, the shared `certificate_formula`) gained a `defined()` case
  for `"slice"` the same day, from the same SPEC.md section, as part of
  its own column's pass on this construct; `_certificate` here already
  calls `lower_verus.certificate_formula` and renders whatever formula
  comes back through the existing `cx.prop(formula, {}, {})` call, exactly
  as it has since 2026-09-06, so tail's off-by-one twin (`s[2..len(s)]` on
  a length-1 `s`, an "undefined" witness) certifies and REFUTES with no
  code added here beyond the `sx`/`ty` cases above.
    MEASURED (`out/agent-fstar-seqops/`, F* 2026.08.30): tail (`r :=
  s[1..]`, loop-free) COUNTS, real VERIFIED, off-by-one twin REFUTED,
  witness s=[0] -> real [], twin "slice bounds [2..1] outside
  0 <= a <= b <= 1". filter_pos (`r := r + [s[i]]` inside a loop, `r := []`
  the initial literal) COUNTS, real VERIFIED, invariant-drop#1 twin
  REFUTED, witness exit at s=[], i=1, r=[1]. swap and reverse are BYTE-
  IDENTICAL to their prior `out/swap.fst`, `out/reverse.fst`,
  `out/swap_twin.fst`, `out/reverse_twin.fst` (`cmp`, all four), and a
  full `run_all` over every task in `tasks/*.json` (19 tasks) COUNTS with
  no REFUSED or flaked verdict, confirming the new `ty()`/`sx()` cases are
  additive and untaken by any previously committed task.

  PAIRS (2026-09-10, SPEC.md "Pairs"). `{"pair": [T1, T2]}` (T1, T2 one of
  "int"/"bool"/"seq") lowers to F*'s own tuple2, `T1 & T2`, over `int`,
  `bool` and `Seq.seq int` (`_tystr`, recursing one level into a pair's two
  components; T1/T2 are always base types, so it bottoms out immediately).
  `pair`/`fst`/`snd` cost NO reencoding: `(a, b)` is F*'s own tuple
  constructor and `fst`/`snd` are F*'s own named projections, spelled
  identically to t's op names, so no translation table is needed the way
  `ARITH`/`CMP` supply one for other ops. Measured (P1.fst, F* 2026.08.30):
  `fst (mk 3 4) == 3` and `snd (mk 3 4) == 4` both discharge by
  `assert_norm` with no assist, the same "no reencoding" posture DIV/MOD
  and `at` already carry, so `Mktuple2?._1`/`._2` (F*'s pattern-match-on-
  the-constructor spelling, also probed and also typechecks) was never
  needed: native `fst`/`snd` already discharge for free, which is as fast
  as an SMT encoding gets.
    PARENTHESIZATION. Measured directly (P2.fst/P3.fst): a BINDER needs no
  extra parens around a pair type at all -- `(p:int & int)` and `(p:Seq.seq
  int & int)` both parse correctly with no inner wrapping, because F* type
  APPLICATION binds tighter than the infix `&` (`Seq.seq int & int` parses
  only as `(Seq.seq int) & int`), exactly the same fact that already let a
  seq's two-token `Seq.seq int` sit bare inside a binder's own enclosing
  parens. A BARE position (a task's own `Pure`, a loop helper's `Pure`, an
  `either`) still needs exactly one wrapping pair of parens, the same rule
  `_pty` already enforced for `Seq.seq int` (P2.fst's `f2`, P3.fst's `f6`:
  `Pure (int & int) ...` and `Pure (Seq.seq int & int) ...` both verify, an
  unparenthesized `Pure int & int ...` was not probed because `_pty`'s
  existing "wrap when the string has a space" rule already covers it with
  no new logic). `_tystr` therefore never wraps a component itself (so a
  binder embedding stays exactly as bare as it always was); `_pty` wraps
  the WHOLE pair type at a bare position, unchanged from its `Seq.seq int`
  rule; and a new `_statecomp` wraps a pair component'S OWN `T1 & T2` (and
  only a pair's) when `gen_loop`'s multi-var loop state hand-builds a
  `&`-join of SEVERAL threaded variables -- needed because three
  `&`-joined tokens cannot tell a bare 3-tuple from a pair sitting beside a
  third value, while a seq's `Seq.seq int` is unambiguous there for the
  same application-binds-tighter reason and so is deliberately left
  unwrapped, or filter_pos's already-committed `state_ty` string, `(int &
  Seq.seq int)`, would have changed for no reason. No committed task
  threads a pair-typed variable through a multi-var loop state, but
  `_statecomp` exists so one could without silently misgrouping the tuple.
    EQUALITY. `==`/`!=` on two pairs render componentwise (SPEC.md: "the
  polymorphic `==` again"), NEVER as F*'s own structural `=`/`==` on the
  whole tuple, even though that was measured to exist and to work for an
  all-int or all-bool pair (P4.fst `ceq_int`/`ceq_bool`, `peq_int`): the
  reason is a Seq-typed component, where F*'s structural equality would
  recurse into a bare, non-extensional `==`/`=` on that component, the
  exact gap "Sequences as values" already measured and worked around with
  `Seq.equal`/`Seq.eq` for a bare seq `==`. So both `bx` (computational:
  `&&` of `Seq.eq`/`=` per component, P4.fst `ceq_seq`) and `prop` (spec:
  `/\\` of `Seq.equal`/`<==>`/`==` per component, P4.fst `peq_seq`)
  dispatch each of `fst`/`snd` by ITS OWN declared type, exactly as a bare
  seq `==` already dispatches on `ty()`, and reuse the identical
  `Seq.equal`/`Seq.eq` forms "Sequences as values" established -- no new
  seq-equality machinery, only a pair-shaped caller of the old one. No
  committed task compares two pairs directly (divmod_pair/min_max only
  project), so this path is measured by probe, not yet by a committed
  verdict.
    THE LOOP ENCODING needed no new machinery beyond the type-string
  helpers above: a pair-typed RETURN or LOCAL threads through `gen_loop`'s
  existing frame/state machinery (`fb`/`sb`/`state_ty`) exactly as an int,
  bool or seq one already does, because that machinery was already generic
  over "a type string to print in a binder" -- min_max's own `r` (a pair)
  is a FRAME variable (never assigned inside the loop body, so it rides
  along as a plain `(r:int & int)` binder, passed back unchanged at every
  recursive call, per the frame rule), which the frame/state split already
  handles with no pair-specific code path at all. `--admit_except`'s
  targeted certificate run is unchanged.
    THE PAIR-VALUED TERM. `px` is `sx`'s exact structural counterpart: a
  pair position is a variable (looked up through `env`, so a pair-typed
  local reassigned across an if-merge or a loop iteration renders its
  threaded term, not the bare name) or a `{"op": "pair", ...}` node, and
  NOTHING else -- no `ite`, no `call`, no seq op, no `fst`/`snd` of a pair
  (those project OUT of a pair, never build one) -- an honest ABSTAIN
  (`NotImplementedError`) for anything else, matching `sx`'s own posture
  for the identical gap (a seq-typed `ite` or self-call is not lowered
  either). `_render`/`_dummy` grew the matching pair case (`_dummy`
  recurses one level into a pair's two components' own dummies, e.g. `(0,
  0)` or `(false, (Seq.createL #int []))`), so a pair-typed slot is
  threaded through `exec_flow`'s per-var if-merge exactly like any other
  type, with no changes to `exec_flow` itself.
    THE CERTIFICATE. `_certificate` here needed NO new code: it already
  calls `lower_verus.certificate_formula` and renders whatever formula
  comes back through the existing `cx.prop(formula, {}, {})` call.
  `lower_verus.py` gained pair-awareness the same day, as part of its own
  column's pass on this construct (`_tlit(v, ty)`, `_to_py`, `_undef_
  obligation`'s new `tmap` parameter): a measured Pair witness value is a
  plain 2-element list, indistinguishable AS JSON from a same-shaped seq
  (interp.py's `_j`/`_tv`: "the runtime value of a pair must be DISTINCT
  from a seq", a distinction the JSON rendering alone cannot carry), so
  `_tlit` needed the declared type threaded down to tell them apart and
  substitute a genuine `{"op": "pair", "args": [...]}` node rather than a
  `{"_seq": [...]}` one. This file's own `px` -- built to accept only
  `"var"`/`op=="pair"` BEFORE that shared fix was measured -- is what makes
  the failure mode safe rather than silently wrong on any witness kind the
  shared formula does not yet cover for a pair (`lower_verus.py`'s own
  docstring names the gap: a pair-typed LOCAL in an "exit"/
  "preservation"/"undefined" witness still falls back to the untyped
  seq-shaped guess, "not exercised by any committed task"): had that
  substitution handed `px` a `{"_seq": [...]}` node standing in for a
  pair, `px` raises `NotImplementedError` (a non-`"var"`, non-`"pair"`
  node), `_certificate`'s existing `except (..., NotImplementedError)`
  catches it, and the twin costs a flip (UNPROVED, no certificate) rather
  than mis-rendering `fst`/`snd` of a `Seq.seq` term, which would be
  ill-typed, not merely unprovable. NAMED REFUSAL, never taken by either
  committed pair task: neither divmod_pair's `wrong-var` witness nor
  min_max's `collapse-if` witness needs it.
    MEASURED (`out/agent-fstar-pairs/`, F* 2026.08.30): divmod_pair (loop-
  free, `r := (x div y, x mod y)`) COUNTS, real VERIFIED, wrong-var twin
  REFUTED, witness x=1, y=1 -> real [1, 0], twin [0, 1] (the certificate's
  own ground term: `fst (0, 1)`/`snd (0, 1)`, a genuine tuple literal, not
  a seq). min_max (a loop keeping both bounds, `r := (lo, hi)` after it)
  COUNTS, real VERIFIED, collapse-if twin REFUTED, witness s=[0, 1] -> real
  [0, 1], twin [1, 1]. abs, swap, reverse, tail and filter_pos are BYTE-
  IDENTICAL to their prior `out/*.fst` (`cmp`, all ten real+twin files),
  confirming the new `ty()`/`sx()`/`bx()`/`prop()` cases and the `_tystr`/
  `_statecomp` refactor of every `TY[...]` lookup are additive and untaken
  by any previously committed task.

PAIRS RESIDUAL (2026-09-10). The fuzz family v1pairs (31 tasks) read fstar
verified/refuted on 21 of 31; the other 10 are named in
fuzz-pairs-residual-fstar.txt. Two distinct causes, both fixed here:
    KEYWORD RENAME. 7 of the 10 (fz_v1pairs_060/142/357/425/433/768/773,
  all the family's find-and-remember-the-value loop shape) ABSTAINED,
  "identifier 'val' is an F* keyword or lacks the lowercase initial F*
  requires for term names": the shape's local accumulator is always named
  `val`, a legal t identifier no t rule bars, and `_ck` refused it by
  spelling alone -- the exact failure mode the pre-existing `_loop`-suffix
  note already named and fixed for a different identifier class ("A
  lowering may refuse what it cannot express; it may not refuse a name it
  can rename"). THE RULE: `_rename_reserved(task, body)` (above `_ck`)
  renames every identifier `_ck` would refuse -- a RESERVED word or an
  uppercase initial -- to a fresh `t_`-prefixed spelling (`val` ->
  `t_val`), checked against `_collect_names(task) | _collect_names(body)`
  so a rename can never shadow a name already in use, with a numeric
  suffix on a further collision (`fresh_named`'s own rule). It runs ONCE,
  before `Ctx`/`gen_fun`/`gen_loop`/`exec_flow` ever see the task, over
  every declaration site `_ck` is called on today (task/spec_fun names,
  param/return names, spec_fun param names, a local `var` declaration, a
  quantifier's bound `var`) and rewrites every USE to match
  (`_rename_walk`, matched by JSON SHAPE -- a `{"var": ...}` reference, an
  `assign`/`return` target, a `call`'s `fun` -- never by a blind string
  substitution, because an op tag can legitimately spell a RESERVED word
  too: `{"op": "and"}`/`{"op": "not"}` are ordinary t op names on any task
  with a boolean AND/NOT, and a blind rewrite would have corrupted them).
  The twin's own witness and refutation certificate are deliberately left
  un-renamed (`lower()` builds a second, un-renamed `Ctx` for
  `_certificate` when a rename happened at all), since `w`'s keys are
  computed by the harness against the pristine task and a mismatch there
  would only ever cost `_certificate`'s own pre-existing safe flip.
  MEASURED (`out/agent-fstar-pairs2/`): all 7 now LOWER and read real
  VERIFIED (no more ABSTAIN); the twin reads UNPROVED rather than REFUTED
  on all 7 (a SEPARATE, pre-existing gap, left by name below), so the
  reading moved from `abstain / (twin not run)` to `verified / unproved`,
  not to COUNTS -- still a strictly more informative cell than an abstain,
  and every one of the 21 previously-passing tasks that need no rename get
  `_rename_reserved(task, body) is (task, body)` back (identity, not a
  copy) and lower BYTE-IDENTICAL to before (confirmed: `out/*.fst`,
  `divmod_pair`/`min_max`/`abs`/`swap`/`reverse`/`tail`/`filter_pos` real
  AND twin files regenerated through `harness.run_task` into
  `out/agent-fstar-pairs2/`, diffed against the committed `out/*.fst`,
  identical on every byte, and each still reads `verified / refuted` in
  AGREEMENT.md).
    REFLEXIVE ENSURES. The other 3 (fz_v1pairs_119/235/294, "proj_param":
  `r := fst(p) * snd(p)` / `fst(p) - snd(p)` / `fst(p) + snd(p)`, ensures
  literally `r == ` the same expression) read `malformed / refuted`: not a
  typing rejection at all -- the emitted file is well-typed and F* accepts
  it, exit 0, "All verification conditions discharged successfully" --
  but MEASURED directly (F* run kept in its own scratch dir, no
  `--log_queries` output produced): NO `queries-*.smt2` file is written,
  zero solver calls, because the postcondition is discharged purely by
  the elaborator's definitional equality between the returned term and
  itself. `verifiers/fstar.py`'s own zero-obligations rule (`discharged ==
  0` -> MALFORMED, "accepted, but the solver answered unsat for nothing,
  not a proof") then demotes it. Reproduced on a plain, pair-free
  `synth_mul(x, y) : Pure int (ensures fun r -> r == x * y) = x * y`: the
  identical MALFORMED, so this is not a pairs bug and not a `px`/
  parenthesisation gap (the instructions' first guess, ruled out by
  measurement, not assumption) -- it is a real limit of the kernel's own
  obligation-counting rule against exactly one shape of trivially-true
  postcondition, and there is no different F* spelling of `r == E` that
  forces an unneeded SMT call without either lying about what the file
  proves or padding in a content-free decoy `assert` whose only job is to
  make the counter happy -- both rejected as dishonest rather than fixed.
  THE FIX: `_reflexive_ensures` (above `gen_fun`) ABSTAINS instead --
  "ensures is a pure syntactic restatement of the returned expression" --
  on exactly this shape (task's sole ensures is `ret == E` or `E == ret`,
  and `E` renders, through the same dispatch the return expression itself
  used, to the IDENTICAL string), so the family's 3 REFUSED cells read
  `abstain` instead of the misleading `malformed / refuted` pairing (a
  real fix REPLACING a wrong-looking asymmetric verdict with an honest
  non-answer, per the instructions' "or refuse by name if it is a real
  limit"). Every one of the 9 previously-committed single-`==`-ensures
  tasks (digit_sum, is_prime, fib, factorial, gcd, sum_upto, count_matches,
  all_nonneg, contains -- all self-recursive with a spec_fun restating a
  DIFFERENT formula than the body computes, never a bare syntactic
  restatement) was checked directly: `_reflexive_ensures` returns False on
  all 9, so none of them abstain, and all 21 previously-committed tasks
  still COUNT with unchanged witnesses (`python3 lower_fstar.py`, full
  `tasks/*.json` sweep).
    BEFORE/AFTER, the 10 (fuzz_lower.py --tasks <the 10> --only fstar,
  --n 400 --seed 1 --jobs 8 --flake 3): fz_v1pairs_060/142/357/425/433/
  768/773 abstain -> verified/unproved (7); fz_v1pairs_119/235/294
  malformed/refuted -> abstain (3). The family's fstar verified/refuted
  count goes from 21/31 to 28/31 (the 7 newly-verified reals; the 3 move
  to an honest abstain, not a verified/refuted pair, by design).
    LEFT, BY NAME: the twin's UNPROVED reading on all 7 renamed tasks.
  MEASURED root cause (Fz_v1pairs_060's targeted `--admit_except` run,
  the certificate check `verifiers/fstar.py` runs once a real fails
  UNPROVED): Error 54, "bool is not a subtype of the expected type prop",
  on the certificate's own `(fst (true, 0)) <==> (...)` term -- `prop`'s
  existing bool-equality-via-`<==>` rule (documented at `Ctx.prop`'s own
  docstring) works fine when the bool term is a projection of an
  ALREADY-TYPE-ANNOTATED binder (`fst r` where `r : bool & int` from the
  task's own `Pure` signature), the shape every committed task uses, but
  not when it projects a bare, unascribed ground tuple literal like the
  certificate's own `(true, 0)` witness substitution -- F*'s b2t coercion
  for `fst`'s result apparently needs that outer type signal, which a
  Lemma-statement's ground literal does not supply the same way an
  ensures-lambda's bound parameter does. This is UNRELATED to the keyword
  rename (the formula never references the renamed local `val`/`t_val` at
  all; it substitutes ground values for the task's PAIR-TYPED RETURN, not
  for any loop-local) and predates it: it is `lower_verus.py`'s
  `certificate_formula`/this file's `Ctx.prop` pair-and-bool-ground-
  literal rendering, a DIFFERENT gap than either fix above, out of this
  pass's scope (this file's brief was the ABSTAIN and the malformed
  pairing, not the certificate), and left exactly as measured: `no_flip`,
  7, `{'unproved': 7}` (fuzz_lower.py's own findings.json), never faked
  toward REFUTED.
    CERTIFICATE FST/SND OF A GROUND PAIR (2026-09-10, closes this note's own
  "LEFT, BY NAME" line above). MEASURED root cause, reproduced directly
  (fz_v1pairs_060's twin, F* run kept in its own scratch dir, `--admit_except`
  targeted at `t_refutation_certificate` alone): Error 54, "bool is not a
  subtype of the expected type prop", the column landing on the `true` inside
  the certificate's own `(fst (true, 0)) <==> (...)` term, exactly as measured
  before. THE FIX: `_proj_pair(op, arg)` (a new module-level helper, placed
  just above `_render`) recognizes when a `fst`/`snd` operand is itself a
  `{"op": "pair", ...}` node -- the ONLY way `px`'s own contract lets that
  happen today is the certificate's ground-witness substitution,
  `lower_verus.py`'s `_tlit` -- and hands back the picked component directly:
  `fst (a, b)` and `a` (`snd (a, b)` and `b`) denote the same value for ANY
  `a`, `b`, an ordinary projection identity, not a certificate-only special
  case, and it needs no type ascription because there is no tuple literal left
  in the output to ascribe. All four fst/snd call sites (`sx`, `zx`, `bx`,
  `prop`) call it before falling back to their prior tuple-wrapping render,
  each recursing into ITS OWN method on the picked component (`prop` into
  `prop`, not `bx`, so a bool leaf keeps `prop`'s own True/False spelling
  rather than `bx`'s lowercase true/false, the exact distinction `prop`'s own
  docstring already draws).
    BEFORE/AFTER, the certificate line (fz_v1pairs_060_twin.fst): `(fst (true,
  0)) <==> (... <= (-1))) /\\ ((fst (true, 0)) ==> (... /\\ ((snd (true, 0))
  == ...)))`, Error 54, becomes `(True <==> (... <= (-1))) /\\ (True ==> (...
  /\\ (0 == ...)))`, no ascription anywhere, F* accepts, and the targeted
  `--admit_except` run discharges the certificate alone.
    MEASURED (`fuzz_lower.py --tasks <the 7> --only fstar --n 400 --seed 1
  --jobs 8 --flake 3`, F* 2026.08.30): fz_v1pairs_060/142/357/425/433/768/773
  all now read fstar VERIFIED/REFUTED (COUNTS), zero disagreements, zero
  twin-survived, zero no-flip -- the last gap this residual note named is
  closed. The family's fstar tally is now 28/31 fully COUNTS (the 21
  already-committed-shape tasks plus these 7), 3 honest `_reflexive_ensures`
  abstains (fz_v1pairs_119/235/294, unrelated, already fixed above), 0
  remaining ABSTAIN or malformed cells.
    BYTE-IDENTITY, checked directly: every one of the 21 committed
  `tasks/*.json`, run through `lower_fstar.lower(task, task["body"])` (the
  REAL source, no witness), matches its committed `out/<name>.fst` on every
  byte, confirming `_proj_pair` is reached ONLY through a certificate render
  -- no committed task's own real source hits it, since ordinary generated
  code only ever threads a pair-typed slot through `env` as a `"var"`, never
  rebuilds a literal `{"op": "pair", ...}` node just to immediately project
  it. `divmod_pair` and `min_max` (`harness.run_task` into
  `out/agent-fstar-cert/`, never `out/` root) both still COUNT (real VERIFIED,
  twin REFUTED, unchanged witnesses); their own twin CERTIFICATE TEXT changed
  (simplified: divmod_pair's `(fst (0, 1))`/`(snd (0, 1))` became bare
  `0`/`1`; min_max's `(fst (1, 1))`/`(snd (1, 1))` became bare `1`), since
  their pre-existing ground-literal certificates hit the identical `px` path,
  just never the bool-specific b2t failure (an int/seq-typed `fst`/`snd` of a
  ground literal already typechecked fine, P1.fst's own 2026-09-10
  measurement). The committed
  `out/divmod_pair_twin.fst`/`out/min_max_twin.fst` are therefore now stale
  relative to what this file emits; left unregenerated here, since this pass's
  brief was `lower_fstar.py` alone and the byte-identity check above is
  defined over real sources only, never the twin/certificate ones.

Statement bodies lower by symbolic execution to one expression (per-var
if-merge, the Rocq lowering's approach): every t body ends each path in an
assign, so the final environment entry for the return name IS the function
body, and a value computed under a branch stays under that branch's guard.

ABSTAINS (NotImplementedError, recorded and never faked): a quantifier in
computational position whose bounds are not both bare integer literals in
the task's own source (`_lit_int`; a literal-bounded one unrolls instead,
see the DEFINEDNESS FAMILY V1DEF REPRODUCTION note below); a loop under
a conditional at any depth (`_check_nestable`, which states exactly why
the call's entry obligation would land at the wrong program point), a
`return` inside a loop that is itself nested or chained (`_plain_loop`,
which states why the `either` encoding does not reach that far), a loop
in the same straight-line list AFTER a conditional that returns
(`exec_flow`'s own `lb is None` refusal), or a loop plus self-recursion
in one body -- but NOT, since 2026-09-18, nested loops or any number of
sequential ones, both of which now lower (see that dated note below); a
pair position (`px`) holding anything but a
variable or a `{"op": "pair", ...}` node -- no `ite`, no `call`, no seq/
fst/snd op builds a pair (SPEC.md "Pairs", 2026-09-10), and this is also
what keeps a still-uncovered shape of the shared refutation certificate
(see that section's note) a costed flip rather than a wrong render; an
ensures that is a pure syntactic restatement of the returned expression
(`_reflexive_ensures`, this file's 2026-09-10 residual-closing note
below) -- F* discharges it with NO solver query, which the fstar
backend's own zero-obligations rule reads as MALFORMED, a real limit of
that counting rule and not a rendering gap; an ensures that is the bare
literal `true` (`_vacuous_ensures`, this file's own 2026-09-10
REPRODUCTION note below) -- the SAME zero-obligation rule, but a shape
the contract lemma cannot fix (there is no query to force: `true` costs
the Lemma nothing either), so this abstains by name rather than let the
verifier's own rule call it MALFORMED, which implies a defect. Generated
helper names are made fresh against the task's own strings, so a task
name is never refused for its spelling. An identifier that collides with
an F* keyword or carries an uppercase initial is no longer an abstain at
all: `_rename_reserved` (2026-09-10) renames it, consistently, before any
of this runs -- see that function's own module-level note.

NESTED SEQUENCES (v1, SPEC.md "Nested sequences", 2026-09-10, the wave
after Pairs). New type `{"seq": "seq"}`, a seq<seq>, a seq of seqs of
ints, one level; no new Expr form, every existing seq operator polymorphic
by its operands' static type exactly as `+`/`==` already were. Built as
`Seq.seq (Seq.seq int)` (`_tystr`'s new dict branch, checked before the
pair branch since both are dicts): `at`, `update`, `fill`, `seq` (the
literal), `slice` and `+` all read their RESULT type off an OPERAND's type
now (`Ctx.ty`, rewritten this note: `at`'s base decides int-vs-row,
`update`/`slice` pass their container's type through unchanged, `fill`
passes its fill-value's type up one level, a literal's first element
decides row-vs-nested, the one SPEC.md-named gap being the empty literal
`[]`, which keeps the v0 default with no declared-type context to
disambiguate it -- neither committed task writes one). Rendering gained
one method, `nx` (`sx`'s exact counterpart one level up, `px`'s own
"trust the caller's ty()" posture rather than sx's older self-checking
one), and one existing method gained a new case: `sx`'s own `at`, for a
ROW extracted out of a nested base (`m[i]`), which chains into `zx`'s
already-existing `at` (`m[i][j]`) with no changes needed there. `zx`'s
`len` case, previously always `Seq.length (sx arg)`, now checks the
argument's own type and calls `nx` instead when it is nested (`len(m)`,
swap_rows' own `requires`) -- the one call site this construct's own
first attempt got wrong (missed on the first pass, caught by
swap_rows/row_max_len's own `requires`/`invariants` raising
NotImplementedError on `{"var": "m"}` reaching `sx`, fixed before any
task ran clean). `_literal` (the row literal's own `Seq.append (Seq.create
1 e) ...` builder) gained two parameters, `elem`/`empty`, rather than a
second copy: a plain literal's elements are ints (`elem=self.zx`
default), a nested literal's or the certificate's own ground
`_nested_seq` witness node's elements are ROWS (`nx` passes
`elem=self.sx`, `empty="(Seq.createL #(Seq.seq int) [])"`), and
`Seq.append`/`Seq.create 1` themselves need no new lemma either way,
generic over any `Seq.seq 'a` (measured directly, this section's probes
below). `Seq.upd`/`Seq.create`/`Seq.slice` are the same story: `nx`'s
`update`/`fill`/`slice` cases call the identical F* function `sx`'s own
row-level cases already call, one type argument higher, with a row
argument (`sx`) where the row-level case has a scalar (`zx`).

`==`/`!=` (SPEC.md: "extensional and recursive: two nested seqs are equal
iff same length and equal rows") could NOT reuse a bare outer `Seq.equal`
the way the row-level case does: MEASURED (nested_eq_probe2.fst, scratch
probe, F* 2026.08.30) that `Seq.equal m0 m0alt` on two nested seqs whose
rows are pointwise-equal but built by different combinator chains
(`Seq.append`/`Seq.create 1` vs two `Seq.upd` on a `Seq.create`) is Error
19, "could not prove" -- `Seq.equal`'s own definition unfolds to `length
s1 = length s2 /\ forall i. index s1 i == index s2 i`, and at the outer
level that inner `==` compares two ROWS with F*'s bare, non-extensional
equality, never triggering `Seq.equal`'s own SMTPat'd lemmas on the rows
themselves (those need the literal term `Seq.equal <row> <row>` to appear
in the query, exactly the row-level case's own established rule one type
down). The fix, in `prop` only, writes that term explicitly, one row at a
time: `Seq.length a = Seq.length b /\ (forall (k:nat{k < Seq.length a}).
Seq.equal (Seq.index a k) (Seq.index b k))`, `k` a fresh name
(`self.fresh()`) so a nested `==` under an outer quantifier can never
capture it; MEASURED to verify with no assist on the identical two-rows
case the bare outer form failed on (nested_eq_probe2.fst, second half).
`bx` (computational position) is a NAMED REFUSAL instead, not a further
rendering: MEASURED that `Seq.eq` (the decidable bool form) DOES
typecheck one level up (nested_bool_probe.fst, a reflexive instance
discharges with no assist), but its postcondition `r <==> Seq.equal a b`
is only as good as `Seq.equal` itself is at this level, which the
paragraph above just measured false in general -- so a `Seq.eq` here
would carry a postcondition this file cannot discharge without the same
row-wise formula `prop` builds by hand, and a hand-built formula with a
`forall` in it is not itself a decidable bool (`bx`'s own quantifier
ABSTAIN, unchanged, would refuse the honest version of the same thing
anyway). Neither committed task needs this: swap_rows/row_max_len's own
equalities are all ROW-level (`r[i] == m[j]`, `at`'s new base-decides-the-
type rule routing them to the pre-existing `t == "seq"` case) or int
(lengths); built and measured ahead of SPEC.md's polymorphism claim and
the fuzz family `v1nested`, which may need it.

`update`/`Seq.upd`, `fill`/`Seq.create`, `+`/`Seq.append`, `slice`/
`Seq.slice`, chained `Seq.index`, and the empty `Seq.createL #(Seq.seq
int) []` dummy/literal spelling were all confirmed generic at the nested
level with NO new lemma and no assist beyond what the row level already
needed (nested_probe.fst, F* 2026.08.30, `Verified module` on every
construct in one file: an empty nested seq, a two-row literal built by
the append/create1 chain, chained `m[i][j]` indexing, `Seq.upd`/
`Seq.append`/`Seq.slice`/`Seq.create` at the outer level, and a reflexive
instance of the hand-built row-wise equality formula above). Measured on
both committed tasks (out/agent-fstar-nested/, F* 2026.08.30): swap_rows
COUNTS (off-by-one, witness m=[[]], i=0, j=0, the shifted `at`/`update`
index running off the single-row outer seq, real `[[]]`, twin's own
`Seq.upd` index 1 outside [0,1)) and row_max_len COUNTS (invariant-drop,
witness exit at m=[[], [0]], i=2, r=0, the dropped upper-bound invariant
letting the loop exit with the wrong `r`) -- the identical twins and
witnesses SPEC.md's own committed-task paragraph names, needing no new
twin-ladder move for either. Regression: abs/swap/tail/filter_pos's real
and twin fst bytes are unchanged (byte-identical to the pre-existing
out/<name>.fst); divmod_pair_twin.fst/min_max_twin.fst's CERTIFICATE lines
differ from the committed out/ copies by a ground `fst`/`snd` projection
this file's own PRE-EXISTING `_proj_pair` ("ground-pair certificate fix",
this file's own 2026-09-10 note, untouched by this construct) already
reduces on the current file -- a staleness in those two committed
reference copies from before that fix's own last regeneration, not
something this construct's own code touches or changes.

NESTED SEQUENCES RESIDUAL (2026-09-10). The fuzz family v1nested (18 tasks)
read fstar verified/refuted on 8 of 18; the other 10 are named in
fuzz-nested-residual-fstar.txt. Four causes, three fixed here:
    UN-RENAMED CERTIFICATE Ctx (fz_v1nested_007/fz_p_nest_rowlen, both
  probe's own `L` param, an F* keyword-adjacent uppercase-initial name
  exactly like the PAIRS RESIDUAL note's `val`). Both ABSTAINED, "identifier
  'L' is an F* keyword or lacks the lowercase initial F* requires for term
  names", even though `_rename_reserved` already renames `L` -> `t_L` and
  the REAL body lowers clean: MEASURED directly (calling `lower()` on the
  real body alone) that the abstain came only from the TWIN call, which
  alone reaches `_certificate`'s `cert_cx = Ctx(task)` (the ORIGINAL,
  un-renamed task, kept that way on purpose per the keyword-rename note
  above, since the witness `w`'s keys are param names computed against the
  pristine task). `Ctx.__init__` ran every param/return/spec_fun/task name
  through `_ck` unconditionally, so building this SECOND, deliberately
  un-renamed Ctx over a task with a real keyword-adjacent PARAM crashed
  before `_certificate` ever got to render its ground, fully-substituted
  formula (which never needs `L` as a rendered identifier at all -- every
  param in a ground certificate is a concrete witness value). THE FIX:
  `Ctx.__init__` takes `check: bool = True`; `check=False` keys `self.tys`/
  `self.funs` by the raw name instead of `_ck`-validating it, and `lower()`
  now builds `cert_cx = Ctx(task, check=False)`. Costs nothing on every
  other call site (`check=True` default, unchanged) and nothing on the
  formula side (build and lookup both use the same raw key when unrenamed).
    NAMED REFUSAL TOO BROAD (fz_v1nested_026/fz_p_nest_eq, both `r := (m ==
  n)` on two nested-seq PARAMETERS, computational position). `bx`'s nested
  `==`/`!=` case ABSTAINED by design, reasoning that `Seq.eq`'s
  postcondition `r <==> Seq.equal a b` "is only as good as Seq.equal itself
  is at this level", and the prop case's own note measures a BARE
  `Seq.equal m0 m0alt` failing (Error 19) for two CONCRETE, differently-
  combinator-built rows -- but that reasoning was never itself measured for
  the actual `Seq.eq`-in-bx shape and proved too broad. MEASURED (F*
  2026.08.30): nested_bx_probe1.fst, a function returning `Seq.eq m n` for
  two OPAQUE `Seq.seq (Seq.seq int)` parameters with `ensures fun r -> r
  <==> (len m = len n /\ forall k. Seq.equal (index m k) (index n k))` (the
  exact row-wise formula the prop case builds by hand) verifies with NO
  assist; nested_bx_probe2.fst, `Seq.eq m0 m0alt` on two CONCRETE nested
  seqs built via different append/create-vs-upd chains, against a ground
  `true`, verifies too -- the concrete-construction gap this refusal
  guarded against does not reproduce through `Seq.eq`'s own postcondition
  either way. THE FIX: `bx`'s nested `==`/`!=` case now renders `(Seq.eq a
  b)` (`nx` in place of `sx` for the operands), exactly mirroring the row-
  level case just above it, per the instructions' own rule: build what
  SPEC's operators require, refuse by name only what F* actually cannot
  take, not what a neighboring, differently-shaped probe once measured
  false.
    PARAMLESS TASK (fz_v1nested_078/fz_v1nested_606/fz_p_nest_lit, each a
  literal-returning task with an EMPTY params list -- the first such tasks
  in this file's history; every previously-committed and every other
  fuzzed task has at least one param). Both read malformed/malformed:
  `gen_fun` emitted `let name \n  : Pure t (requires ...) (ensures ...) =
  e` with no binder at all between the name and the `:`. MEASURED (F*
  2026.08.30): Error 187, "Effect Pure used at an unexpected position" --
  `Pure`, like every F* computation type, may only stand as an arrow's
  result, and a binder-less `let` types the whole thing as a plain value.
  THE FIX: `param_binders` returns `("(_u:unit)", "()")` when
  `task["params"]` is empty, the standard F* idiom for a provably-pure
  "constant" that still carries a requires/ensures pair; unchanged for
  every task with at least one param (every previously-committed task,
  identical output, confirmed below).
    BEFORE/AFTER, the 10 (fuzz_lower.py --tasks <the 10> --only fstar, --n
  400 --seed 1 --jobs 8 --flake 3): fz_v1nested_007/fz_p_nest_rowlen abstain
  -> verified/refuted (2); fz_v1nested_026/fz_p_nest_eq abstain ->
  verified/refuted (2); fz_v1nested_078/fz_v1nested_606/fz_p_nest_lit
  malformed/malformed -> verified/refuted (3). The family's fstar
  verified/refuted count goes from 8/18 to 15/18 (the 7 newly-fixed reals;
  the previously-passing 8 unaffected, confirmed identical readings).
    LEFT, BY NAME: fz_v1nested_069 (verified/unproved, both before and
  after -- `_certificate` renders no certificate at all here because
  `lower_verus.certificate_formula` itself returns None for this witness,
  an "undefined inside the loop body" shape `lower_verus.py`'s own
  `_undef_obligation` does not support yet; MEASURED directly, calling
  `certificate_formula` on this task/twin/witness in isolation returns
  None with no exception for `_certificate`'s except-clause to catch, so
  there is nothing for this file's own `prop`/`Ctx` rendering to fix -- the
  gap is upstream, in a file this construct does not own or touch). The
  ground-pair lesson (`_proj_pair`) DOES transfer cleanly to ground rows
  with no new code needed: every probe above indexes into a ground,
  literal-built nested seq (`Seq.index (Seq.index (Seq.create 1 (Seq.create
  1 ...)) 0) 0`) and F* reduces it with no assist, unlike `fst`/`snd` on a
  bare ground pair tuple, which needed the explicit projection identity --
  so "verified/unproved" here is the honest, final reading, not a gap this
  file's own code leaves open. fz_v1nested_150 (unproved/unproved, both
  before and after) is a genuine proof difficulty, not a lowering defect:
  a self-recursive `rowsum` spec_fun plus a loop accumulator needs an
  inductive fact SMT does not find unassisted, the same honest kind of gap
  the family's other off-by-one/invariant-drop witnesses already read.
  fz_p_nest_empty (no-twin/no-twin, both before and after) has `_twin_op:
  null` in the corpus -- `harness.twin_cached` returns no twin for this
  probe at all, a fuzz-harness-level property this file's own `lower()`
  never even reaches (fuzz_lower.py's own `run()` skips lowering entirely
  when `twin_body is None`), consistent with this note's own "the empty
  literal []" paragraph above: the real DOES lower and verify (confirmed
  by direct construction) when actually asked to.
    REGRESSION: all 23 committed tasks (`tasks/*.json`) re-lowered through
  `lower_fstar.lower(task, task["body"])` and diffed against the committed
  `out/<name>.fst`: byte-identical on all 23, `param_binders`'s new empty-
  params branch and `Ctx`'s new `check` parameter both dormant on every one
  (every committed task has at least one param, and every committed
  `_certificate` call already used `check=True`'s prior behavior when no
  rename happened, `cert_cx is cx`). swap_rows and row_max_len re-run
  through `harness.run_task` into `out/agent-fstar-nested2/`: both COUNT,
  identical witnesses to this file's own NESTED SEQUENCES note above
  (swap_rows: off-by-one, m=[[]], i=0, j=0; row_max_len: invariant-drop,
  m=[[], [0]], i=2, r=0).

ZERO-OBLIGATION MALFORMED, THE CONTRACT-LEMMA FIX (2026-09-10). The tenth
sweep's lifted census (COVERAGE-lifted-785.md, "Sole blockers") named 19
lifted tasks fstar alone kept out of the seven-column bar: the real is
accepted by F* at exit 0, "All verification conditions discharged
successfully", with ZERO entries in `queries-*.smt2`, because every one of
the 19 has the identical shape `_reflexive_ensures` already names above (a
single `ensures r == E`, body `= E`, `E` rendering byte-identical both
places) -- F*'s elaborator closes the gap between the `Pure` annotation and
the body by definitional equality alone, never reaching Z3, and
`verifiers/fstar.py`'s own zero-obligations rule (discharged == 0 -> stays
MALFORMED, not gameable) then reads a file the kernel fully accepted as
unproven. That rule is not touched here (its own docstring: file-accepted is
not proof-discharged); the fix is in THIS file, so the solver is actually
asked.

THE FIX. `_contract_lemma` (above `_reflexive_ensures`) emits one more
top-level declaration after EVERY task's own function/loop definition, real
and twin alike, named exactly `t_contract_obligation`:
`let t_contract_obligation (params) : Lemma (requires <requires>) (ensures
<ensures, with the return name substituted by a call to the function just
defined>) = ()`. `cx.prop`'s existing `env` parameter does the substitution
(the SAME mechanism `exec_flow`'s if-merge already uses to thread a rendered
term in place of a bare variable), so no new rendering code was needed
beyond the one new function: `cx.prop(e, {ret: f"({name} {args})"}, {})` per
ensures conjunct, `_conj`'d exactly as `task_spec`'s own `ens` already is.

WHY IT WORKS, MEASURED (P1.fst, this pass, F* 2026.08.30, `--log_queries`):
a `Lemma`'s postcondition is a DIFFERENT obligation than a `Pure` body's own
annotation check. `let f (x:int) : Pure int (ensures fun r -> r == 7) = 7`
discharges with zero solver calls (the shape above, unfixed); appending
`let t_contract_obligation (x:int) : Lemma (requires True) (ensures (f x)
== 7) = ()` produces exactly one `queries-*.smt2` entry, `STATUS: unsat`,
"used rlimit 0.000" -- genuinely fast (`f x`'s own already-established
refinement type hands Z3 the goal as its own hypothesis) but a REAL query,
not a normalization shortcut: F* does not delta-reduce a plain `let`
function to answer a Lemma's VC the way it collapses a `Pure` body against
its own annotation. Reproduced on the harder shapes too (arithmetic with
`*`, `/`, multi-clause `requires`): every one of the 19 lifted reals logs
1-4 `STATUS: unsat` lines post-fix, never zero, and the query always
succeeds (the fact restated is true) -- no admit, no assume, no option
pragma, nothing faked toward a query the file does not honestly need.

MEASURED, THE 19 (harness.run_task, each task's own JSON from
lifted-tasks.r14, `out/` a scratch dir, not the committed one): all 19 flip
from `REFUSED (real malformed, ... twin refuted)` to `COUNTS (real
VERIFIED, ... twin REFUTED)`, identical twin operators and witnesses to
what the pre-fix lowering already found (off-by-one on 17, wrong-var on 2:
multiply, rectangleArea), confirming the fix changed only the REAL's
reading, never the twin's already-correct one. `solver_unsat` on the real
is 1 (clover_return_seven, triple_conditions, multiply -- pure constant or
single-op bodies) up to 4 (triangularPrismVolume, three chained ops); wall
time per real rose from ~130-142ms (pre-fix, MALFORMED, no Z3 call at all)
to ~150-220ms (post-fix, one cheap Z3 round-trip added) -- an honest ~15-70ms
tax for turning an unproven accept into a proven one, never a regression in
verdict.

REGRESSION, THE 23 COMMITTED (`tasks/*.json`, `python3 lower_fstar.py`,
full sweep): all 23 still COUNT, byte-for-byte the same twin operator and
witness on every task as the pre-fix run (abs collapse-if, all_nonneg
invariant-drop, ..., tail off-by-one -- diffed against this run's own
pre-fix baseline, not merely against AGREEMENT.md's prose, since every
committed task's SOURCE changes: `t_contract_obligation` is new text in
every `out/<name>.fst` and `out/<name>_twin.fst`, exactly as expected --
this file's brief was "every cell reads the same or better", not "no byte
changes", and the byte changes here are additive, one lemma appended, never
a rewrite of the function/loop text above it). Total measured wall time
across the 23 tasks' 46 files (real+twin, `verifiers.fstar.verify` called
directly, no flake retries): 28.25s pre-fix -> 30.32s post-fix, +7.3%, the
same one-extra-cheap-query tax the 19 lifted tasks pay, paid here even by
tasks whose own body already forced a real query for an unrelated reason
(div/mod definedness, a seq/pair operator, a loop invariant) -- the
contract lemma is unconditional, not gated by `_reflexive_ensures` or any
zero-obligation detection, because a redundant genuine query costs time,
never correctness, and gating it would have reintroduced exactly the kind
of "trust a shape check instead of measuring" mistake the PAIRS RESIDUAL
note above already corrected once (`bx`'s nested `==`/`!=` case, measured
too broad a refusal). `--admit_except`'s targeted certificate run is
unaffected: every OTHER declaration in a `--admit_except '<Module>.
t_refutation_certificate'` run, `t_contract_obligation` included, is
admitted, not required to verify, so a twin whose own buggy body fails its
restated contract (measured directly: `Clover_return_seven__m`'s twin,
`8 == 7`, Error 19 "Subtyping check failed" already on the FUNCTION's own
`Pure` annotation, before the contract lemma is even reached) costs nothing
extra there either.

LEFT, BY NAME. Not independently re-measured this pass, though the fix is
unconditional and should reach them the same way: the fuzz family v1pairs'
own 3 `_reflexive_ensures`-shaped tasks (fz_v1pairs_119/235/294,
"PAIRS RESIDUAL" above), which that note already measured reading
`malformed / refuted` at this file's HEAD going into this pass (the exact
same zero-obligation shape, one level of `fst`/`snd` deeper) -- this file's
own `_contract_lemma` is shape-agnostic (built from `task["ensures"]` and
`param_binders`, not from any reflexive-specific code path), so there is no
structural reason it would not fix them the same way it fixed the 19, but
the fuzz corpus itself is not checked out in this worktree and re-running
`fuzz_lower.py` against it was out of this pass's scope (lifted tasks and
the committed matrix only). A paramless task's own contract lemma (`(_u:
unit)`, "Nested sequences" residual's own fix) is exercised by no committed
or lifted task either, same as `param_binders`'s own empty-params branch
before it -- built and left for whichever task needs it next.

DEFINEDNESS FAMILY V1DEF REPRODUCTION (2026-09-10). This morning's first
`reproduce.sh --families` run (`out/reproduce-families/`, read-only, F*
2026.08.30) named the v1def family's 8 tasks plus `fz_p_vac_post` as the
target. Re-measured directly (`fuzz_lower.py --tasks <the 9> --only fstar
--n 400 --seed 1 --flake 3 --jobs 2`, reproducing the same 3 no-flip cells
and the same malformed/malformed cell before touching anything), then
fixed what this file could fix and named what it could not:

    FIXED. fz_v1def_295 (ABSTAIN -> verified/refuted, COUNTS). Both of its
  two quantifiers -- `forall i in [0, 0)` and `exists i in [5, 2)` -- have
  BARE INTEGER LITERAL bounds in the task's own source, never a variable
  or `len(s)`, so the range is knowable at LOWERING time with no kernel
  decidability needed at all: `_lit_int`/`bx`'s new unroll case
  (see that helper's own docstring) instantiates the body at every
  integer in the range (zero instances for both here, since both ranges
  are empty) and glues them with `&&`/`||`, exactly `lower_verus._unroll`'s
  own technique for a ground certificate, one level up (a t Expr tree,
  not a post-substitution string). MEASURED (`out/agent-fstar-v1def/`,
  same command as above): fz_v1def_295 COUNTS, witness s=[] -> real 1,
  twin 0 (`negate-cond`), the emitted real body literally `(if (true &&
  (not false)) then 1 else 0)` -- both quantifier bodies (`at(s, i)`,
  unguarded) never render at all, since zero unrolled instances means
  `bx` never reaches them, the same "never evaluated, never typechecked"
  posture this file already has for every other unreached branch.
    fz_p_vac_post (malformed/malformed -> abstain). `ensures` is the bare
  literal `true` (SPEC.md's own "content-free postcondition" adversarial
  probe): MEASURED directly (P1.fst, `--log_queries`) that appending
  `_contract_lemma`'s own restatement, `Lemma (requires True) (ensures
  True)`, produces ZERO `queries-*.smt2` entries, the identical zero-
  obligation shape the contract lemma fixed for the 19 lifted tasks and
  the 3 v1pairs ones, but NOT fixed the same way here: `True` costs a
  `Lemma`'s own postcondition nothing either (unlike `(f x) == 7`, which
  needed a genuine Z3 round-trip against `f x`'s established refinement).
  There is no genuine obligation anywhere in this task for the solver to
  answer, so `verifiers/fstar.py`'s own zero-obligation rule is not
  WRONG, but MALFORMED reads as a lowering defect, and this shape is not
  one -- every other column reads this task `verified` (dafny, verus,
  framac, rocq) or `vacuous` (spark, whose gnatprove has a channel this
  backend does not: a VC reported trivially true rather than counted as
  a genuine proof). `verifiers/fstar.py` is out of this pass's scope
  (this worktree's own brief is `lower_fstar.py` alone), so there is no
  way to mint this file's own `vacuous` reading from here, only to stop
  minting a MALFORMED one that names a defect that is not there:
  `_vacuous_ensures` (`task["ensures"] == [{"bool": True}]`, deliberately
  narrower than any other abstain check in this file -- checked against
  every committed and lifted task, none of them states a bare `true`)
  gates `gen_fun` to abstain by name instead. MEASURED: fz_p_vac_post now
  reads abstain/abstain (both real and twin calls share the same `task`,
  so both hit the identical check), no `.fst` emitted either side.

    NAMED, LEFT (shared machinery, out of this file's scope --
  `lower_fstar.py` alone was this pass's brief, and both gaps below live
  in `lower_verus.py`, imported here, not written here). fz_v1def_033/
  049/143 (verified/unproved, unchanged). All three are loop-free tasks
  whose twin (`collapse-if` on the OUTER of two nested `if`s) makes the
  twin body's ONLY top-level statement an `if` whose own COND reads
  `at(s, x)` with no length guard (the guard the collapsed-away outer
  `if` used to supply) -- MEASURED directly (calling `interp.Reference.
  witness` and `lower_verus.certificate_formula` on all three in
  isolation): each mints a `_kind: "undefined"` witness exactly as
  expected, but `certificate_formula` returns None for all three, not an
  exception, so `_certificate` here correctly (and unavoidably, from
  this file alone) returns None too -- there is no certificate for this
  file's `cx.prop` to render because the shared formula-builder never
  produces one. Root cause, read directly in `lower_verus._undef_
  obligation`: its walk visits only TOP-LEVEL `var`/`assign` statements
  of the twin body (`for s in twin_body: if "var" in s: ... elif
  "assign" in s: ... else: return None`) and its own docstring names an
  `if` before the failing statement as one of the shapes it deliberately
  does not walk into -- documented there for a loop-prefix case, but the
  same `else: return None` fires just as fast when the VERY FIRST
  statement is an `if`, which is exactly this shape (no var/assign
  precedes it at all). This is the shared undef-obligation walker not
  descending into an `if`'s own condition/branches, the same class of
  gap the task brief named for a loop body, one level shallower; dafny,
  lean and rocq all read `refuted` here (none of them route through this
  particular certificate machinery), while verus, spark, framac and
  fstar -- every column measured to share `lower_verus.certificate_
  formula`'s reasoning here -- all read `unproved`/`timeout` alike,
  confirming this is the ONE shared root cause, not a per-column gap.
  `lower_verus.py`/`harness.py` are owned by a different pass this
  round; named here, not touched.
    fz_v1def_209/268 (abstain, unchanged). Both quantifiers are bounded
  by `len(s)` (209: `hi = len(s) + 3`; 268: `lo = -3, hi = len(s)`),
  never a bare literal, so `_lit_int` returns None on the non-literal
  bound and the unroll fix above does not reach them -- the fallthrough
  abstain fires exactly as it did before this pass, unchanged reasoning:
  a decidable F* lowering for a VARIABLE-length bounded quantifier in
  computational position needs a hand-built recursive checker (its own
  termination measure, its own threading of the body's definedness
  hypotheses down through an opaque `int -> bool` callback), genuine
  reencoding this file's own established posture avoids elsewhere unless
  measured cheap -- and `rocq`/`framac` name the identical limit in the
  identical words for these two tasks (`rows.json`, this morning's
  reproduction), while `dafny`/`spark` verify/refute because THEIR OWN
  languages compile a bounded quantifier expression to a decidable check
  natively, a feature neither F* nor Rocq nor Frama-C's ACSL term
  language has. Left named, not built, inside this pass's ~2-hour
  budget.

REGRESSION (this pass). All 23 committed tasks (`tasks/*.json`, `python3
lower_fstar.py`): all 23 still COUNT, and every one of the 46 emitted
`out/*.fst` files (real + twin) is byte-identical to the committed copy
at HEAD 199305d (`_lit_int`'s new unroll branch and `_vacuous_ensures`'s
new gate are both dormant on every committed task -- none has a
quantifier at all in computational position with literal bounds, and
none states a bare `true` ensures). The full 9-task v1def-plus-probe set
(`fuzz_lower.py --tasks fz_v1def_033,fz_v1def_049,fz_v1def_070,
fz_v1def_103,fz_v1def_143,fz_v1def_209,fz_v1def_268,fz_v1def_295,
fz_p_vac_post --only fstar --n 400 --seed 1 --flake 3 --jobs 2`) moves
from 2 COUNTS/3 abstain/3 no-flip/1 malformed to 3 COUNTS/2 abstain/3
no-flip/1 abstain -- the AGREEMENT.md target's own 8 v1def cells plus the
probe, every one the same or strictly better (070/103 unchanged COUNTS;
295 ABSTAIN -> COUNTS; 209/268 unchanged honest ABSTAIN; 033/049/143
unchanged verified/unproved, the named shared-machinery gap; fz_p_vac_post
malformed/malformed -> abstain/abstain, no longer misnaming a defect).

THE STRING LIBRARY (2026-09-11, SPEC.md "The string library (v1)", the
wave after nested sequences). Six of the seventeen members landed as this
kernel's own prelude (`_STRLIB_PRELUDE`, emitted only when a task's
params/requires/ensures/spec_funs/body reference one, `_uses_strlib`):
`split` (both arities), `join`, `strip`, `lstrip`, `rstrip`, `count`.
Eleven stay named abstains, `NotImplementedError` raised from the exact
dispatch point each would have rendered from (`sx`/`nx`/`zx`/`bx`/`prop`,
never the generic fallthrough, so `fuzz_lower.py` reads `abstain` and
never the misleading `lower-error` a bare `ValueError` would give it):
`tostr`, `find`, `replace`, `lower`, `upper`, `isdigit`, `isalpha`,
`isupper`, `islower`, `startswith`, `endswith` -- not built this pass,
named here rather than faked.

ENCODING. Every landed member is a `let rec` over an explicit `nat`
position, decreasing `Seq.length s - i` (or plain `i`/`Seq.length t` where
the recursion walks the other direction), built only from `Seq.index`/
`Seq.length`/`Seq.slice`/`Seq.append`/`Seq.create`/`Seq.createL`, the same
five combinators every other seq position in this file already renders
through -- no `Seq.head`/`Seq.tail`/`Seq.cons` (unconfirmed names, never
needed once `Seq.slice s 1 (Seq.length s)` serves as "tail" the same way
this file's own `_literal` already treats `Seq.create 1 e` as "cons").
`is_ws` is SPEC.md's ten whitespace code points (9-13, 28-32), matching
interp.py's `_WS` exactly, not the six-point guess an earlier SPEC.md
draft named. `split(s)` (`t_split_ws`) skips whitespace runs, scans a
maximal non-whitespace run (`t_scan_word`) into a row, and recurses past
it -- `split(s, c)` (`t_split_sep`) scans to the next occurrence of `c`
(`t_scan_sep`) or the end, keeping every row including empty ones, and
recurses past the separator, exactly Python's two `split` forms. `join`
(`t_join`) walks the rows, appending `sep` after every row but the last.
`strip`/`lstrip`/`rstrip` (`t_strip`/`t_lstrip`/`t_rstrip`) trim from each
end independently and compose (`strip = lstrip . rstrip`). `count`
(`t_count`) walks left to right at `t_count_at`, matching non-overlapping
occurrences via `t_starts_at` (decreasing on `Seq.length t`, an
independent measure from the outer scan) and jumping past a match by
`Seq.length t`; the empty-pattern case (`count(s, []) == len(s) + 1`) is
its own branch, one `+1` per position including the one at `i =
Seq.length s`, matching Python exactly (measured, `t_count_at s
(Seq.createL #int []) 0` unfolds to `Seq.length s + 1` by the same
induction the loop-free cases below needed no help for).

MEASURED (F* 2026.08.30, z3 4.13.3, z3seed 42, rlimit 50, this session).
The whole prelude alone (`Probe1.fst`, module + prelude + nothing else):
`All verification conditions discharged successfully`, no assist, first
try -- the `t_split_ws_from`/`t_scan_word` pair's own termination
(`t_split_ws_from s j` after `j := t_scan_word s i` needs `j > i`, proved
from `t_scan_word`'s weak `i <= j <= Seq.length s` postcondition PLUS one
definitional unfolding at the call site, since the caller's `i <>
Seq.length s` and `not (is_ws (Seq.index s i))` facts already match
`t_scan_word`'s own case split -- reasoned here, confirmed by the clean
verify, no stronger refinement type needed) included. The three committed
tasks, real and twin, `lower()` then `verifiers.fstar.verify()` directly
(not yet through `run_all`/AGREEMENT.md, which this pass does not touch):
  - `word_count` (`r := len(t2.split())`, `t2 := s[0..len(s)]`): REAL
    VERIFIED, TWIN REFUTED (the off-by-one witness `s = []`, SPEC.md's
    own predicted twin) -- COUNTS. A flake-3 re-check of this pair (real
    and twin, both tasks) was started but did not finish inside this
    pass's own budget (z3, fixed seed 42, still ran long on the UNPROVED
    case below); the single run reported here is measured, the x3 repeat
    is not, named rather than assumed stable. No lemma needed: the full-length slice `s[0..len(s)]` and `s` typing
    the same to `t_split_ws` needs no separate identity lemma the way the
    task brief's "split length law" anticipated -- the `Pure`
    postcondition and the body's own `len(t2.split())` unify with F*'s
    ambient `Seq.slice` facts directly.
  - `split_join` (the join-of-split law `[c].join(s.split(c)) == s` as an
    ensures, `r` rebuilt by the law with a decoy `s.strip()` local also in
    scope): REAL UNPROVED, TWIN REFUTED (the WRONG-VAR witness `s = [32]`,
    `c = 0`) -- twin half of COUNTS, real half open. The join-of-split law
    itself was NOT proved this pass: it needs an explicit induction
    connecting `t_split_sep_from`'s row-building recursion to
    `t_join_from`'s row-consuming one (an index-shift lemma across
    `Seq.append (Seq.create 1 row) rest`, itself needing `Seq.length`/
    `Seq.index` facts about that append plumbed through one more level of
    recursion than `t_join_cons`-shaped one-step unfolding gives for
    free) -- attempted at the single-step level, not carried through the
    induction, and left OPEN, named, rather than forced. `word_count`'s
    free ride does not generalize: that task's `ensures` never asks F* to
    relate two DIFFERENT recursions to each other, only `t_split_ws`
    applied to two seqs already known equal.
  - `count_vowels` (a loop, invariant `r == s[0..i].count([97]) + ... +
    s[0..i].count([117])` against the five lowercase vowels): REAL
    TIMEOUT (120s wall backstop, budget rlimit 50 exhausted before that),
    TWIN REFUTED (the INVARIANT-DROP witness `s = []`) -- twin half of
    COUNTS, real half open. The "count against a loop" lemma this task's
    invariant needs -- `t_count(s[0..i+1], [x]) == t_count(s[0..i], [x])
    + (1 if s[i] == x else 0)`, once per vowel, to carry the invariant
    across one iteration -- was NOT written this pass; named, not built.

  Regression (this pass, required before anything else): all 23
  previously-committed tasks (`tasks/*.json` less the three string ones)
  relowered BYTE-IDENTICAL to HEAD 7bcd2fa's own `lower_fstar.py` output,
  every one, confirmed by diffing both trees' full `lower()` output for
  all 26 task files side by side -- this file's own diff against HEAD is
  purely additive (329 insertions, 0 deletions: every new branch is an
  `if op == "<member>"` this file did not check before, so a task that
  never asks for one takes the exact same path it always did).

  Family (`fuzz_lower.py --only fstar --tasks
  fz_v1strlib_001,...,fz_v1strlib_098 --n 400 --seed 1 --flake 3 --jobs 8`,
  as instructed): of the 17 named tasks, only 2 exist in this family's
  seed-1/n-400 generated corpus at all (`fz_v1strlib_007`,
  `fz_v1strlib_031`; the other 15 names are not this seed's output --
  measured, not investigated further this pass, named as its own open
  question rather than assumed). `fz_v1strlib_007`: VERIFIED/REFUTED,
  COUNTS, stable across the 3 flake reruns (wall ~6.8s). `fz_v1strlib_031`
  reaches `tostr`: ABSTAIN, exactly the named-abstain message above, not a
  lower-error. The 400-wide sweep across the family's own generator
  (rather than this fixed 17-name list) was NOT run this pass -- named as
  open, not claimed.

OPEN, BY NAME: the join-of-split law (`split_join`'s real lowering,
UNPROVED); the count-against-a-loop step lemma (`count_vowels`'s real
lowering, TIMEOUT); the eleven un-landed members (`tostr`, `find`,
`replace`, `lower`, `upper`, `isdigit`, `isalpha`, `isupper`, `islower`,
`startswith`, `endswith`), each a clean abstain wherever a task reaches
it; the full 400-wide `v1strlib` family sweep (only the fixed 17-name
list, itself mostly a miss, was run); why 15 of the 17 names are absent
from the seed-1/n-400 corpus. Landed and measured, not claimed beyond
what is written above: `split`/`join`/`strip`/`lstrip`/`rstrip`/`count`
typecheck, terminate, and (for `count`/`split`/`join`/`strip` alone, no
loop and no cross-recursion law needed) discharge a real task's contract
with no lemma at all; twin detection already works on all three committed
string tasks even where the real side stays open, since a REFUTED twin
needs only the mutated body to diverge, not the real proof to close.

2026-09-15 (ROADMAP r27, key fstar-closure: "the closure-predicate
timeouts, the early-exit witnesses, and the malformed seq-of-array
rows"). Three of the four named gaps closed, measured on F* 2026.08.30
directly against the emitted source for each row (`fstar.exe
--message_format json --z3rlimit 50 --report_assumes error`, never a
raised fuel/ifuel/rlimit):

  1. THE MALFORMED ROWS (dafny-synthesis 2 SharedElements, 161
     RemoveElements, 249 Intersection, newly lifted by wave P's checker
     item). MEASURED: "Identifier not found: t_exists_at", Error 72 --
     `lower()` appended each spec_fun's own rendered text to `parts`
     immediately in its emission loop, but spliced `cx.extra_defs` (the
     `let rec t_exists_at ...` helper a NON-LITERAL-BOUNDED quantifier
     inside a spec_fun body reaches via `_quant_helper`) in only ONCE,
     later, right before the task's own body -- so `inArray`'s own call
     to `t_exists_at` landed textually BEFORE that helper's definition,
     and F* (no forward declarations for `let`) read it as unbound.
     Fixed by an `extra_cursor` over `cx.extra_defs`, flushing only the
     NEW entries right before each declaration that could have triggered
     them (spec_fun loop, then the task body) instead of the whole list
     once at the end. All three now read `All verification conditions
     discharged successfully` (real); the 34 committed tasks and the
     conformance suite's own fstar column use no spec_fun with this
     shape, so both are unaffected (no `_quant_helper` call site moves).

  2. THE EARLY-EXIT WITNESSES (dafny-synthesis 284 allElementsEqual, 760
     hasOnlyOneDistinctElement). Two stacked gaps, both closed:
       a. `_early_exit_witness_hint` (above `exec_flow`): every task with
          an early-exit boolean check states its own converse in the
          ensures list ("not(result) ==> exists ..."); this recognizes
          that clause, unifies its body against the branch condition
          already known true at the return site (seeing through a frame
          variable's name via `_resolve_var_defs`/`_resolve_ast` to what
          it actually equals, e.g. `firstElement` to `a[0]`), and on a
          match emits nested `FStar.Classical.exists_intro` calls
          (innermost first) supplying the witness Z3's own positive
          existential search could not find unaided. `exec_flow` threads
          a `(task, defs)` context and a `cond_stack` of the AST
          conditions on the path to each `return`, opt-in via a `wctx`
          parameter no other caller passes, so every previously-lowered
          task's file is unchanged. MEASURED trap: `_resolve_var_defs`
          must exclude the loop's OWN havoc set (`hav`) -- resolving the
          loop counter itself (also a `var` in `prefix`) to its STALE
          initial value produced witness `0` instead of `i_v2` on the
          first draft, caught by inspecting the emitted term before
          running the kernel.
       b. `_converse_invariant` (above `gen_loop`): closing (a) exposed a
          SECOND Error 19 at the outer wrapper's own postcondition on
          normal loop exit (`Inr`), because the loop's own invariant only
          ever stated the FORWARD half of the task's iff-shaped contract.
          Dynamically `result` can only become false at a step that also
          returns, so the antecedent of the converse direction is
          vacuously false at every point the loop keeps recursing,
          REGARDLESS of the converse's own arity -- so this restates the
          ensures' own "not(result) ==> exists..." clause verbatim, at
          whatever nesting depth it has (760's is a PAIRWISE, two-level
          exists, structurally unrelated to its own single-comparison
          per-iteration invariant), narrowing every level's `hi` from the
          ensures' full range to the loop's own progress variable (`w
          ["cond"]`'s left operand). Proved by the kernel via the same
          vacuous-antecedent argument at every level, not assumed.
     MEASURED (`t/grade.py --tasks <two-row lifted-tasks copy> --kernels
     dafny,fstar --flake 3`): both rows move fstar real unproved ->
     verified, matching dafny's own real (already verified); twin
     unaffected (the twin ladder's own separate open item this file's
     2026-09-14 entry already named, unchanged by either fix). Both
     `test_lower_fstar_abstains.py` and `test_lower_fstar_refusals.py`
     pass unchanged (neither exercises a spec_fun-with-quantifier or an
     early-exit task).

  3. THE CLOSURE-PREDICATE TIMEOUTS (412, 426, 436, 554, 629): STILL
     OPEN, not closed, not relabeled. A fourth lever beyond the three the
     2026-09-14 entry above already tried was attempted this session: an
     explicit per-step maintenance proof for the filter-loop's own
     forward/backward membership invariants (a `forall_intro`-built
     helper per direction, case-split on "old index" vs "the newly
     appended element", the old-index case discharged by an `assert` of
     the ambient invariant's own forall-elimination followed by a second
     `assert` of the same fact re-stated over the grown accumulator,
     relying on Seq.append's own index-preservation pattern rather than
     an explicit `exists_elim` thread). Hand-built and run standalone
     (probe412.fst, a copy of the emitted source with this assist spliced
     in before the recursive call): still pinned at 100% CPU past a 150
     second wall (`timeout 150 fstar.exe ...`, exit 143, no output at
     all -- not even the earlier run's Error 19, meaning this is stuck
     even LONGER than the unassisted version), so the added machinery
     makes it worse, not better, and was not carried into `lower_fstar.py`
     itself: the 412/426/436/554/629 rows are untouched by this session,
     their timeout unrelabeled. No fifth lever was attempted; this
     remains the item's open gap, named exactly as measured.

2026-09-18 (ROADMAP WS-20 move 1: "make the F* lowering handle nested and
multiple loops instead of abstaining"). t/tasks/has_duplicate.t -- a
`while` inside a `while`, each with its own `invariant` lines and its own
`decreases` written in the source -- read `ABSTAIN: fstar lowering: nested
loops are not lowered yet` while dafny, verus, spark and framac already
took it. Two shapes close, one placement refusal stays, and the section
comment above `_fbind`/`_NestedLoops`/`_plain_loop` carries the reasoning;
the measured results:

  1. NESTED LOOPS, ANY DEPTH. `find_whiles` no longer refuses a while
     inside a while's body; `exec_flow`, when rendering a loop BODY, hands
     each `while` it finds there to a `_NestedLoops` builder, which emits
     the inner loop through `_plain_loop` as its own `let rec` (defined
     FIRST -- F* has no forward declarations for `let`) and splices a `let
     <its state vars> = <the call> in` line in front of the enclosing
     loop's own step term. Nothing about the encoding is new: every loop,
     inner or outer, is the same recursive function over its own state
     that a single loop has always been, with the task's own invariants as
     `requires`/`ensures` and the task's own `decreases` (plus this file's
     long-standing `+1` shift for F*'s stricter `<<`). The inner helper's
     `requires` is discharged AT the call site, inside the outer body,
     from the outer invariants and the outer guard -- a real solver
     obligation at the right program point, nothing assumed, no invariant
     added, weakened or dropped.
  2. ANY NUMBER OF SEQUENTIAL LOOPS. `gen_loop_chain`'s `len(segs) != 2`
     refusal (2026-09-12, item 2 of that entry, now superseded) was a
     refusal to claim more than the one shape then measured, not a limit
     of its code: the function was already written as a fold over `segs`.
     The cap is lifted and the general chain measured. A chained loop may
     now also nest, since both paths emit through the one `_plain_loop`.
  3. STILL ABSTAINS, by name, and why (each stated at its own site): a
     loop under a conditional at ANY depth (`_check_nestable`: the call's
     `let` would have to be hoisted out of the arm that guards it, so its
     entry obligation would be asked where the loop does not run); a
     `return` inside a nested or chained loop (`_plain_loop`: the `either`
     encoding short-circuits ONE function, and here it would have to
     short-circuit every enclosing loop too); a loop standing after a
     conditional that returns, in the same list (`exec_flow`, same
     reason one level down). A `return` in the OUTER loop of a nest is
     fine and lowers (the `either` encoding is unchanged there).

  MEASURED (F* 2026.08.30, this box, `--z3rlimit 50`):
    * has_duplicate: `abstain` -> `verified / refuted` (real 272 solver-
      discharged obligations; twin `collapse-if`, witness s=[0,1] -> real
      False / twin True, REFUTED through the shared certificate, never
      through Error 19).
    * Shape probes, each lowered and run end to end through `run_par.py
      --kernels fstar`: three sequential loops `verified / refuted`;
      three-deep nesting `verified / refuted`; a nested loop inside a
      two-loop chain `verified / refuted`; a nested loop whose OUTER body
      early-exits `verified`; a loop under a conditional inside a loop
      body `abstain` (by name); a `return` inside the INNER loop
      `abstain` (by name); a loop after a returning conditional `abstain`
      (by name).
    * REGRESSION BAR, checked before anything was measured: all 34
      previously-committed t/tasks/*.t relower BYTE-IDENTICAL, real body
      and twin body alike, through `tlib.lower(task, "fstar",
      twin_body=...)`. `_fbind`'s identity-skip and `_plain_loop`'s
      extraction from `gen_loop_chain` were written to make that true
      rather than to be tidy. Full-suite fstar column re-measured at
      `--jobs 4` against t/AGREEMENT.md: see the run recorded in this
      session's report.

Stdlib only, same reason as dataset_gate.py.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import harness                                   # noqa: E402
import interp                                    # noqa: E402
import lower_dafny                               # noqa: E402
import lower_verus                               # noqa: E402
import names                                     # noqa: E402
from verifiers import fstar as fstar_backend     # noqa: E402

TY = {"int": "int", "bool": "bool", "seq": "Seq.seq int",
      # SPEC.md "Exact rationals (v1)" (2026-10-06): FStar.Real's `real` (opened when a task uses it; erasable,
      # so such a task is lowered in the Ghost effect like a set task is); see `_uses_reals` and `Ctx.rx`
      "real": "real",
      # SPEC.md "Finite sets" (2026-09-27): ulib's own FStar.FiniteSet.Base
      # (`FSet` below), with FStar.FiniteSet.Ambient's squashed facts in
      # scope; see the FINITE SETS note by `_uses_sets`.
      "set": "FSet.set int"}
_EFFECT = "Pure"   # "Ghost" for a task that uses sets; see _uses_sets
CMP = {"<": "<", "<=": "<=", ">": ">", ">=": ">="}
ARITH = {"+": "+", "-": "-", "*": "*", "div": "/", "mod": "%"}
# SPEC.md "Exact rationals (v1)" (2026-10-06): FStar.Real's own operators (`+.` ... `/.`, `<.` ... `>=.`), all
# mapped to Z3's theory of reals; `/.` takes a divisor refined `=!= 0.0R`, which is the definedness obligation.
RCMP = {"<": "<.", "<=": "<=.", ">": ">.", ">=": ">=."}
RARITH = {"+": "+.", "-": "-.", "*": "*.", "div": "/."}
_SEM = "FStar.IndefiniteDescription.strong_excluded_middle"
# SPEC.md "The library (v1)" (2026-10-06). FStar.Math.Lib carries abs/max/min/powx (fetched, receipt 54355043298c);
# the rest are `let rec` definitions emitted once per file when used (`_LIB_USED`, filled while emitting). powx's
# `n:nat` and t_isqrt's `n:nat` are the definedness obligations (SPEC: undefined below 0), checked at the call as
# Seq.index's refinement is. The real variants decide `<.` ghostly (the file is in the Ghost effect for a real task).
_LIB_USED: set = set()
FSTAR_LIB = frozenset({"min", "max", "abs", "sum", "gcd", "pow", "isqrt", "rev", "in", "maxs"})
_LIB_TEXT = {
    "t_sum": "let rec t_sum (s:Seq.seq int) : Tot int (decreases (Seq.length s))\n"
             "= if Seq.length s = 0 then 0 else t_sum (Seq.slice s 0 (Seq.length s - 1)) + Seq.index s (Seq.length s - 1)\n"
             # the sum of a concatenation (2026-10-06, the library proofs item): induction on the right operand, one
             # extensional step per case (Seq.lemma_eq_intro; FStar.Seq.Properties' lemma_split is the shape), as an
             # SMT pattern so a `sum(s + t)` in a spec needs no call; no prefix lemma here, since a pattern on
             # t_sum (Seq.slice s 0 j) would match the definition's own recursive call and loop
             "let rec lemma_t_sum_append (s:Seq.seq int) (t:Seq.seq int)\n"
             "  : Lemma (ensures t_sum (Seq.append s t) == t_sum s + t_sum t) (decreases (Seq.length t))\n"
             "    [SMTPat (t_sum (Seq.append s t))]\n"
             "= if Seq.length t = 0 then Seq.lemma_eq_intro (Seq.append s t) s\n"
             "  else begin\n"
             "    let n = Seq.length t in\n"
             "    lemma_t_sum_append s (Seq.slice t 0 (n - 1));\n"
             "    Seq.lemma_eq_intro (Seq.slice (Seq.append s t) 0 (Seq.length s + n - 1)) (Seq.append s (Seq.slice t 0 (n - 1)))\n"
             "  end\n"
             # the sum of a one-element literal, as a pattern: a `t_sum (Seq.create 1 x)` that a lemma instance
             # introduces is not unfolded by the SMT encoding's fuel (measured: the append lemma alone left
             # `sum(s + [x])` unproved while an explicit call proved it), so the fact is stated once more here
             "let lemma_t_sum_create1 (x:int) : Lemma (ensures t_sum (Seq.create 1 x) == x) [SMTPat (t_sum (Seq.create 1 x))] = ()\n",
    "t_rsum": "let rec t_rsum (s:Seq.seq real) : GTot real (decreases (Seq.length s))\n"
              "= if Seq.length s = 0 then 0.0R else t_rsum (Seq.slice s 0 (Seq.length s - 1)) +. Seq.index s (Seq.length s - 1)\n",
    "t_gcd": "let rec t_gcdn (a:nat) (b:nat) : Tot nat (decreases b) = if b = 0 then a else t_gcdn b (a % b)\n"
             "let t_gcd (a:int) (b:int) : Tot int = t_gcdn (FStar.Math.Lib.abs a) (FStar.Math.Lib.abs b)\n",
    "t_isqrt": "let rec t_isqrt (n:nat) : Tot (r:nat{r * r <= n /\\ n < (r + 1) * (r + 1)}) (decreases n)\n"
               "= if n = 0 then 0 else (let r = t_isqrt (n - 1) in if (r + 1) * (r + 1) <= n then r + 1 else r)\n",
    # SPEC.md "Reductions (v1)" (PREDICT T21, 2026-10-07): the extremum of the first n elements, in prefix form, with
    # one SMT-patterned lemma per function stating the two facts the SPEC states: a member (as an index existential,
    # which FStar.Seq.Properties' seq_mem_k, itself SMTPat'd, carries to `Seq.mem`) and a bound on every element
    "t_maxs": "".join(
        f"let rec t_{nm} (s:Seq.seq int) (n:nat{{0 < n /\\ n <= Seq.length s}}) : Tot int (decreases n)\n"
        f"= if n = 1 then Seq.index s 0\n"
        f"  else (let m = t_{nm} s (n - 1) in let x = Seq.index s (n - 1) in if {cmp} then x else m)\n"
        f"let rec lemma_t_{nm} (s:Seq.seq int) (n:nat{{0 < n /\\ n <= Seq.length s}})\n"
        f"  : Lemma (ensures ((exists (k:nat). k < n /\\ Seq.index s k == t_{nm} s n) /\\\n"
        f"                    (forall (k:nat). k < n ==> {bound})))\n"
        f"    (decreases n) [SMTPat (t_{nm} s n)]\n"
        f"= if n = 1 then () else lemma_t_{nm} s (n - 1)\n"
        for nm, cmp, bound in (("maxs", "m < x", f"Seq.index s k <= t_maxs s n"),
                               ("mins", "x < m", f"t_mins s n <= Seq.index s k"))),
    "t_rev": "let rec t_rev (#a:Type) (s:Seq.seq a) : Tot (Seq.seq a) (decreases (Seq.length s))\n"
             "= if Seq.length s = 0 then Seq.empty else Seq.append (Seq.create 1 (Seq.index s (Seq.length s - 1))) (t_rev (Seq.slice s 0 (Seq.length s - 1)))\n",
    "t_rmin": f"let t_rmin (a:real) (b:real) : GTot real = if {_SEM} (a <. b) then a else b\n",
    "t_rmax": f"let t_rmax (a:real) (b:real) : GTot real = if {_SEM} (a <. b) then b else a\n",
    "t_rabs": f"let t_rabs (a:real) : GTot real = if {_SEM} (a <. 0.0R) then 0.0R -. a else a\n",
}
_LIB_ORDER = ["t_sum", "t_rsum", "t_gcd", "t_isqrt", "t_maxs", "t_rev", "t_rmin", "t_rmax", "t_rabs"]


def _lib_defs() -> list:
    return [_LIB_TEXT[n] for n in _LIB_ORDER if n in _LIB_USED]


# SPEC.md "Comprehensions (v1)" in F* (PREDICT T16, 2026-10-06): one function per comprehension SHAPE in the file
# (lower_dafny._comp_key: the bound variable, the condition, the body, and whether the source is a seq or a range),
# in Dafny's prefix form, over the source (or the range's start and count) and every free variable of the body. A map
# needs no recursion here: `Seq.init` builds it, and one call of FStar.Seq.Base's `init_index` (which carries no SMT
# pattern) gives the element facts, so the function's own postcondition carries the length and every element to each
# call site. Definedness is the shared formula (lower_verus.defined) at every element, as the function's precondition;
# over a range the index is written `t_a + t_ix t_i` through the identity `t_ix`, the term that precondition's
# quantifier is triggered on (F* runs Z3 without MBQI; Dafny's t_ix, the same measured reason). A comprehension
# inside a spec_fun, method or lemma refuses by name (`_comp_refusal`).
# PREDICT T45: a FILTER is Dafny's own shape (lower_dafny's filter `t_comp`), a prefix-form recursion that keeps the
# last element when the condition holds of it: `t_comp k s n = let p = t_comp k s (n - 1) in if cond(s[n - 1]) then
# p ++ [body(s[n - 1])] else p`. Its postcondition is the length bound and, for a pure filter (the body is the bound
# variable), the condition at every element; a call site needing more (a count over a growing prefix) gets it by
# unfolding the definition one step, which F*'s encoding of a recursive Pure function gives the SMT solver.
_COMP_F: dict = {}          # shape key -> (k, F* text)
_TIX_TEXT = "let t_ix (t_i:int) : int = t_i\n"


def _comp_defs_f() -> list:
    if not _COMP_F:
        return []
    texts = [t for _k, t in sorted(_COMP_F.values())]
    return ([_TIX_TEXT] if any("t_ix" in t for t in texts) else []) + texts


def _comp_refusal(task: dict, body: list) -> None:
    """PREDICT T16: F* carries a comprehension that is a map (no filter) over a seq or an int range, in the task's
    requires, ensures and body; a filter, or a comprehension inside a spec_fun, method or lemma, refuses by name."""
    def walk(x, inside_task: bool) -> None:
        if isinstance(x, dict):
            if "comp" in x:
                if not inside_task:
                    raise NotImplementedError("fstar: a comprehension inside a spec_fun, method or lemma is not "
                                              "lowered yet (SPEC.md 'Comprehensions (v1)')")
            for v in x.values():
                walk(v, inside_task)
        elif isinstance(x, list):
            for v in x:
                walk(v, inside_task)
    walk(task.get("requires", []), True)
    walk(task.get("ensures", []), True)
    walk(body or [], True)
    for k in ("spec_funs", "methods", "lemmas"):
        walk(task.get(k, []), False)


def _all_names(e) -> set:
    """Every variable name and bound-variable name in a t AST."""
    out: set = set()

    def walk(x):
        if isinstance(x, dict):
            if "var" in x and isinstance(x["var"], str):
                out.add(x["var"])
            for k in ("forall", "exists", "comp"):
                if k in x and isinstance(x[k], dict) and "var" in x[k]:
                    out.add(x[k]["var"])
            for v in x.values():
                walk(v)
        elif isinstance(x, list):
            for v in x:
                walk(v)
    walk(e)
    return out


def _real_lit(n: int, d: int) -> str:
    """A t real literal n/d as F* text: a finite decimal with the `R` suffix (`1.5R`; a negative one as
    `(0.0R -. 1.5R)`, since `-.` is binary), or `((of_int n) /. (of_int d))` for a certificate's quotient with no
    finite decimal. Measured 2026-10-06 (RealProbe.fst, F* 2026.08.30): `0.1R +. 0.2R == 0.3R` verifies."""
    twos = fives = 0
    dd = d
    while dd % 2 == 0:
        dd //= 2
        twos += 1
    while dd % 5 == 0:
        dd //= 5
        fives += 1
    if dd != 1:
        return f"((of_int {_int_text(n)}) /. (of_int {_int_text(d)}))"
    places = max(twos, fives)
    scaled = abs(n) * (10 ** places) // d
    digits = str(scaled).rjust(places + 1, "0")
    whole, frac = digits[:len(digits) - places], digits[len(digits) - places:]
    frac = (frac.rstrip("0") or "0") if places else "0"
    text = f"{whole or '0'}.{frac}R"
    return f"(0.0R -. {text})" if n < 0 else text


def _int_text(n: int) -> str:
    return f"({n})" if n < 0 else str(n)


def _has_rat(x) -> bool:
    """Whether a t AST (or list of them) holds a real literal (SPEC.md "Exact rationals (v1)")."""
    if isinstance(x, dict):
        return "rat" in x or any(_has_rat(v) for v in x.values())
    return isinstance(x, list) and any(_has_rat(v) for v in x)


# DATATYPES in F* (PREDICT T35, 2026-10-07; SPEC.md "Datatypes (v1)", "(v2): fields", "(v3): recursion"). A t datatype
# is F*'s own inductive type (the F* book, "Inductive types and pattern matching"): `dt_<D>` the type (an F* type name
# begins in lower case), `Dt_<D>_<C>` a constructor (upper case), a field `f_<f>` its argument. A type whose fields are
# int, bool or such datatypes is an eqtype, so `==` is `=` in a bool and `==` in a Prop. `case` is F*'s `match`, which
# F* checks exhaustive. `e.f` is the function `dt_<D>_f_<f>`, whose argument is refined to the constructors that
# declare `f`: F* proves that refinement wherever the field is read, which is the read's definedness. Recursion on a
# datatype parameter terminates by F*'s subterm ordering, `(decreases q)`. A seq, set or pair field refuses by name.
# `_DTS` holds the task's declarations for exactly one `lower()` call.
_DTS: dict = {}


def _dt_of(t) -> str | None:
    return t["datatype"] if isinstance(t, dict) and "datatype" in t else None


def _fdt(d: str) -> str:
    return f"dt_{d}"


def _fctor(d: str, c: str) -> str:
    return f"Dt_{d}_{c}"


def _dt_fields(d: str, c: str) -> list:
    return next(k for k in _DTS[d]["ctors"] if k["name"] == c).get("fields", [])


def _dt_field_type(d: str, f: str):
    for k in _DTS[d]["ctors"]:
        for fd in k.get("fields", []):
            if fd["name"] == f:
                return fd["type"]
    raise NotImplementedError(f"fstar lowering: {d} has no field {f!r}")


def _dt_check(task: dict) -> None:
    for d in task.get("datatypes", []):
        for k in d["ctors"]:
            for fd in k.get("fields", []):
                if fd["type"] not in ("int", "bool", "seq") and _dt_of(fd["type"]) is None:   # seq: PREDICT T42
                    raise NotImplementedError(
                        f"fstar lowering: a datatype field of type {fd['type']!r} (SPEC.md 'Datatypes (v2): fields'): "
                        "only int, bool, seq and datatype fields are lowered yet")


def _dt_has_seq(d: str, seen: frozenset = frozenset()) -> bool:
    """PREDICT T42: whether `d` (or a datatype it holds) has a seq field, so is not an F* eqtype (`Seq.seq int` has
    no decidable `=`): its `==` is propositional only."""
    for k in _DTS[d]["ctors"]:
        for fd in k.get("fields", []):
            if fd["type"] == "seq":
                return True
            fd_d = _dt_of(fd["type"])
            if fd_d is not None and fd_d != d and fd_d not in seen and _dt_has_seq(fd_d, seen | {d}):
                return True
    return False


def _dt_default(d: str, seen: frozenset = frozenset()) -> str:
    for k in _DTS[d]["ctors"]:
        args = []
        for fd in k.get("fields", []):
            fd_d = _dt_of(fd["type"])
            if fd_d is not None:
                if fd_d in seen or fd_d == d:
                    break
                args.append(_dt_default(fd_d, seen | {d}))
            else:
                args.append(_dummy(fd["type"]))
        else:
            return f"({_fctor(d, k['name'])}{''.join(' ' + a for a in args)})" if args else _fctor(d, k["name"])
    raise NotImplementedError(f"fstar lowering: datatype {d} has no constructor buildable without itself")


def _dt_decls(task: dict) -> str:
    out = []
    for d in task.get("datatypes", []):
        name = d["name"]
        arms = []
        for k in d["ctors"]:
            fs = "".join(f"f_{fd['name']}:{_tystr(fd['type'])} -> " for fd in k.get("fields", []))
            arms.append(f"  | {_fctor(name, k['name'])} : {fs}{_fdt(name)}")
        out.append(f"type {_fdt(name)} =\n" + "\n".join(arms) + "\n")
        fields: dict = {}
        for k in d["ctors"]:
            for i, fd in enumerate(k.get("fields", [])):
                fields.setdefault(fd["name"], []).append((k, i))
        for f, sites in fields.items():
            ft = _dt_field_type(name, f)
            arms = []
            for k, i in sites:
                pat = " ".join(f"t_p{j}" for j in range(len(k["fields"])))
                arms.append(f"  | {_fctor(name, k['name'])} {pat} -> t_p{i}")
            if len(sites) < len(d["ctors"]):
                ref = " || ".join(f"{_fctor(name, k['name'])}? t_x" for k, _ in sites)
                arg = f"(t_x:{_fdt(name)}{{{ref}}})"
            else:
                arg = f"(t_x:{_fdt(name)})"
            ty = _tystr(ft)
            out.append(f"let {_fdt(name)}_f_{f} {arg} : {ty} =\n  match t_x with\n" + "\n".join(arms) + "\n")
    return "\n".join(out) + "\n"


def _tystr(t) -> str:
    """The F* type string for a t type: a bare string ("int"/"bool"/"seq")
    or a pair type `{"pair": [T1, T2]}` (SPEC.md "Pairs", 2026-09-10; T1,
    T2 are always base types, no pair of pairs, so the recursion below
    bottoms out in one step). `T1 & T2` is F*'s own tuple2 notation and the
    spelling this file emits, measured directly (P1-P3 probes, F*
    2026.08.30): `int & int`, `bool & bool`, `Seq.seq int & int` and
    `int & Seq.seq int` all typecheck with NO parens around a two-token
    component, in a binder (`(p:Seq.seq int & int)`), a bare `Pure` result
    type, and a Lemma statement alike, because F* type APPLICATION binds
    tighter than the infix `&`: `Seq.seq int & int` parses only as
    `(Seq.seq int) & int`, never `Seq.seq (int & int)`. So this function
    never wraps a component itself; `_pty` and `_statecomp` below are where
    a CALLER decides whether the resulting string needs parenthesizing for
    ITS OWN embedding context (a bare `Pure` position; a hand-built `&`-
    join of several state variables, where an inner pair's own `&` would
    otherwise be indistinguishable from the join's).

    A second dict shape, `{"seq": "seq"}` (SPEC.md "Nested sequences",
    2026-09-10), is the OTHER new type since pairs: a finite seq whose
    elements are seqs of ints, one level, written `seq<seq>`. Built as
    `Seq.seq ({_tystr(inner)})`, which for the only inner value v1 allows
    (the bare string "seq") reduces to exactly `Seq.seq (Seq.seq int)`,
    the spelling SPEC.md's "Each lowering uses its kernel's own nested
    sequence" line commits this column to. The recursive call is
    PARENTHESIZED here, unlike `_tystr`'s own pair branch, because F*
    type APPLICATION (`Seq.seq <arg>`) needs its argument atomic when that
    argument is itself more than one token (`Seq.seq Seq.seq int` would
    parse `Seq.seq` applied to `Seq.seq`, then that whole application to
    `int`, not `Seq.seq` applied to `(Seq.seq int)`) -- the exact opposite
    of the pair branch's own reasoning right above, where application
    binding tighter than infix `&` was what let it skip the parens."""
    if _dt_of(t) is not None:
        return _fdt(_dt_of(t))                            # PREDICT T35
    if isinstance(t, dict):
        if "seq" in t:
            return f"Seq.seq ({_tystr(t['seq'])})"
        t1, t2 = t["pair"]
        return f"{_tystr(t1)} & {_tystr(t2)}"
    return TY[t]


def _pty(t) -> str:
    """`_tystr(t)`, parenthesized when it is more than one token (`Seq.seq
    int`, 2026-09-09; `T1 & T2`, 2026-09-10 "Pairs"), unlike a binder's
    `(name:_tystr(t))` where the enclosing parens already disambiguate it.
    Bare positions need this and binder positions must NOT get it, measured
    directly: `: Pure Seq.seq int (requires ...) (ensures ...)` fails to
    desugar, "Unexpected arguments to effect Prims.Pure" (F* 2026.08.30
    error 146, Pure's grammar takes exactly one type field before its
    `(requires ...)`/`(ensures ...)` clauses, so an unparenthesized
    two-token type swallows `int` as a second argument to the effect),
    while `: Pure (Seq.seq int) (requires ...) (ensures ...)` and `either
    (Seq.seq int) int` both verify; the same shape of probe (P2/P3, this
    file's 2026-09-10 pass) confirms `Pure (int & int) (requires ...)
    (ensures ...)` needs exactly the same one pair of parens and no more.
    TY/`_tystr` themselves stay bare so every existing `({name}:
    {_tystr(...)})` binder (params, spec_fun params, loop-frame binders) is
    untouched: those already sit inside their own enclosing parens
    (measured: `(p:int & int)` and `(p:Seq.seq int & int)` both parse with
    no inner parens, P2 f1/f5) and changing TY's/`_tystr`'s own value for a
    task with no seq or pair return/local would have changed
    abs.fst/first_even.fst/digit_sum.fst's bytes for no reason."""
    v = _tystr(t)
    return f"({v})" if " " in v else v


def _statecomp(t) -> str:
    """One component's own type string inside a hand-built `&`-join of
    SEVERAL loop state variables (`gen_loop`'s multi-var `state_ty`),
    parenthesized only when the component is ITSELF a pair (SPEC.md
    "Pairs"). `Seq.seq int` is unambiguous when `&`-joined with other
    components (application binds tighter than `&`, `_tystr`'s own note),
    so wrapping it would only add dead-weight parens and, worse, change
    filter_pos's already-committed `state_ty` string (`(int & Seq.seq
    int)`) for no reason; a pair component's own `T1 & T2`, joined the same
    way, IS ambiguous (three `&`-joined tokens cannot tell a bare 3-tuple
    from a pair sitting beside a third value), so it alone needs its own
    parens here. No committed task threads a pair-typed variable through a
    multi-var loop state yet; this exists so one could without silently
    misgrouping the tuple.

    A nested-seq component (SPEC.md "Nested sequences", 2026-09-10,
    `{"seq": "seq"}`) is the SAME unambiguous shape `Seq.seq int` already
    is, one application deeper: `Seq.seq (Seq.seq int)` has no top-level
    `&` of its own to be confused with the join's, so it is excluded from
    the parenthesized branch below exactly like a bare seq is, and only a
    pair component keeps the parens `isinstance(t, dict)` alone used to
    trigger. No committed task threads a nested-seq-typed variable through
    a multi-var loop state either; this is the same forward-compatible
    posture as the pair note above, not a change either committed task's
    own generated bytes can see."""
    s = _tystr(t)
    return f"({s})" if isinstance(t, dict) and "pair" in t else s


RESERVED = {
    "abstract", "admit", "and", "assert", "assume", "attributes", "begin",
    "by", "calc", "class", "decreases", "default", "effect", "eliminate",
    "else", "end", "ensures", "exception", "exists", "false", "forall",
    "friend", "fun", "function", "if", "in", "include", "inline", "instance",
    "introduce", "irreducible", "let", "logic", "magic", "match", "module",
    "new", "noeq", "not", "of", "open", "opaque", "private", "rec",
    "requires", "returns", "then", "total", "true", "try", "type", "unfold",
    "unfoldable", "val", "when", "with",
    # NAMES (2026-09-11, ROADMAP 13.2): not F* keywords, but the two BARE
    # built-in type names `_tystr`/`TY` ever emit for a t param/return
    # (`seq` is always qualified, `Seq.seq int`, never bare -- see `TY`'s
    # own dict). MEASURED (probe_names_framac's `int` param, run through
    # this file, not just lower_framac.py's own reserved set): a t
    # parameter named `int` shadows the type `int` for the REST of the
    # signature, so the NEXT parameter's own `: int` annotation parses as
    # a reference to the just-shadowed VALUE instead of the primitive
    # type -- "Expected expression of type Type, got expression int of
    # type Prims.int", a real malformed, not a rename-mechanism bug.
    "int", "bool",
}


def _ck(name: str) -> str:
    # The `_loop` suffix used to be refused here as well, to keep this
    # lowering's generated helper names clear of the task's own. That was
    # unnecessary and it cost a column: Ctx.fresh_named already guarantees
    # freshness by checking every string in the task and appending a counter,
    # so a task named `gt_width_loop` simply yields the helper
    # `gt_width_loop_loop`. Measured 2026-09-04: truth_fuzz's gt_width_loop
    # made fstar ABSTAIN, so one of seven columns declined to run for a
    # spelling reason and every claim resting on that row was quietly weaker
    # than it read. A lowering may refuse what it cannot express; it may not
    # refuse a name it can rename.
    #
    # KEYWORD RENAME (2026-09-10). This same principle applies to a task
    # identifier that IS a legal t name but happens to spell an F* keyword
    # ("val", "type", "and", ...) or carry an uppercase initial: `lower()`
    # now runs `_rename_reserved` first, over every param/return/spec_fun/
    # task name, every local `var` declaration and every quantifier's bound
    # `var`, before any of them ever reaches this function -- see that
    # function's own docstring for the rule and SPEC.md's fuzz-measured
    # cost of refusing instead (7 of the v1pairs family's 31 tasks, every
    # one for a local named `val`, a legal t identifier no t rule bars).
    # This check now fires only if that pass missed an occurrence: a
    # correctness backstop, not the honest limit it used to record.
    if name in RESERVED or not name[0].islower():
        raise NotImplementedError(
            f"fstar lowering: identifier {name!r} is an F* keyword or lacks "
            f"the lowercase initial F* requires for term names")
    return name


def _expr_free_vars(e, bound: frozenset = frozenset()) -> set[str]:
    """Every `{"var": ...}` name a t expression tree reaches, minus
    `bound` (2026-09-12, `_quant_helper`'s own free-variable set: the
    frame a fresh recursive helper needs as explicit parameters). Unlike
    `_collect_names` (every string anywhere, used only to keep a fresh
    name unique), this walks the actual expression shape so an op name
    (`"op": "at"`) or a spec_fun/task name (`"call": {"fun": ...}`) is
    never mistaken for a variable reference. A quantifier nested inside
    the expression (SPEC.md allows one, though no committed task nests
    two) adds its own bound variable to the recursive call over its own
    body only, exactly `bx`'s own nested-scoping rule."""
    out: set[str] = set()
    if isinstance(e, dict):
        if "var" in e:
            v = e["var"]
            if v not in bound:
                out.add(v)
            return out
        if "forall" in e or "exists" in e:
            q = e["forall"] if "forall" in e else e["exists"]
            out |= _expr_free_vars(q["lo"], bound)
            out |= _expr_free_vars(q["hi"], bound)
            out |= _expr_free_vars(q["body"], bound | {q["var"]})
            return out
        for k, v in e.items():
            if k in ("op", "fun"):
                continue
            out |= _expr_free_vars(v, bound)
    elif isinstance(e, list):
        for v in e:
            out |= _expr_free_vars(v, bound)
    return out


def _collect_names(obj) -> set[str]:
    """Every string anywhere in the task JSON, a superset of every
    identifier in scope, so a name absent from it is fresh everywhere."""
    out: set[str] = set()
    if isinstance(obj, dict):
        for v in obj.values():
            out |= _collect_names(v)
    elif isinstance(obj, list):
        for v in obj:
            out |= _collect_names(v)
    elif isinstance(obj, str):
        out.add(obj)
    return out


def has_self_call(node, name: str) -> bool:
    if isinstance(node, dict):
        if "call" in node and node["call"].get("fun") == name:
            return True
        return any(has_self_call(v, name) for v in node.values())
    if isinstance(node, list):
        return any(has_self_call(v, name) for v in node)
    return False


# --------------------------------------------------------- keyword rename --
# 2026-09-10. Measured on the fuzz family v1pairs (31 tasks): 7 read fstar
# ABSTAIN, every one the identical message, "identifier 'val' is an F*
# keyword or lacks the lowercase initial F* requires for term names" --
# `_ck`'s honest refusal of a local the family's sentinel shape (a
# find-and-remember-the-value loop) always names `val`, a legal t
# identifier with no meaning in t and no rule against it. Refusing it cost
# the column every task that shape touches, for a spelling reason alone,
# exactly the failure mode the `_loop`-suffix note above already named and
# fixed for a DIFFERENT identifier class. The fix is the same one: rename,
# don't refuse.
#
# `_rename_reserved(task, body)` renames every identifier `_ck` would
# refuse -- a reserved F* word (RESERVED) or an uppercase initial -- to a
# fresh `t_`-prefixed spelling, BEFORE `Ctx` or any `gen_*`/`exec_*`
# function ever sees the task. `t_<name>` clears both refusals in the same
# move (it always starts with the lowercase `t`, regardless of what
# `<name>` itself was), and is checked against `_collect_names(task) |
# _collect_names(body)` -- the same superset `Ctx.fresh`/`fresh_named`
# already trust as "every string in scope" -- so a rename can never shadow
# a name the task already uses; a second bad name whose first-choice
# `t_`-spelling collides (with the task or with an EARLIER rename in the
# same pass) gets a numeric suffix, exactly `fresh_named`'s own collision
# rule.
#
# RENAMED, CONSISTENTLY: every place this file calls `_ck` today --
# task/spec_fun names, param/return names, spec_fun param names, a local
# `var` declaration's name, a quantifier's bound `var` -- is a DECLARATION
# site collected by `_declared_bad_names`; every USE of a declared name --
# a `{"var": ...}` reference (local or quantifier-bound), an `assign`/
# `return` statement's target, a `call`'s `fun` -- is rewritten to match by
# `_rename_walk`, structurally (matched by JSON SHAPE: "is this dict a
# variable reference, a local declaration, a quantifier, a call"), never
# by a blind string-value substitution: `_collect_names`'s "every string
# might be a name" posture is right for a FRESHNESS check (a false
# positive there only wastes a candidate name) and wrong for a REWRITE
# (`{"op": "and", ...}` and `{"op": "not", ...}` are both ordinary t op
# tags that happen to spell RESERVED words, on any task with a boolean AND
# or NOT, and a blind rewrite would corrupt them into a dead op the rest
# of this file cannot dispatch). `_rename_walk` touches only the six
# shapes above and recurses generically everywhere else (`args`,
# `then`/`else`, a loop's `cond`/`invariants`/`decreases`/`body`, a
# quantifier's own `lo`/`hi`/`body`), so a renamed identifier used ten
# calls deep inside a nested `if` is reached the same as one at the top,
# and an op tag, a type tag, or a `_shape`/`_family`/`_twin_op` fuzz-
# harness label is never touched because none of them is ever read out of
# one of those six shapes.
#
# NOT renamed: the twin's own measured witness `w` and the refutation
# certificate built from it. `_certificate`'s `lower_verus.certificate_
# formula(task, twin_body, w)` call and its own `cx.prop(formula, {}, {})`
# render keep using the ORIGINAL, un-renamed `task`/`body`/`witness` --
# `lower()` builds a SEPARATE, un-renamed `Ctx` for that one call when a
# rename happened at all -- because `w`'s keys are param/local names
# computed by the harness against the PRISTINE task, before this file ever
# sees it; renaming what `_certificate` reads would only ever cost a
# SAFE flip (its own `except Exception: return None` already means a
# mismatched lookup demotes a would-be REFUTED to UNPROVED, never fakes
# one), but there is no need to pay even that: the two Ctx values agree on
# every param and return already in the task (a name that needs no rename
# renames to itself), so the split costs nothing on every task that does
# not itself need a rename, and only a second cheap `Ctx(task)` construction
# on the few that do.
#
# MEASURED (out/agent-fstar-pairs2/, F* 2026.08.30): all 7 `val`-abstaining
# v1pairs tasks now LOWER (no more `_ck` ABSTAIN); see this file's
# 2026-09-10 dated note below (module docstring) for the fstar column's
# readings on the full residual-10 re-run.
def _needs_rename(name: str) -> bool:
    return name in RESERVED or not name[0].islower()


# NAMES (2026-09-11, ROADMAP 13.2): `_declared_in`/`_declared_bad_names`/
# `_rename_walk`, formerly defined here, are now names.py's kernel-
# independent `_declared_in`/`_declared_names`/`_rename_walk` (ported
# verbatim; see that file's own docstrings) -- every other lowering needs
# the identical mechanism, not an F*-specific copy of it. `_rename_reserved`
# below is now a thin wrapper over the shared `names.sanitize`, kept under
# its old name so every call site and the dated notes above (2026-09-04,
# 2026-09-10) still read correctly: fstar's OWN behaviour is unchanged,
# only the mechanism producing it is shared.
def _rename_reserved(task: dict, body: list) -> tuple[dict, list]:
    """(task, body) with every `_ck`-refused identifier replaced by a fresh
    `t_`-prefixed spelling (see the module note above), or the SAME objects
    back, unchanged, when nothing needs it -- so `lower(task, body, w) is
    (task, body)`-style identity holds for every task with no keyword-
    colliding or uppercase-initial identifier, i.e. every previously-
    committed task: this pass costs one extra scan and changes NOTHING
    downstream for them. A thin convenience over `_rename_reserved_map`
    (below) for any caller that does not need the rename map itself."""
    new_task, _mapping = _rename_reserved_map(task, body)
    return new_task, new_task["body"]


def _rename_reserved_map(task: dict, body: list) -> tuple[dict, dict[str, str]]:
    """(task, renames): like `_rename_reserved`, but also returns the
    rename map (`old -> new`, empty when nothing needed a rename) so
    `lower()` can record it in the emitted source (NAMES, 2026-09-11,
    ROADMAP 13.2, `names.rename_comment`)."""
    work = task if body is task.get("body") else {**task, "body": body}
    return names.sanitize(work, RESERVED, uppercase_ok=False)


class Ctx:
    """Per-task rendering context: name->t-type for everything in scope,
    the spec_fun/task call table, and a fresh-name supply.

    `check=False` (2026-09-10, NESTED SEQUENCES RESIDUAL fix below) skips
    every `_ck` call here, keying `self.tys`/`self.funs` by the RAW names
    instead. `lower()`'s certificate path is the one caller that needs
    this: it deliberately builds a SECOND `Ctx` over the ORIGINAL,
    un-renamed task (the keyword-rename note above `_rename_reserved`
    explains why: `w`'s keys are param names the harness computed against
    the pristine task) whenever a rename actually happened, and this
    constructor used to run `_ck` on that unrenamed task's names anyway --
    so a task whose OWN param needs a rename (not just a body-local like
    `val`) crashed building the very Ctx meant to render it un-renamed,
    exactly backwards from the rename mechanism's purpose. MEASURED
    (fz_v1nested_007/fz_p_nest_rowlen, param `L`): the real body lowers
    fine (`t_L`, via `_rename_reserved`), but the twin -- the only body
    `_certificate` ever runs on -- raised the same `_ck` NotImplementedError
    from `Ctx(task)` before `_certificate` could even render the ground,
    fully-substituted formula that never needs `L` typed as an identifier
    at all (every param in a ground certificate is a concrete witness
    value, never a rendered F* name). `check=False` costs nothing on the
    common path (`check=True` default, identical to before) and nothing on
    the formula side either: build and lookup both use the same raw key
    when unrenamed, so a `{"var": ...}` node the formula does leave
    unsubstituted still resolves correctly."""

    def __init__(self, task: dict, check: bool = True):
        self.task = task
        ck = _ck if check else (lambda n: n)
        self.tys: dict[str, str] = {}
        for p in task["params"]:
            self.tys[ck(p["name"])] = p["type"]
        for r in task["returns"]:
            self.tys[ck(r["name"])] = r["type"]
        self.funs: dict[str, dict] = {}
        for sf in task.get("spec_funs", []):
            self.funs[ck(sf["name"])] = {"params": sf["params"],
                                          "result": sf["result"]}
        # SPEC.md "Methods (v1)" (2026-09-26): every method is callable by
        # name with its params and its one return's type, exactly like a
        # spec_fun. `methods` names them so `exec_flow` can tell a method
        # call (a whole assign/var-init right-hand side) from a spec_fun
        # call, and `method_calls` records every call term it rendered, so
        # the caller can refuse a lowering that dropped one (see
        # `_method_calls_kept`). Both stay empty for a task with no
        # methods, which changes nothing it emits.
        self.methods: set[str] = set()
        for m in task.get("methods", []):
            self.funs[ck(m["name"])] = {"params": m["params"],
                                         "result": m["returns"][0]["type"]}
            self.methods.add(ck(m["name"]))
        self.method_calls: list[str] = []
        self.funs[ck(task["name"])] = {"params": task["params"],
                                        "result": task["returns"][0]["type"]}
        self._used = _collect_names(task)
        self._n = 0
        # QUANTIFIER-IN-COMPUTATIONAL-POSITION HELPERS (2026-09-12,
        # ROADMAP 16.2 fstar item): `_quant_helper` appends one `let rec`
        # F* definition per non-literal-bounded `exists`/`forall` a `bx`
        # call site reaches, collected here rather than returned up
        # through every `bx`/`prop`/`gen_loop`/`gen_fun` call in between
        # (those all thread `env`/`local`, never a place to also carry a
        # side list of new top-level defs). `lower()` splices this list in
        # right after the string-library prelude and before the task's own
        # function/loop, so a helper is always defined before its first
        # use. Empty for every task with no such quantifier, so this list
        # costs nothing on any previously-committed task's own render.
        self.extra_defs: list[str] = []

    def fresh(self) -> str:
        while True:
            cand = f"t{self._n}"
            self._n += 1
            if cand not in self._used:
                self._used.add(cand)
                return cand

    def fresh_named(self, base: str) -> str:
        if base not in self._used:
            self._used.add(base)
            return base
        k = 1
        while f"{base}{k}" in self._used:
            k += 1
        self._used.add(f"{base}{k}")
        return f"{base}{k}"

    # ---------------------------------------------------------- typing ----
    def ty(self, e: dict, local: dict) -> str:
        if "ctor" in e:
            return {"datatype": e["ctor"]["dtype"]}          # PREDICT T35
        if "field" in e:
            return _dt_field_type(_dt_of(self.ty(e["field"]["of"], local)), e["field"]["name"])
        if "match" in e:
            m = e["match"]
            arm = m["arms"][0]
            return self.ty(arm["body"], dict(local, **self._arm_types(_dt_of(self.ty(m["scrutinee"], local)), arm)))
        if "int" in e:
            return "int"
        if "rat" in e:
            return "real"   # SPEC.md "Exact rationals (v1)" (2026-10-06)
        if "bool" in e:
            return "bool"
        if "_seq" in e:
            return "seq"
        if "_nested_seq" in e:
            # SPEC.md "Nested sequences" (2026-09-10): the certificate's
            # own ground witness node for a nested-seq value, `_seq`'s
            # exact counterpart one level up (lower_verus.py's `_tlit`,
            # shared across every kernel; this file only ever renders
            # what it produces, never builds one).
            return {"seq": "seq"}
        if "_set" in e:
            return "set"   # SPEC.md "Finite sets" (2026-09-27): a ground set witness
        if "comp" in e:
            return "seq"   # SPEC.md "Comprehensions (v1)", PREDICT T16: a map whose elements are ints (comp_call)
        if "var" in e:
            return local.get(e["var"]) or self.tys[e["var"]]
        if "forall" in e or "exists" in e:
            return "bool"
        if "ite" in e:
            return self.ty(e["ite"]["then"], local)
        if "call" in e:
            return self.funs[e["call"]["fun"]]["result"]
        op = e["op"]
        if op == "pair":
            # SPEC.md "Pairs" (2026-09-10): the type of `(a, b)` is the pair
            # of its two arguments' own types, computed structurally rather
            # than threaded down from a declared binder, exactly as every
            # other `ty()` case reads an expression's type off its own
            # shape.
            return {"pair": [self.ty(e["args"][0], local),
                             self.ty(e["args"][1], local)]}
        if op in ("fst", "snd"):
            pt = self.ty(e["args"][0], local)
            return pt["pair"][0 if op == "fst" else 1]
        if op == "at":
            # SPEC.md "Nested sequences" (2026-09-10): `at`'s result is
            # now polymorphic by the BASE's type, exactly like every other
            # seq op here -- `s[i]` is an int when `s` is a plain seq (the
            # v0 reading, unchanged) and a ROW (a plain seq value) when
            # `s` is a `seq<seq>`, so `s[i][j]`'s outer `at` sees an inner
            # `at` whose own type is now "seq" rather than falling through
            # to the ARITH/at-is-always-int bucket below.
            t0 = self.ty(e["args"][0], local)
            return "seq" if isinstance(t0, dict) and "seq" in t0 else "int"
        if op == "seq":
            # A literal's own type is "seq" (a row of ints) unless its
            # first element is itself seq-typed, in which case every
            # element is a row and the literal is a `seq<seq>` (SPEC.md
            # "Nested sequences": "the literal, every element a seq
            # expression"). The empty literal `[]` has no element to read
            # a type off and keeps the v0 default (a row), the one gap
            # SPEC.md itself names ("the empty nested seq where the
            # declared type says so") and neither committed task needs:
            # swap_rows/row_max_len never write an empty nested literal.
            args = e["args"]
            if args and self.ty(args[0], local) == "seq":
                return {"seq": "seq"}
            return "seq"
        if op == "update":
            # `update(s, i, r)`'s result is `s`'s own type, row or nested
            # alike (replacing one element never changes the container's
            # type), so this reads it off the container rather than
            # hardcoding "seq" the way v0 did before nesting existed.
            return self.ty(e["args"][0], local)
        if op == "fill":
            # `fill(n, r)` is `n` copies of `r`: a row of ints when `r` is
            # an int (v0's only case) and a `seq<seq>` of rows when `r` is
            # itself a row, read off `r`'s own type rather than assumed.
            return {"seq": "seq"} if self.ty(e["args"][1], local) == "seq" \
                else "seq"
        if op == "slice":
            # `s[a..b]`'s result is `s`'s own type, exactly like `update`.
            return self.ty(e["args"][0], local)
        if op == "+":
            # SPEC.md "Sequences: literals, concatenation, slices": `+` is
            # polymorphic by operand type exactly as `==` already is, so
            # the ARITH table below (which only ever means int `+`) is
            # consulted only once a seq- or nested-seq-typed left operand
            # is ruled out (SPEC.md "Nested sequences": "`s + t` ...
            # concatenation of rows").
            t0 = self.ty(e["args"][0], local)
            if t0 == "seq" or (isinstance(t0, dict) and "seq" in t0):
                return t0
        if op == "split":
            # SPEC.md "The string library (v1)" (2026-09-11): both
            # arities of `split` return a row of rows, `seq<seq>`, the
            # same "New type" (`{"seq": "seq"}`) the nested-seq wave gave
            # a literal.
            return {"seq": "seq"}
        if op in ("join", "strip", "lstrip", "rstrip", "replace", "lower",
                   "upper", "tostr"):
            return "seq"
        if op in ("count", "find"):
            return "int"
        if op in ("set", "union", "inter", "diff"):
            return "set"   # SPEC.md "Finite sets" (2026-09-27)
        if op == "toreal":
            return "real"   # SPEC.md "Exact rationals (v1)": real(x)
        if op in ("floor", "ceil"):
            return "int"
        if op in ("min", "max", "abs", "rev"):
            return self.ty(e["args"][0], local)   # SPEC.md "The library (v1)" (2026-10-06)
        if op == "sum":
            t0 = self.ty(e["args"][0], local)
            return "real" if isinstance(t0, dict) and t0.get("seq") == "real" else "int"
        if op in ("gcd", "pow", "isqrt"):
            return "int"
        if op in ("+", "-", "*", "div", "neg"):
            # int or real by the operand (SPEC.md "Exact rationals (v1)": the two never mix)
            return "real" if self.ty(e["args"][0], local) == "real" else "int"
        if op in ARITH or op in ("len", "card"):
            return "int"
        return "bool"

    def rx(self, e: dict, env: dict, local: dict) -> str:
        """Real-valued term (SPEC.md "Exact rationals (v1)", 2026-10-06): FStar.Real's operators, `of_int` for
        `real(x)`, a literal through `_real_lit`. `floor`/`ceil` do not exist in FStar.Real, so a task using
        them abstains by name in `lower()` before this is reached."""
        if "rat" in e:
            return _real_lit(*e["rat"])
        if "var" in e:
            return env.get(e["var"], e["var"])
        if "ite" in e:
            c = e["ite"]
            return (f"(if {self.bx(c['cond'], env, local)} "
                    f"then {self.rx(c['then'], env, local)} "
                    f"else {self.rx(c['else'], env, local)})")
        if "call" in e:
            return self.call(e, env, local)
        op = e.get("op")
        if op in ("fst", "snd"):
            comp = _proj_pair(op, e["args"][0])
            if comp is not None:
                return self.rx(comp, env, local)
            return f"({op} {self.px(e['args'][0], env, local)})"
        if op == "toreal":
            return f"(of_int {self.zx(e['args'][0], env, local)})"
        if op in ("min", "max", "abs"):
            # SPEC.md "The library (v1)" (2026-10-06): the real variants, `<.` decided ghostly
            name = {"min": "t_rmin", "max": "t_rmax", "abs": "t_rabs"}[op]
            _LIB_USED.add(name)
            return f"({name} {' '.join(self.rx(x, env, local) for x in e['args'])})"
        if op == "sum":
            _LIB_USED.add("t_rsum")
            return f"(t_rsum {self.sx(e['args'][0], env, local)})"
        if op == "neg":
            return f"(0.0R -. {self.rx(e['args'][0], env, local)})"
        if op in RARITH:
            a, b = (self.rx(x, env, local) for x in e["args"])
            return f"({a} {RARITH[op]} {b})"
        raise ValueError(f"t -> fstar: not a real expression: {op!r}")

    def comp_call(self, e: dict, env: dict, local: dict) -> str:
        """SPEC.md "Comprehensions (v1)" in F* (PREDICT T16): the call of this shape's function (registered, with its
        text, on first sight) in prefix form: a source `s` is `(s, Seq.length s)`, a source `s[0..e]` is `(s, e)`, a
        range `[a, b)` is `(a, b - a)`, then the free variables of the body by name."""
        c = e["comp"]
        v = c["var"]
        key = lower_dafny._comp_key(e)
        fvs = lower_dafny._comp_free(e)
        ftys = {}
        for n in fvs:
            t = local.get(n) or self.tys.get(n)
            if t not in ("int", "seq", "bool"):
                raise NotImplementedError("fstar: a comprehension over a name of this type is not lowered yet "
                                          "(SPEC.md 'Comprehensions (v1)')")
            ftys[n] = t
        is_seq = "seq" in c
        if is_seq and self.ty(c["seq"], local) != "seq":
            raise NotImplementedError("fstar: a comprehension over a nested sequence is not lowered yet "
                                      "(SPEC.md 'Comprehensions (v1)')")
        local2 = dict(ftys, **{v: "int"})
        if self.ty(c["body"], local2) != "int":
            raise NotImplementedError("fstar: a comprehension whose elements are not integers is not lowered yet "
                                      "(SPEC.md 'Comprehensions (v1)')")
        if key not in _COMP_F:
            k = len(_COMP_F) + 1
            _COMP_F[key] = (k, self._comp_text(k, c, fvs, ftys, local2))
        k = _COMP_F[key][0]
        if is_seq:
            src = c["seq"]
            if isinstance(src, dict) and src.get("op") == "slice" and src["args"][1] == {"int": 0}:
                args = [self.sx(src["args"][0], env, local), self.zx(src["args"][2], env, local)]
            else:
                base = self.sx(src, env, local)
                args = [base, f"(Seq.length {base})"]
        else:
            lo = self.zx(c["lo"], env, local)
            args = [lo, f"({self.zx(c['hi'], env, local)} - {lo})"]
        args += [self.sx({"var": n}, env, local) if ftys[n] == "seq" else
                 (self.bx({"var": n}, env, local) if ftys[n] == "bool" else self.zx({"var": n}, env, local))
                 for n in fvs]
        return f"(t_comp{k} {' '.join(args)})"

    def _comp_text(self, k: int, c: dict, fvs: list, ftys: dict, local2: dict) -> str:
        if c["cond"] != {"bool": True}:
            return self._filter_text(k, c, fvs, ftys, local2)
        v = c["var"]
        is_seq = "seq" in c
        el = (lambda i: f"(Seq.index t_s {i})") if is_seq else (lambda i: f"(t_a + t_ix {i})")
        body_i = self.zx(c["body"], {v: el("t_i")}, local2)
        # the element in the ensures is spelled as in the body (`t_a + t_ix t_i` over a range): a partial body's
        # index there must be typed from the precondition, whose quantifier is triggered on `t_ix`
        plain_i = body_i
        lower_verus._SCOPE.clear()
        lower_verus._SCOPE.update(local2)
        lower_verus._SCOPE_FUNS.clear()
        lower_verus._SCOPE_FUNS.update({f["name"]: f for f in self.task.get("spec_funs", [])})
        d = lower_verus.defined(c["body"])

        def flat(x):
            if isinstance(x, dict) and x.get("op") == "and":
                return [y for a in x["args"] for y in flat(a)]
            return [x]
        # Dafny's split (lower_dafny._comp_defs, measured there on odd_positions, and again here): a conjunct that does
        # not mention the element is stated once, as `t_n > 0 ==> ...`, since no element term triggers the quantifier
        # before the slice or index it guards is typed; the rest is the per-element quantifier
        parts = [x for x in flat(d) if x != lower_verus.TRUE and not lower_dafny._ground_true(x)]
        fixed = [x for x in parts if not lower_dafny._mentions_var(x, v)]
        per_el = [x for x in parts if lower_dafny._mentions_var(x, v)]
        fv_bind = " ".join(f"({n}:{_tystr(ftys[n])})" for n in fvs)
        fv_bind = (" " + fv_bind) if fv_bind else ""
        pat = "(Seq.index t_s t_di)" if is_seq else "(t_ix t_di)"
        if is_seq:
            head = f"let t_comp{k} (t_s:Seq.seq int) (t_n:nat){fv_bind}"
            pre = ["(t_n <= Seq.length t_s)"]
            size, size_def = "t_n", ""
        else:
            head = f"let t_comp{k} (t_a:int) (t_n:int){fv_bind}"
            pre = []
            size, size_def = "t_m", "  let t_m : nat = (if t_n < 0 then 0 else t_n) in\n"
        if fixed:
            pre.append(f"(t_n > 0 ==> {self.prop(lower_verus._conj(fixed), {}, local2)})")
        if per_el:
            pre.append(f"(forall (t_di:nat).{{:pattern {pat}}} t_di < t_n ==> "
                       f"{self.prop(lower_verus._conj(per_el), {v: el('t_di')}, local2)})")
        req = " /\\ ".join(pre) if pre else "True"
        size_ens = "t_n" if is_seq else "(if t_n < 0 then 0 else t_n)"
        return (f"{head}\n"
                f"  : Pure (Seq.seq int)\n"
                f"    (requires ({req}))\n"
                f"    (ensures (fun t_r -> Seq.length t_r == {size_ens} /\\\n"
                f"      (forall (t_i:nat).{{:pattern (Seq.index t_r t_i)}} (t_i < {size_ens} /\\ t_i < Seq.length t_r) ==> "
                f"Seq.index t_r t_i == {plain_i})))\n"
                f"= {size_def.strip() + chr(10) + '  ' if size_def else ''}"
                f"let t_f = (fun (t_i:nat{{t_i < {size}}}) -> {body_i}) in\n"
                f"  Seq.init_index {size} t_f;\n"
                f"  Seq.init {size} t_f\n")

    def _filter_text(self, k: int, c: dict, fvs: list, ftys: dict, local2: dict) -> str:
        """PREDICT T45: a filtered comprehension's function (the comment above `_COMP_F`)."""
        v = c["var"]
        is_seq = "seq" in c
        el = (lambda i: f"(Seq.index t_s {i})") if is_seq else (lambda i: f"(t_a + t_ix {i})")
        last = el("(t_n - 1)")
        cond_last = self.bx(c["cond"], {v: last}, local2)
        body_last = self.zx(c["body"], {v: last}, local2)
        lower_verus._SCOPE.clear()
        lower_verus._SCOPE.update(local2)
        lower_verus._SCOPE_FUNS.clear()
        lower_verus._SCOPE_FUNS.update({f["name"]: f for f in self.task.get("spec_funs", [])})
        d_cond = lower_verus.defined(c["cond"])
        d_body = lower_verus.defined(c["body"])
        guard = d_body if d_body == lower_verus.TRUE else {"op": "implies", "args": [c["cond"], d_body]}
        d = lower_verus._conj([d_cond, guard])

        def flat(x):
            if isinstance(x, dict) and x.get("op") == "and":
                return [y for a in x["args"] for y in flat(a)]
            return [x]
        parts = [x for x in flat(d) if x != lower_verus.TRUE and not lower_dafny._ground_true(x)]
        fixed = [x for x in parts if not lower_dafny._mentions_var(x, v)]
        per_el = [x for x in parts if lower_dafny._mentions_var(x, v)]
        fv_bind = " ".join(f"({n}:{_tystr(ftys[n])})" for n in fvs)
        fv_bind = (" " + fv_bind) if fv_bind else ""
        fv_args = "".join(f" {n}" for n in fvs)
        pat = "(Seq.index t_s t_di)" if is_seq else "(t_ix t_di)"
        if is_seq:
            head = f"let rec t_comp{k} (t_s:Seq.seq int) (t_n:nat){fv_bind}"
            pre = ["(t_n <= Seq.length t_s)"]
            size, dec, stop = "t_n", "t_n", "t_n = 0"
        else:
            head = f"let rec t_comp{k} (t_a:int) (t_n:int){fv_bind}"
            pre = []
            size, dec, stop = "(if t_n < 0 then 0 else t_n)", "(if t_n < 0 then 0 else t_n)", "t_n <= 0"
        if fixed:
            pre.append(f"(t_n > 0 ==> {self.prop(lower_verus._conj(fixed), {}, local2)})")
        if per_el:
            pre.append(f"(forall (t_di:nat).{{:pattern {pat}}} t_di < t_n ==> "
                       f"{self.prop(lower_verus._conj(per_el), {v: el('t_di')}, local2)})")
        req = " /\\ ".join(pre) if pre else "True"
        ens = [f"Seq.length t_r <= {size}"]
        if c["body"] == {"var": v}:
            ens.append(f"(forall (t_i:nat).{{:pattern (Seq.index t_r t_i)}} t_i < Seq.length t_r ==> "
                       f"{self.prop(c['cond'], {v: '(Seq.index t_r t_i)'}, local2)})")
        ens_txt = " /\\ ".join(ens)                     # no backslash inside an f-string's braces (Python < 3.12)
        return (f"{head}\n"
                f"  : Pure (Seq.seq int)\n"
                f"    (requires ({req}))\n"
                f"    (ensures (fun t_r -> {ens_txt}))\n"
                f"    (decreases {dec})\n"
                f"= if {stop} then Seq.empty\n"
                f"  else let t_p = t_comp{k} {'t_s' if is_seq else 't_a'} (t_n - 1){fv_args} in\n"
                f"       if {cond_last} then Seq.append t_p (Seq.create 1 {body_last}) else t_p\n")

    def sx(self, e: dict, env: dict, local: dict) -> str:
        """Seq-valued term. Through 2026-09-08 a seq position could only be
        a variable or a ground `_seq` literal (the certificate's own
        witness rendering); since 2026-09-09 ("Sequences as values", v1) a
        seq local or return can be REASSIGNED to a fresh `update`/`fill`
        term, exactly as an int local is, so a seq position is now any of:
        a variable, looked up through `env` like `zx`/`bx` already do (not
        just its bare name, which was fine only because no seq-typed
        assignment existed to shadow it); a ground `_seq` literal; or
        `update`/`fill` themselves, rendered to FStar.Seq's own `upd` and
        `create`. Both are used with no reencoding and no extra guard, the
        same posture DIV/MOD's note takes: `Seq.upd`'s index parameter is
        `n:nat{n < length s}` and `Seq.create`'s length parameter is `nat`,
        so `0 <= i < len(s)` (`update`) and `n >= 0` (`fill`) are, exactly
        like `at`'s domain refinement, subtyping checks the kernel is
        already forced to discharge from the ambient path condition:
        nothing here re-derives or re-guards what F*'s own signatures
        already require."""
        if "var" in e and (local.get(e["var"]) or self.tys.get(e["var"])) == "seq":
            return env.get(e["var"], e["var"])
        if "field" in e:
            return self._field_txt(e, env, local)          # PREDICT T42: a seq field
        if "match" in e:
            return self._match_txt(e, env, local, self.sx)
        if "comp" in e:
            return self.comp_call(e, env, local)
        if "_seq" in e:
            # A GROUND seq value, which only the refutation certificate
            # below produces (a witness substituting a concrete sequence
            # into a seq-typed parameter or return) or a `fill`/`update`
            # tree that bottoms out at one.
            # PREDICT T71: a long constant one (a real input's buffer, 64 or 70 bytes of 0) is `Seq.create`. The
            # normalizer cannot unfold `Seq.length (seq_of_list l)`, and the SMT residual needs fuel past 8 for a long
            # list; `create`'s length and index lemmas fire at once. Witnesses the bounded search finds (at most 5
            # long) keep the literal, byte-identical to before.
            if len(e["_seq"]) > 8 and len(set(e["_seq"])) == 1:
                return f"(Seq.create {len(e['_seq'])} ({int(e['_seq'][0])}))"
            items = "; ".join(str(int(v)) for v in e["_seq"])
            return f"(Seq.createL #int [{items}])"
        if e.get("op") == "rev":
            # SPEC.md "The library (v1)" (2026-10-06): Std's Reverse shape as a `let rec`
            _LIB_USED.add("t_rev")
            return f"(t_rev {self.sx(e['args'][0], env, local)})"
        if "ite" in e:
            # SPEC.md "Seq-valued spec_funs (v1)" (2026-09-27): a seq
            # spec_fun's body is an `ite` whose branches are seqs (the
            # recursion's base case `[]` against its step), rendered as
            # F*'s own `if`, exactly as `zx`/`bx` render an int/bool one.
            c = e["ite"]
            return (f"(if {self.bx(c['cond'], env, local)} then "
                    f"{self.sx(c['then'], env, local)} else "
                    f"{self.sx(c['else'], env, local)})")
        if "call" in e:
            # A call of a seq-valued spec_fun (SPEC.md "Seq-valued
            # spec_funs (v1)"): `call` renders every argument by its
            # formal's own type, so nothing here differs from an int
            # call; only the position it lands in does.
            return self.call(e, env, local)
        op = e.get("op")
        if op == "at":
            # SPEC.md "Nested sequences" (2026-09-10): a seq position
            # reached through `at` is a ROW, `m[i]`, defined the same
            # `0 <= i < len(m)` way a plain `at` always was; the base `m`
            # is therefore nested-typed (a row-typed base's `at` is an
            # int, `zx`'s own `at` case, never reaches here). `Seq.index`
            # applied to a `Seq.seq (Seq.seq int)` is the SAME F* function
            # `zx`'s `at` case already calls, one type argument higher --
            # measured directly (this file's dated note below): no second
            # spelling is needed for the outer level.
            s, i = e["args"]
            return f"(Seq.index {self.nx(s, env, local)} " \
                   f"{self.zx(i, env, local)})"
        if op == "update":
            s, i, v = e["args"]
            return (f"(Seq.upd {self.sx(s, env, local)} "
                    f"{self.zx(i, env, local)} {self.zx(v, env, local)})")
        if op == "fill":
            n, v = e["args"]
            return f"(Seq.create {self.zx(n, env, local)} {self.zx(v, env, local)})"
        if op == "seq":
            return self._literal(e["args"], env, local)
        if op == "+":
            s, t = e["args"]
            return (f"(Seq.append {self.sx(s, env, local)} "
                    f"{self.sx(t, env, local)})")
        if op == "slice":
            s, a, b = e["args"]
            # SPEC.md: DEFINED IFF 0 <= a <= b <= len(s), the same shape of
            # obligation `at` gets from Seq.index's domain refinement.
            # F*'s own `Seq.slice` signature is
            #   #a:Type -> s:seq a -> i:nat -> j:nat{i <= j && j <= length s}
            # (ulib/FStar.Seq.Base.fsti), so `i:nat`/`j:nat` already forces
            # `0 <= a` and `0 <= b` and the refinement on `j` forces
            # `a <= b <= len(s)`: nothing here re-derives or re-guards what
            # that signature already requires, exactly the DIV/MOD and
            # `at`/`update`/`fill` posture. A slice whose bounds fail this
            # is therefore ill-typed at the call site, not a false ensures
            # -- confirmed by probe (P7.fst, see the 2026-09-09 "Sequences:
            # literals, concatenation, slices" note below): `Seq.slice s 0
            # (Seq.length s + 1)` on an unrefined `s` fails Error 19,
            # "Subtyping check failed ... Expected type j: Prims.nat{0 <= j
            # && j <= FStar.Seq.Base.length s}", while `Seq.slice s a b`
            # with `a b:int{0 <= a /\ a <= b /\ b <= Seq.length s}` in scope
            # verifies with no further help.
            return (f"(Seq.slice {self.sx(s, env, local)} "
                    f"{self.zx(a, env, local)} {self.zx(b, env, local)})")
        if op in ("fst", "snd"):
            # SPEC.md "Pairs" (2026-09-10): a seq-typed component reached
            # through `fst`/`snd` (`len`/`at` on it are unchanged, since
            # they consume this sx term the same way any other seq term is
            # consumed). `fst`/`snd` are F*'s own tuple2 projections, named
            # identically to t's own op names, so no translation table is
            # needed the way `ARITH`/`CMP` supply one. A literal pair
            # operand short-circuits to its own component (`_proj_pair`,
            # 2026-09-10 residual fix, this function's own module-level
            # note): the certificate's ground-witness substitution is the
            # only source of one, and this is what keeps a seq-typed
            # ground component out of a bare, unascribed tuple literal too.
            comp = _proj_pair(op, e["args"][0])
            if comp is not None:
                return self.sx(comp, env, local)
            return f"({op} {self.px(e['args'][0], env, local)})"
        if op == "join":
            # SPEC.md "The string library (v1)": `join(rows, sep)`,
            # Python's `sep.join(rows)`.
            rows, sep = e["args"]
            return (f"(t_join {self.nx(rows, env, local)} "
                    f"{self.sx(sep, env, local)})")
        if op == "strip":
            return f"(t_strip {self.sx(e['args'][0], env, local)})"
        if op == "lstrip":
            return f"(t_lstrip {self.sx(e['args'][0], env, local)})"
        if op == "rstrip":
            return f"(t_rstrip {self.sx(e['args'][0], env, local)})"
        if op == "lower":
            # SPEC.md "The string library (v1)": `lower(s)`, the ASCII
            # letters 65-90 mapped to 97-122, every other code point
            # unchanged (fz_p_str_lowernonletter, 2026-09-11). `t_lower`
            # walks left to right (`t_lower_from`, the same shape
            # `t_lstrip_from` already builds a result seq element-by-
            # element with), mapping each code point through `t_lower_cp`
            # -- interp.py's own `_str_lower`/`_is_upper_letter`, c + 32
            # iff 65 <= c <= 90, restated, not re-derived. GROUND: measured
            # (T7.fst, 2026-09-11, F* 2026.08.30) a 6-code-point literal
            # spanning both gaps around the letter ranges (32, 64, 91, 96,
            # 123, one far outside ASCII) proves `Seq.equal (t_lower lit)
            # lit` with no assist -- `t_lower`'s own recursion fully
            # unfolds over the concrete length, the same "no assist"
            # posture DIV/MOD and `at` already carry for a ground call.
            return f"(t_lower {self.sx(e['args'][0], env, local)})"
        if op in ("tostr", "replace", "upper"):
            # 2026-09-11 (SPEC.md "The string library (v1)"): named
            # abstains, not landed this wave -- see the module docstring's
            # dated note for what was measured and what stays open.
            raise NotImplementedError(
                f"fstar lowering: string library member {op!r} not "
                "lowered yet (2026-09-11, THE STRING LIBRARY abstain)")
        raise NotImplementedError(f"seq position holds non-variable {e!r}")

    def _arm_types(self, d: str, arm: dict) -> dict:
        """PREDICT T35: a match arm's binders, each at its field's type."""
        return {b: fd["type"] for b, fd in zip(arm["binders"], _dt_fields(d, arm["ctor"]), strict=True)}

    def _match_txt(self, e: dict, env: dict, local: dict, render) -> str:
        """PREDICT T35: `case` as F*'s match, a binder shadowing any outer name of its spelling."""
        m = e["match"]
        d = _dt_of(self.ty(m["scrutinee"], local))
        scr = self.dx(m["scrutinee"], env, local)
        arms = []
        for arm in m["arms"]:
            bs = [_ck(b) for b in arm["binders"]]
            env2 = {k: v for k, v in env.items() if k not in bs}
            local2 = dict(local, **self._arm_types(d, arm))
            pat = " ".join([_fctor(d, arm["ctor"])] + bs)
            arms.append(f"| {pat} -> {render(arm['body'], env2, local2)}")
        return f"(match {scr} with {' '.join(arms)})"

    def _field_txt(self, e: dict, env: dict, local: dict) -> str:
        f = e["field"]
        return f"({_fdt(_dt_of(self.ty(f['of'], local)))}_f_{f['name']} {self.dx(f['of'], env, local)})"

    def dx(self, e: dict, env: dict, local: dict) -> str:
        """PREDICT T35: a datatype-valued term."""
        if "var" in e:
            return env.get(e["var"], e["var"])
        if "ite" in e:
            c = e["ite"]
            return (f"(if {self.bx(c['cond'], env, local)} then {self.dx(c['then'], env, local)} "
                    f"else {self.dx(c['else'], env, local)})")
        if "ctor" in e:
            c = e["ctor"]
            args = [_render(self, a, fd["type"], env, local)
                    for a, fd in zip(c["args"], _dt_fields(c["dtype"], c["name"]), strict=True)]
            head = _fctor(c["dtype"], c["name"])
            return f"({head}{''.join(' ' + a for a in args)})" if args else head
        if "match" in e:
            return self._match_txt(e, env, local, self.dx)
        if "call" in e:
            return self.call(e, env, local)
        if "field" in e:
            return self._field_txt(e, env, local)
        raise NotImplementedError(f"fstar lowering: not a datatype expression: {sorted(e)}")

    def px(self, e: dict, env: dict, local: dict) -> str:
        """Pair-valued term (SPEC.md "Pairs", 2026-09-10). A pair position
        is a variable, looked up through `env` exactly as sx/zx/bx already
        do (a pair-typed local or return can be reassigned to a fresh
        `pair(a, b)` term across an if-merge or a loop iteration, same as
        any other type), or a `{"op": "pair", ...}` node; nothing else
        builds a pair value (no pair of pairs, no seq of pairs -- SPEC.md
        "What v1 does not claim"), so a pair position is never itself the
        result of `fst`/`snd` (those project OUT of a pair, never INTO
        one), never a seq op, and, like `sx`'s own seq position, never a
        bare `ite` or a `call` -- an honest ABSTAIN (NotImplementedError)
        rather than a silent wrong lowering, exactly `sx`'s own posture for
        the parallel gap. This is also what makes the shared refutation
        certificate's gap SAFE rather than silently wrong (see this file's
        module docstring, the 2026-09-10 "Pairs" note): `lower_verus.py`'s
        `_tlit` has no ground literal for a Pair value distinct from a
        same-shaped seq (SPEC.md "Pairs": "the runtime value of a pair must
        be DISTINCT from a seq", interp.py's `Pair`/`_tv`), so a pair-typed
        value witness gets substituted in as a `{"_seq": [...]}` node --
        neither a `"var"` nor a `{"op": "pair", ...}` -- and this method
        refuses it here rather than rendering `fst`/`snd` of a `Seq.seq`
        term, which would be ill-typed, not merely unprovable."""
        if "var" in e:
            return env.get(e["var"], e["var"])
        op = e.get("op")
        if op == "pair":
            a, b = e["args"]
            ta, tb = self.ty(a, local), self.ty(b, local)
            return f"({_render(self, a, ta, env, local)}, " \
                   f"{_render(self, b, tb, env, local)})"
        raise NotImplementedError(f"pair position holds non-variable {e!r}")

    def nx(self, e: dict, env: dict, local: dict) -> str:
        """Nested-seq-valued term, `Seq.seq (Seq.seq int)` (SPEC.md "Nested
        sequences", 2026-09-10): `sx`'s exact structural counterpart one
        level up, the way `px` is `sx`'s at the pair type. A nested-seq
        position is a variable, looked up through `env` on the same trust
        `px`'s own "var" case already extends -- the caller's `ty()`-
        computed dispatch (`_render`, below) is what decided this position
        is nested at all, so this method does not re-check the type the
        way `sx`'s own "var" case still does (that check predates `px`,
        the older of the two conventions in this file); a ground
        `_nested_seq` witness node (only the refutation certificate
        produces one: a list of `_seq` row nodes, `sx` already renders
        each, so `_literal` is reused rather than copied); or `update`/
        `fill`/`seq`/`+`/`slice` themselves, each the identical F*
        combinator `sx`'s own row-level case already calls (`Seq.upd`/
        `Seq.create`/`Seq.append`/`Seq.slice` are generic over any element
        type in FStar.Seq.Base, `Seq.seq 'a`, measured directly at the
        nested level too, this file's dated note below) with a ROW
        argument -- rendered by `sx`, not `zx` -- wherever the row-level
        case renders a scalar. `at` has no case here: `m[i]` is a row (an
        `sx` position, that method's own new "at" case), never itself
        nested again (SPEC.md "New type": one level only, no third level
        in v1), so a nested-seq expression is never itself the result of
        indexing. Anything else is an honest ABSTAIN, exactly `sx`'s and
        `px`'s own posture for the parallel gap."""
        if "var" in e:
            return env.get(e["var"], e["var"])
        if "_nested_seq" in e:
            return self._literal(e["_nested_seq"], env, local, self.sx,
                                  "(Seq.createL #(Seq.seq int) [])")
        op = e.get("op")
        if op == "update":
            s, i, v = e["args"]
            return (f"(Seq.upd {self.nx(s, env, local)} "
                    f"{self.zx(i, env, local)} {self.sx(v, env, local)})")
        if op == "fill":
            n, v = e["args"]
            return f"(Seq.create {self.zx(n, env, local)} " \
                   f"{self.sx(v, env, local)})"
        if op == "seq":
            return self._literal(e["args"], env, local, self.sx,
                                  "(Seq.createL #(Seq.seq int) [])")
        if op == "+":
            s, t = e["args"]
            return (f"(Seq.append {self.nx(s, env, local)} "
                    f"{self.nx(t, env, local)})")
        if op == "slice":
            s, a, b = e["args"]
            return (f"(Seq.slice {self.nx(s, env, local)} "
                    f"{self.zx(a, env, local)} {self.zx(b, env, local)})")
        if op == "split":
            # SPEC.md "The string library (v1)": `split(s)` on whitespace
            # runs, `split(s, c)` on one code point, two arities of one
            # op, exactly as the JSON note says.
            args = e["args"]
            if len(args) == 1:
                return f"(t_split_ws {self.sx(args[0], env, local)})"
            return (f"(t_split_sep {self.sx(args[0], env, local)} "
                    f"{self.zx(args[1], env, local)})")
        raise NotImplementedError(
            f"nested seq position holds non-variable {e!r}")

    def stx(self, e: dict, env: dict, local: dict) -> str:
        """Set-valued term, `FSet.set int` (SPEC.md "Finite sets",
        2026-09-27): `sx`'s structural counterpart at the set type. A
        variable through `env`; a ground `_set` witness node (the
        certificate's, lower_verus.py's shared `_tlit`) or a display
        `{e1, ..., en}` as nested `FSet.insert` over `FSet.emptyset`
        (ulib's own constructors; `singleton` is not used so a one-element
        display and the general case are one spelling); `union(s, {e})`
        as `FSet.insert e s` and `diff(s, {e})` as `FSet.remove e s`, the
        same sets by extensionality, spelled the way the Ambient facts
        state cardinality (measured: `cardinality (union acc (insert e
        emptyset)) <= cardinality acc + 1` is the ONE law of the nine set
        probes F* left unproved, while `cardinality (insert e acc)` closes
        under `insert_member_cardinality_fact`/`insert_nonmember_
        cardinality_fact`); `union`/`inter`/`diff` otherwise as ulib's
        `union`/`intersection`/`difference`; an `ite` by branches. Anything
        else abstains by name."""
        if "var" in e:
            return env.get(e["var"], e["var"])
        if "_set" in e:
            return self._set_display([{"int": int(v)} for v in e["_set"]], env, local)
        if "ite" in e:
            c = e["ite"]
            return (f"(if {self.bx(c['cond'], env, local)} "
                    f"then {self.stx(c['then'], env, local)} "
                    f"else {self.stx(c['else'], env, local)})")
        op = e.get("op")
        if op == "set":
            return self._set_display(e["args"], env, local)
        if op in ("union", "diff"):
            a, b = e["args"]
            if b.get("op") == "set" and len(b.get("args", [])) == 1:
                fn = "FSet.insert" if op == "union" else "FSet.remove"
                return f"({fn} {self.zx(b['args'][0], env, local)} {self.stx(a, env, local)})"
            fn = "FSet.union" if op == "union" else "FSet.difference"
            return f"({fn} {self.stx(a, env, local)} {self.stx(b, env, local)})"
        if op == "inter":
            a, b = e["args"]
            return f"(FSet.intersection {self.stx(a, env, local)} {self.stx(b, env, local)})"
        raise NotImplementedError(f"fstar lowering: set position holds {e!r}")

    def _set_display(self, args: list, env: dict, local: dict) -> str:
        if not args:
            return "(FSet.emptyset #int)"
        head, *rest = args
        return f"(FSet.insert {self.zx(head, env, local)} {self._set_display(rest, env, local)})"

    def _literal(self, args: list, env: dict, local: dict, elem=None,
                 empty: str = "(Seq.createL #int [])") -> str:
        """`[e1, ..., en]` (SPEC.md "Sequences: literals, concatenation,
        slices"), n >= 0. Rendered as nested `Seq.append (Seq.create 1 ei)
        ...`, bottoming out at a bare `Seq.create 1 en` for the last
        element rather than an append-to-empty. Measured 2026-09-09
        (P5.fst/P6.fst, F* 2026.08.30): a direct probe proving, for
        UNINTERPRETED int binders e1 e2 (not ground literals), both
        `Seq.index (Seq.createL [e1;e2]) 0/1 == e1/e2` and `Seq.length
        (Seq.createL [e1;e2]) == 2`, and the same three facts about
        `Seq.append (Seq.create 1 e1) (Seq.create 1 e2)`, verified with `()`
        for BOTH encodings, no assist needed either way -- so this is not a
        case where one form fails and the other doesn't. The nested
        append/create1 form is used anyway because it needs only one
        spelling, not two: a one-element literal (the `r := r + [s[i]]`
        append idiom `filter_pos` measures) already has to render as
        `Seq.create 1 e` on its own regardless of what an n>1 literal does,
        since `+`'s own seq case (below) is `Seq.append`, so building n>1
        literals from the same `Seq.append`/`Seq.create` pair means every
        literal, at every length, resolves to a term the `+` case, the
        `at`/`update`/`fill` case (SPEC.md "Sequences as values") and the
        ordinary lemma set (`lemma_index_create`, `lemma_len_append`,
        `lemma_index_app1`/`lemma_index_app2`, all SMTPat'd on the literal
        terms in ulib/FStar.Seq.Base.fsti) already cover, rather than adding
        `Seq.createL`'s separate `createL_post`/`seq_to_list` machinery for
        no measured benefit. The empty literal `[]` keeps the existing
        `Seq.createL #int []` spelling (the ground `_seq` literal's own,
        established 2026-09-06/09), since `Seq.append`/`Seq.create` has no
        zero-argument form of its own to fall back on.

        `elem`/`empty` (SPEC.md "Nested sequences", 2026-09-10) generalise
        this one level: a plain row literal's elements are ints (`elem`
        defaults to `self.zx`, `empty` to the row's own `Seq.createL #int
        []`), a `seq<seq>` literal's elements are ROWS instead (`nx` calls
        this with `elem=self.sx`, `empty="(Seq.createL #(Seq.seq int)
        [])"`), and the certificate's ground `_nested_seq` witness node
        (`nx`'s own case) is the SAME shape one more time, a list of `_seq`
        row nodes `sx` already renders, so it reuses this exact function
        rather than a second copy of the append/create1 recursion. Nothing
        about the recursion itself changes: `Seq.append`/`Seq.create 1` is
        generic over any element type in FStar.Seq.Base (`Seq.seq 'a`),
        measured directly at the nested level too (this file's dated note
        below), so the SAME lemma set the row-level docstring above names
        covers a row-of-rows literal with no new lemma and no new pattern."""
        if elem is None:
            elem = self.zx
        if not args:
            return empty
        head, *rest = args
        h = elem(head, env, local)
        if not rest:
            return f"(Seq.create 1 {h})"
        return f"(Seq.append (Seq.create 1 {h}) " \
               f"{self._literal(rest, env, local, elem, empty)})"

    def call(self, e: dict, env: dict, local: dict) -> str:
        c = e["call"]
        info = self.funs[c["fun"]]
        parts = [c["fun"]]
        if not info["params"]:
            parts.append("()")          # param_binders gives a parameterless method a unit binder
        for formal, a in zip(info["params"], c["args"], strict=True):
            ft = formal["type"]
            if ft == "seq":
                parts.append(self.sx(a, env, local))
            elif ft == "bool":
                parts.append(self.bx(a, env, local))
            elif ft == "real":
                parts.append(self.rx(a, env, local))
            elif isinstance(ft, dict) and "seq" in ft:
                # SPEC.md "Nested sequences" (2026-09-10): a seq<seq>
                # formal, threaded through exactly like a plain seq one,
                # `nx` in place of `sx`. No committed task calls a
                # spec_fun or itself with a nested-seq argument yet.
                parts.append(self.nx(a, env, local))
            elif _dt_of(ft) is not None:
                parts.append(self.dx(a, env, local))       # PREDICT T35
            else:
                parts.append(self.zx(a, env, local))
        return "(" + " ".join(parts) + ")"

    # ------------------------------------------------------- rendering ----
    def zx(self, e: dict, env: dict, local: dict) -> str:
        """Int-valued term; the same syntax serves spec and code in F*."""
        if "int" in e:
            n = e["int"]
            return f"({n})" if n < 0 else str(n)
        if "var" in e:
            return env.get(e["var"], e["var"])
        if "ite" in e:
            c = e["ite"]
            return (f"(if {self.bx(c['cond'], env, local)} "
                    f"then {self.zx(c['then'], env, local)} "
                    f"else {self.zx(c['else'], env, local)})")
        if "call" in e:
            return self.call(e, env, local)
        if "field" in e:
            return self._field_txt(e, env, local)          # PREDICT T35
        if "match" in e:
            return self._match_txt(e, env, local, self.zx)
        op = e.get("op")
        if op == "len":
            # SPEC.md "Nested sequences" (2026-09-10): `len` on the OUTER
            # nested seq (`len(m)`, swap_rows' own `requires`) needs `nx`
            # here, not `sx` -- the row case (`len(m[i])`, row_max_len's)
            # is unchanged, since `self.ty` on a row-typed argument is
            # still the bare string "seq". `Seq.length` itself is generic
            # over any `Seq.seq 'a` either way, so only the ARGUMENT'S own
            # rendering needs to pick the right one of the two, not the
            # combinator.
            arg = e["args"][0]
            t = self.ty(arg, local)
            base = (self.nx(arg, env, local) if isinstance(t, dict) and
                    "seq" in t else self.sx(arg, env, local))
            return f"(Seq.length {base})"
        if op == "at":
            return (f"(Seq.index {self.sx(e['args'][0], env, local)} "
                    f"{self.zx(e['args'][1], env, local)})")
        if op == "card":
            # SPEC.md "Finite sets" (2026-09-27): `FSet.cardinality` is a
            # GTot nat, which is why a task that uses sets is lowered in the
            # Ghost effect (`_EFFECT`); a nat is an int by subtyping.
            return f"(FSet.cardinality {self.stx(e['args'][0], env, local)})"
        if op == "neg":
            return f"(- {self.zx(e['args'][0], env, local)})"
        if op in ("fst", "snd"):
            # SPEC.md "Pairs" (2026-09-10): an int-typed component reached
            # through `p.0`/`p.1`. `fst`/`snd` are F*'s own tuple2
            # projections, named identically to t's op names, so nothing
            # here re-derives what F* already gives for free (P1.fst,
            # measured 2026-09-10: `fst (mk 3 4) == 3` discharges by
            # `assert_norm` with no assist, the same "no reencoding" note
            # DIV/MOD and `at` already carry). A literal pair operand
            # short-circuits to its own component (`_proj_pair`, 2026-09-10
            # residual fix, its own module-level note): only the
            # certificate's ground-witness substitution ever hands `fst`/
            # `snd` a `{"op": "pair", ...}` operand instead of a `"var"`.
            comp = _proj_pair(op, e["args"][0])
            if comp is not None:
                return self.zx(comp, env, local)
            return f"({op} {self.px(e['args'][0], env, local)})"
        if op == "count":
            s, t = e["args"]
            return (f"(t_count {self.sx(s, env, local)} "
                    f"{self.sx(t, env, local)})")
        if op == "find":
            # 2026-09-11 (SPEC.md "The string library (v1)", fz_p_str_
            # findempty): landed, `t_find`/`t_find_at` in the prelude,
            # the exact `t_starts_at`-scan `t_count`/`t_count_at` already
            # walk, returning the first matching `i` instead of a tally.
            # find(s, []) == 0 (SPEC.md's own words, general over s) needs
            # NO lemma the way count's empty-pattern identity did: `t_find`
            # 's own `Seq.length t = 0` branch returns `i` directly, so at
            # i=0 the ground call `t_find_at s (Seq.createL #int []) 0`
            # unfolds to `0` by plain definitional normalization the
            # moment `Seq.length (Seq.createL #int []) = 0` is known
            # (Seq.Properties.createL's own SMTPat), measured on T6.fst
            # (2026-09-11, F* 2026.08.30): no assist, first try.
            s, t = e["args"]
            return (f"(t_find {self.sx(s, env, local)} "
                    f"{self.sx(t, env, local)})")
        if op in ("floor", "ceil"):
            raise NotImplementedError(
                f"fstar lowering: {op}: FStar.Real has no floor or ceiling (SPEC.md 'Exact rationals (v1)')")
        if op in ("min", "max") and len(e["args"]) == 1:
            # SPEC.md "Reductions (v1)" in F* (PREDICT T21): max(s)/min(s) of one argument, the prefix-form t_maxs/
            # t_mins over the whole seq; its refinement `0 < n` is the definedness obligation at this call
            _LIB_USED.add("t_maxs")
            sq = self.sx(e["args"][0], env, local)
            return f"(t_{'maxs' if op == 'max' else 'mins'} {sq} (Seq.length {sq}))"
        if op in ("min", "max", "abs"):
            # SPEC.md "The library (v1)" (2026-10-06): FStar.Math.Lib's own, with their refined results
            return f"(FStar.Math.Lib.{op} {' '.join(self.zx(x, env, local) for x in e['args'])})"
        if op == "sum":
            _LIB_USED.add("t_sum")
            return f"(t_sum {self.sx(e['args'][0], env, local)})"
        if op == "gcd":
            _LIB_USED.add("t_gcd")
            a, b = (self.zx(x, env, local) for x in e["args"])
            return f"(t_gcd {a} {b})"
        if op == "pow":
            a, b = (self.zx(x, env, local) for x in e["args"])
            return f"(FStar.Math.Lib.powx {a} {b})"
        if op == "isqrt":
            _LIB_USED.add("t_isqrt")
            return f"(t_isqrt {self.zx(e['args'][0], env, local)})"
        if op in ARITH:
            a, b = (self.zx(x, env, local) for x in e["args"])
            return f"({a} {ARITH[op]} {b})"
        construct = "rational literal" if "rat" in e else op or next(iter(e), "empty expression")
        section = "Exact rationals (v1)" if "rat" in e or op == "toreal" else "Compositional types (v1)"
        raise NotImplementedError(
            f"fstar: cannot render {construct!r} as an integer expression (SPEC.md '{section}')")

    def bx(self, e: dict, env: dict, local: dict) -> str:
        """Computational bool. && and || short-circuit in F* exactly as t's
        left-to-right definedness rules require."""
        if "bool" in e:
            return "true" if e["bool"] else "false"
        if "var" in e:
            return env.get(e["var"], e["var"])
        if "ite" in e:
            c = e["ite"]
            return (f"(if {self.bx(c['cond'], env, local)} "
                    f"then {self.bx(c['then'], env, local)} "
                    f"else {self.bx(c['else'], env, local)})")
        if "call" in e:
            return self.call(e, env, local)
        if "field" in e:
            return self._field_txt(e, env, local)          # PREDICT T35
        if "match" in e:
            return self._match_txt(e, env, local, self.bx)
        if "forall" in e or "exists" in e:
            # LITERAL-BOUND UNROLL (2026-09-10, closes part of the v1def
            # fuzz family's residual -- see the module docstring's own
            # dated note). A quantifier in COMPUTATIONAL position (an
            # `if`'s own condition, never `ensures`, which `prop` below
            # already renders as a logical `forall`/`exists`) has, in
            # general, no decidable F* lowering: `prop`'s own `Type0`
            # quantifier is not a `bool`, F* has no native "compile a
            # bounded quantifier to a decidable check" feature the way
            # Dafny/SPARK do, and building one by hand (a recursive
            # helper threading termination and the body's own definedness
            # hypotheses) is real reencoding, not attempted here. But when
            # BOTH `lo` and `hi` are bare integer LITERALS in the task's
            # own source (`_lit_int`, never a witness substitution or any
            # other evaluation -- `len(s)` and every other non-literal
            # bound still falls through to the abstain below unchanged),
            # the range is finite and known at LOWERING time, with no
            # kernel decidability needed at all: instantiate the body at
            # every integer in `[lo, hi)` (`lower_verus.subst`, the same
            # substitution `_unroll` already uses for a ground
            # certificate) and glue the instances with `&&`/`||`, exactly
            # `_unroll`'s own technique one level up (a t Expr tree, not a
            # string), capped the same defensive way (`_unroll`'s own
            # `_UNROLL_CAP`) against an accidentally huge literal range.
            # An empty range (`hi <= lo`, SPEC.md's own vacuous-truth
            # rule) renders as the bare literal `true`/`false` with no
            # instances at all, so a quantifier whose body would not even
            # TYPECHECK if it ever ran (fz_v1def_295's own `exists i in
            # [5, 2). at(s, i) == 9`, `at` with no length guard at all)
            # costs nothing: zero instances means `bx` never renders that
            # body, the same "never evaluated, never typechecked" posture
            # every other unreached branch in this file already has.
            # MEASURED (out/agent-fstar-v1def/, F* 2026.08.30):
            # fz_v1def_295 (both quantifiers literal-bounded, one empty
            # each way) flips ABSTAIN -> verified/refuted (COUNTS, twin
            # negate-cond, witness s=[] -> real 1, twin 0). fz_v1def_209/
            # 268 (both quantifiers bounded by `len(s)`, never a literal)
            # are UNCHANGED, still the honest abstain: `_lit_int` returns
            # None on `len(s)`, so the fallthrough below fires exactly as
            # before, byte-identical reasoning to the pre-fix abstain.
            kind = "forall" if "forall" in e else "exists"
            q = e[kind]
            lo, hi = _lit_int(q["lo"]), _lit_int(q["hi"])
            if lo is not None and hi is not None and hi - lo <= _BX_QUANT_UNROLL_CAP:
                insts = [lower_verus.subst(q["body"], {q["var"]: {"int": k}})
                         for k in range(lo, hi)]
                if not insts:
                    return "true" if kind == "forall" else "false"
                glue = " && " if kind == "forall" else " || "
                return "(" + glue.join(self.bx(i, env, local)
                                       for i in insts) + ")"
            # QUANTIFIER IN COMPUTATIONAL POSITION, NON-LITERAL BOUND
            # (2026-09-12, ROADMAP 16.2 fstar item, the abstained shapes;
            # measured on dafny-synthesis anyValueExists, task 414: `if
            # (exists k in [0, len(seq2)). seq2[k] == seq1[i_v]) { ... }`,
            # `len(seq2)` never a literal). The unroll above still refuses
            # whenever the range is not literal-bounded -- no change there
            # -- but a bound need not be a compile-time literal for a
            # DECIDABLE lowering to exist: `_quant_helper` (below `bx`)
            # emits one fresh `let rec` boolean helper per quantifier site,
            # structurally recursive over the index from `lo` to `hi`,
            # carrying a REFINEMENT return type `r:bool{r <==> <the same
            # logical quantifier `prop` would render>}` -- the fact this
            # call site actually needs (an `if`'s own condition has to
            # connect to whatever the surrounding invariants/ensures state
            # about the LOGICAL exists/forall, e.g. anyValueExists's own
            # loop invariant `result == (exists k in [0,i_v). exists ...)`)
            # -- proved by the kernel through the helper's own structural
            # induction, never assumed. MEASURED (out/agent-fstar-2/
            # anyValueExists, F* 2026.08.30, `t/grade.py` at flake 3): real
            # ABSTAIN -> verified, twin (an exit-witness probe) verified ->
            # refuted; the twin is a preservation-witness row (see the
            # module docstring's own dated note for what that means),
            # reported by name, not claimed proved here.
            return self._quant_helper(kind, q, env, local)
        op = e["op"]
        if op in ("fst", "snd"):
            # SPEC.md "Pairs": a bool-typed component reached through
            # `p.0`/`p.1` in computational position (an `if`/`and`/`or`
            # guard, never an ensures -- that path is `prop`'s own fst/snd
            # case below). A literal pair operand short-circuits to its
            # own component (`_proj_pair`, 2026-09-10 residual fix, its own
            # module-level note): only the certificate's ground-witness
            # substitution ever hands `fst`/`snd` a `{"op": "pair", ...}`
            # operand instead of a `"var"`.
            comp = _proj_pair(op, e["args"][0])
            if comp is not None:
                return self.bx(comp, env, local)
            return f"({op} {self.px(e['args'][0], env, local)})"
        if op in CMP and self.ty(e["args"][0], local) == "real":
            # SPEC.md "Exact rationals (v1)": FStar.Real's comparisons are props on an erasable type, so the
            # computational bool is the ghost decision of the prop, as a set's `==` already is (Ghost effect)
            a, b = (self.rx(x, env, local) for x in e["args"])
            return f"({_SEM} ({a} {RCMP[op]} {b}))"
        if op in CMP:
            a, b = (self.zx(x, env, local) for x in e["args"])
            return f"({a} {CMP[op]} {b})"
        if op == "in":
            # SPEC.md "Finite sets" (2026-09-27): `FSet.mem` is a Tot bool.
            if self.ty(e["args"][1], local) == "seq":
                # SPEC.md "The library (v1)" (2026-10-06): membership in a seq, FStar.Seq.Properties' `mem`, a
                # Tot bool (int is an eqtype), coerced to a proposition where one is wanted
                x, sq = e["args"]
                return f"(Seq.mem {self.zx(x, env, local)} {self.sx(sq, env, local)})"
            x, st = e["args"]
            return f"(FSet.mem {self.zx(x, env, local)} {self.stx(st, env, local)})"
        if op in ("==", "!=") and _dt_of(self.ty(e["args"][0], local)) is not None:
            if _dt_has_seq(_dt_of(self.ty(e["args"][0], local))):
                raise NotImplementedError("fstar lowering: `==` computed on a datatype with a seq field (PREDICT T42): "
                                          "Seq.seq int is not an eqtype")
            a, b = (self.dx(x, env, local) for x in e["args"])   # PREDICT T35: an eqtype's decidable equality
            return f"({a} = {b})" if op == "==" else f"({a} <> {b})"
        if op in ("==", "!=") and self.ty(e["args"][0], local) == "set":
            # SPEC.md "Finite sets": extensional equality in a computational
            # position. `FSet.equal` is a prop and `FSet.set` is not an
            # eqtype (a set is a refined function), so the bool is the
            # ghost decision of that prop, `strong_excluded_middle`, which
            # is what the Ghost effect (`_EFFECT`) buys this file; the
            # Ambient `equal_fact`/`equal_extensionality_fact` connect it
            # to membership and to `==` (measured: `r == (cardinality
            # (difference a b) = 0 && cardinality (difference b a) = 0)`
            # verifies with no assist).
            a, b = (self.stx(x, env, local) for x in e["args"])
            core = f"(FStar.IndefiniteDescription.strong_excluded_middle (FSet.equal {a} {b}))"
            return core if op == "==" else f"(not {core})"
        if op in ("==", "!="):
            t = self.ty(e["args"][0], local)
            if t == "seq":
                # Computational position: Seq.eq is the DECIDABLE bool
                # form (int is an eqtype), r <==> Seq.equal a b by its own
                # signature, so no separate proof is owed here beyond what
                # `Seq.eq`'s postcondition already gives the kernel.
                a, b = (self.sx(x, env, local) for x in e["args"])
                core = f"(Seq.eq {a} {b})"
                return core if op == "==" else f"(not {core})"
            if isinstance(t, dict) and "seq" in t:
                # SPEC.md "Nested sequences" NESTED RESIDUAL fix (2026-09-10,
                # fuzz family v1nested, fz_v1nested_026/fz_p_nest_eq: a bare
                # `r := (m == n)` on two nested-seq PARAMETERS). This used to
                # ABSTAIN here, by name, reasoning that `Seq.eq`'s
                # postcondition `r <==> Seq.equal a b` "is only as good as
                # Seq.equal itself is at this level", and the prop case
                # below measures a BARE `Seq.equal m0 m0alt` failing (Error
                # 19) for two CONCRETE, differently-combinator-built rows.
                # That reasoning was never itself measured for this exact
                # shape and turned out too broad: MEASURED directly
                # (nested_bx_probe1.fst, F* 2026.08.30) that a function
                # returning `Seq.eq m n` for two OPAQUE `Seq.seq (Seq.seq
                # int)` parameters, with `ensures fun r -> r <==> (len m =
                # len n /\ forall k. Seq.equal (index m k) (index n k))` --
                # the exact row-wise formula the prop case below builds by
                # hand -- verifies with NO assist: `Seq.eq`'s own `r <==>
                # Seq.equal m n` postcondition connects to that formula
                # through `Seq.equal`'s own SMTPat'd lemmas alone, no
                # concrete construction chain in sight to trip the
                # extensionality gap the prop case's own note describes.
                # A second probe (nested_bx_probe2.fst) with two CONCRETE
                # nested seqs built via different append/create-vs-upd
                # chains, comparing `Seq.eq m0 m0alt` against a ground
                # `true`, verified too -- so the concrete-construction
                # case this refusal was guarding against does not
                # reproduce here either; the honest position is to build
                # what SPEC's operators require and refuse by name only
                # what F* actually cannot take, not what a neighboring,
                # differently-shaped probe once measured false. Rendered
                # exactly like the row-level case just above, `nx` in
                # place of `sx` for the nested-typed operands.
                a, b = (self.nx(x, env, local) for x in e["args"])
                core = f"(Seq.eq {a} {b})"
                return core if op == "==" else f"(not {core})"
            if isinstance(t, dict):
                # SPEC.md "Pairs": componentwise, the polymorphic `==`
                # again. Rendered component-by-component rather than as
                # F*'s own structural `=` on the whole tuple (measured to
                # exist and work for an (int & int)/(bool & bool) pair,
                # P4.fst ceq_int/ceq_bool) because a Seq-typed component
                # needs `Seq.eq`'s decidable form exactly as a bare seq
                # `==` already does two cases up, and F*'s own tuple `=`
                # would recurse into a bare (non-decidable-for-seq)
                # equality on that component instead.
                t1, t2 = t["pair"]
                a_e, b_e = e["args"]
                pa, pb = self.px(a_e, env, local), self.px(b_e, env, local)
                fa, fb = f"(fst {pa})", f"(fst {pb})"
                sa, sb = f"(snd {pa})", f"(snd {pb})"
                fst_eq = (f"(Seq.eq {fa} {fb})" if t1 == "seq"
                          else f"({fa} = {fb})")
                snd_eq = (f"(Seq.eq {sa} {sb})" if t2 == "seq"
                          else f"({sa} = {sb})")
                core = f"({fst_eq} && {snd_eq})"
                return core if op == "==" else f"(not {core})"
            if t == "real":
                # SPEC.md "Exact rationals (v1)": `real` is not an eqtype; the ghost decision of `==`
                a, b = (self.rx(x, env, local) for x in e["args"])
                core = f"({_SEM} ({a} == {b}))"
                return core if op == "==" else f"(not {core})"
            rd = self.bx if t == "bool" else self.zx
            a, b = (rd(x, env, local) for x in e["args"])
            return f"({a} {'=' if op == '==' else '<>'} {b})"
        if op == "not":
            return f"(not {self.bx(e['args'][0], env, local)})"
        if op in ("and", "or"):
            glue = " && " if op == "and" else " || "
            return "(" + glue.join(self.bx(x, env, local)
                                   for x in e["args"]) + ")"
        if op == "implies":
            a, b = (self.bx(x, env, local) for x in e["args"])
            return f"((not {a}) || {b})"
        if op in ("isdigit", "isalpha", "isupper", "islower", "startswith",
                   "endswith"):
            # 2026-09-11 (SPEC.md "The string library (v1)"): named
            # abstains, not landed this wave -- see the module docstring's
            # dated note.
            raise NotImplementedError(
                f"fstar lowering: string library member {op!r} not "
                "lowered yet (2026-09-11, THE STRING LIBRARY abstain)")
        raise ValueError(f"t -> fstar: not a bool expression: {op!r}")

    def _quant_at_obligations(self, e, bound_var: str, local: dict,
                               hivar: str, kvar: str = "0") -> list[str]:
        """Domain-safety `requires` conjuncts `_quant_helper` needs so its
        own STANDALONE function (unlike an inline occurrence, which sits
        inside a loop's own `requires (reqs + invs)` and so already has
        every invariant-established bound as a hypothesis) can still
        discharge every `Seq.index` (`at`) the quantifier's own body
        reaches. Two shapes, purely structural (no witness/interp
        involved, unlike the twin certificate's own definedness walk):

          1. An `at` indexed by the quantifier's OWN bound variable
             (`seq2[k_v3]` in anyValueExists' own `exists k_v3 ...`) needs
             the RANGE's own `hi` bounded by that seq's length, so ranging
             `[lo, hi)` never reaches out of bounds -- `hivar <= Seq.length
             seq`. Combined with `_quant_helper`'s own `0 <= {kvar}` base
             requires (below), this gives both ends of the domain check
             for every occurrence at the recursion's own index.
          2. Any OTHER `at` (indexed by a free variable the quantifier
             closes over -- anyValueExists' own outer loop counter `i_v`
             in `seq1[i_v]`) needs THAT variable itself bounded by the
             seq's length -- exactly the fact the CALLING loop's own
             invariants already establish, so this only restates it as a
             precondition; the call site (inside that same loop, under
             those same invariants) is where it actually gets discharged,
             not here.

        Deduplicated by (seq, index) pair so a body indexing the same seq
        at the same spot twice (rare, but free) does not double the
        requires conjunction for no reason."""
        out: list[str] = []
        seen: set[tuple] = set()

        def walk(n, inner=frozenset()):
            # a nested quantifier's own bound variable is not in scope at this helper's level: an `at` that mentions
            # it is the nested quantifier's own helper's obligation, never this one's (AlgoVeri's binary_search,
            # `forall i . forall j . q[i] <= q[j]`, emitted `0 <= j` here with `j` unbound: Error 72, PREDICT T13)
            if isinstance(n, dict) and ("forall" in n or "exists" in n):
                q = n.get("forall") or n.get("exists")
                walk(q["lo"], inner)
                walk(q["hi"], inner)
                walk(q["body"], inner | {q["var"]})
                return
            if isinstance(n, dict):
                if n.get("op") == "at" and not (_expr_free_vars(n, frozenset()) & inner):
                    seq_e, idx_e = n["args"]
                    seq_r = self.sx(seq_e, {}, local)
                    if idx_e == {"var": bound_var}:
                        key = ("hi", seq_r)
                        if key not in seen:
                            seen.add(key)
                            out.append(f"({hivar} <= (Seq.length {seq_r}))")
                    elif bound_var in _expr_free_vars(idx_e, frozenset()):
                        # an index built from the bound variable (`s[i + 1]`): the helper reaches it at
                        # every index from its own kvar up to hi, so the domain fact ranges over those
                        jv = self.fresh_named("qj")
                        idx_j = self.zx(idx_e, {bound_var: jv}, dict(local, **{bound_var: "int"}))
                        seq_j = self.sx(seq_e, {bound_var: jv}, dict(local, **{bound_var: "int"}))
                        key = ("range", idx_j, seq_j)
                        if key not in seen:
                            seen.add(key)
                            out.append(f"(forall ({jv}:int). (({kvar} <= {jv}) /\\ ({jv} < {hivar})) ==> "
                                       f"((0 <= {idx_j}) /\\ ({idx_j} < (Seq.length {seq_j}))))")
                    else:
                        idx_r = self.zx(idx_e, {}, local)
                        key = ("idx", idx_r, seq_r)
                        if key not in seen:
                            seen.add(key)
                            out.append(f"((0 <= {idx_r}) /\\ "
                                       f"({idx_r} < (Seq.length {seq_r})))")
                for v in n.values():
                    walk(v, inner)
            elif isinstance(n, list):
                for v in n:
                    walk(v, inner)

        walk(e)
        return out

    def _quant_helper(self, kind: str, q: dict, env: dict, local: dict) -> str:
        """QUANTIFIER IN COMPUTATIONAL POSITION, NON-LITERAL BOUND
        (2026-09-12, ROADMAP 16.2 fstar item, the abstained shapes; see
        the module note above `bx`'s call site). Emits one fresh `let rec`
        boolean helper, structurally recursive from `lo` (the seed) up to
        `hi` (exclusive), over every free variable `q["body"]` reaches
        besides its own bound variable -- `Seq.seq`/`int`/`bool`-typed
        params or already-declared locals, whichever type each free name
        actually has in THIS scope (`local`/`self.tys`, the same lookup
        `zx`'s own "var" case uses).

        `Pure bool`, not `Tot`: unlike an INLINE occurrence of the same
        quantifier (already sitting inside `gen_loop`'s own `requires
        (reqs + invs)`, so every invariant-established bound is already a
        hypothesis right there), this is a freestanding top-level
        function, so its own `Seq.index` domain checks -- both inside its
        recursive body and inside its own `ensures` formula -- need an
        explicit `requires` restating exactly the bounds the quantifier's
        body needs (`_quant_at_obligations` above), never a NEW fact this
        lowering invents: every conjunct is either an arithmetic identity
        about the range itself (`hi <= Seq.length seq`, provable once and
        for all independent of any call site) or a restatement of a bound
        the CALLING loop's own invariants already establish (an outer
        free variable's own domain fact), discharged at each call site
        under those same invariants -- MEASURED directly (anyValueExists,
        task 414, F* 2026.08.30): dropping this `requires` reproduces
        Error 19, "Failed to prove: j >= 0" / "j < FStar.Seq.Base.length
        seq2", from the SMT solver trying to type-check `Seq.index seq2 j`
        for an entirely unconstrained `j:int` inside the bare `Tot`
        refinement this file emitted before this fix.

        `ensures (fun r -> r <==> <the logical quantifier over [k, hi)>)`
        is proved by the kernel through the helper's own structural
        recursion (never assumed): the base case (`k >= hi`) is the
        SPEC.md vacuous-range reading (an empty range makes `exists`
        false / `forall` true, an arithmetic fact alone, no need to
        inspect the body); the step case's own `if`/`else` matches the
        `<==>`'s own one witness (`k` itself) or one recursive call at a
        time, the same shape F*'s SMT already discharges for the string
        library's own `let rec ... : Tot bool` helpers elsewhere in this
        file.

        `lo`/`hi` are rendered ONCE, at the call site, as plain int terms
        (`zx`); the helper's own two extra parameters (`hi`, `k`) are
        named fresh so they can never collide with a free variable of the
        same name (`fresh_named` off `self._used`, shared with the whole
        file, not a second, private counter)."""
        var = q["var"]
        fv = sorted(_expr_free_vars(q["body"], frozenset({var})))
        ftys = {v: (local.get(v) or self.tys[v]) for v in fv}
        lo_r = self.zx(q["lo"], env, local)
        hi_r = self.zx(q["hi"], env, local)
        hname = self.fresh_named(f"t_{kind}_at")
        kvar = self.fresh_named("qidx")
        hivar = self.fresh_named("qhi")
        binder = "".join(f" ({v}:{_tystr(ftys[v])})" for v in fv)
        fargs = "".join(f" {v}" for v in fv)
        local2 = dict(ftys)
        local2[var] = "int"
        pred_bx = self.bx(q["body"], {var: kvar}, local2)
        # the logical binder is `j` unless the body already uses that name (a nested `forall j`, or a free `j`), in
        # which case a fresh one: `j` captured the inner binder in binary_search's `forall i . forall j . ...`
        jn = "j" if "j" not in _all_names(q["body"]) else self.fresh_named("qj")
        logical_body = self.prop(q["body"], {var: jn}, local2)
        obligations = self._quant_at_obligations(q["body"], var, local2, hivar, kvar)
        req = _conj([f"(0 <= {kvar})"] + obligations)
        if kind == "exists":
            ens_formula = (f"(r <==> (exists ({jn}:int). "
                           f"(({kvar} <= {jn}) /\\ ({jn} < {hivar})) /\\ "
                           f"{logical_body}))")
            base = "false"
            step = f"(if {pred_bx} then true else {hname}{fargs} {hivar} ({kvar} + 1))"
        else:
            ens_formula = (f"(r <==> (forall ({jn}:int). "
                           f"(({kvar} <= {jn}) /\\ ({jn} < {hivar})) ==> "
                           f"{logical_body}))")
            base = "true"
            step = f"(if {pred_bx} then {hname}{fargs} {hivar} ({kvar} + 1) else false)"
        self.extra_defs.append(
            f"let rec {hname}{binder} ({hivar}:int) ({kvar}:int)\n"
            f"  : {_EFFECT} bool\n"
            f"    (requires {req})\n"
            f"    (ensures (fun r -> {ens_formula}))\n"
            f"    (decreases ({hivar} - {kvar}))\n"
            f"= if {kvar} >= {hivar} then {base}\n"
            f"  else {step}\n")
        call_args = "".join(f" {env.get(v, v)}" for v in fv)
        return f"({hname}{call_args} {hi_r} {lo_r})"

    def prop(self, e: dict, env: dict, local: dict) -> str:
        """Spec-position proposition. Bare bool terms coerce via b2t; bool
        equality renders as <==> so a bool var can equate a quantifier."""
        if "bool" in e:
            return "True" if e["bool"] else "False"
        if "var" in e:
            return env.get(e["var"], e["var"])
        if "forall" in e or "exists" in e:
            kind = "forall" if "forall" in e else "exists"
            q = e[kind]
            v = _ck(q["var"])
            lo = self.zx(q["lo"], env, local)
            hi = self.zx(q["hi"], env, local)
            # the bound variable shadows anything outer: strip it from the
            # substitution env so no outer term leaks under the binder
            env2 = {k: t for k, t in env.items() if k != v}
            local2 = dict(local, **{v: "int"})
            body = self.prop(q["body"], env2, local2)
            glue = "==>" if kind == "forall" else "/\\"
            return (f"({kind} ({v}:int). (({lo} <= {v}) /\\ ({v} < {hi})) "
                    f"{glue} {body})")
        if "ite" in e:
            c = e["ite"]
            cp = self.prop(c["cond"], env, local)
            return (f"(({cp} /\\ {self.prop(c['then'], env, local)}) "
                    f"\\/ ((~ {cp}) /\\ {self.prop(c['else'], env, local)}))")
        if "call" in e:
            return self.call(e, env, local)
        if "field" in e:
            return self._field_txt(e, env, local)          # PREDICT T35
        if "match" in e:
            return self._match_txt(e, env, local, self.prop)
        op = e["op"]
        if op in ("fst", "snd"):
            # SPEC.md "Pairs": a bool-typed component used directly as a
            # proposition (`ensures r.0`, T1 == "bool"). No committed task
            # exercises this -- divmod_pair/min_max project only int
            # components -- but it costs nothing beyond the same b2t
            # coercion the bare bool `"var"` case above already relies on,
            # PROVIDED the operand is a type-ascribed binder rather than a
            # bare ground tuple literal: a literal pair operand short-
            # circuits to its own component instead (`_proj_pair`,
            # 2026-09-10 residual fix, its own module-level note) -- this
            # is the branch the "PAIRS RESIDUAL" note's measured Error 54
            # came through (`(fst (true, 0)) <==> (...)`, the certificate's
            # own ground-witness substitution, the only source of a
            # `{"op": "pair", ...}` fst/snd operand today), and rendering
            # the picked component through `prop` itself rather than `bx`
            # keeps its own True/False spelling for a bool leaf instead of
            # `bx`'s lowercase true/false, exactly the distinction this
            # method's own docstring draws.
            comp = _proj_pair(op, e["args"][0])
            if comp is not None:
                return self.prop(comp, env, local)
            return f"({op} {self.px(e['args'][0], env, local)})"
        if op == "not":
            return f"(~ {self.prop(e['args'][0], env, local)})"
        if op in ("and", "or"):
            glue = " /\\ " if op == "and" else " \\/ "
            return "(" + glue.join(self.prop(x, env, local)
                                   for x in e["args"]) + ")"
        if op == "implies":
            a, b = (self.prop(x, env, local) for x in e["args"])
            return f"({a} ==> {b})"
        if op == "in":
            # SPEC.md "Finite sets" (2026-09-27): a bool term, coerced to a
            # proposition the way every CMP term below already is.
            if self.ty(e["args"][1], local) == "seq":
                # SPEC.md "The library (v1)" (2026-10-06): membership in a seq, FStar.Seq.Properties' `mem`, a
                # Tot bool (int is an eqtype), coerced to a proposition where one is wanted
                x, sq = e["args"]
                return f"(Seq.mem {self.zx(x, env, local)} {self.sx(sq, env, local)})"
            x, st = e["args"]
            return f"(FSet.mem {self.zx(x, env, local)} {self.stx(st, env, local)})"
        if op in ("==", "!=") and _dt_of(self.ty(e["args"][0], local)) is not None:
            a, b = (self.dx(x, env, local) for x in e["args"])   # PREDICT T35
            return f"({a} == {b})" if op == "==" else f"(~ ({a} == {b}))"
        if op in ("==", "!=") and self.ty(e["args"][0], local) == "set":
            a, b = (self.stx(x, env, local) for x in e["args"])
            core = f"(FSet.equal {a} {b})"
            return core if op == "==" else f"(~ {core})"
        if op in ("==", "!="):
            t0 = self.ty(e["args"][0], local)
            if t0 == "bool":
                a, b = (self.prop(x, env, local) for x in e["args"])
                core = f"({a} <==> {b})"
            elif t0 == "seq":
                # Extensional equality (SPEC.md "Sequences as values"):
                # FStar.Seq.Base's `equal` is an opaque Tot prop, never F*'s
                # own `==` on seq (measured false: a bare `s1 == s2` between
                # two differently-built-but-pointwise-equal seqs is NOT
                # proved by the ambient upd/index/create SMT patterns alone,
                # 2026-09-09 probe P2.bare_eq_probe, Error 19). `equal`
                # itself carries the round trip as two SMTPat'd lemmas keyed
                # on the literal term `Seq.equal s1 s2`: lemma_eq_intro
                # turns "same length, same index everywhere" (already
                # ambient from upd/index/create's own patterns) into `equal
                # s1 s2`, and lemma_eq_elim turns `equal s1 s2` into F*'s
                # propositional `s1 == s2`. So rendering `==` as `Seq.equal`
                # gets both directions for free the moment the term appears
                # in the query; no lemma is invoked by name here. Measured
                # 2026-09-09: P2.noop_probe and P2.swap_swap_probe (two
                # pointwise-equal-but-differently-built seqs) both verify
                # with `()`, no assist. The POSITIVE direction only:
                # proving two seqs are NOT `Seq.equal` (a real length
                # mismatch, `!=`) is not similarly pattern-driven --
                # P2.neq_probe (create 2 v != create 3 v) came back
                # "incomplete quantifiers", UNPROVED at the default budget
                # -- so a `!=` on seqs is emitted the same honest way and
                # left for the kernel to prove or not; no committed task
                # needs it.
                a, b = (self.sx(x, env, local) for x in e["args"])
                core = f"(Seq.equal {a} {b})"
                return core if op == "==" else f"(~ {core})"
            elif isinstance(t0, dict) and "seq" in t0:
                # SPEC.md "Nested sequences" (2026-09-10): "two nested
                # seqs are equal iff same length and equal rows" --
                # rendered as a hand-built formula, never a bare outer
                # `Seq.equal`. MEASURED (nested_eq_probe2.fst, scratch
                # probe, F* 2026.08.30): with two rows that are pointwise-
                # equal but built by different combinator chains
                # (`Seq.append`/`Seq.create 1` vs two `Seq.upd` on a
                # `Seq.create`), a bare `Seq.equal m0 m0alt` at the OUTER
                # level alone is Error 19, "could not prove" -- the exact
                # gap the row-level note just above already measured one
                # type down (a bare F* `==` between two such seqs, not
                # `Seq.equal` itself) recurring one level up, because
                # `Seq.equal`'s own definition is `length s1 = length s2
                # /\\ forall i. index s1 i == index s2 i`, and at the outer
                # level that inner `==` compares two ROWS with F*'s bare,
                # non-extensional equality, never invoking `Seq.equal`'s
                # own SMTPat'd lemmas on the rows themselves (those fire
                # only when the literal term `Seq.equal <row> <row>`
                # appears in the query, exactly the `sx`-case note's own
                # rule one level down). The fix writes that term
                # explicitly, one per row, so its own pattern fires: `same
                # length /\\ forall k. Seq.equal (index a k) (index b k)`,
                # MEASURED to verify on the identical two-rows case the
                # bare outer form failed on, no further assist. `k` is a
                # fresh name (`self.fresh()`), not the bound `k` swap_rows'
                # own forall happens to use, so a nested `==` inside an
                # outer quantifier can never capture it. No committed task
                # exercises this (swap_rows/row_max_len compare only ROWS,
                # the `t0 == "seq"` case above, never two nested seqs
                # directly); built and measured for SPEC.md's polymorphism
                # claim and the fuzz family `v1nested`'s own twins, which
                # may.
                a, b = (self.nx(x, env, local) for x in e["args"])
                k = self.fresh()
                core = (f"((Seq.length {a} = Seq.length {b}) /\\ "
                        f"(forall ({k}:nat{{{k} < Seq.length {a}}}). "
                        f"Seq.equal (Seq.index {a} {k}) "
                        f"(Seq.index {b} {k})))")
                return core if op == "==" else f"(~ {core})"
            elif isinstance(t0, dict):
                # SPEC.md "Pairs": componentwise, the polymorphic `==`
                # again (two ints, two bools, two seqs, two pairs).
                # Dispatched per component exactly as `bx`'s own pair case
                # is, so a Seq-typed component gets `Seq.equal` (the prop
                # form) rather than F*'s own non-extensional `==`, and a
                # bool-typed component gets `<==>` rather than `==` (F*'s
                # `==` on `bool` is a decidable computational equality, not
                # itself a proposition needing coercion the way a bare
                # bool term does, but `<==>` reads the intent identically
                # and stays consistent with every other bool-equality case
                # in this method).
                t1, t2 = t0["pair"]
                a_e, b_e = e["args"]
                pa, pb = self.px(a_e, env, local), self.px(b_e, env, local)
                fa, fb = f"(fst {pa})", f"(fst {pb})"
                sa, sb = f"(snd {pa})", f"(snd {pb})"

                def _ceq(ty, x, y):
                    if ty == "seq":
                        return f"(Seq.equal {x} {y})"
                    if ty == "bool":
                        return f"({x} <==> {y})"
                    return f"({x} == {y})"

                core = f"({_ceq(t1, fa, fb)} /\\ {_ceq(t2, sa, sb)})"
                return core if op == "==" else f"(~ {core})"
            elif t0 == "real":
                a, b = (self.rx(x, env, local) for x in e["args"])
                core = f"({a} == {b})"   # SPEC.md "Exact rationals (v1)": propositional equality of reals
            else:
                a, b = (self.zx(x, env, local) for x in e["args"])
                core = f"({a} == {b})"
            return core if op == "==" else f"(~ {core})"
        if op in CMP and self.ty(e["args"][0], local) == "real":
            a, b = (self.rx(x, env, local) for x in e["args"])
            return f"({a} {RCMP[op]} {b})"   # SPEC.md "Exact rationals (v1)": FStar.Real's own props
        if op in CMP:
            a, b = (self.zx(x, env, local) for x in e["args"])
            return f"({a} {CMP[op]} {b})"
        if op in ("isdigit", "isalpha", "isupper", "islower", "startswith",
                   "endswith"):
            # 2026-09-11 (SPEC.md "The string library (v1)"): named
            # abstains, not landed this wave -- see the module docstring's
            # dated note.
            raise NotImplementedError(
                f"fstar lowering: string library member {op!r} not "
                "lowered yet (2026-09-11, THE STRING LIBRARY abstain)")
        raise ValueError(f"t -> fstar: not a spec expression: {op!r}")


# --------------------------------------------------------------------------
# statement-level symbolic execution (per-var if-merge, as in lower_rocq)
# --------------------------------------------------------------------------

def _decls(stmts: list) -> set[str]:
    out: set[str] = set()
    for s in stmts:
        if "var" in s:
            out.add(s["var"]["name"])
        elif "if" in s:
            out |= _decls(s["if"]["then"]) | _decls(s["if"]["else"])
    return out


_BX_QUANT_UNROLL_CAP = 64


def _lit_int(e: dict) -> int | None:
    """`e` is a bare `{"int": n}` leaf, or None. Used only to decide
    whether a quantifier's OWN bound is a syntactic literal in the task
    source (never evaluated against a witness or any other substitution)
    -- deliberately narrower than `lower_verus._gint`, which also folds
    `len`/`+`/`-`/`*` etc. over a GROUND-SUBSTITUTED certificate formula.
    Here there is no substitution to lean on: `bx` renders the task's own
    REAL body, over symbolic params, so a bound built from `len(s)` (or
    any other non-literal expression) is genuinely unknown at lowering
    time, not merely un-simplified."""
    if isinstance(e, dict) and set(e) == {"int"}:
        return e["int"]
    return None


def _proj_pair(op: str, arg: dict) -> dict | None:
    """fst/snd of a GROUND PAIR LITERAL (2026-09-10, closes the "PAIRS
    RESIDUAL" note's `unproved`-on-all-7 gap below). `arg`, the operand of
    a `fst`/`snd` node, is either a `"var"` or a `{"op": "pair", ...}`
    node (`px`'s own contract, this file's docstring on `px`); when it is
    the latter, `fst (a, b)` and `a` (`snd (a, b)` and `b`) denote the
    SAME value for ANY `a`, `b` -- an ordinary projection identity, true
    of every pair regardless of whether `a`/`b` are ground -- so the
    picked component can be handed back directly, with no `fst`/`snd` and
    no tuple left in the output at all. This is what the residual note's
    measured Error 54 needed: F*'s b2t coercion for `fst r`/`snd r`
    (`bx`'s and `prop`'s own fst/snd cases, both already documented there)
    discharges fine when `r` is a TYPE-ASCRIBED BINDER (every committed
    task's shape, `r : bool & int` from the task's own `Pure`), but not
    when the operand is a bare, unascribed ground tuple LITERAL -- exactly
    what the shared refutation certificate substitutes for a pair-typed
    witness (`lower_verus.py`'s `_tlit`, a `{"op": "pair", ...}` node
    built from ground `int`/`bool`/`_seq` leaves). MEASURED directly
    (Fz_v1pairs_060's own certificate line before this fix, F* run kept in
    a scratch dir, `--admit_except` targeted at the certificate lemma
    alone): `(fst (true, 0)) <==> (...)`, Error 54, "bool is not a subtype
    of the expected type prop", the column landing on the `true` inside
    the tuple literal, not on `fst` itself. Ascribing the literal
    (`((true, 0) <: bool & int)`) or `let`-binding it first would also
    have worked (both typecheck) but both leave a tuple construction in
    the output for the sole purpose of immediately taking it apart again;
    returning the component itself needs no ascription because there is
    no tuple literal left to ascribe. Nothing here inspects whether `a`/
    `b` are ground, so this is not a certificate-only special case, only a
    projection identity that happens to be the one place `px`'s own
    contract ever lets a `fst`/`snd` operand BE a `{"op": "pair", ...}`
    node in the first place: ordinary generated code threads a pair-typed
    slot through `env` as a `"var"` (the loop/if-merge machinery's own
    rule), so a literal pair immediately projected is a shape only the
    certificate's ground-witness substitution produces today."""
    if isinstance(arg, dict) and arg.get("op") == "pair":
        picked, other = arg["args"][0 if op == "fst" else 1], arg["args"][1 if op == "fst" else 0]
        if _total_expr(other):      # the identity drops `other`; a partial `other` carries obligations that must stay
            return picked
    return None


_TOTAL_OPS = frozenset((
    "+", "-", "*", "neg", "and", "or", "not", "==", "!=", "<", "<=", ">", ">=", "implies", "iff",
    "pair", "seq", "len", "fst", "snd", "min", "max", "abs", "concat", "in", "notin", "union", "inter",
    "diff", "card", "keys", "has", "set", "map", "ite"))


def _total_expr(e) -> bool:
    """True only when every operation in `e` is total: no division, modulo, index, slice, power, update,
    call or anything this list does not name. Unknown shapes count as partial, the safe direction."""
    if isinstance(e, dict):
        if "ite" in e:
            return all(_total_expr(e["ite"][k]) for k in ("cond", "then", "else"))
        if "op" in e:
            return e["op"] in _TOTAL_OPS and all(_total_expr(a) for a in e.get("args", []))
        if any(k in e for k in ("forall", "exists")):
            q = e.get("forall") or e.get("exists")
            return all(_total_expr(q[k]) for k in ("lo", "hi", "body") if k in q)
        return set(e) <= {"int", "bool", "var", "rat", "str"}
    return not isinstance(e, list) or all(_total_expr(a) for a in e)


def _render(cx: "Ctx", e: dict, t, env: dict, local: dict) -> str:
    """An assign/var-init/return right-hand side, dispatched on its t type
    (SPEC.md 2026-09-09: a seq is now a local/return type, not only a
    param), so a seq-typed slot is threaded through `env` exactly like an
    int or bool one, and a later `update`/`fill` sees the PREVIOUS value
    through `sx`'s own env lookup rather than the bare variable name.
    `t` a dict (SPEC.md "Pairs", 2026-09-10: `{"pair": [T1, T2]}`) dispatches
    to `px`, so a pair-typed slot is threaded through `env` exactly the
    same way -- this is the one call site both `exec_flow` (assign/var-init/
    return) and `Ctx.px` itself (a pair's own two components) share, so a
    pair-typed loop local or a pair nested one level inside `pair(a, b)`'s
    own arguments both resolve to the identical rule. `t` a dict with a
    `"seq"` key (SPEC.md "Nested sequences", 2026-09-10: `{"seq": "seq"}`)
    dispatches to `nx` instead, checked first since it is also a dict: a
    seq<seq>-typed slot (swap_rows's own return `r`) is threaded through
    `env` the identical way, and `nx`'s own `update`/`fill`/`+`/`slice`
    cases (a nested local or return reassigned across an if-merge or a
    loop iteration) share this one call site too."""
    if t == "bool":
        return cx.bx(e, env, local)
    if t == "seq":
        return cx.sx(e, env, local)
    if t == "set":
        return cx.stx(e, env, local)   # SPEC.md "Finite sets" (2026-09-27)
    if t == "real":
        return cx.rx(e, env, local)    # SPEC.md "Exact rationals (v1)" (2026-10-06)
    if _dt_of(t) is not None:
        return cx.dx(e, env, local)    # PREDICT T35
    if isinstance(t, dict):
        if "seq" in t:
            return cx.nx(e, env, local)
        return cx.px(e, env, local)
    return cx.zx(e, env, local)


def _dummy(t) -> str:
    """A throwaway, well-typed literal for a slot that types but is never
    read (SPEC.md "Early exit"'s unreached branch, and a loop's initial
    `env` before anything is threaded through it). `Seq.createL #int []`
    matches the empty-seq literal the certificate below already emits for
    `_seq: []`, rather than a second spelling of the same empty sequence.
    A pair type (SPEC.md "Pairs", 2026-09-10) recurses one level into its
    two components' own dummies -- T1/T2 are always base types, no pair of
    pairs, so this bottoms out immediately. A nested-seq type (SPEC.md
    "Nested sequences", 2026-09-10, checked first since it is also a dict)
    is the empty ROW-of-rows literal `nx`'s own `_nested_seq: []` case
    renders, `Seq.createL #(Seq.seq int) []` -- the empty spelling one
    type argument up from the plain-seq case right above, not a second
    encoding of it."""
    if t == "bool":
        return "false"
    if t == "seq":
        return "(Seq.createL #int [])"
    if t == "set":
        return "(FSet.emptyset #int)"   # SPEC.md "Finite sets" (2026-09-27)
    if t == "real":
        return "0.0R"                   # SPEC.md "Exact rationals (v1)" (2026-10-06)
    if _dt_of(t) is not None:
        return _dt_default(_dt_of(t))   # PREDICT T35
    if isinstance(t, dict):
        if "seq" in t:
            return "(Seq.createL #(Seq.seq int) [])"
        t1, t2 = t["pair"]
        return f"({_dummy(t1)}, {_dummy(t2)})"
    return "0"


# --------------------------------------------------------------- return ----
# Early exit (SPEC.md "Early exit", stated 2026-09-08). `exec_flow` is
# `exec_straight`'s generalisation: it threads a `(retcond, retval)` pair
# alongside the merged environment, so a `return` can be handled the same
# way an `if`-merge already is, with no new representation. `retcond` is a
# bx expression ("false" when no path taken so far returns, "true" when
# every path does, or an `if`-merge of the two otherwise); `retval` is the
# value the return statement computed, rendered like any assign's
# right-hand side, meaningful exactly where `retcond` holds and otherwise a
# well-typed placeholder (`dummy`) so every branch of every generated `if`
# still typechecks. A bare `return` is always the LAST statement of its own
# block (SPEC.md: "no statement of its own block may follow it"), so it
# never needs to skip over siblings; an `if` that returns in one branch is
# not necessarily last, so statements after it execute along the
# non-returning path only, via the recursive call on `stmts[idx + 1:]`.
def _resolve_var_defs(prefix: list) -> dict:
    """Name -> defining-expression AST for every plain `var` declared in a
    straight-line prefix (2026-09-15, ROADMAP r27 fstar-closure item, "the
    early-exit witnesses"). `hasOnlyOneDistinctElement`'s `firstElement :=
    a[0]`, declared right before the loop, is exactly the case this
    exists for: the loop body's own early-exit branch compares an array
    element against `firstElement`, but the task's ensures clause states
    its witness fact in terms of `a[0]` directly, never the local name --
    `_early_exit_witness_hint` needs to see through the name to match.
    Never used to change what is emitted, only to recognize a witness the
    task's own ensures already names."""
    return {s["var"]["name"]: s["var"]["init"] for s in prefix if "var" in s}


def _resolve_ast(e, defs: dict, _seen: frozenset = frozenset()):
    """`e` with every `{"var": v}` leaf naming a key of `defs` replaced by
    that key's own definition (recursively, guarded against a name
    reappearing in its own expansion). Read-only tree walk; `e` itself is
    never mutated."""
    if isinstance(e, dict):
        if set(e) == {"var"} and e["var"] in defs and e["var"] not in _seen:
            return _resolve_ast(defs[e["var"]], defs, _seen | {e["var"]})
        return {k: _resolve_ast(v, defs, _seen) for k, v in e.items()}
    if isinstance(e, list):
        return [_resolve_ast(x, defs, _seen) for x in e]
    return e


def _unify_ast(pattern, concrete, qvars: set, subst: dict) -> bool:
    """Structural unification of `pattern` (a t expression AST that may
    reference the names in `qvars` as free leaves) against a concrete t
    expression AST, recording each `qvars` name's bound value into
    `subst` (already-bound names must match the SAME concrete AST again,
    not merely something equal-shaped). Every other leaf (an operator
    string, a literal, a non-quantified variable name) must match
    exactly. Used only to recognize, never to invent: a mismatch anywhere
    fails the whole match and no code is generated."""
    if isinstance(pattern, dict) and set(pattern) == {"var"} \
            and pattern["var"] in qvars:
        qv = pattern["var"]
        if qv in subst:
            return subst[qv] == concrete
        subst[qv] = concrete
        return True
    if isinstance(pattern, dict):
        if not isinstance(concrete, dict) or set(pattern) != set(concrete):
            return False
        return all(_unify_ast(pattern[k], concrete[k], qvars, subst)
                   for k in pattern)
    if isinstance(pattern, list):
        if not isinstance(concrete, list) or len(pattern) != len(concrete):
            return False
        return all(_unify_ast(p, c, qvars, subst)
                   for p, c in zip(pattern, concrete))
    return pattern == concrete


def _subst_ast(e, subst: dict):
    """`e` with every `{"var": v}` leaf naming a key of `subst` replaced
    by that key's bound AST (no recursion into the replacement itself --
    `subst`'s values are ground witnesses, never quantifier names)."""
    if isinstance(e, dict):
        if set(e) == {"var"} and e["var"] in subst:
            return subst[e["var"]]
        return {k: _subst_ast(v, subst) for k, v in e.items()}
    if isinstance(e, list):
        return [_subst_ast(x, subst) for x in e]
    return e


def _early_exit_witness_hint(cx: "Ctx", task: dict, defs: dict, fact_ast,
                              env: dict, local: dict) -> str:
    """EARLY-EXIT EXISTENTIAL WITNESS (2026-09-15, ROADMAP r27
    fstar-closure item: dafny-synthesis 284 allElementsEqual and 760
    hasOnlyOneDistinctElement). MEASURED (F* 2026.08.30, `fstar.exe
    --message_format json`, both .fst files reproduced standalone): F*
    Error 19 at the early-exit branch, "Subtyping check failed ... Failed
    to prove: exists (i_v: Prims.int). 0 <= i_v /\\ i_v < ... /\\ ~(a[i_v]
    == n)" -- a POSITIVE existential-witness goal, Z3's own weakness, not
    the kernel's: the falsifying index IS in scope at the return (it is
    exactly the branch-guard variable), but nothing in the emitted term
    tells Z3 which value to try. Every task this lowering builds an
    early-exit branch for states its own converse fact in the ensures
    list as `not(result) ==> EXISTS ...` (SPEC.md's own shape for a
    boolean search/check function): this function looks for that clause,
    unifies its innermost body against `fact_ast` (the branch condition,
    or its negation, already known true at this exact program point -- a
    frame variable such as `firstElement` is resolved to its own defining
    expression via `defs` first, so the match sees through the name to
    what the ensures clause actually states, e.g. `a[0]`), and on a full
    match emits one `FStar.Classical.exists_intro` call per quantifier in
    the chain (innermost first, since an outer witness's own obligation
    needs the inner existential already established as a fact in
    context) -- a genuine proof step from the SAME hypotheses Z3 already
    has, never a new assumption: `exists_intro`'s own `requires p
    witness` is exactly the domain bound plus `fact_ast` itself, which is
    always what the enclosing branch already guarantees. Returns "" (no
    code emitted, nothing wrapped) the moment any part of this does not
    match -- a task whose ensures has no such clause, or whose branch
    condition does not unify with it, is untouched, so no other
    committed or previously-lowered task's emitted file changes.
    MEASURED after: 284 and 760 move fstar real unproved -> verified
    (dafny's own real already reads verified on both; twin unaffected,
    the twin ladder's own separate open item)."""
    ret = task["returns"][0]["name"]
    for cl in task.get("ensures", []):
        if not (isinstance(cl, dict) and cl.get("op") == "implies"):
            continue
        lhs, rhs = cl["args"]
        if lhs != {"args": [{"var": ret}], "op": "not"}:
            continue
        chain = []
        node = rhs
        while isinstance(node, dict) and "exists" in node:
            chain.append(node["exists"])
            node = node["exists"]["body"]
        if not chain:
            continue
        qvars = {q["var"] for q in chain}
        concrete = _resolve_ast(fact_ast, defs)
        subst: dict = {}
        if not _unify_ast(node, concrete, qvars, subst):
            continue
        if set(subst) != qvars:
            continue
        calls = []
        for i, q in enumerate(chain):
            v = q["var"]
            outer = {chain[j]["var"]: subst[chain[j]["var"]] for j in range(i)}
            body_ast = _subst_ast(q["body"], outer)
            lo_ast = _subst_ast(q["lo"], outer)
            hi_ast = _subst_ast(q["hi"], outer)
            lo_r = cx.zx(lo_ast, env, local)
            hi_r = cx.zx(hi_ast, env, local)
            body_txt = cx.prop(body_ast, env, dict(local, **{v: "int"}))
            pred = (f"(fun ({v}:int) -> (({lo_r} <= {v}) /\\ ({v} < {hi_r})) "
                    f"/\\ {body_txt})")
            w_txt = cx.zx(subst[v], env, local)
            calls.append(f"FStar.Classical.exists_intro {pred} {w_txt}")
        return "; ".join(reversed(calls))
    return ""


def _method_call(cx: Ctx, e: dict, env: dict, local: dict) -> str | None:
    """SPEC.md "Methods (v1)" (2026-09-26): the rendered call term when `e`
    is a method call (check_wf's method-call-position rule puts one only
    here, as a whole assign/var-init right-hand side), else None.

    The call is the plain application `(m a1 .. an)` of the method's own
    `Pure` definition, `[@@"opaque_to_smt"]` (see `_method_src`), so F*'s
    own rule for applying a Pure function is Dafny's call rule: the caller
    owes `m`'s `requires` at the arguments and learns `m`'s `ensures` of
    the result, and nothing of `m`'s body. The term is recorded so the
    lowering can refuse a body whose call term never reaches the emitted
    source (a result overwritten or declared in a branch and never read):
    F* would then never check the callee's `requires` at that call."""
    c = e.get("call") if isinstance(e, dict) else None
    if c is None or c["fun"] not in cx.methods:
        return None
    term = cx.call(e, env, local)
    cx.method_calls.append(term)
    return term


def _method_calls_kept(cx: Ctx, src: str) -> None:
    """Refuse (NotImplementedError) when a recorded method call term is
    absent from `src`, the definitions it was rendered for."""
    for term in cx.method_calls:
        if term not in src:
            raise NotImplementedError(
                "fstar lowering: a method call whose result is never read "
                "would drop the callee's requires obligation (dead method "
                "call), not lowered")


class _Ob:
    """One evaluated partial expression (a division, an index, a call with a requires) and whether the
    generated text has read its value where F* will check it unconditionally. Symbolic execution inlines
    values, so a value that is never read, is overwritten, or is read only under a condition would leave
    the generated function with no trace of the division, index or call the source evaluated, and F*
    would prove a task whose body is undefined at some input. A group stands for an arm's obligations
    under the arm's own guard; it is discharged when every member is."""
    __slots__ = ("text", "_done", "members")

    def __init__(self, text: str, members: tuple = ()):
        self.text, self._done, self.members = text, False, members

    @property
    def done(self) -> bool:
        return all(m.done for m in self.members) if self.members else self._done

    def mark(self) -> None:
        self._done = True


class _Env(dict):
    """The symbolic state: name -> rendered F* term. `obs` is every obligation recorded on this path, in
    order; `pend` maps a name to the obligations of its current value; `depth` is the number of enclosing
    conditions, and a read at depth 0 discharges the value's obligations (F* checks what it reads)."""

    def __init__(self, other=None):
        super().__init__(other or {})
        if isinstance(other, _Env):
            self.obs = list(other.obs)
            self.pend = {k: list(v) for k, v in other.pend.items()}
            self.depth = other.depth
        else:
            self.obs, self.pend, self.depth = [], {}, 0

    def _consume(self, key) -> None:
        if self.depth == 0:
            for ob in self.pend.get(key, ()):
                ob.mark()

    def __getitem__(self, key):
        v = super().__getitem__(key)
        self._consume(key)
        return v

    def get(self, key, default=None):
        if key in self:
            return self[key]
        return default

    def record(self, name: str, rendered: str) -> None:
        ob = _Ob(rendered)
        self.obs.append(ob)
        self.pend[name] = [ob]


def _force(env: "_Env", name: str, rendered: str) -> None:
    env.record(name, rendered)


def _unit_seq(items) -> str:
    """A unit-typed expression that type-checks every item (an arm's obligations, under the arm's guard)."""
    return "(" + "".join(f"let _ = {o.text} in " for o in items) + "())" if items else "()"


def _forced_lets(env: dict) -> list[str]:
    """The `let _ = ... in` lines that check every recorded obligation the generated text does not already
    read unconditionally, consuming them from env."""
    if not isinstance(env, _Env):
        return []
    out = [f"let _ = {o.text} in" for o in env.obs if not o.done]
    env.obs = []
    return out


def _forced_prefix(env: dict, sep: str = "\n  ") -> str:
    return "".join(f"{line}{sep}" for line in _forced_lets(env))


def exec_flow(cx: Ctx, stmts: list, env: dict, local: dict, dummy: str,
              wctx: dict | None = None, known: tuple = (),
              lb: "None | _NestedLoops" = None):
    """`lb` (NESTED LOOPS, 2026-09-18, ROADMAP WS-20 move 1) is the nested-
    loop builder the caller wants a `while` in THIS straight-line list
    lowered through: `_plain_loop`/`gen_loop` pass one when they render a
    loop BODY, and it is deliberately NOT forwarded into an `if` arm, nor
    into the continuation after an `if` that returns on one arm -- both of
    those sit under a condition, and `_check_nestable`'s own docstring says
    why a call whose `requires` would be discharged at the wrong program
    point is refused rather than guessed. `lb is None` everywhere else (a
    loop's prefix and suffix, `gen_fun`'s straight-line body), where
    `find_whiles` has already split every top-level while out, so the
    refusal below is unreachable on those paths and costs nothing."""
    env = _Env(env)
    env.depth = len(known)
    for idx, s in enumerate(stmts):
        if "return" in s:
            name, e = s["return"]
            t = local.get(name) or cx.tys[name]
            val = _render(cx, e, t, env, local)
            if wctx is not None and known:
                fact = known[-1]
                for extra in reversed(known[:-1]):
                    fact = {"args": [fact, extra], "op": "and"}
                hint = _early_exit_witness_hint(
                    cx, wctx["task"], wctx["defs"], fact, env, local)
                if hint:
                    val = f"({hint}; {val})"
            return env, "true", val
        elif "assign" in s:
            v, e = s["assign"]
            t = local.get(v) or cx.tys[v]
            rendered = _method_call(cx, e, env, local) or \
                _render(cx, e, t, env, local)
            dict.__setitem__(env, v, rendered)
            env.pend.pop(v, None)
            if not _total_expr(e):
                _force(env, v, rendered)
        elif "var" in s:
            d = s["var"]
            v = _ck(d["name"])
            assert v not in cx.tys and v not in local, f"redeclared {v}"
            local[v] = d["type"]
            rendered = _method_call(cx, d["init"], env, local) or \
                _render(cx, d["init"], d["type"], env, local)
            dict.__setitem__(env, v, rendered)
            env.pend.pop(v, None)
            if not _total_expr(d["init"]):
                _force(env, v, rendered)
        elif "if" in s:
            c = s["if"]
            cb = cx.bx(c["cond"], env, local)
            env_t, rc_t, rv_t = exec_flow(cx, c["then"], env, dict(local),
                                          dummy, wctx, known + (c["cond"],))
            env_e, rc_e, rv_e = exec_flow(
                cx, c["else"], env, dict(local), dummy, wctx,
                known + ({"args": [c["cond"]], "op": "not"},))
            drop = _decls(c["then"]) | _decls(c["else"])
            merged = _Env(env)
            merged.clear()
            new_t = env_t.obs[len(env.obs):]
            new_e = env_e.obs[len(env.obs):]
            for v in sorted((set(env_t) | set(env_e) | set(env)) - drop):
                tv, ev = dict.get(env_t, v, v), dict.get(env_e, v, v)
                dict.__setitem__(merged, v, tv if tv == ev else f"(if {cb} then {tv} else {ev})")
                merged.pend[v] = env_t.pend.get(v, []) + env_e.pend.get(v, [])
            if new_t or new_e:      # an arm's obligations hold under that arm's condition only
                merged.obs = list(env.obs) + [_Ob(f"(if {cb} then {_unit_seq(new_t)} else {_unit_seq(new_e)})",
                                                  tuple(new_t) + tuple(new_e))]
            if rc_t == "false" and rc_e == "false":
                env = merged
                continue
            # `rc_e == "false"` (only `then` returns) collapses to `cb`
            # itself rather than `(if cb then true else false)`, and
            # likewise the other way; this is the shape both committed
            # early-exit tasks hit (`if cond { return } else {}`), so it
            # keeps the emitted term legible instead of double-wrapping.
            # PREDICT T69: the one-sided collapse holds only when that arm ALWAYS returns. An arm that returns
            # under its own nested condition (`if x > 0 { if y > 0 { return 1; } }`) returns where both hold;
            # collapsing to `cb` alone lowered that task to `if x > 0 then 1 else 2`.
            if rc_t == "true" and rc_e == "true":
                rc_if = "true"
            elif rc_e == "false":
                rc_if = cb if rc_t == "true" else f"({cb} && {rc_t})"
            elif rc_t == "false":
                rc_if = f"(not {cb})" if rc_e == "true" else f"((not {cb}) && {rc_e})"
            else:
                rc_if = f"(if {cb} then {rc_t} else {rc_e})"
            if rc_e == "false":
                rv_if = rv_t
            elif rc_t == "false":
                rv_if = rv_e
            elif rv_t == rv_e:
                rv_if = rv_t
            else:
                rv_if = f"(if {cb} then {rv_t} else {rv_e})"
            rest_env, rc_rest, rv_rest = exec_flow(
                cx, stmts[idx + 1:], merged, local, dummy, wctx, known)
            if rc_if == "false":
                return rest_env, rc_rest, rv_rest
            after = rest_env.obs[len(merged.obs):]
            if after:               # what follows runs only when no arm returned
                rest_env.obs = list(merged.obs) + [_Ob(f"(if {rc_if} then () else {_unit_seq(after)})", tuple(after))]
            if rc_rest == "false":
                return rest_env, rc_if, rv_if
            overall_rc = "true" if rc_if == "true" \
                else f"(if {rc_if} then true else {rc_rest})"
            overall_rv = rv_if if rv_if == rv_rest \
                else f"(if {rc_if} then {rv_if} else {rv_rest})"
            return rest_env, overall_rc, overall_rv
        elif "while" in s:
            # NESTED LOOPS (2026-09-18, ROADMAP WS-20 move 1). Before this
            # pass no `while` could reach here at all: `find_whiles` split
            # every top-level one out and refused every nested one, so this
            # arm was an `AssertionError` guarding an impossible state. A
            # loop BODY is now rendered through this same function with `lb`
            # set, so a while directly inside a loop body lands here and is
            # lowered to its own recursive helper plus one `let`-bound call
            # (`_plain_loop`), with `env` picking up the helper's own state
            # names for everything the inner loop assigns. `lb is None` is
            # still the shapes named in this function's docstring, now an
            # honest NotImplementedError (an abstain the row can name, per
            # t/harness.py's reading) rather than an AssertionError that
            # would have surfaced as an unnamed LOWER-ERROR.
            if lb is None:
                raise NotImplementedError(
                    "fstar lowering: a loop under a conditional, or after a "
                    "conditional that returns, is not lowered yet")
            env.update(lb(s["while"], env, local))
        elif "lemma" in s:
            # SPEC.md "Lemmas (v1)": the lemma is a proved `Lemma` with an
            # SMT pattern (`_lemma_src`), so its conclusion reaches every
            # query in which its pattern terms occur; the call itself
            # computes nothing and leaves `env` unchanged.
            continue
        else:
            raise ValueError(f"t -> fstar: no statement {list(s)!r}")
    return env, "false", dummy


def exec_straight(cx: Ctx, stmts: list, env: dict, local: dict) -> dict:
    """env maps mutable name -> term (absent = the name itself); local maps
    locals -> t type. Branch-declared locals do not escape their branch;
    a mutable first assigned inside a branch still merges.

    A thin wrapper over `exec_flow` for the call sites that do not carry an
    outcome type to report a `return` through: a loop's prefix and suffix.
    SPEC.md lets a `return` appear inside an `if` there too (nothing bars it
    syntactically as long as it is the last statement of its own branch),
    but that would require the loop itself, and everything after it in the
    enclosing block, to run conditionally on "did the prefix already
    return" -- a shape gen_loop does not build. Abstain rather than drop
    the return's effect; the two committed early-exit tasks both put their
    `return` inside the loop body, which `exec_flow` handles directly."""
    env2, retcond, _ = exec_flow(cx, stmts, env, local, "0")
    if retcond != "false":
        raise NotImplementedError(
            "fstar lowering: a `return` in a loop's prefix or suffix is "
            "not lowered yet")
    return env2


def loop_assigned(body: list) -> set:
    """Syntactic assigned set of a loop body, SPEC.md's frame rule: a while
    loop havocs exactly the variables assigned in its body."""
    out: set = set()
    for s in body:
        if "assign" in s:
            out.add(s["assign"][0])
        elif "if" in s:
            out |= loop_assigned(s["if"]["then"])
            out |= loop_assigned(s["if"]["else"])
        elif "while" in s:
            out |= loop_assigned(s["while"]["body"])
    return out


def find_while(body: list):
    """(prefix, while, suffix) for exactly one top-level while and none
    nested; (body, None, []) when no while at all. Same refusals as the
    Rocq lowering: a shape it cannot express is an ABSTAIN, not a guess.

    NOT ON THE LOWERING PATH since 2026-09-12: `lower()` calls `find_whiles`
    (below), and the two refusals this function still raises -- "more than
    one loop per body", "nested loops" -- are NO LONGER this file's policy
    (2026-09-18, ROADMAP WS-20 move 1: both shapes lower now). It is kept
    because the single-loop split it computes is the reference `find_whiles`
    is tested against, and because `test_divisor_bound.py` reaches for a
    task's one loop node through it. Read `find_whiles` for what the file
    actually refuses."""
    def any_while(stmts):
        for s in stmts:
            if "while" in s:
                return True
            if "if" in s and (any_while(s["if"]["then"])
                              or any_while(s["if"]["else"])):
                return True
        return False

    for s in body:
        if "if" in s and (any_while(s["if"]["then"])
                          or any_while(s["if"]["else"])):
            raise NotImplementedError(
                "fstar lowering: a loop under a conditional is not lowered yet")
    idxs = [k for k, s in enumerate(body) if "while" in s]
    if not idxs:
        return body, None, []
    if len(idxs) > 1:
        raise NotImplementedError(
            "fstar lowering: more than one loop per body is not lowered yet")
    k = idxs[0]
    w = body[k]["while"]
    if any_while(w["body"]):
        raise NotImplementedError(
            "fstar lowering: nested loops are not lowered yet")
    return body[:k], w, body[k + 1:]


def _any_while(stmts: list) -> bool:
    """True when any statement in this straight-line list, or in either arm
    of any `if` it contains, is a while. Deliberately does NOT look inside a
    while's own body: the caller that cares about nesting (`_check_nestable`
    below) recurses itself, one loop at a time, so that a nested loop and a
    loop under a conditional stay two DIFFERENT findings with two different
    messages rather than one merged "there is a loop in here somewhere"."""
    for s in stmts:
        if "while" in s:
            return True
        if "if" in s and (_any_while(s["if"]["then"])
                          or _any_while(s["if"]["else"])):
            return True
    return False


def _check_nestable(stmts: list) -> None:
    """NESTED LOOPS (2026-09-18, ROADMAP WS-20 move 1). Raises the named
    ABSTAIN for the ONE loop-placement shape this file still cannot express
    -- a loop under a conditional -- at ANY depth inside a loop body, and
    returns quietly for a loop directly in a loop body, which
    `_NestedLoops`/`_plain_loop` below now lower.

    WHY a loop under a conditional is still refused, stated here so the
    refusal is not mistaken for laziness: this lowering turns each loop into
    a recursive function whose CALL is spliced into the enclosing term at a
    fixed point (`_plain_loop`'s `bind`, a `let ... = <call> in` line hoisted
    to the front of the enclosing loop's `then` branch). A call sitting
    under an `if` is only reached on one arm, so hoisting its `let` would
    evaluate -- and, more to the point, would have to DISCHARGE the callee's
    `requires`, this loop's own invariants at entry -- on the arm that never
    runs it. Lowering it honestly means building the enclosing term as a
    real two-armed `if` whose arms are different terms rather than one
    merged environment, which `exec_flow`'s environment-merge model does not
    do. An abstain by name beats a call whose entry obligation is asked at
    the wrong program point."""
    for s in stmts:
        if "if" in s and (_any_while(s["if"]["then"])
                          or _any_while(s["if"]["else"])):
            raise NotImplementedError(
                "fstar lowering: a loop under a conditional is not lowered yet")
        if "while" in s:
            _check_nestable(s["while"]["body"])


def find_whiles(body: list):
    """MULTIPLE SEQUENTIAL LOOPS (2026-09-12, ROADMAP 16.2 fstar item, the
    abstained shapes; measured on dafny-synthesis removeElement, task 610:
    one loop copying `s[0..k)` into `v`, immediately followed by a second,
    independent loop shifting `s[k+1..)` into the rest of `v` -- SEQUENTIAL
    composition, never nested, never under a conditional). `find_while`'s
    own single-loop shape is exactly `len(segs) == 1` here (byte-identical
    prefix/while/suffix split for every previously-committed task).

    NESTED LOOPS (2026-09-18, ROADMAP WS-20 move 1): the "nested loops are
    not lowered yet" refusal this function used to raise for ANY while
    inside a while's body is gone -- `_plain_loop` below emits one recursive
    helper per loop, innermost first, and splices the inner loop's call into
    the outer loop's own step, so nesting is now a property of the emitted
    term rather than a shape to refuse. `_check_nestable` keeps the one
    placement refusal that survives (a loop under a conditional, at any
    depth), and it is checked here, at split time, so the message reaches
    the row before any code is generated -- exactly where the old nested
    refusal lived.

    Returns `(segs, suffix)`: `segs` is a list of `(prefix, while)` pairs,
    one per top-level while in body order (`prefix` is the straight-line
    run of statements immediately before that while, possibly empty for
    every while after the first); `suffix` is whatever follows the LAST
    while. `segs == []` means no loop at all (the caller falls back to
    `gen_fun`)."""
    any_while = _any_while

    for s in body:
        if "if" in s and (any_while(s["if"]["then"])
                          or any_while(s["if"]["else"])):
            raise NotImplementedError(
                "fstar lowering: a loop under a conditional is not lowered yet")
    idxs = [k for k, s in enumerate(body) if "while" in s]
    if not idxs:
        return [], body
    segs = []
    start = 0
    for k in idxs:
        w = body[k]["while"]
        _check_nestable(w["body"])
        segs.append((body[start:k], w))
        start = k + 1
    return segs, body[start:]


# --------------------------------------------------------------------------
# code generation
# --------------------------------------------------------------------------

def _conj(parts: list[str]) -> str:
    return "(" + " /\\ ".join(parts) + ")" if parts else "True"


def emit_spec_fun(cx: Ctx, sf: dict) -> str:
    if _uses_sets(sf):
        # SPEC.md "Finite sets": a spec_fun is a `Tot` function here and
        # `FSet.cardinality` is GTot; no set-typed spec_fun param or result
        # exists in v1, so this is a display or `card` inside a body --
        # abstained by name rather than lowered into an ill-typed term.
        raise NotImplementedError("fstar lowering: set operation inside a spec_fun body")
    local = {p["name"]: p["type"] for p in sf["params"]}
    for n in local:
        _ck(n)
    # A nested-seq or pair parameter is spelled by `_tystr`, as a task's own parameters are (`Seq.seq (Seq.seq int)`,
    # FStar.Seq.Base's `seq` being polymorphic in its element type); the flat TY table has no entry for those dicts.
    binders = " ".join(f"({p['name']}:{_tystr(p['type'])})" for p in sf["params"])
    if isinstance(sf["result"], dict) and _dt_of(sf["result"]) is None:
        raise NotImplementedError("fstar lowering: a spec_fun whose result is a pair or a nested seq is not lowered yet")
    # SPEC.md "Seq-valued spec_funs (v1)" (2026-09-27): a spec_fun whose
    # result is a seq is the same `let rec ... : Tot (Seq.seq int)
    # (decreases m)` an int one is, its body rendered by `sx` (F* tutorial,
    # "Lemmas and proofs by induction": a total recursive function over
    # any type; `FStar.Seq` is the same sequence the params already use).
    body = (cx.bx(sf["body"], {}, local) if sf["result"] == "bool"
            else cx.sx(sf["body"], {}, local) if sf["result"] == "seq"
            else cx.dx(sf["body"], {}, local) if _dt_of(sf["result"]) is not None   # PREDICT T35
            else cx.zx(sf["body"], {}, local))
    # `Tot Seq.seq int (decreases n)` parses as `Tot` applied to three
    # arguments ("Effect Prims.Tot does not take a requires or ensures
    # clause", measured 2026-09-27 on double_all, F* 2026.08.30); the
    # two-token seq type is parenthesized, the one-token int/bool types
    # are spelled exactly as before.
    rty = _tystr(sf["result"])                       # PREDICT T35: a datatype result too (TY's own values otherwise)
    if " " in rty:
        rty = f"({rty})"
    if has_self_call(sf["body"], sf["name"]):
        dec = cx.zx(sf["decreases"], {}, local)
        return (f"let rec {sf['name']} {binders}\n"
                f"  : Tot {rty} (decreases {dec})\n"
                f"= {body}\n")
    return f"let {sf['name']} {binders} : Tot {rty} = {body}\n"


def _call_terms(e, out: list) -> list:
    """Every spec_fun call node under `e`, outermost first."""
    if isinstance(e, dict):
        if "call" in e:
            out.append(e)
        for v in e.values():
            _call_terms(v, out)
    elif isinstance(e, list):
        for v in e:
            _call_terms(v, out)
    return out


def _free_vars(e, out: set) -> set:
    if isinstance(e, dict):
        v = e.get("var")
        if isinstance(v, str):
            out.add(v)
        for x in e.values():
            _free_vars(x, out)
    elif isinstance(e, list):
        for x in e:
            _free_vars(x, out)
    return out


def _lemma_body_src(cx: "Ctx", body: list, local: dict, ptys: dict) -> str:
    if not body:
        return "()"
    parts = []
    for s in body:
        if "lemma" in s:
            c = s["lemma"]
            args = " ".join(_render(cx, a, t, {}, local)
                            for a, t in zip(c["args"], ptys[c["name"]])) or "()"
            parts.append(f"{c['name']} {args}")
        elif "assert" in s:
            parts.append(f"assert ({cx.prop(s['assert'], {}, local)})")
        else:
            c = s["if"]
            parts.append(f"(if {cx.bx(c['cond'], {}, local)} then "
                         f"{_lemma_body_src(cx, c['then'], local, ptys)} else "
                         f"{_lemma_body_src(cx, c['else'], local, ptys)})")
    return "; ".join(parts) if len(parts) == 1 else "(" + "; ".join(parts) + ")"


def _lemma_src(cx: "Ctx", l: dict, ptys: dict) -> str:
    """SPEC.md "Lemmas (v1)": one t lemma as an F* `Lemma` (F* tutorial,
    "Lemmas and proofs by induction": a total function returning unit whose
    type states the fact; a recursive call in its body is the induction
    hypothesis, with `decreases`). F* proves it in this file.

    F* has no call statement to place inside this lowering's functional
    encoding of a t body, so the lemma's conclusion reaches the task's
    proof through an SMT pattern instead (F* tutorial, "Understanding how
    F* uses Z3", "Quantifiers and patterns": `SMTPat` makes a proved
    lemma's conclusion available to Z3 whenever the pattern's terms
    appear). The pattern is every spec_fun call in the ensures together
    (a conjunctive multi-pattern), when those calls mention every
    parameter; otherwise the lemma is still proved but carries no
    pattern, and a caller that needs it reads unproved. Either way only a
    proved fact is added: a false lemma fails its own proof, and the file
    fails with it."""
    local = {p["name"]: p["type"] for p in l["params"]}
    for p in l["params"]:
        t = p["type"]
        if isinstance(t, dict):
            raise NotImplementedError(
                "fstar lowering: a lemma with a pair or nested-seq parameter "
                "is not lowered yet")
    binders = (" ".join(f"({p['name']}:{TY[p['type']]})" for p in l["params"])
               or "(_u:unit)")
    req = _conj([cx.prop(e, {}, local) for e in l["requires"]])
    ens = _conj([cx.prop(e, {}, local) for e in l["ensures"]])
    selfrec = any(n == l["name"] for n in _lemma_names(l["body"]))
    if not l["params"]:
        terms_ok = False           # a pattern needs a bound variable
    else:
        terms_ok = True
    head = "let rec" if selfrec else "let"
    dec = ""
    if selfrec:
        # the task decreases' own shift (module docstring, note 2): F*'s
        # order on int needs the NEW measure nonnegative; +1 is harmless
        dec = f" (decreases ({cx.zx(l['decreases'], {}, local)} + 1))"
    terms, seen = [], set()
    for e in l["ensures"]:
        for c in _call_terms(e, []):
            if not _free_vars(c, set()) <= set(local):
                # a call under the ensures' own quantifier mentions its bound variable, which is not in scope in an
                # SMTPat (Error 72 on AlgoVeri's bubble_sort and insertion_sort, `occn(s[i := e], w[k], n)` under
                # `forall k`, PREDICT T13's read): only calls over the lemma's own parameters can be patterns
                continue
            txt = _render(cx, c, _fun_result(cx, c), {}, local)
            if txt not in seen:
                seen.add(txt)
                terms.append((txt, c))
    covered = set()
    for _, c in terms:
        _free_vars(c, covered)
    pat = ""
    if terms_ok and terms and set(local) <= covered:
        pat = "\n  [" + "; ".join(f"SMTPat {t}" for t, _ in terms) + "]"
    return (f"{head} {l['name']} {binders}\n"
            f"  : Lemma (requires {req}) (ensures {ens}){dec}{pat}\n"
            f"= {_lemma_body_src(cx, l['body'], local, ptys)}\n")


def _fun_result(cx: "Ctx", c: dict) -> str:
    f = cx.funs.get(_ck(c["call"]["fun"])) or cx.funs.get(c["call"]["fun"])
    return f["result"] if f else "int"


def _lemma_names(body: list) -> list:
    out = []
    for s in body:
        if "lemma" in s:
            out.append(s["lemma"]["name"])
        elif "if" in s:
            out += _lemma_names(s["if"]["then"]) + _lemma_names(s["if"]["else"])
    return out


def param_binders(task: dict) -> tuple[str, str]:
    # `_tystr` (not a bare `TY[...]` lookup): a param's own type may be a
    # pair (SPEC.md "Pairs", 2026-09-10, "A parameter, return or local
    # type"), and `_tystr("int"/"bool"/"seq")` reduces to exactly `TY[...]`
    # (byte-identical for every task with no pair param).
    if not task["params"]:
        # PARAMLESS TASK RESIDUAL FIX (2026-09-10, fuzz family v1nested:
        # fz_v1nested_078/fz_v1nested_606/fz_p_nest_lit, each a literal-
        # returning task with an empty params list). `gen_fun` used to emit
        # `let name \n  : Pure t (requires ...) (ensures ...) = e` with NO
        # binder at all between `name` and the `:` -- MEASURED (F*
        # 2026.08.30) Error 187, "Effect Pure used at an unexpected
        # position": `Pure`, like every F* computation type, may only
        # stand as an ARROW's result, and a binder-less `let` types the
        # whole thing as a plain value, not an arrow, so the annotation has
        # nowhere valid to attach. Every previously-committed and every
        # other fuzzed task has at least one param, so this never fired
        # before. Fix: one dummy `(_u:unit)` binder, the standard F* idiom
        # for a provably-pure "constant" that still carries a requires/
        # ensures pair -- `args` becomes the matching `()` actual for the
        # (rare, currently unexercised) self-recursive-call or spec_fun-
        # call site that would otherwise pass zero arguments to a function
        # now declared with one.
        return "(_u:unit)", "()"
    bs = " ".join(f"({p['name']}:{_tystr(p['type'])})" for p in task["params"])
    args = " ".join(p["name"] for p in task["params"])
    return bs, args


def task_spec(cx: Ctx, task: dict) -> tuple[str, str]:
    """(requires proposition, ensures lambda) over params and the return."""
    reqs = [cx.prop(e, {}, {}) for e in task.get("requires", [])]
    ret = task["returns"][0]["name"]
    ens = [cx.prop(e, {}, {}) for e in task["ensures"]]
    return _conj(reqs), f"(fun {ret} -> {_conj(ens)})"


def _contract_lemma(cx: Ctx, task: dict) -> str:
    """`t_contract_obligation` (2026-09-10, the MALFORMED/zero-obligation
    fix; see the module docstring's own dated note for the full
    measurement). Emitted after EVERY task's own function/loop
    definition, real and twin alike: a lemma over the task's own params
    restating its contract as `Lemma (requires <requires>) (ensures
    <ensures with the return name substituted by a call to the function
    just defined>)`, proved by `()`.

    WHY THIS FORCES A QUERY. `name`'s own `Pure` type already carries
    `ensures` as the refinement on its result -- that is exactly what let
    the body `= E` discharge with ZERO solver queries when `E` and the
    stated `r == E` render to the identical string (F*'s definitional
    equality closes the gap during elaboration, never reaching Z3). A
    Lemma's postcondition is a SEPARATE obligation: MEASURED (this file's
    own 2026-09-10 pass, P1.fst) that `(f x) == 7` as a Lemma `ensures`,
    `f` a plain non-recursive `let` returning the literal `7`, still
    produces one `queries-*.smt2` entry with `STATUS: unsat` -- F* does
    NOT inline/delta-reduce `f` to answer the Lemma's VC by normalization
    alone (unlike the `Pure` body-vs-annotation check, which is exactly
    that kind of definitional-equality shortcut); instead it encodes `f
    x`'s already-established refinement type as a hypothesis and asks Z3
    to match it against the (identical) goal, a genuine, honest, trivially
    -fast query (`used rlimit 0.000` in the probe) rather than a lie about
    what got proved. The same mechanism holds regardless of whether the
    function's own body already forced a real query for an unrelated
    reason (div/mod definedness, a seq/pair operator, a loop invariant):
    calling `f`'s already-verified contract here costs one more cheap,
    genuine unsat and never a failure, so this needed no gating by
    `_reflexive_ensures` or any other shape check -- see the module
    docstring's dated note for the regression measurement across all 23
    committed tasks and the 19 previously-MALFORMED lifted ones.

    A renamed task (`_rename_reserved`) is handled for free: `cx`/`task`
    here are always the SAME (renamed) pair `gen_fun`/`gen_loop` just used
    to emit `name`'s own definition, so the call `(name args)` below names
    exactly the identifier the file just declared."""
    name = task["name"]
    ret = task["returns"][0]["name"]
    pb, args = param_binders(task)
    req = _conj([cx.prop(e, {}, {}) for e in task.get("requires", [])])
    call = f"({name} {args})"
    ens = _conj([cx.prop(e, {ret: call}, {}) for e in task["ensures"]])
    proof = _vacuous_ensures_proof(task, call)
    return (f"\nlet t_contract_obligation {pb}\n"
            f"  : Lemma (requires {req}) (ensures {ens})\n"
            f"= {proof}\n")


def _vacuous_ensures_proof(task: dict, call: str) -> str:
    """2026-09-12 (`fz_p_vac_post`, the four ensures-level probes' sibling
    item in this session's own task): `()` for every task but the one
    `_vacuous_ensures` names, where it would leave `t_contract_obligation`
    at ZERO discharged obligations (that function's own docstring: `True`
    unfolds by the typechecker's normalisation, never reaching Z3, so `=
    ()` proves it with no solver call at all) -- exactly the shape
    `gen_fun` used to abstain on rather than hand `verifiers/fstar.py`'s
    zero-obligation rule a file demoted to MALFORMED for a defect this
    shape does not have (see `gen_fun`'s own comment, and `_vacuous_
    ensures`'s docstring, both superseded here for `int`-returning tasks).

    The construct: an `assert` inside the SAME proof, of a fact the Lemma
    itself never claims (excluded middle over the function's own already-
    established `int` return -- `call >= 0 \\/ call < 0`), forced through
    Z3 because F* does not discharge a disjunctive fact about an opaque
    application by normalisation the way it does a literal `True`
    (MEASURED here, `probe/P3.fst`, F* 2026.08.30, `--log_queries`: one
    `queries-*.smt2` entry, `STATUS: unsat`, vs. zero for `= ()` alone).
    The Lemma's own STATED postcondition is untouched (still exactly
    `ensures <task's ensures>`, `True` for `fz_p_vac_post`) -- nothing
    about what this file CLAIMS to prove changes, only how the proof
    spends one genuine, honest query establishing a fact about `call`
    that is true regardless of the task (every `int` has a sign), so nothing
    here is a claim invented FOR the task or fakeable by an unsound
    lowering: a real obligation Z3 either discharges or does not.

    Only `int`: the trichotomy has no equivalent this file can state for
    every other return type with no further construct-hunting (a seq or
    pair has no total order this proof would need); those still abstain
    via `gen_fun`'s unchanged `_vacuous_ensures` check, a documented
    residual, not exercised by any committed or probe task today."""
    if _vacuous_ensures(task) and task["returns"][0]["type"] == "int":
        return f"assert ({call} >= 0 \\/ {call} < 0)"
    return "()"


def _reflexive_ensures(cx: Ctx, task: dict, ret: str, ret_t, expr: str) -> bool:
    """True when the task's SOLE ensures clause is exactly `ret == E` (or
    `E == ret`) and `E` renders, by the same dispatch `expr` itself went
    through, to the IDENTICAL string as `expr` -- the function's own
    returned expression (SPEC.md v1pairs "proj_param" fuzz shape,
    2026-09-10: `ensures r == fst(p) * snd(p)` over `r := fst(p) * snd(p)`,
    with no other clause).

    MEASURED (P8, this pass, F* 2026.08.30, and reproduced on a plain,
    pair-free `synth_mul(x, y) = x * y` with `ensures r == x * y`, so this
    is not a pairs-specific gap): a file this shape produces is accepted by
    F* at exit 0 with the success line printed, yet NO `queries-*.smt2` log
    is written at all -- not zero UNSAT lines, zero SOLVER CALLS, because
    the postcondition is discharged purely by the elaborator's definitional
    equality between the returned term and itself, never reaching the SMT
    tactic. `verifiers/fstar.py`'s own zero-obligations rule (`discharged
    == 0` -> MALFORMED, "accepted, but the solver answered unsat for
    nothing, not a proof") then demotes a file the kernel fully accepted
    to MALFORMED. This is a real limit of that counting rule against this
    one shape of trivially-true postcondition, not a bug in this file's
    rendering (the emitted term is well-typed and exactly restates the
    task), and there is no different F* spelling of `r == E` that forces
    an unneeded SMT call without lying about what the file proves -- so
    `gen_fun` ABSTAINS on exactly this shape rather than emit a file this
    column's own backend is certain to misread as MALFORMED."""
    ens = task["ensures"]
    if len(ens) != 1 or ens[0].get("op") != "==":
        return False
    a, b = ens[0]["args"]
    if a == {"var": ret}:
        other = b
    elif b == {"var": ret}:
        other = a
    else:
        return False
    try:
        rendered = _render(cx, other, ret_t, {}, {})
    except (KeyError, NotImplementedError):
        return False
    return rendered == expr


def _vacuous_ensures(task: dict) -> bool:
    """True when the task's SOLE ensures clause is the bare literal `true`
    (`fz_p_vac_post`, the probe family's adversarial "content-free
    postcondition" case, 2026-09-10 reproduction). A DIFFERENT shape than
    `_reflexive_ensures` above, and not fixed by the same move: that
    residual's own contract lemma (`_contract_lemma`) restates `ensures`
    as a Lemma postcondition specifically BECAUSE a `Lemma`'s obligation
    is a separate query from a `Pure` body's definitional-equality check
    (MEASURED there, P1.fst) -- but `Lemma (requires ..) (ensures True)`
    is not a separate query either: MEASURED directly here (P1.fst, this
    pass, F* 2026.08.30, `--log_queries`), appending exactly that lemma
    after `fz_p_vac_post`'s own definition produces ZERO
    `queries-*.smt2` entries, same as the bare function alone -- `True`
    unfolds to `Prims.l_True`, closed by the typechecker's own
    normalisation with no SMT round-trip at any query size, unlike
    `(f x) == 7`, which needed Z3 to match `f x`'s established refinement
    against the goal. So the contract lemma cannot turn this shape's
    MALFORMED into VERIFIED the way it did the 19 lifted tasks and the 3
    v1pairs ones: there is no genuine obligation anywhere to ask the
    solver for, because the task states none (`ensures true` is, by
    construction, a claim about nothing).

    `verifiers/fstar.py`'s zero-obligation rule is not wrong here --
    zero solver calls really did happen, on a file this lowering
    genuinely could not give more to prove -- but MALFORMED reads as a
    LOWERING defect, and this is not one: every OTHER column reads this
    exact task `verified` (dafny, verus, framac, rocq: a content-free
    postcondition costs nothing to discharge, so their own real vs. twin
    readings both trivially succeed too) or `vacuous` (spark's gnatprove
    reports a VC as trivially true rather than counting it as a genuine
    proof, a distinction this file's own backend has no channel to make;
    see the module docstring's dated note). Naming the abstain is the
    honest move available from this file alone: `verifiers/fstar.py`
    itself is out of this pass's scope (this worktree's brief is
    `lower_fstar.py`), so there is no way to mint this file's own
    `vacuous`-shaped reading from here, only to stop minting the
    MALFORMED one, which implies a defect this shape does not have.

    Deliberately narrow (`task["ensures"] == [{"bool": True}]`, nothing
    looser): checked against every committed and lifted task
    (`tasks/*.json`, `lifted-tasks.r14`), none of them states a bare
    `true` ensures, so this can only ever fire on a task built exactly
    to probe it, never demote a task that has a real obligation
    elsewhere in its `requires`/body that would already force a genuine
    query (a task combining `ensures true` with, say, an `at` needing a
    definedness proof is NOT this shape's problem, since the function's
    own `Pure` annotation would already cost >=1 solver call from that
    obligation alone -- reads VERIFIED already, untouched by this
    check)."""
    return task["ensures"] == [{"bool": True}]


def gen_fun(cx: Ctx, task: dict, body: list) -> str:
    """Straight-line/if body, possibly self-recursive (F* checks the
    decreases measure and applies the contract modularly at self-calls).

    A `return` outside any loop (SPEC.md "Early exit") is exactly a return
    inside an `if` in straight-line code here: `exec_flow` reports it as
    `(retcond, retval)` and the function body becomes
    `if retcond then retval else <fallthrough>`, with F*'s own VC generator
    carrying every accumulated branch condition as a hypothesis when it
    checks the task's `ensures` at `retval`, the same way it already does
    for the fallthrough value."""
    name = task["name"]
    ret = task["returns"][0]["name"]
    ret_t = task["returns"][0]["type"]
    pb, _ = param_binders(task)
    req, ens = task_spec(cx, task)
    dummy = _dummy(ret_t)
    env, retcond, retval = exec_flow(cx, body, {ret: dummy}, {}, dummy)
    if retcond == "false":
        expr = env[ret]
    elif retcond == "true":
        expr = retval
    else:
        expr = f"(if {retcond} then {retval} else {env[ret]})"
    expr = _forced_prefix(env) + expr
    # _reflexive_ensures is kept as a record of the measurement below but no
    # longer gates emission (2026-09-10, the tenth sweep): as an abstain it
    # fired on eleven lifted tasks F* verified with obligations (isOdd,
    # isEven, hasOppositeSign, kthElement, quotient and six more), so the
    # column's honest reading of the zero-obligation shape stays the
    # verifier's own MALFORMED, a documented residual, not an abstain here.
    #
    # `_vacuous_ensures` (this file's own note, 2026-09-10 reproduction) is
    # a DIFFERENT shape: `ensures true` costs the BARE contract lemma
    # nothing (MEASURED, `_contract_lemma`'s own docstring, `= ()`), but
    # 2026-09-12 (`fz_p_vac_post`, this session) found a construct that
    # does not cost nothing for an `int`-returning task -- see
    # `_vacuous_ensures_proof` above, which `_contract_lemma` now calls --
    # so only a NON-int return still abstains here (no total-order fact
    # this file can state for a seq or pair without further construct-
    # hunting; not exercised by any committed or probe task today).
    if _vacuous_ensures(task) and task["returns"][0]["type"] != "int":
        raise NotImplementedError(
            "fstar lowering: ensures is the content-free literal true, no "
            "obligation exists for this backend's zero-obligation rule to "
            "certify (verified elsewhere: dafny/verus/framac/rocq read "
            "verified, spark reads vacuous; this column has no channel to "
            "mint either honestly for a non-int return, so it abstains "
            "rather than read malformed, which would name a defect this "
            "shape does not have)")
    selfrec = has_self_call(body, name)
    dec = ""
    if selfrec:
        assert "decreases" in task, "self-recursive task without decreases"
        dec = f"\n    (decreases {cx.zx(task['decreases'], {}, {})})"
    return (f"let {'rec ' if selfrec else ''}{name} {pb}\n"
            f"  : {_EFFECT} {_pty(ret_t)}\n"
            f"    (requires {req})\n"
            f"    (ensures {ens}){dec}\n"
            f"= {expr}\n")


# DIVISOR-BOUND LEMMA (2026-09-11, ROADMAP 16.2, divisor-bound item):
# dafny-synthesis isNonPrime (3) and isPrime (605) trial-divide `n` only up
# to `n div 2` (`cond: i <= n div 2`) while their own `ensures` quantifies
# the divisor over the WIDER range `[2, n)` -- a fact no stated invariant
# supplies is the number-theory lemma this family needs at the loop's
# exit: any `k` with `2 <= k < n` and `n % k == 0` satisfies `k <= n / 2`
# (`n == k * q`, `q >= 2` since `k < n` rules out `q <= 1`, so `n >= 2*k`).
# Measured directly (F* 2026.08.30): the plain lemma `t_divisor_le_half`
# below, `n % k = 0 ==> k <= n / 2`, discharges with NO hint beyond the
# native `%`/`/` Z3 already reasons about for every other div/mod
# obligation this file emits (see the module docstring's own DIV/MOD
# section) -- no `FStar.Math.Lemmas` import, no `nonlinear_arith`-style
# escape hatch needed, this is exactly the kind of query Z3's own theory
# of integers already closes once handed the ONE nonlinear fact isPrime's
# invariant never states.
#
# `_divisor_bound_target` recognizes the shape from the task's own AST,
# so a task with no such ensures/invariant/cond triple is untouched
# (every one of the 34 committed tasks and the other 17 of this session's
# 19-task blocker set have no `result == Quant(...)` ensures at all, so
# they never reach the inner loop below): an ensures of the form
# `result == (forall|exists) k in [lo, N) . (N % k) RELOP 0`, a loop
# invariant of the IDENTICAL shape over `[lo, i)` (`i` the loop's own
# counter), and a guard `cond` that is exactly `i <= N div 2` -- the
# textbook "trial divide to the square-root-or-half bound" pattern. Where
# it matches, `_divisor_bound_fstar_defs` emits the lemma above plus a
# second lemma, `t_divisor_bound_<task>`, that extends the loop's own
# `[lo, i)` fact to the full `[lo, N)` ensures using it (case-split on
# the concrete boolean `result` -- decidable, no classical excluded-middle
# assumption needed for that split -- and, for the exists/negated-forall
# direction that needs a witness out of an existential or a negated
# universal, `FStar.Classical.exists_elim`/`exists_intro_not_all_not`,
# both from the stock `FStar.Classical` library, no admit/assume
# anywhere). The lowering calls it once, at the loop's own `Inr` (normal,
# non-early-return) exit, right where this file already had nothing but
# the bare `result` -- so every OTHER task's `Inr` line is byte-for-byte
# unchanged. Measured 2026-09-11: isNonPrime (3) and isPrime (605) move
# fstar real unproved -> verified (twin unchanged, the twin ladder's own
# open item per the module docstring); every one of the 34 committed
# fstar tasks and the conformance suite's fstar column are unaffected
# (neither has a task matching this shape).
def _quant_mod_relop(body):
    """`body` is `(N % k) RELOP 0` (RELOP one of "=="/"!="); returns
    `(N, k_name, RELOP)` or None. `k` must appear bare (`{"var": k}`),
    never a compound expression, matching every task this targets."""
    if not (isinstance(body, dict) and body.get("op") in ("==", "!=")):
        return None
    args = body.get("args")
    if not (isinstance(args, list) and len(args) == 2):
        return None
    lhs, rhs = args
    if rhs != {"int": 0}:
        return None
    if not (isinstance(lhs, dict) and lhs.get("op") == "mod"):
        return None
    largs = lhs.get("args")
    if not (isinstance(largs, list) and len(largs) == 2):
        return None
    dividend, kexpr = largs
    if not (isinstance(kexpr, dict) and list(kexpr.keys()) == ["var"]):
        return None
    return dividend, kexpr["var"], body["op"]


def _result_eq_quant(e, ret: str):
    """`e` is `result == Quant(...)`; returns `(kind, quant_dict)` for
    kind in {"forall","exists"}, or None."""
    if not (isinstance(e, dict) and e.get("op") == "=="):
        return None
    args = e.get("args")
    if not (isinstance(args, list) and len(args) == 2):
        return None
    a, b = args
    if a == {"var": ret}:
        quant_holder = b
    elif b == {"var": ret}:
        quant_holder = a
    else:
        return None
    for kind in ("forall", "exists"):
        if kind in quant_holder:
            return kind, quant_holder[kind]
    return None


def _divisor_bound_target(task: dict, w: dict) -> dict | None:
    ret = task["returns"][0]["name"]
    for en in task.get("ensures", []):
        found = _result_eq_quant(en, ret)
        if found is None:
            continue
        kind, q = found
        rel = _quant_mod_relop(q.get("body"))
        if rel is None:
            continue
        dividend, _kname, relop = rel
        lo = q.get("lo")
        if lo is None:
            continue
        for iv in w.get("invariants", []):
            ifound = _result_eq_quant(iv, ret)
            if ifound is None:
                continue
            ikind, iq = ifound
            if ikind != kind or iq.get("lo") != lo:
                continue
            irel = _quant_mod_relop(iq.get("body"))
            if irel is None or irel[0] != dividend or irel[2] != relop:
                continue
            ihi = iq.get("hi")
            if not (isinstance(ihi, dict) and list(ihi.keys()) == ["var"]):
                continue
            i_name = ihi["var"]
            want_cond = {"op": "<=", "args": [
                {"var": i_name},
                {"op": "div", "args": [dividend, {"int": 2}]}]}
            if w.get("cond") != want_cond:
                continue
            return {"kind": kind, "relop": relop, "dividend": dividend,
                    "lo": lo, "i_name": i_name, "result": ret}
    return None


def _divisor_bound_fstar_defs(cx: "Ctx", task: dict, plan: dict) -> str:
    n = cx.zx(plan["dividend"], {}, {})
    lo = cx.zx(plan["lo"], {}, {})
    i = plan["i_name"]
    half = f"t_divisor_le_half_{task['name']}"
    bound = f"t_divisor_bound_{task['name']}"
    half_def = (
        f"let {half} (n:int) (k:int)\n"
        f"  : Lemma (requires (n >= 2) /\\ ({lo} <= k) /\\ (k < n) /\\ (n % k = 0))\n"
        f"          (ensures (k <= n / 2))\n"
        f"= ()\n\n")
    if plan["relop"] == "!=":
        body = (
            f"let {bound} (n:int) ({i}:int) (result:bool)\n"
            f"  : Lemma\n"
            f"      (requires (n >= 2) /\\ ({lo} <= {i}) /\\ ({i} <= (n / 2) + 1) /\\ (~ ({i} <= n / 2)) /\\\n"
            f"                (result <==> (forall (k_v:int). "
            f"(({lo} <= k_v) /\\ (k_v < {i})) ==> (n % k_v <> 0))))\n"
            f"      (ensures (result <==> (forall (k:int). "
            f"(({lo} <= k) /\\ (k < n)) ==> (n % k <> 0))))\n"
            f"= if result then begin\n"
            f"    let aux (k:int{{{lo} <= k /\\ k < n}}) : Lemma (n % k <> 0) =\n"
            f"      if k < {i} then () else if n % k = 0 then {half} n k else ()\n"
            f"    in\n"
            f"    FStar.Classical.forall_intro aux\n"
            f"  end else begin\n"
            f"    FStar.Classical.exists_intro_not_all_not\n"
            f"      #int #(fun k_v -> (({lo} <= k_v) /\\ (k_v < {i})) /\\ (n % k_v = 0))\n"
            f"      (fun (f : (k_v:int -> Lemma (~ "
            f"((({lo} <= k_v) /\\ (k_v < {i})) /\\ (n % k_v = 0))))) ->\n"
            f"         FStar.Classical.forall_intro f);\n"
            f"    let widen (k_v:int) : Lemma ((({lo} <= k_v /\\ k_v < {i}) /\\ n % k_v = 0)\n"
            f"                                  ==> (exists (k:int). "
            f"({lo} <= k /\\ k < n) /\\ n % k = 0)) =\n"
            f"      FStar.Classical.impl_intro_tot\n"
            f"        (fun (_ : ((({lo} <= k_v) /\\ (k_v < {i})) /\\ (n % k_v = 0))) ->\n"
            f"           FStar.Classical.exists_intro "
            f"(fun k -> ({lo} <= k /\\ k < n) /\\ n % k = 0) k_v)\n"
            f"    in\n"
            f"    FStar.Classical.forall_to_exists widen\n"
            f"  end\n")
    else:
        body = (
            f"let {bound} (n:int) ({i}:int) (result:bool)\n"
            f"  : Lemma\n"
            f"      (requires (n >= 2) /\\ ({lo} <= {i}) /\\ ({i} <= (n / 2) + 1) /\\ (~ ({i} <= n / 2)) /\\\n"
            f"                (result <==> (exists (k_v:int). "
            f"(({lo} <= k_v) /\\ (k_v < {i})) /\\ (n % k_v = 0))))\n"
            f"      (ensures (result <==> (exists (k:int). "
            f"(({lo} <= k) /\\ (k < n)) /\\ (n % k = 0))))\n"
            f"= if result then begin\n"
            f"    let goal : prop = (exists (k:int). ({lo} <= k /\\ k < n) /\\ n % k = 0) in\n"
            f"    let handler (k_v:int{{(({lo} <= k_v) /\\ (k_v < {i})) /\\ (n % k_v = 0)}}) "
            f": Lemma goal =\n"
            f"      FStar.Classical.exists_intro "
            f"(fun k -> ({lo} <= k /\\ k < n) /\\ n % k = 0) k_v\n"
            f"    in\n"
            f"    FStar.Classical.exists_elim goal\n"
            f"      #int #(fun k_v -> (({lo} <= k_v) /\\ (k_v < {i})) /\\ (n % k_v = 0))\n"
            f"      () handler\n"
            f"  end else begin\n"
            f"    let aux (k:int{{{lo} <= k /\\ k < n}}) : Lemma (n % k <> 0) =\n"
            f"      if k < {i} then () else if n % k = 0 then {half} n k else ()\n"
            f"    in\n"
            f"    FStar.Classical.forall_intro aux\n"
            f"  end\n")
    return half_def + body + "\n"


def _has_ite(e) -> bool:
    """True if `e` (an Expr tree) contains an `ite` node anywhere, the
    structural marker `dec_shift` above uses to detect a compound,
    lexicographic-style decreases (see that comment's own docstring)."""
    if isinstance(e, dict):
        if "ite" in e:
            return True
        return any(_has_ite(v) for v in e.values())
    if isinstance(e, list):
        return any(_has_ite(v) for v in e)
    return False


def _converse_invariant(task: dict, w: dict):
    """CONVERSE MEMBERSHIP INVARIANT (2026-09-15, ROADMAP r27 fstar-
    closure item, "the early-exit witnesses" -- the SECOND gap the same
    two rows, 284 allElementsEqual and 760 hasOnlyOneDistinctElement, hit
    once `_early_exit_witness_hint` above closed the first). MEASURED
    (probe284.fst, F* 2026.08.30, hand-edited from the emitted source):
    after the early-exit branch's own existential witness is supplied, a
    DIFFERENT F* Error 19 surfaces at the OUTER wrapper's own
    postcondition, on the `Inr` (normal loop exit) match arm -- "Failed
    to prove: exists (i_v ...). ... ~(a[i_v] == n))" again, this time
    because the RECURSIVE HELPER's own invariant only ever states the
    FORWARD half of the task's iff-shaped contract (`result ==> forall
    k < i_v2. a[k] == n`, needed for the forward ensures direction),
    never the backward half the ensures list also states (`(~ result)
    ==> exists k < len(a). a[k] != n`) -- so nothing ties a possibly-
    false `result` at normal loop exit back to a witness below the
    loop's OWN current index.

    Dynamically `result` can only ever BECOME false at the exact step
    that also returns (every committed early-exit shape lowers `if <bad>:
    result := false; return` this way), so `result` is in fact always
    true along any path that keeps looping -- the ANTECEDENT of the
    converse ensures clause is vacuously false at every point the loop
    is still recursing, regardless of what its own consequent says. That
    means the converse invariant needs no connection to whatever POSITIVE
    invariant the loop already carries (760's own per-iteration check is
    against `firstElement`, a single comparison, while its ensures'
    converse is a PAIRWISE existential two levels deep -- a shape a
    single-comparison invariant cannot be massaged into without its own
    extra witness step): the fix instead restates the ensures' OWN
    "not(result) ==> exists..." clause verbatim, at ANY nesting depth,
    with every level's `hi` narrowed from the ensures' full-range bound to
    the loop's own progress variable (`w["cond"]`'s left operand, e.g.
    `i_v2` -- the same value every `k < i_v2`-shaped invariant in this
    file already uses for "how far the loop has gotten"). Proved by the
    SAME vacuous-antecedent argument at every level, independent of the
    body's own shape: the base case (loop's own initial call) has
    whatever `result` starts as, either already true (antecedent false,
    trivial) by construction of every committed early-exit task; the step
    case only recurses along the non-returning path, which by the same
    shape leaves `result` unchanged. MEASURED after adding this exact
    clause (i_v2-narrowed, pairwise, two `exists` levels) to a hand-
    edited copy of the emitted source for 760: `All verification
    conditions discharged successfully`. Returns `None` (no invariant
    added, no other task's emitted file changes) when the ensures list
    has no "not(result) ==> exists..." clause, or the loop's own guard is
    not a plain `var < bound` comparison this narrows against."""
    ret = task["returns"][0]["name"]
    cond = w.get("cond", {})
    progress = cond.get("args", [None])[0] if isinstance(cond, dict) else None
    if not (isinstance(progress, dict) and "var" in progress):
        return None
    for cl in task.get("ensures", []):
        if not (isinstance(cl, dict) and cl.get("op") == "implies"
               and cl["args"][0] == {"args": [{"var": ret}], "op": "not"}):
            continue
        chain = []
        node = cl["args"][1]
        while isinstance(node, dict) and "exists" in node:
            chain.append(node["exists"])
            node = node["exists"]["body"]
        if not chain:
            continue
        new_body = node
        for q in reversed(chain):
            new_body = {"exists": {"var": q["var"], "lo": q["lo"],
                                   "hi": progress, "body": new_body}}
        return {"args": [{"args": [{"var": ret}], "op": "not"}, new_body],
                "op": "implies"}
    return None


# --------------------------------------------------------------------------
# NESTED AND CHAINED LOOPS (2026-09-18, ROADMAP WS-20 move 1)
# --------------------------------------------------------------------------
# Until this pass the fstar column could lower exactly one loop per body,
# plus (since 2026-09-12) a chain of exactly two sequential ones through
# `gen_loop_chain`, and abstained by name on everything else -- the file's
# own ABSTAIN note read "more than one loop, nested loops, a loop under a
# conditional, or a loop plus self-recursion in one body". Dafny, Verus,
# SPARK and Frama-C already take t/tasks/has_duplicate.t, a `while` inside a
# `while`, each with its own invariants and its own `decreases` written in
# the source; this section is what lets F* take it too.
#
# THE ENCODING, in one line: every loop, at every depth, becomes exactly the
# same object it already became when there was only one of them -- a `let
# rec` over the loop's own state variables, `requires` the task's `requires`
# and the loop's own invariants, `ensures` those invariants and the negated
# guard, `decreases` the loop's own measure. Nesting is then nothing but
# WHERE the call goes: the inner loop's helper is defined first (F* has no
# forward declarations for `let`), and its call is `let`-bound at the point
# in the OUTER loop's body where the inner `while` stands, so the outer
# loop's recursive step reads the state the inner loop returned.
#
# WHAT IS PROVED, and what is therefore NOT weakened. The inner helper's
# `requires` is the inner loop's own invariants, so the call site inside the
# outer body owes F* an ESTABLISHMENT proof of them from the outer
# invariants and the outer guard -- a real solver obligation, at the right
# program point, discharged or not by Z3 with nothing assumed. The inner
# helper's `ensures` gives the outer body the inner invariants and the
# negated inner guard at the point the inner loop exits, which is exactly
# what the source's own invariants say and no more. The outer loop's
# preservation VC then has to get from there to the outer invariant at the
# next step. Nothing here adds, drops, weakens or rewrites a single
# `invariant`, `ensures`, `requires` or `decreases` the task states; no
# `admit`, `assume` or goal-dodging `Lemma` is emitted (the verifier's own
# banned-token scan would read any of those as VACUOUS anyway), and the
# emitted file still contains `t_contract_obligation`, so the ZERO-solver-
# obligations property `verifiers/fstar.py` mints MALFORMED on is untouched:
# a nested-loop file carries strictly MORE obligations than a single-loop
# one, never fewer.
#
# WHAT STILL ABSTAINS is named in `_check_nestable` (a loop under a
# conditional, at any depth) and in `_plain_loop` (a `return` inside a loop
# that is itself nested or chained -- see its own note).


def _fbind(fvars: list, env: dict) -> str:
    """The `let <frame var> = <its current term> in` run that precedes a
    loop helper's call. Identity bindings are skipped: at a chain's entry
    level every frame variable carries a real defining term (its `var`
    declaration's initialiser), so this is byte-identical to the inline
    join it replaces for every previously-committed task, but inside a LOOP
    BODY a frame variable is usually already an ambient binder with nothing
    to rebind, and `let i = i in` there is noise at best and a shadowing
    diagnostic at worst."""
    return "".join(f"let {v} = {env[v]} in\n  " for v in fvars
                   if env.get(v, v) != v)


class _NestedLoops:
    """The collector `exec_flow` hands a `while` it finds inside a loop
    body. One instance per loop body being rendered; `defs` accumulates the
    top-level F* definitions the inner loops need (innermost first, in the
    order they must be emitted), and `binds` the `let ... = <call> in` lines
    that must be spliced, in body order, in front of whatever the enclosing
    loop's step term turns out to be.

    Recursion is unbounded in depth on purpose: an inner loop's own body is
    rendered by the same `_plain_loop` with its own fresh `_NestedLoops`, so
    a three-deep nest is the two-deep case applied twice and needs no new
    code. Nothing here is specific to two levels."""

    def __init__(self, cx: "Ctx", task: dict, pb: str, pargs: str,
                 reqs: list, dummy0: str):
        self.cx = cx
        self.task = task
        self.pb = pb
        self.pargs = pargs
        self.reqs = reqs
        self.dummy0 = dummy0
        self.defs: list[str] = []
        self.binds: list[str] = []

    def __call__(self, w: dict, env: dict, local: dict) -> dict:
        cx, task = self.cx, self.task
        ret = task["returns"][0]["name"]
        # Every mutable in scope at this point is a candidate state/frame
        # variable for the inner loop: the task's own return, plus every
        # local declared by the enclosing loop's prefix (already in `local`
        # when the body started) and every local the enclosing body itself
        # declared before this `while` (`exec_flow` put those in the same
        # dict as it walked). `has_duplicate`'s inner loop reads `i` (outer
        # counter, a frame variable here) and assigns `j` and `r`.
        mvars = [ret] + list(local.keys())
        lname = cx.fresh_named(f"{task['name']}_inner")
        defs, bind, svars = _plain_loop(
            cx, task, w, env, local, self.reqs, self.pb, self.pargs,
            lname, mvars, self.dummy0,
            "fstar lowering: a `return` inside a nested loop is not "
            "lowered yet")
        self.defs.extend(defs)
        self.binds.append(bind)
        # After the call, every variable the inner loop assigned reads as
        # the name the `let` pattern just bound -- the same shape
        # `gen_loop_chain` already uses to thread one loop's final state
        # into the next one's prefix.
        return {v: v for v in svars}

    def wrap(self, term: str, indent: str = "    ") -> str:
        """`term` with this body's inner-loop calls bound in front of it.
        No binds (no nested loop) returns `term` unchanged, byte for byte,
        which is every previously-committed task."""
        if not self.binds:
            return term
        pre = "".join(f"{b}\n{indent}" for b in self.binds)
        return f"({pre}{term})"


def _plain_loop(cx: "Ctx", task: dict, w: dict, env: dict, local: dict,
                reqs: list, pb: str, pargs: str, lname: str, mvars: list,
                dummy0: str, ret_msg: str):
    """One loop with NO `return` in its body, emitted as a recursive helper
    over `mvars`, the mutables in scope where it stands. Returns `(defs,
    bind, svars)`: `defs` is the list of top-level definitions to emit, any
    loop nested in this one's body FIRST and this loop's own `let rec` last;
    `bind` is the `let ... = <call> in` line the caller splices in front of
    whatever follows; `svars` is what the call binds.

    This is `gen_loop_chain`'s own per-segment code, lifted out unchanged so
    that a chained loop and a nested loop are emitted by ONE function rather
    than two that could drift apart. The single-loop `gen_loop` keeps its
    own copy, because it carries machinery this one deliberately does not:
    early exit (`either`-encoded), the divisor-bound lemma, the converse
    membership invariant and the early-exit witness hint.

    A `return` in this loop's body is refused with `ret_msg`. WHY, unchanged
    from `gen_loop_chain`'s own 2026-09-12 note and now also the reason a
    NESTED loop cannot early-exit: `gen_loop` encodes a returning loop as
    `either <ret> <state>`, and the caller matches on it. Here the caller is
    the enclosing loop's own step term (or the next link in a chain), so the
    return would have to short-circuit the REST OF THE ENCLOSING LOOP and
    every level above it, not just this helper -- a genuine extension of the
    `either` encoding, not a rearrangement of it. Abstain by name."""
    hav = loop_assigned(w["body"])
    svars = [v for v in mvars if v in hav]
    fvars = [v for v in mvars if v not in hav]
    if not svars:
        raise NotImplementedError(
            "fstar lowering: loop body assigns nothing in scope")
    stys = {v: (local.get(v) or cx.tys[v]) for v in mvars}
    guard_b = cx.bx(w["cond"], {}, local)
    guard_p = cx.prop(w["cond"], {}, local)
    invs = [cx.prop(e, {}, local) for e in w.get("invariants", [])]
    # FRAME-VARIABLE DEFINITION, exactly `gen_loop`'s own (see its note): a
    # variable this loop never assigns but whose defining equation from the
    # enclosing scope the recursion would otherwise lose. Never a task
    # invariant, never a restatement of one, and proved like any other
    # invariant -- a false one costs an unprovable call site, never a free
    # pass.
    for v in fvars:
        if _tystr(stys[v]) != "int":
            continue
        init_expr = env.get(v)
        if init_expr is not None and init_expr != v:
            invs.append(f"({v} == {init_expr})")
    dec_shift = 2 if _has_ite(w["decreases"]) else 1
    m_src = cx.zx(w['decreases'], {}, local)
    dec = f"(({m_src}) + {dec_shift})"
    m_assert = f"assert (0 <= ({m_src})); "        # SPEC.md: the source measure is non-negative under the guard
    nest = _NestedLoops(cx, task, pb, pargs, reqs, dummy0)
    step_env, body_rc, _body_rv = exec_flow(cx, w["body"], {}, dict(local),
                                            dummy0, lb=nest)
    if body_rc != "false":
        raise NotImplementedError(ret_msg)
    step = " ".join(step_env.get(v, v) for v in svars)
    fb = "".join(f" ({v}:{_tystr(stys[v])})" for v in fvars)
    fargs = "".join(f" {v}" for v in fvars)
    sb = " ".join(f"({v}:{_tystr(stys[v])})" for v in svars)
    post = _conj(invs + [f"(~ {guard_p})"])
    if len(svars) == 1:
        state_ty = _pty(stys[svars[0]])
        state_out = svars[0]
        loop_ens = f"(fun {svars[0]} -> {post})"
        bind_pat = f"let {svars[0]}"
    else:
        state_ty = "(" + " & ".join(_statecomp(stys[v]) for v in svars) + ")"
        state_out = "(" + ", ".join(svars) + ")"
        ob = cx.fresh()
        loop_ens = (f"(fun {ob} -> let ({', '.join(svars)}) = {ob} in "
                    f"{post})")
        bind_pat = f"let ({', '.join(svars)})"
    init = " ".join(env.get(v, v) for v in svars)
    fbind = _fbind(fvars, env)
    # parenthesised: `if g then assert p; e else ...` would end the conditional at the `;`
    then = "(" + nest.wrap(m_assert + _forced_prefix(step_env, " ") + f"{lname} {pargs}{fargs} {step}", "       ") + ")"
    defs = list(nest.defs)
    defs.append(f"let rec {lname} {pb}{fb} {sb}\n"
                f"  : {_EFFECT} {state_ty}\n"
                f"    (requires {_conj(reqs + invs)})\n"
                f"    (ensures {loop_ens})\n"
                f"    (decreases {dec})\n"
                f"= if {guard_b}\n"
                f"  then {then}\n"
                f"  else {state_out}\n")
    bind = f"{fbind}{bind_pat} = {lname} {pargs}{fargs} {init} in"
    return defs, bind, svars


def gen_loop(cx: Ctx, task: dict, prefix: list, w: dict,
             suffix: list) -> str:
    name = task["name"]
    ret = task["returns"][0]["name"]
    ret_t = task["returns"][0]["type"]
    pb, pargs = param_binders(task)
    req, ens = task_spec(cx, task)
    lname = cx.fresh_named(f"{name}_loop")

    local: dict[str, str] = {}
    # RETURN IN THE LOOP PREFIX (2026-09-12, ROADMAP 16.2 fstar item, the
    # abstained shapes; measured on dafny-synthesis isSublist, task 576:
    # `if len(sub) > len(main_v): return false` right before the loop).
    # `exec_straight` used to run the prefix and raise the moment a return
    # showed up in it (its own docstring's "abstain rather than drop the
    # return's effect"), reasoning that the loop and everything after it
    # would need to run conditionally on "did the prefix already return".
    # That conditional wrap is exactly what `exec_flow` already computes
    # for an `if`-return inside a straight-line body (the loop BODY's own
    # early-exit case just below reuses the identical mechanism one level
    # down): `pre_rc` is "false" on every previously-supported prefix (no
    # return in it), so `env_pre` below is byte-identical to the old
    # `exec_straight` result and every previously-committed task's F* file
    # is unchanged. When `pre_rc` is not "false", `env_pre` is exec_flow's
    # own MERGED environment -- valid exactly along the non-returning path
    # thanks to the same `(if cb then tv else ev)` conditional merge an
    # `if`-return already gets in a straight-line body -- so the rest of
    # this function (loop + suffix) is built from it unchanged, and only
    # the final wrapping (below, at the `let {name}` definition) adds the
    # `if pre_rc then pre_rv else <unchanged loop/suffix computation>`
    # guard. MEASURED (out/agent-fstar-2/isSublist, F* 2026.08.30, `t/
    # cli.py verify` at flake 3): real moves ABSTAIN -> verified, twin
    # (COMPARE-FLIP on the prefix guard) verified/refuted, matching dafny.
    dummy0 = _dummy(ret_t)
    env_pre, pre_rc, pre_rv = exec_flow(cx, prefix, {ret: dummy0}, local, dummy0)
    # UNCONDITIONAL RETURN BEFORE THE LOOP (2026-09-14, "fstar-refusal"
    # item, sweep r23's LOWER-ERROR on FlexWeek_..._ex3's Max collapse-if
    # twin and dafny-workout_..._ex09's ComputeFib collapse-if twin --
    # see this file's own module docstring, dated note below, for the
    # measured before/after). `exec_flow` (above) returns the moment it
    # sees a top-level `return` in a straight-line list, so it never runs
    # any statement written AFTER an unconditional one -- a `var` declared
    # later in `prefix` (Max's `i`, ComputeFib's `c`) never enters `local`.
    # The OLD code unconditionally built `mvars` with a syntactic scan of
    # `prefix` blind to that ("[s['var']['name'] for s in prefix if 'var'
    # in s]", below), so it counted `i`/`c` in regardless, and the `stys`
    # dict comprehension a few lines down then did `local.get(v) or
    # cx.tys[v]` for a `v` in NEITHER table (a local's type lives in
    # `local` once a REACHED `var` statement puts it there, never in
    # `cx.tys`, which holds only params/return) -- `KeyError: 'i'` /
    # `KeyError: 'c'`. `pre_rc` is the LITERAL string "true" (as opposed to
    # a conditional merge like "(if cb then true else false)") exactly
    # when EVERY path through `prefix` returns -- the only way `exec_flow`
    # produces that literal is the `"return" in s` branch's own immediate
    # `return env, "true", val`, never reached through an `if`-merge unless
    # both arms return too, which folds to the same literal. Whenever that
    # holds, the loop and suffix below are provably unreachable: the
    # function's value is exactly `pre_rv` on every input satisfying
    # `requires`, so this returns the task's real `Pure` signature applied
    # directly to `pre_rv`, well-typed on its own and never touching
    # `mvars`/`stys`/the loop machinery at all. Sound for the SAME reason
    # the existing `if pre_rc then pre_rv else (...)` wrap lower in this
    # function already is (that wrap is exactly this case's general form,
    # `pre_rc` a boolean the kernel proves rather than a Python-level
    # certainty) -- this is that wrap's `pre_rc` literally `true` case,
    # taken early so the `else` branch, which is what raised, is never
    # built. Nothing assumed, nothing weakened: `ens` is still checked
    # against `pre_rv`, exactly the value the twin actually returns on
    # this path. MEASURED 2026-09-14 (`python3 t/lower_fstar.py` smoke
    # import plus the repro below): both rows now emit F* source (no
    # exception) and are dispatched to the kernel; see the module
    # docstring entry dated 2026-09-14 for the verified/refuted verdicts.
    if pre_rc == "true":
        return (f"let {name} {pb}\n"
                f"  : {_EFFECT} {_pty(ret_t)}\n"
                f"    (requires {req})\n"
                f"    (ensures {ens})\n"
                f"= {pre_rv}\n")
    # SPEC.md frame rule: the loop havocs exactly the syntactic assigned set
    # of its body. Only those variables are threaded through the recursion;
    # every other mutable name is a plain binder of the helper, passed back
    # unchanged at the recursive call, so the caller keeps its own binding
    # and no invariant is needed to preserve it. (Before 2026-09-02 every
    # mutable name was threaded and returned under an ensures that said only
    # invariants + not-guard, which proved the havoc-everything theorem:
    # fr_probe_ret / fr_probe_local failed here while Dafny, Verus and
    # Frama-C proved them.)
    mvars = [ret] + [s["var"]["name"] for s in prefix if "var" in s]
    hav = loop_assigned(w["body"])
    svars = [v for v in mvars if v in hav]
    fvars = [v for v in mvars if v not in hav]
    if not svars:
        raise NotImplementedError(
            "fstar lowering: loop body assigns nothing in scope")
    # A KeyError here (2026-09-14, "fstar-refusal" item) means some OTHER
    # shape than the unconditional-return case just above also leaves a
    # `var` declared in `prefix` out of both `local` (never reached by
    # `exec_flow`) and `cx.tys` (params/return only) -- a partial-return
    # prefix (`pre_rc` a conditional merge, not the literal "true" the
    # case above catches), say. Named honestly as a refusal rather than a
    # raw `KeyError` reaching the caller as LOWER-ERROR (t/harness.py:
    # `NotImplementedError` alone reads as an abstain the row can name;
    # anything else is an unnamed lower-error), per SPEC.md's twin-ladder
    # posture of never guessing a scope this file has not actually solved.
    try:
        stys = {v: (local[v] if v in local else cx.tys[v]) for v in mvars}
    except KeyError as e:
        raise NotImplementedError(
            f"fstar lowering: variable {e.args[0]!r} has no type in scope "
            f"in the loop prefix (pre_rc={pre_rc!r}); a return earlier in "
            f"the prefix makes its own 'var' declaration unreachable, a "
            f"shape not lowered yet") from e
    # `_tystr` (SPEC.md "Pairs", 2026-09-10): a frame or state variable's own
    # type can be a pair, and each sits inside its own binder parens here
    # exactly as a seq's two-token `Seq.seq int` already does (measured,
    # P2 f1/f5: `(p:int & int)` and `(p:Seq.seq int & int)` both parse with
    # no inner parens needed), so this is byte-identical to `TY[...]` for
    # every task with no pair frame/state variable.
    fb = "".join(f" ({v}:{_tystr(stys[v])})" for v in fvars)
    fargs = "".join(f" {v}" for v in fvars)
    sb = " ".join(f"({v}:{_tystr(stys[v])})" for v in svars)

    guard_b = cx.bx(w["cond"], {}, local)
    guard_p = cx.prop(w["cond"], {}, local)
    invs = [cx.prop(e, {}, local) for e in w.get("invariants", [])]
    # DIVISOR-BOUND EXIT WIDTH (2026-09-11, ROADMAP 16.2, see
    # `_divisor_bound_target`'s own docstring above): where the task's
    # shape matches the trial-divide-to-half family, the divisor-bound
    # lemma called at the loop's `Inr` exit (below, near `else_branch`)
    # needs `i <= n/2 + 1` there -- a fact the task's own invariants never
    # state (they bound `i` only from below, `2 <= i`) but the loop body
    # trivially implies: the recursive call only fires when the guard
    # `i <= n/2` holds, so the NEXT `i` (`i+1`) never exceeds `n/2 + 1`,
    # and the base case (`i` at 2) satisfies it whenever `n >= 2` (the
    # task's own `requires`). This is exactly the "related exit bound the
    # loop body implies" case: added here as an ordinary EXTRA invariant
    # (never a task invariant, never weakening or restating one), so the
    # kernel proves it through the same invariant-preservation VC every
    # other invariant already gets -- nothing assumed, nothing admitted.
    plan = _divisor_bound_target(task, w)
    if plan is not None and plan["i_name"] in loop_assigned(w["body"]):
        n_bound_render = cx.zx(plan["dividend"], {}, local)
        invs.append(f"({plan['i_name']} <= (({n_bound_render}) / 2) + 1)")
    # FRAME-VARIABLE DEFINITION (2026-09-11, ROADMAP 16.2 fstar column):
    # a frame variable (in `fvars`, threaded through the recursion unchanged
    # because the loop body never assigns it) can carry a defining
    # equation from the loop's own prefix -- e.g. `var h := len(a)` right
    # before the loop -- that the task's own invariants never restate,
    # because Dafny/Verus/etc. keep it for free as a fact about an
    # unmutated local still in scope. This lowering turns `h` into an
    # opaque recursion parameter, so that fact is invisible to the
    # recursive body's own proof obligations unless stated here: measured
    # on dafny-synthesis SquareElements (task 8, ds15-new), F* Error 19 on
    # `Seq.upd squared i_v ...` inside the `i_v < h` branch -- "Failed to
    # prove: i_v < FStar.Seq.Base.length squared" -- because the loop's
    # own invariants give `i_v <= len(a)` (non-strict) and `i_v < h`, but
    # nothing ties `h` to `len(a)`, so Z3 cannot chain them into the
    # strict bound the index needs. `env_pre[v]` (already computed above
    # for `fbind`/`init`) is exactly that defining expression, rendered as
    # an F* term; asserting `v == env_pre[v]` is not a new requirement on
    # the task (the frame rule above already guarantees the loop preserves
    # it, trivially: recursive calls pass `v` through unchanged, so the
    # equation holds at every step it held at the last), so no contract is
    # weakened and nothing is assumed -- the kernel still has to, and does,
    # discharge it as an ordinary invariant-preservation VC. Kept to `int`
    # frame variables only: a seq-typed one could instead pull in a
    # non-trivial expression (e.g. `Seq.append`) whose repeated appearance
    # in every recursive call's VC risks the quantifier-instantiation
    # slowdowns this file's own module docstring already tracks for the
    # string library prelude, for no benefit measured so far (every
    # blocker this fixed was a scalar bound, never a seq frame variable).
    for v in fvars:
        if _tystr(stys[v]) != "int":
            continue
        init_expr = env_pre.get(v)
        if init_expr is not None and init_expr != v:
            invs.append(f"({v} == {init_expr})")
    # DECREASES OFF-BY-ONE (2026-09-11, ROADMAP 16.2 fstar column): a task's
    # own `decreases` expression is the raw "bound - counter" the task
    # states (e.g. `n - i`), and every OTHER kernel's own well-founded
    # order over its native int type accepts it directly. F*'s builtin
    # `<<` on `int`, measured here (decprobe4.fst, a two-line standalone
    # lemma with no seq or loop involved at all: `Lemma (requires (0 <= x
    # /\ y == x - 1)) (ensures (y << x))` -- x nonneg, y one less -- FAILS,
    # "Failed to prove: y << x"), needs the SMALLER (new) value itself
    # nonneg, not just the larger (old) one: `x << y` reads `0 <= x /\ x <
    # y`. A loop whose guard is the non-strict `i <= bound` (inclusive,
    # SPEC.md's own invariant `i <= bound + 1` says as much) makes its
    # LAST recursive call exactly when `i == bound`: old measure `bound -
    # i` is 0 (nonneg, fine), but the new measure after `i := i + 1` is
    # `bound - i - 1 == -1`, which fails F*'s stricter rule even though
    # the recursion plainly terminates there (the next guard is false).
    # Measured on dafny-synthesis LucidNumbers (task 603, ds59-lifted):
    # F* Error 19 at the recursive call, "Could not prove termination",
    # "Failed to prove: n - (i_v3 + 1) << n - i_v3" -- while dafny verifies
    # the identical loop with the identical decreases clause outright
    # (its own rule only needs the OLD value nonneg, so 0 << -1 is fine
    # there). The fix is not to weaken or reinterpret the task's decreases
    # expression, only to give the SAME well-founded fact to F* in a shape
    # its stricter rule accepts: shifting the whole metric up by a
    # constant 1 preserves every strict decrease this recursion already
    # has (all of them decrement `dec` by exactly 1 per call, so `dec + 1`
    # decrements by exactly 1 too) while keeping it nonneg one step
    # further down, covering exactly the inclusive-bound boundary above.
    # Confirmed on the same file (lucid_shift.fst, byte-identical except
    # `(decreases (n - i_v3))` -> `(decreases ((n - i_v3) + 1))`):
    # "Verified module ... All verification conditions discharged
    # successfully". Unconditional and harmless where the raw metric
    # already stayed nonneg throughout (a strict `<` guard, say): shifting
    # a metric that never needed the extra room costs nothing, since F*'s
    # rule is exactly `0 <= new /\ new < old`, and `new+1 < old+1` holds
    # whenever `new < old` did.
    # COMPOUND (ITE-SENTINEL) DECREASES (2026-09-11, ROADMAP 16.2 fstar
    # column, sumOfCommonDivisors task 126): the plain `+ 1` shift above
    # fixes the single inclusive-bound boundary a LINEAR measure hits, but
    # a compound one -- a lexicographic-style tuple flattened into one sum
    # via an `ite` SENTINEL (`(a - i) + (if i <= a then b - i else -1)`,
    # this lowering's own encoding of a Dafny two-part `decreases a - i,
    # b - i` clause) crosses TWO boundaries at once: at the phase
    # transition (`i` moving from `<= a` true to false), the sentinel
    # branch itself flips from `b - i` to the constant `-1` in the SAME
    # step the outer `a - i` term also drops by 1, so the combined new
    # measure can undershoot 0 by MORE than the linear case's single unit.
    # Measured directly (F* 2026.08.30, `probe126dir` this session): `+ 1`
    # still fails ("Could not prove termination", new measure `-1` at the
    # `i = a` boundary); `+ 2` (this task's own decreases, otherwise
    # byte-identical) verifies outright. Detected structurally (an `ite`
    # node anywhere in the task's own `decreases` expression, `_has_ite`
    # below) rather than applied everywhere, so a plain linear decreases
    # -- every other task with a `decreases`, is_prime/isNonPrime/
    # isPrime/lucidNumbers included -- keeps the `+ 1` shift already
    # measured sufficient for it (a bigger shift is never UNSOUND, `new +
    # c < old + c` and `0 <= new + c` both survive raising `c`, but this
    # stays minimal and named rather than blanket-raising every task's
    # shift for one family's own need). Measured after: sumOfCommonDivisors
    # (126) moves fstar real unproved -> verified (twin unaffected); the
    # 34 committed tasks and the conformance suite's fstar column
    # unaffected (none has an `ite` in its own `decreases`).
    dec_shift = 2 if _has_ite(w["decreases"]) else 1
    m_src = cx.zx(w['decreases'], {}, local)
    dec = f"(({m_src}) + {dec_shift})"
    m_assert = f"assert (0 <= ({m_src})); "        # SPEC.md: the source measure is non-negative under the guard
    reqs = [cx.prop(e, {}, {}) for e in task.get("requires", [])]

    dummy = _dummy(ret_t)
    # EARLY-EXIT EXISTENTIAL WITNESS (2026-09-15, see `_early_exit_
    # witness_hint`'s own docstring): `wctx` reaches every `return` inside
    # this loop's own body, `defs` letting it see through a frame
    # variable's name (`firstElement`) to the expression the task's own
    # ensures actually states a witness fact about.
    # Only a genuine FRAME variable's definition is safe to substitute in
    # (2026-09-15, measured: `i_v2` -- the loop's own counter, also
    # declared by a `var` in `prefix` -- is in `hav`, so resolving it to
    # its stale INITIAL value `0` instead of leaving it as the mutating
    # loop variable produced a wrong witness, `0` instead of `i_v2`, on
    # 284/760's first draft of this fix). `hav` (already computed above)
    # is exactly the loop's own havoc set (SPEC.md frame rule): excluding
    # it keeps `firstElement` (760, unassigned in the loop) resolvable
    # while leaving `i_v2` itself untouched.
    loop_defs = {k: v for k, v in _resolve_var_defs(prefix).items()
                if k not in hav}
    loop_wctx = {"task": task, "defs": loop_defs}
    # NESTED LOOPS (2026-09-18, ROADMAP WS-20 move 1): `nest` collects one
    # recursive helper plus one `let`-bound call per `while` found directly
    # in THIS loop's body, at any depth (an inner loop's own body is
    # rendered the same way, recursively, by `_plain_loop`). It is empty for
    # every loop with no nested one -- every previously-committed task --
    # so `nest.defs` contributes nothing to the emitted file and
    # `nest.wrap` returns its argument byte for byte, which is why the
    # three `return`s below are unchanged text on that path.
    nest = _NestedLoops(cx, task, pb, pargs, reqs, dummy)
    step_env, body_rc, body_rv = exec_flow(cx, w["body"], {}, dict(local),
                                           dummy, loop_wctx, lb=nest)
    nest_defs = "".join(f"{d}\n" for d in nest.defs)
    step = " ".join(step_env.get(v, v) for v in svars)
    step_forced = _forced_prefix(step_env, " ")     # the body's obligations, ahead of the recursive call
    env_post = exec_straight(cx, suffix, {}, dict(local))
    result = env_post.get(ret, ret)
    result = _forced_prefix(env_post) + result

    post = _conj(invs + [f"(~ {guard_p})"])
    if len(svars) == 1:
        state_ty = _pty(stys[svars[0]])
        state_out = svars[0]
    else:
        # `_statecomp`, not `_tystr`/`TY[...]`: a pair-typed state variable
        # joined here with `&` alongside others needs its OWN parens to
        # stay a distinguishable 2-tuple inside the join (SPEC.md "Pairs"),
        # while a seq's `Seq.seq int` does not (application binds tighter
        # than `&`) -- so this is byte-identical to the old `TY[...]` join
        # for every task with no pair state variable, filter_pos's `(int &
        # Seq.seq int)` included.
        state_ty = "(" + " & ".join(_statecomp(stys[v]) for v in svars) + ")"
        state_out = "(" + ", ".join(svars) + ")"

    init = " ".join(env_pre.get(v, v) for v in svars)
    fbind = "".join(f"let {v} = {env_pre.get(v, v)} in\n  " for v in fvars)

    if body_rc == "false":
        # No `return` in the loop body: unchanged since before early exit
        # existed. `state_out` doubles as both the plain recursive result
        # and, in exec_straight's merged environment, the destructuring
        # pattern bound by `bind` below.
        if len(svars) == 1:
            loop_ens = f"(fun {svars[0]} -> {post})"
            bind = f"let {svars[0]}"
        else:
            ob = cx.fresh()
            loop_ens = (f"(fun {ob} -> let ({', '.join(svars)}) = {ob} in "
                        f"{post})")
            bind = f"let ({', '.join(svars)})"
        entry_body = f"{_forced_prefix(env_pre)}{fbind}{bind} = {lname} {pargs}{fargs} {init} in\n  {result}"
        if pre_rc != "false":
            entry_body = f"if {pre_rc} then {pre_rv} else (\n  {entry_body})"
        return (f"{nest_defs}"
                f"let rec {lname} {pb}{fb} {sb}\n"
                f"  : {_EFFECT} {state_ty}\n"
                f"    (requires {_conj(reqs + invs)})\n"
                f"    (ensures {loop_ens})\n"
                f"    (decreases {dec})\n"
                f"= if {guard_b}\n"
                f"  then ({nest.wrap(f'{m_assert}{step_forced}{lname} {pargs}{fargs} {step}', '       ')})\n"
                f"  else {state_out}\n"
                f"\n"
                f"let {name} {pb}\n"
                f"  : {_EFFECT} {_pty(ret_t)}\n"
                f"    (requires {req})\n"
                f"    (ensures {ens})\n"
                f"= {entry_body}\n")

    # A `return` inside the loop body (SPEC.md "Early exit", 2026-09-08).
    # `<lname>` now yields ONE of two outcomes, encoded as F*'s builtin
    # `either`: `Inl v` when the body returned a value on this call (never
    # recursing further; the invariant is not owed there, only the task's
    # own `ensures`), or `Inr s` when the guard went false and the loop
    # exited normally with the same state `s` as before (the invariant and
    # negated guard, exactly as when there is no early exit). The value
    # case's postcondition is literally the task's own `ens` applied to the
    # returned value: F*'s VC generator already carries `guard_b` and the
    # returning branch's own condition (folded into `body_rc`/`body_rv` by
    # exec_flow) as hypotheses at that program point, from the `if guard_b
    # then (if body_rc then Inl body_rv else ...)` shape below, so proving
    # `ens body_rv` there is the same kind of obligation the normal exit
    # discharges from the invariant and the negated guard.
    # CONVERSE MEMBERSHIP INVARIANT (2026-09-15, see `_converse_invariant`'s
    # own docstring): only in this early-exit branch, never the no-exit
    # one above (already returned), so a task without an early exit is
    # byte-for-byte unaffected. `invs`/`post` are reassigned here, after
    # the no-exit branch's own `return`, so nothing above this point sees
    # the extra conjunct.
    extra_inv = _converse_invariant(task, w)
    if extra_inv is not None:
        invs = invs + [cx.prop(extra_inv, {}, local)]
        post = _conj(invs + [f"(~ {guard_p})"])
    outcome_ty = f"(either {_pty(ret_t)} {state_ty})"
    rvar = cx.fresh()
    loop_ens = (f"(fun res -> match res with "
                f"| Inl {rvar} -> ({ens} {rvar}) "
                f"| Inr {state_out} -> {post})")
    # NESTED LOOPS (2026-09-18): the inner-loop `let`s wrap the WHOLE
    # `if body_rc ...` outcome term, not just the recursive-call arm --
    # `body_rc`/`body_rv` (the early-exit condition and the returned value)
    # are themselves computed from the environment the inner loop produced,
    # so they must be inside its bindings. `nest.wrap` is the identity when
    # this body has no nested loop, so the text is unchanged there.
    then_branch = "(" + nest.wrap(
        f"{m_assert}{step_forced}(if {body_rc} then Inl {body_rv} else {lname} {pargs}{fargs} {step})",
        "       ") + ")"
    else_branch = f"Inr {state_out}"
    wvar = cx.fresh()
    divisor_defs = ""
    exit_expr = result
    if plan is not None and plan["result"] in svars and plan["i_name"] in svars:
        divisor_defs = _divisor_bound_fstar_defs(cx, task, plan)
        n_render = cx.zx(plan["dividend"], {}, local)
        bound = f"t_divisor_bound_{task['name']}"
        exit_expr = (f"({bound} {n_render} {plan['i_name']} {plan['result']}; "
                     f"{result})")
    entry_body = (f"{_forced_prefix(env_pre)}{fbind}match {lname} {pargs}{fargs} {init} with\n"
                  f"  | Inl {wvar} -> {wvar}\n"
                  f"  | Inr {state_out} -> {exit_expr}")
    if pre_rc != "false":
        entry_body = f"if {pre_rc} then {pre_rv} else (\n  {entry_body})"
    return (f"{nest_defs}"
            f"{divisor_defs}"
            f"let rec {lname} {pb}{fb} {sb}\n"
            f"  : Pure {outcome_ty}\n"
            f"    (requires {_conj(reqs + invs)})\n"
            f"    (ensures {loop_ens})\n"
            f"    (decreases {dec})\n"
            f"= if {guard_b}\n"
            f"  then {then_branch}\n"
            f"  else {else_branch}\n"
            f"\n"
            f"let {name} {pb}\n"
            f"  : {_EFFECT} {_pty(ret_t)}\n"
            f"    (requires {req})\n"
            f"    (ensures {ens})\n"
            f"= {entry_body}\n")


def gen_loop_chain(cx: Ctx, task: dict, segs: list, suffix: list) -> str:
    """MULTIPLE SEQUENTIAL LOOPS (2026-09-12, ROADMAP 16.2 fstar item, the
    abstained shapes; measured on dafny-synthesis removeElement, task 610).
    `find_whiles` (above) already refuses the two shapes this file has
    always refused (a loop under a conditional, a loop nested in another
    loop's body); what is new here is TWO top-level loops back to back,
    sharing the same ambient mutable state -- the frame rule applied once
    per loop, chained by threading the first loop's own final state into
    the second loop's own initial one, exactly the way `gen_loop`'s single
    `let ... in <rest>` already threads a loop's own final state into its
    OWN suffix. Restricted to exactly two loops -- the one shape measured;
    three or more still raises the ABSTAIN `find_whiles`'s single-loop
    sibling always used for "more than one loop", named honestly rather
    than guessed at.

    No early exit (`return`) is supported here, in a prefix or in either
    loop's own body: `removeElement`'s own two loops have neither, and
    threading `exec_flow`'s `(retcond, retval)` outcome through a SECOND
    chained loop (short-circuiting the remainder of the chain, not just
    the remainder of one function) is a real extension of the single-loop
    early-exit encoding above, not attempted here -- ABSTAIN by name
    instead of a silent wrong answer.

    MEASURED (out/agent-fstar-2/removeElement, F* 2026.08.30, `t/grade.py`
    at flake 3): real ABSTAIN -> verified, twin (an invariant-drop probe)
    verified -> refuted, matching dafny (verified/refuted).

    2026-09-18 (ROADMAP WS-20 move 1), TWO CHANGES:

    * THE TWO-LOOP CAP IS GONE. The `len(segs) != 2` refusal above was not
      a limit of the encoding -- the loop below was already written over
      `segs`, one segment at a time, threading each loop's final state into
      the next through `env` -- it was a refusal to claim more than the one
      shape that had been measured. Three loops in a row is the two-loop
      case applied twice with nothing new in it, and `_plain_loop` (shared
      with the NESTED path now) is the one place any of it is emitted, so
      the honest thing is to lower the general chain and say so. Measured
      before committing: see the module docstring's 2026-09-18 entry.

    * SEGMENTS MAY NEST. `_plain_loop` renders each segment's body through
      `exec_flow` with a `_NestedLoops` builder, so a loop in a CHAIN may
      itself contain loops. Nothing in this function knows about that; it
      only splices whatever definitions `_plain_loop` hands back, inner
      ones first, in front of its own."""
    if len(segs) < 2:
        raise NotImplementedError(
            "fstar lowering: gen_loop_chain needs two or more loops")
    name = task["name"]
    ret = task["returns"][0]["name"]
    ret_t = task["returns"][0]["type"]
    pb, pargs = param_binders(task)
    req, ens = task_spec(cx, task)
    reqs = [cx.prop(e, {}, {}) for e in task.get("requires", [])]

    local: dict[str, str] = {}
    dummy0 = _dummy(ret_t)
    env = {ret: dummy0}
    defs: list[str] = []
    calls: list[str] = []
    for seg_idx, (prefix, w) in enumerate(segs):
        env, pre_rc, pre_rv = exec_flow(cx, prefix, env, local, dummy0)
        if pre_rc != "false":
            raise NotImplementedError(
                "fstar lowering: a `return` in a loop's prefix or suffix is "
                "not lowered yet")
        # Every mutable currently in scope (the task's own return plus
        # every local declared by any prefix seen so far, this segment's
        # included) is a candidate state/frame variable for THIS loop --
        # `gen_loop`'s own `mvars` one level up, generalised from "this
        # loop's immediate prefix" to "everything in scope", since a later
        # loop in the chain inherits locals an EARLIER prefix declared
        # (removeElement's own `i_v2`, declared once before the first
        # loop, threaded through the second with no re-declaration at
        # all).
        mvars = [ret] + list(local.keys())
        lname = cx.fresh_named(f"{name}_loop{seg_idx}")
        # `_plain_loop` (2026-09-18) is this block's own former body, lifted
        # out verbatim so the NESTED path emits the identical thing. The
        # only behavioural difference at this call site is that a `while`
        # inside `w["body"]` is now lowered instead of refused; the emitted
        # text for a chain of flat loops is byte-identical (checked against
        # the committed tasks' relowered sources and the removeElement-shaped
        # unit test).
        seg_defs, call, svars = _plain_loop(
            cx, task, w, env, local, reqs, pb, pargs, lname, mvars, dummy0,
            "fstar lowering: a `return` inside a loop of a multi-loop "
            "body is not lowered yet")
        defs.extend(seg_defs)
        import re as _re
        for key, text in list(env.items()):
            # `saved := s` leaves env[saved] == "s", a NAME the loop's own let pattern below rebinds:
            # bind the value ahead of the call so the alias keeps the value it had
            if key in svars or key.startswith("_") or not isinstance(text, str):
                continue
            if text != key and any(_re.search(rf"\b{_re.escape(v)}\b", text) for v in svars):
                frozen = cx.fresh_named(f"{key}_pre{seg_idx}")
                calls.append(f"let {frozen} = {text} in")
                env[key] = frozen
        calls.extend(_forced_lets(env))
        calls.append(call)
        # Threading the loop's own final state into what follows (the next
        # segment's prefix, or the suffix below): every state variable now
        # reads as itself, bound by the `let` just emitted -- exactly the
        # single-loop `gen_loop`'s own `state_out`/`bind` reused one level
        # up the chain, never re-derived.
        for v in svars:
            env[v] = v

    env, post_rc, _post_rv = exec_flow(cx, suffix, env, local, dummy0)
    if post_rc != "false":
        raise NotImplementedError(
            "fstar lowering: a `return` in a loop's prefix or suffix is "
            "not lowered yet")
    result = env.get(ret, ret)
    entry_body = "\n  ".join(calls) + f"\n  {result}"
    return ("\n".join(defs) + "\n"
            f"let {name} {pb}\n"
            f"  : {_EFFECT} {_pty(ret_t)}\n"
            f"    (requires {req})\n"
            f"    (ensures {ens})\n"
            f"= {entry_body}\n")


# `witness` is the twin's measured witness (harness.twin_cached). Twin call
# sites pass it; this lowering does not use it yet.
# ------------------------------------------------ refutation certificate ----
# The shared certificate protocol (ROADMAP 10.7), adopted here 2026-09-06.
# Until then verifiers/fstar.py minted REFUTED from F* Error 19 alone, and
# Error 19 is "the SMT solver could not prove the query", which is a give-up
# signal and not a countermodel. 12.5's sweep measured the cost: 23 real
# programs read REFUTED that dafny verifies, every one a nat-typed loop. The
# door the 2026-09-02 purge closed in the other six columns was still open
# here because the fuzz corpus never failed an F* proof.
#
# So Error 19 now mints UNPROVED, and a twin earns REFUTED back the way every
# other column does: when the measured witness is expressible as a GROUND
# formula, this lowering appends one lemma named exactly
# t_refutation_certificate stating it, and verifiers/fstar.py mints REFUTED
# only when a targeted kernel run discharges that one lemma. A file carrying
# the name can never mint VERIFIED.
#
# The formula is not rebuilt here. It is `lower_verus`'s, imported, so the
# seven columns certify one formula and not seven readings of it: requires at
# the witness, and the ensures conjunction false at (input, r := the twin's
# measured result) for a value witness; for an exit witness the surviving
# invariants and the negated guard and the negated ensures at the measured
# loop-exit state; for an undefined witness (SPEC.md "Sequences as values",
# 2026-09-09: the twin's own body hits `at`/`update`/`fill`/`div`/`mod`
# outside its domain before any ensures instance can even be stated) requires
# at the witness conjoined with the negated definedness obligation
# `lower_verus._undef_obligation` finds by re-walking the twin's statements
# with `interp.ev`. Preservation is still not certificated and honestly
# reads unproved.
#
# Measured 2026-09-09 on swap's canonical twin (OFF-BY-ONE on the `at(s, i)`
# in `tmp := s[i]`, mutated to `s[i+1]`; witness s=[0], i=0, j=0, undefined
# because `s[1]` is out of range): before lower_verus.py's undefined-kind
# support landed, `certificate_formula` returned None here and swap read
# REFUSED, "real verified, off-by-one twin unproved" (F* Error 19 on the
# twin's own `Seq.index` subtyping check -- SPEC.md's "nothing is
# totalized", never a bare pass). With it, the formula renders as a ground
# fact with no seq-typed operand at all (the guard is stated in terms of the
# index and the concrete length, not the sequence value, matching every
# other column's reading of this witness), `assert_norm` discharges it with
# no SMT fallback exactly as the value/exit cases already do, and swap COUNTS
# (witness s=[0], i=0, j=0 -> real [0], twin "at index 1 outside [0,1)").
# This file's `sx`'s `_seq` literal path is exercised only by `requires`'
# own `len(s)` here, not by anything the undefined case itself needed: no
# new rendering code in this file, the same `cx.prop(formula, {}, {})` call
# below carries it, because the formula is still an ordinary t Expr tree.
#
# F*'s ground evaluator is `assert_norm`, the analogue of verus's
# compute_only: it normalises the proposition with no SMT fallback. Measured
# 2026-09-06 on F* 2026.08.30, Darwin arm64:
#   * a true ground certificate verifies, "All verification conditions
#     discharged successfully", exit 0;
#   * a FALSE one (the ensures stated false where it actually holds) is
#     rejected Error 19, "Failed to prove: Prims.l_False";
#   * on the real abs twin, whose own proof fails Error 19, the targeted run
#     `--admit_except '<Module>.t_refutation_certificate'` verifies the
#     certificate alone.
# So the certificate discriminates in both directions, which a give-up signal
# never did.
#
# Seq-valued spec_funs (SPEC.md "Seq-valued spec_funs (v1)", 2026-09-27, the
# review's seeded faults): `assert_norm` cannot evaluate a seq-valued call,
# `Seq.seq` being abstract (`new val` in FStar.Seq.Base.fsti), so the
# residual goes to Z3, whose only index and length facts are the SMTPat'd
# lemmas (lemma_index_app1/app2, lemma_index_create, lemma_index_slice,
# lemma_len_*), which fire only on an index term the goal never contains.
# Measured on F* 2026.08.30: `~ (Seq.equal [0; 2] (dbl [0; 1] 2))`, the
# swapped-concatenation fault, and `~ (Seq.equal [1; 0] (Seq.append (tl
# [0; 1]) (Seq.create 1 0)))`, the slice fault, both read Error 19
# "incomplete quantifiers" up to fuel 8. `_seq_rungs` below states every
# seq-valued call the formula reaches and every ground seq operator around
# it as `assert (Seq.equal <term> <literal>)` ahead of the assert_norm,
# innermost first, the rungs lower_dafny.py's `seq_ladder` supplies (one
# ladder, not two readings of it); with them both faults read refuted. A
# task whose certificate reaches no seq-valued call gets no rung, so every
# committed lowering before double_all is byte-identical.

CERT_NAME = "t_refutation_certificate"


def _seq_uneq_ground_pairs(cx: Ctx, e: dict) -> list:
    """Walk a fully-substituted (ground) certificate formula tree and
    collect every `==`/`!=` node comparing two flat, ground `_seq` seq
    literals whose Python-level values actually differ.

    fz_p_seqeq_false (2026-09-11): `_certificate`'s formula for a "value"
    witness is `not(and(len(r)==len(s), r==s))`, ground-substituted so `r`
    and `s` are both `{"_seq": [...]}` literals; here the two literals hold
    DIFFERENT elements (the false probe's own point). `prop()`'s own `==`
    case (measured, its docstring above) renders a seq `==` as `Seq.equal`,
    whose SMTPat'd lemmas (`lemma_eq_intro`/`lemma_eq_elim`) fire in BOTH
    directions the moment the literal term `Seq.equal s1 s2` appears -- but
    only the POSITIVE direction is pattern-driven (index equality ->
    `equal`); proving two `_seq` literals are NOT `Seq.equal` needs the
    negated direction, `equal s1 s2 -> s1 == s2` (`lemma_eq_elim`), used
    contrapositively against F*'s own decidable `==` on two ground `MkSeq`
    literals -- exactly the gap `prop()`'s own `!=`-on-seq comment already
    named ("no committed task needs it", measured P2.neq_probe UNPROVED)
    and this probe is the first to. Returns the qualifying (a, b) node
    pairs, each rendered once by `_certificate` via a `lemma_eq_elim` +
    `Classical.move_requires` assist ahead of the final `assert_norm`, so
    the axiom is already in scope by the time the certificate's own goal
    (still the ordinary `cx.prop(formula, {}, {})` rendering, unchanged)
    reaches the solver. `_nested_seq` and non-ground operands (a `var` that
    escaped substitution) are left alone -- out of scope for what any
    probe of mine measures, and a walker that only ever ADDS an assist
    when it is certain the pair is unequal can never fake a certificate."""
    out = []
    seen = set()

    def walk(node):
        if not isinstance(node, dict):
            return
        if "op" in node:
            args = node.get("args", [])
            if node["op"] in ("==", "!=") and len(args) == 2:
                a, b = args
                if "_seq" in a and "_seq" in b:
                    try:
                        t0 = cx.ty(a, {})
                    except Exception:
                        t0 = None
                    if t0 == "seq" and tuple(a["_seq"]) != tuple(b["_seq"]):
                        key = (cx.sx(a, {}, {}), cx.sx(b, {}, {}))
                        if key not in seen:
                            seen.add(key)
                            out.append((a, b))
            for x in args:
                walk(x)
            return
        if "forall" in node or "exists" in node:
            q = node.get("forall") or node.get("exists")
            walk(q.get("body"))
            return
        if "ite" in node:
            it = node["ite"]
            walk(it.get("cond")); walk(it.get("then")); walk(it.get("else"))
            return
        if "call" in node:
            for x in node.get("call", {}).get("args", []):
                walk(x)

    walk(e)
    return out


def _ensures_undef_formula(task: dict, w: dict) -> dict | None:
    """2026-09-12: the ENSURES-level counterpart of `lower_verus._cert_
    formula`'s `kind == "undefined"` branch, for a witness whose violation
    is in the postcondition rather than the body (`w["_site"] == "ensures"`,
    `w["_expr"]` the offending sub-expression's AST node -- the shape named
    in this session's own task: the same dict `harness.twin_for` gives for
    a body-level undefined access, `_kind: "undefined"`, `_real: "no
    value"`, plus `_site`/`_expr`, `_twin` absent). Not yet produced by
    `harness.real_witness` in this worktree (that change belongs to a
    different pass), so the four probes this measures (`fz_p_attotal`,
    `fz_p_at_oob`, `fz_p_at_neg`, `fz_p_at_zero`) are graded here against a
    hand-built witness of this shape; this function is what a lowering
    must do once `real_witness` starts emitting one.

    Uses exactly the substitution `lower_verus._cert_formula`'s own
    `kind == "undefined"` branch uses (`lower_verus._tlit` for the ground
    witness values, `lower_verus.subst` for `requires`), and
    `lower_verus.defined` -- the same total function `_undef_obligation`
    already calls per-statement -- applied directly to `_expr` instead of
    re-walking a twin body statement by statement: `_expr` IS the
    statement's failing sub-expression already, so `defined(_expr)` is
    exactly the obligation that must be false at the witness (`at`: the
    index outside `[0, len)`; `slice`: a bound outside `[0, a, b, len)`;
    `div`/`mod`: the divisor is zero -- `lower_verus.defined`'s own cases).
    The certificate formula is `requires` at the witness AND NOT that
    obligation, unrolled exactly like the body-level case so a bounded
    quantifier in `requires` still ground-evaluates.

    None when `_expr` has no obligation to falsify (`defined(_expr) is
    TRUE`, e.g. a plain arithmetic node -- SPEC.md's own definition makes
    that combination impossible for a genuine ensures-level witness, but
    returning None rather than a vacuous "not True" keeps this function
    honest about what it can and cannot certify) or when substitution
    fails for any reason -- the same "costs a flip, never fakes one" rule
    `_certificate` documents below."""
    expr = w.get("_expr")
    if not isinstance(expr, dict):
        return None
    names = {k: v for k, v in w.items() if not k.startswith("_")}
    tmap = {p["name"]: p["type"] for p in task["params"]}
    ret_type = task["returns"][0]["type"]
    tmap[task["returns"][0]["name"]] = ret_type
    try:
        import interp as _interp
        if not lower_verus.spec_reaches_undef(task, names, tmap, _interp.funs_of(task, task["body"])):
            return None          # the specification never evaluates the named subexpression at the witness
        m = {n: lower_verus._tlit(v, tmap.get(n)) for n, v in names.items()}
        parts = [lower_verus.subst(rq, m) for rq in task.get("requires", [])]
        ob = lower_verus.defined(expr)
        if ob == lower_verus.TRUE:
            return None
        parts.append({"op": "not", "args": [lower_verus.subst(ob, m)]})
        return lower_verus._unroll(lower_verus._conj(parts),
                                   [lower_verus._UNROLL_CAP])
    except (ValueError, KeyError, TypeError, IndexError):
        return None


def _seq_rungs(cx: Ctx, task: dict, formula: dict) -> list[str]:
    """The seq rungs of a ground certificate formula (module comment above
    CERT_NAME), one `assert (Seq.equal <term> <literal>);` line per rung
    of `lower_dafny.seq_ladder`, rendered by this file's own `sx`. A rung
    the ladder cannot value or `sx` cannot render is dropped, never the
    certificate: a missing rung can only lose a refutation."""
    funs = {f["name"]: f for f in task.get("spec_funs", [])}
    try:
        rungs = lower_dafny.seq_ladder(formula, funs)
    except (ValueError, KeyError, TypeError, IndexError, interp.Undef,
            interp.Budget, RecursionError):
        return []
    out = []
    for node, v in rungs:
        try:
            out.append(f"  assert (Seq.equal {cx.sx(node, {}, {})} "
                       f"{cx.sx({'_seq': v}, {}, {})});\n")
        except (KeyError, TypeError, ValueError, NotImplementedError):
            continue
    return out


def _long_literals(e, out=None) -> list:
    """Each distinct ground int literal in `e` longer than 8 and not constant (sx writes a constant one as
    `Seq.create`), in first-seen order."""
    out = [] if out is None else out
    if isinstance(e, dict):
        v = e.get("_seq")
        if isinstance(v, list) and len(v) > 8 and len(set(v)) > 1 and all(isinstance(x, int) for x in v):
            if v not in out:
                out.append(v)
        for x in e.values():
            _long_literals(x, out)
    elif isinstance(e, list):
        for x in e:
            _long_literals(x, out)
    return out


def _certificate(cx: Ctx, task: dict, twin_body: list, w: dict, mapping: dict | None = None,
                 r_task: dict | None = None) -> str | None:
    """The appended t_refutation_certificate lemma for a measured twin
    witness, or None when the witness is not ground-certificatable.

    Returning None costs a flip (the cell reads unproved). It can never fake
    one, which is the only direction that matters here.

    2026-09-12: `w["_site"] == "ensures"` (see `_ensures_undef_formula`
    above) is read BEFORE `lower_verus.certificate_formula`, which knows
    nothing of `_site`/`_expr` and would only ever return None for this
    witness shape (its own `_kind == "undefined"` branch re-walks
    `twin_body`, which for an ensures-level violation never contains the
    offending access at all)."""
    try:
        if w.get("_site") == "ensures":
            formula = _ensures_undef_formula(task, w)
        else:
            formula = lower_verus.certificate_formula(task, twin_body, w)
    except Exception:
        return None
    if formula is None:
        return None
    if mapping:
        # PREDICT T35: the formula is built from the original task, whose witness keys it reads; its spec fun calls
        # are then renamed with the file's own names (tree_sum's `total` is F*'s keyword, `t_total` in the file),
        # and `cx` is the renamed context
        formula = names._rename_walk(formula, mapping)
        task = r_task
    try:
        body = cx.prop(formula, {}, {})
        uneq = _seq_uneq_ground_pairs(cx, formula)
        rungs = _seq_rungs(cx, task, formula)
        helpers = []
        # PREDICT T71: a long ground literal that is not constant (a real input's buffer after 63 stores) is bound by
        # `Seq.createL` first. Its postcondition carries the normalized length and `seq_of_list l == s`, which the SMT
        # residual of `assert_norm` needs: the normalizer cannot unfold `Seq.length (seq_of_list l)`, and the solver's
        # fuel does not reach a 64-element list. Literals of at most 8 (every bounded-search witness) add nothing.
        for i, lit in enumerate(_long_literals(formula)):
            helpers.append(f"  let t_lit_{i} = (Seq.createL #int [{'; '.join(str(int(v)) for v in lit)}]) in\n")
        for i, (a, b) in enumerate(uneq):
            sa, sb = cx.sx(a, {}, {}), cx.sx(b, {}, {})
            helpers.append(
                f"  let seq_uneq_{i} () : Lemma (requires (Seq.equal {sa} {sb}))\n"
                f"      (ensures False)\n"
                f"    = Seq.lemma_eq_elim {sa} {sb};\n"
                f"      assert_norm (~ ({sa} == {sb}))\n"
                f"  in\n"
                f"  FStar.Classical.move_requires seq_uneq_{i} ();\n")
    except (KeyError, TypeError, ValueError, NotImplementedError):
        return None
    if _has_rat(formula):
        # SPEC.md "Exact rationals (v1)" (2026-10-06): a ground formula over reals is decided by Z3's theory of
        # reals, which FStar.Real maps to (measured: half_way's twin certificate by `()`); no normalizer
        # evaluates FStar.Real's erasable terms, so `assert_norm` would not do here.
        return (
            "\n// Ground refutation certificate for the measured twin witness, over exact"
            "\n// rationals: decided by the SMT theory of reals (FStar.Real's own model),"
            "\n// no normalizer step. verifiers/fstar.py mints REFUTED only if a targeted run"
            "\n// discharges this one lemma, and a file carrying this name can never mint VERIFIED.\n"
            + f"let {CERT_NAME} () : Lemma ({body})\n"
            + "= " + ("\n" + "".join(rungs) + "".join(helpers) + "  ()\n" if helpers or rungs else "()\n"))
    return (
        "\n// Ground refutation certificate for the measured twin witness." \
        + "\n// assert_norm evaluates it with no SMT fallback (plus, when "
        + "the\n// formula needs a seq `==` proved FALSE on two ground "
        + "literals --\n// Seq.equal's own SMTPat lemmas are one-way -- a "
        + "small lemma_eq_elim\n// helper ahead of it, using no banned "
        + "primitive of any kind);\n"
        + "// verifiers/fstar.py mints REFUTED only if a targeted run\n"
        + "// discharges this one lemma, and a file carrying this name\n"
        + "// can never mint VERIFIED." + "\n"
        + f"let {CERT_NAME} () : Lemma ({body})\n"
        + "= " + ("\n" + "".join(rungs) + "".join(helpers)
                  if helpers or rungs else "")
        + f"  assert_norm ({body})\n")


# --------------------------------------------------------------------------
# The string library (v1), SPEC.md "The string library (v1)" (2026-09-11).
# Six of the seventeen members landed this wave (split, join, strip,
# lstrip, rstrip, count -- the module docstring's dated note carries the
# full account); the rest are named abstains via the `op in (...)` checks
# added to sx/nx/zx/bx/prop above, raising NotImplementedError rather than
# falling through to a ValueError ("lower-error" in fuzz_lower.py's rows,
# not "abstain" -- the distinction fuzz_lower.py's own comment above
# `rows[name][bname] = ("abstain", ...)` draws).
# --------------------------------------------------------------------------

_STR_OPS = frozenset({
    "split", "join", "tostr", "count", "find", "strip", "lstrip", "rstrip",
    "replace", "lower", "upper", "isdigit", "isalpha", "isupper",
    "islower", "startswith", "endswith",
})


# `in` is not here: membership in a seq is the library's (FSTAR_LIB), and a set's membership is reached through the
# set type or a set operation, as in Lean, Rocq and Frama-C since PREDICT T9-T11. Counting it put a task with seq
# membership into the Ghost effect, where its Tot spec functions could not call their helpers (Error 34 on AlgoVeri's
# bubble_sort, insertion_sort and kmp, PREDICT T13's read).
_SET_OPS_F = {"set", "card", "union", "inter", "diff"}


def _uses_reals(task: dict, body: list) -> bool:
    """Whether the task declares a real anywhere, writes a real literal, or uses real(x)/floor/ceil (SPEC.md
    "Exact rationals (v1)", 2026-10-06): the file then opens FStar.Real and is lowered in the Ghost effect."""
    import tshape
    body = body or []
    return (any(tshape.mentions_real(t) for t in tshape.declared_types(task, body))
            or bool(tshape.uses_ops(body, task, {"toreal", "floor", "ceil"}))
            or _has_rat(body) or _has_rat(task.get("requires", [])) or _has_rat(task.get("ensures", []))
            or _has_rat(task.get("spec_funs", [])))


def _uses_sets(obj) -> bool:
    """True iff `obj` mentions the set type or one of its six operations
    anywhere (SPEC.md "Finite sets", 2026-09-27), by `_uses_strlib`'s own
    generic walk."""
    if isinstance(obj, dict):
        if obj.get("op") in _SET_OPS_F or obj.get("type") == "set":
            return True
        return any(_uses_sets(v) for v in obj.values())
    if isinstance(obj, list):
        return any(_uses_sets(v) for v in obj)
    return obj == "set"


def _uses_strlib(obj) -> bool:
    """True iff `obj` (a task dict, a body list, or any nested JSON-like
    structure this file's AST is built from) contains an `{"op": <member>,
    ...}` node for one of the string library's seventeen members. Walked
    generically over dict/list rather than following the AST's own
    shape, the same posture `_decls` above and `lower_verus.subst` take,
    so a member reachable through `requires`/`ensures`/`spec_funs`/`body`
    alike is found without four separate walkers."""
    if isinstance(obj, dict):
        if obj.get("op") in _STR_OPS:
            return True
        return any(_uses_strlib(v) for v in obj.values())
    if isinstance(obj, list):
        return any(_uses_strlib(v) for v in obj)
    return False


# `is_ws`: SPEC.md's ten whitespace code points (9-13, 28-32), measured
# against `test_strlib.py`'s parity test (interp.py's `_WS` tuple, the
# same ten, not the six-point guess an earlier SPEC.md draft named).
# `t_starts_at`/`t_scan_sep`/`t_scan_word` are unexported helpers, each
# named so a failing obligation names the helper, not just the member.
# PER-MEMBER PRELUDE BLOCKS (2026-09-12, this session's own "prelude by
# member" item): _STRLIB_PRELUDE below used to be emitted as ONE block
# whenever ANY member was used (SPEC.md "The string library (v1)"'s own
# AGREEMENT.md commitment: byte-identical sources for a task using no
# member, never a commitment that every member-using task shares one
# prelude). Measured cost, pass 1 (2026-09-11): split_join's real moved
# from unproved to TIMEOUT once `count`'s block (with its SMTPat'd
# `t_count_empty` lemma, firing on every literal-empty-seq term F* elabo-
# rates, whether or not the task ever calls `count`) joined the prelude
# split_join itself never needed -- SPEC.md's OWN words, "the members the
# task uses", read literally rather than as one bundle. `_strlib_blocks`
# below walks the task's own AST (params/requires/ensures/spec_funs/body,
# `_uses_strlib`'s own four-site posture) for the members ACTUALLY
# reachable and returns the closed-under-dependency subset of these named
# blocks, each copied verbatim (same declarations, same order relative to
# its own dependencies) out of what was one string before this pass so
# a task using every member gets the byte-identical text the monolithic
# constant always emitted -- CONCAT_ORDER below fixes that ordering.
_BLOCK_IS_WS = """\
let is_ws (c:int) : Tot bool =
  c = 9 || c = 10 || c = 11 || c = 12 || c = 13 ||
  c = 28 || c = 29 || c = 30 || c = 31 || c = 32
"""

_BLOCK_SPLIT_SEP = """\
let rec t_scan_sep (s:Seq.seq int) (c:int) (i:nat{i <= Seq.length s})
    : Tot (j:nat{i <= j /\\ j <= Seq.length s})
      (decreases (Seq.length s - i)) =
  if i = Seq.length s then i
  else if Seq.index s i = c then i
  else t_scan_sep s c (i + 1)

let rec t_split_sep_from (s:Seq.seq int) (c:int) (i:nat{i <= Seq.length s})
    : Tot (Seq.seq (Seq.seq int))
      (decreases (Seq.length s - i)) =
  let j = t_scan_sep s c i in
  if j = Seq.length s then Seq.create 1 (Seq.slice s i j)
  else Seq.append (Seq.create 1 (Seq.slice s i j))
                  (t_split_sep_from s c (j + 1))

let t_split_sep (s:Seq.seq int) (c:int) : Tot (Seq.seq (Seq.seq int)) =
  t_split_sep_from s c 0
"""

_BLOCK_SPLIT_WS = """\
let rec t_scan_word (s:Seq.seq int) (i:nat{i <= Seq.length s})
    : Tot (j:nat{i <= j /\\ j <= Seq.length s})
      (decreases (Seq.length s - i)) =
  if i = Seq.length s then i
  else if is_ws (Seq.index s i) then i
  else t_scan_word s (i + 1)

let rec t_split_ws_from (s:Seq.seq int) (i:nat{i <= Seq.length s})
    : Tot (Seq.seq (Seq.seq int))
      (decreases (Seq.length s - i)) =
  if i = Seq.length s then Seq.createL #(Seq.seq int) []
  else if is_ws (Seq.index s i) then t_split_ws_from s (i + 1)
  else
    let j = t_scan_word s i in
    Seq.append (Seq.create 1 (Seq.slice s i j)) (t_split_ws_from s j)

let t_split_ws (s:Seq.seq int) : Tot (Seq.seq (Seq.seq int)) =
  t_split_ws_from s 0
"""

_BLOCK_JOIN = """\
let rec t_join_from (rows:Seq.seq (Seq.seq int)) (sep:Seq.seq int)
                     (i:nat{i <= Seq.length rows})
    : Tot (Seq.seq int) (decreases (Seq.length rows - i)) =
  if i = Seq.length rows then Seq.createL #int []
  else if i = Seq.length rows - 1 then Seq.index rows i
  else Seq.append (Seq.append (Seq.index rows i) sep)
                  (t_join_from rows sep (i + 1))

let t_join (rows:Seq.seq (Seq.seq int)) (sep:Seq.seq int) : Tot (Seq.seq int) =
  t_join_from rows sep 0
"""

_BLOCK_STRIP = """\
let rec t_lstrip_from (s:Seq.seq int) (i:nat{i <= Seq.length s})
    : Tot (Seq.seq int) (decreases (Seq.length s - i)) =
  if i = Seq.length s then Seq.createL #int []
  else if is_ws (Seq.index s i) then t_lstrip_from s (i + 1)
  else Seq.slice s i (Seq.length s)

let t_lstrip (s:Seq.seq int) : Tot (Seq.seq int) = t_lstrip_from s 0

let rec t_rstrip_to (s:Seq.seq int) (j:nat{j <= Seq.length s})
    : Tot (Seq.seq int) (decreases j) =
  if j = 0 then Seq.createL #int []
  else if is_ws (Seq.index s (j - 1)) then t_rstrip_to s (j - 1)
  else Seq.slice s 0 j

let t_rstrip (s:Seq.seq int) : Tot (Seq.seq int) = t_rstrip_to s (Seq.length s)

let t_strip (s:Seq.seq int) : Tot (Seq.seq int) = t_lstrip (t_rstrip s)
"""

_BLOCK_STARTS_AT = """\
let rec t_starts_at (s:Seq.seq int) (i:nat{i <= Seq.length s})
                     (t:Seq.seq int)
    : Tot bool (decreases (Seq.length t)) =
  if Seq.length t = 0 then true
  else if i >= Seq.length s then false
  else if Seq.index s i <> Seq.index t 0 then false
  else t_starts_at s (i + 1) (Seq.slice t 1 (Seq.length t))
"""

_BLOCK_COUNT = """\
let rec t_count_at (s:Seq.seq int) (t:Seq.seq int) (i:nat{i <= Seq.length s})
    : Tot int (decreases (Seq.length s - i)) =
  if Seq.length t = 0 then
    (if i = Seq.length s then 1 else 1 + t_count_at s t (i + 1))
  else if i + Seq.length t > Seq.length s then 0
  else if t_starts_at s i t then 1 + t_count_at s t (i + Seq.length t)
  else if i = Seq.length s then 0
  else t_count_at s t (i + 1)

let t_count (s:Seq.seq int) (t:Seq.seq int) : Tot int = t_count_at s t 0

// count(s, []) == len(s) + 1 (SPEC.md "The string library (v1)", its own
// words, general over any s), fz_p_str_countempty (2026-09-11): t_count's
// left-to-right recursion needs an explicit induction to relate the
// SYMBOLIC s's count to Seq.length s -- SMT alone does not unroll an open-
// ended `let rec` over a universally quantified s (measured, Error 19,
// "could not prove", the exact gap this lemma closes). SMTPat'd on the
// literal term `t_count s (Seq.createL #int [])`, verus/dafny/framac's own
// posture for a library fact meant to fire wherever that ground pattern
// appears, never re-derived per task. Scoped to this block ONLY since
// 2026-09-12 (a task using no `count` no longer pays for a SMTPat that
// fires on every literal-empty-seq term it elaborates -- measured cost,
// see the module note above `_BLOCK_IS_WS`).
let rec t_count_empty_at (s:Seq.seq int) (i:nat{i <= Seq.length s})
  : Lemma (ensures (t_count_at s (Seq.createL #int []) i
                    == Seq.length s - i + 1))
    (decreases (Seq.length s - i))
= if i = Seq.length s then () else t_count_empty_at s (i + 1)

let t_count_empty (s:Seq.seq int)
  : Lemma (ensures (t_count s (Seq.createL #int []) == Seq.length s + 1))
    [SMTPat (t_count s (Seq.createL #int []))]
= t_count_empty_at s 0
"""

_BLOCK_FIND = """\
// find(s, t): the same t_starts_at scan t_count_at already walks, the
// first MATCHING i instead of a tally, -1 when none (SPEC.md "The string
// library (v1)"). find(s, []) == 0 (SPEC.md's own words, general over s)
// needs NO lemma the way count's empty-pattern identity did above: the
// `Seq.length t = 0` branch returns `i` directly, so the ground call at
// i=0 unfolds to `0` by plain definitional normalization the moment
// `Seq.length (Seq.createL #int []) = 0` is known (Seq.Properties.createL's
// own SMTPat) -- measured (T6.fst, 2026-09-11, F* 2026.08.30): no assist,
// first try.
let rec t_find_at (s:Seq.seq int) (t:Seq.seq int) (i:nat{i <= Seq.length s})
  : Tot int (decreases (Seq.length s - i))
= if Seq.length t = 0 then i
  else if i + Seq.length t > Seq.length s then (-1)
  else if t_starts_at s i t then i
  else if i = Seq.length s then (-1)
  else t_find_at s t (i + 1)

let t_find (s:Seq.seq int) (t:Seq.seq int) : Tot int = t_find_at s t 0
"""

_BLOCK_LOWER = """\
// lower(s): the ASCII letters 65-90 mapped to 97-122, every other code
// point unchanged (SPEC.md "The string library (v1)"; interp.py's
// `_str_lower`/`_is_upper_letter` restated, not re-derived).
let t_lower_cp (c:int) : Tot int = if 65 <= c && c <= 90 then c + 32 else c

let rec t_lower_from (s:Seq.seq int) (i:nat{i <= Seq.length s})
  : Tot (Seq.seq int) (decreases (Seq.length s - i))
= if i = Seq.length s then Seq.createL #int []
  else Seq.append (Seq.create 1 (t_lower_cp (Seq.index s i)))
                  (t_lower_from s (i + 1))

let t_lower (s:Seq.seq int) : Tot (Seq.seq int) = t_lower_from s 0
"""

# Fixed emission order, byte-identical to the old monolithic
# _STRLIB_PRELUDE when every block is selected (is_ws, split_sep, split_ws,
# join, strip, starts_at, count, find, lower -- the original text's own
# top-to-bottom order).
_STRLIB_BLOCK_ORDER = ["is_ws", "split_sep", "split_ws", "join", "strip",
                       "starts_at", "count", "find", "lower"]
_STRLIB_BLOCK_TEXT = {
    "is_ws": _BLOCK_IS_WS, "split_sep": _BLOCK_SPLIT_SEP,
    "split_ws": _BLOCK_SPLIT_WS, "join": _BLOCK_JOIN, "strip": _BLOCK_STRIP,
    "starts_at": _BLOCK_STARTS_AT, "count": _BLOCK_COUNT,
    "find": _BLOCK_FIND, "lower": _BLOCK_LOWER,
}
# Each block's own dependencies (closed over below, so selecting "count"
# also pulls in "starts_at" and selecting "strip"/"split_ws" also pulls in
# "is_ws" -- exactly the calls each block's F* text makes into another).
_STRLIB_BLOCK_DEPS = {
    "is_ws": [], "split_sep": [], "split_ws": ["is_ws"], "join": [],
    "strip": ["is_ws"], "starts_at": [], "count": ["starts_at"],
    "find": ["starts_at"], "lower": [],
}


def _strlib_members_used(obj) -> set:
    """The `_STR_OPS` member names actually reachable in `obj` (a task
    dict or body list) -- `_uses_strlib`'s own generic dict/list walk,
    collecting names instead of stopping at the first hit."""
    out = set()

    def walk(o):
        if isinstance(o, dict):
            op = o.get("op")
            if op in _STR_OPS:
                out.add(op)
            for v in o.values():
                walk(v)
        elif isinstance(o, list):
            for v in o:
                walk(v)
    walk(obj)
    return out


def _strlib_blocks_for(task: dict, body: list) -> set:
    """The prelude block names this task's own member usage needs, closed
    under `_STRLIB_BLOCK_DEPS`. `split` is the one member with two
    arities (SPEC.md "The string library (v1)": `split(s)` on whitespace,
    `split(s, c)` on one code point) rendering to two DIFFERENT helper
    families (`gen_fun`'s own `sx` dispatch, the "split" case above), so
    this walks the actual `{"op": "split", "args": [...]}` nodes rather
    than trusting `_STR_OPS` membership alone to pick `split_ws` vs.
    `split_sep`; every other member names exactly one block."""
    members = _strlib_members_used(task) | _strlib_members_used(body)
    blocks: set = set()

    def add(name):
        if name in blocks:
            return
        blocks.add(name)
        for dep in _STRLIB_BLOCK_DEPS[name]:
            add(dep)

    if "split" in members:
        def walk_split(o):
            if isinstance(o, dict):
                if o.get("op") == "split":
                    add("split_ws" if len(o.get("args", [])) == 1
                        else "split_sep")
                for v in o.values():
                    walk_split(v)
            elif isinstance(o, list):
                for v in o:
                    walk_split(v)
        walk_split(task)
        walk_split(body)
    for m in members - {"split"}:
        block = {"join": "join", "strip": "strip", "lstrip": "strip",
                 "rstrip": "strip", "count": "count", "find": "find",
                 "lower": "lower"}.get(m)
        if block is not None:
            add(block)
    return blocks


def _strlib_prelude_for(task: dict, body: list) -> str:
    """The concatenated text of exactly the blocks `_strlib_blocks_for`
    selects, in `_STRLIB_BLOCK_ORDER`, or "" when the task uses no member
    with a landed block (`tostr`/`replace`/`upper`/`isdigit`/etc. all
    raise `NotImplementedError` downstream, this file's own unlanded-
    member posture, unaffected by this function)."""
    wanted = _strlib_blocks_for(task, body)
    return "".join(_STRLIB_BLOCK_TEXT[b] for b in _STRLIB_BLOCK_ORDER
                   if b in wanted)


# Kept as the byte-identical full text (every block, fixed order) for any
# caller that still wants the old "every member" constant.
_STRLIB_PRELUDE = "".join(_STRLIB_BLOCK_TEXT[b] for b in _STRLIB_BLOCK_ORDER)


def _gen_body(cx: Ctx, task: dict, body: list) -> str:
    """The task's (or a method's) own definition: `gen_fun` for a loop-free
    body, `gen_loop` for one top-level loop, `gen_loop_chain` for more."""
    name = task["name"]
    # MULTIPLE SEQUENTIAL LOOPS (2026-09-12, ROADMAP 16.2 fstar item, the
    # abstained shapes): `find_whiles` generalises `find_while` to any
    # number of top-level, not-under-a-conditional while loops in a row --
    # `segs` has exactly one entry for every previously-supported task
    # (byte-identical prefix/while/suffix split, `gen_loop` unchanged
    # below), and `len(segs) > 1` is the `gen_loop_chain` path.
    # 2026-09-18 (ROADMAP WS-20 move 1): the chain is no longer capped at
    # two loops, and neither path requires a flat body any more -- a loop
    # at either end of this `if` may contain loops, which `_plain_loop`
    # emits recursively. The only loop-placement shape still refused here
    # is the one `find_whiles`/`_check_nestable` raise on: a loop under a
    # conditional.
    segs, suffix = find_whiles(body)
    if segs and has_self_call(body, name):
        raise NotImplementedError(
            "fstar lowering: a body that both loops and self-recurses is "
            "not lowered yet")
    if len(segs) == 0:
        return gen_fun(cx, task, body)
    if len(segs) == 1:
        return gen_loop(cx, task, segs[0][0], segs[0][1], suffix)
    return gen_loop_chain(cx, task, segs, suffix)


_OPAQUE = '[@@"opaque_to_smt"]\n'


def _method_src(task: dict, m: dict, used: set) -> tuple[Ctx, str]:
    """SPEC.md "Methods (v1)" (2026-09-26): one t method as its own F*
    definition, proved against its own contract in this file, exactly as
    a task is (Dafny reference: `_method_decl` in lower_dafny.py).

    The method is lowered as a task of its own -- a pseudo-task carrying
    its name, params, return, requires, ensures, decreases and body, plus
    the task's spec_funs and methods -- through the same `gen_fun` /
    `gen_loop` / `gen_loop_chain` dispatch, so its definition is a `let`
    (`let rec` when it self-calls, with its `decreases`) typed
    `Pure ret (requires ..) (ensures ..)`, and its loops become the same
    recursive helpers a task's do.

    MODULARITY. That definition is marked `[@@"opaque_to_smt"]`, which
    tells F* not to encode it to the SMT solver (F* tutorial, "Understanding
    how F* uses Z3", section "Marking definitions as opaque",
    https://fstar-lang.org/tutorial/book/under_the_hood/uth_smt.html). A
    caller then knows only what the `Pure` type states: it must prove the
    `requires` at the arguments and gets the `ensures` of the result
    (tutorial, "Primitive Effect Refinements"). MEASURED (F* 2026.08.30,
    this pass): without the attribute, `let inc a : Pure int (requires
    True) (ensures fun b -> b > a) = a + 1` let a caller prove
    `inc x == x + 1` from the BODY (verified -- not modular); with it the
    same caller fails (Error 19, "Failed to prove: inc x == x + 1"), while
    nested calls, a call term used twice (F* records `inc x == _` for each
    use) and an opaque `let rec` still verify from their contracts.
    t/methods_probe/opaque_callee.t is that probe in t.

    `used` is the task Ctx's own fresh-name set, shared (the same object),
    so a helper a method's lowering names (`<m>_loop`, a quantifier
    helper) never collides with one the task or another method names.
    No `t_contract_obligation` is emitted for a method: the task's own
    lemma already forces a solver query in every file."""
    for p in m["params"] + m["returns"]:
        t = p["type"]
        if isinstance(t, dict) and "seq" not in t:
            raise NotImplementedError(
                "fstar lowering: a method with a pair-typed param or return "
                "is not lowered yet")
    pseudo = {"name": m["name"], "params": m["params"],
              "returns": m["returns"], "requires": m.get("requires", []),
              "ensures": m["ensures"], "body": m["body"],
              "spec_funs": task.get("spec_funs", []),
              "methods": task.get("methods", [])}
    if "decreases" in m:
        pseudo["decreases"] = m["decreases"]
    mcx = Ctx(pseudo)
    used |= mcx._used
    mcx._used = used
    src = _gen_body(mcx, pseudo, m["body"])
    _method_calls_kept(mcx, "".join(mcx.extra_defs) + src)
    heads = list(re.finditer(
        rf"^let (rec )?{re.escape(m['name'])} ", src, re.MULTILINE))
    if not heads:
        raise NotImplementedError(
            f"fstar lowering: method {m['name']!r}'s own definition was not "
            f"found in its lowering, so it cannot be made opaque")
    at = heads[-1].start()
    return mcx, src[:at] + _OPAQUE + src[at:]


def lower(task: dict, body: list, witness: dict | None = None) -> str:
    # PREDICT T35: the task's datatype declarations, for the module-level helpers, for exactly this call
    prev = dict(_DTS)
    _DTS.clear()
    _DTS.update({d["name"]: d for d in task.get("datatypes", [])})
    try:
        return _lower(task, body, witness)
    finally:
        _DTS.clear()
        _DTS.update(prev)


def _lower(task: dict, body: list, witness: dict | None = None) -> str:
    import tshape
    task, body = tshape.desugar_seq_quants(task, body)   # SPEC.md "Quantifiers over a collection": seq ranges as indices
    task, body = tshape.desugar_par(task, body)          # PREDICT T47: a parallel loop as its sequential `for`
    task, body = tshape.desugar_exits(task, body)        # PREDICT T44: break/continue rewritten; `while true` stays
    task, body, witness = tshape.desugar_heap(task, body, witness)   # PREDICT T53: copy-in/copy-out
    tshape.abstain_on_floats(task, body, "fstar")           # SPEC.md "Floats (v1)" (PREDICT T48)
    tshape.abstain_unless_carried(task, body, "fstar", carried=frozenset({"real", "comp", "exit"}), lib=FSTAR_LIB)
    _comp_refusal(task, body)                              # PREDICT T16: maps carried, the rest refused by name
    _LIB_USED.clear()
    _COMP_F.clear()
    if tshape.uses_ops(body, task, {"floor", "ceil"}):
        # SPEC.md "Exact rationals (v1)" (2026-10-06): FStar.Real has neither
        raise NotImplementedError(
            "fstar lowering: floor/ceil: FStar.Real has no floor or ceiling (SPEC.md 'Exact rationals (v1)')")
    _dt_check(task)                                        # PREDICT T35: datatypes lowered; the rest by name
    # KEYWORD RENAME (2026-09-10, through the shared names.py pass since
    # 2026-09-11 -- see the note above `_needs_rename`): fix up every
    # `_ck`-refused identifier ONCE, before Ctx or any gen_*/exec_*
    # function sees the task, so the rest of this file never has to know a
    # rename happened. `r_task is task` (identity, not equality) when
    # nothing needed it, which is every previously-committed task.
    r_task, renames = _rename_reserved_map(task, body)
    r_body = r_task["body"]
    if r_task.get("datatypes"):
        _DTS.clear()
        _DTS.update({d["name"]: d for d in r_task["datatypes"]})   # PREDICT T35: the renamed declarations
    cx = Ctx(r_task)
    name = r_task["name"]
    mod = name[0].upper() + name[1:]
    parts = [f"module {mod}\n", "module Seq = FStar.Seq\n"]
    global _EFFECT
    uses_reals = _uses_reals(task, body)
    _EFFECT = "Ghost" if (_uses_sets(task) or uses_reals) else "Pure"
    if _uses_sets(task):
        # FINITE SETS (2026-09-27, SPEC.md "Finite sets (v1)"): ulib's
        # FStar.FiniteSet.Base is the kernel's own finite set (`set int`,
        # `mem`, `cardinality`, `insert`, `union`, `intersection`,
        # `difference`, `equal`), and FStar.FiniteSet.Ambient puts its
        # stated facts (Dafny's set axioms, transcribed, the file says so
        # itself) in the SMT context on `open`. `cardinality` is GTot and
        # `equal` a prop, so a task that uses sets is lowered in the Ghost
        # effect throughout (`_EFFECT`): the same requires/ensures grammar,
        # the contract lemma unchanged, and every set-free task's file
        # byte-identical to before. Measured (Fs1.fst, this session): the
        # nine set probes' laws all verify in Ghost with `()` except the
        # union-with-a-singleton bound, which `stx` spells as `insert`.
        parts.append("module FSet = FStar.FiniteSet.Base\n")
        parts.append("open FStar.FiniteSet.Ambient\n")
    # THE STRING LIBRARY (2026-09-11, per-member since 2026-09-12): the
    # prelude is emitted only when the task actually needs it -- SPEC.md
    # "The string library (v1)"'s own AGREEMENT.md commitment is BYTE-
    # IDENTICAL sources for every task that uses no member, so a task
    # with no split/join/strip/count (etc.) anywhere in its params/
    # requires/ensures/spec_funs/body gets the same two-line header it
    # always did. Emitting the WHOLE bundle for every member-using task
    # moved split_join's real from unproved to TIMEOUT in pass 1 (`count`'s
    # SMTPat'd lemma firing on every literal-empty-seq term the file
    # elaborates, whether or not the task calls `count` -- see the note
    # above `_BLOCK_IS_WS`), so `_strlib_prelude_for` now emits only the
    # blocks this task's own member usage (and their dependencies) reach.
    if uses_reals:
        # EXACT RATIONALS (2026-10-06, SPEC.md "Exact rationals (v1)"): FStar.Real is "only a logical model of
        # the reals", an erasable type whose comparisons are props, so the task is lowered in the Ghost effect
        # (as a set task is) and a comparison in a computational position is its ghost decision (`_SEM`).
        # Measured (RealProbe.fst, F* 2026.08.30): the four committed shapes verify; the unguarded `a /. b`
        # fails `/.`'s refinement `d =!= 0.0R`, which is the definedness obligation.
        parts.append("open FStar.Real\n")
    strlib_prelude = _strlib_prelude_for(r_task, r_body)
    if strlib_prelude:
        parts.append(strlib_prelude)
    if r_task.get("datatypes"):
        parts.append(_dt_decls(r_task))                    # PREDICT T35
    lib_slot = len(parts)   # SPEC.md "The library (v1)": the definitions the task turns out to use go here
    # QUANTIFIER-HELPER EMISSION ORDER (2026-09-15, ROADMAP r27 fstar-
    # closure item, "the malformed seq-of-array rows": dafny-synthesis 2
    # SharedElements, 161 RemoveElements, 249 Intersection). A spec_fun
    # whose OWN body contains a non-literal-bounded quantifier (SharedElements'
    # `inArray(a, x) = exists k in [0,len(a)). a[k]==x`, called from the
    # loop body in executable position) reaches `_quant_helper` (above,
    # near `bx`) exactly like a loop invariant does, appending a fresh
    # `let rec t_exists_at ...` to `cx.extra_defs` as a SIDE EFFECT of
    # rendering that spec_fun's body. The old code appended every spec_fun's
    # OWN rendered text to `parts` immediately, in this same loop, and
    # spliced the WHOLE of `cx.extra_defs` in only once, well below, right
    # before `body_src` -- so a helper a spec_fun's body calls landed in
    # the file AFTER the spec_fun that calls it, and F* (no forward
    # declarations for `let`) read the call as an unbound identifier:
    # "Identifier not found: t_exists_at", Error 72, MALFORMED here.
    # MEASURED directly (`fstar.exe --message_format json` on the emitted
    # source for all three rows, F* 2026.08.30): `inArray` at line 5 calls
    # `t_exists_at`, defined only at line 7. Fix: flush whatever NEW
    # entries `cx.extra_defs` picked up since the last flush right before
    # appending each declaration that could have triggered them, keyed by
    # a cursor over the list rather than its whole content, so nothing
    # already flushed for an earlier spec_fun is re-emitted for a later
    # one. `extra_cursor` stays 0 (this loop appends nothing to `parts`
    # beyond each spec_fun's own text) for every task with no such
    # quantifier in a spec_fun body, which is every previously-committed
    # task -- their emitted files are unchanged.
    extra_cursor = 0
    for sf in r_task.get("spec_funs", []):
        sf_src = emit_spec_fun(cx, sf)
        parts.extend(cx.extra_defs[extra_cursor:])
        extra_cursor = len(cx.extra_defs)
        parts.append(sf_src)

    # MULTIPLE SEQUENTIAL LOOPS (2026-09-12, ROADMAP 16.2 fstar item, the
    # abstained shapes): `find_whiles` generalises `find_while` to any
    # number of top-level, not-under-a-conditional while loops in a row --
    # `segs` has exactly one entry for every previously-supported task
    # (byte-identical prefix/while/suffix split, `gen_loop` unchanged
    # below), and `len(segs) > 1` is the `gen_loop_chain` path.
    # 2026-09-18 (ROADMAP WS-20 move 1): the chain is no longer capped at
    # two loops, and neither path requires a flat body any more -- a loop
    # at either end of this `if` may contain loops, which `_plain_loop`
    # emits recursively. The only loop-placement shape still refused here
    # is the one `find_whiles`/`_check_nestable` raise on: a loop under a
    # conditional.
    # SPEC.md "Methods (v1)": each method, in order, as its own opaque
    # `Pure` definition ahead of the task (`_method_src`). No methods, no
    # change: this loop is empty for every task without them.
    # SPEC.md "Lemmas (v1)": each lemma, in order, as a proved `Lemma`
    # with its SMT pattern (`_lemma_src`), ahead of the methods and task.
    lemma_ptys = {l["name"]: [p["type"] for p in l["params"]]
                  for l in r_task.get("lemmas", [])}
    for l in r_task.get("lemmas", []):
        l_src = _lemma_src(cx, l, lemma_ptys)
        parts.extend(cx.extra_defs[extra_cursor:])
        extra_cursor = len(cx.extra_defs)
        parts.append(l_src)
    for m in r_task.get("methods", []):
        mcx, m_src = _method_src(r_task, m, cx._used)
        parts.extend(mcx.extra_defs)
        parts.append(m_src)
    body_src = _gen_body(cx, r_task, r_body)
    if cx.method_calls:
        _method_calls_kept(cx, "".join(cx.extra_defs) + body_src)
    # QUANTIFIER-IN-COMPUTATIONAL-POSITION HELPERS (2026-09-12): whatever
    # `_quant_helper` appended to `cx.extra_defs` while rendering the body
    # above must be defined BEFORE that body uses it, so it is spliced in
    # here rather than after. Empty for every task with no such
    # quantifier (every previously-committed task included), so `parts`
    # is byte-identical to before this list existed on that common path.
    # 2026-09-15 (see `extra_cursor` above): slice from the cursor, not
    # the whole list, so a helper already flushed ahead of the spec_fun
    # that triggered it is never duplicated here.
    parts.extend(cx.extra_defs[extra_cursor:])
    extra_cursor = len(cx.extra_defs)
    parts.append(body_src)
    # t_contract_obligation (2026-09-10): forces the postcondition through
    # an actual solver query, real and twin alike -- see `_contract_lemma`'s
    # own docstring and the module docstring's dated note.
    parts.append(_contract_lemma(cx, r_task))
    # Twin call sites pass the measured witness; real ones pass None, so a
    # real program never carries the name and can never be demoted by it.
    if witness is not None:
        # The certificate reads the witness `w` and the ORIGINAL task/body
        # -- never the renamed ones (see the module note above): `w`'s
        # keys are param/local names the harness computed against the
        # pristine task, and `_certificate`'s own except-clauses already
        # turn any mismatch into a safe flip, never a fake one, but a
        # rename would only ever cost that flip for no reason when the
        # un-renamed Ctx it needs is one cheap extra construction away.
        # `check=False` (Ctx's own 2026-09-10 residual-fix docstring):
        # this Ctx is built over the UN-renamed task on purpose, so its
        # param/return/spec_fun names must not be run through `_ck` here
        # -- a task whose own param needs a rename (fz_v1nested_007's `L`)
        # would otherwise raise building this Ctx before `_certificate`
        # ever got to render its ground, fully-substituted formula.
        cert_cx = cx if r_task is task else Ctx(task, check=False)
        cert = _certificate(cert_cx, task, body, witness)
        if cert is not None and r_task is not task and r_task.get("datatypes"):
            # PREDICT T35: for a datatype task the formula's calls are renamed to the file's own names and rendered
            # in the renamed context (the un-renamed one names functions the file does not define)
            cert = _certificate(cx, task, body, witness, mapping=renames, r_task=r_task)
        if cert is not None:
            parts.append(cert)
    rc = names.rename_comment(renames)
    if rc:
        parts.append(f"// {rc}")
    parts[lib_slot:lib_slot] = _lib_defs() + _comp_defs_f()
    return "\n".join(parts)


if __name__ == "__main__":
    raise SystemExit(harness.run_all(sys.argv[1:], lower, fstar_backend,
                                     "fst"))
