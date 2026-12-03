#!/usr/bin/env python3
"""t/loop_locallm.py -- locallm inside the loop (2026-09-16).

locallm builds a model from nothing on this machine; t decides what it may
learn from. Three steps, each writing files the next one reads:

  corpus    the clean water only: every task that reads verified / refuted in
            all seven kernels (or, with --min-kernels N < 7, in at least N of
            them, with the gap recorded rather than hidden -- graded-trust
            admission, AMBITION.md "t grows as dawnr does": data is admitted
            by recorded trust, clean in seven or six with the gap named; only
            the held-out boundary stays absolute), from
              - the SFT sets loop_dataset.py wrote (a model's answer that also
                passes the problem's own tests; train split only), written as
                "Problem: <English>" and "Signature: <fn>(<kinds>) -> <ret>"
                lines followed by the t task, so the model learns to answer;
                with --spec-docs, beside each of these a second document with
                the same head, a "Spec:" line and the task's declaration and
                requires/ensures clauses only, so the English-to-ensures step
                is trained on its own (arXiv:2305.02301);
              - the lifted DafnyBench tasks whose row in the sweep table reads
                all seven, and the committed t/tasks whose row in
                AGREEMENT.md does, written as the t task alone.
  train     locallm/train.py on that corpus, from random numbers.
  generate  one answer per held-out problem (the split's eval ids, never in
            the corpus), written as out/spec-experiment/<tag>/raw/<id>.json in
            spec_experiment.py's record shape, so its extract, tests and
            run_par.py grade locallm exactly as they grade every other model.

Run the python that has torch (~/.venv-train/bin/python) for train and
generate; corpus is standard library.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOCALLM = HERE.parent / "locallm"
sys.path.insert(0, str(HERE))

import spec_experiment as se                                    # noqa: E402
import typed_values
import head_align_corpus                                        # noqa: E402
import loop_filter                                               # noqa: E402
import surface                                                  # noqa: E402

OUT = HERE / "out" / "loop-locallm"
CLEAN = "verified / refuted"
# The boundary an answer ends at: the document terminator, a blank line. No corpus
# document and no committed task holds a blank line inside it (measured 2026-09-29:
# 0 of 531 documents, 0 of 43 task files), so the first blank line after the body
# starts is exactly where the document ends. Until 2026-09-29 the rule required the
# NEXT head after the blank line (`(?=Problem: |Signature: |t \d)`), which a model
# trained on random windows emits between documents (2026-09-19, when a Signature:
# corpus left two programs in one reply and 216 of 232 answers unparseable). A model
# fine-tuned with --doc-batches (r12, section C) is trained on `document + DOC_END`
# and nothing after it (data.DocumentBatches, DOC_END = "\n\n"), so it writes the
# program, the blank line, and then drifts into its pretraining text: r12 seed 1
# ran 832 of 832 replies to the 1,200-token budget, every one unparseable, with a
# complete program before the first blank line. The terminator the training rows
# end with is the stop, as a stop string or eos is in Hugging Face generation
# (huggingface.co/docs/transformers/main/en/generation_strategies). For a reply
# that goes on to the next head the cut is the same byte as before. One constant,
# because the stop rule in locallm/model.py has to stop at exactly the boundary
# this file cuts at.
REPLY_BOUNDARY = re.compile(r"\n\s*\n")


def reply_cut(head: str, text: str) -> int | None:
    """Where the extraction ends the reply: the start of the first boundary
    match in the body, as an index into ``text``, or None while no boundary
    has appeared. Generation can stop there because the pattern has no end
    anchor and a literal lookahead, so a match in a prefix is the match in the
    full text (locallm/test_r12_decode.py proves the cut byte-identical)."""
    body_start = len(head) if text.startswith(head) else 0
    match = REPLY_BOUNDARY.search(text, body_start)
    return match.start() if match else None


def reply_stop(head: str):
    """The text-level stop that locallm.checkpoint.sample and sample_batch take."""
    return lambda text: reply_cut(head, text)


def per_problem_seed(seed: int, task_id: int) -> int:
    """torch.manual_seed input from (seed, task_id): the sha256 scheme of
    t/loop_generate.py derive_seed, so a resume or another sharding draws the
    same sample for a problem instead of one that depends on what the process
    answered before it."""
    return int(hashlib.sha256(f"{seed}:{task_id}".encode("utf-8")).hexdigest()[:16], 16) % (2 ** 31 - 1)
AGREEMENT = HERE / "AGREEMENT.md"
COMMITTED_DIR = HERE / "tasks"
LIFTED_DIR = HERE / "out" / "lifted-tasks"
LIFTED_TABLE = HERE / "COVERAGE-lifted-785.md"
# What a resumed raw record must agree with this invocation on: the decoding
# options below, plus the model, its checkpoint hash, the pool and the prompt.
RESUME_OPTIONS = ("temperature", "top_k", "max_new_tokens", "seed", "tokenizer")


def signature(entry: dict) -> str:
    kinds = ", ".join(a[0] for a in entry["points"][0]["args"])
    return f"{entry['fn']}({kinds}) -> {entry['points'][0]['expected'][0]}"


def discriminative(points: list, n: int) -> list:
    """The examples that rule out the most obvious wrong functions, not the first ones.

    TiCoder (arXiv:2208.05950) selects the test that best *separates* candidate
    implementations, because an example every candidate agrees on teaches
    nothing; it reports about 46% relative pass@1 improvement within five
    interactions. We have the ground-truth examples already, so the interaction
    is free: rank a problem's own assertions by how many degenerate hypotheses
    each one refutes, and show those.

    The degenerate set is drawn from the failures actually measured here on
    2026-09-20, where a model asked whether a number is a sum of non-zero powers
    of two specified `r == x + 1`. An example whose answer happens to equal
    `x + 1` cannot rule that out; one whose answer does not, rules it out at a
    glance.

    Ties keep the problem's own order, so the choice is deterministic.
    """
    def refuted(point) -> int:
        try:
            args = [v for _k, v in point["args"]]
            out = point["expected"][1]
        except (KeyError, IndexError, TypeError):
            return 0
        first = args[0] if args else None
        guesses = [first, 0, False, True, []]
        if isinstance(first, bool):
            guesses.append(not first)
        elif isinstance(first, int):
            guesses += [first + 1, first - 1, -first, first * 2]
        elif isinstance(first, (list, tuple)):
            guesses += [len(first), list(first), list(reversed(list(first)))]
        return sum(1 for g in guesses if g != out)

    ranked = sorted(enumerate(points), key=lambda pair: (-refuted(pair[1]), pair[0]))
    return [point for _index, point in ranked[:n]]


def examples(entry: dict, n: int = 2) -> str:
    """The problem's own assertions, in the head, as `fn(args) == value` lines.

    The measured reason this exists: the signature line took signature failures
    from 40.8 percent to 12.1 and turned 2 clean answers into 3 (round 8,
    2026-09-19), because it pinned the types the model had been inventing. The
    population that remains is proven-but-wrong: 59 to 204 answers a round where
    all seven verifiers agree the program meets the specification the model
    wrote and the problem's tests still fail. An example pins the semantics the
    way the signature pinned the types.

    Anything a model is given here, every model must be given: a held-out
    comparison run with examples has to regrade its baselines with examples.
    """
    lines = []
    for point in discriminative(entry.get("points", []), n):
        try:
            args = ", ".join(typed_values.literal_text(value) for _kind, value in point["args"])
            lines.append(f"Example: {entry['fn']}({args}) == {typed_values.literal_text(point['expected'][1])}\n")
        except (KeyError, IndexError, TypeError, ValueError):
            continue          # a point this shape cannot be printed is simply not shown
    return "".join(lines)


def problem_head(entry: dict, with_examples: bool = False) -> str:
    text = " ".join(entry["rec"]["text"].split())
    head = f"Problem: {text}\nSignature: {signature(entry)}\n"
    return head + examples(entry) if with_examples else head


def spec_document(head: str, program: str) -> str:
    """The second document `corpus --spec-docs` writes for a positive: the same
    head, the `Spec:` line, and the task's declaration with its requires and
    ensures clauses, nothing after them.

    Why a separate document: the bottleneck named in
    internal/RESEARCH-NEXT-2026-09-20.md is the step from the English to the
    `ensures`, a couple of lines buried in a body the model also has to write.
    Distilling Step-by-Step (https://ar5iv.labs.arxiv.org/html/2305.02301,
    Table 2, a 220M T5 on ANLI) trains the extra target as its own task, 49.58,
    and measures it folded into the answer's sequence at 43.50, under the plain
    finetune's 43.58; so the specification is its own document, selected by the
    `Spec:` line, never a prefix inside the program document. Where this differs
    from the paper: its selector is a prefix on the input; ours follows an
    identical head, so at generation nothing in the prompt selects the program,
    and a reply that opens with `Spec:` is stripped by loop_filter.strip_head
    and its bodiless declaration then fails to parse (not well-formed, never a
    false program). t/test_spec_documents.py states both outcomes.

    What the document carries is everything surface.print_task writes before
    the body's brace: the format line, a gate, the declaration, requires,
    ensures, a decreases clause and any spec fun the ensures refers to. The
    body is emptied on a copy of the parsed task and the empty braces the
    printer then writes are removed, so no brace appears at all. A positive
    that does not parse raises surface.SurfaceError; the caller names it.
    """
    task = surface.parse(program)
    task["body"] = []
    printed = surface.print_task(task)
    empty = "{\n}\n"
    if not printed.endswith(empty):
        raise surface.SurfaceError(f"print_task did not end an emptied body with {empty!r}")
    return head + loop_filter.SPEC_LINE + printed[:-len(empty)]


def held_out(split_path: str) -> set[int]:
    """The ids no corpus may contain, read from the split that defines them.

    Issue #30: the builder applied no split filter at all. `--sft` trusted its
    input file and `--lifted` added MBPP-DFY-derived tasks with no check, and
    MBPP-DFY is derived from the same MBPP the held-out split is drawn from, so
    nothing but luck kept an evaluation problem out of training. Measured
    2026-09-20, luck held: four current corpora and both historical ones contain
    0 of 232 held-out ids. `t/preflight.py` checks this after the fact; this
    stops it at the point the corpus is built, which is the only place it can be
    stopped before a model has already seen the problem.

    """
    if not split_path:
        raise SystemExit("corpus construction requires --split; no unscoped training corpus is permitted")
    try:
        return {int(i) for i in json.loads(Path(split_path).read_text(encoding="utf-8"))["eval_ids"]}
    except (OSError, KeyError, ValueError) as e:
        raise SystemExit(f"cannot read held-out ids from {split_path}: {e}")


def mbpp_id(name: str) -> int | None:
    """The MBPP number a task name stands for, or None."""
    task_id = loop_filter.problem_id(name)
    return task_id if task_id is not None and task_id < se.HUMANEVAL_BASE else None


def table_rows(table: Path) -> dict[str, list[str]]:
    """Every task row of a seven-kernel table: name -> its seven cells."""
    rows = {}
    for line in table.read_text(encoding="utf-8").splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) == 8 and cells[0] != "task" and not set(cells[0]) <= set("-: "):
            rows[cells[0]] = cells[1:]
    return rows


def table_kernels(table: Path) -> list[str]:
    """The seven kernel names, in the table's own column order, read from its
    `| task | dafny | ... |` header. Needed to name a row's missing kernels
    in the graded-trust sidecar (RowTrust.gaps below) -- table_rows() above
    keeps only the cell values, not which column each one came from."""
    for line in table.read_text(encoding="utf-8").splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) == 8 and cells[0] == "task":
            return cells[1:]
    raise SystemExit(f"{table}: no `| task | ... |` header row")


# A cell reads "<real outcome> / <twin outcome>" (t/run_par.py format_table),
# optionally with a trailing " (FLAKED)" when flake_check found disagreement
# across repeated runs -- stripped before reading the cell, so a flaked CLEAN
# cell still fails the equality check above but is not mistaken for a kernel
# that actively contradicts the program below.
_FLAKED = " (FLAKED)"
# real-VERIFIED, twin-VERIFIED cells are never printed as "verified / verified":
# t/harness.py's decorative_kind names the failure instead ("decorative": the
# specification cannot tell the program from its deliberately broken twin;
# "unsound": the twin's own measured witness says a sound kernel must refute
# it, and this one did not), so the twin side reads one of these two words.
_DECORATIVE_TWIN = {"decorative", "unsound"}


def _cell_parts(cell: str) -> tuple[str, str]:
    text = cell[:-len(_FLAKED)] if cell.endswith(_FLAKED) else cell
    real, _, twin = text.partition(" / ")
    return real, twin


def contradicts_program(cell: str) -> bool:
    """True when this cell is not just short of evidence but actively against
    the program, and so must exclude its row at *every* --min-kernels, not
    only reduce the clean-kernel count:

    - the real side reads `refuted`: this kernel found a concrete witness
      where the program itself violates its own specification, not its twin;
    - the cell is a decorative twin (`verified / decorative` or `verified /
      unsound`): the kernel accepted the real program but could not tell it
      apart from the version deliberately built to be wrong, so its
      "verified" is not evidence the program is right.

    Every other non-clean cell -- `timeout`, `abstain` (a lowering that
    raised NotImplementedError, t/run_par.py), `unproved`, a malformed
    lowering, `no-twin`, a lowering that raised, one over the size cap, or a
    real VERIFIED whose twin merely timed out/is unproved/malformed -- is
    withheld evidence, not contrary evidence: the kernel did not get to a
    verdict, or got to one that says nothing about whether the twin was
    distinguished. Those only lower the clean-kernel count computed below."""
    real, twin = _cell_parts(cell)
    return real == "refuted" or (real == "verified" and twin in _DECORATIVE_TWIN)


class RowTrust:
    """One task row's graded-trust record: how many of its seven kernel cells
    read CLEAN, whether that clears --min-kernels with no cell contradicting
    the program (admitted), and the cells that are not CLEAN, by kernel name,
    for the sidecar (name -> cell text; empty when clean in all seven)."""
    __slots__ = ("admitted", "clean", "gaps")

    def __init__(self, admitted: bool, clean: int, gaps: dict[str, str]):
        self.admitted = admitted
        self.clean = clean
        self.gaps = gaps


def graded_rows(table: Path, min_kernels: int = 7) -> dict[str, RowTrust]:
    """Every task row of `table`, graded for admission at `min_kernels`.

    Admitted iff at least `min_kernels` of the seven cells read CLEAN
    (`verified / refuted`) AND no cell contradicts the program
    (contradicts_program) -- a row 6 of 7 clean with the seventh a timeout is
    admitted at --min-kernels 6; a row 6 of 7 clean with the seventh a
    decorative twin or a refutation is admitted at no --min-kernels, because
    that cell does not just fall short of evidence, it stands against the
    program. --min-kernels 7 (the default) reproduces the original
    all-or-nothing clean_rows exactly: with only seven cells, requiring 7
    clean already forces every cell to be CLEAN, so no row can be vetoed."""
    kernels = table_kernels(table)
    graded = {}
    for name, cells in table_rows(table).items():
        clean = sum(1 for c in cells if c == CLEAN)
        vetoed = any(contradicts_program(c) for c in cells)
        gaps = {k: c for k, c in zip(kernels, cells) if c != CLEAN}
        graded[name] = RowTrust(admitted=(not vetoed and clean >= min_kernels), clean=clean, gaps=gaps)
    return graded


def clean_rows(table: Path, min_kernels: int = 7) -> set[str]:
    """The task names `graded_rows` admits at `min_kernels`. Kept under its
    original name and default so every caller that has not been given a
    reason to admit a gap (heads_from_sources.py, t/preflight.py) is
    unchanged."""
    return {name for name, g in graded_rows(table, min_kernels).items() if g.admitted}


def committed_task_names(directory: Path | None = None) -> list[str]:
    """The name each committed task declares, read the way the builder reads it.

    A file that does not parse is a refusal by name, not a task that silently
    contributes nothing.
    """
    names = []
    for f in sorted((COMMITTED_DIR if directory is None else directory).glob("*.t")):
        try:
            names.append(surface.parse_file(str(f))["name"])
        except Exception as e:                                   # noqa: BLE001 -- name the file, whatever broke
            raise SystemExit(f"cannot read committed task {f.name}: {e}")
    return names


def agreement_gap(table: Path | None = None, directory: Path | None = None) -> tuple[dict[str, list[str]], list[str]]:
    """The table's task rows, and the committed tasks that have no row.

    A derived table has to cover every row of its source before anything reads
    it (Deequ's hasSize/isComplete, github.com/awslabs/deequ). On 2026-09-20 a
    one-task run_par.py sweep overwrote t/AGREEMENT.md, and the corpus builder
    then kept 1 of 35 committed tasks without a word.
    """
    table = AGREEMENT if table is None else table
    rows = table_rows(table) if table.exists() else {}
    missing = [name for name in committed_task_names(directory) if name not in rows]
    return rows, missing


# The corpus builder drops unsafe documents; preflight and continuation use the
# same validator to refuse unsafe files. Keep the old local name for callers.
Gate = loop_filter.TrainingDataGate


def cmd_corpus(a) -> int:
    pool = se.pool(a.pool)
    docs, n_sft, n_spec, n_lift, n_committed = [], 0, 0, 0, 0
    spec_docs = getattr(a, "spec_docs", False)
    min_kernels = getattr(a, "min_kernels", 7)
    # graded-trust admission (AMBITION.md "t grows as dawnr does"): every
    # lifted or committed document that reaches the corpus gets a trust
    # record here, by task name -- RowTrust.clean and .gaps, straight from
    # graded_rows() below -- written beside the corpus as <out>.trust.jsonl
    # so training can use the gap rather than the sidecar being decorative.
    trust: dict[str, RowTrust] = {}
    trust_counts: list[tuple[str, int, int]] = []   # (set label, admitted, gapped)
    evil = held_out(a.split)      # ids that must not appear anywhere below
    # the dev split that picks the stopping step (t/r12-dev-ids.json) is
    # refused the same way, or the step would be chosen on trained-on problems
    dev = loop_filter.r12_dev_ids(split_path=a.split)
    gate = Gate(evil | dev)
    if a.base:
        # an existing corpus (e.g. t/runs/2026-09-16/loop-data/corpus.txt, which
        # already holds the lifted and committed tasks) under the new answers
        text = Path(a.base).read_text(encoding="utf-8")
        # Signature: belongs here for the same reason it belongs in the answer
        # splitter below: a corpus whose documents start with a head must be
        # split at every head this project writes, or two documents become one.
        for d in REPLY_BOUNDARY.split(text):
            if not d.strip():
                continue
            # the base corpus was built by an older run that may not have filtered
            if gate.admit(d, loop_filter.task_names(d)):
                docs.append(d.strip() + "\n")
    # An SFT row that reaches no document is an incomplete input, named rather
    # than dropped: under --pool v5, 27 of 87 sft-r6 rows used to vanish with
    # exit 0 (review of 2026-09-21). Deequ's isComplete, github.com/awslabs/deequ.
    unusable = []
    for sft in a.sft:
        for number, line in enumerate(Path(sft).read_text(encoding="utf-8").splitlines(), 1):
            try:
                r = json.loads(line)
                task_id = int(r["task_id"])
                chosen = r["chosen"]
            except (KeyError, TypeError, ValueError, json.JSONDecodeError) as e:
                raise SystemExit(f"{sft}:{number}: not an SFT row with an integer task_id and a chosen answer: {e}")
            m = re.search(r"```t\n(.*?)```", chosen, re.S)
            entry = pool.get(task_id) or pool.get(str(task_id))
            body = m.group(1) if m else ""
            if not gate.admit(body, [r.get("task")] + loop_filter.task_names(body), {task_id}):
                continue
            if m is None:
                unusable.append(f"{Path(sft).name}:{number} task_id={task_id} has no fenced t block")
            elif entry is None:
                unusable.append(f"{Path(sft).name}:{number} task_id={task_id} is not in pool {a.pool}")
            else:
                head = problem_head(entry, a.examples)
                docs.append(head + m.group(1).strip() + "\n")
                n_sft += 1
                if spec_docs:
                    # the same head, then the specification alone: a second
                    # document for this positive (see spec_document). It is
                    # built from the answer the gate above just admitted, so
                    # it names nothing the program document does not; the
                    # whole-corpus check below reads it again anyway.
                    try:
                        docs.append(spec_document(head, m.group(1)))
                    except surface.SurfaceError as e:
                        unusable.append(f"{Path(sft).name}:{number} task_id={task_id} does not parse, so there "
                                        f"is no specification to write for it: {e}")
                    else:
                        n_spec += 1
    if unusable:
        raise SystemExit(f"{len(unusable)} SFT row(s) reach no document; the corpus would not equal its "
                         f"inputs: {unusable[:5]}" + (" ..." if len(unusable) > 5 else ""))
    # English heads from sources that exist (t/heads_from_sources.py), for the
    # lifted and committed documents that have only a signature. Humpback
    # (https://ar5iv.labs.arxiv.org/html/2308.06259, receipt d493bc19d38e):
    # curated instruction-output pairs keep improving with quantity, uncurated
    # ones do not; the curation is the extractor's, recorded in each row.
    heads_paths = heads_paths_of(a)
    heads: dict[str, dict] = {}
    for path in heads_paths:
        for name, row in load_heads(path).items():
            if name in heads:
                raise SystemExit(f"--heads {path} gives {name} a head that an earlier --heads file already gave; "
                                 f"one document takes one head")
            heads[name] = row
    if heads and not a.lifted:
        raise SystemExit("--heads prefixes lifted and committed documents and --lifted was not given; "
                         "there is no document to prefix")
    headed: dict[str, str] = {}      # name -> source, every head that reached a document
    lifted_counts: list[tuple[str, int]] = []
    if a.lifted:
        for directory, table in lifted_sets_of(a):
            graded = graded_rows(table, min_kernels)
            keep = {name for name, g in graded.items() if g.admitted}
            lifted = sorted(directory.glob("*.json"))
            if not lifted:
                raise SystemExit(f"--lifted asked for the lifted tasks and {directory} holds none; a corpus "
                                 f"with 0 lifted documents is not the corpus this flag names")
            before, gapped = n_lift, 0
            for f in lifted:
                task = json.loads(f.read_text(encoding="utf-8"))
                if task.get("name") in keep:
                    doc = surface.print_task(task).strip() + "\n"
                    row = heads.get(task.get("name"))
                    if row is not None:
                        doc = sourced_head(task, row, a.examples) + doc
                    if gate.admit(doc, [task.get("name")]):
                        docs.append(doc)
                        n_lift += 1
                        trust[task["name"]] = graded[task["name"]]
                        if graded[task["name"]].clean < 7:
                            gapped += 1
                        if row is not None:
                            headed[task["name"]] = row["source"]
            lifted_counts.append((f"{directory.name} ({table.name})", n_lift - before))
            trust_counts.append((f"{directory.name} ({table.name})", n_lift - before, gapped))
        rows, missing = agreement_gap(AGREEMENT, COMMITTED_DIR)
        if missing:
            raise SystemExit(f"{AGREEMENT.name} has rows for {len(rows)} task(s) and {COMMITTED_DIR.name}/ holds "
                             f"{len(rows) + len(missing)}; no row for {missing[:5]}"
                             + (" ..." if len(missing) > 5 else "")
                             + ". Regrade the committed tasks (bash t/grade_lab.sh matrix) and copy "
                             "t/out/AGREEMENT-lab.md over the table before building a corpus from it")
        graded = graded_rows(AGREEMENT, min_kernels)
        keep = {name for name, g in graded.items() if g.admitted}
        gapped = 0
        for f in sorted(COMMITTED_DIR.glob("*.t")):
            task = surface.parse_file(str(f))
            if task.get("name") in keep:
                doc = surface.print_task(task).strip() + "\n"
                row = heads.get(task.get("name"))
                if row is not None:
                    doc = sourced_head(task, row, a.examples) + doc
                if gate.admit(doc, [task.get("name")]):
                    docs.append(doc)
                    n_committed += 1
                    trust[task["name"]] = graded[task["name"]]
                    if graded[task["name"]].clean < 7:
                        gapped += 1
                    if row is not None:
                        headed[task["name"]] = row["source"]
        if n_committed:
            trust_counts.append((f"{COMMITTED_DIR.name} ({AGREEMENT.name})", n_committed, gapped))
    if heads:
        # A head that reaches no document is an input the corpus does not
        # equal: the name is not a clean row, or the gates refused it (a
        # held-out, dev or same-task id), and either is said, never skipped.
        unmatched = sorted(set(heads) - set(headed))
        if unmatched:
            raise SystemExit(f"{len(unmatched)} head(s) in {', '.join(map(str, heads_paths))} match no lifted "
                             f"or committed document "
                             f"(not a clean row, or refused by the gates): {unmatched[:5]}"
                             + (" ..." if len(unmatched) > 5 else ""))
    if spec_docs and n_spec == 0:
        # the flag names a corpus with a specification beside every positive;
        # lifted and committed tasks have no English head and get none, so a
        # build with no positives has nothing to write and says so
        raise SystemExit(f"--spec-docs asked for a specification document beside every positive and the "
                         f"inputs hold no positive ({n_sft} problem answers, 0 spec documents); a corpus "
                         f"without them is not the corpus this flag names")
    seen, unique = set(), []
    for d in docs:               # the base corpus may already hold the same answers
        if d not in seen:
            seen.add(d)
            unique.append(d)
    docs = unique
    # Every document the corpus is about to write must parse with the current
    # surface, or chat_data.build() silently drops it later and t_tool rejects
    # any model answer shaped like it (found 2026-09-27: `diff` reserved as a
    # keyword by the finite-sets feature broke 4 corpus documents and 5 lifted
    # tasks that used it as a variable or return name, and this builder wrote
    # them anyway -- SPEC.md "Finite sets (v1)"). Refused by name, with the
    # parse error, never a silent skip: a corpus this builder cannot itself
    # read back is not the corpus it claims to write.
    unparseable = []
    for d in docs:
        if loop_filter.is_spec_document(d):
            continue           # by design: a declaration with no body, surface.parse refuses it
        try:
            surface.parse(loop_filter.strip_head(d))
        except surface.SurfaceError as e:
            name = next((ln.split()[1].split("(")[0] for ln in d.split("\n")
                        if ln.startswith("task ")), "?")
            unparseable.append(f"{name}: {e}")
    if unparseable:
        raise SystemExit(f"{len(unparseable)} document(s) do not parse with the current surface; a corpus "
                         f"the builder cannot read back is not the corpus it claims to write: "
                         + "; ".join(unparseable))
    spec_in_corpus = sum(loop_filter.is_spec_document(d) for d in docs)
    corpus_text = "\n\n".join(docs)
    final = loop_filter.validate_training_data(corpus_text, evil)
    if not final.ok:
        detail = (loop_filter.held_out_detail(final.held_out) if final.held_out
                  else loop_filter.same_task_detail(final))
        raise SystemExit(f"refusing to write an unsafe training corpus: {detail}")
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(corpus_text + "\n", encoding="utf-8")
    # The trust sidecar: never inside the training document (a model must not
    # learn to emit a kernel name and a cell value as part of an answer), one
    # line per admitted lifted/committed document that is actually IN the
    # corpus (the dedupe above may have folded a repeat away). Written next to
    # the corpus so a reader who has the corpus also has its evidence.
    kept_names = {n for d in docs for n in loop_filter.task_names(d)} if trust else set()
    trust_path = out.with_name(out.name + ".trust.jsonl")
    if trust:
        lines = []
        for name in sorted(trust):
            if name not in kept_names:
                continue
            g = trust[name]
            lines.append(json.dumps({"document": name, "clean_kernels": g.clean, "missing": g.gaps},
                                    sort_keys=True))
        trust_path.write_text("".join(line + "\n" for line in lines), encoding="utf-8")
    elif trust_path.exists():
        trust_path.unlink()
    print(f"corpus {out}: {len(docs)} documents (base {a.base or 'none'}, {n_sft} problem answers, "
          f"{n_spec} spec documents, {n_lift} lifted, {n_committed} committed), {out.stat().st_size} bytes")
    if spec_docs or spec_in_corpus:
        # two positives for one problem can share a specification; the fold
        # above keeps one copy, and the count in the corpus is the honest one
        print(f"spec documents: {n_spec} written for {n_sft} positives, {spec_in_corpus} in the corpus"
              + (f" ({n_spec - spec_in_corpus} duplicate(s) folded)" if n_spec > spec_in_corpus else ""))
    if evil:
        print(f"held-out filter: {len(evil)} ids from {a.split}, {len(gate.held)} document(s) excluded"
              + (f": {', '.join(gate.held)}" if gate.held else ""))
    if dev:
        print(f"dev-split filter: {len(dev)} ids from t/r12-dev-ids.json refused as training data (counted above)")
    print(f"decontamination filter: {len(gate.decontaminated)} document(s) excluded"
          + (f": {', '.join(gate.decontaminated)}" if gate.decontaminated else ""))
    if len(lifted_counts) > 1:
        print("lifted, per set: " + ", ".join(f"{n} from {label}" for label, n in lifted_counts))
    if trust:
        n_gapped = sum(1 for g in trust.values() if g.clean < 7)
        print(f"graded-trust ({trust_path.name}): {len(trust)} document(s) recorded, {n_gapped} admitted "
              f"with a gap (< 7 clean kernels, --min-kernels {min_kernels})")
        if len(trust_counts) > 1:
            print("graded-trust, per set: " + ", ".join(
                f"{n} ({g} gapped) from {label}" for label, n, g in trust_counts))
    if heads:
        by_source = sorted(collections.Counter(headed.values()).items())
        print(f"heads: {len(headed)} document(s) prefixed from {', '.join(map(str, heads_paths))} ("
              + ", ".join(f"{source} {n}" for source, n in by_source) + ")")
    return 0


def heads_paths_of(a) -> list[Path]:
    """Every --heads file. The flag repeats (one heads file per lift); a single string,
    as a Namespace built by a caller or an older test gives it, is one file."""
    raw = getattr(a, "heads", "") or []
    raw = raw if isinstance(raw, list) else [raw]
    return [Path(p) for p in raw if p]


def lifted_sets_of(a) -> list[tuple[Path, Path]]:
    """The lifted sets --lifted reads: the 785-program lift of the MBPP-DFY and
    DafnyBench sources (LIFTED_DIR with its coverage table LIFTED_TABLE), then every
    --lifted-set DIR=TABLE in the order given (2026-09-26: the vericoding-benchmark
    and HumanEval-Dafny lift). A set's table decides which of its tasks are clean in
    all seven, exactly as LIFTED_TABLE does for the first. The option repeats
    (argparse action='append', docs.python.org/3/library/argparse.html); a value
    that is not DIR=TABLE, or names a missing directory or table, is refused."""
    sets = [(LIFTED_DIR, LIFTED_TABLE)]
    for spec in getattr(a, "lifted_set", None) or []:
        directory, sep, table = str(spec).partition("=")
        if not sep or not directory or not table:
            raise SystemExit(f"--lifted-set {spec!r}: expected DIR=TABLE, a lifted-tasks directory and the "
                             f"run_par table that graded it")
        d, t = Path(directory), Path(table)
        if not d.is_dir():
            raise SystemExit(f"--lifted-set {spec!r}: no directory {d}")
        if not t.is_file():
            raise SystemExit(f"--lifted-set {spec!r}: no table {t}; grade the set first (t/r12_data_queue.sh)")
        sets.append((d, t))
    return sets


def load_heads(path: Path) -> dict[str, dict]:
    """heads.jsonl (t/heads_from_sources.py) as name -> row; a malformed row or
    a name written twice is refused by line number, not skipped."""
    heads: dict[str, dict] = {}
    try:
        lines = path.read_text(encoding="utf-8").splitlines()
    except OSError as e:
        raise SystemExit(f"cannot read --heads {path}: {e}")
    for number, line in enumerate(lines, 1):
        if not line.strip():
            continue
        try:
            row = json.loads(line)
            name, problem, examples = row["name"], row["problem"], row["examples"]
            source, curation = row["source"], row["curation"]
        except (KeyError, TypeError, ValueError, json.JSONDecodeError) as e:
            raise SystemExit(f"{path}:{number}: not a head row with name, problem, examples, source and curation: {e}")
        if not (isinstance(name, str) and name and isinstance(problem, str) and problem.strip()
                and isinstance(examples, list) and all(isinstance(x, str) for x in examples)
                and isinstance(source, str) and source and isinstance(curation, str) and curation):
            raise SystemExit(f"{path}:{number}: head row for {name!r} has the wrong shape")
        if name in heads:
            raise SystemExit(f"{path}:{number}: a second head for {name}")
        heads[name] = row
    if not heads:
        raise SystemExit(f"--heads {path} holds no head; an empty file is not the input this flag names")
    return heads


def sourced_head(task: dict, row: dict, with_examples: bool) -> str:
    """The head a sourced English line gives a lifted or committed document,
    built the way problem_head builds one for a model's answer: Problem: the
    English as written, Signature: from the task's own declaration
    (head_align_corpus.head_for, which derives it from the parameter and return
    types), and Example: lines when the corpus carries examples at all; only
    the MBPP-sourced rows have any, since only those have test points."""
    head = f"Problem: {' '.join(row['problem'].split())}\n" + head_align_corpus.head_for(task)
    if with_examples:
        head += "".join(f"Example: {' '.join(example.split())}\n" for example in row["examples"])
    return head


def cmd_train(a) -> int:
    if a.width % a.heads:
        # locallm/model.py asserts this several frames down, where the message is the word AssertionError and
        # nothing else; a width of 512 with the default 6 heads spent a step of t lab saying that (2026-09-18)
        ok = [h for h in (2, 4, 8, 16) if a.width % h == 0]
        raise SystemExit(f"a width of {a.width} does not divide into {a.heads} heads; "
                         f"pass --heads {max(ok) if ok else 1} or another divisor of {a.width}")
    cmd = [sys.executable, "train.py", "--data", str(Path(a.corpus).resolve()), "--out", str(Path(a.model).resolve()),
           "--steps", str(a.steps), "--block-size", str(a.block), "--n-layer", str(a.layers),
           "--n-head", str(a.heads), "--n-embd", str(a.width), "--batch-size", str(a.batch), "--seed", str(a.seed),
           "--architecture", a.architecture, "--tokenizer", a.tokenizer, "--vocab-size", str(a.vocab_size)]
    if a.gradient_checkpointing:
        cmd.append("--gradient-checkpointing")
    env = dict(os.environ, LOCALLM_RUN_LOG=str(Path(a.model).resolve() / "runs.jsonl"))
    r = subprocess.run(cmd, cwd=LOCALLM, env=env)
    return r.returncode


def file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def resume_conflicts(record: dict, expected: dict) -> list[str]:
    """Everything an existing raw record disagrees with this invocation on, as `field: recorded -> now`.

    A tag holds one decoding configuration and one model, or its numbers mean
    nothing (blocker A6: a dropped flag sampled the headline arm at 0.5 while
    its neighbours decoded greedily). Recorded parameters are compared with the
    current invocation before an output is reused, as Snakemake's
    --list-params-changes does
    (snakemake.readthedocs.io/en/stable/project_info/faq.html); we refuse
    instead of rerunning, since mixing is the defect. A record without a
    checkpoint hash predates the hash and is a difference: two checkpoints
    trained in place at one path are two models with one name.
    """
    out = []
    options = record.get("options") if isinstance(record.get("options"), dict) else {}
    for key in RESUME_OPTIONS:
        if options.get(key) != expected["options"][key]:
            out.append(f"options.{key}: {options.get(key)!r} -> {expected['options'][key]!r}")
    for key in ("model", "checkpoint_sha256", "pool_version"):
        if record.get(key) != expected[key]:
            if key == "model" and _same_model_path(record.get(key), expected[key]):
                continue
            out.append(f"{key}: {record.get(key)!r} -> {expected[key]!r}")
    messages = record.get("messages") or [{}]
    prompt = messages[0].get("content") if isinstance(messages[0], dict) else None
    if prompt != expected["prompt"]:
        out.append("prompt: the recorded head differs from the one this invocation builds "
                   "(a different --examples, pool or problem text)")
    return out


def _same_model_path(recorded, now) -> bool:
    """`locallm:<path>` strings naming one directory by two spellings."""
    prefix = "locallm:"
    if not (isinstance(recorded, str) and isinstance(now, str)
            and recorded.startswith(prefix) and now.startswith(prefix)):
        return False
    try:
        return Path(recorded[len(prefix):]).resolve() == Path(now[len(prefix):]).resolve()
    except OSError:
        return False


def cmd_generate(a) -> int:
    import torch
    sys.path.insert(0, str(LOCALLM))
    import checkpoint
    split = json.loads(Path(a.split).read_text(encoding="utf-8"))
    pool_version = split.get("pool", "v1")
    pool = se.pool(pool_version)
    # which problems to answer: the split's held-out ids by default, or the ones named in --ids-file, so the
    # model can answer TRAINING problems and have its own failures graded and fed back (2026-09-17)
    which = "train_ids" if getattr(a, "train", False) else "eval_ids"
    ids = sorted(int(i) for i in split[which])
    if getattr(a, "ids_file", ""):
        ids = sorted(int(x) for x in Path(a.ids_file).read_text().split())
    # Every requested id must be answerable before anything is generated
    # (PCheck, Xu et al. OSDI'16: check a setting where it is read, not where
    # it is used, so the error is not latent). An id the pool lacks used to be
    # skipped with exit 0, and the set then graded as whole (blocker A4).
    entries = {tid: pool.get(tid) or pool.get(str(tid)) for tid in ids}
    missing = [tid for tid, entry in entries.items() if entry is None]
    if missing:
        print(f"generate: {len(missing)} of {len(ids)} requested ids are not in pool {pool_version}: "
              f"{missing[:10]}" + (" ..." if len(missing) > 10 else ""), file=sys.stderr)
        return 1
    d = se.outdir(a.tag)
    model, tok, _ = checkpoint.load_checkpoint(a.model)
    params = sum(p.numel() for p in model.parameters())
    # --model may name a kept weights-only file (ckpt-step-N.pt beside the
    # rolling checkpoint, --keep-every) as well as a run directory
    ckpt = Path(a.model) if Path(a.model).is_file() else Path(a.model) / "ckpt.pt"
    if not ckpt.is_file():
        print(f"generate: {ckpt} is not a file, so the checkpoint cannot be hashed into the records",
              file=sys.stderr)
        return 1
    checkpoint_sha256 = file_sha256(ckpt)
    # "stop" and "seeding" name the two 2026-09-25 changes to how an answer is
    # made, so score_heldout's identical-options rule (A6) never mixes a set
    # made the old way with one made this way
    options = {"temperature": a.temperature, "top_k": a.top_k, "max_new_tokens": a.tokens,
               "tokenizer": type(tok).__name__, "seed": a.seed,
               "stop": "reply-boundary", "seeding": "per-problem"}
    conflicts, resumed = [], []
    for tid in ids:
        path = d / "raw" / f"{tid}.json"
        if not path.exists():
            continue
        try:
            record = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError, json.JSONDecodeError) as e:
            conflicts.append(f"{tid}: raw record unreadable ({e}); a kill mid-write leaves one, delete it by hand")
            continue
        expected = {"model": f"locallm:{a.model}", "checkpoint_sha256": checkpoint_sha256,
                    "pool_version": pool_version, "prompt": problem_head(entries[tid], a.examples),
                    "options": options}
        found = resume_conflicts(record, expected)
        conflicts.extend(f"{tid}: {c}" for c in found)
        if not found:
            resumed.append(tid)
    if conflicts:
        print(f"generate: refusing to resume into {d}: {len(conflicts)} difference(s) between the recorded "
              f"answers and this invocation, so the tag would mix two configurations:", file=sys.stderr)
        for c in conflicts[:20]:
            print(f"  {c}", file=sys.stderr)
        if len(conflicts) > 20:
            print(f"  ... and {len(conflicts) - 20} more", file=sys.stderr)
        return 2
    # Until 2026-09-25 torch was seeded once per process, so a sampled (T > 0)
    # answer depended on which ids the process answered before it, and a resume
    # or another sharding drew differently. Each problem is now seeded from
    # (seed, task_id) as t/loop_generate.py derive_seed does; old sampled sets
    # carry no options["seeding"] and are never mixed with new ones (A6).
    todo = [tid for tid in ids if tid not in resumed]
    for i, tid in enumerate(todo):
        entry = entries[tid]
        path = d / "raw" / f"{tid}.json"
        head = problem_head(entry, a.examples)
        torch.manual_seed(per_problem_seed(a.seed, tid))
        # Generation stops once the reply boundary appears: the same stop-string
        # rule as Hugging Face's StopStringCriteria (github.com/huggingface/
        # transformers/blob/main/src/transformers/generation/stopping_criteria.py),
        # exact here because the stopped tokens are a prefix of the unstopped
        # run's (locallm/test_r12_decode.py). Measured 2026-09-25 on r9: a reply
        # that closes stops after ~130 tokens instead of the 1,200 budget.
        text = checkpoint.sample(model, tok, head, a.tokens, temperature=a.temperature,
                                 top_k=a.top_k, use_cache=a.use_cache, stop=reply_stop(head))
        stopped = reply_cut(head, text) is not None
        body = text[len(head):] if text.startswith(head) else text
        # cut at the next head this project writes; see REPLY_BOUNDARY
        body = REPLY_BOUNDARY.split(body, maxsplit=1)[0]
        # A corpus whose documents START with a head teaches the model to start
        # its answer with one. Measured 2026-09-20: trained on the examples
        # corpus, every one of 24 replies opened with `Example:` lines before
        # `t 1`, and all 24 failed to extract. The splitter above cuts at the
        # next document; this removes a head in front of this one. Third time
        # this family has bitten: the answer splitter, then the copy check's
        # stripper, now the extractor's input.
        body = loop_filter.strip_head(body)
        record = {"task_id": tid, "fn": entry["fn"], "model": f"locallm:{a.model}", "digest": f"{params} params",
                  "checkpoint_sha256": checkpoint_sha256,
                  "pool_version": pool_version, "prompt_version": "locallm-head",
                  "options": dict(options),
                  "messages": [{"role": "user", "content": head}],
                  "reply": "```t\n" + body.strip() + "\n```",
                  "done_reason": "stop" if stopped else "length"}
        # written whole or not at all: a worker killed mid-write used to leave a
        # truncated record, which the resume check now refuses by name
        # (os.replace is atomic on POSIX, docs.python.org/3/library/os.html#os.replace)
        tmp = path.with_name(path.name + ".tmp")
        tmp.write_text(json.dumps(record, indent=1), encoding="utf-8")
        os.replace(tmp, path)
        if (i + 1) % 25 == 0:
            print(f"generate: {i + 1} of {len(todo)}", flush=True)
    unanswered = [tid for tid in ids if not (d / "raw" / f"{tid}.json").exists()]
    if unanswered:
        print(f"generate: {len(unanswered)} of {len(ids)} requested ids have no answer: {unanswered[:10]}",
              file=sys.stderr)
        return 1
    print(f"generate: {len(ids)} problems into {d}: {len(todo)} answered now, {len(resumed)} resumed")
    return 0


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("corpus")
    p.add_argument("--sft", nargs="*", default=[])
    p.add_argument("--pool", default="v3")
    p.add_argument("--lifted", action="store_true", help="add the lifted and committed tasks that read all seven")
    p.add_argument("--base", default="", help="start from this corpus file (documents split at blank lines)")
    p.add_argument("--out", default=str(OUT / "corpus.txt"))
    p.add_argument("--spec-docs", action="store_true",
                   help="beside every problem answer, a second document with the same head, a Spec: line and "
                        "the task's declaration and clauses only, no body (Distilling Step-by-Step, "
                        "arXiv:2305.02301: the extra target as its own task, not folded into the answer)")
    p.add_argument("--examples", action="store_true",
                   help="put the problem's own assertions in the head; every model "
                        "compared against a model trained this way must get them too")
    p.add_argument("--split", type=Path, required=True,
                   help="the evaluation split whose eval_ids are excluded from every source; "
                        "a corpus build without this boundary is refused")
    p.add_argument("--heads", action="append", default=[], metavar="HEADS.jsonl",
                   help="heads.jsonl from t/heads_from_sources.py or t/lift_corpora.py: sourced English for the "
                        "lifted and committed documents, applied through the same gates; repeat for each lift; "
                        "a head that matches no document, or a name headed twice, is an error")
    p.add_argument("--lifted-set", action="append", default=[], metavar="DIR=TABLE",
                   help="with --lifted, another lifted-tasks directory and the run_par table that graded it "
                        "(its clean-in-all-seven rows are kept); repeat for each lift")
    p.add_argument("--min-kernels", dest="min_kernels", type=int, default=7,
                   help="admit a lifted or committed row clean in at least this many of the seven kernels, "
                        "provided none of the rest contradicts the program (loop_locallm.contradicts_program); "
                        "the gap is recorded in <out>.trust.jsonl, never in the training document. Default 7 "
                        "(clean in all seven, the original all-or-nothing gate; nothing admits with a gap unless "
                        "this is lowered)")
    p = sub.add_parser("train")
    p.add_argument("--corpus", default=str(OUT / "corpus.txt"))
    p.add_argument("--model", default=str(OUT / "model"))
    p.add_argument("--steps", type=int, default=3000)
    p.add_argument("--block", type=int, default=512)
    p.add_argument("--layers", type=int, default=6)
    p.add_argument("--heads", type=int, default=6)
    p.add_argument("--width", type=int, default=384)
    p.add_argument("--batch", type=int, default=32)
    p.add_argument("--seed", type=int, default=1337)
    p.add_argument("--architecture", choices=("gpt", "modern"), default="gpt")
    p.add_argument("--tokenizer", choices=("char", "bpe"), default="char")
    p.add_argument("--vocab-size", type=int, default=8192)
    p.add_argument("--gradient-checkpointing", action="store_true")
    p = sub.add_parser("generate")
    p.add_argument("--model", default=str(OUT / "model"))
    p.add_argument("--tag", required=True)
    p.add_argument("--ids-file", default="", help="answer only these task ids, one per line")
    p.add_argument("--train", action="store_true", help="answer the split's training problems, not its held-out ones")
    p.add_argument("--split", default=str(HERE / "out" / "loop" / "split-v3.json"))
    p.add_argument("--tokens", "--chars", dest="tokens", type=int, default=1200,
                   help="maximum new tokens; --chars is the historical character-tokenizer alias")
    # No default on purpose: the headline arm was sampled at a silent 0.5 while
    # its neighbours decoded greedily, and nothing said so (blocker A6). Every
    # recipe names its temperature, or it is refused here at parse time.
    p.add_argument("--temperature", type=float, required=True,
                   help="0 decodes greedily; every other value samples. Required, no default.")
    p.add_argument("--top-k", type=int, default=20)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--examples", action="store_true",
                   help="ask with the problem's own assertions in the prompt")
    p.add_argument("--use-cache", action="store_true",
                   help="cached decoding, off by default. locallm/FINDINGS-kv-cache-2026-09-19.md "
                        "verified it produces identical output and its registered speed prediction "
                        "failed on a different benchmark; it has never been measured on this path, "
                        "so register a prediction before quoting a speedup")
    return ap


def main(argv: list[str] | None = None) -> int:
    a = build_parser().parse_args(argv)
    return {"corpus": cmd_corpus, "train": cmd_train, "generate": cmd_generate}[a.cmd](a)


if __name__ == "__main__":
    raise SystemExit(main())
