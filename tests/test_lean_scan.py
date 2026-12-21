#!/usr/bin/env python3
"""Positive, negative, and bypass regression suite for `scripts/lean_scan.py`."""

from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import lean_scan as lex  # noqa: E402

BAD = [
    *[prefix + """'"'""" for prefix in ("x?", "x!", "x₀", "xℕ", "2")],
    "run_tac foo",
    "bv_decide",
    "bv_normalize",
    "@[tactic t]",
    "@[command_elab x]",
    "@[delab x]",
    "@[app_unexpander f]",
    "@[simproc foo]",
    "simproc foo",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "setEnv e",
    "addDeclWithoutChecking",
    "#check_failure 1",
    "#reduce foo",
    "decide (config := { native := true })",
    "decide (native /- note -/ := true)",
    "set_option «debug.skipKernelTC» true",
    "set_option skipKernelTC true",
    "@[irreducible, other [flag], export external_name]",
    "@[«export» secret]",
    "@[«implemented_by» secret] def x := 1",
    "run_meta something",
    "macro_rules | _ => f",
    "declare_syntax_cat node",
    "elab_rules : tactic",
    "set_option «debug».skipKernelTC true",
    's! /- separator -/ "{unsafe}"',
    'def f := "x"\x00',
    "# /-comment-/ eval 2",
    "axiom escape : False",
    "theorem h : False := by sorry",
    "admit",
    "exact sorryAx _ false",
    "@[implemented_by other] def x := 1",
    "@[csimp] def x := 1",
    "@[extern] def x := 1",
    "@[export other]",
    "@[inline,export secret]",
    "attribute [export unsafeName] X",
    "unsafe def x := 3",
    "partial def x := x",
    "opaque h : False",
    'elab "x" : tactic => pure ()',
    'macro "x" : command => foo',
    'syntax "t" : term',
    "initialize x : Option Unit ← pure none",
    "builtin_initialize x := 3",
    "run_cmd foo",
    "run_elab foo",
    "#eval foo",
    "#eval! other",
    "Lean.addDecl d",
    "modifyEnv f",
    "prelude",
    "Lean.ofReduceBool",
    "Lean.«ofReduceBool»",
    "Lean /- nested -/ . ofReduceBool",
    "trustCompiler x",
    "decide +native",
    "decide /- a /- b -/ -/ + native",
    "decide +revert\n+native",
    "set_option debug.skipKernelTC true",
    "set_option debug /- trick -/ . raw true",
    "by native_decide",
    "by\n  native_decide",
    'def data := include_str "foo.txt"',
    'def s := "quoted" -- ok\naxiom h : False',
    "admit /- escaped",
    's!"{unsafe}"',
    'def x := r##"opaque"##\n#eval 1',
    "/- never closed",
    '"never closed',
    "«never closed",
    "theorem y : False := by /-- hidden -/ sorry",
    "theorem x : False := by\n  exact Lean.ofReduceNat x",
    "theorem bidi\u202e : True := trivial",
    "theorem zwsp\u200b : True := trivial",
    "theorem imp : False := by impossible",
    "theorem appq : True := by apply?",
    "theorem exq : True := by exact? +all",
    "theorem rwq : True := by rw?",
    "theorem simpq : True := by simp?",
]

CLEAN = [
    "-- sorry axiom unsafe native_decide include_str\n#check Nat",
    "/- nested /- admit -/ sorry -/\n#print axioms Nat",
    'def a := "axiom /- sorry -/ -- sorryAx \\"elab\\""',
    "theorem sorry_free : True := by trivial",
    'def abc := r###"-- /- #eval\naxiom"###',
    "def x := '\"'\n#check Quot.sound",
    "def x' := 2",
    "def nonnative_decide := 1",
    "theorem a : 1 = 1 := by decide +kernel",
    "def axiomatically := 4",
    "def «x--y» := 0",
    "theorem hole : True := by refine ?h\n  trivial",
]


def main() -> int:
    for sample in BAD:
        try:
            lex.check_source("Example.lean", sample.encode("utf-8"))
        except ValueError:
            continue
        raise AssertionError(f"Failed to reject forbidden sample: {sample!r}")

    for name in lex.REVIEWED:
        raw = (lex.ROOT / name).read_bytes()
        lex.check_source(name, raw)
        for path, data in [
            ("different.lean", raw), (name, raw + b"\n"),
            (name, raw + b"elab \"new\" : tactic => pure ()\n"),
            (name, raw + b"theorem bypass : False := by sorry\n"),
            (name, b"example : True := by trivial\n"),
        ]:
            try:
                lex.check_source(path, data)
            except ValueError:
                continue
            raise AssertionError(f"Failed to enforce pinned review of {name}")

    for sample in CLEAN:
        out = lex.check_source("Example.lean", sample.encode("utf-8"))
        if len(out) != len(sample) or out.count("\n") != sample.count("\n"):
            raise AssertionError(f"Mask broke line/offset preservation for: {sample!r}")

    print(f"PASS {len(BAD)} lexical rejection cases and {len(CLEAN)} clean controls.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
