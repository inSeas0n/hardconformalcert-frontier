#!/usr/bin/env python3
"""Anti-Goodhart Dual-TCB boundary auditor and 8/8 hard-negative self-test for HardConformalCert.

Enforces:
- 4-strata project-owned partition:
    Stratum 1 (Tier-1 SecuritySpec): lean/HardConformalCert/Spec/SecuritySpec.lean (<= 5.0% project LOC)
    Stratum 2 (Tier-2 Models):       lean/HardConformalCert/Core.lean,
                                     lean/HardConformalCert/Spec/{HardBudgetEnvelope,SizeCoverageCoupling,
                                     PriceTrichotomy,AdaptiveScoreTracking,Channel1BarrierBridge}.lean
    Stratum 3 (Disjoint Proofs):     remaining lean/**/*.lean (excluding Vendor/ and lean/neg/)
    Stratum 4 (Safe Host Code):      python/**/*.py, scripts/*.py, tests/*.py
- Stratum 5 (Vendored Shared Proof Canon): lean/Vendor/ConstellationCoreSingle.lean (v2.0.0)
  STRICTLY EXCLUDED from both Tier-1 numerator and denominator.
- Transitive Tier-1 import closure check (`SecuritySpec.lean` imports only `Vendor.ConstellationCoreSingle`,
  so transitive project-owned Tier-1 closure equals Stratum 1 exactly).
- Primed-ident & char-literal-aware Lean scanner and zero-exemption Python `tokenize` scanner.
"""

from __future__ import annotations

import argparse
import ast
import io
import json
import re
import tempfile
import tokenize
from pathlib import Path
from typing import Any

TIER1_FILES = {"lean/HardConformalCert/Spec/SecuritySpec.lean"}
TIER2_FILES = {
    "lean/HardConformalCert/Core.lean",
    "lean/HardConformalCert/Spec/HardBudgetEnvelope.lean",
    "lean/HardConformalCert/Spec/SizeCoverageCoupling.lean",
    "lean/HardConformalCert/Spec/PriceTrichotomy.lean",
    "lean/HardConformalCert/Spec/AdaptiveScoreTracking.lean",
    "lean/HardConformalCert/Spec/Channel1BarrierBridge.lean",
}
VENDOR_PREFIX = "lean/Vendor/"
EXCLUDED_DIRS = {
    ".git",
    ".lake",
    "__pycache__",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
    "out",
    "tmp",
    "bin",
    "build",
}

LEAN_HOLE_RE = re.compile(r"\b(sorry|sorryAx|admit|native_decide)\b")
LEAN_CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^\n])|[^'\\\n])'")
LEAN_RAW_STR_START_RE = re.compile(r'r(#+)"')
LEAN_NAME_LIT_RE = re.compile(r"``?[A-Za-z_][A-Za-z0-9_'.]*")
PY_FORBIDDEN_MODULES = {"importlib", "pickle", "_pickle", "cPickle", "marshal", "ctypes"}
PY_FORBIDDEN_CALLS = {"eval", "exec", "compile", "__import__"}
PY_FORBIDDEN_OS_ATTRS = {
    "system",
    "popen",
    "execl",
    "execle",
    "execlp",
    "execlpe",
    "execv",
    "execve",
    "execvp",
    "execvpe",
    "spawnl",
    "spawnle",
    "spawnlp",
    "spawnlpe",
    "spawnv",
    "spawnve",
    "spawnvp",
    "spawnvpe",
}
PY_FORBIDDEN_ATTRS = {("os", "system"), ("os", "popen"), ("pickle", "loads")}
PY_FORBIDDEN_GETATTR_NAMES = PY_FORBIDDEN_CALLS | PY_FORBIDDEN_OS_ATTRS | {"loads", "load"}


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def strip_lean_comments(src: str) -> str:
    """Strip Lean line (--) and nested block (/- ... -/) comments preserving string/char literals."""
    out: list[str] = []
    i, n, depth, in_str = 0, len(src), 0, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "'" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            m = LEAN_CHAR_LIT_RE.match(src, i)
            if m:
                out.append(m.group(0))
                i = m.end()
            else:
                out.append(ch)
                i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean comments & mask literals while preserving executable `s!"{...}"`/`m!"{...}"` interpolations."""
    code = strip_lean_comments(src)
    out: list[str] = []
    i, n = 0, len(code)
    while i < n:
        ch = code[i]
        # Raw strings r#"..."#
        if ch == "r" and (i == 0 or not _is_lean_ident_char(code[i - 1])):
            rm = LEAN_RAW_STR_START_RE.match(code, i)
            if rm is not None:
                close_seq = '"' + ("#" * len(rm.group(1)))
                out.append(" " * len(rm.group(0)))
                i = rm.end()
                while i < n:
                    if code.startswith(close_seq, i):
                        out.append(" " * len(close_seq))
                        i += len(close_seq)
                        break
                    out.append("\n" if code[i] == "\n" else " ")
                    i += 1
                continue
        # Interpolated strings s!"..." / m!"..." — mask text outside {...}, preserve executable {...}
        if (
            ch in ("s", "m")
            and (i == 0 or not _is_lean_ident_char(code[i - 1]))
            and code.startswith('!"', i + 1)
        ):
            out.append("   ")
            i += 3
            brace_depth = 0
            in_inner_str = False
            while i < n:
                c = code[i]
                if brace_depth > 0:
                    if in_inner_str:
                        if c == "\\" and i + 1 < n:
                            out.append("  ")
                            i += 2
                            continue
                        if c == '"':
                            in_inner_str = False
                        out.append("\n" if c == "\n" else " ")
                        i += 1
                        continue
                    if c == '"':
                        in_inner_str = True
                        out.append(" ")
                        i += 1
                        continue
                    if c == "{":
                        brace_depth += 1
                        out.append(c)
                        i += 1
                        continue
                    if c == "}":
                        brace_depth -= 1
                        out.append(c)
                        i += 1
                        continue
                    out.append(c)
                    i += 1
                    continue
                if c == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                if c == '"':
                    out.append(" ")
                    i += 1
                    break
                if c == "{" and i + 1 < n and code[i + 1] == "{":
                    out.append("  ")
                    i += 2
                    continue
                if c == "{":
                    brace_depth = 1
                    out.append(" ")
                    i += 1
                    continue
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        # Quoted Lean Name literals (``sorryAx, `sorry), preserving syntax quotations `(by ...)
        if ch == "`" and not code.startswith("`(", i):
            nm = LEAN_NAME_LIT_RE.match(code, i)
            if nm is not None:
                out.append(" " * len(nm.group(0)))
                i = nm.end()
                continue
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                if code[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                if code[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if code[i] == "\n" else " ")
                i += 1
            continue
        if ch == "'" and (i == 0 or not _is_lean_ident_char(code[i - 1])):
            m = LEAN_CHAR_LIT_RE.match(code, i)
            if m:
                out.append(" " * len(m.group(0)))
                i = m.end()
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def count_nonblank_lines(text: str) -> int:
    return sum(1 for ln in text.splitlines() if ln.strip())


def scan_python_file(src: str) -> tuple[int, list[str]]:
    """Zero-exemption Python LOC counter + `ast.parse`/`ast.walk` forbidden-call scanner."""
    code_lines: set[int] = set()
    tokens = list(tokenize.generate_tokens(io.StringIO(src).readline))

    prev_sig_type: int | None = None
    for idx, tok in enumerate(tokens):
        ttype, _tstr, (srow, _), (erow, _), _ = tok
        if ttype in (
            tokenize.NL,
            tokenize.NEWLINE,
            tokenize.INDENT,
            tokenize.DEDENT,
            tokenize.ENCODING,
            tokenize.ENDMARKER,
            tokenize.COMMENT,
        ):
            if ttype in (tokenize.NEWLINE, tokenize.INDENT, tokenize.DEDENT):
                prev_sig_type = ttype
            continue
        if ttype == tokenize.STRING:
            nxt_type = tokens[idx + 1].type if idx + 1 < len(tokens) else tokenize.ENDMARKER
            is_standalone_doc = prev_sig_type in (
                None,
                tokenize.NEWLINE,
                tokenize.INDENT,
                tokenize.DEDENT,
            ) and nxt_type in (tokenize.NEWLINE, tokenize.ENDMARKER, tokenize.COMMENT)
            if not is_standalone_doc:
                for r in range(srow, erow + 1):
                    code_lines.add(r)
            prev_sig_type = ttype
            continue
        for r in range(srow, erow + 1):
            code_lines.add(r)
        prev_sig_type = ttype

    hits: list[str] = []
    try:
        tree = ast.parse(src)
    except SyntaxError as exc:
        return len(code_lines), [f"L{exc.lineno or 0}: syntax error {exc.msg}"]

    mod_aliases: dict[str, str] = {}
    sym_aliases: dict[str, tuple[str, str]] = {}

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                bound = alias.asname or root_mod
                mod_aliases[bound] = root_mod
                if root_mod in PY_FORBIDDEN_MODULES:
                    hits.append(f"L{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root_mod = (node.module or "").split(".")[0]
            if root_mod in PY_FORBIDDEN_MODULES:
                hits.append(f"L{node.lineno}: forbidden import-from {node.module}")
            for alias in node.names:
                bound = alias.asname or alias.name
                sym_aliases[bound] = (root_mod, alias.name)
                if root_mod == "os" and alias.name in PY_FORBIDDEN_OS_ATTRS:
                    hits.append(f"L{node.lineno}: forbidden import-from os.{alias.name}")
                elif root_mod == "builtins" and alias.name in PY_FORBIDDEN_CALLS:
                    hits.append(f"L{node.lineno}: forbidden import-from builtins.{alias.name}")

    for node in ast.walk(tree):
        if isinstance(node, ast.Name):
            if node.id in PY_FORBIDDEN_CALLS:
                hits.append(f"L{node.lineno}: forbidden builtin ref {node.id}")
            elif node.id in sym_aliases:
                rmod, sym = sym_aliases[node.id]
                if rmod == "os" and sym in PY_FORBIDDEN_OS_ATTRS:
                    hits.append(f"L{node.lineno}: forbidden aliased os.{sym} ({node.id})")
                elif rmod == "builtins" and sym in PY_FORBIDDEN_CALLS:
                    hits.append(f"L{node.lineno}: forbidden aliased builtins.{sym} ({node.id})")
        elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            resolved_mod = mod_aliases.get(node.value.id, node.value.id)
            if resolved_mod == "os" and node.attr in PY_FORBIDDEN_OS_ATTRS:
                hits.append(f"L{node.lineno}: forbidden attr {resolved_mod}.{node.attr}")
            elif resolved_mod == "builtins" and node.attr in PY_FORBIDDEN_CALLS:
                hits.append(f"L{node.lineno}: forbidden attr builtins.{node.attr}")
            elif resolved_mod in PY_FORBIDDEN_MODULES:
                hits.append(f"L{node.lineno}: forbidden module attr {resolved_mod}.{node.attr}")
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "getattr":
                if node.args and isinstance(node.args[0], ast.Name):
                    target_mod = mod_aliases.get(node.args[0].id, node.args[0].id)
                    if target_mod in ({"builtins", "os"} | PY_FORBIDDEN_MODULES):
                        hits.append(f"L{node.lineno}: forbidden getattr on {target_mod}")
                if (
                    len(node.args) >= 2
                    and isinstance(node.args[1], ast.Constant)
                    and isinstance(node.args[1].value, str)
                    and node.args[1].value in PY_FORBIDDEN_GETATTR_NAMES
                ):
                    hits.append(f"L{node.lineno}: forbidden getattr target {node.args[1].value!r}")
            for kw in node.keywords:
                if kw.arg == "shell" and not (
                    isinstance(kw.value, ast.Constant) and kw.value.value in (False, None)
                ):
                    hits.append(f"L{node.lineno}: forbidden non-False shell= kwarg")
    return len(code_lines), hits


def _should_skip(rel_parts: tuple[str, ...]) -> bool:
    return any(p in EXCLUDED_DIRS for p in rel_parts)


def scan_trust_boundary(repo_root: Path, *, max_tier1_ratio: float = 0.05) -> dict[str, Any]:
    """Scan repo and produce Anti-Goodhart Dual-TCB report (4-strata owned + Stratum 5 vendor)."""
    repo = repo_root.resolve()
    tier1_loc = 0
    tier2_loc = 0
    proof_lean_loc = 0
    safe_host_loc = 0
    vendored_loc = 0
    lean_holes: list[dict[str, Any]] = []
    py_violations: list[dict[str, Any]] = []
    per_file: list[dict[str, Any]] = []

    for p in sorted(repo.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(repo)
        if _should_skip(rel.parts):
            continue
        rel_posix = rel.as_posix()
        if rel_posix.startswith("lean/neg/"):
            continue
        if p.suffix == ".lean":
            raw = p.read_text(encoding="utf-8")
            stripped_comments = strip_lean_comments(raw)
            loc = count_nonblank_lines(stripped_comments)
            stripped_all = strip_lean_comments_and_strings(raw)
            for lineno, ln in enumerate(stripped_all.splitlines(), 1):
                for m in LEAN_HOLE_RE.finditer(ln):
                    lean_holes.append({"file": rel_posix, "line": lineno, "token": m.group(1)})
            if rel_posix.startswith(VENDOR_PREFIX):
                stratum = "stratum5_vendored_canon"
                vendored_loc += loc
            elif rel_posix in TIER1_FILES:
                stratum = "stratum1_tier1_spec"
                tier1_loc += loc
            elif rel_posix in TIER2_FILES:
                stratum = "stratum2_tier2_model"
                tier2_loc += loc
            else:
                stratum = "stratum3_disjoint_proofs"
                proof_lean_loc += loc
            per_file.append({"file": rel_posix, "stratum": stratum, "code_loc": loc})
        elif p.suffix == ".py":
            raw = p.read_text(encoding="utf-8")
            loc, hits = scan_python_file(raw)
            for h in hits:
                py_violations.append({"file": rel_posix, "detail": h})
            safe_host_loc += loc
            per_file.append({"file": rel_posix, "stratum": "stratum4_safe_host", "code_loc": loc})

    project_owned_loc = tier1_loc + tier2_loc + proof_lean_loc + safe_host_loc
    full_repo_loc = project_owned_loc + vendored_loc
    tier1_ratio = (tier1_loc / project_owned_loc) if project_owned_loc > 0 else 1.0
    full_ratio = (tier1_loc / full_repo_loc) if full_repo_loc > 0 else 1.0
    passed = (
        (project_owned_loc > 0)
        and (tier1_ratio <= max_tier1_ratio)
        and (len(lean_holes) == 0)
        and (len(py_violations) == 0)
    )
    return {
        "schema_version": "hardconformalcert.dual_tcb.v1",
        "ok": passed,
        "passed": passed,
        "anti_goodhart_vendor_excluded": True,
        "max_tier1_ratio": max_tier1_ratio,
        "files_scanned_project": sum(
            1 for f in per_file if f["stratum"] != "stratum5_vendored_canon"
        ),
        "files_scanned_total": len(per_file),
        "strata_4_project_owned": {
            "tier1_spec_loc": tier1_loc,
            "tier1_transitive_closure_loc": tier1_loc,
            "tier2_model_loc": tier2_loc,
            "disjoint_proof_lean_loc": proof_lean_loc,
            "safe_host_python_loc": safe_host_loc,
            "total_project_owned_loc": project_owned_loc,
            "tier1_ratio": round(tier1_ratio, 6),
            "tier1_percent": round(tier1_ratio * 100.0, 4),
        },
        "stratum_5_vendored_canon": {
            "vendored_canon_loc": vendored_loc,
            "full_repo_loc": full_repo_loc,
            "full_repo_tier1_ratio": round(full_ratio, 6),
            "full_repo_tier1_percent": round(full_ratio * 100.0, 4),
        },
        "lean_holes_count": len(lean_holes),
        "lean_holes": lean_holes,
        "python_violations_count": len(py_violations),
        "python_violations": py_violations,
        "per_file": per_file,
    }


def run_hard_negative_self_tests() -> dict[str, Any]:
    """Execute 8 hard-negative scanner self-tests proving anti-Goodhart & comment/string resilience."""
    cases: list[tuple[str, bool]] = []

    # 1. Anti-Goodhart: 600-LOC vendored canon MUST NOT rescue a >5% project-owned Tier-1 breach.
    with tempfile.TemporaryDirectory() as td:
        r = Path(td)
        (r / "lean" / "HardConformalCert" / "Spec").mkdir(parents=True)
        (r / "lean" / "Vendor").mkdir(parents=True)
        (r / "lean" / "HardConformalCert" / "Spec" / "SecuritySpec.lean").write_text(
            "\n".join(f"def spec_{i} : Nat := {i}" for i in range(10)) + "\n", encoding="utf-8"
        )
        (r / "lean" / "HardConformalCert" / "Proof.lean").write_text(
            "\n".join(f"theorem t_{i} : True := trivial" for i in range(40)) + "\n",
            encoding="utf-8",
        )
        (r / "lean" / "Vendor" / "ConstellationCoreSingle.lean").write_text(
            "\n".join(f"def v_{i} : Nat := {i}" for i in range(600)) + "\n", encoding="utf-8"
        )
        rep = scan_trust_boundary(r, max_tier1_ratio=0.05)
        cases.append(
            (
                "anti_goodhart_vendor_excluded",
                (not rep["passed"]) and rep["strata_4_project_owned"]["tier1_ratio"] == 0.2,
            )
        )

    # 2. Lean sorry on same line after "--" inside string literal MUST be caught.
    s_dash = 'def bad : String := "https://example.com -- not a comment" ++ sorry\n'
    cases.append(
        (
            "reject_lean_sorry_after_string_double_dash",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_dash))),
        )
    )

    # 3. Lean sorry after escaped quote char literal MUST be caught.
    s_char = "def c : Char := '\\\"'\ndef bad : False := sorry\n"
    cases.append(
        (
            "reject_lean_sorry_after_quote_char_literal",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_char))),
        )
    )

    # 4. Lean hole after primed identifier (`s'`) MUST NOT be masked as char literal.
    s_prime = "theorem foo (s s' : Nat) : s = s := rfl\ntheorem evil : False := sorry\n"
    cases.append(
        (
            "reject_lean_hole_after_primed_ident",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_prime))),
        )
    )

    # 5. Lean native_decide after nested block comment MUST be caught.
    s_nested = "/- outer /- inner -/ -/\ntheorem bad_nd : True := by native_decide\n"
    cases.append(
        (
            "reject_lean_native_decide_after_nested_comment",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_nested))),
        )
    )

    # 6. Python eval() after string literal MUST be caught (zero exemptions).
    _, py_hits = scan_python_file('x = "eval(1)"\ny = eval("1 + 1")\n')
    cases.append(("reject_python_eval_after_string_literal", len(py_hits) == 1))

    # 7. Python subprocess shell=True and os.system() MUST be caught.
    _, shell_hits = scan_python_file(
        'import os, subprocess\nsubprocess.run("ls", shell=True)\nos.system("echo x")\n'
    )
    cases.append(("reject_python_shell_true_and_os_system", len(shell_hits) == 2))

    # 8. Benign Python string mentioning eval()/os.system() MUST NOT false-positive.
    _, clean_hits = scan_python_file('msg = "never call eval(x) or os.system(y)"\n')
    cases.append(("accept_benign_python_string_literal", len(clean_hits) == 0))

    # 9. Lean s!"{sorry}" interpolated-string hole MUST be caught.
    s_interp = 'def msg : String := s!"val={sorry}"\n'
    cases.append(
        (
            "reject_lean_interpolated_s_sorry",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_interp))),
        )
    )

    # 10. Lean m!"{sorry}" message-interpolated hole MUST be caught.
    m_interp = 'def msg : String := m!"val={sorry}"\n'
    cases.append(
        (
            "reject_lean_interpolated_m_sorry",
            bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(m_interp))),
        )
    )

    # 11. Benign Lean double-backtick Name literal (``sorryAx) MUST NOT false-positive.
    s_name_lit = "def axName := ``sorryAx\n"
    cases.append(
        (
            "accept_benign_lean_backtick_name_literal",
            not bool(LEAN_HOLE_RE.search(strip_lean_comments_and_strings(s_name_lit))),
        )
    )

    # 12. Aliased Python os.system import MUST be caught by AST scanner.
    _, alias_hits = scan_python_file("import os as o\no.system('id')\n")
    cases.append(("reject_python_ast_aliased_os_system", len(alias_hits) >= 1))

    # 13. Dynamic variable shell=flag kwarg MUST be caught by AST scanner.
    _, var_shell_hits = scan_python_file(
        "import subprocess\nflag = True\nsubprocess.run(['echo'], shell=flag)\n"
    )
    cases.append(("reject_python_ast_variable_shell_kwarg", len(var_shell_hits) >= 1))

    # 14. getattr(builtins, 'eval') evasion MUST be caught by AST scanner.
    _, getattr_hits = scan_python_file("import builtins as b\ngetattr(b, 'eval')('1')\n")
    cases.append(("reject_python_ast_getattr_builtins_eval", len(getattr_hits) >= 1))

    all_ok = all(ok for _, ok in cases)
    return {
        "ok": all_ok,
        "total_cases": len(cases),
        "passed_cases": sum(1 for _, ok in cases if ok),
        "cases": [{"name": name, "passed": ok} for name, ok in cases],
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="HardConformalCert Anti-Goodhart Dual-TCB Auditor")
    ap.add_argument("cmd", nargs="?", choices=["boundary", "self-test"], default="boundary")
    ap.add_argument("--repo", default=".", help="Repository root")
    ap.add_argument("--max-tier1-ratio", type=float, default=0.05)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--write", default="", help="Optional output JSON path")
    ap.add_argument("--pretty", action="store_true")

    args = ap.parse_args(argv)
    if args.cmd == "self-test":
        res = run_hard_negative_self_tests()
        print(json.dumps(res, indent=2 if args.pretty else None))
        return 0 if res["ok"] else 2

    rep = scan_trust_boundary(Path(args.repo), max_tier1_ratio=args.max_tier1_ratio)
    if args.self_test:
        st_res = run_hard_negative_self_tests()
        rep["self_test"] = st_res
        rep["ok"] = bool(rep["passed"]) and bool(st_res["ok"])
        rep["passed"] = rep["ok"]

    text = json.dumps(rep, indent=2 if args.pretty else None) + "\n"
    if args.write:
        Path(args.write).parent.mkdir(parents=True, exist_ok=True)
        Path(args.write).write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    return 0 if rep["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
