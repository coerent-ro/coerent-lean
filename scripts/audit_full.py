# ABOUTME: Phase 4 full-estate audit gate and 67-mutant statutory mutation harness for RoFiscal (Lean 4.36.0).
# ABOUTME: Verifies zero proof escapes, leanchecker kernel replay, all exported theorem axioms, Batch A-D/HG111 data provenance, and 67/67 mutant kills.

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import functools
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from app.backend.corpus import lean_files, strip_comments  # noqa: E402  (needs ROOT on sys.path)

LEAN_DIR = ROOT / "lean"
OUT_REPORT = ROOT / "reports/full_audit_report.json"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = (
    "sorry",
    "admit",
    "native_decide",
    "axiom",
    "unsafe",
    "implemented_by",
    "extern",
    "partial",
    "Mathlib",
)
FORBIDDEN_TOKEN_RE = re.compile(
    r"\b(" + "|".join(re.escape(tok) for tok in FORBIDDEN_TOKENS) + r")\b"
)

AXIOM_DEPENDS_RE = re.compile(
    r"'([^']+)'\s+depends\s+on\s+axioms:\s*\[([^\]]*)\]",
    re.DOTALL,
)
AXIOM_NONE_RE = re.compile(
    r"'([^']+)'\s+does\s+not\s+depend\s+on\s+any\s+axioms",
    re.DOTALL,
)


def run_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{Path.home() / '.elan/bin'}:/opt/homebrew/bin:{env.get('PATH', '')}"
    return env


def _sanitized_lean_env() -> dict[str, str]:
    env: dict[str, str] = {
        "PATH": f"{Path.home() / '.elan/bin'}:/opt/homebrew/bin:{os.environ.get('PATH', '/usr/bin:/bin')}",
        "HOME": os.environ.get("HOME", str(Path.home())),
        "LANG": os.environ.get("LANG", "C.UTF-8"),
        "LC_ALL": os.environ.get("LC_ALL", "C.UTF-8"),
    }
    for key in ("ELAN_HOME", "USER"):
        val = os.environ.get(key)
        if val:
            env[key] = val
    return env


@functools.lru_cache(maxsize=1)
def resolve_direct_lean() -> tuple[list[str], dict[str, str]]:
    """Resolve `lean`, LEAN_PATH, and LEAN_SYSROOT once via `lake env` to avoid per-call lake wrapper overhead."""
    env = _sanitized_lean_env()
    try:
        proc = subprocess.Popen(
            [
                "lake",
                "env",
                "sh",
                "-c",
                'printf "%s\\n%s\\n%s\\n" "$(command -v lean)" "$LEAN_PATH" "$LEAN_SYSROOT"',
            ],
            cwd=LEAN_DIR,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            start_new_session=True,
        )
        try:
            stdout, _ = proc.communicate(timeout=15)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                proc.wait(timeout=0.5)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                proc.wait()
            return ["lake", "env", "lean"], env
        if proc.returncode == 0:
            lines = stdout.splitlines()
            if len(lines) >= 3 and lines[0] and Path(lines[0]).is_file() and lines[1] and lines[2]:
                direct_env = {**env, "LEAN_PATH": lines[1], "LEAN_SYSROOT": lines[2]}
                return [lines[0]], direct_env
    except (OSError, subprocess.SubprocessError):
        pass
    return ["lake", "env", "lean"], env


def snapshot_lean_hashes(files: list[Path]) -> dict[str, str]:
    return {
        str(p.relative_to(LEAN_DIR)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in files
    }


def audit_forbidden_tokens(lean_files: list[Path]) -> dict[str, Any]:
    hits: list[dict[str, Any]] = []
    for p in lean_files:
        rel = str(p.relative_to(LEAN_DIR))
        raw_lines = p.read_text(encoding="utf-8").splitlines()
        clean_lines = strip_comments(p.read_text(encoding="utf-8")).splitlines()
        for lineno, clean_line in enumerate(clean_lines, 1):
            for m in FORBIDDEN_TOKEN_RE.finditer(clean_line):
                raw_excerpt = raw_lines[lineno - 1].strip() if lineno - 1 < len(raw_lines) else ""
                hits.append(
                    {
                        "file": rel,
                        "line": lineno,
                        "token": m.group(1),
                        "excerpt": raw_excerpt[:160],
                    }
                )
    return {
        "passed": len(lean_files) > 0 and len(hits) == 0,
        "files_scanned_count": len(lean_files),
        "files_scanned": [str(p.relative_to(LEAN_DIR)) for p in lean_files],
        "forbidden_tokens_checked": list(FORBIDDEN_TOKENS),
        "hit_count": len(hits),
        "hits": hits,
    }


def run_build_and_leanchecker() -> dict[str, Any]:
    t0 = time.monotonic()
    build_proc = subprocess.run(
        ["lake", "build"],
        cwd=LEAN_DIR,
        env=run_env(),
        capture_output=True,
        text=True,
    )
    build_sec = round(time.monotonic() - t0, 3)

    t1 = time.monotonic()
    lc_proc = subprocess.run(
        ["lake", "env", "leanchecker", "RoFiscal"],
        cwd=LEAN_DIR,
        env=run_env(),
        capture_output=True,
        text=True,
    )
    lc_sec = round(time.monotonic() - t1, 3)

    build_ok = build_proc.returncode == 0
    lc_ok = lc_proc.returncode == 0
    return {
        "passed": build_ok and lc_ok,
        "lake_build": {
            "exit_code": build_proc.returncode,
            "duration_seconds": build_sec,
            "stdout_tail": build_proc.stdout.strip().splitlines()[-5:],
            "stderr_tail": build_proc.stderr.strip().splitlines()[-5:],
        },
        "leanchecker_RoFiscal": {
            "exit_code": lc_proc.returncode,
            "duration_seconds": lc_sec,
            "stdout_tail": lc_proc.stdout.strip().splitlines()[-5:],
            "stderr_tail": lc_proc.stderr.strip().splitlines()[-5:],
        },
    }


def discover_theorems(lean_files: list[Path]) -> tuple[list[dict[str, str]], list[dict[str, str]]]:
    """Programmatically discover every public/protected and private theorem across all Lean files.

    Handles both single-line declarations and multi-line declarations such as
    `theorem\\n  publicResult : True := by trivial` or `@[simp]\\nprivate\\ntheorem\\n  foo` (Astra M6).
    """
    exported: list[dict[str, str]] = []
    private_thms: list[dict[str, str]] = []

    ns_re = re.compile(r"^[ \t]*namespace[ \t]+([A-Za-z0-9_.]+)[ \t]*$", re.MULTILINE)
    end_re = re.compile(r"^[ \t]*end[ \t]+([A-Za-z0-9_.]+)[ \t]*$", re.MULTILINE)
    thm_re = re.compile(
        r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(private|protected)\s+)?(theorem|lemma)\s+([A-Za-z0-9_.']+)",
        re.MULTILINE,
    )

    for p in lean_files:
        rel = str(p.relative_to(LEAN_DIR))
        clean = strip_comments(p.read_text(encoding="utf-8"))
        events: list[tuple[int, str, re.Match[str]]] = []
        for m in ns_re.finditer(clean):
            events.append((m.start(), "ns", m))
        for m in end_re.finditer(clean):
            events.append((m.start(), "end", m))
        for m in thm_re.finditer(clean):
            events.append((m.start(), "thm", m))
        events.sort(key=lambda ev: ev[0])

        ns_stack: list[str] = []
        for pos, kind, m in events:
            if kind == "ns":
                ns_stack.extend(m.group(1).split("."))
            elif kind == "end":
                parts = m.group(1).split(".")
                if len(ns_stack) >= len(parts) and ns_stack[-len(parts) :] == parts:
                    del ns_stack[-len(parts) :]
            else:
                vis = m.group(1) or "public"
                name = m.group(3)
                fq_name = ".".join(ns_stack + [name]) if ns_stack else name
                lineno = clean.count("\n", 0, pos) + 1
                entry = {
                    "module": rel,
                    "name": name,
                    "qualified_name": fq_name,
                    "visibility": vis,
                    "line": str(lineno),
                }
                if vis == "private":
                    private_thms.append(entry)
                else:
                    exported.append(entry)
    return exported, private_thms


def parse_print_axioms_output(stdout: str) -> tuple[dict[str, list[str]], str]:
    """Strictly parse single-line and wrapped multi-line `#print axioms` output; return map + residual unparsed text."""
    axioms_map: dict[str, list[str]] = {}
    matched_spans: list[tuple[int, int]] = []

    for m in AXIOM_DEPENDS_RE.finditer(stdout):
        thm_name = m.group(1).strip()
        raw_list = m.group(2)
        ax_list = [tok.strip() for tok in raw_list.split(",") if tok.strip()]
        axioms_map[thm_name] = ax_list
        matched_spans.append((m.start(), m.end()))

    for m in AXIOM_NONE_RE.finditer(stdout):
        thm_name = m.group(1).strip()
        axioms_map[thm_name] = []
        matched_spans.append((m.start(), m.end()))

    # Verify zero unparsed non-whitespace residuals remain in stdout
    matched_spans.sort()
    pieces: list[str] = []
    cursor = 0
    for start, end in matched_spans:
        if start > cursor:
            pieces.append(stdout[cursor:start])
        cursor = max(cursor, end)
    if cursor < len(stdout):
        pieces.append(stdout[cursor:])
    residual = "".join(pieces).strip()
    return axioms_map, residual


def audit_all_theorems_axioms(lean_files: list[Path]) -> dict[str, Any]:
    exported, private_thms = discover_theorems(lean_files)
    expected_names = [t["qualified_name"] for t in exported]

    # Check for duplicate qualified names among discovered exported theorems
    seen: set[str] = set()
    duplicates: list[str] = []
    for name in expected_names:
        if name in seen:
            duplicates.append(name)
        seen.add(name)

    check_lines = ["import RoFiscal"] + [f"#print axioms {name}" for name in expected_names]
    check_src = "\n".join(check_lines) + "\n"

    t0 = time.monotonic()
    lean_cmd, lean_env = resolve_direct_lean()
    with tempfile.TemporaryDirectory(prefix="rofiscal_axioms_") as tmpdir:
        check_path = Path(tmpdir) / "CheckAllAxioms.lean"
        check_path.write_text(check_src, encoding="utf-8")
        proc = subprocess.run(
            [*lean_cmd, str(check_path)],
            cwd=LEAN_DIR,
            env=lean_env,
            capture_output=True,
            text=True,
        )
    duration_sec = round(time.monotonic() - t0, 3)

    axioms_map, residual = parse_print_axioms_output(proc.stdout)
    expected_set = set(expected_names)
    parsed_set = set(axioms_map.keys())
    missing_from_output = sorted(expected_set - parsed_set)
    unexpected_in_output = sorted(parsed_set - expected_set)

    disallowed_found: dict[str, list[str]] = {}
    axiom_counts: dict[str, int] = {}
    zero_axiom_count = 0
    for thm_name, ax_list in sorted(axioms_map.items()):
        bad = [a for a in ax_list if a not in ALLOWED_AXIOMS]
        if bad:
            disallowed_found[thm_name] = bad
        if not ax_list:
            zero_axiom_count += 1
        for a in ax_list:
            axiom_counts[a] = axiom_counts.get(a, 0) + 1

    # Per-module breakdown
    per_module: dict[str, dict[str, Any]] = {}
    for t in exported:
        mod = t["module"]
        fq = t["qualified_name"]
        entry = per_module.setdefault(
            mod,
            {
                "exported_count": 0,
                "private_count": 0,
                "distinct_axioms": set(),
                "exported_theorems": [],
            },
        )
        entry["exported_count"] += 1
        entry["exported_theorems"].append(fq)
        for a in axioms_map.get(fq, []):
            entry["distinct_axioms"].add(a)

    for t in private_thms:
        mod = t["module"]
        entry = per_module.setdefault(
            mod,
            {
                "exported_count": 0,
                "private_count": 0,
                "distinct_axioms": set(),
                "exported_theorems": [],
            },
        )
        entry["private_count"] += 1

    per_module_json: dict[str, dict[str, Any]] = {}
    for mod in sorted(per_module.keys()):
        d = per_module[mod]
        per_module_json[mod] = {
            "exported_count": d["exported_count"],
            "private_count": d["private_count"],
            "total_count": d["exported_count"] + d["private_count"],
            "distinct_axioms": sorted(d["distinct_axioms"]),
            "exported_theorems": d["exported_theorems"],
        }

    distinct_axioms_used = sorted(axiom_counts.keys())
    has_stderr_errors = "error:" in proc.stderr.lower() or "error:" in proc.stdout.lower()

    passed = (
        proc.returncode == 0
        and not has_stderr_errors
        and len(exported) > 0
        and len(duplicates) == 0
        and len(missing_from_output) == 0
        and len(unexpected_in_output) == 0
        and residual == ""
        and len(disallowed_found) == 0
    )

    return {
        "passed": passed,
        "duration_seconds": duration_sec,
        "lean_exit_code": proc.returncode,
        "stderr": proc.stderr.strip(),
        "total_exported_theorems": len(exported),
        "total_private_theorems": len(private_thms),
        "total_declared_theorems": len(exported) + len(private_thms),
        "verified_via_print_axioms": len(axioms_map),
        "duplicate_qualified_names": duplicates,
        "missing_from_output": missing_from_output,
        "unexpected_in_output": unexpected_in_output,
        "unparsed_stdout_residual": residual[:500],
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "distinct_axioms_used": distinct_axioms_used,
        "axiom_usage_counts": dict(sorted(axiom_counts.items())),
        "zero_axiom_theorem_count": zero_axiom_count,
        "disallowed_axioms_found": disallowed_found,
        "module_count_with_theorems": len(per_module_json),
        "per_module_breakdown": per_module_json,
    }


def run_provenance_and_data_gates() -> dict[str, Any]:
    # 1. verify_roundtrip.py (check structured --json-report fields, explicit local manifest & lean-dir)
    t0 = time.monotonic()
    rt_report: dict[str, Any] = {}
    with tempfile.TemporaryDirectory(prefix="rofiscal_rt_") as rt_tmp:
        rt_json_path = Path(rt_tmp) / "roundtrip.json"
        rt = subprocess.run(
            [
                sys.executable,
                str(ROOT / "scripts/verify_roundtrip.py"),
                "--manifest",
                str(ROOT / "provenance/manifest.jsonl"),
                "--lean-dir",
                str(LEAN_DIR),
                "--json-report",
                str(rt_json_path),
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        if rt_json_path.is_file():
            try:
                rt_report = json.loads(rt_json_path.read_text(encoding="utf-8"))
            except json.JSONDecodeError:
                rt_report = {}
    rt_sec = round(time.monotonic() - t0, 3)
    rt_ok = (
        rt.returncode == 0
        and rt_report.get("passed") is True
        and int(rt_report.get("manifest_articles", 0)) == 645
        and int(rt_report.get("lean_articles", 0)) == 645
        and int(rt_report.get("manifest_paragraphs", 0)) == 3017
        and int(rt_report.get("lean_paragraphs", 0)) == 3017
        and int(rt_report.get("paragraphs_checked", 0)) == 3017
        and int(rt_report.get("eliminated_paragraphs_verified", 0)) == 1
        and rt_report.get("art45_24_lookup_2026") == "brokenEliminatedPara"
    )

    # 2. verify_triage_quotes.py
    t1 = time.monotonic()
    tq = subprocess.run(
        [sys.executable, str(ROOT / "scripts/verify_triage_quotes.py")],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    tq_sec = round(time.monotonic() - t1, 3)
    tq_ok = (
        tq.returncode == 0
        and "Verbatim quotes OK:  82 / 82" in tq.stdout
        and "Errors:              0" in tq.stdout
    )

    # 3. legislative_ci.py --simulate-oug (write simulation output into TemporaryDirectory so read-only checkouts never fail)
    t2 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="rofiscal_oug_") as oug_tmp:
        oug_out_path = Path(oug_tmp) / "oug_ci_simulation.json"
        lci = subprocess.run(
            [
                sys.executable,
                str(ROOT / "scripts/legislative_ci.py"),
                "--simulate-oug",
                "--out",
                str(oug_out_path),
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
    lci_sec = round(time.monotonic() - t2, 3)
    lci_summary: dict[str, Any] = {}
    lci_json_ok = False
    if lci.returncode == 0:
        try:
            parsed = json.loads(lci.stdout)
            lci_summary = parsed.get("summary", {})
            syn = parsed.get("synthetic_act", {})
            lci_json_ok = (
                lci_summary.get("ci_gate_status") == "RED_ACTION_REQUIRED"
                and syn.get("workspace_mutated") is False
                and int(lci_summary.get("total_lean_pins_invalidated_by_oug", 0)) > 0
            )
        except json.JSONDecodeError:
            lci_json_ok = False
    lci_ok = lci.returncode == 0 and lci_json_ok

    # 4. legislative_ci.py --verify-local (manifest spans, Batch A & Batch B provenance incl. 24 INS HTML rows, L3/ANAF pins)
    t3 = time.monotonic()
    vl_parsed: dict[str, Any] = {}
    venv_python = ROOT / ".venv/bin/python"
    vl_python = str(venv_python) if venv_python.is_file() else sys.executable
    with tempfile.TemporaryDirectory(prefix="rofiscal_verify_local_") as vl_tmp:
        vl_out_path = Path(vl_tmp) / "verify_local.json"
        vl = subprocess.run(
            [
                vl_python,
                str(ROOT / "scripts/legislative_ci.py"),
                "--verify-local",
                "--skip-lean-build-checks",
                "--out",
                str(vl_out_path),
            ],
            cwd=ROOT,
            env=run_env(),
            capture_output=True,
            text=True,
        )
        if vl_out_path.is_file():
            try:
                vl_parsed = json.loads(vl_out_path.read_text(encoding="utf-8"))
            except json.JSONDecodeError:
                vl_parsed = {}
    vl_sec = round(time.monotonic() - t3, 3)
    vl_steps = vl_parsed.get("steps", {}) if isinstance(vl_parsed, dict) else {}
    vl_step_passes = {
        k: bool(v.get("passed")) if isinstance(v, dict) else False
        for k, v in vl_steps.items()
    }
    vl_required_steps = (
        "manifest_byte_span_sha256_and_legal_status",
        "batch_a_provenance",
        "batch_b_provenance",
        "batch_c_provenance",
        "batch_d_provenance",
        "hg111_examples_oracle",
        "l3_and_anaf_pins_and_art45_24",
        "root_citation_inventory_parity",
    )
    vl_ok = (
        vl.returncode == 0
        and vl_parsed.get("mode") == "verify_local"
        and vl_parsed.get("passed") is True
        and all(vl_step_passes.get(step) is True for step in vl_required_steps)
    )
    vl_batch_a = vl_steps.get("batch_a_provenance", {}) if isinstance(vl_steps.get("batch_a_provenance"), dict) else {}
    vl_batch_b = vl_steps.get("batch_b_provenance", {}) if isinstance(vl_steps.get("batch_b_provenance"), dict) else {}
    vl_batch_c = vl_steps.get("batch_c_provenance", {}) if isinstance(vl_steps.get("batch_c_provenance"), dict) else {}
    vl_batch_d = vl_steps.get("batch_d_provenance", {}) if isinstance(vl_steps.get("batch_d_provenance"), dict) else {}
    vl_hg111 = vl_steps.get("hg111_examples_oracle", {}) if isinstance(vl_steps.get("hg111_examples_oracle"), dict) else {}

    return {
        "passed": rt_ok and tq_ok and lci_ok and vl_ok,
        "verify_roundtrip": {
            "passed": rt_ok,
            "exit_code": rt.returncode,
            "duration_seconds": rt_sec,
            "output_lines": rt.stdout.strip().splitlines(),
            "stderr": rt.stderr.strip(),
        },
        "verify_triage_quotes": {
            "passed": tq_ok,
            "exit_code": tq.returncode,
            "duration_seconds": tq_sec,
            "headline": [
                line.strip()
                for line in tq.stdout.splitlines()
                if any(
                    k in line
                    for k in ("Total records:", "Verbatim quotes OK:", "Titles in sample_40:", "Errors:")
                )
            ],
            "stderr": tq.stderr.strip(),
        },
        "legislative_ci_simulate_oug": {
            "passed": lci_ok,
            "exit_code": lci.returncode,
            "duration_seconds": lci_sec,
            "summary": lci_summary,
            "stderr": lci.stderr.strip(),
        },
        "legislative_ci_verify_local": {
            "passed": vl_ok,
            "exit_code": vl.returncode,
            "duration_seconds": vl_sec,
            "step_passed": vl_step_passes,
            "batch_a_provenance": {
                "passed": vl_batch_a.get("passed"),
                "error_count": vl_batch_a.get("error_count"),
            },
            "batch_b_provenance": {
                "passed": vl_batch_b.get("passed"),
                "acts_raw_sha256_ok": vl_batch_b.get("acts_raw_sha256_ok"),
                "acts_key_extract_sha256_ok": vl_batch_b.get("acts_key_extract_sha256_ok"),
                "ins_cpi_html_rows_bound_ok": vl_batch_b.get("ins_cpi_html_rows_bound_ok"),
                "ins_cpi_canonical_series_rebuilt_ok": vl_batch_b.get("ins_cpi_canonical_series_rebuilt_ok"),
                "batch_b_title8_ins_cpi_verified": vl_batch_b.get("batch_b_title8_ins_cpi_verified"),
                "lean_ins_cpi_verified": vl_batch_b.get("lean_ins_cpi_verified"),
                "error_count": vl_batch_b.get("error_count"),
            },
            "batch_c_provenance": {
                "passed": vl_batch_c.get("passed"),
                "primary_laws_raw_sha256_ok": vl_batch_c.get("primary_laws_raw_sha256_ok"),
                "primary_laws_key_extract_sha256_ok": vl_batch_c.get("primary_laws_key_extract_sha256_ok"),
                "supplemental_acts_raw_sha256_ok": vl_batch_c.get("supplemental_acts_raw_sha256_ok"),
                "fx_feeds_raw_sha256_ok": vl_batch_c.get("fx_feeds_raw_sha256_ok"),
                "dtt_individual_files_raw_sha256_ok": vl_batch_c.get("dtt_individual_files_raw_sha256_ok"),
                "eu_social_raw_sha256_ok": vl_batch_c.get("eu_social_raw_sha256_ok"),
                "total_raw_files_verified": vl_batch_c.get("total_raw_files_verified"),
                "lean_digests_matched": vl_batch_c.get("lean_digests_matched"),
                "error_count": vl_batch_c.get("error_count"),
            },
            "batch_d_provenance": {
                "passed": vl_batch_d.get("passed"),
                "raw_files_verified": vl_batch_d.get("raw_files_verified"),
                "key_extracts_verified": vl_batch_d.get("key_extracts_verified"),
                "article_pins_verified": vl_batch_d.get("article_pins_verified"),
                "lean_law_records_verified": vl_batch_d.get("lean_law_records_verified"),
                "lean_article_records_verified": vl_batch_d.get("lean_article_records_verified"),
                "error_count": vl_batch_d.get("error_count"),
            },
            "hg111_examples_oracle": {
                "passed": vl_hg111.get("passed"),
                "lean_examples_sha256_matched": vl_hg111.get("lean_examples_sha256_matched"),
                "census": vl_hg111.get("census"),
                "error_count": vl_hg111.get("error_count"),
            },
            "stderr": vl.stderr.strip(),
        },
    }


def build_combined_money_rounding_source(money_src: str, art58_src: str) -> str:
    """Combine Core/Money.lean and the Art. 64/66 rounding section of Art58_72s1.lean into one scratch file."""
    money_body = re.sub(r"^import\s+Init\.Data\.Rat\s*$", "", money_src, flags=re.MULTILINE)
    marker = "/-!\n## 10. Art. 64 & Art. 66 Exact-Rat Title IV Tax Rounding Evaluator and Proofs\n-/"
    if art58_src.count(marker) != 1:
        raise ValueError(f"Expected 1 occurrence of Art. 64/66 marker in Art58_72s1.lean, found {art58_src.count(marker)}")
    rounding_tail = marker + art58_src.split(marker, 1)[1]
    return (
        "import Init.Data.Rat\n"
        "import RoFiscal.Core.Verdict\n\n"
        + money_body.strip()
        + "\n\n"
        + "namespace RoFiscal.Articles.Art58_72s1\n\n"
        + "open RoFiscal.Core\n\n"
        + rounding_tail.strip()
        + "\n"
    )


def build_combined_resolve_census13_source(resolve_src: str, census13_src: str) -> str:
    """Combine Resolve/Resolve.lean and Resolve/Census13.lean into one self-contained scratch Lean file."""
    resolve_body = re.sub(
        r"^import\s+RoFiscal\.(Core\.(Time|Verdict)|Corpus\.Model)\s*$",
        "",
        resolve_src,
        flags=re.MULTILINE,
    )
    census13_body = re.sub(
        r"^import\s+RoFiscal\.(Corpus\.Model|Resolve\.Resolve|Corpus\.CF(?:\.All)?)\s*$",
        "",
        census13_src,
        flags=re.MULTILINE,
    )
    return (
        "import RoFiscal.Core.Time\n"
        "import RoFiscal.Core.Verdict\n"
        "import RoFiscal.Corpus.Model\n"
        "import RoFiscal.Corpus.CF\n"
        "import RoFiscal.Corpus.CF.All\n\n"
        + resolve_body.strip()
        + "\n\n"
        + census13_body.strip()
        + "\n"
    )


def build_parameter_with_dependent_source(
    parameter_src: str,
    dependent_src: str,
    parameter_module: str,
    extra_dependents: list[tuple[str, str]] = (),
) -> str:
    """Join a generated parameter module and dependent modules that import it into one scratch Lean file.

    Imports of the parameter module and any joined intermediate modules are dropped, so the theorems check
    against the parameter text of the scratch file without colliding with compiled transitive imports."""
    joined_modules = {parameter_module, *(mod for mod, _ in extra_dependents)}
    imports: list[str] = []
    bodies: list[str] = []
    for src in (parameter_src, *(src for _, src in extra_dependents), dependent_src):
        body = []
        for line in src.splitlines():
            if line.startswith("import "):
                if line.split()[1] not in joined_modules and line not in imports:
                    imports.append(line)
            else:
                body.append(line)
        bodies.append("\n".join(body).strip())
    return "\n".join(imports) + "\n\n" + "\n\n".join(bodies) + "\n"


MUTANTS: list[dict[str, Any]] = [
    {
        "id": "M1",
        "name": "M1_checks_sha256_citation_drift",
        "layer": "Checks",
        "file": "RoFiscal/Checks.lean",
        "target_module": "RoFiscal.Checks",
        "expected_failure": "citations_fresh",
        "mode": "single_file",
        "old": "25987439460888703486925986375761464076709432104745446373771302181706653425230",
        "new": "25987439460888703486925986375761464076709432104745446373771302181706653425231",
        "description": "Mutate 1 digit of Art. 97(7) SHA-256 hash in RoFiscal/Checks.lean",
    },
    {
        "id": "M2",
        "name": "M2_l2_rounding_art66_half_down_to_half_up",
        "layer": "L2 Art58_72s1 (Art. 66 Rounding)",
        "file": "RoFiscal/Core/Money.lean",
        "target_module": "RoFiscal.Articles.Art58_72s1",
        "expected_failure": "d212_trap_vector_and_exact_rat_checks",
        "mode": "combined_money_rounding",
        "old": "if 2 * rem ≤ scale then leu * 100 else (leu + 1) * 100",
        "new": "if 2 * rem < scale then leu * 100 else (leu + 1) * 100",
        "description": "Flip <= to < in roundArt66HalfDownRat (Art. 66 half-down -> half-up)",
    },
    {
        "id": "M3",
        "name": "M3_l2_dividend_16pct_to_10pct_rate_bug",
        "layer": "L2 Art94_97 + Art153_183_Cass (Dividend)",
        "file": "RoFiscal/Articles/Art94_97.lean",
        "dependent": "RoFiscal/Articles/Art153_183_Cass.lean",
        "target_module": "RoFiscal.Articles.Art153_183_Cass",
        "expected_failure": "dividend_net_not_gross",
        "mode": "parameter_with_dependent",
        "old": "grossBani * 16 / 100",
        "new": "grossBani * 10 / 100",
        "description": "Flip 16% dividend withholding rate to 10% in taxWithheldBani",
    },
    {
        "id": "M4",
        "name": "M4_l2_micro_lt_to_le_boundary_gap",
        "layer": "L2 Art46s1_57_Micro (Micro)",
        "file": "RoFiscal/Articles/Art46s1_57_Micro.lean",
        "target_module": "RoFiscal.Articles.Art46s1_57_Micro",
        "expected_failure": "boundary_consistent",
        "mode": "single_file",
        "old": "decide (ron4 * 1000 < revBani)",
        "new": "decide (ron4 * 1000 ≤ revBani)",
        "description": "Flip strict < to <= in exits52 creating boundary overlap at 100k EUR",
    },
    {
        "id": "M5",
        "name": "M5_l2_title2_3_gold_rd_double_deduction",
        "layer": "L2 Title II-III Gold",
        "file": "RoFiscal/Articles/TitleII_III.lean",
        "target_module": "RoFiscal.Articles.TitleII_III",
        "expected_failure": "reg1_no_rd_double_deduction",
        "mode": "single_file",
        "old": (
            "  let ordTaxBeforeRd20_1 : Rat :=\n"
            "    RatUtil.clampNonneg (cmpTaxOrd - (f.art22ReinvestedExemptionBani : Rat) -\n"
            "      (f.law566AgriculturalCoopExemptionBani : Rat) - (f.foreignTaxCreditBani : Rat))"
        ),
        "new": (
            "  let ordTaxBeforeRd20_1 : Rat :=\n"
            "    RatUtil.clampNonneg (cmpTaxOrd - imcaRd11_1Sub - (f.art22ReinvestedExemptionBani : Rat) -\n"
            "      (f.law566AgriculturalCoopExemptionBani : Rat) - (f.foreignTaxCreditBani : Rat))"
        ),
        "description": "Re-introduce deducting 16% Art. 18^1(11^1) R&D relief on ordinary profit tax",
    },
    {
        "id": "M6",
        "name": "M6_l2_d212_gold_salaried_ip_art150_2_regression",
        "layer": "L2 D212 Gold",
        "file": "RoFiscal/Calculations/AnnualReturn.lean",
        "dependent": "RoFiscal/CrossCheck/D212_CrossCheck.lean",
        "target_module": "RoFiscal.CrossCheck.D212_CrossCheck",
        "expected_failure": "bug4_salaried_ip_art150_2_cas_exempt",
        "mode": "parameter_with_dependent",
        "old": "  if inp.salaryBani > 0 then 0 else inp.ipNetBani",
        "new": "  inp.ipNetBani",
        "description": "Drop salaryBani > 0 Art. 150(2) exemption for IP CAS in ipForCasArt150_2",
    },
    {
        "id": "M7",
        "name": "M7_l2_d212_gold_negative_share_loss_bug",
        "layer": "L2 D212 Gold",
        "file": "RoFiscal/Calculations/AnnualReturn.lean",
        "dependent": "RoFiscal/CrossCheck/D212_CrossCheck.lean",
        "target_module": "RoFiscal.CrossCheck.D212_CrossCheck",
        "expected_failure": "bug5_loss_plus_ip_zero_tax",
        "mode": "parameter_with_dependent",
        "old": (
            "  let deductibleCas : Rat :=\n"
            "    if pfaNet ≤ 0 then 0\n"
            "    else if casCumul ≤ 0 then 0\n"
            "    else casDue * (pfaNet : Rat) / (casCumul : Rat)"
        ),
        "new": (
            "  let deductibleCas : Rat :=\n"
            "    if casCumul ≤ 0 then 0\n"
            "    else casDue * (pfaNet : Rat) / (casCumul : Rat)"
        ),
        "description": "Drop pfaNet <= 0 guard in deductibleCas re-introducing negative-share tax on PFA loss",
    },
    {
        "id": "M8",
        "name": "M8_l3_cpf_art181_threshold_order_regression",
        "layer": "L3 CPF Bridge",
        "file": "RoFiscal/Procedure/CpfBridge.lean",
        "target_module": "RoFiscal.Procedure.CpfBridge",
        "expected_failure": "art181_100lei_established_reduced75_leaves_25lei",
        "mode": "single_file",
        "old": (
            "def nonDeclarationPenaltyDueRat (principalBani : Bani) (dueDay payDay : Day)\n"
            "    (regime : Art181Regime) : Rat :=\n"
            "  let est := nonDeclarationEstablishedRat principalBani dueDay payDay regime\n"
            "  match regime with\n"
            "  | .reduced75 => est * ((1 : Rat) / 4)\n"
            "  | _ => est"
        ),
        "new": (
            "def nonDeclarationPenaltyDueRat (principalBani : Bani) (dueDay payDay : Day)\n"
            "    (regime : Art181Regime) : Rat :=\n"
            "  let est := nonDeclarationEstablishedRat principalBani dueDay payDay regime\n"
            "  let reduced := match regime with\n"
            "    | .reduced75 => est * ((1 : Rat) / 4)\n"
            "    | _ => est\n"
            "  if reduced < (art181DeMinimisBani : Rat) then 0 else reduced"
        ),
        "description": "Apply < 50 lei Art. 181(6) de minimis threshold AFTER 75% Art. 181(2) reduction",
    },
    {
        "id": "M9",
        "name": "M9_l3_norme_unnumbered_article_para_bypass",
        "layer": "L3 Norme Bridge",
        "file": "RoFiscal/Examples/MethodologicalNormsBridge.lean",
        "target_module": "RoFiscal.Examples.MethodologicalNormsBridge",
        "expected_failure": "unnumbered_article_para_ref_detected",
        "mode": "single_file",
        "old": "else if !a.numberedParas then .danglingMissingParagraph r.target r.targetPara",
        "new": "else if !a.numberedParas then .ok",
        "description": "Return .ok instead of .danglingMissingParagraph when !a.numberedParas in checkNormRef",
    },
    {
        "id": "M10",
        "name": "M10_l3_vat_art284_sme_threshold_396000",
        "layer": "L3 EU VAT Bridge",
        "file": "RoFiscal/OtherActs/VatDirectiveBridge.lean",
        "target_module": "RoFiscal.OtherActs.VatDirectiveBridge",
        "expected_failure": "ro_small_enterprise_complies_at_ecb_2018_01_18",
        "mode": "single_file",
        "old": "def roSmallEnterpriseThresholdRon : Nat := 395000",
        "new": "def roSmallEnterpriseThresholdRon : Nat := 396000",
        "description": "Raise roSmallEnterpriseThresholdRon from 395000 to 396000 (exceeding ECB 2018-01-18 EUR 85k = 395,080 RON)",
    },
    {
        "id": "M11",
        "name": "M11_title2_3_art20_1_interim_bypass",
        "layer": "L2 Title II-III Gold",
        "file": "RoFiscal/Articles/TitleII_III.lean",
        "target_module": "RoFiscal.Articles.TitleII_III",
        "expected_failure": "case_9a_q2_ordinary_no_art20_1_credit",
        "mode": "single_file",
        "old": (
            "def art20_1CreditEligible (fiscalYear : FiscalYear) (day : Day) (cmp : ImcaComparatorMode)\n"
            "    (period : SettlementPeriod) : Bool :=\n"
            "  decide (2026 ≤ fiscalYear.startYear) && -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 2, Art. 10(2) (Art. 20^1)\n"
            "  (cmp == .ordinary) &&\n"
            "  (period == .annualFinal) &&\n"
            "  isPeriodEndDay fiscalYear day"
        ),
        "new": (
            "def art20_1CreditEligible (fiscalYear : FiscalYear) (day : Day) (cmp : ImcaComparatorMode)\n"
            "    (period : SettlementPeriod) : Bool :=\n"
            "  decide (2026 ≤ fiscalYear.startYear) && -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 2, Art. 10(2) (Art. 20^1)\n"
            "  (cmp == .ordinary)"
        ),
        "description": "Drop (period == .annualFinal) && isPeriodEndDay fiscalYear day in art20_1CreditEligible (kills gold_reg9a/9b)",
    },
    {
        "id": "M12",
        "name": "M12_cpf_art111_2_suspension_clip_bug",
        "layer": "L3 CPF Bridge",
        "file": "RoFiscal/Procedure/CpfBridge.lean",
        "target_module": "RoFiscal.Procedure.CpfBridge",
        "expected_failure": "cpf_suspension_crossing_expiry",
        "mode": "single_file",
        "old": (
            "  | .art111_2_suspension s e =>\n"
            "      let effStart := max s state.termStart\n"
            "      if s ≤ legalFinalDay && effStart < e then\n"
            "        let merged := mergeIntervals ((effStart, e) :: state.suspensions)"
        ),
        "new": (
            "  | .art111_2_suspension s e =>\n"
            "      let effStart := max s state.termStart\n"
            "      let effEnd := min e state.termExpiry\n"
            "      if s ≤ legalFinalDay && effStart < effEnd then\n"
            "        let merged := mergeIntervals ((effStart, effEnd) :: state.suspensions)"
        ),
        "description": "Clip Art. 111(2) suspension end at state.termExpiry (re-introducing Astra #2 bug)",
    },
    {
        "id": "M13",
        "name": "M13_cpf_art175_1_d_late_d212_jan1_bypass",
        "layer": "L3 CPF Bridge",
        "file": "RoFiscal/Procedure/CpfBridge.lean",
        "target_module": "RoFiscal.Procedure.CpfBridge",
        "expected_failure": "cpf_reg_c4_late_d212_art175_1_d_jan1_interest",
        "mode": "single_file",
        "old": (
            "def d212InterestStartDay (incomeYear : Int) (filedByMay25 : Bool)\n"
            "    (holidays : List Day := roHolidaysFullSpan) : Day :=\n"
            "  if filedByMay25 then\n"
            "    d212AnnualDueDate incomeYear holidays\n"
            "  else\n"
            "    ymd (incomeYear + 1) 1 1 - 1"
        ),
        "new": (
            "def d212InterestStartDay (incomeYear : Int) (filedByMay25 : Bool)\n"
            "    (holidays : List Day := roHolidaysFullSpan) : Day :=\n"
            "  if filedByMay25 then\n"
            "    d212AnnualDueDate incomeYear holidays\n"
            "  else\n"
            "    d212AnnualDueDate incomeYear holidays"
        ),
        "description": "Use May 25 filing deadline instead of Jan 1 when filedByMay25 = false in d212InterestStartDay",
    },
    {
        "id": "M14",
        "name": "M14_l1_art45_24_eliminated_returns_ok",
        "layer": "L1 Structural Resolver (Census13)",
        "file": "RoFiscal/Resolve/Resolve.lean",
        "target_module": "RoFiscal.Resolve.Census13",
        "expected_failure": "art45_24_eliminated_in_corpus13_and_cf",
        "mode": "combined_resolve_census13",
        "old": "            else if isParaEliminatedOn p ctx.evalDay then .brokenEliminatedPara art para",
        "new": "            else if isParaEliminatedOn p ctx.evalDay then .ok",
        "description": "Return .ok instead of .brokenEliminatedPara for eliminated paragraphs in lookupLiteral",
    },
    {
        "id": "M15",
        "name": "M15_vat_v6_pre2025_lower_bound_bypass",
        "layer": "L3 EU VAT Bridge",
        "file": "RoFiscal/Parameters/Vat.lean",
        "dependent": "RoFiscal/OtherActs/VatDirectiveBridge.lean",
        "target_module": "RoFiscal.OtherActs.VatDirectiveBridge",
        "expected_failure": "vat_reg_v6_2016_06_01_rejected",
        "mode": "parameter_with_dependent",
        "old": '    earliest := { first := ymd 2025 1 1, value := { num := 19, den := 100, den_pos := by decide }, source := ⟨"Legea nr. 227/2015", "art. 291 alin. (1) lit. b)"⟩ }',
        "new": '    earliest := { first := ymd 2016 1 1, value := { num := 19, den := 100, den_pos := by decide }, source := ⟨"Legea nr. 227/2015", "art. 291 alin. (1) lit. b)"⟩ }',
        "description": "Bypass pre-2025 lower bound of standardVatRate in Parameters/Vat.lean (kills vatRateOn_pre2025_none & vat_reg_v6_2016_06_01_rejected)",
    },
    {
        "id": "M16",
        "name": "M16_cpf_c23_rolled_final_day_event_bypass",
        "layer": "L3 CPF Bridge",
        "file": "RoFiscal/Procedure/CpfBridge.lean",
        "target_module": "RoFiscal.Procedure.CpfBridge",
        "expected_failure": "cpf_reg_c23_fiscal_year2022_rolled_monday_interruption",
        "mode": "single_file",
        "old": "  let legalFinalDay := nextWorkingDay state.termExpiry holidays",
        "new": "  let legalFinalDay := state.termExpiry - 1",
        "description": "Reject Art. 111 events on raw/CPC-rolled final working day (re-introducing C-23 / Astra #1 bug)",
    },
    {
        "id": "M17",
        "name": "M17_vat_v7_municipal_window_gap_bypass",
        "layer": "L3 EU VAT Bridge",
        "file": "RoFiscal/OtherActs/VatDirectiveBridge.lean",
        "target_module": "RoFiscal.OtherActs.VatDirectiveBridge",
        "expected_failure": "vat_reg_v7_municipal_window_and_gap_verified",
        "mode": "single_file",
        "old": (
            "  decide (RoFiscal.Corpus.BatchAProvenance.law161EntryIntoForceDay ≤ deliveryDay) &&\n"
            "  decide (deliveryDay < RoFiscal.Corpus.BatchAProvenance.law161MunicipalityVatEndDay)"
        ),
        "new": "  decide (deliveryDay ≤ RoFiscal.Corpus.BatchAProvenance.law161MunicipalityVatEndDay)",
        "description": "Allow Legea 161 Art. I(4) 9% municipal window during Aug 1-6 gap & Oct 1 exclusive boundary (re-introducing V-7 / Astra #3)",
    },
    {
        "id": "M18",
        "name": "M18_title2_3_g7_mixed_group_rd_bypass",
        "layer": "L2 Title II-III Gold",
        "file": "RoFiscal/Articles/TitleII_III.lean",
        "target_module": "RoFiscal.Articles.TitleII_III",
        "expected_failure": "g7_mixed_group_rd_54lei",
        "mode": "single_file",
        "old": "    | some (.credit10PctArt20_1 eligible) => acc + eligible",
        "new": "    | some (.credit10PctArt20_1 _) => acc",
        "description": "Drop per-member Art. 20^1 R&D credit aggregation in mixed fiscal groups (re-introducing Astra #5 / G-7)",
    },
    {
        "id": "M19",
        "name": "M19_title2_hg1393_ex3_q2_advance_offset_bug",
        "layer": "L2 Title II-III Gold",
        "file": "RoFiscal/Articles/TitleII_III.lean",
        "target_module": "RoFiscal.Articles.TitleII_III",
        "expected_failure": "hg1393_example3_q1_q2_q3_exact",
        "mode": "single_file",
        "old": "                    let curPayable : Rat := (roundHalfUpRat qAdvNonNeg : Rat)",
        "new": "                    let curPayable : Rat := (roundHalfUpRat (RatUtil.clampNonneg (cmpAdv - (f.priorInstalmentsDueBani : Rat))) : Rat)",
        "description": "Subtract prior IMCA top-up from Q2 scheduled advance in .cumulativeAdvancesQuarterly (re-introducing HG 1393 Ex. 3 C-BLK-01)",
    },
    {
        "id": "M20",
        "name": "M20_d212_art151_4_cas_refund_cross_budget_bug",
        "layer": "L2 D212 Gold",
        "file": "RoFiscal/Calculations/AnnualReturn.lean",
        "target_module": "RoFiscal.Calculations.AnnualReturn",
        "expected_failure": "art151_4_nonrefundable_cas_no_cross_netting",
        "mode": "single_file",
        "old": "    if casDue == 0 then 0 else ratMaxZero (casDue - (inp.casWithheldBani : Rat))",
        "new": "    casDue - (inp.casWithheldBani : Rat)",
        "description": "Allow negative CAS settlement refunding withheld CAS against PIT/CASS (re-introducing Art. 151(4) C-BLK-02 / Opus B-3)",
    },
    {
        "id": "M21",
        "name": "M21_cpf_art155_2_june_close_dec21_bypass",
        "layer": "L3 CPF Bridge",
        "file": "RoFiscal/Procedure/CpfBridge.lean",
        "target_module": "RoFiscal.Procedure.CpfBridge",
        "expected_failure": "cpf_reg_c1_modified_fiscal_year_june_close_art155_2",
        "mode": "single_file",
        "old": (
            "    if dueM == 12 then\n"
            "      some (prevWorkingDay (ymd dueY 12 21) holidays)"
        ),
        "new": (
            "    if false then\n"
            "      some (prevWorkingDay (ymd dueY 12 21) holidays)"
        ),
        "description": "Roll June-close modified-FY D101 forward from 25 Dec instead of backward from 21 Dec (re-introducing CPF Art. 155(2) C-1)",
    },
    {
        "id": "M22",
        "name": "M22_vat_luxury_home_21pct_shortcircuit_bypass",
        "layer": "L3 EU VAT Bridge",
        "file": "RoFiscal/OtherActs/VatDirectiveBridge.lean",
        "target_module": "RoFiscal.OtherActs.VatDirectiveBridge",
        "expected_failure": "vat_reg_l3_04_luxury_21_first_purchase_and_chrono",
        "mode": "single_file",
        "old": (
            "  else if !meetsPreAug2025Criteria then\n"
            "    vatRatePctOn .standard deliveryDay"
        ),
        "new": (
            "  else if false then\n"
            "    vatRatePctOn .standard deliveryDay"
        ),
        "description": "Allow non-qualifying luxury homes with pre-Aug-2025 contracts into transitional 9% blocks (re-introducing BLOCKER-L3-04)",
    },
    {
        "id": "M23",
        "name": "M23_title6_rep_office_cpc_free_days_bypass",
        "layer": "L2 Title VI Non-Residents Gold",
        "file": "RoFiscal/Articles/TitleVI.lean",
        "target_module": "RoFiscal.Articles.TitleVI",
        "expected_failure": "check_D11_D12_D15_regularization_fx_unpaid_and_repOffice",
        "mode": "single_file",
        "old": "  else RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (eventDate.serial + 31)",
        "new": "  else RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (eventDate.serial + 30)",
        "description": "Drop CPC Art. 181(1) pct. 2 free-day rule on Art. 237 30-day representative-office deadline",
    },
    {
        "id": "M24",
        "name": "M24_title7_cash_accounting_mar2026_cap_bypass",
        "layer": "L2 Title VII Full VAT Gold",
        "file": "RoFiscal/Articles/TitleVII.lean",
        "target_module": "RoFiscal.Articles.TitleVII",
        "expected_failure": "final_recheck_01_protected_jan_feb_crossing_and_conflict",
        "mode": "single_file",
        "old": "def cashCapPostReformBani    : Nat := 500000000 -- 5,000,000.00 lei (2026-03-01..2026-12-31, Art. 282(3)(a))",
        "new": "def cashCapPostReformBani    : Nat := 450000000 -- 5,000,000.00 lei (2026-03-01..2026-12-31, Art. 282(3)(a))",
        "description": "Revert Art. 282(3)(a) Mar-Dec 2026 cash-accounting ceiling from 5.0M back to 4.5M",
    },
    {
        "id": "M25",
        "name": "M25_title8_traveler_heated_tobacco_disjunction_bug",
        "layer": "L2 Title VIII Excises Gold",
        "file": "RoFiscal/Articles/TitleVIII.lean",
        "target_module": "RoFiscal.Articles.TitleVIII",
        "expected_failure": "check_F7_traveler_heated_tobacco_conjunction",
        "mode": "single_file",
        "old": "      decide (0 ≤ grams) && decide (grams ≤ 250) && decide (sticks ≤ 800)",
        "new": "      decide (0 ≤ grams) && (decide (grams ≤ 250) || decide (sticks ≤ 800))",
        "description": "Allow Art. 448^3(5)(a) traveler heated-tobacco limit via OR instead of AND (re-introducing F7)",
    },
    {
        "id": "M26",
        "name": "M26_title9_bonificatie_10pct_cap_bypass",
        "layer": "L2 Title IX-X Local & Construction Gold",
        "file": "RoFiscal/Articles/Art461_462.lean",
        "target_module": "RoFiscal.Articles.Art461_462",
        "expected_failure": "bonusLei_bounds",
        "mode": "single_file",
        "old": "    if maxCap < (halfUp : Rat) then floorNonNegLei exact else halfUp",
        "new": "    halfUp",
        "description": "Bypass HG 1/2016 pct. 11 lit. n) (v) 10% cap floor on Title IX bonificatie rounding (re-introducing B1)",
    },
    {
        "id": "M27",
        "name": "M27_payroll_art76_4_a_gift_cap_stale_150_revert",
        "layer": "L2 Tier 1 Lane A Payroll Gold",
        "file": "RoFiscal/Calculations/Payslip.lean",
        "target_module": "RoFiscal.Calculations.Payslip",
        "expected_failure": "div12_to_div15_fringe33_and_gifts",
        "mode": "single_file",
        "old": "def occasionalGiftCapBani : Nat := 30000",
        "new": "def occasionalGiftCapBani : Nat := 15000",
        "description": "Revert Art. 76(4)(a) occasional gift exemption cap from 300 lei to stale HG 1/2016 150 lei",
    },
    {
        "id": "M28",
        "name": "M28_payroll_oug8_2026_payment_date_gate_bypass",
        "layer": "L2 Tier 1 Lane A Payroll Gold",
        "file": "RoFiscal/Articles/Art76.lean",
        "extra_dependents": ["RoFiscal/Articles/Art78_82.lean"],
        "dependent": "RoFiscal/Calculations/Payslip.lean",
        "target_module": "RoFiscal.Calculations.Payslip",
        "expected_failure": "div09_to_div11_art78_and_oug8",
        "mode": "parameter_with_dependent",
        "old": "def dayOccupationalPensionStart : Day := ymd 2026 3 1",
        "new": "def dayOccupationalPensionStart : Day := ymd 2026 1 1",
        "description": "Bypass OUG 8/2026 Art. 10(10) 2026-03-01 payment-date gate on occupational pension & Art. 96^1 deductions",
    },
    {
        "id": "M29",
        "name": "M29_capgains_art107_full_year_disability_d212_waiver",
        "layer": "L2 Tier 1 Lane B CapGains Gold",
        "file": "RoFiscal/Articles/CapitalGains.lean",
        "target_module": "RoFiscal.Articles.CapitalGains",
        "expected_failure": "check_D5_to_D9",
        "mode": "single_file",
        "old": "    let d212Req : Bool := exceeded",
        "new": "    let d212Req : Bool := exceeded && !isFullYearDisability",
        "description": "Waive Art. 107(2),(4) & Art. 122(5) D212 filing for above-allowance farm with full-year disability",
    },
    {
        "id": "M30",
        "name": "M30_capgains_art111_6_3_successor_family_gift_exempt_bug",
        "layer": "L2 Tier 1 Lane B CapGains Gold",
        "file": "RoFiscal/Articles/CapitalGains.lean",
        "target_module": "RoFiscal.Articles.CapitalGains",
        "expected_failure": "mutant_M30_successor_family_gift_300bani",
        "mode": "single_file",
        "old": "  else if f.isSuspensiveDismemberment then\n    evalRealEstateTaxable f",
        "new": "  else if false then\n    evalRealEstateTaxable f",
        "description": "Exempt Art. 111(6^3) successor suspensive cash receipt after an Art. 111(2)(b) family gift",
    },
    {
        "id": "M31",
        "name": "M31_profit_deep_oug8_art28_5000lei_threshold_revert",
        "layer": "L2 Tier 1 Lane C ProfitDeep Gold",
        "file": "RoFiscal/Articles/ProfitDeep.lean",
        "target_module": "RoFiscal.Articles.ProfitDeep",
        "expected_failure": "mutant_M31_fiscal_year2026_5000_boundary",
        "mode": "single_file",
        "old": "  if fiscalYearStartYear < oug8_2026_ThresholdStartFiscalYear then 2500 else 5000",
        "new": "  if fiscalYearStartYear < oug8_2026_ThresholdStartFiscalYear then 2500 else 4000",
        "description": "Lower OUG 8/2026 Art. 28(2)(b) FY 2026 5,000 lei depreciable fixed-asset branch to 4,000 lei",
    },
    {
        "id": "M32",
        "name": "M32_profit_deep_atad_art40_2_eur1m_cap_600k_drop",
        "layer": "L2 Tier 1 Lane C ProfitDeep Gold",
        "file": "RoFiscal/Articles/ProfitDeep.lean",
        "target_module": "RoFiscal.Articles.ProfitDeep",
        "expected_failure": "mutant_M32_atad_unaffiliated_eur1m_cap",
        "mode": "single_file",
        "old": "        let cap1M := eurToLei 1000000 bnr",
        "new": "        let cap1M := eurToLei 600000 bnr",
        "description": "Lower Art. 40^2(4) ATAD EUR 1M general borrowing cap to EUR 600k (above EUR 500k affiliated cap)",
    },
    {
        "id": "M33",
        "name": "M33_title2s1_art46_1_bank_4pct_rate_revert",
        "layer": "L2 Tier 1 Lane D Title II^1 & X^1 Gold",
        "file": "RoFiscal/Parameters/Companies.lean",
        "dependent": "RoFiscal/Articles/TitleIIs1_Xs1.lean",
        "target_module": "RoFiscal.Articles.TitleIIs1_Xs1",
        "expected_failure": "check_B1_bank_q3_2025_split_base_and_prior_tax",
        "mode": "parameter_with_dependent",
        "old": '      { first := ymd 2025 7 1, value := { num := 1, den := 25, den_pos := by decide }, source := ⟨"Legea nr. 227/2015", "art. 46^1 alin. (1) lit. a)"⟩ },',
        "new": '      { first := ymd 2025 7 1, value := { num := 1, den := 50, den_pos := by decide }, source := ⟨"Legea nr. 227/2015", "art. 46^1 alin. (1) lit. a)"⟩ },',
        "description": "Revert Art. 46^1 H2 2025 4% bank turnover tax rate back to 2% in Parameters/Companies.lean",
    },
    {
        "id": "M34",
        "name": "M34_title10s1_art500_2_luxury_09pct_rate_revert",
        "layer": "L2 Tier 1 Lane D Title II^1 & X^1 Gold",
        "file": "RoFiscal/Parameters/Profit.lean",
        "dependent": "RoFiscal/Articles/TitleIIs1_Xs1.lean",
        "target_module": "RoFiscal.Articles.TitleIIs1_Xs1",
        "expected_failure": "titleXs1_rate_tripled_2026",
        "mode": "parameter_with_dependent",
        "old": '      { first := ymd 2026 1 1, value := { num := 9, den := 1000, den_pos := by decide }, source := ⟨"Legea nr. 239/2025", "art. XII pct. 51, art. 500^2"⟩ }',
        "new": '      { first := ymd 2026 1 1, value := { num := 3, den := 1000, den_pos := by decide }, source := ⟨"Legea nr. 239/2025", "art. XII pct. 51, art. 500^2"⟩ }',
        "description": "Revert Legea 239/2025 Art. 500^2 0.9% high-value homes/cars rate back to 2025 0.3% in Parameters/Profit.lean",
    },
    {
        "id": "M35",
        "name": "M35_title8_batchb_ins2026_cpi_enforcement_bypass",
        "layer": "L2 Tier 1 Lane E Title VIII BatchB Gold",
        "file": "RoFiscal/Articles/TitleVIII.lean",
        "target_module": "RoFiscal.Articles.TitleVIII",
        "expected_failure": "pinned_periods_and_mf_diesel",
        "mode": "single_file",
        "old": "          if wrongYear c || c.factor != factor.toRat then .blocked (.conflict 3421 3423)",
        "new": "          if false then .blocked (.conflict 3421 3423)",
        "description": "Bypass pinned INS 2026 CPI conflict enforcement in Title VIII evalCpiIndexation",
    },
    {
        "id": "M36",
        "name": "M36_title9_rem_cpc181_free_days_deadline_bypass",
        "layer": "L2 Tier 1 Lane E Title IX Permits/Ads/Shows Gold",
        "file": "RoFiscal/Articles/TitleIX_Rem.lean",
        "target_module": "RoFiscal.Articles.TitleIX_Rem",
        "expected_failure": "cpf_free_days",
        "mode": "single_file",
        "old": "  else freeDaysDeadline placementDay 30",
        "new": "  else evalNextWorkingDayVerdict (placementDay + 30)",
        "description": "Drop CPC Art. 181(1) pct. 2 free-day offset on Title IX Art. 478(5) display declaration deadline",
    },
    {
        "id": "M37",
        "name": "M37_vat_special_law141_2025_08_01_start_shift",
        "layer": "L2 Tier 2 Lane F VAT Special Gold",
        "file": "RoFiscal/Parameters/Vat.lean",
        "extra_dependents": [
            "RoFiscal/Articles/Art269_270s1.lean",
            "RoFiscal/Articles/Art297_306.lean",
            "RoFiscal/Articles/Art313.lean",
            "RoFiscal/Articles/Art314_315s3.lean",
            "RoFiscal/Articles/Art315s1.lean",
            "RoFiscal/Articles/Art315s2.lean",
        ],
        "dependent": "RoFiscal/Articles/VatSpecial.lean",
        "target_module": "RoFiscal.Articles.VatSpecial",
        "expected_failure": "div01_rate_window_2025_transition",
        "mode": "parameter_with_dependent",
        "old": '      { first := ymd 2025 8 1, value := { num := 21, den := 100, den_pos := by decide }, source := ⟨"Legea nr. 141/2025", "art. II pct. 42"⟩ }',
        "new": '      { first := ymd 2025 9 1, value := { num := 21, den := 100, den_pos := by decide }, source := ⟨"Legea nr. 141/2025", "art. II pct. 42"⟩ }',
        "description": "Shift Legea 141/2025 21% standard VAT rate transition from 2025-08-01 to 2025-09-01 in Parameters/Vat.lean",
    },
    {
        "id": "M38",
        "name": "M38_vat_special_art331_raw_gold_purity_325_raise",
        "layer": "L2 Tier 2 Lane F VAT Special Gold",
        "file": "RoFiscal/Articles/VatSpecial.lean",
        "target_module": "RoFiscal.Articles.VatSpecial",
        "expected_failure": "div07_and_div08_goldCoin_notice_date_raw325_and_intermediary_conflict",
        "mode": "single_file",
        "old": "def goldRawReverseChargeMinPurity : Nat := 325",
        "new": "def goldRawReverseChargeMinPurity : Nat := 400",
        "description": "Raise Art. 331(2)(f) raw/semi-finished gold reverse-charge purity floor from 325‰ to 400‰",
    },
    {
        "id": "M39",
        "name": "M39_vat_special_art305_deminimis_repeal_day_shift",
        "layer": "L2 Tier 2 Lane F VAT Special Gold",
        "file": "RoFiscal/Articles/Art297_306.lean",
        "dependent": "RoFiscal/Articles/VatSpecial.lean",
        "target_module": "RoFiscal.Articles.VatSpecial",
        "expected_failure": "fgik_F1_to_F7_closed",
        "mode": "parameter_with_dependent",
        "old": "def art305DeMinimisRepealDay : Day := ymd 2024 7 1",
        "new": "def art305DeMinimisRepealDay : Day := ymd 2026 8 1",
        "description": "Delay Art. 305(9) 1,000 lei de minimis repeal date from 2024-07-01 to 2026-08-01 (suppressing covered 2026-07-01 adjustment)",
    },
    {
        "id": "M40",
        "name": "M40_cit_intl_art17_16pct_rate_drop",
        "layer": "L2 Tier 2 Lane G CIT Intl & Pillar 2 Gold",
        "file": "RoFiscal/Articles/CitIntlPillar2.lean",
        "target_module": "RoFiscal.Articles.CitIntlPillar2",
        "expected_failure": "div05_to_div07_permanent_establishment_and_ftc",
        "mode": "single_file",
        "old": "def citRate16Rat : Rat := (16 : Rat) / 100",
        "new": "def citRate16Rat : Rat := (15 : Rat) / 100",
        "description": "Lower Art. 17 standard CIT rate from 16% to 15% in CitIntlPillar2",
    },
    {
        "id": "M41",
        "name": "M41_cit_intl_art31_loss_recovery_70pct_cap_drop",
        "layer": "L2 Tier 2 Lane G CIT Intl & Pillar 2 Gold",
        "file": "RoFiscal/Articles/CitIntlPillar2.lean",
        "target_module": "RoFiscal.Articles.CitIntlPillar2",
        "expected_failure": "recoverLosses_cap70_and_nonneg",
        "mode": "single_file",
        "old": ".value (drawLossesFifo (RatUtil.clampNonneg profit * 7 / 10) (live.foldr insertVintageAsc []))",
        "new": ".value (drawLossesFifo (RatUtil.clampNonneg profit * 5 / 10) (live.foldr insertVintageAsc []))",
        "description": "Lower Art. 31/42^7 70% annual tax-loss recovery cap to 50% in recoverLosses",
    },
    {
        "id": "M42",
        "name": "M42_cit_intl_pillar2_sbie_2026_rate_shift",
        "layer": "L2 Tier 2 Lane G CIT Intl & Pillar 2 Gold",
        "file": "RoFiscal/Parameters/Profit.lean",
        "dependent": "RoFiscal/Articles/CitIntlPillar2.lean",
        "target_module": "RoFiscal.Articles.CitIntlPillar2",
        "expected_failure": "div11_to_div17_pillar2",
        "mode": "parameter_with_dependent",
        "old": '      { first := ymd 2026 12 31, value := { num := 47, den := 500, den_pos := by decide }, source := ⟨"Legea nr. 431/2023", "art. 52 alin. (1)"⟩ },',
        "new": '      { first := ymd 2026 12 31, value := { num := 9, den := 100, den_pos := by decide }, source := ⟨"Legea nr. 431/2023", "art. 52 alin. (1)"⟩ },',
        "description": "Alter Legea 431/2023 Art. 52 SBIE 2026 transitional payroll rate from 9.4% to 9.0% in Parameters/Profit.lean",
    },
    {
        "id": "M43",
        "name": "M43_dtt_russia_suspension_date_shift",
        "layer": "L2 Tier 2 Lane H DTT & Cross-Border Gold",
        "file": "RoFiscal/OtherActs/TreatyCrossBorder.lean",
        "target_module": "RoFiscal.OtherActs.TreatyCrossBorder",
        "expected_failure": "treatyRegistry_suspended_exact_iso2_and_dates",
        "mode": "single_file",
        "old": "def evalRuSuspensionDay : Day := ymd 2024 10 14",
        "new": "def evalRuSuspensionDay : Day := ymd 2025 1 1",
        "description": "Shift OMAE 2009/2024 Russia DTT suspension effective date from 2024-10-14 to 2025-01-01",
    },
    {
        "id": "M44",
        "name": "M44_dtt_eu883_posting_24m_cap_drop",
        "layer": "L2 Tier 2 Lane H DTT & Cross-Border Gold",
        "file": "RoFiscal/OtherActs/TreatyCrossBorder.lean",
        "target_module": "RoFiscal.OtherActs.TreatyCrossBorder",
        "expected_failure": "checks_div07_to_div12_and_engine21",
        "mode": "single_file",
        "old": "def euPostingMaxMonths          : Nat := 24",
        "new": "def euPostingMaxMonths          : Nat := 12",
        "description": "Halve Reg. (EC) 883/2004 Art. 12 EU social-security posting cap from 24 to 12 months",
    },
    {
        "id": "M45",
        "name": "M45_dtt_eu987_substantial_activity_25pct_raise",
        "layer": "L2 Tier 2 Lane H DTT & Cross-Border Gold",
        "file": "RoFiscal/OtherActs/TreatyCrossBorder.lean",
        "target_module": "RoFiscal.OtherActs.TreatyCrossBorder",
        "expected_failure": "eu883_multistate_unanimous_25pct_residence",
        "mode": "single_file",
        "old": "def euSubstantialMinBps         : Nat := 2500",
        "new": "def euSubstantialMinBps         : Nat := 3000",
        "description": "Raise Reg. (EC) 987/2009 Art. 14(8) substantial-activity residence threshold from 25% to 30%",
    },
    {
        "id": "M46",
        "name": "M46_title9_ex_vehicle_disability_2000cmc_raise",
        "layer": "L2 Tier 2 Lane I Title IX Exemptions Gold",
        "file": "RoFiscal/Articles/TitleIX_Exemptions.lean",
        "target_module": "RoFiscal.Articles.TitleIX_Exemptions",
        "expected_failure": "vehicle_disability_ge_2000_short_circuits",
        "mode": "single_file",
        "old": "def vehicleDisabilityMaxCmcStrict : Nat := 2000",
        "new": "def vehicleDisabilityMaxCmcStrict : Nat := 2500",
        "description": "Raise Art. 469(1)(b) disability vehicle strict engine-size ceiling from 2,000 cmc to 2,500 cmc",
    },
    {
        "id": "M47",
        "name": "M47_title9_ex_art457_aged_building_over100_mult",
        "layer": "L2 Tier 2 Lane I Title IX Exemptions Gold",
        "file": "RoFiscal/Articles/TitleIX_Exemptions.lean",
        "target_module": "RoFiscal.Articles.TitleIX_Exemptions",
        "expected_failure": "div06_to_div11",
        "mode": "single_file",
        "old": "if age > 100 then .value (3 / 4)",
        "new": "if age > 100 then .value (7 / 10)",
        "description": "Alter Art. 457(6^1) >100-year aged building taxable-value multiplier from 0.75 (3/4) to 0.70 (7/10)",
    },
    {
        "id": "M48",
        "name": "M48_title9_ex_art470_electric_40lei_zeroed",
        "layer": "L2 Tier 2 Lane I Title IX Exemptions Gold",
        "file": "RoFiscal/Articles/TitleIX_Exemptions.lean",
        "target_module": "RoFiscal.Articles.TitleIX_Exemptions",
        "expected_failure": "div06_to_div11",
        "mode": "single_file",
        "old": "| .electric => .value 40",
        "new": "| .electric => .value 0",
        "description": "Zero out Art. 470(3^1) Legea 239/2025 40 lei/year electric vehicle fixed tax",
    },
    {
        "id": "M49",
        "name": "M49_cpf_full_art197_preferential_interest_rate_raise",
        "layer": "L2 Tier 2 Lane J CPF Full Gold",
        "file": "RoFiscal/Procedure/Cpf_Full.lean",
        "target_module": "RoFiscal.Procedure.Cpf_Full",
        "expected_failure": "art197_preferential_rate_is_three_quarters_and_strictly_cheaper",
        "mode": "single_file",
        "old": "{ num := 15, den := 100000, den_pos := by omega }",
        "new": "{ num := 20, den := 100000, den_pos := by omega }",
        "description": "Raise CPF Art. 197(2) preferential rescheduling interest rate from 0.015%/day to 0.02%/day",
    },
    {
        "id": "M50",
        "name": "M50_cpf_full_art209_1_simplified_12m_cap_raise",
        "layer": "L2 Tier 2 Lane J CPF Full Gold",
        "file": "RoFiscal/Procedure/Cpf_Full.lean",
        "target_module": "RoFiscal.Procedure.Cpf_Full",
        "expected_failure": "art209_1_simplified_grant_bounded",
        "mode": "single_file",
        "old": "def evalSimplifiedMaxMonths : Nat := 12",
        "new": "def evalSimplifiedMaxMonths : Nat := 24",
        "description": "Raise CPF Art. 209^1(1) simplified rescheduling duration cap from 12 months to 24 months",
    },
    {
        "id": "M51",
        "name": "M51_cpf_full_art270_1_appeal_45d_deadline_drop",
        "layer": "L2 Tier 2 Lane J CPF Full Gold",
        "file": "RoFiscal/Procedure/Cpf_Full.lean",
        "target_module": "RoFiscal.Procedure.Cpf_Full",
        "expected_failure": "art270_1_standard_deadline_ge_comm_plus_46",
        "mode": "single_file",
        "old": "def appealStandardDays : Nat := 45",
        "new": "def appealStandardDays : Nat := 30",
        "description": "Shorten CPF Art. 270(1) administrative appeal deadline from 45 days to 30 days",
    },
    {
        "id": "M52",
        "name": "M52_compliance_etransport_500kg_threshold_shift",
        "layer": "L2 Tier 2 Lane K Compliance 2026 Gold",
        "file": "RoFiscal/OtherActs/Compliance.lean",
        "target_module": "RoFiscal.OtherActs.Compliance",
        "expected_failure": "eTransport_threshold_iff",
        "mode": "single_file",
        "old": "def eTransportGrossWeightGtGrams : Nat := 1000 * eTransportWeightGtKg",
        "new": "def eTransportGrossWeightGtGrams : Nat := 1000 * (eTransportWeightGtKg + 100)",
        "description": "Raise OPANAF/OAVR 1337/1268/2024 RO e-Transport gross-weight trigger from >500 kg to >600 kg",
    },
    {
        "id": "M53",
        "name": "M53_compliance_etransport_uit_5d_validity_shift",
        "layer": "L2 Tier 2 Lane K Compliance 2026 Gold",
        "file": "RoFiscal/OtherActs/Compliance.lean",
        "target_module": "RoFiscal.OtherActs.Compliance",
        "expected_failure": "eTransport_uit_validity_5_or_15_and_expiry_exclusive",
        "mode": "single_file",
        "old": "def eTransportUitStandardDays : Nat := 5",
        "new": "def eTransportUitStandardDays : Nat := 7",
        "description": "Extend OUG 41/2022 Art. 11(2) standard UIT validity from 5 calendar days to 7",
    },
    {
        "id": "M54",
        "name": "M54_compliance_saft_stocuri_30d_notice_floor_drop",
        "layer": "L2 Tier 2 Lane K Compliance 2026 Gold",
        "file": "RoFiscal/OtherActs/Compliance.lean",
        "target_module": "RoFiscal.OtherActs.Compliance",
        "expected_failure": "saft_inventory_30_day_floor_iff",
        "mode": "single_file",
        "old": "def saftInventoryMinNoticeDays : Nat := 30",
        "new": "def saftInventoryMinNoticeDays : Nat := 15",
        "description": "Halve OPANAF 1783/2021 SAF-T D406 Stocuri 30-day minimum notice floor to 15 days",
    },
    {
        "id": "M55",
        "name": "M55_vat_residual_art270_protocol_gift_100lei_raise",
        "layer": "L2 Tier 3 Lane V VAT Residual Gold",
        "file": "RoFiscal/Articles/Art269_270s1.lean",
        "extra_dependents": [
            "RoFiscal/Articles/Art297_306.lean",
            "RoFiscal/Articles/Art315s1.lean",
        ],
        "dependent": "RoFiscal/Articles/VatResidual.lean",
        "target_module": "RoFiscal.Articles.VatResidual",
        "expected_failure": "adjudicated_boundaries",
        "mode": "parameter_with_dependent",
        "old": "def protocolGiftCapBani : Nat := 10000",
        "new": "def protocolGiftCapBani : Nat := 15000",
        "description": "Raise Art. 270(8)(c) small-value protocol gift cap from 100 lei to 150 lei",
    },
    {
        "id": "M56",
        "name": "M56_vat_residual_art303_refund_floor_5000lei_raise",
        "layer": "L2 Tier 3 Lane V VAT Residual Gold",
        "file": "RoFiscal/Articles/VatResidual.lean",
        "target_module": "RoFiscal.Articles.VatResidual",
        "expected_failure": "adjudicated_boundaries",
        "mode": "single_file",
        "old": "def refundFloorBani303 : Nat := 500000",
        "new": "def refundFloorBani303 : Nat := 1000000",
        "description": "Double Art. 303(6) VAT refund request threshold from 5,000 lei to 10,000 lei",
    },
    {
        "id": "M57",
        "name": "M57_vat_residual_art310_ro_sme_395k_revert",
        "layer": "L2 Tier 3 Lane V VAT Residual Gold",
        "file": "RoFiscal/Articles/VatResidual.lean",
        "target_module": "RoFiscal.Articles.VatResidual",
        "expected_failure": "adjudicated_boundaries",
        "mode": "single_file",
        "old": "def roSmallEnterpriseCeilingBani : Nat := 39500000",
        "new": "def roSmallEnterpriseCeilingBani : Nat := 30000000",
        "description": "Revert Art. 310(1) Romanian VAT SME ceiling from 395,000 lei back to 300,000 lei",
    },
    {
        "id": "M58",
        "name": "M58_proc_sanctions_cpf_art174_interest_rate_raise",
        "layer": "L2 Tier 3 Lane S Proc & Sanctions Gold",
        "file": "RoFiscal/Procedure/ProcSanctions.lean",
        "target_module": "RoFiscal.Procedure.ProcSanctions",
        "expected_failure": "cpf_d2_to_d9",
        "mode": "single_file",
        "old": "def cpfCentralInterestRate : Rate := { num := 2, den := 10000, den_pos := by omega }",
        "new": "def cpfCentralInterestRate : Rate := { num := 3, den := 10000, den_pos := by omega }",
        "description": "Raise CPF Art. 174(5) central tax interest rate from 0.02%/day to 0.03%/day",
    },
    {
        "id": "M59",
        "name": "M59_proc_sanctions_cpf_art181_nondecl_rate_raise",
        "layer": "L2 Tier 3 Lane S Proc & Sanctions Gold",
        "file": "RoFiscal/Procedure/ProcSanctions.lean",
        "target_module": "RoFiscal.Procedure.ProcSanctions",
        "expected_failure": "cpf_d2_to_d9",
        "mode": "single_file",
        "old": "def cpfNonDeclarationPenaltyRate : Rate := { num := 8, den := 10000, den_pos := by omega }",
        "new": "def cpfNonDeclarationPenaltyRate : Rate := { num := 10, den := 10000, den_pos := by omega }",
        "description": "Raise CPF Art. 181(1) non-declaration penalty rate from 0.08%/day to 0.10%/day",
    },
    {
        "id": "M60",
        "name": "M60_proc_sanctions_legea448_art78_disability_quota_5pct",
        "layer": "L2 Tier 3 Lane S Proc & Sanctions Gold",
        "file": "RoFiscal/Procedure/ProcSanctions.lean",
        "target_module": "RoFiscal.Procedure.ProcSanctions",
        "expected_failure": "batchD_d15_to_d18",
        "mode": "single_file",
        "old": "let req : Rat := (baseCount : Rat) * (disabilityQuotaPct : Rat) / 100",
        "new": "let req : Rat := (baseCount : Rat) * 5 / 100",
        "description": "Alter Legea 448/2006 Art. 78(2) disability employment quota from 4% to 5%",
    },
    {
        "id": "M61",
        "name": "M61_cit_residual_art17_cit_16pct_drop",
        "layer": "L2 Tier 3 Lane L CIT Residual Gold",
        "file": "RoFiscal/Articles/CitResidual.lean",
        "target_module": "RoFiscal.Articles.CitResidual",
        "expected_failure": "adjudications_D7_to_D12",
        "mode": "single_file",
        "old": "def citRate16 : Rat := 16 / 100",
        "new": "def citRate16 : Rat := 15 / 100",
        "description": "Lower Art. 17 CIT rate from 16% to 15% in CitResidual",
    },
    {
        "id": "M62",
        "name": "M62_cit_residual_oug107_bonificatie_3pct_raise",
        "layer": "L2 Tier 3 Lane L CIT Residual Gold",
        "file": "RoFiscal/Articles/CitResidual.lean",
        "target_module": "RoFiscal.Articles.CitResidual",
        "expected_failure": "check_B1_to_B6_and_U1_to_U21_closed",
        "mode": "single_file",
        "old": "def bonusRate3Pct : Rat := 3 / 100",
        "new": "def bonusRate3Pct : Rat := 5 / 100",
        "description": "Alter OUG 107/2024 & OUG 89/2025 compliance bonificatie rate from 3% to 5%",
    },
    {
        "id": "M63",
        "name": "M63_cit_residual_art18_special_5pct_floor_raise",
        "layer": "L2 Tier 3 Lane L CIT Residual Gold",
        "file": "RoFiscal/Articles/CitResidual.lean",
        "target_module": "RoFiscal.Articles.CitResidual",
        "expected_failure": "adjudications_D1_to_D6",
        "mode": "single_file",
        "old": "def specialRate5 : Rat := 5 / 100",
        "new": "def specialRate5 : Rat := 6 / 100",
        "description": "Raise Art. 18 nightclubs/gambling 5% revenue floor to 6% in CitResidual",
    },
    {
        "id": "M64",
        "name": "M64_pit_ssc_art110_4_b_special_game_exemption_drop",
        "layer": "L2 Tier 3 Lane P PIT/SSC Residual Gold",
        "file": "RoFiscal/Articles/PitSscResidual.lean",
        "target_module": "RoFiscal.Articles.PitSscResidual",
        "expected_failure": "case3_B1_and_D1_to_D4_closed",
        "mode": "single_file",
        "old": "let exemptLimit : Nat := 6675000",
        "new": "let exemptLimit : Nat := 1000000",
        "description": "Lower Art. 110(4)(b) casino/poker/slot/scratch exemption threshold from 66,750 lei (6,675,000 bani) to 10,000 lei",
    },
    {
        "id": "M65",
        "name": "M65_pit_ssc_art118_5_loss_carryforward_70pct_drop",
        "layer": "L2 Tier 3 Lane P PIT/SSC Residual Gold",
        "file": "RoFiscal/Articles/Art118_123.lean",
        "target_module": "RoFiscal.Articles.Art118_123",
        "expected_failure": "art118_123_checks",
        "mode": "single_file",
        "old": "def lossCarryforwardCapRate : Rate := { num := 70, den := 100, den_pos := by omega }",
        "new": "def lossCarryforwardCapRate : Rate := { num := 50, den := 100, den_pos := by omega }",
        "description": "Lower Art. 118(5) annual loss carry-forward ceiling from 70% to 50% in Art118_123",
    },
    {
        "id": "M66",
        "name": "M66_pit_ssc_legea202_2026_cei_2027_gate_bypass",
        "layer": "L2 Tier 3 Lane P PIT/SSC Residual Gold",
        "file": "RoFiscal/Articles/PitSscResidual.lean",
        "target_module": "RoFiscal.Articles.PitSscResidual",
        "expected_failure": "cei_strictly_blocked_before_2027",
        "mode": "single_file",
        "old": "def law202_2026_effDay : Day := ymd 2027 1 1",
        "new": "def law202_2026_effDay : Day := ymd 2026 1 1",
        "description": "Shift Legea 202/2026 CEI effective date from 2027-01-01 back to 2026-01-01 bypassing pre-2027 gate",
    },
    {
        "id": "M67",
        "name": "M67_parameters_minimum_wage_from_july_2026",
        "layer": "Parameters (generated schedule)",
        "file": "RoFiscal/Parameters/Payroll.lean",
        "extra_dependents": [
            "RoFiscal/Articles/Art135_150_Cas.lean",
            "RoFiscal/Articles/Art76.lean",
            "RoFiscal/Articles/Art78_82.lean",
            "RoFiscal/Articles/Art146.lean",
        ],
        "dependent": "RoFiscal/Calculations/Payslip.lean",
        "target_module": "RoFiscal.Calculations.Payslip",
        "expected_failure": "generalMinimumWageBani_eq",
        "mode": "parameter_with_dependent",
        "old": "value := 432500",
        "new": "value := 432600",
        "description": "Raise the minimum wage in force from 1 July 2026, and so in 2027, from 4,325 to 4,326 lei in the generated parameter module",
    },
]


def run_mutation_suite(lean_files: list[Path], mutants: list[dict[str, Any]] = MUTANTS) -> dict[str, Any]:
    before_hashes = snapshot_lean_hashes(lean_files)
    modes = {spec["mode"] for spec in mutants}
    lean_cmd, lean_env = resolve_direct_lean()

    m2_control_ok = "combined_money_rounding" not in modes
    m2_control_sec = 0.0
    m14_control_ok = "combined_resolve_census13" not in modes
    m14_control_sec = 0.0
    parameter_controls: dict[str, bool] = {}
    results_by_index: list[dict[str, Any] | None] = [None] * len(mutants)

    with tempfile.TemporaryDirectory(prefix="rofiscal_mutants_") as tmpdir:
        tmp_path = Path(tmpdir)

        def compiles(name: str, src: str) -> tuple[bool, float]:
            path = tmp_path / f"{name}.lean"
            path.write_text(src, encoding="utf-8")
            started = time.monotonic()
            proc = subprocess.run(
                [*lean_cmd, str(path)],
                cwd=LEAN_DIR,
                env=lean_env,
                capture_output=True,
                text=True,
            )
            return proc.returncode == 0, round(time.monotonic() - started, 3)

        money_orig = (LEAN_DIR / "RoFiscal/Core/Money.lean").read_text(encoding="utf-8")
        rounding_orig = (LEAN_DIR / "RoFiscal/Articles/Art58_72s1.lean").read_text(encoding="utf-8")
        resolve_orig = (LEAN_DIR / "RoFiscal/Resolve/Resolve.lean").read_text(encoding="utf-8")
        census13_orig = (LEAN_DIR / "RoFiscal/Resolve/Census13.lean").read_text(encoding="utf-8")

        def _module_name(rel_path: str) -> str:
            return "RoFiscal." + rel_path.removeprefix("RoFiscal/").removesuffix(".lean").replace("/", ".")

        def parameter_source(spec: dict[str, Any], parameter_src: str) -> str:
            module = _module_name(spec["file"])
            extras = [
                (_module_name(rel), (LEAN_DIR / rel).read_text(encoding="utf-8"))
                for rel in spec.get("extra_dependents", [])
            ]
            dependent_src = (LEAN_DIR / spec["dependent"]).read_text(encoding="utf-8")
            return build_parameter_with_dependent_source(parameter_src, dependent_src, module, extras)

        # Build all positive controls and mutant jobs up front so every task runs in one pool, heaviest first.
        jobs: list[tuple[int, str, Any]] = []

        if "combined_money_rounding" in modes:
            src = build_combined_money_rounding_source(money_orig, rounding_orig)
            jobs.append((len(src), "m2_control", ("M2_control_unmutated", src)))

        if "combined_resolve_census13" in modes:
            src = build_combined_resolve_census13_source(resolve_orig, census13_orig)
            jobs.append((len(src), "m14_control", ("M14_control_unmutated", src)))

        seen_pairs: list[str] = []
        for spec in mutants:
            if spec["mode"] == "parameter_with_dependent":
                pair = f"{spec['file']} + {spec['dependent']}"
                if pair not in seen_pairs:
                    seen_pairs.append(pair)
                    unmutated = (LEAN_DIR / spec["file"]).read_text(encoding="utf-8")
                    src = parameter_source(spec, unmutated)
                    jobs.append((len(src), "param_control", (pair, f"{spec['id']}_control_unmutated", src)))

        for idx, spec in enumerate(mutants):
            src_path = LEAN_DIR / spec["file"]
            orig_text = src_path.read_text(encoding="utf-8")
            occurrences = orig_text.count(spec["old"])
            if occurrences != 1:
                results_by_index[idx] = {
                    "id": spec["id"],
                    "name": spec["name"],
                    "layer": spec["layer"],
                    "file": spec["file"],
                    "target_module": spec["target_module"],
                    "expected_failure": spec["expected_failure"],
                    "expected_failure_hit": False,
                    "description": spec["description"],
                    "pattern_occurrences": occurrences,
                    "killed": False,
                    "exit_code": -1,
                    "duration_seconds": 0.0,
                    "first_error": f"Pattern occurrence mismatch: expected 1, found {occurrences}",
                    "error_count": 1,
                }
                continue

            mutated_text = orig_text.replace(spec["old"], spec["new"], 1)
            if spec["mode"] == "combined_money_rounding":
                run_src = build_combined_money_rounding_source(mutated_text, rounding_orig)
            elif spec["mode"] == "combined_resolve_census13":
                run_src = build_combined_resolve_census13_source(mutated_text, census13_orig)
            elif spec["mode"] == "parameter_with_dependent":
                run_src = parameter_source(spec, mutated_text)
            else:
                run_src = mutated_text
            jobs.append((len(run_src), "mutant", (idx, spec, occurrences, run_src)))

        def _execute_job(job: tuple[int, str, Any]) -> tuple[str, Any]:
            _, kind, payload = job
            if kind == "m2_control":
                name, src = payload
                return kind, compiles(name, src)
            if kind == "m14_control":
                name, src = payload
                return kind, compiles(name, src)
            if kind == "param_control":
                pair, name, src = payload
                ok, _ = compiles(name, src)
                return kind, (pair, ok)

            idx, spec, occurrences, run_src = payload
            mut_file = tmp_path / f"{spec['name']}.lean"
            mut_file.write_text(run_src, encoding="utf-8")

            tm0 = time.monotonic()
            proc = subprocess.run(
                [*lean_cmd, str(mut_file)],
                cwd=LEAN_DIR,
                env=lean_env,
                capture_output=True,
                text=True,
            )
            dur = round(time.monotonic() - tm0, 3)

            combined_out = (proc.stdout + "\n" + proc.stderr).splitlines()
            err_lines = [line.strip() for line in combined_out if "error:" in line]
            killed = proc.returncode != 0 and len(err_lines) > 0

            mut_lines = run_src.splitlines()
            failing_theorems: list[str] = []
            line_num_re = re.compile(r":(\d+):\d+:\s*error:")
            for el in err_lines:
                m_ln = line_num_re.search(el)
                if m_ln:
                    err_ln = int(m_ln.group(1))
                    for back in range(err_ln - 1, max(-1, err_ln - 500), -1):
                        if back < len(mut_lines):
                            mt = re.match(
                                r"^\s*(?:private\s+|protected\s+)?theorem\s+([A-Za-z0-9_.']+)",
                                mut_lines[back],
                            )
                            if mt:
                                tname = mt.group(1)
                                if tname not in failing_theorems:
                                    failing_theorems.append(tname)
                                break

            expected_failure_hit = spec["expected_failure"] in failing_theorems
            return kind, (
                idx,
                {
                    "id": spec["id"],
                    "name": spec["name"],
                    "layer": spec["layer"],
                    "file": spec["file"],
                    "target_module": spec["target_module"],
                    "expected_failure": spec["expected_failure"],
                    "expected_failure_hit": expected_failure_hit,
                    "description": spec["description"],
                    "pattern_occurrences": occurrences,
                    "killed": killed,
                    "exit_code": proc.returncode,
                    "duration_seconds": dur,
                    "error_count": len(err_lines),
                    "failing_theorems": failing_theorems,
                    "first_error": err_lines[0].removeprefix(f"{tmp_path}{os.sep}") if err_lines else "",
                },
            )

        jobs.sort(key=lambda item: item[0], reverse=True)
        max_workers = max(1, min(8, os.cpu_count() or 6))
        param_results: dict[str, bool] = {}
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            for kind, outcome in pool.map(_execute_job, jobs):
                if kind == "m2_control":
                    m2_control_ok, m2_control_sec = outcome
                elif kind == "m14_control":
                    m14_control_ok, m14_control_sec = outcome
                elif kind == "param_control":
                    pair, ok = outcome
                    param_results[pair] = ok
                else:
                    idx, result_row = outcome
                    results_by_index[idx] = result_row

        parameter_controls = {pair: param_results[pair] for pair in seen_pairs}
        results: list[dict[str, Any]] = [r for r in results_by_index if r is not None]

    after_hashes = snapshot_lean_hashes(lean_files)
    hashes_unchanged = before_hashes == after_hashes
    drifted_files = [
        k for k in sorted(set(before_hashes) | set(after_hashes)) if before_hashes.get(k) != after_hashes.get(k)
    ]

    expected_total = len(mutants)
    killed_count = sum(1 for r in results if r["killed"])
    expected_hit_count = sum(1 for r in results if r.get("expected_failure_hit"))
    all_killed = len(results) == expected_total and killed_count == expected_total
    all_expected_hit = len(results) == expected_total and expected_hit_count == expected_total

    return {
        "passed": all_killed and all_expected_hit and m2_control_ok and m14_control_ok
        and all(parameter_controls.values()) and hashes_unchanged,
        "total_mutants": len(results),
        "killed_count": killed_count,
        "expected_failure_hit_count": expected_hit_count,
        "all_mutants_killed": all_killed,
        "all_expected_failures_hit": all_expected_hit,
        "m2_unmutated_control_passed": m2_control_ok,
        "m2_unmutated_control_seconds": m2_control_sec,
        "m14_unmutated_control_passed": m14_control_ok,
        "m14_unmutated_control_seconds": m14_control_sec,
        "parameter_unmutated_controls_passed": parameter_controls,
        "source_files_sha256_unchanged": hashes_unchanged,
        "source_files_checked_count": len(after_hashes),
        "drifted_files": drifted_files,
        "mutants": results,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="RoFiscal Phase 4 full-estate audit and statutory mutation gate.")
    parser.add_argument(
        "--report-out",
        type=Path,
        default=OUT_REPORT,
        help="Path to write full audit JSON report (default: reports/full_audit_report.json).",
    )
    parser.add_argument(
        "--mutant",
        action="append",
        default=[],
        metavar="ID",
        help="Run only the mutation suite for these mutant IDs, print each result and write no report.",
    )
    args = parser.parse_args()
    out_report: Path = args.report_out.resolve()

    if args.mutant:
        chosen = [spec for spec in MUTANTS if spec["id"] in args.mutant]
        if len(chosen) != len(set(args.mutant)):
            parser.error(f"unknown mutant ID among {args.mutant}")
        res = run_mutation_suite(lean_files(), chosen)
        print(json.dumps({key: value for key, value in res.items() if key != "mutants"}, indent=2))
        for m in res["mutants"]:
            print(
                f"{m['id']} killed={m['killed']} expected_hit={m['expected_failure_hit']} "
                f"caught by: {', '.join(m.get('failing_theorems', [])) or '(compile error)'} | {m['first_error']}"
            )
        sys.exit(0 if res["passed"] else 1)

    started_at = datetime.now(timezone.utc).isoformat()
    t_total = time.monotonic()

    files = lean_files()
    print(f"=== Phase 4 Full Audit & {len(MUTANTS)}-Mutant Statutory Mutation Gate ({len(files)} .lean files) ===")

    print("1/5 Scanning all .lean files for forbidden proof escapes...")
    forbidden_res = audit_forbidden_tokens(files)
    print(
        f"    Files scanned: {forbidden_res['files_scanned_count']} | "
        f"Hits: {forbidden_res['hit_count']} | PASS={forbidden_res['passed']}"
    )

    print("2/5 Running `lake build` + independent `lake env leanchecker RoFiscal`...")
    build_res = run_build_and_leanchecker()
    print(
        f"    lake build exit={build_res['lake_build']['exit_code']} ({build_res['lake_build']['duration_seconds']}s) | "
        f"leanchecker exit={build_res['leanchecker_RoFiscal']['exit_code']} "
        f"({build_res['leanchecker_RoFiscal']['duration_seconds']}s) | PASS={build_res['passed']}"
    )

    print("3/5 Enumerating ALL exported theorems and verifying `#print axioms`...")
    axioms_res = audit_all_theorems_axioms(files)
    print(
        f"    Exported: {axioms_res['total_exported_theorems']} | "
        f"Private: {axioms_res['total_private_theorems']} | "
        f"Verified via #print axioms: {axioms_res['verified_via_print_axioms']} "
        f"({axioms_res['duration_seconds']}s)"
    )
    print(
        f"    Distinct axioms: {axioms_res['distinct_axioms_used']} | "
        f"Disallowed: {len(axioms_res['disallowed_axioms_found'])} | PASS={axioms_res['passed']}"
    )

    print("4/5 Running end-to-end provenance & data gates (roundtrip, triage quotes, OUG CI simulation, legislative_ci --verify-local)...")
    data_res = run_provenance_and_data_gates()
    print(
        f"    roundtrip={data_res['verify_roundtrip']['passed']} | "
        f"triage_quotes={data_res['verify_triage_quotes']['passed']} | "
        f"legislative_ci_sim={data_res['legislative_ci_simulate_oug']['passed']} | "
        f"legislative_ci_verify_local={data_res['legislative_ci_verify_local']['passed']} | "
        f"PASS={data_res['passed']}"
    )

    print(f"5/5 Running non-destructive {len(MUTANTS)}-mutant statutory mutation suite...")
    mut_res = run_mutation_suite(files)
    print(
        f"    M2 unmutated control: PASS={mut_res['m2_unmutated_control_passed']} "
        f"({mut_res['m2_unmutated_control_seconds']}s) | "
        f"M14 unmutated control: PASS={mut_res['m14_unmutated_control_passed']} "
        f"({mut_res['m14_unmutated_control_seconds']}s)"
    )
    for m in mut_res["mutants"]:
        thms = ", ".join(m.get("failing_theorems", [])[:3]) or "(compile error)"
        print(
            f"    {m['id']} [{m['layer']}] killed={m['killed']} expected_hit={m.get('expected_failure_hit')} "
            f"({m['duration_seconds']}s) | target={m['expected_failure']} | caught by: {thms}"
        )
    print(
        f"    Mutants killed: {mut_res['killed_count']}/{mut_res['total_mutants']} | "
        f"Source SHA-256 unchanged: {mut_res['source_files_sha256_unchanged']} | "
        f"PASS={mut_res['passed']}"
    )

    all_passed = (
        forbidden_res["passed"]
        and build_res["passed"]
        and axioms_res["passed"]
        and data_res["passed"]
        and mut_res["passed"]
    )

    total_sec = round(time.monotonic() - t_total, 3)
    toolchain = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()

    report: dict[str, Any] = {
        "audit_version": "phase4_full_audit_v1",
        "timestamp_utc": started_at,
        "toolchain": toolchain,
        "total_duration_seconds": total_sec,
        "all_passed": all_passed,
        "gates": {
            "1_forbidden_token_scan": forbidden_res,
            "2_build_and_leanchecker": build_res,
            "3_exported_theorems_and_axioms": axioms_res,
            "4_provenance_and_data_gates": data_res,
            "5_statutory_mutation_suite": mut_res,
        },
    }

    out_report.parent.mkdir(parents=True, exist_ok=True)
    out_report.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"\nSaved {out_report} in {total_sec}s. ALL GATES PASSED: {all_passed}")

    if not all_passed:
        print(f"AUDIT FAILED — see failed gate details in {out_report}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
