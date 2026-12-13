#!/usr/bin/env python3
"""Audit the LiebSolvable continuous Lean 4 source and replay closed proof terms in four independent kernels."""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PACKAGE = "LiebSolvable"
VERSION = "4.35.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"(?:\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern)\b|set_option\s+linter\.)"
)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
EMPTY = re.compile(r"'([^']+)' does not depend on any axioms")
TOOLS = ("lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")

HEADLINE_THEOREMS = [
    "LiebSolvable.lieb_block_permanent_sum",
    "LiebSolvable.lieb_block_permanent_finset",
    "LiebSolvable.marcus_permanent_ineq",
    "LiebSolvable.hasPropertyP_of_le",
    "LiebSolvable.hasPropertyP_directProduct",
    "LiebSolvable.hasPropertyP_of_correlation",
    "LiebSolvable.hasPropertyP_S1",
    "LiebSolvable.hasPropertyP_S2",
    "LiebSolvable.cycle_permanent_ge",
    "LiebSolvable.hasPropertyP_semiregular",
    "LiebSolvable.hasPropertyP_abelian_transitive",
    "LiebSolvable.first_order_fock_cut",
    "LiebSolvable.hasPropertyP_congr_equiv",
    "LiebSolvable.hasPropertyP_wreath_S1",
    "LiebSolvable.hasPropertyP_wreath_step",
    "LiebSolvable.hasPropertyP_wreath_induction",
    "LiebSolvable.hasPropertyP_wreath_S2",
    "LiebSolvable.hasPropertyP_wreath_S3",
    "LiebSolvable.hasPropertyP_wreath_S4",
    "LiebSolvable.s2WrS4_ordered_minorant",
    "LiebSolvable.s2WrS4_main_minorant",
    "LiebSolvable.hasPropertyP_s2WrS4",
    "LiebSolvable.hasPropertyP_S3",
    "LiebSolvable.fourierBlock_S4_of_singular_correlation",
    "LiebSolvable.posSemidef_S4_of_singular_correlation",
    "LiebSolvable.fourierBlock_match22_le_permanent",
    "LiebSolvable.fourierBlock_stdSign211_le_permanent",
    "LiebSolvable.fourierBlock_std31_le_permanent_of_complement",
    "LiebSolvable.fourierBlock_std31_le_permanent_of_singular_ge3",
    "LiebSolvable.hasPropertyP_S4_of_std31_window",
    "LiebSolvable.piece1_coordDeficit_posSemidef",
    "LiebSolvable.piece2_interiorA_posSemidef",
    "LiebSolvable.piece3a_coordDeficit_posSemidef",
    "LiebSolvable.piece3_spectral_dichotomy",
    "LiebSolvable.piece3b_krem_posSemidef",
    "LiebSolvable.std31_window_posSemidef",
    "LiebSolvable.hasPropertyP_S4",
    "LiebSolvable.hasPropertyP_A4",
    "LiebSolvable.hasPropertyP_S4_wreath_S2",
    "LiebSolvable.hasPropertyP_S4_wreath_S3",
    "LiebSolvable.hasPropertyP_S4_wreath_S4",
    "LiebSolvable.hasPropertyP_S3_wreath_S4",
]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def strip_lean_comments(text: str) -> str:
    out = []
    i, n, depth = 0, len(text), 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth == 0 and not in_str:
            if ch == "/" and nxt == "-":
                depth = 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    i += 1
                continue
            if ch == '"':
                in_str = True
                out.append(ch)
                i += 1
                continue
            out.append(ch)
            i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
    return "".join(out)


def checked(cmd, env, *, stdin=None):
    proc = subprocess.run(
        cmd,
        cwd=ROOT,
        env=env,
        input=stdin,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    require(proc.returncode == 0, f"{cmd[0]} exited {proc.returncode}:\n{proc.stdout[-7000:]}")
    return proc.stdout


def source_audit():
    files = sorted(
        p
        for p in ROOT.rglob("*.lean")
        if not {".lake", ".git", "_refs"}.intersection(p.relative_to(ROOT).parts)
    )
    require(files, "No .lean files found")
    counts, digests, findings = {}, {}, []
    for path in files:
        raw = path.read_text(encoding="utf-8")
        lines = raw.splitlines()
        cleaned = strip_lean_comments(raw).splitlines()
        name = str(path.relative_to(ROOT))
        counts[name] = len(lines)
        digests[name] = sha256(path)
        for number, code_line in enumerate(cleaned, 1):
            if FORBIDDEN.search(code_line):
                findings.append(f"{name}:{number}: {lines[number - 1].strip()}")
    require(not findings, "\n".join(findings))
    require(
        (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
        "Unexpected Lean toolchain pin",
    )
    return {
        "file_count": len(files),
        "total_lines": sum(counts.values()),
        "per_file_lines": counts,
        "source_sha256": digests,
        "forbidden_constructs": 0,
    }


def check_axioms(lake, env):
    lean = [lake, "env", "lean", "--stdin"]
    targets = list(HEADLINE_THEOREMS)
    query = f"import {PACKAGE}\n" + "".join(f"#print axioms {t}\n" for t in targets)
    output = checked(lean, env, stdin=query)
    found = {n: [] for n in EMPTY.findall(output)}
    for n, raw in AXIOMS.findall(output):
        found[n] = sorted(v.strip() for v in raw.split(",") if v.strip())
    require(set(targets) == set(found), f"Axiom output mismatch: missing={set(targets) - set(found)}")
    for name, values in found.items():
        require(set(values) <= ALLOWED, f"Unpermitted axioms for {name}: {values}")
    return targets, found, output


def inspect_export(path: Path, targets: set[str]):
    names, found, assumptions = {0: ""}, set(), set()
    counts = Counter()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["lean"]["version"] == VERSION, "Wrong compiler version in proof export")
        lines = 1
        for raw in stream:
            lines += 1
            digest.update(raw)
            row = json.loads(raw)
            if "in" in row:
                part = row.get("str") or row["num"]
                atom = part["str"] if "str" in part else str(part["i"])
                parent = names[part["pre"]]
                names[row["in"]] = f"{parent}.{atom}" if parent else atom
            elif "inductive" in row:
                for key in ("types", "ctors", "recs"):
                    counts[key] += len(row["inductive"][key])
            elif "il" not in row and "ie" not in row:
                kind, decl = next(iter(row.items()))
                require(kind in ("def", "thm", "axiom", "opaque", "quot"), f"Unknown declaration category {kind}")
                counts[kind] += 1
                name = names[decl["name"]]
                if kind == "axiom":
                    require(name in ALLOWED, "Unpermitted export assumption " + name)
                    assumptions.add(name)
                if name in targets:
                    require(
                        kind == "thm" and "type" in decl and "value" in decl,
                        f"{name} is missing an exported theorem type or proof",
                    )
                    found.add(name)
    require(found == targets, f"Missing exported proofs: {sorted(targets - found)}")
    return {
        "lean_version": VERSION,
        "lean_githash": meta["lean"]["githash"],
        "exporter": meta["exporter"],
        "format": meta["format"],
        "bytes": path.stat().st_size,
        "lines": lines,
        "sha256": digest.hexdigest(),
        "axioms": sorted(assumptions),
        "targets": sorted(found),
        "decl_counts": dict(counts),
        "total_exported_decls": sum(counts.values()),
    }


def elapsed(t):
    return round(time.monotonic() - t, 2)


def replay(label, cmd, env):
    print(f"Replaying {label} ...", flush=True)
    started = time.monotonic()
    output = checked(cmd, env)
    print(f"  PASS {label} ({elapsed(started):.2f}s)", flush=True)
    return {"exit_code": 0, "seconds": elapsed(started), "output": output.strip()}


def write_json_atomic(path: Path, data: dict):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as dest:
        json.dump(data, dest, indent=2, sort_keys=True)
        dest.write("\n")
    Path(dest.name).replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-build", action="store_true", help="Assume lake --wfail build already succeeded.")
    parser.add_argument("--fresh", action="store_true", help="Also run lake env leanchecker --fresh LiebSolvable.")
    parser.add_argument("--parallel-kernels", action="store_true", help="Run independent kernel replays in parallel.")
    parser.add_argument("--threads", type=int, default=3, help="Rust nanoda_bin checker threads.")
    parser.add_argument("--json-out", type=Path, default=ROOT / "lean_audit_report.json")
    parser.add_argument("--nanoda-out", type=Path, default=ROOT / "nanoda_report.txt")
    parser.add_argument("--axioms-out", type=Path, default=ROOT / "axioms_report.txt")
    parser.add_argument("--leanchecker-out", type=Path, default=ROOT / "leanchecker_report.txt")
    parser.add_argument("--paranoid-out", type=Path, default=ROOT / "leanchecker_paranoid_report.txt")
    parser.add_argument("--archive", type=Path, default=ROOT / "lieb_solvable_continuous_export.ndjson.gz")
    args = parser.parse_args()
    require(args.threads > 0, "Thread count must be positive")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    started = time.monotonic()

    report = source_audit()
    print(f"Source audit passed for {report['file_count']} files, {report['total_lines']} lines.", flush=True)

    env = dict(os.environ)
    elan = Path(env.get("ELAN_HOME") or Path.home() / ".elan")
    env["PATH"] = (
        str(elan / "toolchains" / f"leanprover--lean4---v{VERSION}" / "bin")
        + os.pathsep
        + str(elan / "bin")
        + os.pathsep
        + env.get("PATH", "")
    )
    lake = shutil.which("lake", path=env["PATH"])
    require(lake, "Lake was not found")
    bins = {}
    for name in TOOLS:
        resolved = checked([lake, "env", "sh", "-c", 'command -v "$1"', "sh", name], env).strip()
        require(resolved and Path(resolved).is_file(), "Missing binary " + name)
        bins[name] = resolved

    if not args.skip_build:
        t = time.monotonic()
        checked([lake, "--wfail", "build", PACKAGE], env)
        report["build"] = {"exit_code": 0, "warnings": 0, "seconds": elapsed(t)}
    else:
        report["build"] = {"exit_code": 0, "warnings": 0, "note": "verified by prior lake --wfail build"}

    targets, axioms, axioms_text = check_axioms(lake, env)
    args.axioms_out.write_text(axioms_text, encoding="utf-8")
    report.update(axioms=axioms, headline_theorems_verified=targets, headline_theorem_count=len(targets))
    print(f"Axiom checks passed for all {len(targets)} headline theorems.", flush=True)

    with tempfile.TemporaryDirectory(prefix="lieb-p1-audit-") as tmp:
        export = Path(tmp) / "lieb_solvable_continuous_export.ndjson"
        t = time.monotonic()
        with export.open("wb") as out:
            subprocess.run(
                [lake, "env", bins["leanexport"], PACKAGE, "--", *targets],
                cwd=ROOT,
                env=env,
                stdout=out,
                check=True,
            )
        report["export"] = inspect_export(export, set(targets))
        report["export"]["seconds"] = elapsed(t)
        print(
            f"Checked proof export {report['export']['sha256']} "
            f"({report['export']['total_exported_decls']} decls, {report['export']['bytes']} bytes).",
            flush=True,
        )

        config = Path(tmp) / "nanoda.json"
        config.write_text(
            json.dumps(
                {
                    "export_file_path": str(export),
                    "permitted_axioms": sorted(ALLOWED),
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "pp_to_stdout": True,
                    "print_success_message": True,
                    "num_threads": args.threads,
                }
            )
        )

        if args.archive:
            print(f"Compressing export archive to {args.archive} ...", flush=True)
            t_arc = time.monotonic()
            args.archive.parent.mkdir(parents=True, exist_ok=True)
            with export.open("rb") as src, args.archive.open("wb") as dest:
                with gzip.GzipFile(filename="", mode="wb", fileobj=dest, mtime=0) as compressed:
                    shutil.copyfileobj(src, compressed)
            report["archive_sha256"] = sha256(args.archive)
            report["archive_bytes"] = args.archive.stat().st_size
            print(f"  Archive ready ({report['archive_bytes']} bytes, {elapsed(t_arc):.2f}s)", flush=True)

        jobs = {
            "leanchecker_env": ("lake env leanchecker LiebSolvable", [lake, "env", "leanchecker", PACKAGE]),
            "leanchecker_from_export": ("leanchecker --from-export", [bins["leanchecker"], "--from-export", str(export)]),
            "leanchecker-paranoid_from_export": (
                "leanchecker-paranoid --from-export",
                [bins["leanchecker-paranoid"], "--from-export", str(export)],
            ),
            "nanoda_bin": ("Rust nanoda_bin", [bins["nanoda_bin"], str(config)]),
        }

        results = {}
        if args.parallel_kernels:
            with ThreadPoolExecutor(max_workers=4) as pool:
                futs = {k: pool.submit(replay, label, cmd, env) for k, (label, cmd) in jobs.items()}
                for k, fut in futs.items():
                    results[k] = fut.result()
        else:
            for k, (label, cmd) in jobs.items():
                results[k] = replay(label, cmd, env)

        lc_env = results["leanchecker_env"]
        lc_exp = results["leanchecker_from_export"]
        lcp = results["leanchecker-paranoid_from_export"]
        nanoda = results["nanoda_bin"]

        match = re.search(r"^Checked (\d+) declarations with no errors\s*$", nanoda["output"], re.MULTILINE)
        require(match, "Rust checker did not report its successful declaration count")
        count = int(match[1])
        require(
            count == report["export"]["total_exported_decls"],
            f"Rust declaration count {count} disagrees with NDJSON inventory {report['export']['total_exported_decls']}",
        )
        nanoda.update(declarations=count, errors=0, threads=args.threads)

        report["leanchecker_env"] = lc_env
        report["leanchecker_from_export"] = lc_exp
        report["leanchecker-paranoid_from_export"] = lcp
        report["nanoda_bin"] = nanoda

        lc_lines = [
            "LiebSolvable (Continuous) leanchecker Verification Report",
            "=========================================================",
            f"Lean version: {VERSION}",
            f"Export SHA-256: {report['export']['sha256']}",
            f"lake env leanchecker LiebSolvable: PASS ({lc_env['seconds']}s) {lc_env['output']}",
            f"leanchecker --from-export: PASS ({lc_exp['seconds']}s) {lc_exp['output']}",
        ]
        args.leanchecker_out.write_text("\n".join(lc_lines) + "\n", encoding="utf-8")

        args.paranoid_out.write_text(
            "LiebSolvable (Continuous) leanchecker-paranoid Verification Report\n"
            "==================================================================\n"
            f"Lean version: {VERSION}\n"
            f"Export SHA-256: {report['export']['sha256']}\n"
            f"leanchecker-paranoid --from-export: PASS ({lcp['seconds']}s)\n"
            f"Output: {lcp['output']}\n",
            encoding="utf-8",
        )

        args.nanoda_out.write_text(
            "LiebSolvable (Continuous) Quadruple-Kernel & nanoda_bin Verification Report\n"
            "===========================================================================\n"
            f"Lean version: {VERSION}\n"
            f"Export SHA-256: {report['export']['sha256']}\n"
            f"Exported headline theorems: {len(targets)}\n"
            f"Exported axioms: {', '.join(report['export']['axioms'])}\n"
            f"Total exported declarations: {count}\n"
            f"lake env leanchecker LiebSolvable: PASS ({lc_env['seconds']}s)\n"
            f"leanchecker --from-export: PASS ({lc_exp['seconds']}s)\n"
            f"leanchecker-paranoid --from-export: PASS ({lcp['seconds']}s)\n"
            f"nanoda_bin ({args.threads} threads): PASS ({nanoda['seconds']}s) — {nanoda['output']}\n",
            encoding="utf-8",
        )

        # Persist 4/4 report immediately before optional --fresh check
        report["elapsed_seconds"] = elapsed(started)
        write_json_atomic(args.json_out, report)

        if args.fresh:
            lc_fresh = replay(
                "lake env leanchecker --fresh LiebSolvable",
                [lake, "env", "leanchecker", "--fresh", PACKAGE],
                env,
            )
            report["leanchecker_fresh"] = lc_fresh
            lc_lines.append(f"lake env leanchecker --fresh LiebSolvable: PASS ({lc_fresh['seconds']}s) {lc_fresh['output']}")
            args.leanchecker_out.write_text("\n".join(lc_lines) + "\n", encoding="utf-8")
            report["elapsed_seconds"] = elapsed(started)
            write_json_atomic(args.json_out, report)

    print(
        f"ALL 4 KERNELS PASSED! Rust nanoda_bin checked {count} declarations with 0 errors in {nanoda['seconds']}s.",
        flush=True,
    )


if __name__ == "__main__":
    main()
