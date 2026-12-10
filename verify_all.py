#!/usr/bin/env python3
"""Unified standalone verifier suite for:
  'Lieb's Permanental Dominance Conjecture for All Solvable Subgroups of Symmetric Groups'

Runs all six exact pure-Python-standard-library certificate modules:
  1. verifiers/verify_s2_wr_s4_exact.py           (Sec 3: box-free S_2 wr S_4 constants + diagnostics)
  2. verifiers/verify_frame_induction.py          (Sec 4: frame-operator induction + S_3 witness)
  3. verifiers/verify_affine8_affine9.py          (Sec 5: AGammaL(1,8) 19/25 & AGL(2,3) 23/25)
  4. verifiers/verify_grid_and_wreath_intervals.py (Sec 6: G(16,10), S_2 wr AGammaL(1,8), S_2 wr AGL(2,3))
  5. verifiers/verify_solvable_census.py          (Sec 7: <512 census, covers, 12 row-routing, tetrahedron)
  6. verifiers/verify_90_row_ledger.py            (Sec 2 & 7: large-degree cutoffs + 90/90 closure ledger)

Enforces zero AST Assert nodes across every Python file in the repository so that
`python3 -I -B verify_all.py` and `python3 -O -I -B verify_all.py` produce byte-identical output.
"""
import argparse
import ast
import sys
from pathlib import Path

_ROOT = str(Path(__file__).resolve().parent)
if _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

from verifiers import (
    verify_90_row_ledger,
    verify_affine8_affine9,
    verify_frame_induction,
    verify_grid_and_wreath_intervals,
    verify_s2_wr_s4_exact,
    verify_solvable_census,
)


def check(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def audit_zero_asserts(repo_root):
    py_files = sorted(repo_root.rglob("*.py"))
    check(len(py_files) >= 7, ("unexpected Python file count", len(py_files)))
    for path in py_files:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        check(not asserts, f"Forbidden AST Assert node(s) in {path.relative_to(repo_root)}: lines {asserts}")
    print(f"PASS AST Assert audit: {len(py_files)} Python files checked, 0 Assert nodes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path, help="optional directory containing pinned gps1.g and gps2.g")
    parser.add_argument("--lavi-archive", type=Path, help="optional Lavi Zenodo ZIP supplement")
    parser.add_argument("--gap-bin", help="optional GAP binary path for live PrimGrp cross-check")
    parser.add_argument("--verbose", action="store_true", help="print detailed 90-row breakdown")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent
    audit_zero_asserts(repo_root)

    print("=== [1/6] S_2 wr S_4 box-free proof constants & exact instance diagnostics ===")
    verify_s2_wr_s4_exact.run_all()

    print("=== [2/6] Frame-operator induction thresholds & S_3 vector-state witness ===")
    verify_frame_induction.run_all()

    print("=== [3/6] Real-orbit P_3-forest certificates for AGammaL(1,8) and AGL(2,3) ===")
    verify_affine8_affine9.run_all()

    print("=== [4/6] Rank-2 plane projection & 17+9+43 interval covers (G(16,10), S_2 wr affine) ===")
    verify_grid_and_wreath_intervals.run_all()

    print("=== [5/6] Solvable primitive census (<512), 8 block covers & 12 row-routing certificates ===")
    verify_solvable_census.run_all(catalog=args.catalog, lavi_archive=args.lavi_archive, verbose=args.verbose)

    print("=== [6/6] Large-degree cutoffs & complete 90-row closure ledger ===")
    verify_90_row_ledger.run_all(gap_bin=args.gap_bin, verbose=args.verbose)

    print("100% PASS — ALL 6 MODULES VERIFIED (0 AST Assert nodes, 90/90 rows closed)")


if __name__ == "__main__":
    main()
