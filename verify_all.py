#!/usr/bin/env python3
"""Unified standalone verifier suite for:
  'Lieb's Permanental Dominance Conjecture for All Solvable Subgroups of Symmetric Groups'

Runs all seven exact pure-Python-standard-library certificate modules:
  1. verifiers/verify_ps4_hwin_master.py          (Sec 3: self-contained P(S_4) W_4 4-piece closure)
  2. verifiers/verify_s2_wr_s4_exact.py           (Sec 4: box-free S_2 wr S_4 constants + diagnostics)
  3. verifiers/verify_frame_induction.py          (Sec 5: frame-operator induction + S_3 witness)
  4. verifiers/verify_affine8_affine9.py          (Sec 6: AGammaL(1,8) 19/25 & AGL(2,3) 23/25)
  5. verifiers/verify_grid_and_wreath_intervals.py (Sec 7: G(16,10), S_2 wr AGammaL(1,8), S_2 wr AGL(2,3))
  6. verifiers/verify_solvable_census.py          (Sec 8: <512 census, covers, 12 row-routing, tetrahedron)
  7. verifiers/verify_90_row_ledger.py            (Sec 2 & 8: large-degree cutoffs + 90/90 closure ledger)

Enforces zero AST Assert nodes across every Python file in the repository so that
`python3 -W error -I -B verify_all.py` and `python3 -W error -O -I -B verify_all.py`
produce byte-identical passing output.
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
    verify_ps4_hwin_master,
    verify_s2_wr_s4_exact,
    verify_solvable_census,
)


def check(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def audit_zero_asserts(repo_root):
    py_files = sorted(
        p for p in repo_root.rglob("*.py")
        if ".lake" not in p.relative_to(repo_root).parts
    )
    check(len(py_files) >= 10, ("unexpected Python file count", len(py_files)))
    for path in py_files:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        check(not asserts, f"Forbidden AST Assert node(s) in {path.relative_to(repo_root)}: lines {asserts}")
    print(f"PASS AST Assert audit: {len(py_files)} Python files checked, 0 Assert nodes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path, help="optional directory containing pinned gps1.g and gps2.g")
    parser.add_argument("--gap-bin", help="optional GAP binary path for live PrimGrp cross-check")
    parser.add_argument("--verbose", action="store_true", help="print detailed 90-row breakdown")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent
    audit_zero_asserts(repo_root)

    print("=== [1/7] Self-contained order-four P(S_4) closure (reduction identities + 4-piece W_4 suite) ===")
    verify_ps4_hwin_master.run_all()

    print("=== [2/7] S_2 wr S_4 box-free proof constants & exact instance diagnostics ===")
    verify_s2_wr_s4_exact.run_all()

    print("=== [3/7] Frame-operator induction thresholds & S_3 vector-state witness ===")
    verify_frame_induction.run_all()

    print("=== [4/7] Real-orbit P_3-forest certificates for AGammaL(1,8) and AGL(2,3) ===")
    verify_affine8_affine9.run_all()

    print("=== [5/7] Rank-2 plane projection & 17+9+43 interval covers (G(16,10), S_2 wr affine) ===")
    verify_grid_and_wreath_intervals.run_all()

    print("=== [6/7] Solvable primitive census (<512), 8 block covers & 12 row-routing certificates ===")
    verify_solvable_census.run_all(catalog=args.catalog, verbose=args.verbose)

    print("=== [7/7] Large-degree cutoffs & complete 90-row closure ledger ===")
    verify_90_row_ledger.run_all(gap_bin=args.gap_bin, verbose=args.verbose)

    print("100% PASS — ALL 7 MODULES VERIFIED (0 AST Assert nodes, 90/90 rows closed, 0 external Lavi dependency)")


if __name__ == "__main__":
    main()
