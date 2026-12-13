# Lieb's Permanental Dominance Conjecture for All Solvable Subgroups of Symmetric Groups

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669) · Release 2.1.0 · December 13, 2026

[Release v2.1.0](https://github.com/zxcipo753/lieb-all-solvable-subgroups-permanental-dominance/releases/tag/v2.1.0) · [Zenodo concept DOI 10.5281/zenodo.25071888](https://doi.org/10.5281/zenodo.25071888) · [Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [Unified verifier](verify_all.py) · [Certificate modules](verifiers/) · [Lean 4 formalization](lean/)

> **Quadruple-Kernel Lean 4 + Rust `nanoda_bin` Verified (`4/4` PASS — `45,497` Declarations):** Both Lean `4.35.0` formalization layers (`101` `.lean` files, `40,263` lines, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, standard axioms `[propext, Classical.choice, Quot.sound]` only) pass all four independent typecheckers (`lake --wfail build`, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin` with `0` errors): **`lean/continuous/`** (`23` files, `28,480` lines, `39,356` `nanoda_bin` declarations, `42` exported headline theorems — now including all 9 `PS4HWin*.lean` modules discharging `hwin` and proving unconditional `hasPropertyP_S4`, `hasPropertyP_A4`, `hasPropertyP_s2WrS4`, and `hasPropertyP_wreath_induction` with zero external hypotheses) and **`lean/census/`** (`78` files, `11,783` lines, `6,141` `nanoda_bin` declarations, `427` public theorems with `rfl` spec gates).

For every solvable subgroup $H \le S_n$, in every degree $n \ge 1$, the permanent of any $n \times n$ complex Hermitian positive semidefinite matrix $A$ of arbitrary rank (singular inputs included) bounds every vector state of every unitary representation of $H$:
$$M_H(A) \preceq \operatorname{per}(A)\, I_{|H|}.$$
Taking normalized traces yields Lieb's permanental dominance inequality $d_\chi^H(A)/\chi(1) \le \operatorname{per}(A)$ for every irreducible character $\chi$ of $H$.

The proof is completely self-contained with respect to the order-four base $\mathcal{P}(S_4)$—eliminating any dependence on external unrefereed preprints—and uses only our companion supersolvable and hereditary wreath-transfer framework ([10.5281/zenodo.25069955](https://doi.org/10.5281/zenodo.25069955)) together with the GAP `PrimGrp` classification of primitive solvable groups below degree $512$. No four-block permanent inequality is used anywhere in the proof. For every finite group of odd order in any permutation action, the result follows via Feit–Thompson without invoking the order-four certificates, real-orbit certificates, or pair-projection intervals.

## Main Components

1. **Self-contained proof of $\mathcal{P}(S_4)$ and $\mathcal{P}(S_3)$ (`verifiers/verify_ps4_hwin_master.py`):** Diagonal subtraction, a triangular Cholesky and diagonal-complement operator identity, and exact character-trace bounds reduce $\mathcal{P}(S_4)$ to the singular correlation window $\mathcal{W}_4 = \{\det E = 0,\; 2 < \lambda_{\max}(E) < 3\}$. An exhaustive four-piece partition closes $\mathcal{W}_4$ via two computer-free collar proofs (a $2+2$ cut collar at $1/5$ and a ten-line Fock-space singleton collar at $\lambda_{\min}(N(G)|_{\mathbf{1}^\perp}) \ge 6r_0$) and two compact exact-rational degree-$6$ Hermitian matrix SOS certificates (`cert_complex_interiorA_cuts020_Q.json` and `cert_complex_Krem_Q.json`: $80 + 149 = 229$ strictly positive definite rational Gram blocks, $1{,}065 + 1{,}527 = 2{,}592$ positive $LDL^\top$ pivots, $0$ polynomial identity mismatches over $\mathbb{Q}$).
2. **Box-free proof of $\mathcal{P}(S_2 \wr S_4)$ (`verifiers/verify_s2_wr_s4_exact.py`):** Sequential triangular pair balancings, Fock metric lifts ($t_6 = 10/11$, $t_4 = 6/5$), and variational Schur compression ($\alpha = 6/11$) yield
   $$\frac{\operatorname{per}(A)}{\prod_{i=0}^3 P_i} \ge \operatorname{per}(w) + \frac{2}{99}X + \frac{1}{12}T + \frac{1}{2178}V,$$
   closing all five sign-weight sectors of $S_2 \wr S_4$ simultaneously without boxes or LPs (and recovering a two-page proof of the order-four complex absolute Chollet inequality on $A = G \oplus H$).
3. **Frame-operator induction (`verifiers/verify_frame_induction.py`):** Splitting the unnormalized frame operator by root-cell slot proves that $1 + a(b-1) \ge 2^{b-1}$ propagates $\mathcal{P}$ from $L \le S_a$ to $L \wr S_b$, uniformly closing $K \wr S_3$ for all $a \ge 2$ and $K \wr S_4$ (and $K \wr A_4$) for all $a \ge 3$ directly from $\mathcal{P}(K)$.
4. **Real-orbit $P_3$-forest slopes for $\mathrm{A\Gamma L}(1,8)$ and $\mathrm{AGL}(2,3)$ (`verifiers/verify_affine8_affine9.py`):** Exact rational certificates over $158$ and $599$ real orbits prove global absolute monomial dominance with slopes $19/25$ and $23/25$, settling all nine primitive solvable actions in degrees $8$ and $9$.
5. **Rank-two plane projection and interval covers (`verifiers/verify_grid_and_wreath_intervals.py`):** Exact integer-power enclosures certify $G(16,10) = (S_4 \times S_4)\rtimes C_2$ ($17$ leaves), $S_2 \wr \mathrm{A\Gamma L}(1,8)$ ($9$ leaves), and $S_2 \wr \mathrm{AGL}(2,3)$ ($43$ leaves) together with their $[1, 9/8]$ small endpoints.
6. **Solvable census below degree $512$ and complete $90$-row ledger (`verifiers/verify_solvable_census.py`, `verifiers/verify_90_row_ledger.py`):** Certifies all $25$ composite and $16$ prime raw-failing solvable primitive classes ($90$ parameter pairs total: $41$ primitive and $49$ imprimitive, $0$ uncovered, $0$ external preprint dependencies), triangle-improved transfer, $7$ orbit-sum rational block covers plus the $1024$-vertex Boolean cube cover for $(F_{5,4}, a=2)$, $12$ primitive row-routing certificates ($122$ intervals), and the $b \ge 512$ / $ab \ge 512$ cutoffs.

## Dual-Layer Lean 4 Formalization (`45,497` `nanoda_bin` Declarations — `4/4` Quadruple-Kernel PASS)

The repository bundles two Lean `4.35.0` formalization packages (`101` `.lean` files, `40,263` lines, `0` `sorry`/`admit`/`native_decide`/custom axioms, axioms strictly within `{propext, Classical.choice, Quot.sound}`):

- **`lean/continuous/` (Continuous Mathlib PSD Engine — `23` files, `28,480` lines, `39,356` `nanoda_bin` declarations, `42` exported headline theorems):** Formalizes Lieb's block-permanent inequality, Marcus's inequality, baselines, first-order Fock cut, `hasPropertyP_wreath_induction`, `hasPropertyP_s2WrS4`, `hasPropertyP_S3`, `hasPropertyP_S4_of_std31_window`, and the complete four-piece closure of the singular window $\mathcal{W}_4$ (`PS4HWinCommon.lean`, `PS4HWinPiece1.lean`, `PS4HWinPiece3a.lean`, `PS4HWinSOSTables.lean`, `PS4HWinSOSCones.lean`, `PS4HWinSOSKernel.lean`, `PS4HWinCertInteriorA.lean`, `PS4HWinCertKrem.lean`, `PS4HWinClosure.lean`), proving `std31_window_posSemidef` (eliminating `hwin`) and delivering unconditional `hasPropertyP_S4`, `hasPropertyP_A4`, `hasPropertyP_S4_wreath_S2`, `hasPropertyP_S4_wreath_S3`, `hasPropertyP_S4_wreath_S4`, and `hasPropertyP_S3_wreath_S4`. Verified across all four independent kernels: `lake --wfail build LiebSolvable` (`0` errors, `0` warnings), `lake env leanchecker LiebSolvable` and `leanchecker --from-export`, `leanchecker-paranoid --from-export`, and Rust `nanoda_bin` (`39,356` declarations, `0` errors; receipts in [`lean/continuous/lean_audit_report.json`](lean/continuous/lean_audit_report.json), [`lean/continuous/nanoda_report.txt`](lean/continuous/nanoda_report.txt), [`lean/continuous/axioms_report.txt`](lean/continuous/axioms_report.txt), [`lean/continuous/leanchecker_report.txt`](lean/continuous/leanchecker_report.txt), and [`lean/continuous/leanchecker_paranoid_report.txt`](lean/continuous/leanchecker_paranoid_report.txt)). The compressed proof export archive `lieb_solvable_continuous_export.ndjson.gz` (99,886,169 bytes; compressed SHA-256 `8b97aa8655b5688f13a69c666c1c3729f6ed4e692d9135bdb77fc4f5370bc8c4`; uncompressed NDJSON SHA-256 `cbd4c281843ca17eeb18a8bfb9ebae30a6e692a4e3b44a402b165be323874d91`) is distributed as a release asset on GitHub and Zenodo.
- **`lean/census/` (Zero-Dependency Finite Census Layer — `78` files, `11,783` lines, `6,141` `nanoda_bin` declarations, `427` public theorems):** Formalizes the rational certificates, affine slopes, grid/wreath interval covers, `< 512` solvable census, block covers, row-routing certificates, large-degree cutoffs, and `90/90` ledger (`UNCOVERED = 0`) with `rfl` spec gates. Verified by `lake --wfail build`, `leanchecker --fresh`, `leanchecker --from-export`, `leanchecker-paranoid --from-export`, and Rust `nanoda_bin` ([`lean/census/audit_report.json`](lean/census/audit_report.json)).

**Formalization boundary:** With the four-piece closure of $\mathcal{W}_4$ (`hwin`) and unconditional $\mathcal{P}(S_4)$ now kernel-checked inside `lean/continuous/`, what remains outside the current Lean proof terms is the end-to-end glue connecting the continuous PSD engine (`lean/continuous/`) to the discrete census layer (`lean/census/`) and GAP `PrimGrp` completeness below degree $512$.

## Reproducing the Checks

All seven verification modules use only the Python 3 standard library, contain zero bare `assert` statements (automatically audited via `ast.parse` across all `13` Python files), and execute in ~12 seconds with byte-identical output under `-W error -I -B` and `-W error -O -I -B`:

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_all.py
OMP_NUM_THREADS=1 python3 -W error -O -I -B verify_all.py
```

Optional cross-checks against local copies of GAP `PrimGrp` (`gps1.g`/`gps2.g` SHA-256 verification) or a live GAP installation:

```sh
python3 -W error -I -B verify_all.py --catalog /path/to/primgrp/data --gap-bin /path/to/gap
```

## Building and Citing

```sh
shasum -a 256 -c SHA256SUMS.txt
tectonic --keep-logs main.tex
```

The preferred citation is in [CITATION.cff](CITATION.cff). See [LICENSE](LICENSE) for terms.
