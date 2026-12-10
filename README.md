# Lieb's Permanental Dominance Conjecture for All Solvable Subgroups of Symmetric Groups

Qian Peng and Peiwei Wu · Release 1.0.0 · December 11, 2026  
Corresponding author: Qian Peng, `qianpeng@student.unimelb.edu.au`

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [Unified verifier](verify_all.py) · [Certificate modules](verifiers/)

For every solvable subgroup $H \le S_n$, in every degree $n \ge 1$, the permanent of any $n \times n$ complex Hermitian positive semidefinite matrix $A$ of arbitrary rank (singular inputs included) bounds every vector state of every unitary representation of $H$:
$$M_H(A) \preceq \operatorname{per}(A)\, I_{|H|}.$$
Taking normalized traces yields Lieb's permanental dominance inequality $d_\chi^H(A)/\chi(1) \le \operatorname{per}(A)$ for every irreducible character $\chi$ of $H$.

The proof builds on the supersolvable and hereditary wreath-transfer framework of our companion preprint ([10.5281/zenodo.25069955](https://doi.org/10.5281/zenodo.25069955)), Yair Lavi's computer-assisted order-four Schur-power theorem ([hexagon:2611.00429v1](https://hexagonmath.org/pdf/2611.00429v1), Theorem 3.1; supplement [10.5281/zenodo.22976216](https://doi.org/10.5281/zenodo.22976216)) invoked solely at the degree-four primitive base $A_4 \le S_4$ and propagated by degree induction, and the GAP `PrimGrp` classification of primitive solvable groups below degree $512$. No four-block permanent inequality is used anywhere in the proof. For every finite group of odd order in any permutation action, the result holds unconditionally via Feit–Thompson without invoking Lavi's order-four theorem.

## Main Components

1. **Box-free proof of $\mathcal{P}(S_2 \wr S_4)$ (`verifiers/verify_s2_wr_s4_exact.py`):** Sequential triangular pair balancings, Fock metric lifts ($t_6 = 10/11$, $t_4 = 6/5$), and variational Schur compression ($\alpha = 6/11$) yield
   $$\frac{\operatorname{per}(A)}{\prod_{i=0}^3 P_i} \ge \operatorname{per}(w) + \frac{2}{99}X + \frac{1}{12}T + \frac{1}{2178}V,$$
   closing all five sign-weight sectors of $S_2 \wr S_4$ simultaneously without boxes or LPs (and recovering a two-page proof of the order-four complex absolute Chollet inequality on $A = G \oplus H$).
2. **Frame-operator induction (`verifiers/verify_frame_induction.py`):** Splitting the unnormalized frame operator by root-cell slot proves that $1 + a(b-1) \ge 2^{b-1}$ propagates $\mathcal{P}$ from $L \le S_a$ to $L \wr S_b$, uniformly closing $K \wr S_3$ for all $a \ge 2$ and $K \wr S_4$ (and $K \wr A_4$) for all $a \ge 3$ directly from $\mathcal{P}(K)$.
3. **Real-orbit $P_3$-forest slopes for $\mathrm{A\Gamma L}(1,8)$ and $\mathrm{AGL}(2,3)$ (`verifiers/verify_affine8_affine9.py`):** Exact rational certificates over $158$ and $599$ real orbits prove global absolute monomial dominance with slopes $19/25$ and $23/25$, settling all nine primitive solvable actions in degrees $8$ and $9$.
4. **Rank-two plane projection and interval covers (`verifiers/verify_grid_and_wreath_intervals.py`):** Exact integer-power enclosures certify $G(16,10) = (S_4 \times S_4)\rtimes C_2$ ($17$ leaves), $S_2 \wr \mathrm{A\Gamma L}(1,8)$ ($9$ leaves), and $S_2 \wr \mathrm{AGL}(2,3)$ ($43$ leaves) together with their $[1, 9/8]$ small endpoints, without invoking Lavi's theorem.
5. **Solvable census below degree $512$ and complete $90$-row ledger (`verifiers/verify_solvable_census.py`, `verifiers/verify_90_row_ledger.py`):** Certifies all $25$ composite and $16$ prime raw-failing solvable primitive classes ($90$ parameter pairs total: $41$ primitive and $49$ imprimitive, $0$ uncovered), triangle-improved transfer, $7$ orbit-sum rational block covers plus the $1024$-vertex Boolean cube cover for $(F_{5,4}, a=2)$, $12$ primitive row-routing certificates ($122$ intervals), and the $b \ge 512$ / $ab \ge 512$ cutoffs.

## Reproducing the Checks

All six verification modules use only the Python 3 standard library, contain zero bare `assert` statements (automatically audited via `ast.parse`), and execute in ~6 seconds with byte-identical output under `-I -B` and `-O -I -B`:

```sh
OMP_NUM_THREADS=1 python3 -I -B verify_all.py
OMP_NUM_THREADS=1 python3 -O -I -B verify_all.py
```

Optional cross-checks against local copies of GAP `PrimGrp` (`gps1.g`/`gps2.g` SHA-256 verification), a live GAP installation, or Lavi's Zenodo archive:

```sh
python3 -I -B verify_all.py --catalog /path/to/primgrp/data --gap-bin /path/to/gap --lavi-archive /path/to/supplement.zip
```

## Building and Citing

```sh
shasum -a 256 -c SHA256SUMS.txt
tectonic --keep-logs main.tex
```

The preferred citation is in [CITATION.cff](CITATION.cff). See [LICENSE](LICENSE) for terms.
