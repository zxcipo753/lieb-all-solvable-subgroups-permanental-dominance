module
public import LiebSolvable.S2WrS4Rational
public import LiebSolvable.FrameInduction
public import LiebSolvable.Affine8Affine9
public import LiebSolvable.GridWreathIntervals
public import LiebSolvable.SolvableCensus90

@[expose] public section
namespace LiebSolvable.SpecGate

/-! Unified top-level specification gate for all five pure-kernel modules of
`lieb-all-solvable-subgroups-permanental-dominance`:
  1. Box-free S_2 wr S_4 rational algebra & K_4 wedge-cycle combinatorics (`S2WrS4Rational`),
  2. Frame-Operator Induction & S_3 base (`FrameInduction`),
  3. Real-orbit P_3-forest certificates for AGammaL(1,8) (19/25) and AGL(2,3) (23/25) (`Affine8Affine9`),
  4. Rank-two plane projection & 17+9+43 interval certificates for G(16,10), S_2 wr AGammaL(1,8),
     S_2 wr AGL(2,3) (`GridWreathIntervals`),
  5. Universal large-degree cutoffs, complete 25+16 raw-failing census, Eq. (26) triangle transfers,
     7 orbit-sum + 1024-vertex Boolean cube block covers, 12 primitive row-routing certificates
     (122 intervals), order-4 tetrahedral Z[sqrt(-3)] Fourier spectra, and complete 90/90 closure
     ledger (`SolvableCensus90`). -/

def MainCertificateStatement : Prop :=
  S2WrS4.S2WrS4Statement ∧
  FrameInduction.FrameInductionStatement ∧
  Affine89.Affine89Statement ∧
  GridWreath.GridWreathStatement ∧
  SolvableCensus.SolvableCensus90Statement

end LiebSolvable.SpecGate
