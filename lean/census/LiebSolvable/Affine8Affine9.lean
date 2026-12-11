module
public import LiebSolvable.Affine8Cert
public import LiebSolvable.Affine9Orb00
public import LiebSolvable.Affine9Orb01
public import LiebSolvable.Affine9Orb02
public import LiebSolvable.Affine9Orb03
public import LiebSolvable.Affine9Orb04
public import LiebSolvable.Affine9Orb05
public import LiebSolvable.Affine9Orb06
public import LiebSolvable.Affine9Orb07
public import LiebSolvable.Affine9Orb08
public import LiebSolvable.Affine9Orb09
public import LiebSolvable.Affine9Orb10
public import LiebSolvable.Affine9Orb11
public import LiebSolvable.Affine9Orb12
public import LiebSolvable.Affine9Orb13
public import LiebSolvable.Affine9Orb14
public import LiebSolvable.Affine9CutSmall
public import LiebSolvable.Affine9Cut2
public import LiebSolvable.Affine9Cut3
public import LiebSolvable.Affine9Cut4
public import LiebSolvable.Affine9Cut5
public import LiebSolvable.Affine9Residual

@[expose] public section
namespace LiebSolvable.Affine89

open AffineCommon

def Affine8Statement : Prop :=
  genAff8Packed.size = 168 ∧
  (Affine8.orbitsData.size = 158 ∧
   verifyOrbitTotals 8 Affine8.allShapes Affine8.orbitsData = true) ∧
  (verifyOrbitRange 8 genAff8Packed Affine8.allShapes Affine8.orbitsData 0 158 = true) ∧
  (verifyFullCertificateFast 8 genAff8Packed Affine8.allShapes Affine8.orbitsData
    Affine8.cutsSpec Affine8.cutWitnesses Affine8.lowerTerms Affine8.upperClasses
    Affine8.commonDen Affine8.budgetNum Affine8.targetSlopeNum Affine8.targetSlopeDen
    Affine8.expectedDebitCeil = true)

theorem affine8_verified : Affine8Statement :=
  ⟨Affine8.aff8_group_size_ok, Affine8.aff8_orbits_totals_ok,
   Affine8.aff8_orbits_lexmin_ok, Affine8.aff8_certificate_ok⟩

def Affine9OrbitsStatement : Prop :=
  genAff9Packed.size = 432 ∧
  Affine9.genAff9PairsLit = genAff9Pairs ∧
  (Affine9.orbitsData.size = 599 ∧
   verifyOrbitTotals 9 Affine9.allShapes Affine9.orbitsData = true) ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 0 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 40 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 80 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 120 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 160 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 200 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 240 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 280 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 320 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 360 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 400 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 440 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 480 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 520 40 = true ∧
  verifyOrbitRange9SC Affine9.genAff9PairsLit Affine9.allShapes Affine9.orbitsData 560 39 = true

def Affine9CutsStatement : Prop :=
  buildCutTableFast 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    (Affine9.cutsSpec.getD 0 []) (Affine9.cutWitnesses.getD 0 #[]) = some Affine9.cutExpected_0 ∧
  buildCutTableFast 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    (Affine9.cutsSpec.getD 1 []) (Affine9.cutWitnesses.getD 1 #[]) = some Affine9.cutExpected_1 ∧
  buildCutTableFast 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    (Affine9.cutsSpec.getD 6 []) (Affine9.cutWitnesses.getD 6 #[]) = some Affine9.cutExpected_6 ∧
  buildCutTableFast 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    (Affine9.cutsSpec.getD 7 []) (Affine9.cutWitnesses.getD 7 #[]) = some Affine9.cutExpected_7 ∧
  buildCut2BlockSlice 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    ((Affine9.cutsSpec.getD 2 []).getD 0 []) ((Affine9.cutsSpec.getD 2 []).getD 1 []) 0 60 Affine9.cutSliceWits_2_0
    = some Affine9.cutPartial_2_0 ∧
  buildCut2BlockSlice 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    ((Affine9.cutsSpec.getD 2 []).getD 0 []) ((Affine9.cutsSpec.getD 2 []).getD 1 []) 60 60 Affine9.cutSliceWits_2_1
    = some Affine9.cutPartial_2_1 ∧
  ((Affine9.cutsSpec.getD 2 []).length = 2 ∧
   factorial ((Affine9.cutsSpec.getD 2 []).getD 0 []).length = 120 ∧
   mergeCutTables [Affine9.cutPartial_2_0, Affine9.cutPartial_2_1] = Affine9.cutExpected_2) ∧
  buildCut2BlockSlice 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    ((Affine9.cutsSpec.getD 3 []).getD 0 []) ((Affine9.cutsSpec.getD 3 []).getD 1 []) 0 240 Affine9.cutSliceWits_3_0
    = some Affine9.cutPartial_3_0 ∧
  buildCut2BlockSlice 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    ((Affine9.cutsSpec.getD 3 []).getD 0 []) ((Affine9.cutsSpec.getD 3 []).getD 1 []) 240 240 Affine9.cutSliceWits_3_1
    = some Affine9.cutPartial_3_1 ∧
  buildCut2BlockSlice 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    ((Affine9.cutsSpec.getD 3 []).getD 0 []) ((Affine9.cutsSpec.getD 3 []).getD 1 []) 480 240 Affine9.cutSliceWits_3_2
    = some Affine9.cutPartial_3_2 ∧
  ((Affine9.cutsSpec.getD 3 []).length = 2 ∧
   factorial ((Affine9.cutsSpec.getD 3 []).getD 0 []).length = 720 ∧
   mergeCutTables [Affine9.cutPartial_3_0, Affine9.cutPartial_3_1, Affine9.cutPartial_3_2] = Affine9.cutExpected_3) ∧
  buildCut2BlockSlice 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    ((Affine9.cutsSpec.getD 4 []).getD 0 []) ((Affine9.cutsSpec.getD 4 []).getD 1 []) 0 240 Affine9.cutSliceWits_4_0
    = some Affine9.cutPartial_4_0 ∧
  buildCut2BlockSlice 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    ((Affine9.cutsSpec.getD 4 []).getD 0 []) ((Affine9.cutsSpec.getD 4 []).getD 1 []) 240 240 Affine9.cutSliceWits_4_1
    = some Affine9.cutPartial_4_1 ∧
  buildCut2BlockSlice 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    ((Affine9.cutsSpec.getD 4 []).getD 0 []) ((Affine9.cutsSpec.getD 4 []).getD 1 []) 480 240 Affine9.cutSliceWits_4_2
    = some Affine9.cutPartial_4_2 ∧
  ((Affine9.cutsSpec.getD 4 []).length = 2 ∧
   factorial ((Affine9.cutsSpec.getD 4 []).getD 0 []).length = 720 ∧
   mergeCutTables [Affine9.cutPartial_4_0, Affine9.cutPartial_4_1, Affine9.cutPartial_4_2] = Affine9.cutExpected_4) ∧
  buildCut2BlockSlice 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    ((Affine9.cutsSpec.getD 5 []).getD 0 []) ((Affine9.cutsSpec.getD 5 []).getD 1 []) 0 60 Affine9.cutSliceWits_5_0
    = some Affine9.cutPartial_5_0 ∧
  buildCut2BlockSlice 9 432 599 9 10 Affine9.gTree9 Affine9.oTree9
    ((Affine9.cutsSpec.getD 5 []).getD 0 []) ((Affine9.cutsSpec.getD 5 []).getD 1 []) 60 60 Affine9.cutSliceWits_5_1
    = some Affine9.cutPartial_5_1 ∧
  ((Affine9.cutsSpec.getD 5 []).length = 2 ∧
   factorial ((Affine9.cutsSpec.getD 5 []).getD 0 []).length = 120 ∧
   mergeCutTables [Affine9.cutPartial_5_0, Affine9.cutPartial_5_1] = Affine9.cutExpected_5)

def Affine9Statement : Prop :=
  Affine9OrbitsStatement ∧
  Affine9CutsStatement ∧
  Affine9.verifyUpperIntSparse9 = some Affine9.upperExpectedSparse9 ∧
  Affine9.evalLowerSlice9 (Affine9.lowerTerms.take 25) = some Affine9.lowerExpectedSparse1 ∧
  Affine9.evalLowerSlice9 ((Affine9.lowerTerms.drop 25).take 25) = some Affine9.lowerExpectedSparse2 ∧
  Affine9.evalLowerSlice9 (Affine9.lowerTerms.drop 50) = some Affine9.lowerExpectedSparse3 ∧
  Affine9.verifyCombinedDebit9 = true

theorem affine9_verified : Affine9Statement :=
  ⟨⟨Affine9.aff9_group_size_ok, Affine9.aff9_gen_pairs_ok, Affine9.aff9_orbits_totals_ok, Affine9.aff9_orbits_s00_ok, Affine9.aff9_orbits_s01_ok, Affine9.aff9_orbits_s02_ok, Affine9.aff9_orbits_s03_ok, Affine9.aff9_orbits_s04_ok, Affine9.aff9_orbits_s05_ok, Affine9.aff9_orbits_s06_ok, Affine9.aff9_orbits_s07_ok, Affine9.aff9_orbits_s08_ok, Affine9.aff9_orbits_s09_ok, Affine9.aff9_orbits_s10_ok, Affine9.aff9_orbits_s11_ok, Affine9.aff9_orbits_s12_ok, Affine9.aff9_orbits_s13_ok, Affine9.aff9_orbits_s14_ok⟩,
   ⟨Affine9.aff9_cut0_ok, Affine9.aff9_cut1_ok, Affine9.aff9_cut6_ok, Affine9.aff9_cut7_ok,
    Affine9.aff9_cut2_s0_ok, Affine9.aff9_cut2_s1_ok, Affine9.aff9_cut2_merge_ok,
    Affine9.aff9_cut3_s0_ok, Affine9.aff9_cut3_s1_ok, Affine9.aff9_cut3_s2_ok, Affine9.aff9_cut3_merge_ok,
    Affine9.aff9_cut4_s0_ok, Affine9.aff9_cut4_s1_ok, Affine9.aff9_cut4_s2_ok, Affine9.aff9_cut4_merge_ok,
    Affine9.aff9_cut5_s0_ok, Affine9.aff9_cut5_s1_ok, Affine9.aff9_cut5_merge_ok⟩,
   Affine9.aff9_upper_ok,
   Affine9.aff9_lower1_ok, Affine9.aff9_lower2_ok, Affine9.aff9_lower3_ok,
   Affine9.aff9_residual_ok⟩

def Affine89Statement : Prop :=
  P3PathAlgebra ∧
  SpectralInversesStatement ∧
  Affine8Statement ∧
  Affine9Statement

theorem affine89_verified : Affine89Statement :=
  ⟨p3_path_algebra_ok, spectral_inverses_ok, affine8_verified, affine9_verified⟩

end LiebSolvable.Affine89
