module
public import LiebSolvable.SpecGate

@[expose] public section
namespace LiebSolvable.Audit

open SpecGate

/-! Definitional `rfl` boundary locks equating every top-level proposition and key parameter
table to its explicit expansion, followed by the bundled proof `verified_bundle` and explicit
assumption-check commands. -/

theorem s2_wr_s4_spec_rfl :
    S2WrS4.S2WrS4Statement =
      (S2WrS4.SpectralConstants ∧ S2WrS4.RationalizationIdentities ∧
       S2WrS4.TerminalIdentities ∧ S2WrS4.CompressionIdentities ∧
       S2WrS4.ExcessCoefficients ∧ S2WrS4.AveragingAlgebra ∧
       S2WrS4.CombinatorialCounts ∧ S2WrS4.BoundaryChecks) := rfl

theorem frame_induction_spec_rfl :
    FrameInduction.FrameInductionStatement =
      ((∀ k : Nat, 1 ≤ k → k ≤ 2 ^ (k - 1)) ∧
       FrameInduction.ThresholdTheorem ∧
       FrameInduction.TelescopingIdentities ∧
       FrameInduction.S3BaseStatement) := rfl

theorem affine89_spec_rfl :
    Affine89.Affine89Statement =
      (AffineCommon.P3PathAlgebra ∧
       AffineCommon.SpectralInversesStatement ∧
       Affine89.Affine8Statement ∧
       Affine89.Affine9Statement) := rfl

theorem grid_wreath_spec_rfl :
    GridWreath.GridWreathStatement =
      (GridWreath.PlaneProjectionConstants ∧
       GridWreath.GroupsAndRoutesStatement ∧
       GridWreath.CycleConstantsStatement ∧
       GridWreath.SmallEndpointsStatement ∧
       (GridWreath.leaves_grid16.length = 17 ∧
        GridWreath.checkIntervalCover 16 1 GridWreath.routeClasses16 (q 9 8) 1152 GridWreath.leaves_grid16 = true) ∧
       (GridWreath.leaves_s2aff8.length = 9 ∧
        GridWreath.checkIntervalCover 8 2 GridWreath.routeClasses8 (q 9 8) 168 GridWreath.leaves_s2aff8 = true) ∧
       (GridWreath.leaves_s2aff9.length = 43 ∧
        GridWreath.checkIntervalCover 9 2 GridWreath.routeClasses9 (q 9 8) 432 GridWreath.leaves_s2aff9 = true) ∧
       GridWreath.CorankOneStatement) := rfl

theorem solvable_census90_spec_rfl :
    SolvableCensus.SolvableCensus90Statement =
      (SolvableCensus.LargeDegreeCutoffsStatement ∧
       SolvableCensus.Composite25Statement ∧
       SolvableCensus.NonFailSmallStatement ∧
       SolvableCensus.checkPrimeCensus512 = true ∧
       SolvableCensus.checkTriangleTransfers = true ∧
       SolvableCensus.checkTetrahedralFourier = true ∧
       SolvableCensus.BlockCoversStatement ∧
       SolvableCensusRows.RowRouting12Statement ∧
       SolvableCensus.verifyLedger90AndResiduals = true) := rfl

theorem bundle_spec_rfl :
    MainCertificateStatement =
      (S2WrS4.S2WrS4Statement ∧
       FrameInduction.FrameInductionStatement ∧
       Affine89.Affine89Statement ∧
       GridWreath.GridWreathStatement ∧
       SolvableCensus.SolvableCensus90Statement) := rfl

-- Parameter-table definitional locks
theorem s2wrs4_constants_spec_rfl :
    (S2WrS4.t4, S2WrS4.t6, S2WrS4.avgWeight) = (q 6 5, q 10 11, q 2 9) := rfl

theorem s2wrs4_derived_constants_ok :
    (S2WrS4.alpha, S2WrS4.cX, S2WrS4.cT, S2WrS4.cV) =
    (q 6 11, q 2 99, q 1 12, q 1 2178) := by
  decide +kernel

theorem affine8_params_spec_rfl :
    (Affine8.deg, Affine8.budgetNum, Affine8.targetSlopeNum, Affine8.targetSlopeDen, Affine8.expectedDebitCeil) =
    (8, 7562072006, 19, 25, 578) := rfl

theorem affine9_params_spec_rfl :
    (Affine9.deg, Affine9.budgetNum, Affine9.targetSlopeNum, Affine9.targetSlopeDen, Affine9.expectedDebitCeil) =
    (9, 9149031453, 23, 25, 4263) := rfl

theorem field_table_spec_rfl :
    SolvableCensus.fieldTable =
    [(4, 2, 2), (8, 2, 3), (9, 3, 2), (16, 2, 4), (25, 5, 2), (27, 3, 3),
     (32, 2, 5), (49, 7, 2), (64, 2, 6), (81, 3, 4), (128, 2, 7), (256, 2, 8)] := rfl

theorem prime_raw_fails_spec_rfl :
    SolvableCensus.expectedPrimeRawFails =
    [(3, 1, 1), (3, 2, 4), (5, 1, 1), (5, 2, 2), (5, 4, 3),
     (7, 2, 1), (7, 3, 3), (7, 6, 3), (11, 5, 1), (11, 10, 1),
     (13, 3, 1), (13, 6, 1), (13, 12, 1), (17, 16, 1), (19, 9, 1), (19, 18, 1)] := rfl

theorem boolean_cover_meta_spec_rfl :
    (SolvableCensus.booleanCoverF54.b, SolvableCensus.booleanCoverF54.isPrimeAffine,
     SolvableCensus.booleanCoverF54.idxOrH, SolvableCensus.booleanCoverF54.a,
     SolvableCensus.booleanCoverF54.expWeightNum, SolvableCensus.booleanCoverF54.expWeightDen) =
    (5, true, 4, 2, 96065643, 100000000) := rfl

theorem verified_bundle : MainCertificateStatement :=
  ⟨S2WrS4.s2_wr_s4_verified,
   FrameInduction.frame_induction_verified,
   Affine89.affine89_verified,
   GridWreath.grid_wreath_verified,
   SolvableCensus.solvable_census_90_verified⟩

end LiebSolvable.Audit

#print axioms LiebSolvable.S2WrS4.s2_wr_s4_verified
#print axioms LiebSolvable.FrameInduction.corner_le_pow2
#print axioms LiebSolvable.FrameInduction.frame_induction_verified
#print axioms LiebSolvable.AffineCommon.p3_path_algebra_ok
#print axioms LiebSolvable.AffineCommon.spectral_inverses_ok
#print axioms LiebSolvable.Affine89.affine8_verified
#print axioms LiebSolvable.Affine89.affine9_verified
#print axioms LiebSolvable.Affine89.affine89_verified
#print axioms LiebSolvable.GridWreath.grid_wreath_verified
#print axioms LiebSolvable.SolvableCensus.prime_cutoff_a2_all
#print axioms LiebSolvable.SolvableCensus.prime_cutoff_a1_all
#print axioms LiebSolvable.SolvableCensus.large_degree_cutoffs_ok
#print axioms LiebSolvable.SolvableCensus.composite_25_census_ok
#print axioms LiebSolvable.SolvableCensus.nonfail_small_census_ok
#print axioms LiebSolvable.SolvableCensus.prime_512_census_ok
#print axioms LiebSolvable.SolvableCensus.triangle_transfers_ok
#print axioms LiebSolvable.SolvableCensus.tetrahedral_fourier_ok
#print axioms LiebSolvable.SolvableCensus.block_covers_verified
#print axioms LiebSolvable.SolvableCensusRows.row_routing_12_verified
#print axioms LiebSolvable.SolvableCensus.ledger_90_and_residuals_ok
#print axioms LiebSolvable.SolvableCensus.solvable_census_90_verified
#print axioms LiebSolvable.Audit.s2_wr_s4_spec_rfl
#print axioms LiebSolvable.Audit.frame_induction_spec_rfl
#print axioms LiebSolvable.Audit.affine89_spec_rfl
#print axioms LiebSolvable.Audit.grid_wreath_spec_rfl
#print axioms LiebSolvable.Audit.solvable_census90_spec_rfl
#print axioms LiebSolvable.Audit.bundle_spec_rfl
#print axioms LiebSolvable.Audit.s2wrs4_constants_spec_rfl
#print axioms LiebSolvable.Audit.s2wrs4_derived_constants_ok
#print axioms LiebSolvable.Audit.affine8_params_spec_rfl
#print axioms LiebSolvable.Audit.affine9_params_spec_rfl
#print axioms LiebSolvable.Audit.field_table_spec_rfl
#print axioms LiebSolvable.Audit.prime_raw_fails_spec_rfl
#print axioms LiebSolvable.Audit.boolean_cover_meta_spec_rfl
#print axioms LiebSolvable.Audit.verified_bundle
