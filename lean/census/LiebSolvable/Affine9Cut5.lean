module
public import LiebSolvable.Affine9CutSmall

@[expose] public section
namespace LiebSolvable.Affine9

open AffineCommon

-- Cut 5: [5, 4] (120 * 24 = 2,880 perms), complete partition 0..59 and 60..119
theorem aff9_cut5_s0_ok :
    buildCut2BlockSlice 9 432 599 9 10 gTree9 oTree9
      ((cutsSpec.getD 5 []).getD 0 []) ((cutsSpec.getD 5 []).getD 1 []) 0 60 cutSliceWits_5_0
      = some cutPartial_5_0 := by decide +kernel

theorem aff9_cut5_s1_ok :
    buildCut2BlockSlice 9 432 599 9 10 gTree9 oTree9
      ((cutsSpec.getD 5 []).getD 0 []) ((cutsSpec.getD 5 []).getD 1 []) 60 60 cutSliceWits_5_1
      = some cutPartial_5_1 := by decide +kernel

theorem aff9_cut5_merge_ok :
    (cutsSpec.getD 5 []).length = 2 ∧
    factorial ((cutsSpec.getD 5 []).getD 0 []).length = 120 ∧
    mergeCutTables [cutPartial_5_0, cutPartial_5_1] = cutExpected_5 := by decide +kernel

end LiebSolvable.Affine9
