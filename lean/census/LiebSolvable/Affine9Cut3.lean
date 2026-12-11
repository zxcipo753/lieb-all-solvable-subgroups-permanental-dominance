module
public import LiebSolvable.Affine9CutSmall

@[expose] public section
namespace LiebSolvable.Affine9

open AffineCommon

-- Cut 3: [6, 3] (720 * 6 = 4,320 perms), complete partition 0..239, 240..479, 480..719
theorem aff9_cut3_s0_ok :
    buildCut2BlockSlice 9 432 599 9 10 gTree9 oTree9
      ((cutsSpec.getD 3 []).getD 0 []) ((cutsSpec.getD 3 []).getD 1 []) 0 240 cutSliceWits_3_0
      = some cutPartial_3_0 := by decide +kernel

theorem aff9_cut3_s1_ok :
    buildCut2BlockSlice 9 432 599 9 10 gTree9 oTree9
      ((cutsSpec.getD 3 []).getD 0 []) ((cutsSpec.getD 3 []).getD 1 []) 240 240 cutSliceWits_3_1
      = some cutPartial_3_1 := by decide +kernel

theorem aff9_cut3_s2_ok :
    buildCut2BlockSlice 9 432 599 9 10 gTree9 oTree9
      ((cutsSpec.getD 3 []).getD 0 []) ((cutsSpec.getD 3 []).getD 1 []) 480 240 cutSliceWits_3_2
      = some cutPartial_3_2 := by decide +kernel

theorem aff9_cut3_merge_ok :
    (cutsSpec.getD 3 []).length = 2 ∧
    factorial ((cutsSpec.getD 3 []).getD 0 []).length = 720 ∧
    mergeCutTables [cutPartial_3_0, cutPartial_3_1, cutPartial_3_2] = cutExpected_3 := by decide +kernel

end LiebSolvable.Affine9
