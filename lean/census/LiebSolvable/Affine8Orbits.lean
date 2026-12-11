module
public import LiebSolvable.AffineCommon
public import LiebSolvable.Affine8Data

@[expose] public section
namespace LiebSolvable.Affine8

open AffineCommon

theorem aff8_group_size_ok : genAff8Packed.size = 168 := by decide +kernel

theorem aff8_orbits_totals_ok :
    orbitsData.size = 158 ∧
    verifyOrbitTotals 8 allShapes orbitsData = true := by
  decide +kernel

theorem aff8_orbits_lexmin_ok :
    verifyOrbitRange 8 genAff8Packed allShapes orbitsData 0 158 = true := by
  decide +kernel

end LiebSolvable.Affine8
