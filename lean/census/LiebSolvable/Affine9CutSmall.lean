module
public import LiebSolvable.Affine9Tables

@[expose] public section
namespace LiebSolvable.Affine9

open AffineCommon

def gTree9 : NatTree := NatTree.ofArray 9 genAff9Packed
def oTree9 : NatTree := NatTree.ofList 10 (orbitsData.toList.map (·.1))

theorem aff9_cut0_ok :
    buildCutTableFast 9 432 599 9 10 gTree9 oTree9 (cutsSpec.getD 0 []) (cutWitnesses.getD 0 #[])
      = some cutExpected_0 := by decide +kernel

theorem aff9_cut1_ok :
    buildCutTableFast 9 432 599 9 10 gTree9 oTree9 (cutsSpec.getD 1 []) (cutWitnesses.getD 1 #[])
      = some cutExpected_1 := by decide +kernel

theorem aff9_cut6_ok :
    buildCutTableFast 9 432 599 9 10 gTree9 oTree9 (cutsSpec.getD 6 []) (cutWitnesses.getD 6 #[])
      = some cutExpected_6 := by decide +kernel

theorem aff9_cut7_ok :
    buildCutTableFast 9 432 599 9 10 gTree9 oTree9 (cutsSpec.getD 7 []) (cutWitnesses.getD 7 #[])
      = some cutExpected_7 := by decide +kernel

end LiebSolvable.Affine9
