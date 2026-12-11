module
public import LiebSolvable.SolvableCensusRows12C

@[expose] public section
namespace LiebSolvable.SolvableCensusRows

theorem row_g16_8_leaves2_ok :
    (leaves_g16_8.drop 10).all (checkRowLeaf 16 params_g16_8) = true := by
  decide +kernel

theorem row_g16_8_ok : checkRowCertFull 16 8 576 21 params_g16_8 smallWit_g16_8 leaves_g16_8 = true := by
  unfold checkRowCertFull
  have hm := row_g16_8_meta_ok
  have hall : leaves_g16_8.all (checkRowLeaf 16 params_g16_8) = true := by
    rw [← List.take_append_drop 10 leaves_g16_8, List.all_append,
        row_g16_8_leaves1_ok, row_g16_8_leaves2_ok]
    rfl
  simp [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hall]

end LiebSolvable.SolvableCensusRows
