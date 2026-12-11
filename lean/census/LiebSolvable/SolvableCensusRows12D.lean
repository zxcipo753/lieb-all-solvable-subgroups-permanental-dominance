module
public import LiebSolvable.SolvableCensusRows12B
public import LiebSolvable.SolvableCensusRows12C2
public import LiebSolvable.SolvableCensusRows12D1

@[expose] public section
namespace LiebSolvable.SolvableCensusRows

theorem row_g16_9_leaves1_ok :
    (leaves_g16_9.take 7).all (checkRowLeaf 16 params_g16_9) = true := by
  decide +kernel

theorem row_g16_9_leaves2_ok :
    (leaves_g16_9.drop 7).all (checkRowLeaf 16 params_g16_9) = true := by
  decide +kernel

theorem row_g16_9_ok :
    (1 + params_g16_9.foldl (fun a rc => a + rc.count) 0) = 960 ∧
    leaves_g16_9.length = 14 ∧
    computeRowParams16Fast 9 = some params_g16_9 ∧
    checkSmallRowEndpoint params_g16_9 smallWit_g16_9 = true ∧
    checkRowChain 2 (960 : Q) leaves_g16_9 = true ∧
    leaves_g16_9.all (checkRowLeaf 16 params_g16_9) = true := by
  have hm := row_g16_9_meta_ok
  have hall : leaves_g16_9.all (checkRowLeaf 16 params_g16_9) = true := by
    rw [← List.take_append_drop 7 leaves_g16_9, List.all_append,
        row_g16_9_leaves1_ok, row_g16_9_leaves2_ok]
    rfl
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hall⟩

def RowRouting12Statement : Prop :=
  checkRowCertFull 8 1 56 12 params_g8_1 smallWit_g8_1 leaves_g8_1 = true ∧
  checkRowCertFull 9 1 36 12 params_g9_1 smallWit_g9_1 leaves_g9_1 = true ∧
  checkRowCertFull 9 3 72 17 params_g9_3 smallWit_g9_3 leaves_g9_3 = true ∧
  checkRowCertFull 16 1 80 3 params_g16_1 smallWit_g16_1 leaves_g16_1 = true ∧
  checkRowCertFull 16 2 160 5 params_g16_2 smallWit_g16_2 leaves_g16_2 = true ∧
  checkRowCertFull 16 3 240 5 params_g16_3 smallWit_g16_3 leaves_g16_3 = true ∧
  checkRowCertFull 16 4 288 6 params_g16_4 smallWit_g16_4 leaves_g16_4 = true ∧
  checkRowCertFull 16 5 320 6 params_g16_5 smallWit_g16_5 leaves_g16_5 = true ∧
  checkRowCertFull 16 6 480 7 params_g16_6 smallWit_g16_6 leaves_g16_6 = true ∧
  checkRowCertFull 16 7 576 14 params_g16_7 smallWit_g16_7 leaves_g16_7 = true ∧
  checkRowCertFull 16 8 576 21 params_g16_8 smallWit_g16_8 leaves_g16_8 = true ∧
  ((1 + params_g16_9.foldl (fun a rc => a + rc.count) 0) = 960 ∧
   leaves_g16_9.length = 14 ∧
   computeRowParams16Fast 9 = some params_g16_9 ∧
   checkSmallRowEndpoint params_g16_9 smallWit_g16_9 = true ∧
   checkRowChain 2 (960 : Q) leaves_g16_9 = true ∧
   leaves_g16_9.all (checkRowLeaf 16 params_g16_9) = true)

theorem row_routing_12_verified : RowRouting12Statement :=
  ⟨row_g8_1_ok, row_g9_1_ok, row_g9_3_ok, row_g16_1_ok, row_g16_2_ok, row_g16_3_ok,
   row_g16_4_ok, row_g16_5_ok, row_g16_6_ok, row_g16_7_ok, row_g16_8_ok, row_g16_9_ok⟩

end LiebSolvable.SolvableCensusRows
