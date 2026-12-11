module
public import LiebSolvable.SolvableCensusRows12A

@[expose] public section
namespace LiebSolvable.SolvableCensusRows

theorem row_g16_8_meta_ok :
    (1 + params_g16_8.foldl (fun a rc => a + rc.count) 0) = 576 ∧
    leaves_g16_8.length = 21 ∧
    computeRowParamsFromGens 16 8 = some params_g16_8 ∧
    checkSmallRowEndpoint params_g16_8 smallWit_g16_8 = true ∧
    checkRowChain 2 (576 : Q) leaves_g16_8 = true := by
  decide +kernel

theorem row_g16_8_leaves1_ok :
    (leaves_g16_8.take 10).all (checkRowLeaf 16 params_g16_8) = true := by
  decide +kernel

end LiebSolvable.SolvableCensusRows
