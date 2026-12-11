module
public import LiebSolvable.SolvableCensusRows12A

@[expose] public section
namespace LiebSolvable.SolvableCensusRows

open LiebSolvable.SolvableCensus

/-- Fast exact row_parameters(16, idx) using XOR translation shifts (computes perm0 ONCE per M ∈ H_0). -/
def computeRowParams16Fast (idx : Nat) : Option (List RowParam) :=
  match compositeRawFailSpecs.find? (fun (b', i', _, _) => b' == 16 && i' == idx) with
  | none => none
  | some (_, _, ordExp, gens) =>
    let H0 := genLinearGroup 2 4 gens
    if H0.length * 16 != ordExp then none
    else
      let pts := (List.range 16).map (decodeVec 2 4)
      let rec addBucket (ct : List Nat) (g0 inv0 : Nat) :
          List (List Nat × Nat × List (Nat × Nat)) → List (List Nat × Nat × List (Nat × Nat))
        | [] => [(ct, 1, if g0 == 0 then [] else [(inv0, g0)])]
        | (k, cnt, prs) :: rest =>
          if k == ct then
            (k, cnt + 1, if g0 == 0 then prs else (inv0, g0) :: prs) :: rest
          else (k, cnt, prs) :: addBucket ct g0 inv0 rest
      let buckets := H0.foldl (fun acc M =>
        let perm0 : List Nat := pts.map fun xVec => encodeVec 2 (applyMatVec 2 4 M xVec)
        (List.range 16).foldl (fun acc2 tCode =>
          let g := perm0.map (· ^^^ tCode)
          let ct := cycleTypePerm g
          if ct.isEmpty then acc2
          else addBucket ct (g.getD 0 0) (indexOfZeroList g) acc2) acc) []
      let keys := buckets.foldl (fun ks (ct, _, _) => insertLexList ct ks) []
      let params := keys.filterMap fun ct =>
        match buckets.find? (fun (k, _, _) => k == ct) with
        | none => none
        | some (_, cnt, prs) =>
          let s := ct.foldl (· + ·) 0
          let diagKeys := prs.filterMap fun (x, y) => if x == y then some x else none
          let offKeys := prs.filterMap fun (x, y) => if x != y then some (x * 16 + y) else none
          some ⟨s, cnt, countRunsMaxNat diagKeys, countRunsMaxNat offKeys⟩
      some params

theorem row_g16_9_meta_ok :
    (1 + params_g16_9.foldl (fun a rc => a + rc.count) 0) = 960 ∧
    leaves_g16_9.length = 14 ∧
    computeRowParams16Fast 9 = some params_g16_9 ∧
    checkSmallRowEndpoint params_g16_9 smallWit_g16_9 = true ∧
    checkRowChain 2 (960 : Q) leaves_g16_9 = true := by
  decide +kernel

end LiebSolvable.SolvableCensusRows
