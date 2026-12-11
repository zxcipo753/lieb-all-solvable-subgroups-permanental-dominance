module
public import LiebSolvable.Affine9Lower1
public import LiebSolvable.Affine9Lower2
public import LiebSolvable.Affine9Lower3

@[expose] public section
namespace LiebSolvable.Affine9

open AffineCommon

/-! Pure-kernel final combination of `upperExpectedSparse9` and `lowerExpectedSparse1..3`
against `budgetNum * (per - 1)`, checking exact identity cancellation (`id == 0`),
`debit <= 4263/10^8`, and `wBudget + debit <= 23/25`. -/

def verifyCombinedDebit9 : Bool :=
  let oDepth : Nat := 10
  let denBudget : Nat := 10000000000
  let debitScale : Nat := 100000000
  if commonDen == 0 || commonDen % denBudget != 0 || commonDen % debitScale != 0 || commonDen % targetSlopeDen != 0 then
    false
  else if lowerTerms.length != 75 then false
  else
    let addSparse (tr : IntTree) (sp : List (Nat × Int)) : IntTree :=
      sp.foldl (fun t (r, v) =>
        match IntTree.addAt oDepth r v t with
        | .leaf x => .leaf x
        | .node l r => .node l r) tr
    let treeU := addSparse (IntTree.mkZero oDepth) upperExpectedSparse9
    let treeL1 := addSparse (IntTree.mkZero oDepth) lowerExpectedSparse1
    let treeL2 := addSparse treeL1 lowerExpectedSparse2
    let treeL := addSparse treeL2 lowerExpectedSparse3
    let shapeClassSizes : List Nat := allShapes.toList.map classSize
    let shapePairs : List (List Nat × Nat) := allShapes.toList.zip shapeClassSizes
    let perMinusOne := polyDiff (polyPerm 9) (polyOne 9)
    let shapeMultsOpt : Option (List Int) :=
      shapePairs.foldr (fun (sh, cs) acc =>
        match acc with
        | none => none
        | some ms =>
          match perMinusOne.find? (fun (s, _) => s == sh) with
          | none => some (0 :: ms)
          | some (_, val) =>
            let termDen := denBudget * val.den * cs
            if commonDen % termDen != 0 then none
            else some (((budgetNum : Int) * val.num * ((commonDen / termDen) : Int)) :: ms)) (some [])
    match shapeMultsOpt with
    | none => false
    | some shapeMults =>
      let multArr := shapeMults.toArray
      let treeRes0 := foldOrbitsTree orbitsData (IntTree.mkZero oDepth) fun t r (_, sz, shIdx) =>
        let m := multArr.getD shIdx 0
        if m == 0 then t else IntTree.addAt oDepth r (m * (sz : Int)) t
      let idShape := List.replicate 9 1
      let shapeFlags : Array Nat := (allShapes.toList.map fun sh =>
        if sh == idShape then 0 else if sh.foldl Nat.max 0 ≤ 2 then 1 else 2).toArray
      let (idOk, debitInt) := foldArrayChunked orbitsData (false, (0 : Int)) fun (okId, deb) r (_, _, shIdx) =>
        let v : Int := IntTree.getAt oDepth r treeRes0 - IntTree.getAt oDepth r treeU - IntTree.getAt oDepth r treeL
        let flg := shapeFlags.getD shIdx 2
        if flg == 0 then
          (v == 0, deb)
        else if flg == 1 then
          (okId, if v < 0 then deb + (-v) else deb)
        else
          (okId, deb + (if v < 0 then -v else v))
      let debitCeilScaled : Int := (expectedDebitCeil : Int) * ((commonDen / debitScale) : Int)
      let wScaled : Int := (budgetNum : Int) * ((commonDen / denBudget) : Int)
      let slopeScaled : Int := (targetSlopeNum : Int) * ((commonDen / targetSlopeDen) : Int)
      idOk && decide (debitInt ≤ debitCeilScaled) && decide (wScaled + debitInt ≤ slopeScaled)

theorem aff9_residual_ok : verifyCombinedDebit9 = true := by
  decide +kernel

end LiebSolvable.Affine9
