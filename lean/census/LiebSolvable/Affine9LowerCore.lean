module
public import LiebSolvable.Affine9Upper

@[expose] public section
namespace LiebSolvable.Affine9

open AffineCommon

/-! Shared pure-kernel lower-term accumulator for splitting the 75 AGL(2,3) lower terms
across 3 memory-safe slices (`Affine9Lower1`, `Affine9Lower2`, `Affine9Lower3`). -/

def evalLowerSlice9 (terms : List (Int × Nat × Bool × List (List LocalAtom))) :
    Option (List (Nat × Int)) :=
  let oDepth : Nat := 10
  let denBudget : Nat := 10000000000
  if commonDen == 0 || commonDen % denBudget != 0 then none
  else
    let shapeClassSizes : List Nat := allShapes.toList.map classSize
    let shapePairs : List (List Nat × Nat) := allShapes.toList.zip shapeClassSizes
    let addCentral (st : Option IntTree) (poly : List (List Nat × Q)) (wNum : Int) : Option IntTree :=
      match st with
      | none => none
      | some tr =>
        let shapeMultsOpt : Option (List Int) :=
          shapePairs.foldr (fun (sh, cs) acc =>
            match acc with
            | none => none
            | some ms =>
              match poly.find? (fun (s, _) => s == sh) with
              | none => some (0 :: ms)
              | some (_, val) =>
                let termDen := denBudget * val.den * cs
                if commonDen % termDen != 0 then none
                else some ((wNum * val.num * ((commonDen / termDen) : Int)) :: ms)) (some [])
        match shapeMultsOpt with
        | none => none
        | some shapeMults =>
          let multArr := shapeMults.toArray
          someStrictTree (foldOrbitsTree orbitsData tr fun t r (_, sz, shIdx) =>
            let m := multArr.getD shIdx 0
            if m == 0 then t else IntTree.addAt oDepth r (m * (sz : Int)) t)
    let addBlockProd (st : Option IntTree) (ci : Nat) (polys : List (List (List Nat × Q))) (wNum : Int) : Option IntTree :=
      match st with
      | none => none
      | some tr =>
        let tbl := cutExpectedTables.getD ci []
        tbl.foldl (fun accO (shTuple, denCnt, sparseOrbs) =>
          match accO with
          | none => none
          | some t =>
            let prodVal : Q := (polys.zip shTuple).foldl (fun p (poly, sh) =>
              match poly.find? (fun (s, _) => s == sh) with
              | some (_, v) => p * v
              | none => 0) 1
            if prodVal == 0 then some t
            else
              let termDen := denBudget * prodVal.den * denCnt
              if commonDen % termDen != 0 then none
              else
                let baseScale : Int := wNum * prodVal.num * ((commonDen / termDen) : Int)
                let t' := sparseOrbs.foldl (fun t2 (oid, cnt) =>
                  match IntTree.addAt oDepth oid (baseScale * cnt) t2 with
                  | .leaf v => .leaf v
                  | .node l r => .node l r) t
                someStrictTree t') (some tr)
    let treeOpt := terms.foldl (fun accO (cid, wInt, isCutDiff, words) =>
      let wNum : Int := (wInt : Int)
      if cid < 0 then
        addCentral accO (evalWord (words.getD 0 [])) wNum
      else
        let ci := cid.toNat
        if isCutDiff then
          let a1 := addCentral accO (polyPerm 9) wNum
          let permPolys := (cutsSpec.getD ci []).map fun blk => polyPerm blk.length
          addBlockProd a1 ci permPolys (-wNum)
        else
          addBlockProd accO ci (words.map evalWord) wNum) (some (IntTree.mkZero oDepth))
    match treeOpt with
    | none => none
    | some tr => some (IntTree.nonZeroEntries oDepth orbitsData.size tr)

end LiebSolvable.Affine9
