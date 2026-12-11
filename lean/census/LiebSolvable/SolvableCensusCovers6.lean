module
public import LiebSolvable.SolvableCensusCovers

@[expose] public section
namespace LiebSolvable.SolvableCensus

open AffineCommon

/-! Fast pure-kernel verification of orbit cover #6 (`G(9,7) = AGL(2,3)`, order 432, a = 3),
using `genAff9Packed` + `conjPacked9` (already verified for AGL(2,3) in AffineCommon) to avoid
O(432 * 9) `Array.set!` copies inside `conjPermList`. -/

def unpackPerm9List (v : Nat) : List Nat :=
  let x8 := v % 16; let r7 := v / 16
  let x7 := r7 % 16; let r6 := r7 / 16
  let x6 := r6 % 16; let r5 := r6 / 16
  let x5 := r5 % 16; let r4 := r5 / 16
  let x4 := r4 % 16; let r3 := r4 / 16
  let x3 := r3 % 16; let r2 := r3 / 16
  let x2 := r2 % 16; let r1 := r2 / 16
  let x1 := r1 % 16; let x0 := r1 / 16
  [x0, x1, x2, x3, x4, x5, x6, x7, x8]

def checkOrbitCover6Fast (rec : BlockCoverRecord) : Bool :=
  let totalQ := rec.lower.foldl (fun acc sp => acc + sp.qWeight) 0
  if rec.b != 9 || rec.den == 0 || totalQ > rec.den ||
     decide (q totalQ rec.den != q rec.expWeightNum rec.expWeightDen) then false
  else
    let gPacked := genAff9Packed
    let gTree := NatTree.ofArray 9 gPacked
    -- 1. Verify all mask witnesses using O(log |G|) NatTree lookup on genAff9Packed
    let witsOk := rec.maskWitnesses.all fun (m, gi, rep) =>
      gi < gPacked.size && applyEdgeMask 9 (unpackPerm9List (NatTree.getAt 9 gi gTree)) m == rep
    if !witsOk then false
    else
      -- 2. Upper conjugacy partition & AM-GM marginals using fast conjPacked9
      let idPack := packPerm4 (List.range 9)
      let upperRes := rec.upper.foldl (fun (st : Option (List Nat × List (Nat × Q))) uc =>
        match st with
        | none => none
        | some (seen, usedAcc) =>
          let gPack := packPerm4 uc.rep
          if !(gPacked.toList.any (· == gPack)) then none
          else
            let conjPacked := sortPackedUnique (gPacked.toList.map fun h => conjPacked9 gPack h)
            if conjPacked.size != uc.conjCount then none
            else
              match mergeDisjointAsc conjPacked.toList seen with
              | none => none
              | some seen' =>
                let rec addEdgeCnt (eb : Nat) : List (Nat × Nat) → List (Nat × Nat)
                  | [] => [(eb, 1)]
                  | (k, n) :: rest => if k == eb then (k, n + 1) :: rest else (k, n) :: addEdgeCnt eb rest
                let counts : List (Nat × Nat) := (List.range 9).foldl (fun acc j =>
                  let gj := uc.rep.getD j 0
                  if gj == j then acc else addEdgeCnt (edgeBit 9 j gj) acc) []
                let allowed : Nat := counts.foldl (fun a (eb, _) => a ||| eb) 0
                let total : Nat := uc.masks.foldl (fun a (_, w) => a + w) 0
                if total == 0 then none
                else if !(uc.masks.all fun (m, w) => m > 0 && w > 0 && (m &&& allowed) == m) then none
                else
                  let margOk := counts.all fun (eb, cnt) =>
                    let usedE := uc.masks.foldl (fun a (m, w) => if (m &&& eb) != 0 then a + w else a) 0
                    2 * usedE ≤ cnt * total
                  if !margOk then none
                  else
                    let usedAcc' := uc.masks.foldl (fun acc (m, w) =>
                      addMaskQ m (q (uc.conjCount * w) total) acc) usedAcc
                    some (seen', usedAcc')) (some ([idPack], []))
      -- 3. Lower capacity by certified orbit rep
      let capOpt : Option (List (Nat × Q)) := rec.lower.foldl (fun accO sp =>
        match accO with
        | none => none
        | some cap =>
          match buildLowerPoly 9 rec.a sp with
          | none => none
          | some poly =>
            let wQ := q sp.qWeight rec.den
            poly.foldl (fun cO (m, val) =>
              match cO with
              | none => none
              | some c =>
                if m == 0 then some c
                else
                  match lookupMaskWit rec.maskWitnesses m with
                  | none => none
                  | some (_, rep) => some (addMaskQ rep (wQ * val) c)) (some cap)) (some [])
      match upperRes, capOpt with
      | some (seen, usedRaw), some cap =>
        if seen.length != gPacked.size then false
        else
          let usedOpt : Option (List (Nat × Q)) := usedRaw.foldl (fun accO (m, val) =>
            match accO with
            | none => none
            | some u =>
              match lookupMaskWit rec.maskWitnesses m with
              | none => none
              | some (_, rep) => some (addMaskQ rep val u)) (some [])
          match usedOpt with
          | none => false
          | some used =>
            used.all fun (rep, uVal) =>
              let cVal := match cap.find? (fun (r, _) => r == rep) with | some (_, v) => v | none => 0
              decide (uVal ≤ cVal)
      | _, _ => false

theorem orbit_cover_6_ok : checkOrbitCover6Fast orbitCover_6 = true := by
  decide +kernel

end LiebSolvable.SolvableCensus
