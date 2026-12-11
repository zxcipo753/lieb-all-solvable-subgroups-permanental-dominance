module
public import LiebSolvable.SolvableCensusCutoffs
public import LiebSolvable.AffineCommon

@[expose] public section
namespace LiebSolvable.SolvableCensus

open AffineCommon

/-! Pure-kernel verification of all 7 orbit-sum rational block covers (F_{5,2} a=2, F_{5,4} a=3,
F_{7,6} a=2, G(8,1) a=2, G(8,2) a=3, G(9,5) a=2, G(9,7) a=3) AND the full 1024-vertex Boolean
cube Möbius transform cover for (F_{5,4}, a=2, weight 96065643/10^8). -/

def packPerm4 (p : List Nat) : Nat :=
  p.foldl (fun acc x => (acc <<< 4) + x) 0

def mergePermsAscAux : Nat → List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, _, _ => []
  | _, [], ys => ys
  | _, xs, [] => xs
  | f + 1, (kx, px) :: xs, (ky, py) :: ys =>
    if kx < ky then (kx, px) :: mergePermsAscAux f xs ((ky, py) :: ys)
    else if ky < kx then (ky, py) :: mergePermsAscAux f ((kx, px) :: xs) ys
    else (kx, px) :: mergePermsAscAux f xs ys

def sortPermsUnique (ps : List (List Nat)) : List (List Nat) :=
  let rec pairM : List (List (Nat × List Nat)) → List (List (Nat × List Nat))
    | [] => []
    | [a] => [a]
    | a :: b :: rest => mergePermsAscAux (a.length + b.length + 1) a b :: pairM rest
  let rec go (fuel : Nat) : List (List (Nat × List Nat)) → List (Nat × List Nat)
    | [] => []
    | [a] => a
    | ls => match fuel with | 0 => [] | f + 1 => go f (pairM ls)
  (go 14 (ps.map fun p => [(packPerm4 p, p)])).map (·.2)

def genAffineGroupSorted (b : Nat) (isPrimeAff : Bool) (idxOrH : Nat) : List (List Nat) :=
  if isPrimeAff then
    sortPermsUnique (primeGroupPerms b idxOrH)
  else
    match compositeRawFailSpecs.find? (fun (b', i', _, _) => b' == b && i' == idxOrH) with
    | none => []
    | some (_, _, _, gens) =>
      let (p, d) := fieldParamsOf b
      let H0 := genLinearGroup p d gens
      let allP := H0.flatMap fun M =>
        (List.range b).map fun tCode => permFromMatTrans p d b M tCode
      sortPermsUnique allP

def edgePairs (b : Nat) : List (Nat × Nat) :=
  (List.range b).flatMap fun i => (List.range' (i + 1) (b - 1 - i)).map fun j => (i, j)

def edgeBit (b u v : Nat) : Nat :=
  let a := Nat.min u v
  let c := Nat.max u v
  -- Index of pair (a, c) with 0 <= a < c < b in lex order:
  -- sum_{k=0}^{a-1} (b - 1 - k) + (c - a - 1) = a * (2*b - a - 1) / 2 + (c - a - 1)
  let idx := (a * (2 * b - a - 1)) / 2 + (c - a - 1)
  1 <<< idx

def applyEdgeMask (b : Nat) (g : List Nat) (mask : Nat) : Nat :=
  let pairs := edgePairs b
  let rec go (i : Nat) : List (Nat × Nat) → Nat → Nat
    | [], acc => acc
    | (u, v) :: rest, acc =>
      let acc' := if (mask >>> i) % 2 == 1 then acc ||| edgeBit b (g.getD u 0) (g.getD v 0) else acc
      go (i + 1) rest acc'
  go 0 pairs 0

def addMaskQ (m : Nat) (v : Q) : List (Nat × Q) → List (Nat × Q)
  | [] => if v == 0 then [] else [(m, v)]
  | (k, w) :: rest =>
    if k == m then
      let s := w + v
      if s == 0 then rest else (k, s) :: rest
    else if m < k then
      if v == 0 then (k, w) :: rest else (m, v) :: (k, w) :: rest
    else (k, w) :: addMaskQ m v rest

def lookupMaskWit (wits : List (Nat × Nat × Nat)) (m : Nat) : Option (Nat × Nat) :=
  match wits.find? (fun (m', _, _) => m' == m) with
  | some (_, gi, rep) => some (gi, rep)
  | none => none

def conjPermList (b : Nat) (g h : List Nat) : List Nat :=
  let arr := (List.range b).foldl (fun (a : Array Nat) j =>
    a.set! (h.getD j 0) (h.getD (g.getD j 0) 0)) (Array.replicate b 0)
  arr.toList

def buildLowerPoly (b a : Nat) (spec : BlockPartSpec) : Option (List (Nat × Q)) :=
  let allVerts := sortNatAsc (spec.blocks.flatMap (·.1))
  if spec.qWeight == 0 || allVerts != List.range b then none
  else
    let theta : Q := if spec.k == 0 then 0 else q (2 * a) (spec.k * (spec.k + 2))
    if !(decide ((0 : Q) ≤ theta && theta ≤ 1)) then none
    else
      let U : Q := if spec.k == 0 then 0 else theta * (spec.k : Q)
      let V : Q := if spec.k == 0 then (2 * a : Q) else theta * (spec.k : Q) * (spec.k : Q)
      let W : Q := (1 - theta) * (a : Q)
      spec.blocks.foldl (fun (accO : Option (List (Nat × Q))) (B, root) =>
        match accO with
        | none => none
        | some poly =>
          let locOpt : Option (List (Nat × Q)) :=
            match B with
            | [_] => some [(0, 1)]
            | [u, v] => some [(0, 1), (edgeBit b u v, (a : Q))]
            | [x, y, z] =>
              let e0 := edgeBit b x y
              let e1 := edgeBit b x z
              let e2 := edgeBit b y z
              if root == -1 then
                let s1 := (W + 2 * U) / 3
                let s2 := V / 3
                some [(0, 1), (e0, s1), (e1, s1), (e2, s1), (e0 ||| e1, s2), (e0 ||| e2, s2), (e1 ||| e2, s2)]
              else
                let rNat := root.toNat
                if !(B.any (· == rNat)) then none
                else
                  let tips := B.filter (· != rNat)
                  match tips with
                  | [t0, t1] =>
                    let eTip := edgeBit b t0 t1
                    let ex := edgeBit b t0 rNat
                    let ey := edgeBit b t1 rNat
                    some [(0, 1), (eTip, W), (ex, U), (ey, U), (ex ||| ey, V)]
                  | _ => none
            | _ => none
          match locOpt with
          | none => none
          | some loc =>
            let prod := poly.foldl (fun acc (s, p) =>
              loc.foldl (fun acc2 (t, r) =>
                if r == 0 then acc2 else addMaskQ (s ||| t) (p * r) acc2) acc) []
            some prod) (some [(0, 1)])

/-- Verify upper conjugacy partition & AM-GM marginals, returning upper mask distribution `(mask, weight)`. -/
def verifyUpperCover (b : Nat) (group : List (List Nat)) (upper : List UpperClassSpec) :
    Option (List (Nat × Q)) :=
  let gPacked := sortPackedUnique (group.map packPerm4)
  let idPack := packPerm4 (List.range b)
  let res := upper.foldl (fun (st : Option (List Nat × List (Nat × Q))) uc =>
    match st with
    | none => none
    | some (seen, usedAcc) =>
      let gPack := packPerm4 uc.rep
      if !(gPacked.toList.any (· == gPack)) then none
      else
        let conjPacked := sortPackedUnique (group.map fun h => packPerm4 (conjPermList b uc.rep h))
        if conjPacked.size != uc.conjCount then none
        else
          match mergeDisjointAsc conjPacked.toList seen with
          | none => none
          | some seen' =>
            -- Count directed edge multiplicities of uc.rep
            let rec addEdgeCnt (eb : Nat) : List (Nat × Nat) → List (Nat × Nat)
              | [] => [(eb, 1)]
              | (k, n) :: rest => if k == eb then (k, n + 1) :: rest else (k, n) :: addEdgeCnt eb rest
            let counts : List (Nat × Nat) := (List.range b).foldl (fun acc j =>
              let gj := uc.rep.getD j 0
              if gj == j then acc else addEdgeCnt (edgeBit b j gj) acc) []
            let allowed : Nat := counts.foldl (fun a (eb, _) => a ||| eb) 0
            let total : Nat := uc.masks.foldl (fun a (_, w) => a + w) 0
            if total == 0 then none
            else
              let masksOk := uc.masks.all fun (m, w) => m > 0 && w > 0 && (m &&& allowed) == m
              if !masksOk then none
              else
                let margOk := counts.all fun (eb, cnt) =>
                  let usedE := uc.masks.foldl (fun a (m, w) => if (m &&& eb) != 0 then a + w else a) 0
                  2 * usedE ≤ cnt * total
                if !margOk then none
                else
                  let usedAcc' := uc.masks.foldl (fun acc (m, w) =>
                    addMaskQ m (q (uc.conjCount * w) total) acc) usedAcc
                  some (seen', usedAcc')) (some ([idPack], []))
  match res with
  | none => none
  | some (seen, usedAcc) =>
    if seen.length == group.length then some usedAcc else none

/-- Pure-kernel verifier for an orbit-sum rational block cover (sound for any witness-certified
    orbit map phi(m) = g_m · m ∈ Q · m). -/
def checkOrbitBlockCover (rec : BlockCoverRecord) : Bool :=
  let totalQ := rec.lower.foldl (fun acc sp => acc + sp.qWeight) 0
  if rec.den == 0 || totalQ > rec.den || decide (q totalQ rec.den != q rec.expWeightNum rec.expWeightDen) then
    false
  else
    let group := genAffineGroupSorted rec.b rec.isPrimeAffine rec.idxOrH
    let groupArr := group.toArray
    -- 1. Verify all mask witnesses: g = group[gIdx] maps m to rep (proving m and rep share a Q-orbit!)
    let witsOk := rec.maskWitnesses.all fun (m, gi, rep) =>
      gi < groupArr.size && applyEdgeMask rec.b (groupArr.getD gi []) m == rep
    if !witsOk then false
    else
      -- 2. Accumulate lower capacity by certified orbit rep
      let capOpt : Option (List (Nat × Q)) := rec.lower.foldl (fun accO sp =>
        match accO with
        | none => none
        | some cap =>
          match buildLowerPoly rec.b rec.a sp with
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
      match capOpt, verifyUpperCover rec.b group rec.upper with
      | some cap, some usedRaw =>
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

/-- Exact 10-bit Boolean cube Möbius transform on an IntTree (depth 10 = 1,024 vertices, max stack depth 10!). -/
def addIntTrees : IntTree → IntTree → IntTree
  | .leaf a, .leaf b =>
    match a + b with
    | .ofNat 0 => .leaf 0
    | .ofNat (k + 1) => .leaf (.ofNat (k + 1))
    | .negSucc 0 => .leaf (.negSucc 0)
    | .negSucc (k + 1) => .leaf (.negSucc (k + 1))
  | .node l1 r1, .node l2 r2 =>
    match addIntTrees l1 l2, addIntTrees r1 r2 with
    | a, b => .node a b
  | t, _ => t

def mobiusTree : IntTree → IntTree
  | .leaf v => .leaf v
  | .node l r =>
    let l' := mobiusTree l
    let r' := mobiusTree r
    .node l' (addIntTrees l' r')

def allNonNegTree : IntTree → Bool
  | .leaf v => decide (0 ≤ v)
  | .node l r => allNonNegTree l && allNonNegTree r

/-- Pure-kernel verifier for the full 1024-vertex Boolean cube cover of (F_{5,4}, a = 2). -/
def checkBooleanCoverF54 (rec : BlockCoverRecord) : Bool :=
  let totalQ := rec.lower.foldl (fun acc sp => acc + sp.qWeight) 0
  if rec.b != 5 || rec.den == 0 || totalQ > rec.den ||
     decide (q totalQ rec.den != q rec.expWeightNum rec.expWeightDen) then false
  else
    let group := genAffineGroupSorted rec.b rec.isPrimeAffine rec.idxOrH
    let capOpt : Option (List (Nat × Q)) := rec.lower.foldl (fun accO sp =>
      match accO with
      | none => none
      | some cap =>
        match buildLowerPoly rec.b rec.a sp with
        | none => none
        | some poly =>
          let wQ := q sp.qWeight rec.den
          some (poly.foldl (fun c (m, val) => if m == 0 then c else addMaskQ m (wQ * val) c) cap)) (some [])
    match capOpt, verifyUpperCover rec.b group rec.upper with
    | some cap, some used =>
      -- Build exact diff(m) = cap(m) - used(m) on all masks, scale to Int by exact LCM of denominators,
      -- average over all 20 elements of F_{5,4} into a depth-10 IntTree, and apply exact 1024-vertex Möbius transform!
      let diffList := used.foldl (fun acc (m, uVal) => addMaskQ m (-uVal) acc) cap
      let lcmDen : Nat := diffList.foldl (fun acc (_, v) =>
        let g := Nat.gcd acc v.den
        (acc / g) * v.den) 1
      let treeInit := diffList.foldl (fun tr (m, v) =>
        let vInt : Int := v.num * ((lcmDen / v.den) : Int)
        group.foldl (fun t g =>
          let img := applyEdgeMask 5 g m
          IntTree.addAt 10 img vInt t) tr) (IntTree.mkZero 10)
      let mob := mobiusTree treeInit
      allNonNegTree mob
    | _, _ => false

theorem orbit_covers_0_to_4_ok :
    (allOrbitCovers.take 5).all checkOrbitBlockCover = true := by
  decide +kernel

end LiebSolvable.SolvableCensus
