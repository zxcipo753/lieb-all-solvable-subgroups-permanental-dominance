module
public import LiebSolvable.GridWreathData
public import LiebSolvable.S2WrS4Rational

@[expose] public section
namespace LiebSolvable.GridWreath

/-! Core definitions, group generation, route classes, small endpoints, and corank-one
checks for Section 6 (G(16,10), S_2 wr AGammaL(1,8), S_2 wr AGL(2,3)). -/

def expUp : Q := q 27183 10000

def starConst (a k : Nat) : Q :=
  if a == 1 then (factorial k : Q)
  else if k == 1 then 1
  else (factorial (2 * k + 1) : Q) / (expUp ^ (2 * k))

def PlaneProjectionConstants : Prop :=
  (let partialSum := ((List.range 10).map (fun j => q 1 (factorial j))).foldl (· + ·) 0
   partialSum + q 11 (10 * factorial 10) < expUp) ∧
  ((List.range' 2 8).all (fun k =>
    let c : Q := q k (k + 1)
    let m : Nat := 2 * k
    decide ((1 : Q) ≤ (1 - c * c) * (1 + c * c) ^ k) &&
    decide ((m + 2) ^ (m + 2) ≤ (2 ^ (k + 2)) * ((m + 1) ^ (m + 1)))) = true) ∧
  (12 < starConst 2 3)

theorem plane_projection_constants_ok : PlaneProjectionConstants := by
  unfold PlaneProjectionConstants expUp starConst factorial
  decide +kernel

def gf8Mul (x y : Nat) : Nat :=
  let step (acc : Nat × Nat) (bit : Nat) : Nat × Nat :=
    let (val, cur) := acc
    let val' := if (y >>> bit) % 2 == 1 then val ^^^ cur else val
    let cur1 := cur <<< 1
    let cur' := if cur1 >= 8 then cur1 ^^^ 11 else cur1
    (val', cur')
  (step (step (step (0, x) 0) 1) 2).1

def genAff8 : List (List Nat) :=
  let rec fpow (k : Nat) (v : List Nat) : List (List Nat) :=
    match k with
    | 0 => []
    | k' + 1 => v :: fpow k' (v.map (fun x => gf8Mul x x))
  let basePowers := fpow 3 (List.range 8)
  (List.range' 1 7).flatMap fun a =>
    (List.range 8).flatMap fun b =>
      basePowers.map fun v => v.map fun x => (gf8Mul a x) ^^^ b

def genAff9 : List (List Nat) :=
  let pts := (List.range 3).flatMap fun x => (List.range 3).map fun y => (x, y)
  (List.range 3).flatMap fun a =>
  (List.range 3).flatMap fun b =>
  (List.range 3).flatMap fun c =>
  (List.range 3).flatMap fun d =>
    if (a * d + 3 - (b * c) % 3) % 3 == 0 then []
    else
      (List.range 3).flatMap fun h =>
      (List.range 3).map fun k =>
        pts.map fun (x, y) => 3 * ((a * x + b * y + h) % 3) + (c * x + d * y + k) % 3

def genGrid16Chunks : List (List (List Nat)) :=
  let s4 := S2WrS4.s4Perms
  let pts := (List.range 4).flatMap fun x => (List.range 4).map fun y => (x, y)
  s4.map fun p =>
    s4.flatMap fun qPerm =>
      [false, true].map fun flip =>
        pts.map fun (x, y) =>
          if flip then 4 * (p.getD y 0) + (qPerm.getD x 0)
          else 4 * (p.getD x 0) + (qPerm.getD y 0)

def genGrid16 : List (List Nat) := genGrid16Chunks.flatten

def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys

def sortNat (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertSortedNat x acc) []

def cycleType (g : List Nat) : List Nat :=
  let n := g.length
  let rec trace (fuel cur start acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      let nxt := g.getD cur 0
      if nxt == start then acc + 1 else trace f nxt start (acc + 1)
  let rec markVisited (fuel cur start vis : Nat) : Nat :=
    match fuel with
    | 0 => vis
    | f + 1 =>
      let vis' := vis ||| (1 <<< cur)
      let nxt := g.getD cur 0
      if nxt == start then vis' else markVisited f nxt start vis'
  let (_, parts) := (List.range n).foldl (fun (st : Nat × List Nat) i =>
    let (vis, acc) := st
    if (vis >>> i) % 2 == 1 then (vis, acc)
    else
      let len := trace n i i 0
      let vis' := markVisited n i i vis
      if len > 1 then (vis', len :: acc) else (vis', acc)
  ) (0, [])
  sortNat parts

def indexOfZero (g : List Nat) : Nat :=
  let rec go (i : Nat) : List Nat → Nat
    | [] => 0
    | v :: rest => if v == 0 then i else go (i + 1) rest
  go 0 g

def findRouteIdx (expected : List RouteClass) (ct : List Nat) : Option Nat :=
  let rec go (i : Nat) : List RouteClass → Option Nat
    | [] => none
    | rc :: rest => if rc.parts == ct then some i else go (i + 1) rest
  go 0 expected

def countRunsMax (xs : List Nat) : Nat :=
  let sorted := sortNat xs
  let rec go (prev cur best : Nat) : List Nat → Nat
    | [] => Nat.max cur best
    | x :: rest =>
      if x == prev then go prev (cur + 1) best rest
      else go x 1 (Nat.max cur best) rest
  match sorted with
  | [] => 0
  | x :: rest => go x 1 1 rest

def verifyRouteClassesChunks (n : Nat) (chunks : List (List (List Nat))) (expected : List RouteClass) : Bool :=
  let idPerm := List.range n
  let k := expected.length
  let initCounts : List Nat := List.replicate k 0
  let initPairs : List (List (Nat × Nat)) := List.replicate k []
  let rec updNat (idx : Nat) : List Nat → List Nat
    | [] => []
    | x :: rest => match idx with | 0 => (x + 1) :: rest | m + 1 => x :: updNat m rest
  let rec updPair (idx : Nat) (p : Nat × Nat) : List (List (Nat × Nat)) → List (List (Nat × Nat))
    | [] => []
    | xs :: rest => match idx with | 0 => (p :: xs) :: rest | m + 1 => xs :: updPair m p rest
  let processOne (st : Bool × Nat × List Nat × List (List (Nat × Nat))) (g : List Nat) :
      Bool × Nat × List Nat × List (List (Nat × Nat)) :=
    let (ok, idCnt, cnts, prs) := st
    if !ok then st
    else if g == idPerm then (true, idCnt + 1, cnts, prs)
    else
      let ct := cycleType g
      match findRouteIdx expected ct with
      | none => (false, idCnt, cnts, prs)
      | some idx =>
        let g0 := g.getD 0 0
        let cnts' := updNat idx cnts
        let prs' := if g0 == 0 then prs else updPair idx (indexOfZero g, g0) prs
        (true, idCnt, cnts', prs')
  let (okAll, idCnt, cnts, prs) := chunks.foldl (fun st ch => ch.foldl processOne st) (true, 0, initCounts, initPairs)
  if !okAll || idCnt != 1 then false
  else
    let rec checkBuckets (rcs : List RouteClass) (cs : List Nat) (ps : List (List (Nat × Nat))) : Bool :=
      match rcs, cs, ps with
      | [], [], [] => true
      | rc :: rcs', c :: cs', pairs :: ps' =>
        if c != rc.count then false
        else if n == 9 then
          let pts := List.range' 1 8
          let ok9 := pts.all fun i => pts.all fun j =>
            let negI := 3 * ((3 - (i / 3)) % 3) + ((3 - (i % 3)) % 3)
            let expVal := if i == j then rc.diag else if j == negI then rc.opp else rc.off
            pairs.countP (fun p => p == (i, j)) == expVal
          ok9 && checkBuckets rcs' cs' ps'
        else
          let diagKeys := pairs.filterMap fun (i, j) => if i == j then some i else none
          let offKeys := pairs.filterMap fun (i, j) => if i != j then some (i * n + j) else none
          let maxDiag := countRunsMax diagKeys
          let maxOff := countRunsMax offKeys
          (maxDiag == rc.diag && maxOff == rc.opp && maxOff == rc.off) && checkBuckets rcs' cs' ps'
      | _, _, _ => false
    checkBuckets expected cnts prs

def verifyRouteClasses (n : Nat) (G : List (List Nat)) (expected : List RouteClass) : Bool :=
  verifyRouteClassesChunks n [G] expected

def GroupsAndRoutesStatement : Prop :=
  genAff8.length = 168 ∧ verifyRouteClasses 8 genAff8 routeClasses8 = true ∧
  genAff9.length = 432 ∧ verifyRouteClasses 9 genAff9 routeClasses9 = true ∧
  (genGrid16Chunks.map List.length).sum = 1152 ∧
  verifyRouteClassesChunks 16 genGrid16Chunks routeClasses16 = true

theorem groups_and_routes_8_ok :
    genAff8.length = 168 ∧ verifyRouteClasses 8 genAff8 routeClasses8 = true := by
  decide +kernel

theorem groups_and_routes_9_ok :
    genAff9.length = 432 ∧ verifyRouteClasses 9 genAff9 routeClasses9 = true := by
  decide +kernel

theorem groups_and_routes_16_ok :
    (genGrid16Chunks.map List.length).sum = 1152 ∧
    verifyRouteClassesChunks 16 genGrid16Chunks routeClasses16 = true := by
  decide +kernel

theorem groups_and_routes_ok : GroupsAndRoutesStatement :=
  ⟨groups_and_routes_8_ok.1, groups_and_routes_8_ok.2,
   groups_and_routes_9_ok.1, groups_and_routes_9_ok.2,
   groups_and_routes_16_ok.1, groups_and_routes_16_ok.2⟩

def localFactors (a : Nat) (z : Q) : Q × Q × Q :=
  if a == 1 then
    let pair := 1 + z
    let tri := max (1 + 2 * z) (6 * z)
    let excess := max (0 : Q) (3 * z - 1)
    let path := 1 + 2 * z - z * z + excess * excess
    (pair, tri, path)
  else
    let pair := 1 + 2 * z
    let base := max pair (12 * z * z)
    let ks : List Q := [q 5 4, q 3 2, 2, 3, 4, 6]
    let step (acc : Q × Q) (k : Q) : Q × Q :=
      let (tri, path) := acc
      let theta := 4 / (k * (k + 2))
      let W := 2 * (1 - theta)
      let U := theta * k
      let V := theta * k * k
      let tri' := max tri (1 + (W + 2 * U) * z + V * z * z)
      let path' := max path (max (1 + (W + U) * z) (1 + 2 * U * z + V * z * z))
      (tri', path')
    let (tri, path) := ks.foldl step (base, base)
    (pair, tri, path)

def factorGridA1 : Array (Q × Q × Q) :=
  Array.ofFn (n := 256) (fun j => localFactors 1 (q j.val 256))

def factorGridA2 : Array (Q × Q × Q) :=
  Array.ofFn (n := 256) (fun j => localFactors 2 (q j.val 256))

def checkCycleConstWit (grid : Array (Q × Q × Q)) (w : CycleConstWit) : Bool :=
  if w.cDen == 0 || w.len < 2 || w.slope == 0 || w.slope > 24 then false
  else
    let rawNum := w.len * w.slope
    let g := Nat.gcd rawNum 16
    let r := rawNum / g
    let s := 16 / g
    let pTile := if w.len ≤ 3 then 0 else (w.len - 3 * w.qTile) / 2
    if w.len > 3 && 3 * w.qTile > w.len then false
    else
      let pow256r := natPow 256 r
      (List.range 256).all fun j =>
        let (fPair, fTri, fPath) := grid.getD j (1, 1, 1)
        let y : Q :=
          if w.len == 2 then fPair
          else if w.len == 3 then fTri
          else (fPath ^ w.qTile) * (fPair ^ pTile)
        let lhs := natPow (y.num.toNat * w.cDen) s * pow256r
        let rhs := natPow (y.den * w.cNum) s * natPow (j + 1) r
        rhs ≤ lhs

def checkSmallEndpoint (a : Nat) (rows : List RouteClass) (wits : List (Nat × Nat)) : Bool :=
  if rows.length != wits.length then false
  else
    let delta : Q := q 1 8
    let pairs := rows.zip wits
    let allValid := pairs.all fun (rc, (uNum, uDen)) =>
      if uDen == 0 then false
      else
        let s := rc.parts.foldl (· + ·) 0
        let base : Q := q 3 (8 * a * s)
        isUpperRoot base (q uNum uDen) s 2
    let total := pairs.foldl (fun acc (rc, (uNum, uDen)) => acc + (rc.count : Q) * q uNum uDen) (0 : Q)
    allValid && decide (total ≤ delta)

def SmallEndpointsStatement : Prop :=
  checkSmallEndpoint 1 routeClasses16 smallWit_grid16 = true ∧
  checkSmallEndpoint 2 routeClasses8 smallWit_s2aff8 = true ∧
  checkSmallEndpoint 2 routeClasses9 smallWit_s2aff9 = true

theorem small_endpoints_ok : SmallEndpointsStatement := by
  unfold SmallEndpointsStatement
  decide +kernel

def lookupCycleConst (a len slope : Nat) : Option Q :=
  let table := if a == 1 then cycleConstWitsA1 else cycleConstWitsA2
  match table.find? (fun w => w.a == a && w.len == len && w.slope == slope) with
  | some w => some (q w.cNum w.cDen)
  | none => none

def classConstProduct (a : Nat) (parts : List Nat) (slope : Nat) : Option Q :=
  parts.foldl (fun acc l =>
    match acc, lookupCycleConst a l slope with
    | some p, some c => some (p * c)
    | _, _ => none) (some 1)

def insertSortedQDesc (x : Q) : List Q → List Q
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertSortedQDesc x ys

def sortQDesc (xs : List Q) : List Q :=
  xs.foldl (fun acc x => insertSortedQDesc x acc) []

def evalPairSum (n diag opp off : Nat) (bs : List Q) : Q :=
  let indexed := bs.zipIdx
  let diagSum := bs.foldl (fun acc x => acc + x * x) (0 : Q)
  let offSum := indexed.foldl (fun acc (bi, i) =>
    indexed.foldl (fun acc2 (bj, j) =>
      if i < j then
        let m : Nat :=
          if n == 9 then
            let isOpp := if opp ≥ off then (i / 2 == j / 2) else (i + j == bs.length - 1)
            if isOpp then opp else off
          else off
        acc2 + (2 * m : Q) * bi * bj
      else acc2) acc) (0 : Q)
  (diag : Q) * diagSum + offSum

def checkRowWit (n a : Nat) (U : Q) (rc : RouteClass) (w : RowWit) : Option Q :=
  if w.nDen == 0 then none
  else
    let N : Q := q w.nNum w.nDen
    let s := rc.parts.foldl (· + ·) 0
    let natOk : Bool :=
      if w.natMode == 0 then decide (N == 1)
      else if w.natMode == 1 then
        if a != 1 || w.auxDen == 0 then false
        else
          let aux := q w.auxNum w.auxDen
          decide ((1 : Q) ≤ aux) && isUpperRoot U aux 2 s && isUpperRoot (aux - 1) N s 2
      else if w.natMode == 2 then
        match classConstProduct a rc.parts w.natParam with
        | some C => decide (U < C) && isUpperRoot (U / C) N 8 w.natParam
        | none => false
      else false
    if !natOk then none
    else if w.useCap then
      some ((rc.count : Q) * N)
    else
      if w.tDen == 0 || w.nPowDen == 0 || w.betaNum == 0 || w.betaNum > 4 then none
      else if w.bList.length != n - 1 then none
      else if w.tNum > 0 && (w.zList.length != n - 1 || w.compList.length != n - 1) then none
      else
        let t : Q := q w.tNum w.tDen
        let stepOkAndH := (List.range' 1 (n - 1)).foldl (fun (st : Bool × Q × List Q) j =>
          let (ok, prev, hs) := st
          if !ok then (false, prev, hs)
          else
            let L_int : Int := (s : Int) - 2 * ((j + 1 : Nat) : Int)
            if L_int > 0 && w.tNum > 0 then
              let (zNum, zDen) := w.zList.getD (j - 1) (0, 1)
              let (cNum, cDen) := w.compList.getD (j - 1) (1, 1)
              if zDen == 0 || cDen == 0 then (false, prev, hs)
              else
                let z := q zNum zDen
                let comp := q cNum cDen
                let L := L_int.toNat
                let denExp := if a == 1 then 2 else 3
                let compOk := isLowerRoot t z 2 L && isLowerRoot (1 + (a : Q) * z) comp L denExp
                if !compOk || comp == 0 then (false, prev, hs)
                else
                  let nxt := min prev (U / (starConst a (j + 1) * comp))
                  let ratio := if prev == 0 then 0 else nxt / prev
                  (true, nxt, ratio :: hs)
            else
              let nxt := min prev (U / starConst a (j + 1))
              let ratio := if prev == 0 then 0 else nxt / prev
              (true, nxt, ratio :: hs)
        ) (true, (1 : Q), [])
        let (ok1, _, hRev) := stepOkAndH
        if !ok1 then none
        else
          let hSorted := sortQDesc hRev
          let bs := w.bList.map (fun (bn, bd) => q bn bd)
          let bDenOk := w.bList.all (fun (_, bd) => bd != 0)
          let expNum := w.betaNum * s
          let bOk := bDenOk && (hSorted.zip bs).all (fun (hj, bj) => isUpperRoot hj bj expNum 16)
          let nPow := q w.nPowNum w.nPowDen
          let npOk := isUpperRoot N nPow (4 - w.betaNum) 4
          if !bOk || !npOk then none
          else
            let routed := (q n s) * evalPairSum n rc.diag rc.opp rc.off bs * nPow
            let finalBound := if w.tNum > 0 then max ((rc.count : Q) * t) routed else routed
            some finalBound

def checkLeaf (n a : Nat) (rows : List RouteClass) (leaf : LeafWit) : Bool :=
  if leaf.loDen == 0 || leaf.hiDen == 0 || leaf.rows.length != rows.length then false
  else
    let L0 := q leaf.loNum leaf.loDen
    let U := q leaf.hiNum leaf.hiDen
    if !(decide (L0 < U)) then false
    else
      let sumOpt := (rows.zip leaf.rows).foldl (fun acc (rc, rw) =>
        match acc, checkRowWit n a U rc rw with
        | some tot, some b => some (tot + b)
        | _, _ => none) (some (0 : Q))
      match sumOpt with
      | some tot => decide (tot ≤ L0 - 1)
      | none => false

def checkIntervalChain (startLo endHi : Q) (leaves : List LeafWit) : Bool :=
  match leaves with
  | [] => false
  | first :: _ =>
    let firstOk := first.loDen != 0 && decide (q first.loNum first.loDen == startLo)
    let rec chainOk (prevHi : Q) : List LeafWit → Bool
      | [] => decide (prevHi == endHi)
      | lf :: rest =>
        if lf.loDen == 0 || lf.hiDen == 0 then false
        else decide (q lf.loNum lf.loDen == prevHi) && chainOk (q lf.hiNum lf.hiDen) rest
    firstOk && chainOk startLo leaves

def checkIntervalCover (n a : Nat) (rows : List RouteClass) (startLo endHi : Q) (leaves : List LeafWit) : Bool :=
  checkIntervalChain startLo endHi leaves && leaves.all (checkLeaf n a rows)

def movedCount (g : List Nat) : Nat :=
  (g.zipIdx).countP (fun (v, i) => v != i)

def checkCorankOneChunks (a b : Nat) (chunks : List (List (List Nat))) : Bool :=
  let n := a * b
  let (posSum, negSum) : Nat × Nat := (List.range (n + 1)).foldl (fun (pos, neg) j =>
    let term : Nat := choose n j * natPow n (n - j) * factorial j
    if j % 2 == 0 then (pos + term, neg) else (pos, neg + term)) (0, 0)
  let cellAbs : Nat := (List.range (a + 1)).foldl (fun acc j =>
    acc + choose a j * natPow (n - 2) (a - j) * factorial j) 0
  let fa : Nat := factorial a
  let rec incAt (idx : Nat) : List Nat → List Nat
    | [] => []
    | x :: rest => match idx with | 0 => (x + 1) :: rest | m + 1 => x :: incAt m rest
  let movedCounts : List Nat := chunks.foldl (fun arr ch =>
    ch.foldl (fun arr2 g => incAt (movedCount g) arr2) arr) (List.replicate (b + 1) 0)
  let absSum : Nat := (movedCounts.zipIdx).foldl (fun acc (cnt, s) =>
    if cnt == 0 then acc else acc + cnt * natPow fa s * natPow cellAbs (b - s)) 0
  absSum + negSum ≤ posSum

def checkCorankOne (a b : Nat) (G : List (List Nat)) : Bool :=
  checkCorankOneChunks a b [G]

def s3Perms : List (List Nat) :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def CorankOneStatement : Prop :=
  checkCorankOne 1 8 genAff8 = true ∧
  checkCorankOne 1 9 genAff9 = true ∧
  checkCorankOneChunks 1 16 genGrid16Chunks = true ∧
  checkCorankOne 2 3 s3Perms = true ∧
  checkCorankOne 2 4 S2WrS4.s4Perms = true ∧
  checkCorankOne 3 4 S2WrS4.s4Perms = true ∧
  checkCorankOne 4 4 S2WrS4.s4Perms = true ∧
  checkCorankOne 2 8 genAff8 = true ∧
  checkCorankOne 2 9 genAff9 = true

theorem corank_one_ok : CorankOneStatement := by
  unfold CorankOneStatement
  decide +kernel

end LiebSolvable.GridWreath
