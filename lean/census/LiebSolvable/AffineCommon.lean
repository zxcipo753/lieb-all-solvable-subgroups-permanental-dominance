module
public import LiebSolvable.AffineSpectralData
public import LiebSolvable.GridWreathIntervals

@[expose] public section
namespace LiebSolvable.AffineCommon

/-! Shared pure-kernel engine for Theorem 3 (real-orbit P_3-forest certificates for
AGammaL(1,8) at slope 19/25 and AGL(2,3) at slope 23/25).
Uses:
  1. Unrolled 4-bit-per-entry packed permutation conjugation/inversion (zero List allocations),
  2. Depth-8 / depth-10 binary trees (`IntTree`) for O(log R) functional updates in the kernel,
  3. Exact common integer denominator scaling (`commonDen % d == 0`) eliminating all Rat.gcd overhead. -/

/-- Universal algebraic core of the P_3 two-edge path bound (Eq. (20)):
    x(1-y) + y(1-x) - 2ab = (a - b)^2 whenever a^2 = x(1-y) and b^2 = y(1-x). -/
def P3PathAlgebra : Prop :=
  ∀ x y a b : Q, a ^ 2 = x * (1 - y) → b ^ 2 = y * (1 - x) →
    x * (1 - y) + y * (1 - x) - 2 * a * b = (a - b) ^ 2

theorem p3_path_algebra_ok : P3PathAlgebra := by
  intro x y a b ha hb
  grind

/-! ### Exact trace-simplex Lagrange spectral atom matrix inversions M_d * M_d^{-1} = I_d (d = 2..9) -/

def spectralMatrixEntry (d k j : Nat) : Q :=
  if j ≤ k then q (choose k j) (choose d j) * (q d k) ^ j else 0

def spectralDegrees (d : Nat) : List Nat :=
  0 :: List.range' 2 (d - 1)

def verifySpectralInverse (d : Nat) : Bool :=
  let degs := spectralDegrees d
  let invM := spectralInvData d
  if invM.length != d then false
  else
    let ks := List.range' 1 d
    let M : List (List Q) := ks.map fun k => degs.map fun j => spectralMatrixEntry d k j
    (List.range d).all fun i =>
      let rowM := M.getD i []
      (List.range d).all fun j =>
        let dot := (List.range d).foldl (fun acc t =>
          acc + (rowM.getD t 0) * ((invM.getD t []).getD j 0)) (0 : Q)
        let target : Q := if i == j then 1 else 0
        decide (dot == target)

def SpectralInversesStatement : Prop :=
  (List.range' 2 8).all verifySpectralInverse = true

theorem spectral_inverses_ok : SpectralInversesStatement := by
  unfold SpectralInversesStatement
  decide +kernel

/-! ### O(log R) pure binary tree for kernel-fast integer accumulation -/

inductive IntTree where
  | leaf (v : Int)
  | node (l r : IntTree)
  deriving Repr, DecidableEq

def IntTree.mkZero : Nat → IntTree
  | 0 => .leaf 0
  | d + 1 =>
    let sub := IntTree.mkZero d
    .node sub sub

def IntTree.addAt : Nat → Nat → Int → IntTree → IntTree
  | 0, _, delta, .leaf v =>
    match v + delta with
    | .ofNat 0 => .leaf 0
    | .ofNat (k + 1) => .leaf (.ofNat (k + 1))
    | .negSucc 0 => .leaf (.negSucc 0)
    | .negSucc (k + 1) => .leaf (.negSucc (k + 1))
  | d + 1, idx, delta, .node l r =>
    if idx % 2 == 0 then
      match IntTree.addAt d (idx / 2) delta l with
      | .leaf v => .node (.leaf v) r
      | .node a b => .node (.node a b) r
    else
      match IntTree.addAt d (idx / 2) delta r with
      | .leaf v => .node l (.leaf v)
      | .node a b => .node l (.node a b)
  | _, _, _, t => t

def IntTree.getAt : Nat → Nat → IntTree → Int
  | 0, _, .leaf v => v
  | d + 1, idx, .node l r =>
    if idx % 2 == 0 then IntTree.getAt d (idx / 2) l
    else IntTree.getAt d (idx / 2) r
  | _, _, _ => 0

def IntTree.nonZeroEntries (depth limit : Nat) (t : IntTree) : List (Nat × Int) :=
  let rec go (d bitVal base : Nat) : IntTree → List (Nat × Int) → List (Nat × Int)
    | .leaf v, acc => if base < limit && v != 0 then (base, v) :: acc else acc
    | .node l r, acc =>
      let accR := go (d - 1) (bitVal * 2) (base + bitVal) r acc
      go (d - 1) (bitVal * 2) base l accR
  go depth 1 0 t []

/-! ### Unrolled packed permutation arithmetic (4 bits per entry, MSB = entry 0) -/

def packPerm (p : List Nat) : Nat :=
  p.foldl (fun acc x => (acc <<< 4) + x) 0

@[inline] def getNib (n v i : Nat) : Nat :=
  (v >>> (4 * (n - 1 - i))) % 16

@[inline] def getNib8 (v i : Nat) : Nat := (v >>> (4 * (7 - i))) % 16
@[inline] def getNib9 (v i : Nat) : Nat := (v >>> (4 * (8 - i))) % 16

def invPacked8 (p : Nat) : Nat :=
  (0 <<< (4 * (7 - ((p >>> 28) % 16)))) +
  (1 <<< (4 * (7 - ((p >>> 24) % 16)))) +
  (2 <<< (4 * (7 - ((p >>> 20) % 16)))) +
  (3 <<< (4 * (7 - ((p >>> 16) % 16)))) +
  (4 <<< (4 * (7 - ((p >>> 12) % 16)))) +
  (5 <<< (4 * (7 - ((p >>> 8) % 16)))) +
  (6 <<< (4 * (7 - ((p >>> 4) % 16)))) +
  (7 <<< (4 * (7 - (p % 16))))

def conjPacked8 (p h : Nat) : Nat :=
  let h0 := (h >>> 28) % 16
  let h1 := (h >>> 24) % 16
  let h2 := (h >>> 20) % 16
  let h3 := (h >>> 16) % 16
  let h4 := (h >>> 12) % 16
  let h5 := (h >>> 8) % 16
  let h6 := (h >>> 4) % 16
  let h7 := h % 16
  (getNib8 h ((p >>> 28) % 16) <<< (4 * (7 - h0))) +
  (getNib8 h ((p >>> 24) % 16) <<< (4 * (7 - h1))) +
  (getNib8 h ((p >>> 20) % 16) <<< (4 * (7 - h2))) +
  (getNib8 h ((p >>> 16) % 16) <<< (4 * (7 - h3))) +
  (getNib8 h ((p >>> 12) % 16) <<< (4 * (7 - h4))) +
  (getNib8 h ((p >>> 8) % 16) <<< (4 * (7 - h5))) +
  (getNib8 h ((p >>> 4) % 16) <<< (4 * (7 - h6))) +
  (getNib8 h (p % 16) <<< (4 * (7 - h7)))

def invPacked9 (p : Nat) : Nat :=
  (0 <<< (4 * (8 - ((p >>> 32) % 16)))) +
  (1 <<< (4 * (8 - ((p >>> 28) % 16)))) +
  (2 <<< (4 * (8 - ((p >>> 24) % 16)))) +
  (3 <<< (4 * (8 - ((p >>> 20) % 16)))) +
  (4 <<< (4 * (8 - ((p >>> 16) % 16)))) +
  (5 <<< (4 * (8 - ((p >>> 12) % 16)))) +
  (6 <<< (4 * (8 - ((p >>> 8) % 16)))) +
  (7 <<< (4 * (8 - ((p >>> 4) % 16)))) +
  (8 <<< (4 * (8 - (p % 16))))

def conjPacked9 (p h : Nat) : Nat :=
  let h0 := (h >>> 32) % 16
  let h1 := (h >>> 28) % 16
  let h2 := (h >>> 24) % 16
  let h3 := (h >>> 20) % 16
  let h4 := (h >>> 16) % 16
  let h5 := (h >>> 12) % 16
  let h6 := (h >>> 8) % 16
  let h7 := (h >>> 4) % 16
  let h8 := h % 16
  (getNib9 h ((p >>> 32) % 16) <<< (4 * (8 - h0))) +
  (getNib9 h ((p >>> 28) % 16) <<< (4 * (8 - h1))) +
  (getNib9 h ((p >>> 24) % 16) <<< (4 * (8 - h2))) +
  (getNib9 h ((p >>> 20) % 16) <<< (4 * (8 - h3))) +
  (getNib9 h ((p >>> 16) % 16) <<< (4 * (8 - h4))) +
  (getNib9 h ((p >>> 12) % 16) <<< (4 * (8 - h5))) +
  (getNib9 h ((p >>> 8) % 16) <<< (4 * (8 - h6))) +
  (getNib9 h ((p >>> 4) % 16) <<< (4 * (8 - h7))) +
  (getNib9 h (p % 16) <<< (4 * (8 - h8)))

@[inline] def invPacked (n p : Nat) : Nat :=
  if n == 8 then invPacked8 p else invPacked9 p

@[inline] def conjPacked (n p h : Nat) : Nat :=
  if n == 8 then conjPacked8 p h else conjPacked9 p h

def mergeUniqueAscAux : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _, [], ys => ys
  | _, xs, [] => xs
  | f + 1, x :: xs, y :: ys =>
    if x < y then x :: mergeUniqueAscAux f xs (y :: ys)
    else if y < x then y :: mergeUniqueAscAux f (x :: xs) ys
    else x :: mergeUniqueAscAux f xs ys

def mergeUniqueAsc (xs ys : List Nat) : List Nat :=
  mergeUniqueAscAux (xs.length + ys.length + 1) xs ys

def mergeDisjointAscAux : Nat → List Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _, [], ys => some ys
  | _, xs, [] => some xs
  | f + 1, x :: xs, y :: ys =>
    if x == y then none
    else if x < y then
      match mergeDisjointAscAux f xs (y :: ys) with
      | none => none
      | some zs => some (x :: zs)
    else
      match mergeDisjointAscAux f (x :: xs) ys with
      | none => none
      | some zs => some (y :: zs)

def mergeDisjointAsc (xs ys : List Nat) : Option (List Nat) :=
  mergeDisjointAscAux (xs.length + ys.length + 1) xs ys

def sortPackedUnique (xs : List Nat) : Array Nat :=
  let rec pairMerge : List (List Nat) → List (List Nat)
    | [] => []
    | [a] => [a]
    | a :: b :: rest => mergeUniqueAsc a b :: pairMerge rest
  let rec go (fuel : Nat) : List (List Nat) → List Nat
    | [] => []
    | [a] => a
    | ls =>
      match fuel with
      | 0 => []
      | f + 1 => go f (pairMerge ls)
  let init := xs.map (fun x => [x])
  (go 16 init).toArray

def genAff8Packed : Array Nat :=
  sortPackedUnique (GridWreath.genAff8.map packPerm)

def genAff9Packed : Array Nat :=
  sortPackedUnique (GridWreath.genAff9.map packPerm)

/-! ### Cycle types, partitions, and symmetric-group class sizes -/

def insertSortedNatDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: insertSortedNatDesc x ys

def sortNatDesc (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertSortedNatDesc x acc) []

def cycleShapePacked (n p : Nat) : List Nat :=
  let rec trace (fuel cur start acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      let nxt := getNib n p cur
      if nxt == start then acc + 1 else trace f nxt start (acc + 1)
  let rec mark (fuel cur start vis : Nat) : Nat :=
    match fuel with
    | 0 => vis
    | f + 1 =>
      let vis' := vis ||| (1 <<< cur)
      let nxt := getNib n p cur
      if nxt == start then vis' else mark f nxt start vis'
  let (_, parts) := (List.range n).foldl (fun (st : Nat × List Nat) i =>
    let (vis, acc) := st
    if (vis >>> i) % 2 == 1 then (vis, acc)
    else
      let len := trace n i i 0
      let vis' := mark n i i vis
      (vis', len :: acc)
  ) (0, [])
  sortNatDesc parts

def classSize (shape : List Nat) : Nat :=
  let n := shape.foldl (· + ·) 0
  let uniq := shape.eraseDups
  let denom := uniq.foldl (fun acc k =>
    let m := shape.countP (fun x => x == k)
    acc * (natPow k m) * factorial m) 1
  factorial n / denom

/-! ### Lex-minimal canonical orbit-stabilizer verification (proves disjoint complete partition of S_n) -/

def verifyOrbitRange (n : Nat) (G : Array Nat) (allShapes : Array (List Nat))
    (orbits : Array (Nat × Nat × Nat)) (startIdx count : Nat) : Bool :=
  let gSize := G.size
  let twoG := 2 * gSize
  (List.range count).all fun off =>
    let idx := startIdx + off
    if idx ≥ orbits.size then true
    else
      let (rep, sz, shIdx) := orbits.getD idx (0, 0, 0)
      let strictPrev := if idx == 0 then true else (orbits.getD (idx - 1) (0, 0, 0)).1 < rep
      let shOk := cycleShapePacked n rep == allShapes.getD shIdx []
      let repInv := invPacked n rep
      let (lexOk, stab) := G.foldl (fun (st : Bool × Nat) h =>
        let (ok, cnt) := st
        if !ok then (false, cnt)
        else
          let c0 := conjPacked n rep h
          let c1 := conjPacked n repInv h
          if c0 < rep || c1 < rep then (false, cnt)
          else
            let cnt' := cnt + (if c0 == rep then 1 else 0) + (if c1 == rep then 1 else 0)
            (true, cnt')) (true, 0)
      strictPrev && shOk && lexOk && stab > 0 && twoG % stab == 0 && twoG / stab == sz

def verifyOrbitTotals (n : Nat) (allShapes : Array (List Nat)) (orbits : Array (Nat × Nat × Nat)) : Bool :=
  let total := orbits.foldl (fun acc (_, sz, _) => acc + sz) 0
  let shapeOk := (List.range allShapes.size).all fun si =>
    let sh := allShapes.getD si []
    let sumSh := orbits.foldl (fun acc (_, sz, idx) => if idx == si then acc + sz else acc) 0
    sumSh == classSize sh
  total == factorial n && shapeOk

/-! ### Exact local permutation polynomials on blocks (I, P, D, M, L, F, S) -/

def partitionsAux : Nat → Nat → Nat → List (List Nat)
  | _, 0, _ => [[]]
  | 0, _, _ => []
  | fuel + 1, n, limit =>
    let kMax := Nat.min n limit
    (List.range kMax).flatMap fun i =>
      let k := kMax - i
      (partitionsAux fuel (n - k) k).map (k :: ·)

def partitions (n : Nat) : List (List Nat) := partitionsAux n n n

def polyAdd (p qPoly : List (List Nat × Q)) : List (List Nat × Q) :=
  let insertTerm (acc : List (List Nat × Q)) (kv : List Nat × Q) : List (List Nat × Q) :=
    let (k, v) := kv
    if v == 0 then acc
    else
      let rec go : List (List Nat × Q) → List (List Nat × Q)
        | [] => [(k, v)]
        | (k', v') :: rest =>
          if k == k' then
            let s := v' + v
            if s == 0 then rest else (k', s) :: rest
          else (k', v') :: go rest
      go acc
  qPoly.foldl insertTerm p

def polyScale (c : Q) (p : List (List Nat × Q)) : List (List Nat × Q) :=
  if c == 0 then [] else p.map fun (k, v) => (k, c * v)

def polyDiff (p qPoly : List (List Nat × Q)) : List (List Nat × Q) :=
  polyAdd p (polyScale (-1) qPoly)

def polyDisjoint (p qPoly : List (List Nat × Q)) : List (List Nat × Q) :=
  p.foldl (fun acc (s, v) =>
    qPoly.foldl (fun acc2 (t, w) =>
      polyAdd acc2 [(sortNatDesc (s ++ t), v * w)]) acc) []

def polyOne (d : Nat) : List (List Nat × Q) :=
  [(List.replicate d 1, 1)]

def polyPerm (d : Nat) : List (List Nat × Q) :=
  (partitions d).map fun s => (s, (classSize s : Q))

def polyDet (d : Nat) : List (List Nat × Q) :=
  (partitions d).map fun s =>
    let sign : Q := if (d - s.length) % 2 == 0 then 1 else -1
    (s, sign * (classSize s : Q))

def polyMatch (d k : Nat) : List (List Nat × Q) :=
  if 2 * k ≤ d then [(List.replicate k 2 ++ List.replicate (d - 2 * k) 1, 1)] else []

def polySpectral (d r : Nat) : List (List Nat × Q) :=
  let degs := spectralDegrees d
  let invM := spectralInvData d
  let coeffs := invM.map fun row => row.getD (r - 1) 0
  (degs.zip coeffs).foldl (fun acc (j, v) =>
    polyAdd acc (polyScale v (polyDisjoint (polyDet j) (polyOne (d - j))))) []

inductive LocalAtom where
  | I (d : Nat)
  | P (d : Nat)
  | D (d : Nat)
  | M (d k : Nat)
  | L (d k : Nat)
  | F (d k : Nat)
  | S (d r : Nat)
  deriving Repr, DecidableEq

def evalAtom : LocalAtom → List (List Nat × Q)
  | .I d => polyOne d
  | .P d => polyPerm d
  | .D d => polyDet d
  | .M d k => polyMatch d k
  | .L d k => polyDiff (polyPerm d) (polyDisjoint (polyPerm k) (polyPerm (d - k)))
  | .F d k => polyDiff (polyDisjoint (polyDet k) (polyDet (d - k))) (polyDet d)
  | .S d r => polySpectral d r

def evalWord (atoms : List LocalAtom) : List (List Nat × Q) :=
  atoms.foldl (fun acc tok => polyDisjoint acc (evalAtom tok)) [([], 1)]

def permsNat (d : Nat) : List (List Nat) :=
  let rec go : Nat → List Nat → List (List Nat)
    | 0, _ => [[]]
    | f + 1, xs =>
      xs.flatMap fun x =>
        (go f (xs.filter (· != x))).map (x :: ·)
  go d (List.range d)

/-! ### Exact witness-certified orbit mapping with IntTree O(log R) accumulation -/

/-- O(N) bottom-up binary lookup tree (MSB at root, zero O(N^2) Array.getD scans!). -/
inductive NatTree where
  | leaf (v : Nat)
  | node (l r : NatTree)
  deriving Repr, DecidableEq

def NatTree.mkZero : Nat → NatTree
  | 0 => .leaf 0
  | d + 1 =>
    let sub := NatTree.mkZero d
    .node sub sub

def NatTree.ofList (depth : Nat) (xs : List Nat) : NatTree :=
  let rec pairUp (z : NatTree) : List NatTree → List NatTree
    | [] => []
    | [a] => [.node a z]
    | a :: b :: rest => .node a b :: pairUp z rest
  let rec build (d : Nat) (z : NatTree) (ts : List NatTree) : NatTree :=
    match d with
    | 0 => match ts with | t :: _ => t | [] => z
    | d' + 1 =>
      let z' := .node z z
      match ts with
      | [] => z'
      | _ => build d' z' (pairUp z ts)
  let leaves := xs.map NatTree.leaf
  build depth (.leaf 0) leaves

def NatTree.ofArray (depth : Nat) (arr : Array Nat) : NatTree :=
  NatTree.ofList depth arr.toList

def NatTree.getAtAux : Nat → Nat → Nat → NatTree → Nat
  | 0, _, _, .leaf v => v
  | d + 1, half, idx, .node l r =>
    if idx < half then NatTree.getAtAux d (half / 2) idx l
    else NatTree.getAtAux d (half / 2) (idx - half) r
  | _, _, _, _ => 0

def NatTree.getAt (depth idx : Nat) (t : NatTree) : Nat :=
  let half := if depth == 0 then 0 else (1 <<< (depth - 1))
  NatTree.getAtAux depth half idx t

def verifyWitnessFast (n gSize orbSize gDepth oDepth : Nat) (gTree oTree : NatTree)
    (pPacked wit : Nat) : Option Nat :=
  let flip := wit % 2
  let tmp := wit / 2
  let hIdx := tmp % gSize
  let oid := tmp / gSize
  if oid ≥ orbSize || hIdx ≥ gSize then none
  else
    let h := NatTree.getAt gDepth hIdx gTree
    let pEff := if flip == 1 then invPacked n pPacked else pPacked
    let rep := NatTree.getAt oDepth oid oTree
    if conjPacked n pEff h == rep then some oid else none

/-- Build and witness-certify a cut table into sparse `(shapeTuple, totalCount, List (oid, count))`. -/
def buildCutTableFast (n gSize orbSize gDepth oDepth : Nat) (gTree oTree : NatTree)
    (cut : List (List Nat)) (wits : Array Nat) : Option (List (List (List Nat) × Nat × List (Nat × Int))) :=
  let blockPerms := cut.map fun b => (b, permsNat b.length)
  let totalPerms := blockPerms.foldl (fun acc (_, ps) => acc * ps.length) 1
  if wits.size != totalPerms then none
  else
    let blockPermsWithShape := blockPerms.map fun (b, ps) =>
      let shs := ps.map fun lp => cycleShapePacked lp.length (packPerm lp)
      (b, ps.zip shs)
    let rec enumProd : List (List Nat × List (List Nat × List Nat)) → List (List (List Nat × List Nat × List Nat))
      | [] => [[]]
      | (b, lps) :: rest =>
        let tails := enumProd rest
        lps.flatMap fun (lp, sh) => tails.map fun t => (b, lp, sh) :: t
    let allTuples := enumProd blockPermsWithShape
    let applyTuple (tup : List (List Nat × List Nat × List Nat)) : Nat × List (List Nat) :=
      -- Direct nibble sum over disjoint blocks covering {0..n-1} (zero Array allocation!)
      let packed := tup.foldl (fun acc (b, lp, _) =>
        (b.zip lp).foldl (fun acc2 (srcPos, dstIdx) =>
          let dstVal := b.getD dstIdx 0
          acc2 + (dstVal <<< (4 * (n - 1 - srcPos)))) acc) 0
      (packed, tup.map fun (_, _, sh) => sh)
    let witList := wits.toList
    let rec checkAll (ts : List (List (List Nat × List Nat × List Nat))) (ws : List Nat)
        (tbl : List (List (List Nat) × Nat × IntTree)) : Option (List (List (List Nat) × Nat × IntTree)) :=
      match ts, ws with
      | [], [] => some tbl
      | tup :: ts', wit :: ws' =>
        let (pPack, shs) := applyTuple tup
        match verifyWitnessFast n gSize orbSize gDepth oDepth gTree oTree pPack wit with
        | none => none
        | some oid =>
          let rec addTo : List (List (List Nat) × Nat × IntTree) → List (List (List Nat) × Nat × IntTree)
            | [] => [(shs, 1, IntTree.addAt oDepth oid 1 (IntTree.mkZero oDepth))]
            | (k, tot, tr) :: rest =>
              if k == shs then (k, tot + 1, IntTree.addAt oDepth oid 1 tr) :: rest
              else (k, tot, tr) :: addTo rest
          checkAll ts' ws' (addTo tbl)
      | _, _ => none
    match checkAll allTuples witList [] with
    | none => none
    | some tbl =>
      some (tbl.map fun (shs, tot, tr) => (shs, tot, IntTree.nonZeroEntries oDepth orbSize tr))

/-! ### Exact pure-Int common-denominator certificate checker (zero Rat.gcd in loop!) -/

def allEdges (n : Nat) : Array (Nat × Nat) :=
  let rec go (i : Nat) : List (Nat × Nat) :=
    if i ≥ n then []
    else ((List.range' (i + 1) (n - 1 - i)).map (fun j => (i, j))) ++ go (i + 1)
  (go 0).toArray

def verifyUpperInt (n gSize orbSize gDepth oDepth : Nat) (G : Array Nat) (gTree oTree : NatTree)
    (upperClasses : List (List Nat × Nat × List (Nat × Nat × List Nat)))
    (commonDen : Nat) : Option IntTree :=
  let edges := allEdges n
  let idPack := packPerm (List.range n)
  let initSeen : List Nat := [idPack]
  let initU := IntTree.mkZero oDepth
  let res := upperClasses.foldl (fun (st : Option (List Nat × IntTree)) (gList, clsCnt, forests) =>
    match st with
    | none => none
    | some (seen, accU) =>
      let gPack := packPerm gList
      if !(G.toList.any (· == gPack)) then none
      else
        let conjArr := sortPackedUnique (G.toList.map fun h => conjPacked n gPack h)
        if conjArr.size != clsCnt then none
        else
          match mergeDisjointAsc conjArr.toList seen with
          | none => none
          | some seen' =>
          let dirCounts : List (Nat × Nat) :=
            (List.range edges.size).filterMap fun eid =>
              let (u, v) := edges.getD eid (0, 0)
              let c := (if gList.getD u 0 == v then 1 else 0) + (if gList.getD v 0 == u then 1 else 0)
              if c > 0 then some (eid, c) else none
          let activeEids := dirCounts.map (·.1)
          let mEdges := activeEids.length
          let totalMult := forests.foldl (fun a (_, mult, _) => a + mult) 0
          if totalMult == 0 then none
          else
            let fRes := forests.foldl (fun (fst : Option (List Nat × Array Nat × IntTree)) (mask, mult, wits) =>
              match fst with
              | none => none
              | some (seenMasks, incArr, treeU) =>
                if mask == 0 || mask ≥ (1 <<< mEdges) || mult == 0 || seenMasks.any (· == mask) then none
                else
                  let selEids := (List.range mEdges).filterMap fun j =>
                    if (mask >>> j) % 2 == 1 then some (activeEids.getD j 0) else none
                  if selEids.isEmpty then none
                  else
                    let adj : Array (List Nat) := selEids.foldl (fun a eid =>
                      let (u, v) := edges.getD eid (0, 0)
                      let a1 := a.set! u (v :: a.getD u [])
                      a1.set! v (u :: a1.getD v [])) (Array.replicate n [])
                    let degOk := adj.toList.all (fun ns => ns.length ≤ 2)
                    let compOk := selEids.all fun eid =>
                      let (u, v) := edges.getD eid (0, 0)
                      Nat.min (adj.getD u []).length (adj.getD v []).length == 1
                    if !degOk || !compOk then none
                    else
                      let k2Choices : List (List (List Nat)) := selEids.filterMap fun eid =>
                        let (u, v) := edges.getD eid (0, 0)
                        if (adj.getD u []).length == 1 && (adj.getD v []).length == 1 then some [[u, v]]
                        else none
                      let p3Choices : List (List (List Nat)) := (List.range n).filterMap fun v =>
                        let ends := (adj.getD v []).reverse
                        match ends with
                        | [a, b] => some [[a, v], [v, b], [a, v, b], [b, v, a]]
                        | _ => none
                      let allChoices := k2Choices ++ p3Choices
                      let rec prodChoices : List (List (List Nat)) → List (List (List Nat))
                        | [] => [[]]
                        | cs :: rest =>
                          let tails := prodChoices rest
                          cs.flatMap fun c => tails.map (c :: ·)
                      let cycTuples := prodChoices allChoices
                      let denC := cycTuples.length
                      let termDen := totalMult * denC
                      if wits.length != denC || denC == 0 || commonDen % termDen != 0 then none
                      else
                        let scaleInt : Int := ((clsCnt * mult * (commonDen / termDen)) : Int)
                        let wRes := (cycTuples.zip wits).foldl (fun (accO : Option IntTree) (cycs, wit) =>
                          match accO with
                          | none => none
                          | some tr =>
                            let permArr := cycs.foldl (fun (pa : Array Nat) cyc =>
                              match cyc with
                              | [a, b] => (pa.set! a b).set! b a
                              | [a, b, c] => ((pa.set! a b).set! b c).set! c a
                              | _ => pa) (Array.ofFn (n := n) (·.val))
                            match verifyWitnessFast n gSize orbSize gDepth oDepth gTree oTree (packPerm permArr.toList) wit with
                            | some oid => some (IntTree.addAt oDepth oid scaleInt tr)
                            | none => none) (some treeU)
                        match wRes with
                        | none => none
                        | some treeU' =>
                          let incArr' := selEids.foldl (fun ia eid => ia.set! eid (ia.getD eid 0 + mult)) incArr
                          some (mask :: seenMasks, incArr', treeU')) (some ([], Array.replicate edges.size 0, accU))
            match fRes with
            | none => none
            | some (_, incArr, accU') =>
              let margOk := dirCounts.all fun (eid, d_e) => 2 * incArr.getD eid 0 ≤ d_e * totalMult
              if !margOk then none else some (seen', accU')
  ) (some (initSeen, initU))
  match res with
  | none => none
  | some (seen, accU) =>
    if seen.length == gSize then some accU else none

def verifyFullCertificateFast (n : Nat) (G : Array Nat) (allShapes : Array (List Nat))
    (orbits : Array (Nat × Nat × Nat)) (cutsSpec : Array (List (List Nat)))
    (cutWitnesses : Array (Array Nat))
    (lowerTerms : List (Int × Nat × Bool × List (List LocalAtom)))
    (upperClasses : List (List Nat × Nat × List (Nat × Nat × List Nat)))
    (commonDen budgetNum targetSlopeNum targetSlopeDen expectedDebitCeil : Nat) : Bool :=
  let orbSize := orbits.size
  let gSize := G.size
  let gDepth := if n == 8 then 8 else 9
  let oDepth := if n == 8 then 8 else 10
  let denBudget : Nat := 10000000000
  let debitScale : Nat := 100000000
  if commonDen == 0 || commonDen % denBudget != 0 || commonDen % debitScale != 0 || commonDen % targetSlopeDen != 0 then
    false
  else
    let gTree := NatTree.ofArray gDepth G
    let oTree := NatTree.ofList oDepth (orbits.toList.map (·.1))
    -- 1. Verify upper forests and compute U (scaled by commonDen)
    match verifyUpperInt n gSize orbSize gDepth oDepth G gTree oTree upperClasses commonDen with
    | none => false
    | some treeU =>
      -- 2. Build and witness-certify all cut tables
      let cutTblsOpt := (List.range cutsSpec.size).foldl (fun (st : Option (Array (List (List (List Nat) × Nat × List (Nat × Int))))) ci =>
        match st with
        | none => none
        | some arr =>
          match buildCutTableFast n gSize orbSize gDepth oDepth gTree oTree (cutsSpec.getD ci []) (cutWitnesses.getD ci #[]) with
          | some tbl => some (arr.push tbl)
          | none => none) (some #[])
      match cutTblsOpt with
      | none => false
      | some cutTbls =>
        -- Precompute orbits grouped by shapeIdx for O(R) central accumulation
        let orbitsList := (orbits.toList).zipIdx
        let addCentral (st : Option IntTree) (poly : List (List Nat × Q)) (wNum : Int) : Option IntTree :=
          match st with
          | none => none
          | some tr =>
            orbitsList.foldl (fun accO ((_, sz, shIdx), r) =>
              match accO with
              | none => none
              | some t =>
                let sh := allShapes.getD shIdx []
                match poly.find? (fun (s, _) => s == sh) with
                | none => some t
                | some (_, val) =>
                  let cs := classSize sh
                  let termDen := denBudget * val.den * cs
                  if commonDen % termDen != 0 then none
                  else
                    let delta : Int := wNum * val.num * (sz : Int) * ((commonDen / termDen) : Int)
                    if delta == 0 then some t else some (IntTree.addAt oDepth r delta t)) (some tr)
        let addBlockProd (st : Option IntTree) (ci : Nat) (polys : List (List (List Nat × Q))) (wNum : Int) : Option IntTree :=
          match st with
          | none => none
          | some tr =>
            let tbl := cutTbls.getD ci []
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
                      IntTree.addAt oDepth oid (baseScale * cnt) t2) t
                    some t') (some tr)
        -- 3. Accumulate L (scaled by commonDen)
        let treeLOpt := lowerTerms.foldl (fun accO (cid, wInt, isCutDiff, words) =>
          let wNum : Int := (wInt : Int)
          if cid < 0 then
            addCentral accO (evalWord (words.getD 0 [])) wNum
          else
            let ci := cid.toNat
            if isCutDiff then
              let a1 := addCentral accO (polyPerm n) wNum
              let permPolys := (cutsSpec.getD ci []).map fun blk => polyPerm blk.length
              addBlockProd a1 ci permPolys (-wNum)
            else
              addBlockProd accO ci (words.map evalWord) wNum) (some (IntTree.mkZero oDepth))
        -- 4. Accumulate wBudget * (per - 1) and verify residual & debit in pure Int!
        let perMinusOne := polyDiff (polyPerm n) (polyOne n)
        let treeRes0Opt := addCentral (some (IntTree.mkZero oDepth)) perMinusOne (budgetNum : Int)
        match treeLOpt, treeRes0Opt with
        | some treeL, some treeRes0 =>
          let idShape := List.replicate n 1
          let (idOk, debitInt) := orbitsList.foldl (fun (st : Bool × Int) ((_, _, shIdx), r) =>
            let (okId, deb) := st
            let v : Int := IntTree.getAt oDepth r treeRes0 - IntTree.getAt oDepth r treeU - IntTree.getAt oDepth r treeL
            let sh := allShapes.getD shIdx []
            if sh == idShape then
              (v == 0, deb)
            else
              let maxPart := sh.foldl Nat.max 0
              let deb' :=
                if maxPart ≤ 2 then
                  if v < 0 then deb + (-v) else deb
                else
                  deb + (if v < 0 then -v else v)
              (okId, deb')) (false, (0 : Int))
          let debitCeilScaled : Int := (expectedDebitCeil : Int) * ((commonDen / debitScale) : Int)
          let wScaled : Int := (budgetNum : Int) * ((commonDen / denBudget) : Int)
          let slopeScaled : Int := (targetSlopeNum : Int) * ((commonDen / targetSlopeDen) : Int)
          idOk && decide (debitInt ≤ debitCeilScaled) && decide (wScaled + debitInt ≤ slopeScaled)
        | _, _ => false

/-! ### Fast short-circuit degree-9 orbit checker & chunked 2-block cut verifier -/

structure P9 where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat
  x5 : Nat
  x6 : Nat
  x7 : Nat
  x8 : Nat
  deriving Repr, DecidableEq

@[inline] def P9.get (p : P9) (i : Nat) : Nat :=
  if i < 4 then
    if i < 2 then if i == 0 then p.x0 else p.x1
    else if i == 2 then p.x2 else p.x3
  else if i < 6 then
    if i == 4 then p.x4 else p.x5
  else if i < 8 then
    if i == 6 then p.x6 else p.x7
  else p.x8

def unpack9 (v : Nat) : P9 :=
  let x8 := v % 16; let r7 := v / 16
  let x7 := r7 % 16; let r6 := r7 / 16
  let x6 := r6 % 16; let r5 := r6 / 16
  let x5 := r5 % 16; let r4 := r5 / 16
  let x4 := r4 % 16; let r3 := r4 / 16
  let x3 := r3 % 16; let r2 := r3 / 16
  let x2 := r2 % 16; let r1 := r2 / 16
  let x1 := r1 % 16; let x0 := r1 / 16
  ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8⟩

-- Returns: 0 = strictly less (FAIL), 1 = strictly greater (OK), 2 = equal (STAB +1)
@[inline] def cmpConj9 (r p h hInv : P9) : Nat :=
  let d0 := h.get (p.get hInv.x0)
  if r.x0 < d0 then 1 else if d0 < r.x0 then 0 else
  let d1 := h.get (p.get hInv.x1)
  if r.x1 < d1 then 1 else if d1 < r.x1 then 0 else
  let d2 := h.get (p.get hInv.x2)
  if r.x2 < d2 then 1 else if d2 < r.x2 then 0 else
  let d3 := h.get (p.get hInv.x3)
  if r.x3 < d3 then 1 else if d3 < r.x3 then 0 else
  let d4 := h.get (p.get hInv.x4)
  if r.x4 < d4 then 1 else if d4 < r.x4 then 0 else
  let d5 := h.get (p.get hInv.x5)
  if r.x5 < d5 then 1 else if d5 < r.x5 then 0 else
  let d6 := h.get (p.get hInv.x6)
  if r.x6 < d6 then 1 else if d6 < r.x6 then 0 else
  let d7 := h.get (p.get hInv.x7)
  if r.x7 < d7 then 1 else if d7 < r.x7 then 0 else
  let d8 := h.get (p.get hInv.x8)
  if r.x8 < d8 then 1 else if d8 < r.x8 then 0 else 2

def genAff9Pairs : List (P9 × P9) :=
  genAff9Packed.toList.map fun h => (unpack9 h, unpack9 (invPacked9 h))

def verifyOrbitRange9SC (GPairs : List (P9 × P9)) (allShapes : Array (List Nat))
    (orbits : Array (Nat × Nat × Nat)) (startIdx count : Nat) : Bool :=
  let twoG := 2 * GPairs.length
  (List.range count).all fun off =>
    let idx := startIdx + off
    if idx ≥ orbits.size then true
    else
      let (rep, sz, shIdx) := orbits.getD idx (0, 0, 0)
      let strictPrev := if idx == 0 then true else (orbits.getD (idx - 1) (0, 0, 0)).1 < rep
      let shOk := cycleShapePacked 9 rep == allShapes.getD shIdx []
      let repInv := invPacked9 rep
      let r := unpack9 rep
      let selfInv := repInv == rep
      let rInv := if selfInv then r else unpack9 repInv
      let (lexOk, stab) := GPairs.foldl (fun (st : Bool × Nat) (h, hInv) =>
        let (ok, cnt) := st
        if !ok then (false, cnt)
        else
          let c0 := cmpConj9 r r h hInv
          if c0 == 0 then (false, cnt)
          else if selfInv then
            (true, cnt + (if c0 == 2 then 2 else 0))
          else
            let c1 := cmpConj9 r rInv h hInv
            if c1 == 0 then (false, cnt)
            else
              let cnt' := cnt + (if c0 == 2 then 1 else 0) + (if c1 == 2 then 1 else 0)
              (true, cnt')) (true, 0)
      strictPrev && shOk && lexOk && stab > 0 && twoG % stab == 0 && twoG / stab == sz

def popChunkStream : List Nat × List (List Nat) → Option (Nat × List Nat × List (List Nat))
  | (x :: xs, cs) => some (x, xs, cs)
  | ([], c :: cs) =>
    match c with
    | x :: xs => some (x, xs, cs)
    | [] => none
  | ([], []) => none

def isEmptyChunkStream : List Nat × List (List Nat) → Bool
  | ([], []) => true
  | ([], [] :: cs) => isEmptyChunkStream ([], cs)
  | _ => false

def incAssocNat (k : Nat) : List (Nat × Int) → List (Nat × Int)
  | [] => [(k, 1)]
  | (k', v') :: rest =>
    if k == k' then (k', v' + 1) :: rest
    else if k < k' then (k, 1) :: (k', v') :: rest
    else (k', v') :: incAssocNat k rest

/-- Pure-kernel witness-certified 2-block cut slice builder (tiny sorted assoc lists, zero 1024-leaf IntTrees). -/
def buildCut2BlockSlice (n gSize orbSize gDepth oDepth : Nat) (gTree oTree : NatTree)
    (b0 b1 : List Nat) (startB0 cntB0 : Nat) (witChunks : List (List Nat)) :
    Option (List (List (List Nat) × Nat × List (Nat × Int))) :=
  let ps0 := ((permsNat b0.length).drop startB0).take cntB0
  let ps1Pre : List (Nat × List Nat) := (permsNat b1.length).map fun lp1 =>
    let p1 := (b1.zip lp1).foldl (fun acc (s, d) => acc + ((b1.getD d 0) <<< (4 * (n - 1 - s)))) 0
    (p1, cycleShapePacked b1.length (packPerm lp1))
  let rec addToTbl (shs : List (List Nat)) (oid : Nat) :
      List (List (List Nat) × Nat × List (Nat × Int)) → List (List (List Nat) × Nat × List (Nat × Int))
    | [] => [(shs, 1, [(oid, 1)])]
    | (k, tot, os) :: rest =>
      if k == shs then (k, tot + 1, incAssocNat oid os) :: rest
      else (k, tot, os) :: addToTbl shs oid rest
  let rec go0 (l0 : List (List Nat)) (st : List Nat × List (List Nat))
      (tbl : List (List (List Nat) × Nat × List (Nat × Int))) :
      Option (List (List (List Nat) × Nat × List (Nat × Int)) × (List Nat × List (List Nat))) :=
    match l0 with
    | [] => some (tbl, st)
    | lp0 :: rest0 =>
      let p0 := (b0.zip lp0).foldl (fun acc (s, d) => acc + ((b0.getD d 0) <<< (4 * (n - 1 - s)))) 0
      let sh0 := cycleShapePacked b0.length (packPerm lp0)
      let rec go1 (l1 : List (Nat × List Nat)) (st1 : List Nat × List (List Nat))
          (tbl1 : List (List (List Nat) × Nat × List (Nat × Int))) :
          Option (List (List (List Nat) × Nat × List (Nat × Int)) × (List Nat × List (List Nat))) :=
        match l1 with
        | [] => some (tbl1, st1)
        | (p1, sh1) :: rest1 =>
          match popChunkStream st1 with
          | none => none
          | some (wit, st2) =>
            match verifyWitnessFast n gSize orbSize gDepth oDepth gTree oTree (p0 + p1) wit with
            | none => none
            | some oid => go1 rest1 st2 (addToTbl [sh0, sh1] oid tbl1)
      match go1 ps1Pre st tbl with
      | none => none
      | some (tblNext, stNext) => go0 rest0 stNext tblNext
  match go0 ps0 ([], witChunks) [] with
  | none => none
  | some (tbl, stEnd) =>
    if isEmptyChunkStream stEnd then some tbl else none

/-- Merge partial sparse cut tables into a single canonical sparse cut table. -/
def mergeSparseOrbs (a b : List (Nat × Int)) : List (Nat × Int) :=
  let rec insertOne (k : Nat) (v : Int) : List (Nat × Int) → List (Nat × Int)
    | [] => [(k, v)]
    | (k', v') :: rest =>
      if k == k' then (k', v' + v) :: rest
      else if k < k' then (k, v) :: (k', v') :: rest
      else (k', v') :: insertOne k v rest
  b.foldl (fun acc (k, v) => insertOne k v acc) a

def mergeCutTables (partials : List (List (List (List Nat) × Nat × List (Nat × Int)))) :
    List (List (List Nat) × Nat × List (Nat × Int)) :=
  let rec addEntry (shs : List (List Nat)) (tot : Nat) (orbs : List (Nat × Int)) :
      List (List (List Nat) × Nat × List (Nat × Int)) → List (List (List Nat) × Nat × List (Nat × Int))
    | [] => [(shs, tot, orbs)]
    | (k, t, os) :: rest =>
      if k == shs then (k, t + tot, mergeSparseOrbs os orbs) :: rest
      else (k, t, os) :: addEntry shs tot orbs rest
  partials.foldl (fun acc tbl =>
    tbl.foldl (fun acc2 (shs, tot, orbs) => addEntry shs tot orbs acc2) acc) []

@[inline] def someStrictTree : IntTree → Option IntTree
  | .leaf v => some (.leaf v)
  | .node l r => some (.node l r)

/-- Strict chunked fold into IntTree (forces every update so zero lazy thunk chains build up). -/
def foldOrbitsTree (arr : Array (Nat × Nat × Nat)) (init : IntTree)
    (f : IntTree → Nat → (Nat × Nat × Nat) → IntTree) : IntTree :=
  let rec goChunk (fuel idx : Nat) (xs : List (Nat × Nat × Nat)) (acc : IntTree) :
      IntTree × Nat × List (Nat × Nat × Nat) :=
    match fuel, xs with
    | 0, rest => (acc, idx, rest)
    | _, [] => (acc, idx, [])
    | k + 1, x :: rest =>
      match f acc idx x with
      | .leaf v => goChunk k (idx + 1) rest (.leaf v)
      | .node l r => goChunk k (idx + 1) rest (.node l r)
  let rec goOuter (fuel idx : Nat) (xs : List (Nat × Nat × Nat)) (acc : IntTree) : IntTree :=
    match fuel, xs with
    | 0, _ => acc
    | _, [] => acc
    | k + 1, _ =>
      let (acc', idx', rest') := goChunk 64 idx xs acc
      match acc' with
      | .leaf v => goOuter k idx' rest' (.leaf v)
      | .node l r => goOuter k idx' rest' (.node l r)
  goOuter 32 0 arr.toList init

/-- Chunked fold over an array of orbits (chunks of 64, keeping kernel recursion depth < 100). -/
def foldArrayChunked {α β : Type} (arr : Array α) (init : β) (f : β → Nat → α → β) : β :=
  let rec goChunk (fuel idx : Nat) (xs : List α) (acc : β) : β × Nat × List α :=
    match fuel, xs with
    | 0, rest => (acc, idx, rest)
    | _, [] => (acc, idx, [])
    | k + 1, x :: rest => goChunk k (idx + 1) rest (f acc idx x)
  let rec goOuter (fuel idx : Nat) (xs : List α) (acc : β) : β :=
    match fuel, xs with
    | 0, _ => acc
    | _, [] => acc
    | k + 1, _ =>
      let (acc', idx', rest') := goChunk 64 idx xs acc
      goOuter k idx' rest' acc'
  goOuter 32 0 arr.toList init

/-- Pure-kernel residual & debit verifier taking externally-verified sparse cut tables. -/
def verifyResidualFromTables (n : Nat) (G : Array Nat) (allShapes : Array (List Nat))
    (orbits : Array (Nat × Nat × Nat)) (cutsSpec : Array (List (List Nat)))
    (cutTbls : Array (List (List (List Nat) × Nat × List (Nat × Int))))
    (lowerTerms : List (Int × Nat × Bool × List (List LocalAtom)))
    (upperClasses : List (List Nat × Nat × List (Nat × Nat × List Nat)))
    (commonDen budgetNum targetSlopeNum targetSlopeDen expectedDebitCeil : Nat) : Bool :=
  let orbSize := orbits.size
  let gSize := G.size
  let gDepth := if n == 8 then 8 else 9
  let oDepth := if n == 8 then 8 else 10
  let denBudget : Nat := 10000000000
  let debitScale : Nat := 100000000
  if commonDen == 0 || commonDen % denBudget != 0 || commonDen % debitScale != 0 || commonDen % targetSlopeDen != 0 then
    false
  else if cutTbls.size != cutsSpec.size then false
  else
    let gTree := NatTree.ofArray gDepth G
    let oTree := NatTree.ofList oDepth (orbits.toList.map (·.1))
    let shapeClassSizes : Array Nat := allShapes.map classSize
    match verifyUpperInt n gSize orbSize gDepth oDepth G gTree oTree upperClasses commonDen with
    | none => false
    | some treeU =>
      let addCentral (st : Option IntTree) (poly : List (List Nat × Q)) (wNum : Int) : Option IntTree :=
        match st with
        | none => none
        | some tr =>
          -- Precompute per-shape integer multiplier once (only 30 shapes instead of 599 lookups!)
          let shapeMultsOpt : Option (Array Int) :=
            (List.range allShapes.size).foldl (fun (acc : Option (Array Int)) si =>
              match acc with
              | none => none
              | some arr =>
                let sh := allShapes.getD si []
                match poly.find? (fun (s, _) => s == sh) with
                | none => some (arr.push 0)
                | some (_, val) =>
                  let cs := shapeClassSizes.getD si 1
                  let termDen := denBudget * val.den * cs
                  if commonDen % termDen != 0 then none
                  else some (arr.push (wNum * val.num * ((commonDen / termDen) : Int)))) (some #[])
          match shapeMultsOpt with
          | none => none
          | some shapeMults =>
            someStrictTree (foldOrbitsTree orbits tr fun t r (_, sz, shIdx) =>
              let m := shapeMults.getD shIdx 0
              if m == 0 then t else IntTree.addAt oDepth r (m * (sz : Int)) t)
      let addBlockProd (st : Option IntTree) (ci : Nat) (polys : List (List (List Nat × Q))) (wNum : Int) : Option IntTree :=
        match st with
        | none => none
        | some tr =>
          let tbl := cutTbls.getD ci []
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
      let treeLOpt := lowerTerms.foldl (fun accO (cid, wInt, isCutDiff, words) =>
        let wNum : Int := (wInt : Int)
        if cid < 0 then
          addCentral accO (evalWord (words.getD 0 [])) wNum
        else
          let ci := cid.toNat
          if isCutDiff then
            let a1 := addCentral accO (polyPerm n) wNum
            let permPolys := (cutsSpec.getD ci []).map fun blk => polyPerm blk.length
            addBlockProd a1 ci permPolys (-wNum)
          else
            addBlockProd accO ci (words.map evalWord) wNum) (some (IntTree.mkZero oDepth))
      let perMinusOne := polyDiff (polyPerm n) (polyOne n)
      let treeRes0Opt := addCentral (some (IntTree.mkZero oDepth)) perMinusOne (budgetNum : Int)
      match treeLOpt, treeRes0Opt with
      | some treeL, some treeRes0 =>
        let idShape := List.replicate n 1
        let shapeFlags : Array Nat := allShapes.map fun sh =>
          if sh == idShape then 0 else if sh.foldl Nat.max 0 ≤ 2 then 1 else 2
        let (idOk, debitInt) := foldArrayChunked orbits (false, (0 : Int)) fun (okId, deb) r (_, _, shIdx) =>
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
      | _, _ => false

end LiebSolvable.AffineCommon
