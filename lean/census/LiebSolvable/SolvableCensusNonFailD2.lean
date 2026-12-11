module
public import LiebSolvable.SolvableCensusNonFailA

@[expose] public section
namespace LiebSolvable.SolvableCensus

/-! Bit-packed 5x5 GF(2) matrix algebra + affine translation-coset theorem for G(32,2) = AGammaL(1,32)
    (order 4,960, |H_0| = 155). Represents each 5x5 F_2 matrix by its 5 five-bit rows, making
    vector-matrix multiplication 5 XORs and matrix multiplication 25 XORs! -/

structure Mat5 where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  deriving Repr, DecidableEq

@[inline] def applyMat5 (M : Mat5) (x : Nat) : Nat :=
  -- Note: decodeVec 2 5 places MSB at index 0 (bit 4) and LSB at index 4 (bit 0)
  (if (x >>> 4) % 2 == 1 then M.r0 else 0) ^^^
  (if (x >>> 3) % 2 == 1 then M.r1 else 0) ^^^
  (if (x >>> 2) % 2 == 1 then M.r2 else 0) ^^^
  (if (x >>> 1) % 2 == 1 then M.r3 else 0) ^^^
  (if x % 2 == 1 then M.r4 else 0)

@[inline] def mulMat5 (A B : Mat5) : Mat5 :=
  ⟨applyMat5 B A.r0, applyMat5 B A.r1, applyMat5 B A.r2, applyMat5 B A.r3, applyMat5 B A.r4⟩

@[inline] def packMat5 (M : Mat5) : Nat :=
  ((((M.r0 * 32 + M.r1) * 32 + M.r2) * 32 + M.r3) * 32 + M.r4)

def listToMat5 (ms : List Nat) : Mat5 :=
  let row (i : Nat) : Nat :=
    (ms.getD (5 * i) 0) * 16 + (ms.getD (5 * i + 1) 0) * 8 +
    (ms.getD (5 * i + 2) 0) * 4 + (ms.getD (5 * i + 3) 0) * 2 + (ms.getD (5 * i + 4) 0)
  ⟨row 0, row 1, row 2, row 3, row 4⟩

def genLinearGroup5 (gens : List Mat5) : List Mat5 :=
  let idM : Mat5 := ⟨16, 8, 4, 2, 1⟩
  let idK := packMat5 idM
  let rec insertK (k : Nat) : List Nat → List Nat
    | [] => [k]
    | x :: rest => if k == x then x :: rest else if k < x then k :: x :: rest else x :: insertK k rest
  let rec hasK (k : Nat) : List Nat → Bool
    | [] => false
    | x :: rest => if k == x then true else if k < x then false else hasK k rest
  let rec bfs (fuel : Nat) (queue visited : List Mat5) (keys : List Nat) : List Mat5 :=
    match fuel, queue with
    | 0, _ => visited
    | _, [] => visited
    | f + 1, cur :: rest =>
      let (q', v', k') := gens.foldl (fun (q, v, ks) g =>
        let nxt := mulMat5 cur g
        let nk := packMat5 nxt
        if hasK nk ks then (q, v, ks)
        else (q ++ [nxt], nxt :: v, insertK nk ks)) (rest, visited, keys)
      bfs f q' v' k'
  bfs 200 [idM] [idM] [idK]

def cycleTypeMat5Shift (M : Mat5) (tCode : Nat) : List Nat :=
  let rec trace (fuel cur start acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      let nxt := applyMat5 M cur ^^^ tCode
      if nxt == start then acc + 1 else trace f nxt start (acc + 1)
  let rec mark (fuel cur start vis : Nat) : Nat :=
    match fuel with
    | 0 => vis
    | f + 1 =>
      let vis' := vis ||| (1 <<< cur)
      let nxt := applyMat5 M cur ^^^ tCode
      if nxt == start then vis' else mark f nxt start vis'
  let (_, parts) := (List.range 32).foldl (fun (st : Nat × List Nat) i =>
    let (vis, acc) := st
    if (vis >>> i) % 2 == 1 then (vis, acc)
    else
      let len := trace 32 i i 0
      let vis' := mark 32 i i vis
      if len > 1 then (vis', len :: acc) else (vis', acc)
  ) (0, [])
  sortNatAsc parts

def affineHistCoset32 (gens : List (List Nat)) : Nat × List (List Nat × Nat) :=
  let H0 := genLinearGroup5 (gens.map listToMat5)
  let hist := H0.foldl (fun h M =>
    let (_, imList) := (List.range 32).foldl (fun (st : Nat × List Nat) x =>
      let (mask, xs) := st
      let d := applyMat5 M x ^^^ x
      if (mask >>> d) % 2 == 1 then (mask, xs)
      else (mask ||| (1 <<< d), d :: xs)) (0, [])
    let imSize := imList.length
    if imSize == 32 then
      let ct := cycleTypeMat5Shift M 0
      if ct.isEmpty then h else addHist ct 32 h
    else if imSize == 1 then
      addHist (List.replicate 16 2) 31 h
    else
      let (_, h') := (List.range 32).foldl (fun (st : Nat × List (List Nat × Nat)) tCode =>
        let (cov, accH) := st
        if (cov >>> tCode) % 2 == 1 then (cov, accH)
        else
          let cov' := imList.foldl (fun c d => c ||| (1 <<< (tCode ^^^ d))) cov
          let ct := cycleTypeMat5Shift M tCode
          let accH' := if ct.isEmpty then accH else addHist ct imSize accH
          (cov', accH')) (0, h)
      h') []
  (H0.length * 32, hist)

def checkNonFail32Entry (idxInList : Nat) : Bool :=
  match (compositeNonFailSmallSpecs.drop idxInList).head? with
  | none => false
  | some (b, _, ordExp, gens) =>
    if b != 32 then false
    else
      let (ordGot, histGot) := affineHistCoset32 gens
      ordGot == ordExp && decide (transferSum (matchingHist histGot) 1 ≤ 1)

-- b=32 non-failing row: G(32,2) = AGammaL(1,32) (index 24, order 4960)
theorem nonfail_24_1_ok : checkNonFail32Entry 24 = true := by decide +kernel

end LiebSolvable.SolvableCensus
