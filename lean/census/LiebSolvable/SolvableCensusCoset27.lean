module
public import LiebSolvable.SolvableCensusNonFailA

@[expose] public section
namespace LiebSolvable.SolvableCensus

/-! Exact affine translation-coset histogram for degree b = 27 (F_3^3):
for every M in H_0 and every t in F_3^3, all elements of the coset t + im(M - I) are
conjugate to (M, t) by translations u (since (x+u)M + t - u = xM + t + u(M-I)), so
each coset shares a single cycle type. Cuts b=27 verification work by ~9x! -/

@[inline] def negVec3 (a : Nat) : Nat :=
  let c0 := a / 9
  let c1 := (a / 3) % 3
  let c2 := a % 3
  9 * ((3 - c0) % 3) + 3 * ((3 - c1) % 3) + ((3 - c2) % 3)

@[inline] def subVec3 (a b : Nat) : Nat :=
  addVecCode 3 3 a (negVec3 b)

def affineHistCoset27 (gens : List (List Nat)) : Nat × List (List Nat × Nat) :=
  let H0 := genLinearGroup 3 3 gens
  let pts := (List.range 27).map (decodeVec 3 3)
  let hist := H0.foldl (fun h M =>
    let perm0 : List Nat := pts.map fun xVec => encodeVec 3 (applyMatVec 3 3 M xVec)
    -- Compute im(M - I) as a deduplicated list of codes in 0..26
    let (_, imList) := (perm0.zipIdx).foldl (fun (st : Nat × List Nat) (y, x) =>
      let (mask, xs) := st
      let d := subVec3 y x
      if (mask >>> d) % 2 == 1 then (mask, xs)
      else (mask ||| (1 <<< d), d :: xs)) (0, [])
    let imSize := imList.length
    if imSize == 27 then
      let ct := cycleTypePerm perm0
      if ct.isEmpty then h else addHist ct 27 h
    else if imSize == 1 then
      -- M = I: all 26 nonzero translations in F_3^3 have exact cycle type [3,3,3,3,3,3,3,3,3]
      addHist (List.replicate 9 3) 26 h
    else
      let (_, h') := (List.range 27).foldl (fun (st : Nat × List (List Nat × Nat)) tCode =>
        let (cov, accH) := st
        if (cov >>> tCode) % 2 == 1 then (cov, accH)
        else
          let cov' := imList.foldl (fun c d => c ||| (1 <<< addVecCode 3 3 tCode d)) cov
          let permT := perm0.map fun y => addVecCode 3 3 y tCode
          let ct := cycleTypePerm permT
          let accH' := if ct.isEmpty then accH else addHist ct imSize accH
          (cov', accH')) (0, h)
      h') []
  (H0.length * 27, hist)

def checkComp27Entry (idxInList : Nat) : Bool :=
  match ((compositeRawFailSpecs.zip compositeRawFailHists).drop idxInList).head? with
  | none => false
  | some ((b, idx, ordExp, gens), (b2, idx2, lastExp, histExp)) =>
    if b != 27 || b != b2 || idx != idx2 then false
    else
      let (ordGot, histGot) := affineHistCoset27 gens
      let mh := matchingHist histExp
      ordGot == ordExp &&
      histEq histGot histExp &&
      lastBadA mh == lastExp &&
      decide (transferSum mh 1 > 1) &&
      decide (transferSum mh (lastExp + 1) ≤ 1)

def checkNonFail27Slice (startIdx cnt : Nat) : Bool :=
  ((compositeNonFailSmallSpecs.drop startIdx).take cnt).all fun (b, _, ordExp, gens) =>
    if b != 27 then false
    else
      let (ordGot, histGot) := affineHistCoset27 gens
      ordGot == ordExp && decide (transferSum (matchingHist histGot) 1 ≤ 1)

end LiebSolvable.SolvableCensus
