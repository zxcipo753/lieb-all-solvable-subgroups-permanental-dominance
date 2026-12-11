module
public import LiebSolvable.SolvableCensusCutoffs

@[expose] public section
namespace LiebSolvable.SolvableCensus

/-- Fast integer vector addition in F_p^d (zero List/decodeVec allocation!). -/
@[inline] def addVecCode (p d a b : Nat) : Nat :=
  if p == 2 then a ^^^ b
  else if d == 2 then
    p * ((a / p + b / p) % p) + (a % p + b % p) % p
  else if d == 3 then
    let p2 := p * p
    p2 * ((a / p2 + b / p2) % p) + p * (((a / p) % p + (b / p) % p) % p) + (a % p + b % p) % p
  else
    encodeVec p (vecAddMod p (decodeVec p d a) (decodeVec p d b))

/-- Fast exact affine cycle-type histogram (computes perm0 ONCE per M ∈ H_0, then shifts via addVecCode). -/
def affineHistFast (b : Nat) (gens : List (List Nat)) : Nat × List (List Nat × Nat) :=
  if b == 4 then
    affineHistFromGens 4 gens
  else
    let (p, d) := fieldParamsOf b
    let H0 := genLinearGroup p d gens
    let pts := (List.range b).map (decodeVec p d)
    let hist := H0.foldl (fun h M =>
      let perm0 : List Nat := pts.map fun xVec => encodeVec p (applyMatVec p d M xVec)
      let fixedCount := (perm0.zipIdx).countP fun (y, x) => y == x
      if fixedCount == 1 then
        let ct := cycleTypePerm perm0
        if ct.isEmpty then h else addHist ct b h
      else
        (List.range b).foldl (fun h2 tCode =>
          let permT := perm0.map fun y => addVecCode p d y tCode
          let ct := cycleTypePerm permT
          if ct.isEmpty then h2 else addHist ct 1 h2) h) []
    (H0.length * b, hist)

def checkComposite25Entry (entry : (Nat × Nat × Nat × List (List Nat)) × (Nat × Nat × Nat × List (List Nat × Nat))) : Bool :=
  let ((b, idx, ordExp, gens), (b2, idx2, lastExp, histExp)) := entry
  if b != b2 || idx != idx2 then false
  else
    let gEff := if b == 4 && idx == 1 then [[1]] else gens
    let (ordGot, histGot) := affineHistFast b gEff
    let mh := matchingHist histExp
    ordGot == ordExp &&
    histEq histGot histExp &&
    lastBadA mh == lastExp &&
    decide (transferSum mh 1 > 1) &&
    decide (transferSum mh (lastExp + 1) ≤ 1)

def checkComposite25Slice (startIdx cnt : Nat) : Bool :=
  (((compositeRawFailSpecs.zip compositeRawFailHists).drop startIdx).take cnt).all checkComposite25Entry

theorem comp25_0_11_ok : checkComposite25Slice 0 11 = true := by decide +kernel

end LiebSolvable.SolvableCensus
