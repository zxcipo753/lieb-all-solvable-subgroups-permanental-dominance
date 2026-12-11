module
public import LiebSolvable.SolvableCensusComp25
public import LiebSolvable.SolvableCensusNonFail
public import LiebSolvable.SolvableCensusBoolCover
public import LiebSolvable.SolvableCensusRows12D

@[expose] public section
namespace LiebSolvable.SolvableCensus

open LiebSolvable.SolvableCensusRows

/-! Complete 90-row all-solvable closure ledger (41 primitive + 49 imprimitive = 90 raw-failing
parameter pairs, UNCOVERED = 0, DIRECT LAVI = 2 solely at A_4 <= S_4 in degree 4,
four_block_dep = 0), exact 7-class singleton residual & 8-pair imprimitive residual +
24-divisibility audit, and unconditional odd-order corollary (zero Lavi dependency). -/

inductive ProofRoute where
  | primeAffineSupersolvable
  | orderFourLaviBase
  | realOrbitAff8
  | realOrbitAff9
  | rowRouting12
  | gridInterval16
  | triangleEq26
  | frameInduction
  | boxFreeS2WrS4
  | booleanCube1024
  | orbitBlockCover
  | pairProjectionAff8
  | pairProjectionAff9
  | uncovered
  deriving Repr, DecidableEq

def classifyRow90 (a b : Nat) (isPrimeAff : Bool) (idxOrH : Nat) (ch : List (List Nat × Nat)) :
    ProofRoute × Bool :=
  let tEq26 := improvedSum ch a
  if a == 1 then
    if isPrimeAff then (.primeAffineSupersolvable, false)
    else if b == 4 && (idxOrH == 1 || idxOrH == 2) then (.orderFourLaviBase, true)
    else if b == 8 && (idxOrH == 1 || idxOrH == 2) then (.realOrbitAff8, false)
    else if b == 9 && 1 ≤ idxOrH && idxOrH ≤ 7 then (.realOrbitAff9, false)
    else if b == 16 && 1 ≤ idxOrH && idxOrH ≤ 9 then (.rowRouting12, false)
    else if b == 16 && idxOrH == 10 then (.gridInterval16, false)
    else if decide (tEq26 ≤ 1) then (.triangleEq26, false)
    else (.uncovered, false)
  else
    if isPrimeAff && b == 3 && idxOrH == 2 then (.frameInduction, false)
    else if !isPrimeAff && b == 4 && (idxOrH == 1 || idxOrH == 2) then
      if a == 2 then (.boxFreeS2WrS4, false) else (.frameInduction, false)
    else if decide (tEq26 ≤ 1) then (.triangleEq26, false)
    else if isPrimeAff && b == 5 && (idxOrH == 2 || idxOrH == 4) then
      if a == 2 then (.booleanCube1024, false) else (.orbitBlockCover, false)
    else if isPrimeAff && b == 7 && (idxOrH == 3 || idxOrH == 6) then (.orbitBlockCover, false)
    else if !isPrimeAff && b == 8 && idxOrH == 1 && a == 2 then (.orbitBlockCover, false)
    else if !isPrimeAff && b == 8 && idxOrH == 2 then
      if a == 2 then (.pairProjectionAff8, false) else (.orbitBlockCover, false)
    else if !isPrimeAff && b == 9 && idxOrH == 5 && a == 2 then (.orbitBlockCover, false)
    else if !isPrimeAff && b == 9 && (idxOrH == 6 || idxOrH == 7) then
      if a == 2 then (.pairProjectionAff9, false) else (.orbitBlockCover, false)
    else (.uncovered, false)

def verifyLedger90AndResiduals : Bool :=
  -- Build all 90 rows from compositeRawFailHists (25 groups) + expectedPrimeRawFails (16 groups)
  let compRows := compositeRawFailHists.flatMap fun (b, idx, lastA, ch) =>
    let ord := 1 + ch.foldl (fun s (_, c) => s + c) 0
    (List.range' 1 lastA).map fun a =>
      let (rt, lavi) := classifyRow90 a b false idx ch
      (a, b, false, idx, ord, rt, lavi, ch)
  let primeRows := expectedPrimeRawFails.flatMap fun (p, h, lastA) =>
    let ch := primeHist p h
    let ord := p * h
    (List.range' 1 lastA).map fun a =>
      let (rt, lavi) := classifyRow90 a p true h ch
      (a, p, true, h, ord, rt, lavi, ch)
  let allRows := compRows ++ primeRows
  let nTotal := allRows.length
  let nPrim := allRows.countP fun (a, _, _, _, _, _, _, _) => a == 1
  let nImprim := allRows.countP fun (a, _, _, _, _, _, _, _) => a ≥ 2
  let nUncov := allRows.countP fun (_, _, _, _, _, rt, _, _) => rt == .uncovered
  let nLavi := allRows.countP fun (_, _, _, _, _, _, lv, _) => lv
  -- Odd-order check: every row whose top group has odd order has lavi == false!
  let oddOrderUncond := allRows.all fun (_, _, _, _, ord, _, lv, _) =>
    if ord % 2 == 1 then !lv else true
  -- Exact 7-class singleton residual (after prime-affine, b=4, triangle, and 12 row-routing)
  let singResid := compositeRawFailHists.filterMap fun (b, idx, _, ch) =>
    if decide (improvedSum ch 1 ≤ 1) then none
    else if b == 4 || (b == 8 && idx == 1) || (b == 9 && (idx == 1 || idx == 3)) || (b == 16 && idx ≤ 9) then none
    else some (b, idx)
  let expSing : List (Nat × Nat) := [(8, 2), (9, 2), (9, 4), (9, 5), (9, 6), (9, 7), (16, 10)]
  let singDiv24 := singResid.all fun (b, idx) =>
    let ch := lookupCompHist b idx
    (1 + ch.foldl (fun s (_, c) => s + c) 0) % 24 == 0
  -- Exact 8-pair imprimitive residual (before Sec 3/4/6 closure, after triangle + 8 block covers + frame a>=3/5)
  let coverThreshold (b : Nat) (isP : Bool) (idx : Nat) : Nat :=
    if isP && b == 5 && idx == 2 then 2
    else if isP && b == 5 && idx == 4 then 2
    else if isP && b == 7 && (idx == 3 || idx == 6) then 2
    else if !isP && b == 8 && idx == 1 then 2
    else if !isP && b == 8 && idx == 2 then 3
    else if !isP && b == 9 && idx == 5 then 2
    else if !isP && b == 9 && (idx == 6 || idx == 7) then 3
    else 1000
  let impResid := allRows.filterMap fun (a, b, isP, idx, ord, _, _, ch) =>
    if a == 1 || decide (improvedSum ch a ≤ 1) then none
    else if (isP && b == 3 && a ≥ 3) || (!isP && b == 4 && (a ≥ 5 || (idx == 1 && a ≥ 3))) then none
    else if a ≥ coverThreshold b isP idx then none
    else some (b, isP, idx, a, ord)
  let expImpKeys : List (Nat × Bool × Nat × Nat) := [
    (4, false, 1, 2), (4, false, 2, 2), (4, false, 2, 3), (4, false, 2, 4),
    (8, false, 2, 2), (9, false, 6, 2), (9, false, 7, 2), (3, true, 2, 2)
  ]
  let impKeys := impResid.map fun (b, isP, idx, a, _) => (b, isP, idx, a)
  let impMatch := impKeys.length == 8 && expImpKeys.all (fun x => impKeys.any (· == x))
  let maxDeg := impResid.foldl (fun m (b, _, _, a, _) => Nat.max m (b * a)) 0
  let div24Imp := impResid.all fun (b, isP, idx, a, ord) =>
    let ba := b * a
    let lcmVal := (ord * ba) / Nat.gcd ord ba
    lcmVal % 24 == 0 || (b == 3 && isP && idx == 2 && a == 2)
  nTotal == 90 && nPrim == 41 && nImprim == 49 && nUncov == 0 && nLavi == 2 &&
  oddOrderUncond && singResid == expSing && singDiv24 && impMatch && maxDeg == 18 && div24Imp

theorem ledger_90_and_residuals_ok : verifyLedger90AndResiduals = true := by
  decide +kernel

def SolvableCensus90Statement : Prop :=
  LargeDegreeCutoffsStatement ∧
  Composite25Statement ∧
  NonFailSmallStatement ∧
  checkPrimeCensus512 = true ∧
  checkTriangleTransfers = true ∧
  checkTetrahedralFourier = true ∧
  BlockCoversStatement ∧
  RowRouting12Statement ∧
  verifyLedger90AndResiduals = true

theorem solvable_census_90_verified : SolvableCensus90Statement :=
  ⟨large_degree_cutoffs_ok, composite_25_census_ok, nonfail_small_census_ok,
   prime_512_census_ok, triangle_transfers_ok, tetrahedral_fourier_ok,
   block_covers_verified, row_routing_12_verified, ledger_90_and_residuals_ok⟩

end LiebSolvable.SolvableCensus
