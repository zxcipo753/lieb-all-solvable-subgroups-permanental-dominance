module
public import LiebSolvable.SolvableCensusRowsData
public import LiebSolvable.SolvableCensusCutoffs

@[expose] public section
namespace LiebSolvable.SolvableCensusRows

open LiebSolvable.SolvableCensus

/-! Pure-kernel verification of the first 8 primitive row-routing absolute dominance
certificates (G(8,1), G(9,1), G(9,3), G(16,1..5)) — verifying exact row parameters directly
from the matrix generators, small endpoints [1,2], and all closed rational intervals covering [2, |Q|]. -/

def indexOfZeroList (g : List Nat) : Nat :=
  let rec go (i : Nat) : List Nat → Nat
    | [] => 0
    | v :: rest => if v == 0 then i else go (i + 1) rest
  go 0 g

def countRunsMaxNat (xs : List Nat) : Nat :=
  let sorted := sortNatAsc xs
  let rec go (prev cur best : Nat) : List Nat → Nat
    | [] => Nat.max cur best
    | x :: rest =>
      if x == prev then go prev (cur + 1) best rest
      else go x 1 (Nat.max cur best) rest
  match sorted with
  | [] => 0
  | x :: rest => go x 1 1 rest

def insertLexList (k : List Nat) : List (List Nat) → List (List Nat)
  | [] => [k]
  | x :: rest =>
    if k == x then x :: rest
    else if k < x then k :: x :: rest
    else x :: insertLexList k rest

/-- Compute exact `row_parameters(b, idx)` directly from `compositeRawFailSpecs` generators. -/
def computeRowParamsFromGens (b idx : Nat) : Option (List RowParam) :=
  match compositeRawFailSpecs.find? (fun (b', i', _, _) => b' == b && i' == idx) with
  | none => none
  | some (_, _, ordExp, gens) =>
    let (p, d) := fieldParamsOf b
    let H0 := genLinearGroup p d gens
    if H0.length * b != ordExp then none
    else
      -- Collect (cycleType, g(0), g^{-1}(0)) in chunks of size b (one per M ∈ H0)
      let rec addBucket (ct : List Nat) (g0 inv0 : Nat) :
          List (List Nat × Nat × List (Nat × Nat)) → List (List Nat × Nat × List (Nat × Nat))
        | [] => [(ct, 1, if g0 == 0 then [] else [(inv0, g0)])]
        | (k, cnt, prs) :: rest =>
          if k == ct then
            (k, cnt + 1, if g0 == 0 then prs else (inv0, g0) :: prs) :: rest
          else (k, cnt, prs) :: addBucket ct g0 inv0 rest
      let buckets := H0.foldl (fun acc M =>
        (List.range b).foldl (fun acc2 tCode =>
          let g := permFromMatTrans p d b M tCode
          let ct := cycleTypePerm g
          if ct.isEmpty then acc2
          else addBucket ct (g.getD 0 0) (indexOfZeroList g) acc2) acc) []
      -- Sort buckets by cycle type lex order
      let keys := buckets.foldl (fun ks (ct, _, _) => insertLexList ct ks) []
      let params := keys.filterMap fun ct =>
        match buckets.find? (fun (k, _, _) => k == ct) with
        | none => none
        | some (_, cnt, prs) =>
          let s := ct.foldl (· + ·) 0
          let diagKeys := prs.filterMap fun (x, y) => if x == y then some x else none
          let offKeys := prs.filterMap fun (x, y) => if x != y then some (x * b + y) else none
          some ⟨s, cnt, countRunsMaxNat diagKeys, countRunsMaxNat offKeys⟩
      some params

def checkSmallRowEndpoint (rows : List RowParam) (wits : List (Nat × Nat)) : Bool :=
  if rows.length != wits.length then false
  else
    let pairs := rows.zip wits
    let valid := pairs.all fun (rc, (un, ud)) =>
      ud != 0 && isUpperRoot (q 2 rc.s) (q un ud) rc.s 2
    let tot := pairs.foldl (fun acc (rc, (un, ud)) => acc + (rc.count : Q) * q un ud) (0 : Q)
    valid && decide (tot ≤ 1)

def checkRowStepWit (b : Nat) (U : Q) (rc : RowParam) (w : RowStepWit) : Option Q :=
  if w.useNatural then
    if w.natAuxDen == 0 || w.natValDen == 0 then none
    else
      let aux := q w.natAuxNum w.natAuxDen
      let nv := q w.natValNum w.natValDen
      let auxOk := decide ((1 : Q) ≤ aux) && isUpperRoot U aux 2 rc.s
      let nvOk := decide (nv == 1) || isUpperRoot (aux - 1) nv rc.s 2
      if auxOk && nvOk then some ((rc.count : Q) * nv) else none
  else
    if w.tDen == 0 || w.zList.length != b - 1 || w.compList.length != b - 1 || w.powList.length != b - 1 then
      none
    else
      let t := q w.tNum w.tDen
      let rec go (j : Nat) (prev : Q) (zs cs ps : List (Nat × Nat)) (sumP sumSq : Q) : Option (Q × Q) :=
        match zs, cs, ps with
        | [], [], [] => some (sumP, sumSq)
        | (zn, zd) :: zs', (cn, cd) :: cs', (pn, pd) :: ps' =>
          if zd == 0 || cd == 0 || pd == 0 then none
          else
            let L_int : Int := (rc.s : Int) - 2 * ((j + 1 : Nat) : Int)
            let compOpt : Option Q :=
              if L_int > 0 then
                let z := q zn zd
                let comp := q cn cd
                let L := L_int.toNat
                if comp == 0 then none
                else if isLowerRoot t z 2 L && isLowerRoot (1 + z) comp L 2 then some comp
                else none
              else some 1
            match compOpt with
            | none => none
            | some comp =>
              let nxt := min prev (U / ((factorial (j + 1) : Q) * comp))
              let ratio := if prev == 0 then 0 else nxt / prev
              let pw := q pn pd
              if !isUpperRoot ratio pw rc.s 4 then none
              else go (j + 1) nxt zs' cs' ps' (sumP + pw) (sumSq + pw * pw)
        | _, _, _ => none
      match go 1 1 w.zList w.compList w.powList 0 0 with
      | none => none
      | some (sumP, sumSq) =>
        let offSum := sumP * sumP - sumSq
        let routing := (q b rc.s) * ((rc.diag : Q) * sumSq + (rc.off : Q) * offSum)
        some (max ((rc.count : Q) * t) routing)

def checkRowLeaf (b : Nat) (rows : List RowParam) (lf : RowLeafWit) : Bool :=
  if lf.loDen == 0 || lf.hiDen == 0 || lf.rows.length != rows.length then false
  else
    let L0 := q lf.loNum lf.loDen
    let U := q lf.hiNum lf.hiDen
    if !(decide (L0 < U)) then false
    else
      let totOpt := (rows.zip lf.rows).foldl (fun acc (rc, rw) =>
        match acc, checkRowStepWit b U rc rw with
        | some s, some v => some (s + v)
        | _, _ => none) (some (0 : Q))
      match totOpt with
      | some tot => decide (tot ≤ L0 - 1)
      | none => false

def checkRowChain (startLo endHi : Q) (leaves : List RowLeafWit) : Bool :=
  match leaves with
  | [] => false
  | first :: _ =>
    let firstOk := first.loDen != 0 && decide (q first.loNum first.loDen == startLo)
    let rec go (prev : Q) : List RowLeafWit → Bool
      | [] => decide (prev == endHi)
      | lf :: rest =>
        if lf.loDen == 0 || lf.hiDen == 0 then false
        else decide (q lf.loNum lf.loDen == prev) && go (q lf.hiNum lf.hiDen) rest
    firstOk && go startLo leaves

def checkRowCertFull (b idx expOrder expLeaves : Nat)
    (params : List RowParam) (smallWit : List (Nat × Nat)) (leaves : List RowLeafWit) : Bool :=
  let ordGot := 1 + params.foldl (fun a rc => a + rc.count) 0
  ordGot == expOrder &&
  leaves.length == expLeaves &&
  computeRowParamsFromGens b idx == some params &&
  checkSmallRowEndpoint params smallWit &&
  checkRowChain 2 (expOrder : Q) leaves &&
  leaves.all (checkRowLeaf b params)

theorem row_g8_1_ok : checkRowCertFull 8 1 56 12 params_g8_1 smallWit_g8_1 leaves_g8_1 = true := by decide +kernel
theorem row_g9_1_ok : checkRowCertFull 9 1 36 12 params_g9_1 smallWit_g9_1 leaves_g9_1 = true := by decide +kernel
theorem row_g9_3_ok : checkRowCertFull 9 3 72 17 params_g9_3 smallWit_g9_3 leaves_g9_3 = true := by decide +kernel
theorem row_g16_1_ok : checkRowCertFull 16 1 80 3 params_g16_1 smallWit_g16_1 leaves_g16_1 = true := by decide +kernel
theorem row_g16_2_ok : checkRowCertFull 16 2 160 5 params_g16_2 smallWit_g16_2 leaves_g16_2 = true := by decide +kernel
theorem row_g16_3_ok : checkRowCertFull 16 3 240 5 params_g16_3 smallWit_g16_3 leaves_g16_3 = true := by decide +kernel
theorem row_g16_4_ok : checkRowCertFull 16 4 288 6 params_g16_4 smallWit_g16_4 leaves_g16_4 = true := by decide +kernel
theorem row_g16_5_ok : checkRowCertFull 16 5 320 6 params_g16_5 smallWit_g16_5 leaves_g16_5 = true := by decide +kernel

end LiebSolvable.SolvableCensusRows
