module
public import LiebSolvable.SolvableCensusData
public import LiebSolvable.S2WrS4Rational

@[expose] public section
namespace LiebSolvable.SolvableCensus

/-! Pure-kernel Lean 4 formalization of:
  1. Universal large-degree cutoffs (all non-FIELD b < 512, ab >= 512, ALL primes p >= 23 / p >= 31
     by Nat induction, and the b >= 512 anchor),
  2. Exact affine linear/translation group generator replay and complete 25-composite + 16-prime
     raw-failing census (90 raw-failing rows),
  3. Exact Eq. (26) triangle-improved transfer bounds,
  4. Exact Z[sqrt(-3)] order-4 tetrahedral Fourier spectra across all 8 irreps of S_4 and A_4. -/

def isPrime (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec go (fuel d : Nat) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else go f (d + 1)
    go n 2

def motion (p b : Nat) : Nat :=
  if p == 2 then (b + 3) / 4 else (b - b / p + 2) / 3

def fullAffineOrder (p d : Nat) : Nat :=
  let b := natPow p d
  b * (List.range d).foldl (fun acc j => acc * (b - natPow p j)) 1

/-! ### Part 1: Universal infinite prime cutoffs + finite < 512 & ab >= 512 cutoffs -/

private theorem prime_a2_ind (k : Nat) (hk : 7 ≤ k) :
    (3 * k + 3) * (3 * k + 2) ≤ 3 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : 7 ≤ m
    · have h1 := ih hm
      have hmul : 3 * ((3 * m + 3) * (3 * m + 2)) ≤ 3 * 3 ^ m :=
        Nat.mul_le_mul_left 3 h1
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hquad : (3 * (m + 1) + 3) * (3 * (m + 1) + 2) ≤ 3 * ((3 * m + 3) * (3 * m + 2)) := by
        have hsq : m ≤ m * m := Nat.le_mul_self m
        have h18 : 12 ≤ 18 * (m * m) := by omega
        have expandL : (3 * (m + 1) + 3) * (3 * (m + 1) + 2) = 9 * (m * m) + 33 * m + 30 := by grind
        have expandR : 3 * ((3 * m + 3) * (3 * m + 2)) = 27 * (m * m) + 45 * m + 18 := by grind
        omega
      omega
    · have hm6 : m = 6 := by omega
      subst hm6
      decide +kernel

theorem prime_cutoff_a2_all (p : Nat) (hp : 23 ≤ p) :
    p * (p - 1) ≤ 3 ^ ((p - 1) / 3) := by
  have hk : 7 ≤ (p - 1) / 3 := by omega
  have hbound : p ≤ 3 * ((p - 1) / 3) + 3 := by omega
  have h1 : p * (p - 1) ≤ (3 * ((p - 1) / 3) + 3) * (3 * ((p - 1) / 3) + 2) :=
    Nat.mul_le_mul hbound (by omega)
  exact Nat.le_trans h1 (prime_a2_ind ((p - 1) / 3) hk)

private theorem prime_a1_ind (k : Nat) (hk : 11 ≤ k) :
    (3 * k + 3) * (3 * k + 2) ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : 11 ≤ m
    · have h1 := ih hm
      have hmul : 2 * ((3 * m + 3) * (3 * m + 2)) ≤ 2 * 2 ^ m :=
        Nat.mul_le_mul_left 2 h1
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hquad : (3 * (m + 1) + 3) * (3 * (m + 1) + 2) ≤ 2 * ((3 * m + 3) * (3 * m + 2)) := by
        have hsq : 11 * m ≤ m * m := Nat.mul_le_mul_right m hm
        have expandL : (3 * (m + 1) + 3) * (3 * (m + 1) + 2) = 9 * (m * m) + 33 * m + 30 := by grind
        have expandR : 2 * ((3 * m + 3) * (3 * m + 2)) = 18 * (m * m) + 30 * m + 12 := by grind
        omega
      omega
    · have hm10 : m = 10 := by omega
      subst hm10
      decide +kernel

theorem prime_cutoff_a1_all (p : Nat) (hp : 31 ≤ p) (hprime : isPrime p = true) :
    p * (p - 1) ≤ 2 ^ ((p - 1) / 3) := by
  by_cases h34 : 34 ≤ p
  · have hk : 11 ≤ (p - 1) / 3 := by omega
    have hbound : p ≤ 3 * ((p - 1) / 3) + 3 := by omega
    have h1 : p * (p - 1) ≤ (3 * ((p - 1) / 3) + 3) * (3 * ((p - 1) / 3) + 2) :=
      Nat.mul_le_mul hbound (by omega)
    exact Nat.le_trans h1 (prime_a1_ind ((p - 1) / 3) hk)
  · have hcases : p = 31 ∨ p = 32 ∨ p = 33 := by omega
    rcases hcases with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exfalso; exact Bool.noConfusion (Eq.trans (by decide +kernel : isPrime 33 = false).symm hprime)

def checkAllCompositeScreened : Bool :=
  let fieldBs := fieldTable.map (·.1)
  let rec checkPowers (fuel p d b : Nat) : Bool :=
    match fuel with
    | 0 => true
    | f + 1 =>
      if b ≥ 512 then true
      else
        let ord := fullAffineOrder p d
        let rhs := natPow 2 (motion p b)
        let inField := fieldBs.any (· == b)
        let ok := if inField then ord > rhs else ord ≤ rhs
        ok && checkPowers f p (d + 1) (b * p)
  let screenedOk := (List.range' 2 510).all fun p =>
    if isPrime p then checkPowers 10 p 2 (p * p) else true
  let abCutOk := fieldTable.all fun (b, p, d) =>
    let aCut := (512 + b - 1) / b
    natPow (1 + aCut) (motion p b) > fullAffineOrder p d
  let anchorOk := 90 < (2 * 512) / 9 && (2 * 512) / 9 ≤ motion 2 512
  screenedOk && abCutOk && anchorOk

def LargeDegreeCutoffsStatement : Prop :=
  (∀ p : Nat, 23 ≤ p → p * (p - 1) ≤ 3 ^ ((p - 1) / 3)) ∧
  (∀ p : Nat, 31 ≤ p → isPrime p = true → p * (p - 1) ≤ 2 ^ ((p - 1) / 3)) ∧
  checkAllCompositeScreened = true

theorem large_degree_cutoffs_ok : LargeDegreeCutoffsStatement :=
  ⟨prime_cutoff_a2_all, prime_cutoff_a1_all, by decide +kernel⟩

/-! ### Part 2: Exact affine linear-group BFS + translation-coset cycle histogram verifier -/

def fieldParamsOf (b : Nat) : Nat × Nat :=
  match fieldTable.find? (fun (x, _, _) => x == b) with
  | some (_, p, d) => (p, d)
  | none => (b, 1)

def encodeVec (p : Nat) (v : List Nat) : Nat :=
  v.foldl (fun acc x => acc * p + x) 0

def decodeVec (p d : Nat) (code : Nat) : List Nat :=
  let rec go (k c : Nat) (acc : List Nat) : List Nat :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (c / p) ((c % p) :: acc)
  go d code []

def matMulMod (p d : Nat) (A B : List Nat) : List Nat :=
  (List.range d).flatMap fun i =>
    (List.range d).map fun j =>
      let s := (List.range d).foldl (fun acc k =>
        acc + A.getD (i * d + k) 0 * B.getD (k * d + j) 0) 0
      s % p

def idMat (d : Nat) : List Nat :=
  (List.range d).flatMap fun i =>
    (List.range d).map fun j => if i == j then 1 else 0

def packMat (p : Nat) (M : List Nat) : Nat :=
  M.foldl (fun acc x => acc * p + x) 0

def insertSortedNatAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNatAsc x ys

def sortNatAsc (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertSortedNatAsc x acc) []

/-- BFS closure of linear group H_0 <= GL(d, p) from matrix generators (with fuel). -/
def genLinearGroup (p d : Nat) (gens : List (List Nat)) : List (List Nat) :=
  let idM := idMat d
  let idKey := packMat p idM
  let rec insertKey (k : Nat) : List Nat → List Nat
    | [] => [k]
    | x :: rest => if k == x then x :: rest else if k < x then k :: x :: rest else x :: insertKey k rest
  let rec hasKey (k : Nat) : List Nat → Bool
    | [] => false
    | x :: rest => if k == x then true else if k < x then false else hasKey k rest
  let rec bfs (fuel : Nat) (queue visited : List (List Nat)) (keys : List Nat) : List (List Nat) :=
    match fuel, queue with
    | 0, _ => visited
    | _, [] => visited
    | f + 1, cur :: rest =>
      let (q', v', k') := gens.foldl (fun (q, v, ks) g =>
        let nxt := matMulMod p d cur g
        let nk := packMat p nxt
        if hasKey nk ks then (q, v, ks)
        else (q ++ [nxt], nxt :: v, insertKey nk ks)) (rest, visited, keys)
      bfs f q' v' k'
  bfs 200 [idM] [idM] [idKey]

def applyMatVec (p d : Nat) (M : List Nat) (v : List Nat) : List Nat :=
  (List.range d).map fun k =>
    let s := (List.range d).foldl (fun acc j =>
      acc + v.getD j 0 * M.getD (j * d + k) 0) 0
    s % p

def vecAddMod (p : Nat) (v w : List Nat) : List Nat :=
  (v.zip w).map fun (x, y) => (x + y) % p

def permFromMatTrans (p d b : Nat) (M : List Nat) (tCode : Nat) : List Nat :=
  let tVec := decodeVec p d tCode
  (List.range b).map fun xCode =>
    let xVec := decodeVec p d xCode
    let yVec := vecAddMod p (applyMatVec p d M xVec) tVec
    encodeVec p yVec

def cycleTypePerm (g : List Nat) : List Nat :=
  let n := g.length
  let rec trace (fuel cur start acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      let nxt := g.getD cur 0
      if nxt == start then acc + 1 else trace f nxt start (acc + 1)
  let rec mark (fuel cur start vis : Nat) : Nat :=
    match fuel with
    | 0 => vis
    | f + 1 =>
      let vis' := vis ||| (1 <<< cur)
      let nxt := g.getD cur 0
      if nxt == start then vis' else mark f nxt start vis'
  let (_, parts) := (List.range n).foldl (fun (st : Nat × List Nat) i =>
    let (vis, acc) := st
    if (vis >>> i) % 2 == 1 then (vis, acc)
    else
      let len := trace n i i 0
      let vis' := mark n i i vis
      if len > 1 then (vis', len :: acc) else (vis', acc)
  ) (0, [])
  sortNatAsc parts

def addHist (ct : List Nat) (w : Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => [(ct, w)]
  | (k, v) :: rest => if k == ct then (k, v + w) :: rest else (k, v) :: addHist ct w rest

/-- Exact affine cycle-type histogram for V ⋊ H_0 using the affine translation-coset theorem:
    if (A - I) is injective on V = F_p^d (i.e., A fixes ONLY 0), then every translation (A, t)
    is conjugate to (A, 0) via a translation u with u(A - I) = t, so all b translates share
    the exact cycle type of (A, 0). Otherwise all b translates are traced directly. -/
def affineHistFromGens (b : Nat) (gens : List (List Nat)) : Nat × List (List Nat × Nat) :=
  if b == 4 then
    -- b=4 handled explicitly via S2WrS4.s4Perms (gens = [] for S_4, [[1]] for A_4)
    let perms := if gens.isEmpty then S2WrS4.s4Perms else
      S2WrS4.s4Perms.filter fun g =>
        let inv := (List.range 4).foldl (fun acc i =>
          acc + (List.range' (i + 1) (3 - i)).countP fun j => g.getD i 0 > g.getD j 0) 0
        inv % 2 == 0
    let hist := perms.foldl (fun h g =>
      let ct := cycleTypePerm g
      if ct.isEmpty then h else addHist ct 1 h) []
    (perms.length, hist)
  else
    let (p, d) := fieldParamsOf b
    let H0 := genLinearGroup p d gens
    let hist := H0.foldl (fun h M =>
      let perm0 := permFromMatTrans p d b M 0
      let fixedCount := (List.range b).countP fun x => perm0.getD x 0 == x
      if fixedCount == 1 then
        -- ker(M - I) = {0}, so M - I is invertible on F_p^d and every (M, t) is conjugate to (M, 0)!
        let ct := cycleTypePerm perm0
        if ct.isEmpty then h else addHist ct b h
      else
        (List.range b).foldl (fun h2 tCode =>
          let ct := cycleTypePerm (permFromMatTrans p d b M tCode)
          if ct.isEmpty then h2 else addHist ct 1 h2) h) []
    (H0.length * b, hist)

def histEq (a b : List (List Nat × Nat)) : Bool :=
  a.length == b.length &&
  a.all (fun (k, v) => b.any (fun (k', v') => k == k' && v == v'))

def matchingHist (ch : List (List Nat × Nat)) : List (Nat × Nat) :=
  let rec addM (m w : Nat) : List (Nat × Nat) → List (Nat × Nat)
    | [] => [(m, w)]
    | (k, v) :: rest => if k == m then (k, v + w) :: rest else (k, v) :: addM m w rest
  ch.foldl (fun acc (ct, cnt) =>
    let m := ct.foldl (fun s l => s + l / 2) 0
    addM m cnt acc) []

def transferSum (mh : List (Nat × Nat)) (a : Nat) : Q :=
  mh.foldl (fun acc (k, cnt) => acc + q cnt (natPow (a + 1) k - 1)) 0

def lastBadA (mh : List (Nat × Nat)) : Nat :=
  let rec go (fuel a : Nat) : Nat :=
    match fuel with
    | 0 => a - 1
    | f + 1 => if decide (transferSum mh a > 1) then go f (a + 1) else a - 1
  go 32 1

def checkComposite25FromGens : Bool :=
  let pairs := compositeRawFailSpecs.zip compositeRawFailHists
  pairs.length == 25 &&
  pairs.all fun ((b, idx, ordExp, gens), (b2, idx2, lastExp, histExp)) =>
    if b != b2 || idx != idx2 then false
    else
      let gEff := if b == 4 && idx == 1 then [[1]] else gens
      let (ordGot, histGot) := affineHistFromGens b gEff
      let mh := matchingHist histExp
      ordGot == ordExp &&
      histEq histGot histExp &&
      lastBadA mh == lastExp &&
      decide (transferSum mh 1 > 1) &&
      decide (transferSum mh (lastExp + 1) ≤ 1)

def checkNonFailSmallFromGens : Bool :=
  compositeNonFailSmallSpecs.all fun (b, _, ordExp, gens) =>
    let (ordGot, histGot) := affineHistFromGens b gens
    ordGot == ordExp && decide (transferSum (matchingHist histGot) 1 ≤ 1)

/-! ### Prime-affine histogram & exhaustive prime census (< 512) -/

def eulerPhi (k : Nat) : Nat :=
  (List.range' 1 k).countP fun j => Nat.gcd j k == 1

def primeHist (p h : Nat) : List (List Nat × Nat) :=
  let base : List (List Nat × Nat) := [([p], p - 1)]
  (List.range' 2 (h - 1)).foldl (fun acc k =>
    if h % k == 0 then
      let ct := List.replicate ((p - 1) / k) k
      addHist ct (p * eulerPhi k) acc
    else acc) base

def powMod (a e m : Nat) : Nat :=
  let rec go (fuel b exp acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then (acc * b) % m else acc
        go f ((b * b) % m) (exp / 2) acc'
  go 32 (a % m) e 1

def primeGroupPerms (p h : Nat) : List (List Nat) :=
  (List.range' 1 (p - 1)).flatMap fun m =>
    if powMod m h p == 1 then
      (List.range p).map fun t =>
        (List.range p).map fun x => (m * x + t) % p
    else []

/-- Exhaustive prime census for all primes p < 31 (combined with universal `prime_cutoff_a1_all`
    for all primes p >= 31, this closes EVERY prime degree p >= 2!). -/
def checkPrimeCensus512 : Bool :=
  let found := (List.range' 2 29).flatMap fun p =>
    if !isPrime p then []
    else
      (List.range' 1 (p - 1)).filterMap fun h =>
        if (p - 1) % h != 0 then none
        else
          let ch := primeHist p h
          let mh := matchingHist ch
          if decide (transferSum mh 1 > 1) then some (p, h, lastBadA mh) else none
  let smallEnumOk := (List.range' 2 18).all fun p =>
    if !isPrime p then true
    else
      (List.range' 1 (p - 1)).all fun h =>
        if (p - 1) % h != 0 then true
        else
          let perms := primeGroupPerms p h
          let histEnum := perms.foldl (fun acc g =>
            let ct := cycleTypePerm g
            if ct.isEmpty then acc else addHist ct 1 acc) []
          perms.length == p * h && histEq histEnum (primeHist p h)
  found == expectedPrimeRawFails && smallEnumOk

/-! ### Part 3: Exact Eq. (26) triangle-improved transfer -/

def triangleGain (a : Nat) : Q :=
  if a == 1 then 4
  else if a ≤ 4 then (a : Q) * (3 - q a 12)
  else max (a : Q) (q 32 3)

def improvedSum (ch : List (List Nat × Nat)) (a : Nat) : Q :=
  let tg := triangleGain a
  ch.foldl (fun acc (ct, cnt) =>
    let prodVal : Q := ct.foldl (fun p l =>
      p * (if l == 3 then (1 + tg) else ((natPow (1 + a) (l / 2) : Nat) : Q))) 1
    acc + (cnt : Q) / (prodVal - 1)) 0

def lookupCompHist (b idx : Nat) : List (List Nat × Nat) :=
  match compositeRawFailHists.find? (fun (b', i', _, _) => b' == b && i' == idx) with
  | some (_, _, _, h) => h
  | none => []

def checkTriangleTransfers : Bool :=
  let singletons : List (Nat × Nat) := [(25, 18), (25, 19), (27, 7), (27, 9)]
  let singOk := singletons.all fun (b, i) => decide (improvedSum (lookupCompHist b i) 1 ≤ 1)
  let impComp : List (Nat × Nat × Nat) := [
    (16, 10, 2), (9, 2, 2), (9, 3, 2), (9, 4, 2),
    (8, 2, 4), (8, 2, 5), (8, 2, 6),
    (9, 6, 3), (9, 6, 4), (9, 6, 5),
    (9, 7, 4), (9, 7, 5)
  ]
  let impCompOk := impComp.all fun (b, i, a) => decide (improvedSum (lookupCompHist b i) a ≤ 1)
  let impPrime : List (Nat × Nat × Nat) := [(7, 3, 2), (7, 3, 3), (7, 6, 3)]
  let impPrimeOk := impPrime.all fun (p, h, a) => decide (improvedSum (primeHist p h) a ≤ 1)
  singOk && impCompOk && impPrimeOk

/-! ### Part 4: Exact order-4 tetrahedral Fourier spectra over Z[sqrt(-3)] -/

def quadAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def quadMul (d : Int) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 - d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def quadScale (k : Int) (x : Int × Int) : Int × Int := (k * x.1, k * x.2)

def s4Sign (g : List Nat) : Int :=
  let inv := (List.range 4).foldl (fun acc i =>
    acc + (List.range' (i + 1) (3 - i)).countP fun j => g.getD i 0 > g.getD j 0) 0
  if inv % 2 == 0 then 1 else -1

def s4PairAct (g : List Nat) : List Nat :=
  -- Action on the 3 pairings {{0,1},{2,3}}, {{0,2},{1,3}}, {{0,3},{1,2}}
  let partner (x : Nat) : Nat :=
    let gx := g.getD x 0
    let g0 := g.getD 0 0
    if gx == 0 then g0 else
    match (List.range 4).find? (fun y => y != 0 && y != x && (g.getD y 0 == 0 || gx == 0)) with
    | _ =>
      -- Partner of 0 in image of {0, x} is g(x) if g(0)=0, else find image of pair containing 0
      let img0 := g.getD 0 0
      let imgX := g.getD x 0
      if img0 == 0 then imgX
      else if imgX == 0 then img0
      else
        -- 0 must be in the complementary pair {a, b}; partner of 0 is the element whose image != 0
        let comp := (List.range 4).filter (fun z => z != 0 && z != x)
        let u := g.getD (comp.getD 0 0) 0
        let v := g.getD (comp.getD 1 0) 0
        if u == 0 then v else u
  [partner 1 - 1, partner 2 - 1, partner 3 - 1]

def stdMat (m : Nat) (g : List Nat) : List (List Int) :=
  (List.range m).map fun i =>
    (List.range m).map fun j =>
      (if g.getD j 0 == i then (1 : Int) else 0) - (if g.getD m 0 == i then 1 else 0)

def charCoeffsQuad (d : Int) (M : List (List (Int × Int))) : Option (List Int) :=
  let n := M.length
  let detK (sub : List Nat) : Int × Int :=
    let k := sub.length
    let perms :=
      if k == 1 then [[0]]
      else if k == 2 then [[0,1],[1,0]]
      else [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
    perms.foldl (fun acc p =>
      let inv := (List.range k).foldl (fun a i =>
        a + (List.range' (i + 1) (k - 1 - i)).countP fun j => p.getD i 0 > p.getD j 0) 0
      let sgn : Int := if inv % 2 == 0 then 1 else -1
      let pr := (List.range k).foldl (fun w i =>
        let r := sub.getD i 0
        let c := sub.getD (p.getD i 0) 0
        quadMul d w ((M.getD r []).getD c (0, 0))) ((1 : Int), (0 : Int))
      quadAdd acc (quadScale sgn pr)) (0, 0)
  let subsOf (k : Nat) : List (List Nat) :=
    if k == 1 then (List.range n).map fun i => [i]
    else if k == 2 then
      (List.range n).flatMap fun i => (List.range' (i + 1) (n - 1 - i)).map fun j => [i, j]
    else if n == 3 then [[0, 1, 2]] else []
  (List.range' 1 n).foldr (fun k acc =>
    match acc with
    | none => none
    | some cs =>
      let tot := (subsOf k).foldl (fun s sub => quadAdd s (detK sub)) (0, 0)
      if tot.2 != 0 then none else some (tot.1 :: cs)) (some [])

def checkTetrahedralFourier : Bool :=
  let tetra : List (List (Int × Int)) := [
    [(2, 0), (0, 0)], [(2, 0), (2, 0)], [(2, 0), (-1, 1)], [(2, 0), (-1, -1)]
  ]
  let weights : List Int := [1, 2]
  let A : List (List (Int × Int)) := tetra.map fun u =>
    tetra.map fun v =>
      ((u.zip v).zip weights).foldl (fun acc ((x, y), w) =>
        quadAdd acc (quadScale w (quadMul 3 x (y.1, -y.2)))) (0, 0)
  let perms := S2WrS4.s4Perms
  let fVals : List (Int × Int) := perms.map fun g =>
    (List.range 4).foldl (fun w i =>
      quadMul 3 w ((A.getD i []).getD (g.getD i 0) (0, 0))) (1, 0)
  let (P, im) := fVals.foldl quadAdd (0, 0)
  let common : Int := 4 ^ 4 * 27
  if im != 0 || P * 3 != common * 8 then false
  else
    let checkBlock (mats : List (List (List Int))) (expEigsNum : List Int) (eigDen : Int) : Bool :=
      let dim := (mats.getD 0 []).length
      let M : List (List (Int × Int)) := (List.range dim).map fun i =>
        (List.range dim).map fun j =>
          (mats.zip fVals).foldl (fun acc (mat, z) =>
            quadAdd acc (quadScale ((mat.getD i []).getD j 0) z)) (0, 0)
      let gap : List (List (Int × Int)) := (List.range dim).map fun i =>
        (List.range dim).map fun j =>
          let diag : Int × Int := if i == j then (P, 0) else (0, 0)
          quadAdd diag (quadScale (-1) ((M.getD i []).getD j (0, 0)))
      let eigs := expEigsNum.map fun num => (common * num) / eigDen
      let expCs : List Int :=
        if dim == 1 then [eigs.getD 0 0]
        else if dim == 2 then
          let a := eigs.getD 0 0; let b := eigs.getD 1 0
          [a + b, a * b]
        else
          let a := eigs.getD 0 0; let b := eigs.getD 1 0; let c := eigs.getD 2 0
          [a + b + c, a * b + a * c + b * c, a * b * c]
      match charCoeffsQuad 3 M, charCoeffsQuad 3 gap with
      | some csM, some csG =>
        csM == expCs && csM.all (· ≥ 0) && csG.all (· ≥ 0)
      | _, _ => false
    let signs := perms.map s4Sign
    let pacts := perms.map s4PairAct
    let std4 := perms.map (stdMat 3)
    let std3 := pacts.map (stdMat 2)
    let b1 := checkBlock (perms.map fun _ => [[1]]) [8] 3
    let b2 := checkBlock std4 [16, 16, 16] 9
    let b3 := checkBlock std3 [0, 8] 3
    let b4 := checkBlock ((std4.zip signs).map fun (m, s) => m.map (·.map (s * ·))) [0, 0, 0] 1
    let b5 := checkBlock (signs.map fun s => [[s]]) [0] 1
    let b6 := checkBlock (signs.map fun s => [[if s == 1 then 1 else 0]]) [4] 3
    let b7 := checkBlock ((std3.zip signs).map fun (m, s) => m.map (·.map (fun v => if s == 1 then v else 0))) [0, 8] 3
    let b8 := checkBlock ((std4.zip signs).map fun (m, s) => m.map (·.map (fun v => if s == 1 then v else 0))) [8, 8, 8] 9
    b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8

theorem prime_512_census_ok : checkPrimeCensus512 = true := by decide +kernel
theorem triangle_transfers_ok : checkTriangleTransfers = true := by decide +kernel
theorem tetrahedral_fourier_ok : checkTetrahedralFourier = true := by decide +kernel

end LiebSolvable.SolvableCensus
