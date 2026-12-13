module

public import LiebSolvable.PS4HWinSOSCones

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

namespace LiebSolvable

/-!
# PS4HWinSOSKernel: Pure-Kernel Exact-Integer Matrix SOS Checker & Soundness Proofs

Implements a 100% computable (zero `Rat`, zero `gcd`, zero `native_decide`) verifier for:
1. Symmetric integer Gram blocks decomposed as `Q² M = D (L Lᵀ) + Δ` with diagonally dominant `Δ`.
2. Sparse base-16 integer polynomial expansion + single-group-element orbit-witness reduction
   (`G48` for Piece 2 / Interior A; `G12` for Piece 3b / `K_rem`) against `targetScale * 4 D_{(3,1)}`.

And proves full complex Hermitian PSD soundness on `Interior A` and `K_rem`.
-/

/-! ### 1. Pure Computable Polynomial & DD-Residual Checker -/

def mergeStep (k1 : Nat) (c1 : Int) (xs : List (Nat × Int))
    (mergeTail : List (Nat × Int) → List (Nat × Int)) :
    List (Nat × Int) → List (Nat × Int)
  | [] => (k1, c1) :: xs
  | (k2, c2) :: ys =>
    if Nat.beq k1 k2 then
      let c := c1 + c2
      if c == 0 then mergeTail ys else (k1, c) :: mergeTail ys
    else if Nat.ble k1 k2 then (k1, c1) :: mergeTail ((k2, c2) :: ys)
    else (k2, c2) :: mergeStep k1 c1 xs mergeTail ys

def mergeSorted : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], ys => ys
  | (k1, c1) :: xs, ys => mergeStep k1 c1 xs (mergeSorted xs) ys

def mergePairs : List (List (Nat × Int)) → List (List (Nat × Int))
  | a :: b :: rest => mergeSorted a b :: mergePairs rest
  | xs => xs

def mergeAll : Nat → List (List (Nat × Int)) → List (Nat × Int)
  | _, [] => []
  | _, [a] => a
  | 0, xs => xs.foldl mergeSorted []
  | fuel + 1, xs => mergeAll fuel (mergePairs xs)

def normPoly (l : List (Nat × Int)) : List (Nat × Int) :=
  mergeAll 22 (l.filterMap fun p => if p.2 == 0 then none else some [p])

def scalePoly (c : Int) (l : List (Nat × Int)) : List (Nat × Int) :=
  if c == 0 then [] else l.map fun p => (p.1, c * p.2)

/-- Group action on a base-16 packed monomial `m` for `g < 48`. -/
def actMon (g : Nat) (m : Nat) : Nat :=
  let f (i : Nat) : Nat := ((m / pow16 i) % 16) * pow16 (g48Vmap g i)
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11

/-- Group action on a matrix-entry key `k = m * 9 + a * 3 + b`, returning `(newKey, sign)`. -/
def actKey (g : Nat) (k : Nat) : Nat × Int :=
  let m := k / 9
  let ab := k % 9
  let a := ab / 3
  let b := ab % 3
  let nm := actMon g m
  let g2 := g / 2
  let na0 := g48Xcol g2 a
  let nb0 := g48Xcol g2 b
  let sgn := g48Xsgn g2 a * g48Xsgn g2 b
  let (na, nb) := if g % 2 == 1 then (nb0, na0) else (na0, nb0)
  (nm * 9 + na * 3 + nb, sgn)

/-- Apply one witness group element (mapped via `toG48`) to each term of `p`. -/
def applyWitnesses (toG48 : Nat → Nat) : List (Nat × Int) → List Nat → List (Nat × Int)
  | (k, c) :: ps, w :: ws =>
    let (nk, sgn) := actKey (toG48 w) k
    (nk, c * sgn) :: applyWitnesses toG48 ps ws
  | ps, [] => ps
  | [], _ => []

/-- Expand a polynomial over a list of `G48` indices. -/
def expandGroup (gs : List Nat) (p : List (Nat × Int)) : List (Nat × Int) :=
  gs.flatMap fun g => p.map fun (k, c) =>
    let (nk, sgn) := actKey g k
    (nk, c * sgn)

/-- Allowed cones for Interior A vs `K_rem`. -/
def isInteriorACone : ConeId → Bool
  | .one | .E | .threeSubE | .E3E | .L2E | .L2_3E | .t2 | .d2 | .d3 | .v0_5 | .c22_5 => true
  | _ => false

def isKremCone : ConeId → Bool
  | .one | .E | .threeSubE | .E3E | .t2 | .d2 | .d3 | .r0_ub_5 | .r1_r0 | .c22_5 | .g_rem => true
  | _ => false

structure DiagTerm where
  cone : ConeId
  u : Nat
  mon : Nat
  a : Nat
  coeff : Int

structure CompData where
  cone : ConeId
  mult : Nat
  den : Nat
  basis : List (Nat × Nat × Nat)
  mLower : List (List Int)
  lLower : List (List Int)

structure FreeTerm where
  mon : Nat
  a : Nat
  b : Nat
  coeff : Int

/-- Fixed shift `Q² = (2^24)² = 2^48`. -/
def shiftQ2 : Nat := 281474976710656

/-- Pure-`Nat` signed dot product accumulator: returns `(pos, neg)` with `↑pos - ↑neg = ∑ xs_k ys_k`. -/
def dotAcc (pos neg : Nat) : List Int → List Int → Nat × Nat
  | Int.ofNat a :: xs, Int.ofNat b :: ys => dotAcc (pos + a * b) neg xs ys
  | Int.negSucc a :: xs, Int.negSucc b :: ys => dotAcc (pos + (a + 1) * (b + 1)) neg xs ys
  | Int.ofNat a :: xs, Int.negSucc b :: ys => dotAcc pos (neg + a * (b + 1)) xs ys
  | Int.negSucc a :: xs, Int.ofNat b :: ys => dotAcc pos (neg + (a + 1) * b) xs ys
  | _, _ => (pos, neg)

/-- Returns `(pos, neg)` with `↑pos - ↑neg = shiftQ2 * mVal - den * (dotPos - dotNeg)`. -/
def deltaPair (den : Nat) (mVal : Int) (dotPos dotNeg : Nat) : Nat × Nat :=
  match mVal with
  | Int.ofNat m => (shiftQ2 * m + den * dotNeg, den * dotPos)
  | Int.negSucc m => (den * dotNeg, shiftQ2 * (m + 1) + den * dotPos)

def absDiffNat (a b : Nat) : Nat :=
  if b ≤ a then a - b else b - a

/-- Processes lower-triangular entries `j < i` of row `i`, returning `(absDeltas, rowOffSum)`. -/
def procLowerOff (den : Nat) (lRow : List Int) :
    List Int → List (List Int) → List Nat × Nat
  | m :: ms, prevL :: prevLs =>
    let (dp, dn) := dotAcc 0 0 lRow prevL
    let (p, n) := deltaPair den m dp dn
    let ad := absDiffNat p n
    let (restList, restSum) := procLowerOff den lRow ms prevLs
    (ad :: restList, ad + restSum)
  | _, _ => ([], 0)

/-- Sequential row loop checking diagonal dominance of `Δ = shiftQ2 * M - den * (L Lᵀ)`. -/
def checkRowsLoop (den : Nat) (prevLs : List (List Int)) (offs : List Nat)
    (diags : List (Nat × Nat)) : List (List Int) → List (List Int) → Bool
  | [], [] =>
    (diags.zip offs).all fun ((dp, dn), off) => dn + off ≤ dp
  | mRow :: mRest, lRow :: lRest =>
    let i := prevLs.length
    if mRow.length != i + 1 || lRow.length != i + 1 then false
    else
      let (rowAbs, rowOff) := procLowerOff den lRow mRow prevLs
      let mDiag := mRow.getLastD 0
      let (dpDiag, dnDiag) := dotAcc 0 0 lRow lRow
      let diagPair := deltaPair den mDiag dpDiag dnDiag
      let offs' := List.zipWith (· + ·) offs rowAbs ++ [rowOff]
      checkRowsLoop den (prevLs ++ [lRow]) offs' (diags ++ [diagPair]) mRest lRest
  | _, _ => false

def checkDiag (coneAllowed : ConeId → Bool) (t : DiagTerm) : Bool :=
  coneAllowed t.cone && (t.u < coneDim t.cone) && monBounded 3 t.mon && (t.a < 3) && (0 ≤ t.coeff)

def checkCompDD (coneAllowed : ConeId → Bool) (c : CompData) : Bool :=
  coneAllowed c.cone && (0 < c.mult) && (0 < c.den) &&
  (c.basis.length == c.mLower.length) && (c.mLower.length == c.lLower.length) &&
  (c.basis.all fun (u, m, a) => (u < coneDim c.cone) && monBounded 3 m && (a < 3)) &&
  checkRowsLoop c.den [] [] [] c.mLower c.lLower

def checkFree (f : FreeTerm) : Bool :=
  monBounded 3 f.mon && (f.a < 3) && (f.b < 3)

/-- Expand a diagonal term into sparse polynomial entries. -/
def expandDiag (t : DiagTerm) : List (Nat × Int) :=
  let mb := monConj t.mon + t.mon
  let ab := t.a * 3 + t.a
  (conePoly t.cone t.u t.u).map fun (em, cm) => ((mb + em) * 9 + ab, t.coeff * cm)

/-- Expand lower entries `j < i` of row `i` symmetrically (`(i,j)` and `(j,i)`). -/
def expandCompLower (cone : ConeId) (mult : Nat) (ui mi ai miBar : Nat) :
    List (Nat × Nat × Nat) → List Int → List (Nat × Int)
  | (uj, mj, aj) :: bs, mij :: ms =>
    let rest := expandCompLower cone mult ui mi ai miBar bs ms
    if mij == 0 then rest
    else
      let coeff := (mult : Int) * mij
      let mb1 := miBar + mj
      let ab1 := ai * 3 + aj
      let t1 := (conePoly cone ui uj).map fun (em, cm) => ((mb1 + em) * 9 + ab1, coeff * cm)
      let mb2 := monConj mj + mi
      let ab2 := aj * 3 + ai
      let t2 := (conePoly cone uj ui).map fun (em, cm) => ((mb2 + em) * 9 + ab2, coeff * cm)
      t1 ++ t2 ++ rest
  | _, _ => []

/-- Expand all rows of a component sequentially (zero random indexing). -/
def expandCompLoop (cone : ConeId) (mult : Nat) (prevBas : List (Nat × Nat × Nat)) :
    List (Nat × Nat × Nat) → List (List Int) → List (Nat × Int)
  | (ui, mi, ai) :: basRest, mRow :: mRest =>
    let miBar := monConj mi
    let offTerms := expandCompLower cone mult ui mi ai miBar prevBas mRow
    let mii := mRow.getLastD 0
    let diagTerms :=
      if mii == 0 then []
      else
        let coeff := (mult : Int) * mii
        let mb := miBar + mi
        let ab := ai * 3 + ai
        (conePoly cone ui ui).map fun (em, cm) => ((mb + em) * 9 + ab, coeff * cm)
    offTerms ++ diagTerms ++ expandCompLoop cone mult (prevBas ++ [(ui, mi, ai)]) basRest mRest
  | _, _ => []

def expandComp (c : CompData) : List (Nat × Int) :=
  expandCompLoop c.cone c.mult [] c.basis c.mLower

def expandFree (f : FreeTerm) : List (Nat × Int) :=
  let ab := f.a * 3 + f.b
  detEPoly.map fun (em, cm) => ((f.mon + em) * 9 + ab, f.coeff * cm)

def expandCertRaw (diags : List DiagTerm) (comps : List CompData)
    (frees : List FreeTerm) : List (Nat × Int) :=
  let pDiag := normPoly (diags.flatMap expandDiag)
  let pComps := comps.map fun c => normPoly (expandComp c)
  let pFree := normPoly (frees.flatMap expandFree)
  mergeAll 22 (pDiag :: pFree :: pComps)

def g48To48 (w : Nat) : Nat := w % 48
def g12To48 (w : Nat) : Nat := g12List.getD (w % 12) 0

def g48Range : List Nat := List.range 48

/-! ### 2. Polynomial Canonicalization Soundness -/

noncomputable section

lemma polyEval_nil (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) : polyEval z ξ [] = 0 := rfl

lemma polyEval_cons (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) (t : Nat × Int) (l : List (Nat × Int)) :
    polyEval z ξ (t :: l) = (t.2 : ℂ) * keyEval z ξ t.1 + polyEval z ξ l := rfl

lemma polyEval_append (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) (l1 l2 : List (Nat × Int)) :
    polyEval z ξ (l1 ++ l2) = polyEval z ξ l1 + polyEval z ξ l2 := by
  simp [polyEval, List.map_append, List.sum_append]

private lemma polyEval_mergeStep (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) (k1 : Nat) (c1 : Int)
    (xs : List (Nat × Int)) (mergeTail : List (Nat × Int) → List (Nat × Int))
    (hTail : ∀ ys, polyEval z ξ (mergeTail ys) = polyEval z ξ xs + polyEval z ξ ys) :
    ∀ ys : List (Nat × Int),
      polyEval z ξ (mergeStep k1 c1 xs mergeTail ys) =
        polyEval z ξ ((k1, c1) :: xs) + polyEval z ξ ys
  | [] => by simp [mergeStep, polyEval]
  | (k2, c2) :: ys => by
    unfold mergeStep
    split_ifs with h1 h2
    · have hk : k1 = k2 := Nat.beq_eq.mp h1
      dsimp only
      split_ifs with h3
      · have hc : c1 + c2 = 0 := by simpa using h3
        rw [hTail ys, polyEval_cons, polyEval_cons, hk]
        have hcc : (c1 : ℂ) + (c2 : ℂ) = 0 := by exact_mod_cast hc
        linear_combination (keyEval z ξ k2) * hcc.symm
      · rw [polyEval_cons, hTail ys, polyEval_cons, polyEval_cons, hk]
        push_cast; ring
    · rw [polyEval_cons, hTail ((k2, c2) :: ys), polyEval_cons, polyEval_cons]
      ring
    · rw [polyEval_cons, polyEval_mergeStep z ξ k1 c1 xs mergeTail hTail ys,
        polyEval_cons, polyEval_cons]
      ring

lemma polyEval_mergeSorted (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) :
    ∀ l1 l2 : List (Nat × Int),
      polyEval z ξ (mergeSorted l1 l2) = polyEval z ξ l1 + polyEval z ξ l2
  | [], ys => by simp [mergeSorted, polyEval]
  | (k1, c1) :: xs, ys =>
    polyEval_mergeStep z ξ k1 c1 xs (mergeSorted xs) (polyEval_mergeSorted z ξ xs) ys

lemma polyEval_mergePairs (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) :
    ∀ ls : List (List (Nat × Int)),
      ((mergePairs ls).map (polyEval z ξ)).sum = (ls.map (polyEval z ξ)).sum
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest => by
    simp only [mergePairs, List.map_cons, List.sum_cons, polyEval_mergeSorted,
      polyEval_mergePairs z ξ rest]
    ring

lemma polyEval_mergeAll (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) :
    ∀ (fuel : Nat) (ls : List (List (Nat × Int))),
      polyEval z ξ (mergeAll fuel ls) = (ls.map (polyEval z ξ)).sum
  | _, [] => by simp [mergeAll, polyEval]
  | _, [a] => by simp [mergeAll]
  | 0, a :: b :: rest => by
    have hfold : ∀ (acc : List (Nat × Int)) (xs : List (List (Nat × Int))),
        polyEval z ξ (xs.foldl mergeSorted acc) =
          polyEval z ξ acc + (xs.map (polyEval z ξ)).sum := by
      intro acc xs
      induction xs generalizing acc with
      | nil => simp
      | cons x xs ih =>
        simp only [List.foldl_cons, ih, polyEval_mergeSorted, List.map_cons, List.sum_cons]
        ring
    simp only [mergeAll, hfold, polyEval_nil, zero_add]
  | fuel + 1, a :: b :: rest => by
    simp only [mergeAll, polyEval_mergeAll z ξ fuel, polyEval_mergePairs]

lemma polyEval_normPoly (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) (l : List (Nat × Int)) :
    polyEval z ξ (normPoly l) = polyEval z ξ l := by
  unfold normPoly
  rw [polyEval_mergeAll]
  induction l with
  | nil => simp [polyEval]
  | cons p ps ih =>
    simp only [List.filterMap_cons, polyEval_cons]
    by_cases hp : (p.2 == 0) = true
    · have hp0 : p.2 = 0 := by simpa using hp
      rw [hp]
      simp only [↓reduceIte, hp0, Int.cast_zero, zero_mul, zero_add]
      exact ih
    · have hpf : (p.2 == 0) = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih,
        polyEval_cons, polyEval_nil, add_zero]

lemma polyEval_scalePoly (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ) (c : Int) (l : List (Nat × Int)) :
    polyEval z ξ (scalePoly c l) = (c : ℂ) * polyEval z ξ l := by
  unfold scalePoly
  split_ifs with hc
  · have hc0 : c = 0 := by simpa using hc
    simp [hc0, polyEval]
  · induction l with
    | nil => simp [polyEval]
    | cons p ps ih =>
      simp only [List.map_cons, polyEval_cons, ih]
      push_cast; ring

lemma polyEval_flatMap {α : Type*} (z : Fin 6 → ℂ) (ξ : Fin 3 → ℂ)
    (l : List α) (f : α → List (Nat × Int)) :
    polyEval z ξ (l.flatMap f) = (l.map fun x => polyEval z ξ (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, polyEval_append, List.map_cons, List.sum_cons, ih]

/-! ### 3. `G48` and `G12` Group Actions & Orbit-Witness Theorem -/

/-- Action of `g : Fin 48` on a `4×4` complex matrix `E`. -/
def actMat (g : Fin 48) (E : MatN 4) : MatN 4 :=
  let Ep := E.submatrix ((g48Perm g)⁻¹ : PermN 4) ((g48Perm g)⁻¹ : PermN 4)
  if g48Conj g then Ep.map star else Ep

/-- Action of `g : Fin 48` on a vector `ξ : Fin 3 → ℂ`. -/
def actXi (g : Fin 48) (ξ : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let v := std31Rep (g48Perm g) *ᵥ ξ
  if g48Conj g then star v else v

private lemma std31Rep_real (p : PermN 4) (a b : Fin 3) :
    star (std31Rep p a b) = std31Rep p a b := by
  have hv : ∀ r : Fin 4, ∀ c : Fin 3, star (v31 r c) = v31 r c := fun r c => by
    fin_cases r <;> fin_cases c <;> simp [v31]
  simp only [std31Rep, frameRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_apply,
    Matrix.conjTranspose_apply, coordRep_apply, star_sum, star_mul', hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : p i = j <;> simp [h]

private lemma star_std31Rep_mulVec (p : PermN 4) (ξ : Fin 3 → ℂ) :
    star (std31Rep p *ᵥ ξ) = std31Rep p *ᵥ star ξ := by
  ext a
  simp only [Pi.star_apply, mulVec, dotProduct, star_sum, star_mul', std31Rep_real]

/-- Left action of `(p, cf) : PermN 4 × Bool` on `E` and `ξ`. -/
def actMatPair (pc : PermN 4 × Bool) (E : MatN 4) : MatN 4 :=
  let Ep := E.submatrix (pc.1⁻¹ : PermN 4) (pc.1⁻¹ : PermN 4)
  if pc.2 then Ep.map star else Ep

def actXiPair (pc : PermN 4 × Bool) (ξ : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let v := std31Rep pc.1 *ᵥ ξ
  if pc.2 then star v else v

lemma actMat_eq_pair (g : Fin 48) (E : MatN 4) :
    actMat g E = actMatPair (g48Perm g, g48Conj g) E := rfl

lemma actXi_eq_pair (g : Fin 48) (ξ : Fin 3 → ℂ) :
    actXi g ξ = actXiPair (g48Perm g, g48Conj g) ξ := rfl

lemma actMatPair_mul (p1 p2 : PermN 4) (c1 c2 : Bool) (E : MatN 4) :
    actMatPair (p1 * p2, xor c1 c2) E = actMatPair (p1, c1) (actMatPair (p2, c2) E) := by
  ext i j
  cases c1 <;> cases c2 <;>
    simp [actMatPair, Matrix.submatrix_apply, _root_.mul_inv_rev]

lemma actXiPair_mul (p1 p2 : PermN 4) (c1 c2 : Bool) (ξ : Fin 3 → ℂ) :
    actXiPair (p1 * p2, xor c1 c2) ξ = actXiPair (p1, c1) (actXiPair (p2, c2) ξ) := by
  cases c1 <;> cases c2 <;>
    simp [actXiPair, map_mul, ← Matrix.mulVec_mulVec, star_std31Rep_mulVec]

lemma g48_bijective : Function.Bijective (fun g : Fin 48 => (g48Perm g, g48Conj g)) := by
  have h1 : ∀ a b : Fin 48, (g48Perm a, g48Conj a) = (g48Perm b, g48Conj b) → a = b := by decide
  refine ⟨fun a b h => h1 a b h, ?_⟩
  have hcard : Fintype.card (Fin 48) = Fintype.card (PermN 4 × Bool) := by decide
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => h1 a b h, hcard⟩ |>.2

def g48Equiv : Fin 48 ≃ PermN 4 × Bool := Equiv.ofBijective _ g48_bijective

lemma g12_fix0 (k : Fin 12) : g48Perm (g12Idx k) 0 = 0 := by
  fin_cases k <;> decide

lemma g12_bijective :
    Function.Bijective (fun k : Fin 12 =>
      ((⟨g48Perm (g12Idx k), g12_fix0 k⟩ : {p : PermN 4 // p 0 = 0}), g48Conj (g12Idx k))) := by
  have hinj : Function.Injective (fun k : Fin 12 =>
      ((⟨g48Perm (g12Idx k), g12_fix0 k⟩ : {p : PermN 4 // p 0 = 0}), g48Conj (g12Idx k))) := by
    intro a b h
    have hp : g48Perm (g12Idx a) = g48Perm (g12Idx b) := congrArg (fun x => x.1.1) h
    have hc : g48Conj (g12Idx a) = g48Conj (g12Idx b) := congrArg Prod.snd h
    have hab : g12Idx a = g12Idx b := g48_bijective.1 (Prod.ext hp hc)
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; exact absurd hab (by decide))
  refine ⟨hinj, ?_⟩
  have hcard : Fintype.card (Fin 12) = Fintype.card ({p : PermN 4 // p 0 = 0} × Bool) := by
    have hsub : Fintype.card {p : PermN 4 // p 0 = 0} = 6 := by decide
    simp [Fintype.card_prod, hsub]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2

def g12Equiv : Fin 12 ≃ {p : PermN 4 // p 0 = 0} × Bool := Equiv.ofBijective _ g12_bijective

private def v31Two : Fin 4 → Fin 3 → Int
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => -1
  | 2, 0 => -1 | 2, 1 => 1  | 2, 2 => -1
  | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => 1

private lemma v31_eq_two (r : Fin 4) (c : Fin 3) : v31 r c = (v31Two r c : ℂ) / 2 := by
  fin_cases r <;> fin_cases c <;> simp [v31, v31Two] <;> norm_num

private lemma g48Xcol_lt (p : Fin 24) (a : Fin 3) : g48Xcol p.val a.val < 3 := by
  fin_cases p <;> fin_cases a <;> decide

private lemma std31Rep_s4Perm24_int (p : Fin 24) (a b : Fin 3) :
    ∑ i : Fin 4, v31Two (s4Perm24 p i) a * v31Two i b =
      if b.val = g48Xcol p.val a.val then 4 * g48Xsgn p.val a.val else 0 := by
  decide +revert

/-- Exact signed-permutation action of `std31Rep (s4Perm24 p)` matching `g48Xcol` and `g48Xsgn`. -/
private lemma std31Rep_s4Perm24_mulVec (p : Fin 24) (ξ : Fin 3 → ℂ) (a : Fin 3) :
    (std31Rep (s4Perm24 p) *ᵥ ξ) a =
      (g48Xsgn p.val a.val : ℂ) * ξ ⟨g48Xcol p.val a.val, g48Xcol_lt p a⟩ := by
  have hentry : ∀ b : Fin 3, std31Rep (s4Perm24 p) a b =
      if b.val = g48Xcol p.val a.val then (g48Xsgn p.val a.val : ℂ) else 0 := by
    intro b
    have hsum : std31Rep (s4Perm24 p) a b =
        ∑ i : Fin 4, v31 (s4Perm24 p i) a * v31 i b := by
      have hv_star : ∀ r : Fin 4, ∀ c : Fin 3, star (v31 r c) = v31 r c := fun r c => by
        rw [v31_eq_two]; simp
      simp only [std31Rep, frameRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_apply,
        Matrix.conjTranspose_apply, coordRep_apply, hv_star]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (s4Perm24 p i)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    rw [hsum]
    have h4 : ∑ i : Fin 4, v31 (s4Perm24 p i) a * v31 i b =
        ((∑ i : Fin 4, v31Two (s4Perm24 p i) a * v31Two i b : Int) : ℂ) / 4 := by
      simp only [v31_eq_two, Int.cast_sum, Int.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h4, std31Rep_s4Perm24_int p a b]
    split_ifs <;> simp [Int.cast_mul]
  simp only [mulVec, dotProduct, hentry, ite_mul, zero_mul]
  let c : Fin 3 := ⟨g48Xcol p.val a.val, g48Xcol_lt p a⟩
  rw [Finset.sum_eq_single c]
  · simp [c]
  · intro b _ hbc
    have hne : b.val ≠ g48Xcol p.val a.val := fun h => hbc (Fin.ext h)
    simp [hne]
  · simp

private lemma univ_fin12 :
    (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide

private lemma prod_fin12 {M : Type*} [CommMonoid M] (f : Fin 12 → M) :
    ∏ i : Fin 12, f i =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 * f 10 * f 11 := by
  rw [univ_fin12]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
    or_self, not_false_eq_true, Finset.prod_singleton]
  ac_rfl

private lemma sum_fin12 {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [univ_fin12]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
    or_self, not_false_eq_true, Finset.sum_singleton]
  ac_rfl

/-- Coordinate value of edge variable `i : Fin 12` (`0..5` = `z_i`, `6..11` = `star z_{i-6}`). -/
private def monVarVal (z : Fin 6 → ℂ) (i : Fin 12) : ℂ :=
  if h : i.val < 6 then z ⟨i.val, h⟩ else star (z ⟨i.val - 6, by omega⟩)

private lemma monEval_eq_prod12 (z : Fin 6 → ℂ) (m : Nat) :
    monEval z m = ∏ i : Fin 12, monVarVal z i ^ monDigit m i.val := by
  rw [prod_fin12]
  change monEval z m =
    z 0 ^ ((m / 1) % 16) * z 1 ^ ((m / 16) % 16) * z 2 ^ ((m / 256) % 16) *
    z 3 ^ ((m / 4096) % 16) * z 4 ^ ((m / 65536) % 16) * z 5 ^ ((m / 1048576) % 16) *
    star (z 0) ^ ((m / 16777216) % 16) * star (z 1) ^ ((m / 268435456) % 16) *
    star (z 2) ^ ((m / 4294967296) % 16) * star (z 3) ^ ((m / 68719476736) % 16) *
    star (z 4) ^ ((m / 1099511627776) % 16) * star (z 5) ^ ((m / 17592186044416) % 16)
  simp only [monEval, Nat.div_one]

private lemma g48Vmap_lt (g : Fin 48) (i : Fin 12) : g48Vmap g.val i.val < 12 := by
  fin_cases g <;> fin_cases i <;> decide

private lemma g48Vmap_bijective (g : Fin 48) :
    Function.Bijective (fun i : Fin 12 => (⟨g48Vmap g.val i.val, g48Vmap_lt g i⟩ : Fin 12)) := by
  have hinj : ∀ a b : Fin 12, g48Vmap g.val a.val = g48Vmap g.val b.val → a = b := by
    fin_cases g <;> decide
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => hinj a b (congrArg Fin.val h), rfl⟩

private def dirEdgePair (j : Fin 12) : Fin 4 × Fin 4 :=
  if h : j.val < 6 then edgePair ⟨j.val, h⟩
  else ((edgePair ⟨j.val - 6, by omega⟩).2, (edgePair ⟨j.val - 6, by omega⟩).1)

private lemma g48VmapBase_lt (p : Fin 24) (r : Fin 6) : g48VmapBase p.val r.val < 12 := by
  decide +revert

private lemma g48VmapBase_shift (p : Fin 24) (r : Fin 6) :
    g48VmapBase p.val (r.val + 6) = (g48VmapBase p.val r.val + 6) % 12 := by
  decide +revert

private lemma g48VmapBase_edgePair (p : Fin 24) (r : Fin 6) :
    ((s4Perm24 p)⁻¹ (edgePair r).1, (s4Perm24 p)⁻¹ (edgePair r).2) =
      dirEdgePair ⟨g48VmapBase p.val r.val, g48VmapBase_lt p r⟩ := by
  decide +revert

private lemma monVarVal_actMat {E : MatN 4} (hH : E.IsHermitian) (g : Fin 48) (i : Fin 12) :
    monVarVal (edges6 (actMat g E)) i =
      monVarVal (edges6 E) ⟨g48Vmap g.val i.val, g48Vmap_lt g i⟩ := by
  have hst : ∀ a b : Fin 4, star (E a b) = E b a := fun a b => by
    have h := congr_fun (congr_fun hH.eq b) a
    simpa [Matrix.conjTranspose_apply] using h
  have hedges6_eq : ∀ (M : MatN 4) (r : Fin 6), edges6 M r = M (edgePair r).1 (edgePair r).2 := by
    intro M r; fin_cases r <;> rfl
  have hmonVar_eq : ∀ j : Fin 12, monVarVal (edges6 E) j = E (dirEdgePair j).1 (dirEdgePair j).2 := by
    intro j
    by_cases hj : j.val < 6
    · simp only [monVarVal, dirEdgePair, hj, ↓reduceDIte, hedges6_eq]
    · simp only [monVarVal, dirEdgePair, hj, ↓reduceDIte, hedges6_eq, hst]
  have hbase : ∀ (p : Fin 24) (r : Fin 6),
      edges6 (E.submatrix ((s4Perm24 p)⁻¹ : PermN 4) ((s4Perm24 p)⁻¹ : PermN 4)) r =
        monVarVal (edges6 E) ⟨g48VmapBase p.val r.val, g48VmapBase_lt p r⟩ := by
    intro p r
    rw [hedges6_eq, Matrix.submatrix_apply, hmonVar_eq]
    have hpair := g48VmapBase_edgePair p r
    rw [← congrArg Prod.fst hpair, ← congrArg Prod.snd hpair]
  let p : Fin 24 := ⟨g.val / 2, by omega⟩
  have hperm : g48Perm g = s4Perm24 p := rfl
  by_cases hcf : g48Conj g = true
  · have hmod : g.val % 2 = 1 := by simpa [g48Conj] using hcf
    by_cases hi : i.val < 6
    · let r : Fin 6 := ⟨i.val, hi⟩
      have h1 : monVarVal (edges6 (actMat g E)) i =
          star (edges6 (E.submatrix ((s4Perm24 p)⁻¹ : PermN 4) ((s4Perm24 p)⁻¹ : PermN 4)) r) := by
        simp only [monVarVal, hi, ↓reduceDIte, actMat, hcf, ↓reduceIte, hperm, hedges6_eq,
          Matrix.map_apply]
        rfl
      rw [h1, hbase p r]
      have hv : g48Vmap g.val i.val = (g48VmapBase p.val r.val + 6) % 12 := by
        simp [g48Vmap, hmod, p, r]
      have hlt := g48VmapBase_lt p r
      by_cases hb6 : g48VmapBase p.val r.val < 6
      · have hge : ¬ (g48VmapBase p.val r.val + 6) % 12 < 6 := by omega
        have hsub : (g48VmapBase p.val r.val + 6) % 12 - 6 = g48VmapBase p.val r.val := by omega
        simp [monVarVal, hv, hb6, hge, hsub]
      · have heq : (g48VmapBase p.val r.val + 6) % 12 = g48VmapBase p.val r.val - 6 := by omega
        have hlt6 : g48VmapBase p.val r.val - 6 < 6 := by omega
        simp [monVarVal, hv, hb6, heq, hlt6]
    · let r : Fin 6 := ⟨i.val - 6, by omega⟩
      have h1 : monVarVal (edges6 (actMat g E)) i =
          edges6 (E.submatrix ((s4Perm24 p)⁻¹ : PermN 4) ((s4Perm24 p)⁻¹ : PermN 4)) r := by
        simp only [monVarVal, hi, ↓reduceDIte, actMat, hcf, ↓reduceIte, hperm, hedges6_eq,
          Matrix.map_apply, star_star]
        rfl
      rw [h1, hbase p r]
      have hv_base : g48VmapBase p.val i.val = (g48VmapBase p.val r.val + 6) % 12 := by
        have hri : i.val = r.val + 6 := by dsimp [r]; omega
        rw [hri]; exact g48VmapBase_shift p r
      have hv : g48Vmap g.val i.val = g48VmapBase p.val r.val := by
        have hlt := g48VmapBase_lt p r
        simp only [g48Vmap, hmod, beq_self_eq_true, ↓reduceIte, p, hv_base]
        dsimp only [p] at hlt ⊢
        omega
      simp [hv]
  · have hcf_f : g48Conj g = false := Bool.eq_false_iff.mpr hcf
    have hmod : (g.val % 2 == 1) = false := hcf_f
    by_cases hi : i.val < 6
    · let r : Fin 6 := ⟨i.val, hi⟩
      have h1 : monVarVal (edges6 (actMat g E)) i =
          edges6 (E.submatrix ((s4Perm24 p)⁻¹ : PermN 4) ((s4Perm24 p)⁻¹ : PermN 4)) r := by
        simp only [monVarVal, hi, ↓reduceDIte, actMat, hcf_f, Bool.false_eq_true, ↓reduceIte, hperm]
        rfl
      rw [h1, hbase p r]
      have hv : g48Vmap g.val i.val = g48VmapBase p.val r.val := by
        simp [g48Vmap, hmod, p, r]
      simp [hv]
    · let r : Fin 6 := ⟨i.val - 6, by omega⟩
      have h1 : monVarVal (edges6 (actMat g E)) i =
          star (edges6 (E.submatrix ((s4Perm24 p)⁻¹ : PermN 4) ((s4Perm24 p)⁻¹ : PermN 4)) r) := by
        simp only [monVarVal, hi, ↓reduceDIte, actMat, hcf_f, Bool.false_eq_true, ↓reduceIte, hperm]
        rfl
      rw [h1, hbase p r]
      have hv : g48Vmap g.val i.val = (g48VmapBase p.val r.val + 6) % 12 := by
        have hv_base : g48VmapBase p.val i.val = (g48VmapBase p.val r.val + 6) % 12 := by
          have hri : i.val = r.val + 6 := by dsimp [r]; omega
          rw [hri]; exact g48VmapBase_shift p r
        simp [g48Vmap, hmod, p, hv_base]
      have hlt := g48VmapBase_lt p r
      by_cases hb6 : g48VmapBase p.val r.val < 6
      · have hge : ¬ (g48VmapBase p.val r.val + 6) % 12 < 6 := by omega
        have hsub : (g48VmapBase p.val r.val + 6) % 12 - 6 = g48VmapBase p.val r.val := by omega
        simp [monVarVal, hv, hb6, hge, hsub]
      · have heq : (g48VmapBase p.val r.val + 6) % 12 = g48VmapBase p.val r.val - 6 := by omega
        have hlt6 : g48VmapBase p.val r.val - 6 < 6 := by omega
        simp [monVarVal, hv, hb6, heq, hlt6]

private lemma monDigit_actMon (g : Fin 48) (m : Nat) (i : Fin 12) :
    monDigit (actMon g.val m) (g48Vmap g.val i.val) = monDigit m i.val := by
  let e : Fin 12 ≃ Fin 12 := Equiv.ofBijective _ (g48Vmap_bijective g)
  have hact_sum : actMon g.val m = ∑ k : Fin 12, monDigit m k.val * pow16 (e k).val := by
    rw [sum_fin12]
    rfl
  -- Reindex the sum by `e⁻¹` so each base-16 place `j : Fin 12` has digit `monDigit m (e.symm j).val < 16`
  have hre : actMon g.val m = ∑ j : Fin 12, monDigit m (e.symm j).val * 16 ^ j.val := by
    rw [hact_sum]
    refine Fintype.sum_equiv e _ _ fun k => ?_
    have hpow : pow16 (e k).val = 16 ^ (e k).val := by
      have hk := (e k).isLt; interval_cases (e k).val <;> decide
    simp [hpow]
  have hbase16 : ∀ (f : Fin 12 → Nat), (∀ j, f j < 16) →
      ∀ r : Fin 12, ((∑ j : Fin 12, f j * 16 ^ j.val) / 16 ^ r.val) % 16 = f r := by
    intro f hf r
    have hsplit : ∑ j : Fin 12, f j * 16 ^ j.val =
        (∑ j ∈ Finset.univ.filter (fun j : Fin 12 => j.val < r.val), f j * 16 ^ j.val) +
        f r * 16 ^ r.val +
        (∑ j ∈ Finset.univ.filter (fun j : Fin 12 => r.val < j.val), f j * 16 ^ j.val) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 12))
        (fun j => j.val < r.val) (fun j => f j * 16 ^ j.val)).symm
      have h2 := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun j : Fin 12 => ¬ j.val < r.val))
        (fun j => j = r) (fun j => f j * 16 ^ j.val)).symm
      rw [h1, h2]
      have hmem : Finset.filter (fun j : Fin 12 => j = r)
          (Finset.filter (fun j : Fin 12 => ¬ j.val < r.val) Finset.univ) = {r} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨Nat.lt_irrefl _, rfl⟩
      have hgt : Finset.filter (fun j : Fin 12 => ¬ j = r)
          (Finset.filter (fun j : Fin 12 => ¬ j.val < r.val) Finset.univ) =
          Finset.filter (fun j : Fin 12 => r.val < j.val) Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne (Nat.not_lt.mp h1) (fun e => h2 (Fin.ext e.symm))
        · intro hlt; exact ⟨Nat.not_lt.mpr hlt.le, fun e => Nat.ne_of_gt hlt (congrArg Fin.val e)⟩
      rw [hmem, Finset.sum_singleton, hgt]
      ring
    have hlo_lt : ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => j.val < r.val), f j * 16 ^ j.val <
        16 ^ r.val := by
      -- Bound directly via `Finset.range r.val`
      have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => j.val < r.val), f j * 16 ^ j.val ≤
          ∑ k ∈ Finset.range r.val, 15 * 16 ^ k := by
        let g12 : Nat → Nat := fun k => if hk : k < 12 then f ⟨k, hk⟩ else 0
        have hbi : ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => j.val < r.val), f j * 16 ^ j.val =
            ∑ k ∈ Finset.range r.val, g12 k * 16 ^ k := by
          refine Finset.sum_nbij (fun j => j.val) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          · intro a _ b _ h; exact Fin.ext h
          · intro k hk
            have hkr : k < r.val := Finset.mem_range.mp hk
            have hk12 : k < 12 := lt_trans hkr r.isLt
            refine ⟨⟨k, hk12⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩), rfl⟩
          · intro j _
            simp only [g12, j.isLt, ↓reduceDIte, Fin.eta]
        rw [hbi]
        refine Finset.sum_le_sum fun k _ => ?_
        have hfk : g12 k ≤ 15 := by
          dsimp only [g12]
          split_ifs with hk
          · exact Nat.lt_succ_iff.mp (hf ⟨k, hk⟩)
          · omega
        exact Nat.mul_le_mul_right _ hfk
      have hgeom : ∀ n : Nat, ∑ k ∈ Finset.range n, 15 * 16 ^ k + 1 = 16 ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ]; omega
      have hg := hgeom r.val
      omega
    have hhi_dvd : 16 ^ (r.val + 1) ∣
        ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => r.val < j.val), f j * 16 ^ j.val := by
      refine Finset.dvd_sum fun j hj => ?_
      have hlt : r.val + 1 ≤ j.val := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 16 hlt) _
    rcases hhi_dvd with ⟨q, hq⟩
    rw [hsplit, hq]
    have hfr := hf r
    have hpow_pos : 0 < 16 ^ r.val := Nat.pow_pos (by decide)
    have hmul : 16 ^ (r.val + 1) * q = (16 * q) * 16 ^ r.val := by rw [pow_succ]; ring
    rw [hmul]
    have hdiv : (∑ j ∈ Finset.univ.filter (fun j : Fin 12 => j.val < r.val), f j * 16 ^ j.val +
        f r * 16 ^ r.val + 16 * q * 16 ^ r.val) / 16 ^ r.val = f r + 16 * q := by
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => j.val < r.val), f j * 16 ^ j.val +
          f r * 16 ^ r.val + 16 * q * 16 ^ r.val =
          (∑ j ∈ Finset.univ.filter (fun j : Fin 12 => j.val < r.val), f j * 16 ^ j.val) +
          (f r + 16 * q) * 16 ^ r.val := by ring
      rw [h1, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlo_lt, zero_add]
    rw [hdiv]
    omega
  have hpow : pow16 (e i).val = 16 ^ (e i).val := by
    have hi := (e i).isLt; interval_cases (e i).val <;> decide
  have hf_lt : ∀ j : Fin 12, monDigit m (e.symm j).val < 16 := fun j => Nat.mod_lt _ (by decide)
  change (actMon g.val m / pow16 (e i).val) % 16 = monDigit m i.val
  rw [hre, hpow, hbase16 _ hf_lt (e i), Equiv.symm_apply_apply]

/-- Semantic equivariance of `monEval` under `actMat g`. -/
lemma monEval_act {E : MatN 4} (hH : E.IsHermitian) (g : Fin 48) (m : Nat) :
    monEval (edges6 (actMat g E)) m = monEval (edges6 E) (actMon g.val m) := by
  let e : Fin 12 ≃ Fin 12 := Equiv.ofBijective _ (g48Vmap_bijective g)
  rw [monEval_eq_prod12, monEval_eq_prod12]
  symm
  refine Fintype.prod_equiv e.symm _ _ fun j => ?_
  have hvar := monVarVal_actMat hH g (e.symm j)
  have hdig := monDigit_actMon g m (e.symm j)
  have hej : (⟨g48Vmap g.val (e.symm j).val, g48Vmap_lt g (e.symm j)⟩ : Fin 12) = j := by
    exact e.apply_symm_apply j
  have hejv : g48Vmap g.val (e.symm j).val = j.val := congrArg Fin.val hej
  rw [hvar, hej, ← hdig, hejv]

/-- Semantic equivariance of `keyEval` under `(actMat g, actXi g)`. -/
theorem keyEval_act {E : MatN 4} (hH : E.IsHermitian) (ξ : Fin 3 → ℂ) (g : Fin 48) (k : Nat) :
    keyEval (edges6 (actMat g E)) (actXi g ξ) k =
      ((actKey g.val k).2 : ℂ) * keyEval (edges6 E) ξ (actKey g.val k).1 := by
  let m := k / 9
  let a : Fin 3 := ⟨(k % 9) / 3, by omega⟩
  let b : Fin 3 := ⟨k % 3, by omega⟩
  let p : Fin 24 := ⟨g.val / 2, by omega⟩
  let na0 : Fin 3 := ⟨g48Xcol p.val a.val, g48Xcol_lt p a⟩
  let nb0 : Fin 3 := ⟨g48Xcol p.val b.val, g48Xcol_lt p b⟩
  have ha_xi : (std31Rep (g48Perm g) *ᵥ ξ) a = (g48Xsgn p.val a.val : ℂ) * ξ na0 :=
    std31Rep_s4Perm24_mulVec p ξ a
  have hb_xi : (std31Rep (g48Perm g) *ᵥ ξ) b = (g48Xsgn p.val b.val : ℂ) * ξ nb0 :=
    std31Rep_s4Perm24_mulVec p ξ b
  have hsgn_star : ∀ x : Fin 3, star (g48Xsgn p.val x.val : ℂ) = (g48Xsgn p.val x.val : ℂ) := by
    intro x; simp
  by_cases hcf : g48Conj g = true
  · have hmod : (g.val % 2 == 1) = true := hcf
    have hact : actKey g.val k =
        (actMon g.val m * 9 + nb0.val * 3 + na0.val, g48Xsgn p.val a.val * g48Xsgn p.val b.val) := by
      simp [actKey, m, a, b, p, na0, nb0, hmod]
    rw [hact, keyEval_mk]
    change monEval (edges6 (actMat g E)) m * star (actXi g ξ a) * actXi g ξ b = _
    rw [monEval_act hH g m]
    simp only [actXi, hcf, ↓reduceIte, Pi.star_apply, ha_xi, hb_xi, star_mul', star_star, hsgn_star]
    push_cast; ring
  · have hcf_f : g48Conj g = false := Bool.eq_false_iff.mpr hcf
    have hmod : (g.val % 2 == 1) = false := hcf_f
    have hact : actKey g.val k =
        (actMon g.val m * 9 + na0.val * 3 + nb0.val, g48Xsgn p.val a.val * g48Xsgn p.val b.val) := by
      simp [actKey, m, a, b, p, na0, nb0, hmod]
    rw [hact, keyEval_mk]
    change monEval (edges6 (actMat g E)) m * star (actXi g ξ a) * actXi g ξ b = _
    rw [monEval_act hH g m]
    simp only [actXi, hcf_f, Bool.false_eq_true, ↓reduceIte, ha_xi, hb_xi, star_mul', hsgn_star]
    push_cast; ring

/-- **Orbit-witness invariance over `G48`**: replacing each term of `p` by a single `G48`-image
    preserves the `G48`-averaged polynomial evaluation identically. -/
theorem sum_G48_applyWitnesses {E : MatN 4} (hH : E.IsHermitian) (ξ : Fin 3 → ℂ)
    (p : List (Nat × Int)) (wits : List Nat) :
    ∑ g : Fin 48, polyEval (edges6 (actMat g E)) (actXi g ξ) p =
      ∑ g : Fin 48, polyEval (edges6 (actMat g E)) (actXi g ξ) (applyWitnesses g48To48 p wits) := by
  have hsingle : ∀ (k : Nat) (g0 : Fin 48),
      ∑ g : Fin 48, keyEval (edges6 (actMat g E)) (actXi g ξ) k =
        ∑ g : Fin 48, ((actKey g0.val k).2 : ℂ) *
          keyEval (edges6 (actMat g E)) (actXi g ξ) (actKey g0.val k).1 := by
    intro k g0
    let p0 := g48Perm g0
    let c0 := g48Conj g0
    let φ : PermN 4 × Bool ≃ PermN 4 × Bool :=
      { toFun := fun x => (p0 * x.1, xor c0 x.2)
        invFun := fun x => (p0⁻¹ * x.1, xor c0 x.2)
        left_inv := fun ⟨p, c⟩ => by ext <;> simp [← mul_assoc]
        right_inv := fun ⟨p, c⟩ => by ext <;> simp [← mul_assoc] }
    have hstep1 : ∑ g : Fin 48, keyEval (edges6 (actMat g E)) (actXi g ξ) k =
        ∑ x : PermN 4 × Bool, keyEval (edges6 (actMatPair x E)) (actXiPair x ξ) k :=
      Fintype.sum_equiv g48Equiv
        (fun g => keyEval (edges6 (actMat g E)) (actXi g ξ) k)
        (fun x => keyEval (edges6 (actMatPair x E)) (actXiPair x ξ) k)
        fun _ => rfl
    have hstep2 : ∑ x : PermN 4 × Bool, keyEval (edges6 (actMatPair x E)) (actXiPair x ξ) k =
        ∑ x : PermN 4 × Bool, keyEval (edges6 (actMatPair (φ x) E)) (actXiPair (φ x) ξ) k :=
      (Fintype.sum_equiv φ
        (fun x => keyEval (edges6 (actMatPair (φ x) E)) (actXiPair (φ x) ξ) k)
        (fun x => keyEval (edges6 (actMatPair x E)) (actXiPair x ξ) k)
        fun _ => rfl).symm
    rw [hstep1, hstep2]
    refine (Fintype.sum_equiv g48Equiv
      (fun g => ((actKey g0.val k).2 : ℂ) *
        keyEval (edges6 (actMat g E)) (actXi g ξ) (actKey g0.val k).1)
      (fun x => keyEval (edges6 (actMatPair (φ x) E)) (actXiPair (φ x) ξ) k)
      fun g => ?_).symm
    have hmulE : actMatPair (φ (g48Equiv g)) E = actMat g0 (actMat g E) := by
      exact actMatPair_mul p0 (g48Perm g) c0 (g48Conj g) E
    have hmulX : actXiPair (φ (g48Equiv g)) ξ = actXi g0 (actXi g ξ) := by
      exact actXiPair_mul p0 (g48Perm g) c0 (g48Conj g) ξ
    have hHg : (actMat g E).IsHermitian := by
      have hsub : (E.submatrix ((g48Perm g)⁻¹ : PermN 4) ((g48Perm g)⁻¹ : PermN 4)).IsHermitian := by
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
        have h := congr_fun (congr_fun hH.eq ((g48Perm g)⁻¹ i)) ((g48Perm g)⁻¹ j)
        simpa [Matrix.conjTranspose_apply] using h
      by_cases hc : g48Conj g
      · simp only [actMat, hc, ↓reduceIte]
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
        exact congrArg star (congr_fun (congr_fun hsub.eq i) j)
      · simp only [actMat, hc, Bool.false_eq_true, ↓reduceIte]; exact hsub
    rw [hmulE, hmulX, keyEval_act hHg (actXi g ξ) g0 k]
  induction p generalizing wits with
  | nil => cases wits <;> simp [applyWitnesses, polyEval]
  | cons t ps ih =>
    cases wits with
    | nil => simp [applyWitnesses]
    | cons w ws =>
      simp only [applyWitnesses, polyEval_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · let g0 : Fin 48 := ⟨g48To48 w, Nat.mod_lt _ (by decide)⟩
        have h := hsingle t.1 g0
        rw [h, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        push_cast; ring
      · exact ih ws

/-- **Orbit-witness invariance over `G12`**: same over the 12-element stabilizer of vertex `0`. -/
theorem sum_G12_applyWitnesses {E : MatN 4} (hH : E.IsHermitian) (ξ : Fin 3 → ℂ)
    (p : List (Nat × Int)) (wits : List Nat) :
    ∑ k : Fin 12, polyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ) p =
      ∑ k : Fin 12, polyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ)
        (applyWitnesses g12To48 p wits) := by
  have hg12_eq : ∀ w : Nat, g12To48 w = (g12Idx ⟨w % 12, Nat.mod_lt _ (by decide)⟩).val := by
    intro w
    have h : ∀ r : Fin 12, g12To48 r.val = (g12Idx r).val := by decide
    have hmod : g12To48 w = g12To48 (w % 12) := by simp [g12To48]
    rw [hmod]
    exact h ⟨w % 12, Nat.mod_lt _ (by decide)⟩
  have hsingle : ∀ (key : Nat) (k0 : Fin 12),
      ∑ k : Fin 12, keyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ) key =
        ∑ k : Fin 12, ((actKey (g12Idx k0).val key).2 : ℂ) *
          keyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ) (actKey (g12Idx k0).val key).1 := by
    intro key k0
    let p0 : {p : PermN 4 // p 0 = 0} := ⟨g48Perm (g12Idx k0), g12_fix0 k0⟩
    let c0 := g48Conj (g12Idx k0)
    let φ : {p : PermN 4 // p 0 = 0} × Bool ≃ {p : PermN 4 // p 0 = 0} × Bool :=
      { toFun := fun x => (⟨p0.1 * x.1.1, by simp [Equiv.Perm.mul_apply, x.1.2, p0.2]⟩, xor c0 x.2)
        invFun := fun x => (⟨p0.1⁻¹ * x.1.1, by
          have hinv : p0.1⁻¹ 0 = 0 := (Equiv.symm_apply_eq p0.1).mpr p0.2.symm
          simp [Equiv.Perm.mul_apply, x.1.2, hinv]⟩, xor c0 x.2)
        left_inv := fun ⟨⟨p, hp⟩, c⟩ => by ext <;> simp [← mul_assoc]
        right_inv := fun ⟨⟨p, hp⟩, c⟩ => by ext <;> simp [← mul_assoc] }
    have hstep1 : ∑ k : Fin 12, keyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ) key =
        ∑ x : {p : PermN 4 // p 0 = 0} × Bool,
          keyEval (edges6 (actMatPair (x.1.1, x.2) E)) (actXiPair (x.1.1, x.2) ξ) key :=
      Fintype.sum_equiv g12Equiv
        (fun k => keyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ) key)
        (fun x => keyEval (edges6 (actMatPair (x.1.1, x.2) E)) (actXiPair (x.1.1, x.2) ξ) key)
        fun _ => rfl
    have hstep2 : ∑ x : {p : PermN 4 // p 0 = 0} × Bool,
          keyEval (edges6 (actMatPair (x.1.1, x.2) E)) (actXiPair (x.1.1, x.2) ξ) key =
        ∑ x : {p : PermN 4 // p 0 = 0} × Bool,
          keyEval (edges6 (actMatPair ((φ x).1.1, (φ x).2) E)) (actXiPair ((φ x).1.1, (φ x).2) ξ) key :=
      (Fintype.sum_equiv φ
        (fun x => keyEval (edges6 (actMatPair ((φ x).1.1, (φ x).2) E)) (actXiPair ((φ x).1.1, (φ x).2) ξ) key)
        (fun x => keyEval (edges6 (actMatPair (x.1.1, x.2) E)) (actXiPair (x.1.1, x.2) ξ) key)
        fun _ => rfl).symm
    rw [hstep1, hstep2]
    refine (Fintype.sum_equiv g12Equiv
      (fun k => ((actKey (g12Idx k0).val key).2 : ℂ) *
        keyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ) (actKey (g12Idx k0).val key).1)
      (fun x => keyEval (edges6 (actMatPair ((φ x).1.1, (φ x).2) E)) (actXiPair ((φ x).1.1, (φ x).2) ξ) key)
      fun k => ?_).symm
    have hmulE : actMatPair ((φ (g12Equiv k)).1.1, (φ (g12Equiv k)).2) E =
        actMat (g12Idx k0) (actMat (g12Idx k) E) :=
      actMatPair_mul p0.1 (g48Perm (g12Idx k)) c0 (g48Conj (g12Idx k)) E
    have hmulX : actXiPair ((φ (g12Equiv k)).1.1, (φ (g12Equiv k)).2) ξ =
        actXi (g12Idx k0) (actXi (g12Idx k) ξ) :=
      actXiPair_mul p0.1 (g48Perm (g12Idx k)) c0 (g48Conj (g12Idx k)) ξ
    have hHk : (actMat (g12Idx k) E).IsHermitian := by
      have hsub : (E.submatrix ((g48Perm (g12Idx k))⁻¹ : PermN 4) ((g48Perm (g12Idx k))⁻¹ : PermN 4)).IsHermitian := by
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
        have h := congr_fun (congr_fun hH.eq ((g48Perm (g12Idx k))⁻¹ i)) ((g48Perm (g12Idx k))⁻¹ j)
        simpa [Matrix.conjTranspose_apply] using h
      by_cases hc : g48Conj (g12Idx k)
      · simp only [actMat, hc, ↓reduceIte]
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
        exact congrArg star (congr_fun (congr_fun hsub.eq i) j)
      · simp only [actMat, hc, Bool.false_eq_true, ↓reduceIte]; exact hsub
    rw [hmulE, hmulX, keyEval_act hHk (actXi (g12Idx k) ξ) (g12Idx k0) key]
  induction p generalizing wits with
  | nil => cases wits <;> simp [applyWitnesses, polyEval]
  | cons t ps ih =>
    cases wits with
    | nil => simp [applyWitnesses]
    | cons w ws =>
      simp only [applyWitnesses, polyEval_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · let k0 : Fin 12 := ⟨w % 12, Nat.mod_lt _ (by decide)⟩
        rw [hg12_eq w, hsingle t.1 k0, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      · exact ih ws

private lemma fin_sum_eq_list_range_sum : ∀ (n : Nat) (f : Nat → ℂ),
    ∑ i : Fin n, f i.val = ((List.range n).map f).sum
  | 0, _ => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append]
    simp [fin_sum_eq_list_range_sum n f]

theorem sum_G48_eq_expandGroup {E : MatN 4} (hH : E.IsHermitian) (ξ : Fin 3 → ℂ)
    (p : List (Nat × Int)) :
    ∑ g : Fin 48, polyEval (edges6 (actMat g E)) (actXi g ξ) p =
      polyEval (edges6 E) ξ (expandGroup g48Range p) := by
  have hterm : ∀ g : Fin 48,
      polyEval (edges6 (actMat g E)) (actXi g ξ) p =
        polyEval (edges6 E) ξ (p.map fun (k, c) => let (nk, sgn) := actKey g.val k; (nk, c * sgn)) := by
    intro g
    induction p with
    | nil => rfl
    | cons t ps ih =>
      simp only [List.map_cons, polyEval_cons, ih, keyEval_act hH ξ g t.1]
      push_cast; ring
  simp_rw [hterm, expandGroup, polyEval_flatMap]
  exact fin_sum_eq_list_range_sum 48 fun g =>
    polyEval (edges6 E) ξ (p.map fun (k, c) => let (nk, sgn) := actKey g k; (nk, c * sgn))

theorem sum_G12_eq_expandGroup {E : MatN 4} (hH : E.IsHermitian) (ξ : Fin 3 → ℂ)
    (p : List (Nat × Int)) :
    ∑ k : Fin 12, polyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ) p =
      polyEval (edges6 E) ξ (expandGroup g12List p) := by
  have hterm : ∀ k : Fin 12,
      polyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ) p =
        polyEval (edges6 E) ξ
          (p.map fun (key, c) => let (nk, sgn) := actKey (g12Idx k).val key; (nk, c * sgn)) := by
    intro k
    induction p with
    | nil => rfl
    | cons t ps ih =>
      simp only [List.map_cons, polyEval_cons, ih, keyEval_act hH ξ (g12Idx k) t.1]
      push_cast; ring
  simp_rw [hterm, expandGroup, polyEval_flatMap]
  have hg12_val : ∀ k : Fin 12, (g12Idx k).val = k.val := by decide
  have hg12_list : g12List = List.range 12 := rfl
  simp_rw [hg12_val, hg12_list]
  exact fin_sum_eq_list_range_sum 12 fun g =>
    polyEval (edges6 E) ξ (p.map fun (key, c) => let (nk, sgn) := actKey g key; (nk, c * sgn))

/-! ### 4. DD-Residual Checker & Block Positivity Soundness -/

/-- For any symmetric diagonally dominant integer matrix `Δ` and any PSD matrix `C`,
    the Hadamard quadratic form `∑_{i,j} Δ_{ij} star(v_i) C_{u_i, u_j} v_j` has real part `≥ 0`. -/
lemma symm_dd_quadForm_nonneg {d cdim : ℕ} {C : Matrix (Fin cdim) (Fin cdim) ℂ}
    (hC : C.PosSemidef) (u : Fin d → Fin cdim) (v : Fin d → ℂ)
    (Δ : Fin d → Fin d → Int) (hSym : ∀ i j, Δ i j = Δ j i)
    (hDD : ∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, (Δ i j).natAbs ≤ Δ i i) :
    0 ≤ (∑ i : Fin d, ∑ j : Fin d, (Δ i j : ℂ) * star (v i) * C (u i) (u j) * v j).re := by
  -- For each i, diagonal slack `(Δ i i - ∑_{j ≠ i} |Δ i j|) ≥ 0`
  have hquad_pos : ∀ x : Fin cdim → ℂ, 0 ≤ (star x ⬝ᵥ (C *ᵥ x)).re := fun x =>
    (Complex.nonneg_iff.mp (hC.dotProduct_mulVec_nonneg x)).1
  have hsingle : ∀ i : Fin d,
      star (Pi.single (u i) (v i)) ⬝ᵥ (C *ᵥ Pi.single (u i) (v i)) =
        star (v i) * C (u i) (u i) * v i := by
    intro i
    rw [dotProduct, Finset.sum_eq_single (u i)]
    · simp [mulVec, dotProduct, Pi.single_apply, mul_assoc]
    · intro x _ hx; simp [hx]
    · simp
  have hpair : ∀ (i j : Fin d) (s : ℂ), star s = s → s * s = 1 →
      star (Pi.single (u i) (v i) + Pi.single (u j) (s * v j)) ⬝ᵥ
        (C *ᵥ (Pi.single (u i) (v i) + Pi.single (u j) (s * v j))) =
        star (v i) * C (u i) (u i) * v i +
        star (v j) * C (u j) (u j) * v j +
        s * (star (v i) * C (u i) (u j) * v j) +
        s * (star (v j) * C (u j) (u i) * v i) := by
    intro i j s hs hss
    have hmul : ∀ a b : Fin cdim, ∀ p q : ℂ,
        star (Pi.single a p) ⬝ᵥ (C *ᵥ Pi.single b q) = star p * C a b * q := by
      intro a b p q
      rw [dotProduct, Finset.sum_eq_single a]
      · simp [mulVec, dotProduct, Pi.single_apply, mul_assoc]
      · intro x _ hx; simp [hx]
      · simp
    rw [Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hmul, hmul, hmul, hmul]
    simp only [star_mul', hs]
    linear_combination (star (v j) * C (u j) (u j) * v j) * hss
  let sgnC (x : Int) : ℂ := if 0 ≤ x then 1 else -1
  have hsgn_mul : ∀ x : Int, ((x.natAbs : ℂ)) * sgnC x = (x : ℂ) := by
    intro x
    by_cases hx : 0 ≤ x
    · have hnat : ((x.natAbs : Int) : ℂ) = (x : ℂ) := congrArg Int.cast (Int.natAbs_of_nonneg hx)
      simp only [sgnC, hx, ↓reduceIte, mul_one]
      simpa using hnat
    · have hnat : ((x.natAbs : Int) : ℂ) = ((-x : Int) : ℂ) :=
        congrArg Int.cast (Int.ofNat_natAbs_of_nonpos (le_of_not_ge hx))
      simp only [sgnC, hx, ↓reduceIte, mul_neg, mul_one]
      simp only [Int.cast_natCast, Int.cast_neg] at hnat
      rw [hnat, neg_neg]
  have hsgn_symm : ∀ i j, sgnC (Δ i j) = sgnC (Δ j i) := fun i j => by rw [hSym i j]
  have habs_symm : ∀ i j, (Δ i j).natAbs = (Δ j i).natAbs := fun i j => by rw [hSym i j]
  -- Exact algebraic identity: LHS = ∑_i slack_i * Q(e_{u_i} v_i) + (1/2) ∑_{i ≠ j} |Δ_{ij}| * Q(e_{u_i} v_i + sgn e_{u_j} v_j)
  let slack : Fin d → ℝ := fun i => (Δ i i : ℝ) - ∑ j ∈ Finset.univ.erase i, ((Δ i j).natAbs : ℝ)
  have hslack_nn : ∀ i : Fin d, 0 ≤ slack i := by
    intro i
    have h2 : (((∑ j ∈ Finset.univ.erase i, (Δ i j).natAbs : ℕ) : Int) : ℝ) ≤ ((Δ i i : Int) : ℝ) :=
      Int.cast_le.mpr (hDD i)
    have h3 : (∑ j ∈ Finset.univ.erase i, ((Δ i j).natAbs : ℝ)) ≤ (Δ i i : ℝ) := by
      simpa [Nat.cast_sum] using h2
    simp only [slack]; linarith
  have hident :
      (∑ i : Fin d, ∑ j : Fin d, (Δ i j : ℂ) * star (v i) * C (u i) (u j) * v j) =
      (∑ i : Fin d, (slack i : ℂ) * (star (Pi.single (u i) (v i)) ⬝ᵥ (C *ᵥ Pi.single (u i) (v i)))) +
      (1 / 2 : ℂ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        ((Δ i j).natAbs : ℂ) *
          (star (Pi.single (u i) (v i) + Pi.single (u j) (sgnC (Δ i j) * v j)) ⬝ᵥ
            (C *ᵥ (Pi.single (u i) (v i) + Pi.single (u j) (sgnC (Δ i j) * v j)))) := by
    have hp_rw : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i,
        ((Δ i j).natAbs : ℂ) *
          (star (Pi.single (u i) (v i) + Pi.single (u j) (sgnC (Δ i j) * v j)) ⬝ᵥ
            (C *ᵥ (Pi.single (u i) (v i) + Pi.single (u j) (sgnC (Δ i j) * v j)))) =
        ((Δ i j).natAbs : ℂ) * (star (v i) * C (u i) (u i) * v i) +
        ((Δ i j).natAbs : ℂ) * (star (v j) * C (u j) (u j) * v j) +
        (Δ i j : ℂ) * star (v i) * C (u i) (u j) * v j +
        (Δ j i : ℂ) * star (v j) * C (u j) (u i) * v i := by
      intro i j _
      have hs : star (sgnC (Δ i j)) = sgnC (Δ i j) := by
        by_cases hx : 0 ≤ Δ i j <;> simp [sgnC, hx]
      have hss : sgnC (Δ i j) * sgnC (Δ i j) = 1 := by
        by_cases hx : 0 ≤ Δ i j <;> simp [sgnC, hx]
      rw [hpair i j (sgnC (Δ i j)) hs hss]
      have hm' := hsgn_mul (Δ i j)
      rw [hSym j i]
      linear_combination
        (star (v i) * C (u i) (u j) * v j + star (v j) * C (u j) (u i) * v i) * hm'
    have hsum_swap : ∀ f : Fin d → Fin d → ℂ,
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f j i =
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j := by
      intro f
      have h1 : ∀ g : Fin d → Fin d → ℂ,
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, g i j =
            ∑ i : Fin d, ∑ j : Fin d, if j ≠ i then g i j else 0 := fun g => by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        congr 1; ext j; simp
      rw [h1, h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases hij : i = j <;> simp [hij, Ne.symm]
    have hpair_sum :
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          ((Δ i j).natAbs : ℂ) *
            (star (Pi.single (u i) (v i) + Pi.single (u j) (sgnC (Δ i j) * v j)) ⬝ᵥ
              (C *ᵥ (Pi.single (u i) (v i) + Pi.single (u j) (sgnC (Δ i j) * v j)))) =
        2 * (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
              ((Δ i j).natAbs : ℂ) * (star (v i) * C (u i) (u i) * v i)) +
        2 * (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
              (Δ i j : ℂ) * star (v i) * C (u i) (u j) * v j) := by
      have hcongr : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            ((Δ i j).natAbs : ℂ) *
              (star (Pi.single (u i) (v i) + Pi.single (u j) (sgnC (Δ i j) * v j)) ⬝ᵥ
                (C *ᵥ (Pi.single (u i) (v i) + Pi.single (u j) (sgnC (Δ i j) * v j)))) =
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            (((Δ i j).natAbs : ℂ) * (star (v i) * C (u i) (u i) * v i) +
             ((Δ j i).natAbs : ℂ) * (star (v j) * C (u j) (u j) * v j) +
             (Δ i j : ℂ) * star (v i) * C (u i) (u j) * v j +
             (Δ j i : ℂ) * star (v j) * C (u j) (u i) * v i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
        rw [hp_rw i j hj, habs_symm j i]
      rw [hcongr]
      simp only [Finset.sum_add_distrib]
      rw [hsum_swap (fun a b => ((Δ a b).natAbs : ℂ) * (star (v a) * C (u a) (u a) * v a)),
        hsum_swap (fun a b => (Δ a b : ℂ) * star (v a) * C (u a) (u b) * v b)]
      ring
    rw [hpair_sum]
    simp_rw [hsingle, slack]
    have hlhs_split : ∑ i : Fin d, ∑ j : Fin d, (Δ i j : ℂ) * star (v i) * C (u i) (u j) * v j =
        (∑ i : Fin d, (Δ i i : ℂ) * star (v i) * C (u i) (u i) * v i) +
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (Δ i j : ℂ) * star (v i) * C (u i) (u j) * v j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    rw [hlhs_split]
    have hslack_exp : ∑ i : Fin d,
        (((Δ i i : ℝ) - ∑ j ∈ Finset.univ.erase i, ((Δ i j).natAbs : ℝ) : ℝ) : ℂ) *
          (star (v i) * C (u i) (u i) * v i) =
        (∑ i : Fin d, (Δ i i : ℂ) * star (v i) * C (u i) (u i) * v i) -
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          ((Δ i j).natAbs : ℂ) * (star (v i) * C (u i) (u i) * v i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [sub_mul, Finset.sum_mul]
      ring
    rw [hslack_exp]
    ring
  rw [hident, Complex.add_re]
  have h1 : 0 ≤ (∑ i : Fin d, (slack i : ℂ) *
      (star (Pi.single (u i) (v i)) ⬝ᵥ (C *ᵥ Pi.single (u i) (v i)))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [re_ofReal_mul]
    exact mul_nonneg (hslack_nn i) (hquad_pos _)
  have h2 : 0 ≤ ((1 / 2 : ℂ) * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      ((Δ i j).natAbs : ℂ) *
        (star (Pi.single (u i) (v i) + Pi.single (u j) (sgnC (Δ i j) * v j)) ⬝ᵥ
          (C *ᵥ (Pi.single (u i) (v i) + Pi.single (u j) (sgnC (Δ i j) * v j))))).re := by
    have hr : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hr, re_ofReal_mul]
    refine mul_nonneg (by norm_num) ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    have hn : ((Δ i j).natAbs : ℂ) = (((Δ i j).natAbs : ℝ) : ℂ) := by norm_cast
    rw [hn, re_ofReal_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hquad_pos _)
  linarith

private lemma dotAcc_spec : ∀ (p n : Nat) (xs ys : List Int),
    ((dotAcc p n xs ys).1 : Int) - (dotAcc p n xs ys).2 =
      (p : Int) - (n : Int) + (List.zipWith (· * ·) xs ys).sum
  | p, n, [], _ => by simp [dotAcc]
  | p, n, _ :: _, [] => by simp [dotAcc]
  | p, n, Int.ofNat a :: xs, Int.ofNat b :: ys => by
    simp only [dotAcc, List.zipWith_cons_cons, List.sum_cons, dotAcc_spec, Int.ofNat_eq_natCast]
    push_cast; ring
  | p, n, Int.negSucc a :: xs, Int.negSucc b :: ys => by
    simp only [dotAcc, List.zipWith_cons_cons, List.sum_cons, dotAcc_spec, Int.negSucc_eq]
    push_cast; ring
  | p, n, Int.ofNat a :: xs, Int.negSucc b :: ys => by
    simp only [dotAcc, List.zipWith_cons_cons, List.sum_cons, dotAcc_spec, Int.ofNat_eq_natCast, Int.negSucc_eq]
    push_cast; ring
  | p, n, Int.negSucc a :: xs, Int.ofNat b :: ys => by
    simp only [dotAcc, List.zipWith_cons_cons, List.sum_cons, dotAcc_spec, Int.ofNat_eq_natCast, Int.negSucc_eq]
    push_cast; ring

private lemma deltaPair_spec (den : Nat) (mVal : Int) (dp dn : Nat) :
    ((deltaPair den mVal dp dn).1 : Int) - (deltaPair den mVal dp dn).2 =
      (shiftQ2 : Int) * mVal - (den : Int) * ((dp : Int) - (dn : Int)) := by
  cases mVal with
  | ofNat m => simp only [deltaPair, Int.ofNat_eq_natCast]; push_cast; ring
  | negSucc m => simp only [deltaPair, Int.negSucc_eq]; push_cast; ring

private lemma absDiffNat_spec (a b : Nat) :
    (absDiffNat a b : Int) = (((a : Int) - (b : Int)).natAbs : Int) := by
  unfold absDiffNat
  split_ifs with h
  · have h1 : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
    rw [h1, Int.natAbs_natCast]
  · have h1 : (b : Int) - (a : Int) = ((b - a : Nat) : Int) := by omega
    have h2 : ((a : Int) - (b : Int)).natAbs = ((b : Int) - (a : Int)).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    rw [h2, h1, Int.natAbs_natCast]

private lemma list_zipWith_mul_eq_sum (xs ys : List Int) (kmax : Nat)
    (h1 : xs.length ≤ kmax) (h2 : ys.length ≤ kmax) :
    (List.zipWith (· * ·) xs ys).sum =
      ∑ k : Fin kmax, xs.getD k.val 0 * ys.getD k.val 0 := by
  induction kmax generalizing xs ys with
  | zero =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h1)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h2)
    simp [hx, hy]
  | succ kmax ih =>
    rw [Fin.sum_univ_succ]
    cases xs with
    | nil =>
      simp only [List.zipWith_nil_left, List.sum_nil, List.getD_nil, zero_mul, zero_add]
      symm; refine Finset.sum_eq_zero fun k _ => by simp
    | cons x xs =>
      cases ys with
      | nil =>
        simp only [List.zipWith_nil_right, List.sum_nil, List.getD_nil, mul_zero, zero_add]
        symm; refine Finset.sum_eq_zero fun k _ => by simp
      | cons y ys =>
        simp only [List.zipWith_cons_cons, List.sum_cons, Fin.val_succ, List.getD_cons_succ]
        congr 1
        exact ih xs ys (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2)

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {n : Nat} (h : n < l.length) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Symmetric integer matrix extracted from `mLower`. -/
def symMatEntry (mLower : List (List Int)) (i j : Nat) : Int :=
  if j ≤ i then (mLower.getD i []).getD j 0 else (mLower.getD j []).getD i 0

/-- Lower-triangular `L` entry `(i, k)` (`0` when out of range). -/
def lMatEntry (lLower : List (List Int)) (i k : Nat) : Int :=
  (lLower.getD i []).getD k 0

/-- Exact `Δ_{ij} = shiftQ2 * M_{ij} - den * ∑_k L_{ik} L_{jk}`. -/
def deltaEntry (den d : Nat) (mLower lLower : List (List Int)) (i j : Nat) : Int :=
  (shiftQ2 : Int) * symMatEntry mLower i j -
    (den : Int) * ∑ k : Fin d, lMatEntry lLower i k.val * lMatEntry lLower j k.val

private lemma deltaEntry_symm (den d : Nat) (mLower lLower : List (List Int)) (i j : Nat) :
    deltaEntry den d mLower lLower i j = deltaEntry den d mLower lLower j i := by
  unfold deltaEntry symMatEntry
  congr 1
  · congr 1
    by_cases hji : j ≤ i
    · by_cases hij : i ≤ j
      · have heq : i = j := Nat.le_antisymm hij hji; simp [heq]
      · simp [hji, hij]
    · have hij : i ≤ j := by omega
      simp [hji, hij]
  · congr 1
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma getLastD_eq_getD_pred : ∀ (l : List Int) (n : Nat),
    l.length = n + 1 → l.getLastD 0 = l.getD n 0
  | [], _, h => by simp at h
  | [a], n, h => by
    have hn : n = 0 := by simp at h; omega
    subst hn; simp [List.getLastD]
  | a :: b :: rest, n, h => by
    cases n with
    | zero => simp at h
    | succ n =>
      have h1 : (a :: b :: rest).getLastD 0 = (b :: rest).getLastD 0 := rfl
      rw [h1, getLastD_eq_getD_pred (b :: rest) n (by simp at h ⊢; omega)]
      rfl

/-- Clean inductive specification of `checkRowsLoop` returning `true`. -/
theorem checkRowsLoop_sound (den : Nat) (mLower lLower : List (List Int))
    (hlen : mLower.length = lLower.length)
    (hok : checkRowsLoop den [] [] [] mLower lLower = true) :
    let d := mLower.length
    (∀ i < d, (mLower.getD i []).length = i + 1 ∧ (lLower.getD i []).length = i + 1) ∧
    (∀ i : Fin d,
      ((∑ j ∈ Finset.univ.erase i, (deltaEntry den d mLower lLower i.val j.val).natAbs : Nat) : Int) ≤
        deltaEntry den d mLower lLower i.val i.val) := by
  let d := mLower.length
  -- Strengthen invariant for arbitrary suffix `(mRest, lRest)` starting at step `t = prevLs.length`
  have hproc : ∀ (i : Nat) (mRow lRow : List Int) (prevLs : List (List Int)),
      i < d → prevLs.length = i → mRow.length = i + 1 → lRow.length = i + 1 →
      mRow = mLower.getD i [] → lRow = lLower.getD i [] →
      (∀ j < i, prevLs.getD j [] = lLower.getD j [] ∧ (prevLs.getD j []).length ≤ d) →
      let res := procLowerOff den lRow mRow prevLs
      res.1.length = i ∧
      (∀ j < i, res.1.getD j 0 = (deltaEntry den d mLower lLower i j).natAbs) ∧
      res.2 = ∑ j : Fin i, (deltaEntry den d mLower lLower i j.val).natAbs := by
    intro i mRow lRow prevLs hi hplen hmlen hllen hmEq hlEq hprev
    have hgen : ∀ (j0 : Nat) (ms : List Int) (pls : List (List Int)),
        j0 + pls.length = i → ms.length ≥ pls.length →
        (∀ k < pls.length, ms.getD k 0 = symMatEntry mLower i (j0 + k)) →
        (∀ k < pls.length, pls.getD k [] = lLower.getD (j0 + k) [] ∧ (pls.getD k []).length ≤ d) →
        let res := procLowerOff den lRow ms pls
        res.1.length = pls.length ∧
        (∀ k < pls.length, res.1.getD k 0 = (deltaEntry den d mLower lLower i (j0 + k)).natAbs) ∧
        res.2 = ∑ k : Fin pls.length, (deltaEntry den d mLower lLower i (j0 + k.val)).natAbs := by
      intro j0 ms pls
      induction pls generalizing j0 ms with
      | nil => intro _ _ _ _; simp [procLowerOff]
      | cons pl pls ih =>
        intro hj0 hms_ge hms hpls
        cases ms with
        | nil => simp at hms_ge
        | cons m ms =>
          have hm0 : m = symMatEntry mLower i j0 := by simpa using hms 0 (by simp)
          have hpl0 : pl = lLower.getD j0 [] ∧ pl.length ≤ d := by simpa using hpls 0 (by simp)
          have hrec := ih (j0 + 1) ms (by simp at hj0; omega) (by simp at hms_ge; omega)
            (fun k hk => by
              have := hms (k + 1) (by simp; omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
            (fun k hk => by
              have := hpls (k + 1) (by simp; omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
          have hdot : ((dotAcc 0 0 lRow pl).1 : Int) - (dotAcc 0 0 lRow pl).2 =
              ∑ k : Fin d, lMatEntry lLower i k.val * lMatEntry lLower j0 k.val := by
            rw [dotAcc_spec, sub_self, zero_add,
              list_zipWith_mul_eq_sum lRow pl d (by omega) hpl0.2]
            refine Finset.sum_congr rfl fun k _ => by simp [lMatEntry, hlEq, hpl0.1]
          have hdel : ((deltaPair den m (dotAcc 0 0 lRow pl).1 (dotAcc 0 0 lRow pl).2).1 : Int) -
              (deltaPair den m (dotAcc 0 0 lRow pl).1 (dotAcc 0 0 lRow pl).2).2 =
              deltaEntry den d mLower lLower i j0 := by
            rw [deltaPair_spec, hdot, hm0]; rfl
          have habs : absDiffNat (deltaPair den m (dotAcc 0 0 lRow pl).1 (dotAcc 0 0 lRow pl).2).1
              (deltaPair den m (dotAcc 0 0 lRow pl).1 (dotAcc 0 0 lRow pl).2).2 =
              (deltaEntry den d mLower lLower i j0).natAbs := by
            have hc := absDiffNat_spec (deltaPair den m (dotAcc 0 0 lRow pl).1 (dotAcc 0 0 lRow pl).2).1
              (deltaPair den m (dotAcc 0 0 lRow pl).1 (dotAcc 0 0 lRow pl).2).2
            rw [hdel] at hc
            exact_mod_cast hc
          simp only [procLowerOff, habs]
          refine ⟨by simp [hrec.1], ?_, ?_⟩
          · intro k hk
            cases k with
            | zero => simp
            | succ k =>
              simp only [List.getD_cons_succ]
              have := hrec.2.1 k (by simp at hk; omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
          · rw [hrec.2.2]
            simp only [List.length_cons]
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, add_zero, Fin.val_succ]
            congr 1
            refine Finset.sum_congr rfl fun k _ => by congr 2; omega
    have h0 := hgen 0 mRow prevLs (by omega) (by omega)
      (fun k hk => by
        have hki : k ≤ i := by omega
        simp [symMatEntry, hki, hmEq])
      (fun k hk => by simpa using hprev k (by omega))
    subst hplen
    simpa using h0
  have hloop : ∀ (mRest lRest : List (List Int)) (prevLs : List (List Int))
      (offs : List Nat) (diags : List (Nat × Nat)),
      prevLs.length + mRest.length = d → mRest.length = lRest.length →
      offs.length = prevLs.length → diags.length = prevLs.length →
      (∀ k < mRest.length, mRest.getD k [] = mLower.getD (prevLs.length + k) [] ∧
        lRest.getD k [] = lLower.getD (prevLs.length + k) []) →
      (∀ j < prevLs.length, prevLs.getD j [] = lLower.getD j [] ∧
        (mLower.getD j []).length = j + 1 ∧ (lLower.getD j []).length = j + 1) →
      (∀ (j : Nat) (hj : j < prevLs.length), offs.getD j 0 =
        ∑ k ∈ (Finset.univ : Finset (Fin prevLs.length)).erase ⟨j, hj⟩,
          (deltaEntry den d mLower lLower j k.val).natAbs) →
      (∀ j < prevLs.length, ((diags.getD j (0, 0)).1 : Int) - (diags.getD j (0, 0)).2 =
        deltaEntry den d mLower lLower j j) →
      checkRowsLoop den prevLs offs diags mRest lRest = true →
      (∀ i < d, (mLower.getD i []).length = i + 1 ∧ (lLower.getD i []).length = i + 1) ∧
      (∀ i : Fin d,
        ((∑ j ∈ Finset.univ.erase i, (deltaEntry den d mLower lLower i.val j.val).natAbs : Nat) : Int) ≤
          deltaEntry den d mLower lLower i.val i.val) := by
    intro mRest
    induction mRest with
    | nil =>
      intro lRest prevLs offs diags ht hml hoff hdiag _ hprev hoffs hdiags hchk
      cases lRest with
      | cons _ _ => simp at hml
      | nil =>
        have htd : prevLs.length = d := by simpa using ht
        refine ⟨fun i hi => by
          have := hprev i (by omega); exact ⟨this.2.1, this.2.2⟩, fun i => ?_⟩
        simp only [checkRowsLoop, List.all_eq_true, decide_eq_true_eq] at hchk
        have hmem : (diags.getD i.val (0, 0), offs.getD i.val 0) ∈ diags.zip offs := by
          have hi1 : i.val < diags.length := by omega
          have hi2 : i.val < offs.length := by omega
          have hget : (diags.zip offs)[i.val]'(by simp [hi1, hi2]) = (diags[i.val], offs[i.val]) :=
            List.getElem_zip
          have hm := List.getElem_mem (l := diags.zip offs) (n := i.val) (by simp [hi1, hi2])
          rw [hget] at hm
          rw [list_getD_eq_getElem _ _ hi1, list_getD_eq_getElem _ _ hi2]
          exact hm
        have hineq := hchk _ hmem
        dsimp only at hineq
        have hd_eq := hdiags i.val (by omega)
        have ho_eq := hoffs i.val (by omega)
        have hsum_eq : ∑ k ∈ (Finset.univ : Finset (Fin prevLs.length)).erase ⟨i.val, by omega⟩,
            (deltaEntry den d mLower lLower i.val k.val).natAbs =
            ∑ j ∈ Finset.univ.erase i, (deltaEntry den d mLower lLower i.val j.val).natAbs := by
          have hcast : ∀ n : Nat, (hn : n = d) →
              ∑ k ∈ (Finset.univ : Finset (Fin n)).erase ⟨i.val, by omega⟩,
                (deltaEntry den d mLower lLower i.val k.val).natAbs =
              ∑ j ∈ Finset.univ.erase i, (deltaEntry den d mLower lLower i.val j.val).natAbs := by
            intro n hn; subst hn; rfl
          exact hcast _ htd
        rw [hsum_eq] at ho_eq
        omega
    | cons mRow mRest ih =>
      intro lRest prevLs offs diags ht hml hoff hdiag hrest hprev hoffs hdiags hchk
      cases lRest with
      | nil => simp at hml
      | cons lRow lRest =>
        let t := prevLs.length
        have htd : t < d := by simp at ht; omega
        simp only [checkRowsLoop] at hchk
        split_ifs at hchk with hbad
        have hmlen : mRow.length = t + 1 := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hbad
          exact hbad.1
        have hllen : lRow.length = t + 1 := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hbad
          exact hbad.2
        have hmEq : mRow = mLower.getD t [] := by simpa [t] using (hrest 0 (by simp)).1
        have hlEq : lRow = lLower.getD t [] := by simpa [t] using (hrest 0 (by simp)).2
        have hpr := hproc t mRow lRow prevLs htd rfl hmlen hllen hmEq hlEq
          (fun j hj => ⟨(hprev j hj).1, by rw [(hprev j hj).1, (hprev j hj).2.2]; omega⟩)
        -- Diagonal entry check
        have hmDiag : mRow.getLastD 0 = symMatEntry mLower t t := by
          rw [getLastD_eq_getD_pred mRow t hmlen, hmEq]; simp [symMatEntry]
        have hdotDiag : ((dotAcc 0 0 lRow lRow).1 : Int) - (dotAcc 0 0 lRow lRow).2 =
            ∑ k : Fin d, lMatEntry lLower t k.val * lMatEntry lLower t k.val := by
          rw [dotAcc_spec, sub_self, zero_add,
            list_zipWith_mul_eq_sum lRow lRow d (by omega) (by omega)]
          refine Finset.sum_congr rfl fun k _ => by simp [lMatEntry, hlEq]
        have hdiag_t : ((deltaPair den (mRow.getLastD 0)
            (dotAcc 0 0 lRow lRow).1 (dotAcc 0 0 lRow lRow).2).1 : Int) -
            (deltaPair den (mRow.getLastD 0)
              (dotAcc 0 0 lRow lRow).1 (dotAcc 0 0 lRow lRow).2).2 =
            deltaEntry den d mLower lLower t t := by
          rw [deltaPair_spec, hdotDiag, hmDiag]; rfl
        -- Recurse to step t + 1
        have hlen_p : (prevLs ++ [lRow]).length = t + 1 := by simp [t]
        refine ih lRest (prevLs ++ [lRow])
          (List.zipWith (· + ·) offs (procLowerOff den lRow mRow prevLs).1 ++
            [(procLowerOff den lRow mRow prevLs).2])
          (diags ++ [deltaPair den (mRow.getLastD 0) (dotAcc 0 0 lRow lRow).1 (dotAcc 0 0 lRow lRow).2])
          (by simp [hlen_p, t] at ht ⊢; omega)
          (by simp at hml; exact hml)
          (by simp [hlen_p, hoff, hpr.1, t])
          (by simp [hlen_p, hdiag, t])
          (fun k hk => by
            have := hrest (k + 1) (by simp; omega)
            simpa [hlen_p, t, Nat.add_assoc, Nat.add_comm 1 k] using this)
          (fun j hj => by
            rw [hlen_p] at hj
            by_cases hjt : j < t
            · have hg : (prevLs ++ [lRow]).getD j [] = prevLs.getD j [] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjt]
              rw [hg]; exact hprev j hjt
            · have heq : j = t := by omega
              subst heq
              have hg : (prevLs ++ [lRow]).getD t [] = lRow := by
                simp [List.getD_eq_getElem?_getD, t]
              rw [hg, hlEq, ← hmEq, ← hlEq]
              exact ⟨rfl, hmlen, hllen⟩)
          (fun j hj => by
            rw [hlen_p] at hj
            let off' := List.zipWith (· + ·) offs (procLowerOff den lRow mRow prevLs).1
            have hoff'_len : off'.length = t := by simp [off', hoff, hpr.1, t]
            by_cases hjt : j < t
            · have hg1 : (off' ++ [(procLowerOff den lRow mRow prevLs).2]).getD j 0 =
                  off'.getD j 0 := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < off'.length)]
              have hg2 : off'.getD j 0 =
                  offs.getD j 0 + (procLowerOff den lRow mRow prevLs).1.getD j 0 := by
                have h1 : j < offs.length := by omega
                have h2 : j < (procLowerOff den lRow mRow prevLs).1.length := by omega
                rw [list_getD_eq_getElem off' 0 (by omega), list_getD_eq_getElem offs 0 h1,
                  list_getD_eq_getElem _ 0 h2]
                simp [off']
              rw [hg1, hg2, hoffs j hjt, hpr.2.1 j hjt, deltaEntry_symm den d mLower lLower t j]
              -- Split Fin (prevLs ++ [lRow]).length erase j into Fin t erase j plus last element t
              have hcast : ∀ n : Nat, (hn : n = t + 1) →
                  (∑ k ∈ (Finset.univ : Finset (Fin n)).erase ⟨j, by omega⟩,
                    (deltaEntry den d mLower lLower j k.val).natAbs) =
                  (∑ k ∈ (Finset.univ : Finset (Fin t)).erase ⟨j, hjt⟩,
                    (deltaEntry den d mLower lLower j k.val).natAbs) +
                  (deltaEntry den d mLower lLower j t).natAbs := by
                intro n hn; subst hn
                rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨by
                  intro h; have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ (Fin.last t)⟩)]
                congr 1
                symm
                refine Finset.sum_nbij (fun k : Fin t => k.castSucc) ?_ ?_ ?_ ?_
                · intro k hk
                  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
                  refine ⟨fun h => ?_, fun h => hk (Fin.ext (by simpa using congrArg Fin.val h))⟩
                  have := congrArg Fin.val h; simp at this; omega
                · intro a _ b _ h; exact Fin.castSucc_injective t h
                · intro k hk
                  simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk
                  have hlt : k.val < t := by
                    have := k.isLt
                    have hne : k.val ≠ t := fun h => hk.1 (Fin.ext h)
                    omega
                  refine ⟨⟨k.val, hlt⟩, ?_, Fin.ext rfl⟩
                  simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
                  intro h; exact hk.2 (Fin.ext (by simpa using congrArg Fin.val h))
                · intro k _; rfl
              exact (hcast _ hlen_p).symm
            · have heq : j = t := by omega
              subst heq
              have hg1 : (off' ++ [(procLowerOff den lRow mRow prevLs).2]).getD t 0 =
                  (procLowerOff den lRow mRow prevLs).2 := by
                simp [List.getD_eq_getElem?_getD, hoff'_len]
              rw [hg1, hpr.2.2]
              have hcast : ∀ n : Nat, (hn : n = t + 1) →
                  (∑ k ∈ (Finset.univ : Finset (Fin n)).erase ⟨t, by omega⟩,
                    (deltaEntry den d mLower lLower t k.val).natAbs) =
                  ∑ k : Fin t, (deltaEntry den d mLower lLower t k.val).natAbs := by
                intro n hn; subst hn
                symm
                refine Finset.sum_nbij (fun k : Fin t => k.castSucc) ?_ ?_ ?_ ?_
                · intro k _
                  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                  intro h; have := congrArg Fin.val h; simp at this; omega
                · intro a _ b _ h; exact Fin.castSucc_injective t h
                · intro k hk
                  simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk
                  have hlt : k.val < t := by
                    have := k.isLt
                    have hne : k.val ≠ t := fun h => hk (Fin.ext h)
                    omega
                  exact ⟨⟨k.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
                · intro k _; rfl
              exact (hcast _ hlen_p).symm)
          (fun j hj => by
            rw [hlen_p] at hj
            let dp := deltaPair den (mRow.getLastD 0) (dotAcc 0 0 lRow lRow).1 (dotAcc 0 0 lRow lRow).2
            by_cases hjt : j < t
            · have hg : (diags ++ [dp]).getD j (0, 0) = diags.getD j (0, 0) := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < diags.length)]
              rw [hg]; exact hdiags j hjt
            · have heq : j = t := by omega
              subst heq
              have hg : (diags ++ [dp]).getD t (0, 0) = dp := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by omega : diags.length ≤ t),
                  show t - diags.length = 0 by omega]
                rfl
              rw [hg]; exact hdiag_t)
          hchk
  exact hloop mLower lLower [] [] [] (by simp [d]) hlen rfl rfl
    (fun k _ => by simp) (fun j hj => by simp at hj) (fun j hj => by simp at hj)
    (fun j hj => by simp at hj) hok

/-- Helper: `conePoly` evaluation of a scaled entry matches `expandDiag` / `expandComp`. -/
private lemma polyEval_coneMap {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1)
    (ξ : Fin 3 → ℂ) (c : ConeId) (u v : Fin (coneDim c))
    (m1 m2 : Nat) (hm1 : monBounded 3 m1 = true) (hm2 : monBounded 3 m2 = true)
    (a b : Fin 3) (coeff : Int) :
    polyEval (edges6 E) ξ
      ((conePoly c u.val v.val).map fun (em, cm) =>
        (((monConj m1 + m2) + em) * 9 + (a.val * 3 + b.val), coeff * cm)) =
      (coeff : ℂ) * star (monEval (edges6 E) m1 * ξ a) * coneMat E c u v *
        (monEval (edges6 E) m2 * ξ b) := by
  have hc_bnd : ∀ p ∈ conePoly c u.val v.val, monBounded 2 p.1 = true := by
    have hall := conePoly_bounded
    simp only [List.all_eq_true] at hall
    have hmem_c : c ∈ [ConeId.one, .E, .threeSubE, .E3E, .L2E, .L2_3E, .t2, .d2, .d3,
        .v0_5, .c22_5, .r0_ub_5, .r1_r0, .g_rem] := by cases c <;> simp
    have h1 := hall c hmem_c u.val (List.mem_range.mpr u.isLt) v.val (List.mem_range.mpr v.isLt)
    exact h1
  have hmb_bnd : monBounded 6 (monConj m1 + m2) = true :=
    monBounded_add (monBounded_conj hm1) hm2 (by decide)
  have hmap : ∀ l : List (Nat × Int), (∀ p ∈ l, monBounded 2 p.1 = true) →
      polyEval (edges6 E) ξ
        (l.map fun (em, cm) => (((monConj m1 + m2) + em) * 9 + (a.val * 3 + b.val), coeff * cm)) =
      (coeff : ℂ) * star (monEval (edges6 E) m1 * ξ a) * monPolyEval (edges6 E) l *
        (monEval (edges6 E) m2 * ξ b) := by
    intro l
    induction l with
    | nil => intro _; simp [polyEval, monPolyEval]
    | cons p ps ih =>
      intro hpl
      have hp2 : monBounded 2 p.1 = true := hpl p List.mem_cons_self
      have hps := ih (fun q hq => hpl q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, polyEval_cons, monPolyEval, List.sum_cons] at hps ⊢
      rw [← Nat.add_assoc, keyEval_mk, monEval_add (edges6 E) hmb_bnd hp2 (by decide),
        monEval_add (edges6 E) (monBounded_conj hm1) hm2 (by decide),
        monEval_conj (edges6 E) hm1, hps]
      simp only [star_mul']
      push_cast; ring
  rw [hmap _ hc_bnd, conePoly_eval_eq hH hd c u v]

/-- Soundness of a single diagonal term `t : DiagTerm`. -/
theorem checkDiag_sound {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1)
    (ξ : Fin 3 → ℂ) (coneAllowed : ConeId → Bool) (t : DiagTerm)
    (hok : checkDiag coneAllowed t = true)
    (hC : (coneMat E t.cone).PosSemidef) :
    0 ≤ (polyEval (edges6 E) ξ (expandDiag t)).re := by
  simp only [checkDiag, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨_, hu⟩, hm⟩, ha⟩, hcoeff⟩ := hok
  let uF : Fin (coneDim t.cone) := ⟨t.u, hu⟩
  let aF : Fin 3 := ⟨t.a, ha⟩
  have heval : polyEval (edges6 E) ξ (expandDiag t) =
      (t.coeff : ℂ) * star (monEval (edges6 E) t.mon * ξ aF) * coneMat E t.cone uF uF *
        (monEval (edges6 E) t.mon * ξ aF) := by
    simpa [expandDiag, uF, aF] using
      polyEval_coneMap hH hd ξ t.cone uF uF t.mon t.mon hm hm aF aF t.coeff
  rw [heval]
  let w : ℂ := monEval (edges6 E) t.mon * ξ aF
  have hq : star w * coneMat E t.cone uF uF * w =
      star (Pi.single uF w) ⬝ᵥ (coneMat E t.cone *ᵥ Pi.single uF w) := by
    symm
    rw [dotProduct, Finset.sum_eq_single uF]
    · simp [mulVec, dotProduct, Pi.single_apply, mul_assoc]
    · intro x _ hx; simp [hx]
    · simp
  have hnn_q : 0 ≤ (star w * coneMat E t.cone uF uF * w).re := by
    rw [hq]; exact (Complex.nonneg_iff.mp (hC.dotProduct_mulVec_nonneg (Pi.single uF w))).1
  have hmul : (t.coeff : ℂ) * star w * coneMat E t.cone uF uF * w =
      ((t.coeff : ℝ) : ℂ) * (star w * coneMat E t.cone uF uF * w) := by
    push_cast; ring
  rw [hmul, re_ofReal_mul]
  exact mul_nonneg (by exact_mod_cast hcoeff) hnn_q

set_option maxHeartbeats 400000 in
/-- Soundness of a single connected component `c : CompData` via `Q² M = D (L Lᵀ) + Δ`. -/
theorem checkCompDD_sound {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1)
    (ξ : Fin 3 → ℂ) (coneAllowed : ConeId → Bool) (c : CompData)
    (hok : checkCompDD coneAllowed c = true)
    (hC : (coneMat E c.cone).PosSemidef) :
    0 ≤ (polyEval (edges6 E) ξ (expandComp c)).re := by
  simp only [checkCompDD, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨_, hmult_pos⟩, hden_pos⟩, hbm⟩, hml⟩, hbas⟩, hrows⟩ := hok
  have ⟨hrow_lens, hDD⟩ := checkRowsLoop_sound c.den c.mLower c.lLower hml hrows
  let d : Nat := c.mLower.length
  have hbas_len : c.basis.length = d := hbm
  -- Extract basis tuples `(u i, m i, a i)` for `i : Fin d`
  have hbas_i : ∀ i : Fin d,
      let b := c.basis[i.val]'(by omega)
      b.1 < coneDim c.cone ∧ monBounded 3 b.2.1 = true ∧ b.2.2 < 3 := by
    intro i
    have hm := List.getElem_mem (l := c.basis) (n := i.val) (by omega)
    have hb := hbas _ hm
    exact ⟨hb.1.1, hb.1.2, hb.2⟩
  let uVec : Fin d → Fin (coneDim c.cone) := fun i => ⟨(c.basis[i.val]'(by omega)).1, (hbas_i i).1⟩
  let mVec : Fin d → Nat := fun i => (c.basis[i.val]'(by omega)).2.1
  let aVec : Fin d → Fin 3 := fun i => ⟨(c.basis[i.val]'(by omega)).2.2, (hbas_i i).2.2⟩
  let vVec : Fin d → ℂ := fun i => monEval (edges6 E) (mVec i) * ξ (aVec i)
  -- Step 1: Prove `polyEval (expandComp c) = mult * ∑ i j, M_{ij} * star(v_i) * C_{u_i, u_j} * v_j`
  let termIJ (i j : Fin d) : ℂ :=
    (symMatEntry c.mLower i.val j.val : ℂ) * star (vVec i) * coneMat E c.cone (uVec i) (uVec j) * vVec j
  have hexp_lower : ∀ (i : Fin d) (j0 : Nat) (bs : List (Nat × Nat × Nat)) (ms : List Int)
      (hj : j0 + bs.length = i.val), bs.length ≤ ms.length →
      (∀ k < bs.length, bs.getD k (0, 0, 0) = c.basis.getD (j0 + k) (0, 0, 0)) →
      (∀ k < bs.length, ms.getD k 0 = symMatEntry c.mLower i.val (j0 + k)) →
      polyEval (edges6 E) ξ
        (expandCompLower c.cone c.mult (uVec i).val (mVec i) (aVec i).val (monConj (mVec i)) bs ms) =
        (c.mult : ℂ) * ∑ k : Fin bs.length,
          (termIJ i ⟨j0 + k.val, by omega⟩ + termIJ ⟨j0 + k.val, by omega⟩ i) := by
    intro i j0 bs ms
    induction bs generalizing j0 ms with
    | nil => intro _ _ _ _; simp [expandCompLower, polyEval]
    | cons b bs ih =>
      intro hj0 hle hbs hms
      cases ms with
      | nil => simp at hle
      | cons mij ms =>
        have hb0 : b = c.basis[j0]'(by omega) := by
          have h := hbs 0 (by simp)
          rw [List.getD_cons_zero, add_zero,
            list_getD_eq_getElem _ _ (by omega : j0 < c.basis.length)] at h
          exact h
        have hm0 : mij = symMatEntry c.mLower i.val j0 := by simpa using hms 0 (by simp)
        have hrec := ih (j0 + 1) ms (by simp at hj0; omega) (by simp at hle; omega)
          (fun k hk => by
            have := hbs (k + 1) (by simp; omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
          (fun k hk => by
            have := hms (k + 1) (by simp; omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
        let jF : Fin d := ⟨j0, by omega⟩
        have hb_u : b.1 = (uVec jF).val := by simp [uVec, jF, hb0]
        have hb_m : b.2.1 = mVec jF := by simp [mVec, jF, hb0]
        have hb_a : b.2.2 = (aVec jF).val := by simp [aVec, jF, hb0]
        have hsym_ij : symMatEntry c.mLower j0 i.val = mij := by
          rw [hm0]; unfold symMatEntry
          have hlt : j0 < i.val := by simp at hj0; omega
          have h1 : j0 ≤ i.val := hlt.le
          have h2 : ¬ i.val ≤ j0 := by omega
          simp [h1, h2]
        have hj0' : j0 + bs.length + 1 = i.val := by simp at hj0; omega
        simp only [expandCompLower]
        split_ifs with hzero
        · have hz : mij = 0 := by simpa using hzero
          rw [hrec]
          simp only [List.length_cons]
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, add_zero, Fin.val_succ]
          have h0_t : termIJ i jF + termIJ jF i = 0 := by
            simp [termIJ, jF, ← hm0, hsym_ij, hz]
          rw [show (⟨j0, _⟩ : Fin d) = jF from rfl, h0_t, zero_add]
          congr 1; refine Finset.sum_congr rfl fun k _ => ?_
          have hk : (⟨j0 + 1 + k.val, by omega⟩ : Fin d) = ⟨j0 + (k.val + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hk]
        · rw [polyEval_append, polyEval_append, hrec]
          simp only [List.length_cons]
          rw [Fin.sum_univ_succ]
          have ht1 : polyEval (edges6 E) ξ
              ((conePoly c.cone (uVec i).val b.1).map fun (em, cm) =>
                ((monConj (mVec i) + b.2.1 + em) * 9 + ((aVec i).val * 3 + b.2.2),
                  (c.mult : Int) * mij * cm)) =
              (c.mult : ℂ) * termIJ i jF := by
            rw [hb_u, hb_m, hb_a]
            have h1 := polyEval_coneMap hH hd ξ c.cone (uVec i) (uVec jF) (mVec i) (mVec jF)
              (hbas_i i).2.1 (hbas_i jF).2.1 (aVec i) (aVec jF) ((c.mult : Int) * mij)
            rw [h1]
            simp only [termIJ, vVec, jF, ← hm0]
            push_cast; ring
          have ht2 : polyEval (edges6 E) ξ
              ((conePoly c.cone b.1 (uVec i).val).map fun (em, cm) =>
                ((monConj b.2.1 + mVec i + em) * 9 + (b.2.2 * 3 + (aVec i).val),
                  (c.mult : Int) * mij * cm)) =
              (c.mult : ℂ) * termIJ jF i := by
            rw [hb_u, hb_m, hb_a]
            have h2 := polyEval_coneMap hH hd ξ c.cone (uVec jF) (uVec i) (mVec jF) (mVec i)
              (hbas_i jF).2.1 (hbas_i i).2.1 (aVec jF) (aVec i) ((c.mult : Int) * mij)
            rw [h2]
            simp only [termIJ, vVec, jF, hsym_ij]
            push_cast; ring
          rw [ht1, ht2]
          simp only [Fin.val_zero, add_zero, Fin.val_succ, mul_add]
          rw [show (⟨j0, _⟩ : Fin d) = jF from rfl]
          have htail : (c.mult : ℂ) * ∑ k : Fin bs.length,
              (termIJ i ⟨j0 + 1 + k.val, by omega⟩ + termIJ ⟨j0 + 1 + k.val, by omega⟩ i) =
              (c.mult : ℂ) * ∑ k : Fin bs.length,
                (termIJ i ⟨j0 + (k.val + 1), by omega⟩ + termIJ ⟨j0 + (k.val + 1), by omega⟩ i) := by
            congr 1; refine Finset.sum_congr rfl fun k _ => ?_
            have hk : (⟨j0 + 1 + k.val, by omega⟩ : Fin d) = ⟨j0 + (k.val + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hk]
          rw [htail]
  have hexp_loop : ∀ (prevBas basRest : List (Nat × Nat × Nat)) (mRest : List (List Int))
      (ht : prevBas.length + basRest.length = d), basRest.length = mRest.length →
      (∀ k < prevBas.length, prevBas.getD k (0, 0, 0) = c.basis.getD k (0, 0, 0)) →
      (∀ k < basRest.length, basRest.getD k (0, 0, 0) = c.basis.getD (prevBas.length + k) (0, 0, 0) ∧
        mRest.getD k [] = c.mLower.getD (prevBas.length + k) []) →
      polyEval (edges6 E) ξ (expandCompLoop c.cone c.mult prevBas basRest mRest) =
        (c.mult : ℂ) * ∑ i : Fin basRest.length,
          ((∑ j : Fin (prevBas.length + i.val),
              (termIJ ⟨prevBas.length + i.val, by omega⟩ ⟨j.val, by omega⟩ +
               termIJ ⟨j.val, by omega⟩ ⟨prevBas.length + i.val, by omega⟩)) +
           termIJ ⟨prevBas.length + i.val, by omega⟩ ⟨prevBas.length + i.val, by omega⟩) := by
    intro prevBas basRest
    induction basRest generalizing prevBas with
    | nil =>
      intro mRest _ hm _ _
      cases mRest with
      | nil => simp [expandCompLoop, polyEval]
      | cons _ _ => simp at hm
    | cons b basRest ih =>
      intro mRest ht hm hprev hrest
      cases mRest with
      | nil => simp at hm
      | cons mRow mRest =>
        let t := prevBas.length
        have htd : t < d := by simp at ht; omega
        have ht' : t + basRest.length + 1 = d := by simp at ht; omega
        let iF : Fin d := ⟨t, htd⟩
        have hb0 : b = c.basis[t]'(by omega) := by
          have h := (hrest 0 (by simp)).1
          rw [List.getD_cons_zero, add_zero,
            list_getD_eq_getElem _ _ (by omega : t < c.basis.length)] at h
          exact h
        have hm0 : mRow = c.mLower.getD t [] := by simpa [t] using (hrest 0 (by simp)).2
        have hmlen : mRow.length = t + 1 := by rw [hm0]; exact (hrow_lens t htd).1
        have hbu : b.1 = (uVec iF).val := by simp [uVec, iF, hb0]
        have hbm_e : b.2.1 = mVec iF := by simp [mVec, iF, hb0]
        have hba : b.2.2 = (aVec iF).val := by simp [aVec, iF, hb0]
        simp only [expandCompLoop, polyEval_append]
        have hoff : polyEval (edges6 E) ξ
            (expandCompLower c.cone c.mult b.1 b.2.1 b.2.2 (monConj b.2.1) prevBas mRow) =
            (c.mult : ℂ) * ∑ j : Fin t, (termIJ iF ⟨j.val, by omega⟩ + termIJ ⟨j.val, by omega⟩ iF) := by
          rw [hbu, hbm_e, hba, hexp_lower iF 0 prevBas mRow (by simp [iF, t]) (by omega)
            (fun k hk => by simpa using hprev k hk)
            (fun k hk => by
              have hle : k ≤ t := by omega
              simp [symMatEntry, iF, hle, hm0])]
          congr 1; refine Finset.sum_congr rfl fun j _ => by simp
        have hdiag_t : polyEval (edges6 E) ξ
            (if mRow.getLastD 0 == 0 then []
             else (conePoly c.cone b.1 b.1).map fun (em, cm) =>
               ((monConj b.2.1 + b.2.1 + em) * 9 + (b.2.2 * 3 + b.2.2),
                 (c.mult : Int) * mRow.getLastD 0 * cm)) =
            (c.mult : ℂ) * termIJ iF iF := by
          have hlast : mRow.getLastD 0 = symMatEntry c.mLower t t := by
            rw [getLastD_eq_getD_pred mRow t hmlen, hm0]; simp [symMatEntry]
          split_ifs with hz
          · have hz0 : mRow.getLastD 0 = 0 := by simpa using hz
            simp only [polyEval, List.map_nil, List.sum_nil, termIJ, iF]
            rw [← hlast, hz0]
            simp
          · rw [hbu, hbm_e, hba]
            have h1 := polyEval_coneMap hH hd ξ c.cone (uVec iF) (uVec iF) (mVec iF) (mVec iF)
              (hbas_i iF).2.1 (hbas_i iF).2.1 (aVec iF) (aVec iF) ((c.mult : Int) * mRow.getLastD 0)
            rw [h1]
            simp only [termIJ, vVec, iF, ← hlast]
            push_cast; ring
        have hrec := ih (prevBas ++ [b]) mRest
          (by simp at ht ⊢; omega) (by simp at hm; exact hm)
          (fun k hk => by
            simp only [List.length_append, List.length_singleton] at hk
            by_cases hkt : k < t
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hkt,
                ← List.getD_eq_getElem?_getD]
              exact hprev k hkt
            · have heq : k = t := by omega
              subst heq
              have h1 : (prevBas ++ [b]).getD t (0, 0, 0) = b := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl t)]
                simp [t]
              rw [h1, hb0, list_getD_eq_getElem _ _ (by omega : t < c.basis.length)])
          (fun k hk => by
            have := hrest (k + 1) (by simp; omega)
            simpa [List.length_append, List.length_singleton, t, Nat.add_assoc, Nat.add_comm 1 k]
              using this)
        rw [hoff, hdiag_t, hrec]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ, mul_add]
        have hlen_pb : (prevBas ++ [b]).length = t + 1 := by simp [t]
        have htail : ∑ x : Fin basRest.length,
            ((∑ j : Fin ((prevBas ++ [b]).length + x.val),
                (termIJ ⟨(prevBas ++ [b]).length + x.val, by omega⟩ ⟨j.val, by omega⟩ +
                 termIJ ⟨j.val, by omega⟩ ⟨(prevBas ++ [b]).length + x.val, by omega⟩)) +
             termIJ ⟨(prevBas ++ [b]).length + x.val, by omega⟩
               ⟨(prevBas ++ [b]).length + x.val, by omega⟩) =
            ∑ x : Fin basRest.length,
              ((∑ j : Fin (t + (x.val + 1)),
                  (termIJ ⟨t + (x.val + 1), by omega⟩ ⟨j.val, by omega⟩ +
                   termIJ ⟨j.val, by omega⟩ ⟨t + (x.val + 1), by omega⟩)) +
               termIJ ⟨t + (x.val + 1), by omega⟩ ⟨t + (x.val + 1), by omega⟩) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have heq_n : (prevBas ++ [b]).length + x.val = t + (x.val + 1) := by omega
          have hfx : (⟨(prevBas ++ [b]).length + x.val, by omega⟩ : Fin d) =
              ⟨t + (x.val + 1), by omega⟩ := Fin.ext heq_n
          congr 1
          · refine Fintype.sum_equiv (finCongr heq_n) _ _ fun j => ?_
            have hfj : (⟨j.val, by omega⟩ : Fin d) =
                ⟨(finCongr heq_n j).val, by omega⟩ := Fin.ext rfl
            rw [hfx, hfj]
          · rw [hfx]
        rw [htail]
        dsimp only [iF, t]
        ac_rfl
  have hfull_eq : polyEval (edges6 E) ξ (expandComp c) =
      (c.mult : ℂ) * ∑ i : Fin d, ∑ j : Fin d, termIJ i j := by
    unfold expandComp
    rw [hexp_loop [] c.basis c.mLower (by simp [hbas_len]) (by simp [hbas_len, d])
      (fun k hk => by simp at hk) (fun k _ => by simp)]
    congr 1
    -- Triangular sum identity: ∑_{i < d} (∑_{j < i} (f i j + f j i) + f i i) = ∑_{i < d} ∑_{j < d} f i j
    have htri : ∀ (n : Nat) (f : Fin n → Fin n → ℂ),
        ∑ i : Fin n, ((∑ j : Fin i.val, (f i ⟨j.val, by omega⟩ + f ⟨j.val, by omega⟩ i)) + f i i) =
          ∑ i : Fin n, ∑ j : Fin n, f i j := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hstep : ∀ i : Fin n,
            ∑ j : Fin (n + 1), f i.castSucc j =
              (∑ j : Fin n, f i.castSucc j.castSucc) + f i.castSucc (Fin.last n) :=
          fun i => Fin.sum_univ_castSucc _
        have hih := ih (fun a b => f a.castSucc b.castSucc)
        simp only [Fin.val_castSucc, Fin.val_last] at *
        have hlast_sum : ∑ j : Fin n, (f (Fin.last n) ⟨j.val, by omega⟩ +
            f ⟨j.val, by omega⟩ (Fin.last n)) =
            (∑ j : Fin n, f (Fin.last n) j.castSucc) + (∑ i : Fin n, f i.castSucc (Fin.last n)) := by
          rw [Finset.sum_add_distrib]
          rfl
        have hhead_sum : ∑ i : Fin n,
            ((∑ j : Fin i.val, (f i.castSucc ⟨j.val, by omega⟩ + f ⟨j.val, by omega⟩ i.castSucc)) +
              f i.castSucc i.castSucc) =
            ∑ i : Fin n, ∑ j : Fin n, f i.castSucc j.castSucc := by
          simpa using hih
        rw [hhead_sum, hlast_sum]
        conv_rhs => simp only [hstep, Finset.sum_add_distrib]
        rw [Fin.sum_univ_castSucc (f (Fin.last n))]
        ring
    have hfin : ∑ i : Fin c.basis.length,
        ((∑ j : Fin (([] : List (Nat × Nat × Nat)).length + i.val),
            (termIJ ⟨([] : List (Nat × Nat × Nat)).length + i.val, by simp; omega⟩ ⟨j.val, by simp; omega⟩ +
             termIJ ⟨j.val, by simp; omega⟩ ⟨([] : List (Nat × Nat × Nat)).length + i.val, by simp; omega⟩)) +
         termIJ ⟨([] : List (Nat × Nat × Nat)).length + i.val, by simp; omega⟩
           ⟨([] : List (Nat × Nat × Nat)).length + i.val, by simp; omega⟩) =
        ∑ i : Fin d, ((∑ j : Fin i.val, (termIJ i ⟨j.val, by omega⟩ + termIJ ⟨j.val, by omega⟩ i)) +
          termIJ i i) := by
      have hcast : ∀ n : Nat, (hn : n = d) →
          ∑ i : Fin n,
            ((∑ j : Fin (([] : List (Nat × Nat × Nat)).length + i.val),
                (termIJ ⟨([] : List (Nat × Nat × Nat)).length + i.val, by simp; omega⟩ ⟨j.val, by simp; omega⟩ +
                 termIJ ⟨j.val, by simp; omega⟩ ⟨([] : List (Nat × Nat × Nat)).length + i.val, by simp; omega⟩)) +
             termIJ ⟨([] : List (Nat × Nat × Nat)).length + i.val, by simp; omega⟩
               ⟨([] : List (Nat × Nat × Nat)).length + i.val, by simp; omega⟩) =
          ∑ i : Fin d, ((∑ j : Fin i.val, (termIJ i ⟨j.val, by omega⟩ + termIJ ⟨j.val, by omega⟩ i)) +
            termIJ i i) := by
        intro n hn; subst hn
        refine Finset.sum_congr rfl fun i _ => ?_
        have h0 : ([] : List (Nat × Nat × Nat)).length + i.val = i.val := by simp
        have hfi : (⟨([] : List (Nat × Nat × Nat)).length + i.val, by simp⟩ : Fin d) = i :=
          Fin.ext h0
        congr 1
        · refine Fintype.sum_equiv (finCongr h0) _ _ fun j => ?_
          rw [hfi]; rfl
        · rw [hfi]
      exact hcast _ hbas_len
    rw [hfin, htri d termIJ]
  -- Step 2: Multiply by `shiftQ2 > 0` and split into `den * (L Lᵀ)` part + `Δ` DD part
  rw [hfull_eq]
  have hmult_c : (c.mult : ℂ) = ((c.mult : ℝ) : ℂ) := by norm_cast
  rw [hmult_c, re_ofReal_mul]
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  let S : ℂ := ∑ i : Fin d, ∑ j : Fin d, termIJ i j
  have hsplit : (shiftQ2 : ℂ) * S =
      (c.den : ℂ) * (∑ k : Fin d,
        let wk : Fin (coneDim c.cone) → ℂ := fun u =>
          ∑ i ∈ Finset.univ.filter (fun i : Fin d => uVec i = u),
            (lMatEntry c.lLower i.val k.val : ℂ) * vVec i
        star wk ⬝ᵥ (coneMat E c.cone *ᵥ wk)) +
      (∑ i : Fin d, ∑ j : Fin d,
        (deltaEntry c.den d c.mLower c.lLower i.val j.val : ℂ) *
          star (vVec i) * coneMat E c.cone (uVec i) (uVec j) * vVec j) := by
    have hL_quad : ∀ k : Fin d,
        (let wk : Fin (coneDim c.cone) → ℂ := fun u =>
            ∑ i ∈ Finset.univ.filter (fun i : Fin d => uVec i = u),
              (lMatEntry c.lLower i.val k.val : ℂ) * vVec i
         star wk ⬝ᵥ (coneMat E c.cone *ᵥ wk)) =
        ∑ i : Fin d, ∑ j : Fin d,
          (lMatEntry c.lLower i.val k.val : ℂ) * (lMatEntry c.lLower j.val k.val : ℂ) *
            star (vVec i) * coneMat E c.cone (uVec i) (uVec j) * vVec j := by
      intro k
      have hfib : ∀ f : Fin d → ℂ,
          ∑ u : Fin (coneDim c.cone), ∑ i ∈ Finset.univ.filter (fun i : Fin d => uVec i = u), f i =
            ∑ i : Fin d, f i := fun f =>
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f
      have hexp : (let wk : Fin (coneDim c.cone) → ℂ := fun u =>
            ∑ i ∈ Finset.univ.filter (fun i : Fin d => uVec i = u),
              (lMatEntry c.lLower i.val k.val : ℂ) * vVec i
          star wk ⬝ᵥ (coneMat E c.cone *ᵥ wk)) =
          ∑ u : Fin (coneDim c.cone), ∑ i ∈ Finset.univ.filter (fun i : Fin d => uVec i = u),
            ∑ u' : Fin (coneDim c.cone), ∑ j ∈ Finset.univ.filter (fun j : Fin d => uVec j = u'),
              (lMatEntry c.lLower i.val k.val : ℂ) * star (vVec i) *
                (coneMat E c.cone u u' * ((lMatEntry c.lLower j.val k.val : ℂ) * vVec j)) := by
        simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_intCast]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hexp]
      calc
        ∑ u : Fin (coneDim c.cone), ∑ i ∈ Finset.univ.filter (fun i : Fin d => uVec i = u),
            ∑ u' : Fin (coneDim c.cone), ∑ j ∈ Finset.univ.filter (fun j : Fin d => uVec j = u'),
              (lMatEntry c.lLower i.val k.val : ℂ) * star (vVec i) *
                (coneMat E c.cone u u' * ((lMatEntry c.lLower j.val k.val : ℂ) * vVec j))
            = ∑ u : Fin (coneDim c.cone), ∑ i ∈ Finset.univ.filter (fun i : Fin d => uVec i = u),
                ∑ j : Fin d,
                  (lMatEntry c.lLower i.val k.val : ℂ) * star (vVec i) *
                    (coneMat E c.cone u (uVec j) * ((lMatEntry c.lLower j.val k.val : ℂ) * vVec j)) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
              have h1 := hfib (fun j => (lMatEntry c.lLower i.val k.val : ℂ) * star (vVec i) *
                (coneMat E c.cone u (uVec j) * ((lMatEntry c.lLower j.val k.val : ℂ) * vVec j)))
              rw [← h1]
              refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun j hj => ?_
              have hju : uVec j = u' := (Finset.mem_filter.mp hj).2
              rw [hju]
        _ = ∑ u : Fin (coneDim c.cone), ∑ i ∈ Finset.univ.filter (fun i : Fin d => uVec i = u),
              ∑ j : Fin d,
                (lMatEntry c.lLower i.val k.val : ℂ) * (lMatEntry c.lLower j.val k.val : ℂ) *
                  star (vVec i) * coneMat E c.cone (uVec i) (uVec j) * vVec j := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i hi => ?_
              have hiu : uVec i = u := (Finset.mem_filter.mp hi).2
              rw [hiu]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin d, ∑ j : Fin d,
              (lMatEntry c.lLower i.val k.val : ℂ) * (lMatEntry c.lLower j.val k.val : ℂ) *
                star (vVec i) * coneMat E c.cone (uVec i) (uVec j) * vVec j :=
              hfib _
    simp_rw [hL_quad]
    have hswap : (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          (lMatEntry c.lLower i.val k.val : ℂ) * (lMatEntry c.lLower j.val k.val : ℂ) *
            star (vVec i) * coneMat E c.cone (uVec i) (uVec j) * vVec j) =
        ∑ i : Fin d, ∑ j : Fin d,
          (∑ k : Fin d, (lMatEntry c.lLower i.val k.val : ℂ) * (lMatEntry c.lLower j.val k.val : ℂ)) *
            star (vVec i) * coneMat E c.cone (uVec i) (uVec j) * vVec j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.sum_mul]
    rw [hswap]
    simp only [S, termIJ, deltaEntry, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [← Finset.mul_sum]
    ring
  have hL_nn : 0 ≤ ((c.den : ℂ) * (∑ k : Fin d,
      let wk : Fin (coneDim c.cone) → ℂ := fun u =>
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => uVec i = u),
          (lMatEntry c.lLower i.val k.val : ℂ) * vVec i
      star wk ⬝ᵥ (coneMat E c.cone *ᵥ wk))).re := by
    have hc : (c.den : ℂ) = ((c.den : ℝ) : ℂ) := by norm_cast
    rw [hc, re_ofReal_mul]
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun k _ =>
      (Complex.nonneg_iff.mp (hC.dotProduct_mulVec_nonneg _)).1
  have hDD_nn : 0 ≤ (∑ i : Fin d, ∑ j : Fin d,
      (deltaEntry c.den d c.mLower c.lLower i.val j.val : ℂ) *
        star (vVec i) * coneMat E c.cone (uVec i) (uVec j) * vVec j).re :=
    symm_dd_quadForm_nonneg hC uVec vVec
      (fun i j => deltaEntry c.den d c.mLower c.lLower i.val j.val)
      (fun i j => deltaEntry_symm c.den d c.mLower c.lLower i.val j.val) hDD
  have hQ_re : ((shiftQ2 : ℂ) * S).re = (shiftQ2 : ℝ) * S.re := by
    have hc : (shiftQ2 : ℂ) = ((shiftQ2 : ℝ) : ℂ) := by norm_cast
    rw [hc, re_ofReal_mul]
  have hQ_pos : (0 : ℝ) < (shiftQ2 : ℝ) := by norm_num [shiftQ2]
  have htot : 0 ≤ (shiftQ2 : ℝ) * S.re := by
    rw [← hQ_re, hsplit, Complex.add_re]; linarith
  nlinarith

/-- Every free `det(E)` multiplier term vanishes when `E.det = 0`. -/
theorem expandFree_zero {E : MatN 4} (hH : E.IsHermitian) (hd : ∀ i, E i i = 1)
    (hdet : E.det = 0) (ξ : Fin 3 → ℂ) (f : FreeTerm) (hf : checkFree f = true) :
    polyEval (edges6 E) ξ (expandFree f) = 0 := by
  simp only [checkFree, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨hm, ha⟩, hb⟩ := hf
  let aF : Fin 3 := ⟨f.a, ha⟩
  let bF : Fin 3 := ⟨f.b, hb⟩
  have hdet_bnd : ∀ p ∈ detEPoly, monBounded 2 p.1 = true := by
    simpa [List.all_eq_true] using detEPoly_bounded
  have hmap : ∀ l : List (Nat × Int), (∀ p ∈ l, monBounded 2 p.1 = true) →
      polyEval (edges6 E) ξ
        (l.map fun (em, cm) => ((f.mon + em) * 9 + (aF.val * 3 + bF.val), f.coeff * cm)) =
      (f.coeff : ℂ) * monEval (edges6 E) f.mon * star (ξ aF) * ξ bF * monPolyEval (edges6 E) l := by
    intro l
    induction l with
    | nil => intro _; simp [polyEval, monPolyEval]
    | cons p ps ih =>
      intro hpl
      have hp2 := hpl p List.mem_cons_self
      have hps := ih (fun q hq => hpl q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, polyEval_cons, monPolyEval, List.sum_cons] at hps ⊢
      rw [← Nat.add_assoc, keyEval_mk, monEval_add (edges6 E) hm hp2 (by decide), hps]
      push_cast; ring
  have hEq : polyEval (edges6 E) ξ (expandFree f) =
      (f.coeff : ℂ) * monEval (edges6 E) f.mon * star (ξ aF) * ξ bF * monPolyEval (edges6 E) detEPoly :=
    hmap detEPoly hdet_bnd
  rw [hEq, detEPoly_eval_eq hH hd, hdet, mul_zero]

/-! ### 5. Domain Cone Invariance under `G48` (Interior A) and `G12` (`K_rem`) -/

private lemma vdeg_eq_sum_herm {E : MatN 4} (hH : E.IsHermitian) (i : Fin 4) :
    ((vdeg E i : ℝ) : ℂ) = ∑ j ∈ Finset.univ.erase i, E i j * E j i := by
  simp only [vdeg, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hji : E j i = star (E i j) := by
    have h := congr_fun (congr_fun hH.eq j) i
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [hji, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma vdeg_actMat {E : MatN 4} (g : Fin 48) (i : Fin 4) :
    vdeg (actMat g E) i = vdeg E ((g48Perm g)⁻¹ i) := by
  let σ : PermN 4 := (g48Perm g)⁻¹
  have hnorm : ∀ a b : Fin 4, ‖actMat g E a b‖ = ‖E (σ a) (σ b)‖ := fun a b => by
    by_cases hc : g48Conj g <;> simp [actMat, hc, σ]
  simp only [vdeg, hnorm]
  refine Finset.sum_nbij σ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun h => hj (σ.injective h)
  · intro a _ b _ h; exact σ.injective h
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    intro h; exact hj (by rw [← h, σ.apply_symm_apply])
  · intro j _; rfl

private lemma cut01_actMat_mem {E : MatN 4} (hH : E.IsHermitian) (g : Fin 48) :
    cut01 (actMat g E) = cut01 E ∨ cut01 (actMat g E) = cut02 E ∨ cut01 (actMat g E) = cut03 E := by
  let σ : PermN 4 := (g48Perm g)⁻¹
  have hnorm : ∀ a b : Fin 4, ‖actMat g E a b‖ ^ 2 = ‖E (σ a) (σ b)‖ ^ 2 := fun a b => by
    by_cases hc : g48Conj g <;> simp [actMat, hc, σ]
  have hsym : ∀ a b : Fin 4, ‖E a b‖ ^ 2 = ‖E b a‖ ^ 2 := fun a b => by
    have h := congr_fun (congr_fun hH.eq b) a
    have hba : E b a = star (E a b) := by simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hba, Complex.star_def, Complex.norm_conj]
  have hcanon : ∀ a b : Fin 4,
      ‖E a b‖ ^ 2 = if a.val ≤ b.val then ‖E a b‖ ^ 2 else ‖E b a‖ ^ 2 := by
    intro a b
    split_ifs
    · rfl
    · exact hsym a b
  have fin4_c : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x => by fin_cases x <;> simp
  have hc1 : cut01 E = ‖E 0 2‖ ^ 2 + ‖E 0 3‖ ^ 2 + ‖E 1 2‖ ^ 2 + ‖E 1 3‖ ^ 2 := rfl
  have hc2 : cut02 E = ‖E 0 1‖ ^ 2 + ‖E 0 3‖ ^ 2 + ‖E 1 2‖ ^ 2 + ‖E 2 3‖ ^ 2 := by
    simp only [cut02, cut22, hsym 2 1]
  have hc3 : cut03 E = ‖E 0 1‖ ^ 2 + ‖E 0 2‖ ^ 2 + ‖E 1 3‖ ^ 2 + ‖E 2 3‖ ^ 2 := by
    simp only [cut03, cut22, hsym 3 1, hsym 3 2]
  have hcut : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ‖E a c‖ ^ 2 + ‖E a d‖ ^ 2 + ‖E b c‖ ^ 2 + ‖E b d‖ ^ 2 = cut01 E ∨
      ‖E a c‖ ^ 2 + ‖E a d‖ ^ 2 + ‖E b c‖ ^ 2 + ‖E b d‖ ^ 2 = cut02 E ∨
      ‖E a c‖ ^ 2 + ‖E a d‖ ^ 2 + ‖E b c‖ ^ 2 + ‖E b d‖ ^ 2 = cut03 E := by
    intro a b c d hab hac had hbc hbd hcd
    rw [hcanon a c, hcanon a d, hcanon b c, hcanon b d]
    rcases fin4_c a with rfl | rfl | rfl | rfl <;>
    rcases fin4_c b with rfl | rfl | rfl | rfl <;>
    rcases fin4_c c with rfl | rfl | rfl | rfl <;>
    rcases fin4_c d with rfl | rfl | rfl | rfl <;>
      first
      | (exfalso; first | exact hab rfl | exact hac rfl | exact had rfl |
          exact hbc rfl | exact hbd rfl | exact hcd rfl)
      | (left; rw [hc1]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl]; norm_num; (try ring); done)
      | (right; left; rw [hc2]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl]; norm_num; (try ring); done)
      | (right; right; rw [hc3]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl]; norm_num; try ring)
  simp only [cut01, cut22, hnorm]
  exact hcut (σ 0) (σ 1) (σ 2) (σ 3)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))

private lemma actMat_isW4 {E : MatN 4} (hW : IsW4 E) (g : Fin 48) : IsW4 (actMat g E) := by
  have h1 : IsW4 (E.submatrix ((g48Perm g)⁻¹ : PermN 4) ((g48Perm g)⁻¹ : PermN 4)) :=
    hW.submatrix (g48Perm g)⁻¹
  by_cases hc : g48Conj g
  · simp only [actMat, hc, ↓reduceIte]; exact h1.map_star
  · simp only [actMat, hc, Bool.false_eq_true, ↓reduceIte]; exact h1

/-- All Interior A cones are PSD on `actMat g E` for every `g : Fin 48`. -/
theorem interiorA_cones_psd {E : MatN 4} (hW : IsW4 E)
    (hv : ∀ i : Fin 4, 1 / 5 ≤ vdeg E i)
    (hc1 : 1 / 5 ≤ cut01 E) (hc2 : 1 / 5 ≤ cut02 E) (hc3 : 1 / 5 ≤ cut03 E)
    (g : Fin 48) (c : ConeId) (hallow : isInteriorACone c = true) :
    (coneMat (actMat g E) c).PosSemidef := by
  have hWg := actMat_isW4 hW g
  have hgl := global_cone_posSemidef hWg
  cases c with
  | one => exact hgl.1
  | E => exact hgl.2.1
  | threeSubE => exact hgl.2.2.1
  | E3E => exact hgl.2.2.2.1
  | L2E => exact hgl.2.2.2.2.1
  | L2_3E => exact hgl.2.2.2.2.2.1
  | t2 => exact hgl.2.2.2.2.2.2.1
  | d2 => exact hgl.2.2.2.2.2.2.2.1
  | d3 => exact hgl.2.2.2.2.2.2.2.2
  | v0_5 =>
    have hv0 : 0 ≤ 5 * vdeg (actMat g E) 0 - 1 := by
      rw [vdeg_actMat]; linarith [hv ((g48Perm g)⁻¹ 0)]
    change (Matrix.of (fun _ _ : Fin 1 =>
      5 * (actMat g E 0 1 * actMat g E 1 0 + actMat g E 0 2 * actMat g E 2 0 +
           actMat g E 0 3 * actMat g E 3 0) - 1)).PosSemidef
    have hEq : Matrix.of (fun _ _ : Fin 1 =>
        5 * (actMat g E 0 1 * actMat g E 1 0 + actMat g E 0 2 * actMat g E 2 0 +
             actMat g E 0 3 * actMat g E 3 0) - 1) =
        Matrix.of (fun _ _ : Fin 1 => ((5 * vdeg (actMat g E) 0 - 1 : ℝ) : ℂ)) := by
      ext i j
      have h0 := vdeg_eq_sum_herm hWg.psd.isHermitian 0
      have hsum : ∑ k ∈ (Finset.univ : Finset (Fin 4)).erase 0, actMat g E 0 k * actMat g E k 0 =
          actMat g E 0 1 * actMat g E 1 0 + actMat g E 0 2 * actMat g E 2 0 +
          actMat g E 0 3 * actMat g E 3 0 := by
        rw [show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide]
        simp [add_assoc]
      rw [hsum] at h0
      simp only [Matrix.of_apply]
      push_cast; rw [h0]
    rw [hEq]; exact posSemidef_fin1 hv0
  | c22_5 =>
    have hc01 : 0 ≤ 5 * cut01 (actMat g E) - 1 := by
      rcases cut01_actMat_mem hW.psd.isHermitian g with h | h | h <;> rw [h] <;> linarith
    change (Matrix.of (fun _ _ : Fin 1 =>
      5 * (actMat g E 0 2 * actMat g E 2 0 + actMat g E 0 3 * actMat g E 3 0 +
           actMat g E 1 2 * actMat g E 2 1 + actMat g E 1 3 * actMat g E 3 1) - 1)).PosSemidef
    have hEq : Matrix.of (fun _ _ : Fin 1 =>
        5 * (actMat g E 0 2 * actMat g E 2 0 + actMat g E 0 3 * actMat g E 3 0 +
             actMat g E 1 2 * actMat g E 2 1 + actMat g E 1 3 * actMat g E 3 1) - 1) =
        Matrix.of (fun _ _ : Fin 1 => ((5 * cut01 (actMat g E) - 1 : ℝ) : ℂ)) := by
      ext i j
      have hst : ∀ a b : Fin 4, actMat g E a b * actMat g E b a = ((‖actMat g E a b‖ ^ 2 : ℝ) : ℂ) := by
        intro a b
        have h := congr_fun (congr_fun hWg.psd.isHermitian.eq b) a
        have hba : actMat g E b a = star (actMat g E a b) := by
          simpa [Matrix.conjTranspose_apply] using h.symm
        rw [hba, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [cut01, cut22, Matrix.of_apply, hst]
      push_cast; ring
    rw [hEq]; exact posSemidef_fin1 hc01
  | r0_ub_5 | r1_r0 | g_rem => simp [isInteriorACone] at hallow

/-- `trNG` and `detNG` of `E[{1,2,3}]` are invariant under `G12` (`S_3({1,2,3}) × Z_2^conj`). -/
private lemma trNG_detNG_g12_invar {E : MatN 4} (hH : E.IsHermitian) (k : Fin 12) :
    let G := E.submatrix Fin.succ Fin.succ
    let Gk := (actMat (g12Idx k) E).submatrix Fin.succ Fin.succ
    trNG Gk = trNG G ∧ detNG Gk = detNG G := by
  let p : PermN 4 := (g48Perm (g12Idx k))⁻¹
  have hp0 : p 0 = 0 := (Equiv.symm_apply_eq (g48Perm (g12Idx k))).mpr (g12_fix0 k).symm
  have hpsucc : ∀ j : Fin 3, p j.succ ≠ 0 := fun j h =>
    Fin.succ_ne_zero j (p.injective (h.trans hp0.symm))
  have hpinv : ∀ j : Fin 3, p.symm j.succ ≠ 0 := fun j h =>
    Fin.succ_ne_zero j (p.symm.injective (h.trans (g12_fix0 k).symm))
  let τ : PermN 3 :=
    { toFun := fun j => (p j.succ).pred (hpsucc j)
      invFun := fun j => (p.symm j.succ).pred (hpinv j)
      left_inv := fun j => Fin.ext (by simp [Fin.pred])
      right_inv := fun j => Fin.ext (by simp [Fin.pred]) }
  have hτ_succ : ∀ j : Fin 3, (τ j).succ = p j.succ := fun j => Fin.succ_pred (p j.succ) (hpsucc j)
  let G := E.submatrix Fin.succ Fin.succ
  have hG_herm : G.IsHermitian := by
    ext i j; simp only [G, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    have h := congr_fun (congr_fun hH.eq i.succ) j.succ
    simpa [Matrix.conjTranspose_apply] using h
  have hsub_eq : (E.submatrix p p).submatrix Fin.succ Fin.succ = G.submatrix τ τ := by
    ext i j; simp [G, hτ_succ]
  -- Under permutation `τ`, `v21ᴴ * N(G.submatrix τ τ) * v21 = (std21Rep τ)ᴴ * (v21ᴴ * N(G) * v21) * std21Rep τ`
  have hperm_inv : trNG (G.submatrix τ τ) = trNG G ∧ detNG (G.submatrix τ τ) = detNG G := by
    rw [trNG_eq_trace_std21, trNG_eq_trace_std21, detNG_eq_det_std21, detNG_eq_det_std21,
      std21_deficit_eq, std21_deficit_eq, coordDeficit_submatrix]
    let U : MatN 2 := std21Rep τ⁻¹
    have hU1 : U * Uᴴ = 1 := by rw [std21_adj, ← map_mul, mul_inv_cancel, map_one]
    have hU2 : Uᴴ * U = 1 := by rw [std21_adj, ← map_mul, inv_mul_cancel, map_one]
    have hmat_eq : v21ᴴ * (coordDeficit 3 G).submatrix τ τ * v21 =
        U * (v21ᴴ * coordDeficit 3 G * v21) * Uᴴ := by
      have hcoord : (coordDeficit 3 G).submatrix τ τ =
          coordRep 3 τ⁻¹ * coordDeficit 3 G * (coordRep 3 τ⁻¹)ᴴ := by
        ext i j
        rw [coord_adj, inv_inv]
        simp only [Matrix.mul_apply, coordRep_apply, Matrix.submatrix_apply, ite_mul, one_mul,
          zero_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (τ j)]
        · rw [Finset.sum_eq_single (τ i)]
          · simp
          · intro r _ hr
            have hne : τ.symm r ≠ i := fun hc => hr ((Equiv.symm_apply_eq τ).mp hc)
            simp [Equiv.Perm.inv_def, hne]
          · simp
        · intro r _ hr
          have : τ j ≠ r := fun hc => hr hc.symm
          simp [this]
        · simp
      rw [hcoord]
      have hproj1 : v21 * v21ᴴ * coordDeficit 3 G = coordDeficit 3 G := by
        rw [v21_proj, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, onesMat_mul_coordDeficit,
          smul_zero, sub_zero]
      have hproj2 : coordDeficit 3 G * (v21 * v21ᴴ) = coordDeficit 3 G := by
        rw [v21_proj, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, coordDeficit_mul_onesMat,
          smul_zero, sub_zero]
      have hU_def : U = v21ᴴ * coordRep 3 τ⁻¹ * v21 := rfl
      have hUadj : Uᴴ = v21ᴴ * (coordRep 3 τ⁻¹)ᴴ * v21 := by
        simp [hU_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hUadj, hU_def]
      calc
        v21ᴴ * (coordRep 3 τ⁻¹ * coordDeficit 3 G * (coordRep 3 τ⁻¹)ᴴ) * v21
            = v21ᴴ * coordRep 3 τ⁻¹ * ((v21 * v21ᴴ) * coordDeficit 3 G * (v21 * v21ᴴ)) *
                (coordRep 3 τ⁻¹)ᴴ * v21 := by
              rw [hproj1, hproj2]; simp only [Matrix.mul_assoc]
        _ = (v21ᴴ * coordRep 3 τ⁻¹ * v21) * (v21ᴴ * coordDeficit 3 G * v21) *
              (v21ᴴ * (coordRep 3 τ⁻¹)ᴴ * v21) := by
              simp only [Matrix.mul_assoc]
    rw [hmat_eq]
    refine ⟨?_, ?_⟩
    · calc
        (U * (v21ᴴ * coordDeficit 3 G * v21) * Uᴴ).trace
            = (Uᴴ * (U * (v21ᴴ * coordDeficit 3 G * v21))).trace := Matrix.trace_mul_comm _ _
        _ = (v21ᴴ * coordDeficit 3 G * v21).trace := by rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
    · have hud : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU1, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_mul]
      linear_combination (v21ᴴ * coordDeficit 3 G * v21).det * hud
  -- Under entrywise conjugation, `trNG` and `detNG` are real so fixed by `star`
  have hreal : ∀ M : MatN 3, M.IsHermitian → trNG (M.map star) = trNG M ∧ detNG (M.map star) = detNG M := by
    intro M hM
    have hN := coordDeficit_isHermitian hM
    have hdiag_star : ∀ i : Fin 3, star (coordDeficit 3 M i i) = coordDeficit 3 M i i := fun i => by
      have h := congr_fun (congr_fun hN.eq i) i
      simpa [Matrix.conjTranspose_apply] using h
    have h01_star : star (coordDeficit 3 M 0 1) = coordDeficit 3 M 1 0 := by
      have h := congr_fun (congr_fun hN.eq 1) 0
      simpa [Matrix.conjTranspose_apply] using h
    have h10_star : star (coordDeficit 3 M 1 0) = coordDeficit 3 M 0 1 := by
      have h := congr_fun (congr_fun hN.eq 0) 1
      simpa [Matrix.conjTranspose_apply] using h
    refine ⟨?_, ?_⟩
    · simp only [trNG, coordDeficit_map_star, Matrix.map_apply, hdiag_star]
    · simp only [detNG, coordDeficit_map_star, Matrix.map_apply, hdiag_star, h01_star, h10_star]
      ring
  by_cases hc : g48Conj (g12Idx k)
  · have hEq : (actMat (g12Idx k) E).submatrix Fin.succ Fin.succ = (G.submatrix τ τ).map star := by
      simp only [actMat, hc, ↓reduceIte]
      ext i j; simp [G, p, hτ_succ]
    rw [hEq]
    have hGt_herm : (G.submatrix τ τ).IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      have h := congr_fun (congr_fun hG_herm.eq (τ i)) (τ j)
      simpa [Matrix.conjTranspose_apply] using h
    have hr := hreal (G.submatrix τ τ) hGt_herm
    exact ⟨hr.1.trans hperm_inv.1, hr.2.trans hperm_inv.2⟩
  · have hEq : (actMat (g12Idx k) E).submatrix Fin.succ Fin.succ = G.submatrix τ τ := by
      simp only [actMat, hc, Bool.false_eq_true, ↓reduceIte]
      exact hsub_eq
    rw [hEq]; exact hperm_inv

/-- All `K_rem` cones are PSD on `actMat (g12Idx k) E` for every `k : Fin 12`. -/
theorem krem_cones_psd {E : MatN 4} (hW : IsW4 E)
    (hr0 : vdeg E 0 ≤ 1 / 5) (hmin : ∀ i : Fin 4, vdeg E 0 ≤ vdeg E i)
    (hc1 : 1 / 5 ≤ cut01 E) (hc2 : 1 / 5 ≤ cut02 E) (hc3 : 1 / 5 ≤ cut03 E)
    (hgrem : 0 ≤ 6 * vdeg E 0 * (trNG (E.submatrix Fin.succ Fin.succ)).re -
      (detNG (E.submatrix Fin.succ Fin.succ)).re)
    (k : Fin 12) (c : ConeId) (hallow : isKremCone c = true) :
    (coneMat (actMat (g12Idx k) E) c).PosSemidef := by
  let g : Fin 48 := g12Idx k
  have hWg := actMat_isW4 hW g
  have hgl := global_cone_posSemidef hWg
  have hp0 : (g48Perm g)⁻¹ 0 = 0 := (Equiv.symm_apply_eq (g48Perm g)).mpr (g12_fix0 k).symm
  have hv0_eq : vdeg (actMat g E) 0 = vdeg E 0 := by rw [vdeg_actMat, hp0]
  have hsum0 : ∀ M : MatN 4, M.IsHermitian →
      M 0 1 * M 1 0 + M 0 2 * M 2 0 + M 0 3 * M 3 0 = ((vdeg M 0 : ℝ) : ℂ) := by
    intro M hM
    have h0 := vdeg_eq_sum_herm hM 0
    rw [show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide] at h0
    simpa [add_assoc] using h0.symm
  have hsum1 : ∀ M : MatN 4, M.IsHermitian →
      M 1 0 * M 0 1 + M 1 2 * M 2 1 + M 1 3 * M 3 1 = ((vdeg M 1 : ℝ) : ℂ) := by
    intro M hM
    have h1 := vdeg_eq_sum_herm hM 1
    rw [show (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide] at h1
    simpa [add_assoc] using h1.symm
  cases c with
  | one => exact hgl.1
  | E => exact hgl.2.1
  | threeSubE => exact hgl.2.2.1
  | E3E => exact hgl.2.2.2.1
  | t2 => exact hgl.2.2.2.2.2.2.1
  | d2 => exact hgl.2.2.2.2.2.2.2.1
  | d3 => exact hgl.2.2.2.2.2.2.2.2
  | r0_ub_5 =>
    have hnn : 0 ≤ 1 - 5 * vdeg (actMat g E) 0 := by rw [hv0_eq]; linarith
    change (Matrix.of (fun _ _ : Fin 1 =>
      1 - 5 * (actMat g E 0 1 * actMat g E 1 0 + actMat g E 0 2 * actMat g E 2 0 +
               actMat g E 0 3 * actMat g E 3 0))).PosSemidef
    have hEq : Matrix.of (fun _ _ : Fin 1 =>
        1 - 5 * (actMat g E 0 1 * actMat g E 1 0 + actMat g E 0 2 * actMat g E 2 0 +
                 actMat g E 0 3 * actMat g E 3 0)) =
        Matrix.of (fun _ _ : Fin 1 => ((1 - 5 * vdeg (actMat g E) 0 : ℝ) : ℂ)) := by
      ext i j; simp only [Matrix.of_apply, hsum0 _ hWg.psd.isHermitian]; push_cast; rfl
    rw [hEq]; exact posSemidef_fin1 hnn
  | r1_r0 =>
    have hnn : 0 ≤ vdeg (actMat g E) 1 - vdeg (actMat g E) 0 := by
      rw [vdeg_actMat, hv0_eq]; linarith [hmin ((g48Perm g)⁻¹ 1)]
    change (Matrix.of (fun _ _ : Fin 1 =>
      (actMat g E 1 0 * actMat g E 0 1 + actMat g E 1 2 * actMat g E 2 1 +
       actMat g E 1 3 * actMat g E 3 1) -
      (actMat g E 0 1 * actMat g E 1 0 + actMat g E 0 2 * actMat g E 2 0 +
       actMat g E 0 3 * actMat g E 3 0))).PosSemidef
    have hEq : Matrix.of (fun _ _ : Fin 1 =>
        (actMat g E 1 0 * actMat g E 0 1 + actMat g E 1 2 * actMat g E 2 1 +
         actMat g E 1 3 * actMat g E 3 1) -
        (actMat g E 0 1 * actMat g E 1 0 + actMat g E 0 2 * actMat g E 2 0 +
         actMat g E 0 3 * actMat g E 3 0)) =
        Matrix.of (fun _ _ : Fin 1 => ((vdeg (actMat g E) 1 - vdeg (actMat g E) 0 : ℝ) : ℂ)) := by
      ext i j
      simp only [Matrix.of_apply, hsum0 _ hWg.psd.isHermitian, hsum1 _ hWg.psd.isHermitian]
      push_cast; rfl
    rw [hEq]; exact posSemidef_fin1 hnn
  | c22_5 =>
    have hc01 : 0 ≤ 5 * cut01 (actMat g E) - 1 := by
      rcases cut01_actMat_mem hW.psd.isHermitian g with h | h | h <;> rw [h] <;> linarith
    change (Matrix.of (fun _ _ : Fin 1 =>
      5 * (actMat g E 0 2 * actMat g E 2 0 + actMat g E 0 3 * actMat g E 3 0 +
           actMat g E 1 2 * actMat g E 2 1 + actMat g E 1 3 * actMat g E 3 1) - 1)).PosSemidef
    have hEq : Matrix.of (fun _ _ : Fin 1 =>
        5 * (actMat g E 0 2 * actMat g E 2 0 + actMat g E 0 3 * actMat g E 3 0 +
             actMat g E 1 2 * actMat g E 2 1 + actMat g E 1 3 * actMat g E 3 1) - 1) =
        Matrix.of (fun _ _ : Fin 1 => ((5 * cut01 (actMat g E) - 1 : ℝ) : ℂ)) := by
      ext i j
      have hst : ∀ a b : Fin 4, actMat g E a b * actMat g E b a = ((‖actMat g E a b‖ ^ 2 : ℝ) : ℂ) := by
        intro a b
        have h := congr_fun (congr_fun hWg.psd.isHermitian.eq b) a
        have hba : actMat g E b a = star (actMat g E a b) := by
          simpa [Matrix.conjTranspose_apply] using h.symm
        rw [hba, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [cut01, cut22, Matrix.of_apply, hst]
      push_cast; ring
    rw [hEq]; exact posSemidef_fin1 hc01
  | g_rem =>
    have ⟨htr, hdet⟩ := trNG_detNG_g12_invar hW.psd.isHermitian k
    have hG_herm : (E.submatrix Fin.succ Fin.succ).IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      have h := congr_fun (congr_fun hW.psd.isHermitian.eq i.succ) j.succ
      simpa [Matrix.conjTranspose_apply] using h
    have hN_herm := coordDeficit_isHermitian hG_herm
    have htr_im : (trNG (E.submatrix Fin.succ Fin.succ)).im = 0 := by
      have hd_im : ∀ i : Fin 3, (coordDeficit 3 (E.submatrix Fin.succ Fin.succ) i i).im = 0 := fun i => by
        have h := congr_fun (congr_fun hN_herm.eq i) i
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
        exact Complex.conj_eq_iff_im.mp h
      simp [trNG, hd_im]
    have hdet_im : (detNG (E.submatrix Fin.succ Fin.succ)).im = 0 := by
      have hst : star (detNG (E.submatrix Fin.succ Fin.succ)) = detNG (E.submatrix Fin.succ Fin.succ) := by
        have h00 := congr_fun (congr_fun hN_herm.eq 0) 0
        have h11 := congr_fun (congr_fun hN_herm.eq 1) 1
        have h01 := congr_fun (congr_fun hN_herm.eq 1) 0
        have h10 := congr_fun (congr_fun hN_herm.eq 0) 1
        simp only [Matrix.conjTranspose_apply] at h00 h11 h01 h10
        simp only [detNG, star_mul', star_sub, h00, h11, h01, h10]
        norm_num; ring
      exact Complex.conj_eq_iff_im.mp hst
    have htr_c : trNG (E.submatrix Fin.succ Fin.succ) =
        (((trNG (E.submatrix Fin.succ Fin.succ)).re : ℝ) : ℂ) := Complex.ext rfl htr_im
    have hdet_c : detNG (E.submatrix Fin.succ Fin.succ) =
        (((detNG (E.submatrix Fin.succ Fin.succ)).re : ℝ) : ℂ) := Complex.ext rfl hdet_im
    change (Matrix.of (fun _ _ : Fin 1 =>
      6 * (actMat g E 0 1 * actMat g E 1 0 + actMat g E 0 2 * actMat g E 2 0 +
           actMat g E 0 3 * actMat g E 3 0) * trNG ((actMat g E).submatrix Fin.succ Fin.succ) -
      detNG ((actMat g E).submatrix Fin.succ Fin.succ))).PosSemidef
    have hEq : Matrix.of (fun _ _ : Fin 1 =>
        6 * (actMat g E 0 1 * actMat g E 1 0 + actMat g E 0 2 * actMat g E 2 0 +
             actMat g E 0 3 * actMat g E 3 0) * trNG ((actMat g E).submatrix Fin.succ Fin.succ) -
        detNG ((actMat g E).submatrix Fin.succ Fin.succ)) =
        Matrix.of (fun _ _ : Fin 1 =>
          ((6 * vdeg E 0 * (trNG (E.submatrix Fin.succ Fin.succ)).re -
            (detNG (E.submatrix Fin.succ Fin.succ)).re : ℝ) : ℂ)) := by
      ext i j
      simp only [Matrix.of_apply, hsum0 _ hWg.psd.isHermitian, hv0_eq, g]
      conv_lhs => rw [htr, hdet, htr_c, hdet_c]
      push_cast; ring
    rw [hEq]; exact posSemidef_fin1 hgrem
  | L2E | L2_3E | v0_5 => simp [isKremCone] at hallow

/-! ### 6. Master Certificate Soundness Theorems -/

private lemma expandCertRaw_nonneg {E : MatN 4} (hW : IsW4 E) (ξ : Fin 3 → ℂ)
    (coneAllowed : ConeId → Bool)
    (hCones : ∀ c : ConeId, coneAllowed c = true → (coneMat E c).PosSemidef)
    (diags : List DiagTerm) (comps : List CompData) (frees : List FreeTerm)
    (hDiags : diags.all (checkDiag coneAllowed) = true)
    (hComps : comps.all (checkCompDD coneAllowed) = true)
    (hFrees : frees.all checkFree = true) :
    0 ≤ (polyEval (edges6 E) ξ (expandCertRaw diags comps frees)).re := by
  unfold expandCertRaw
  rw [polyEval_mergeAll]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, polyEval_normPoly]
  have h1 : 0 ≤ (polyEval (edges6 E) ξ (diags.flatMap expandDiag)).re := by
    rw [polyEval_flatMap]
    simp only [List.all_eq_true] at hDiags
    clear hComps hFrees
    induction diags with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Complex.add_re]
      have ht := hDiags t List.mem_cons_self
      have hallow : coneAllowed t.cone = true := by
        simp only [checkDiag, Bool.and_eq_true] at ht; exact ht.1.1.1.1
      exact add_nonneg (checkDiag_sound hW.psd.isHermitian hW.diag_one ξ coneAllowed t ht
        (hCones t.cone hallow)) (ih fun x hx => hDiags x (List.mem_cons_of_mem _ hx))
  have h2 : polyEval (edges6 E) ξ (frees.flatMap expandFree) = 0 := by
    rw [polyEval_flatMap]
    simp only [List.all_eq_true] at hFrees
    clear hDiags hComps
    induction frees with
    | nil => simp
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons,
        expandFree_zero hW.psd.isHermitian hW.diag_one hW.det_zero ξ f
          (hFrees f List.mem_cons_self),
        ih (fun x hx => hFrees x (List.mem_cons_of_mem _ hx)), add_zero]
  have h3 : 0 ≤ ((comps.map fun c => polyEval (edges6 E) ξ (expandComp c)).sum).re := by
    simp only [List.all_eq_true] at hComps
    clear hDiags hFrees
    induction comps with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, Complex.add_re]
      have hc := hComps c List.mem_cons_self
      have hallow : coneAllowed c.cone = true := by
        simp only [checkCompDD, Bool.and_eq_true] at hc; exact hc.1.1.1.1.1.1
      exact add_nonneg (checkCompDD_sound hW.psd.isHermitian hW.diag_one ξ coneAllowed c hc
        (hCones c.cone hallow)) (ih fun x hx => hComps x (List.mem_cons_of_mem _ hx))
  rw [h2, zero_add, Complex.add_re]
  linarith

/-- **Master Piece 2 (Interior A) Certificate Soundness Theorem**. -/
theorem interiorA_cert_sound
    (diags : List DiagTerm) (comps : List CompData) (frees : List FreeTerm)
    (wits : List Nat) (targetScale : Nat) (hScale : 0 < targetScale)
    (hDiags : diags.all (checkDiag isInteriorACone) = true)
    (hComps : comps.all (checkCompDD isInteriorACone) = true)
    (hFrees : frees.all checkFree = true)
    (hPolyId :
      let pRaw := expandCertRaw diags comps frees
      let pCanon := normPoly (applyWitnesses g48To48 pRaw wits)
      normPoly (expandGroup g48Range pCanon) =
        normPoly (scalePoly (targetScale : Int) target4D31Poly))
    {E : MatN 4} (hW : IsW4 E)
    (hv : ∀ i : Fin 4, 1 / 5 ≤ vdeg E i)
    (hc1 : 1 / 5 ≤ cut01 E) (hc2 : 1 / 5 ≤ cut02 E) (hc3 : 1 / 5 ≤ cut03 E) :
    (permanent E • 1 - fourierBlock std31Rep E).PosSemidef := by
  have hHerm : (permanent E • 1 - fourierBlock std31Rep E).IsHermitian := by
    rw [std31_deficit_eq]
    have hN := coordDeficit_isHermitian hW.psd.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hN.eq, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun ξ => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (isHermitian_quadForm_im_zero hHerm ξ).symm⟩
  let pRaw := expandCertRaw diags comps frees
  let pCanon := normPoly (applyWitnesses g48To48 pRaw wits)
  have hsum_nn : 0 ≤ (∑ g : Fin 48, polyEval (edges6 (actMat g E)) (actXi g ξ) pRaw).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun g _ =>
      expandCertRaw_nonneg (actMat_isW4 hW g) (actXi g ξ) isInteriorACone
        (fun c hc => interiorA_cones_psd hW hv hc1 hc2 hc3 g c hc)
        diags comps frees hDiags hComps hFrees
  have hsum_eq :
      ∑ g : Fin 48, polyEval (edges6 (actMat g E)) (actXi g ξ) pRaw =
        ((4 * targetScale : ℝ) : ℂ) *
          (star ξ ⬝ᵥ ((permanent E • 1 - fourierBlock std31Rep E) *ᵥ ξ)) := by
    calc
      ∑ g : Fin 48, polyEval (edges6 (actMat g E)) (actXi g ξ) pRaw
          = ∑ g : Fin 48, polyEval (edges6 (actMat g E)) (actXi g ξ)
              (applyWitnesses g48To48 pRaw wits) :=
            sum_G48_applyWitnesses hW.psd.isHermitian ξ pRaw wits
      _ = ∑ g : Fin 48, polyEval (edges6 (actMat g E)) (actXi g ξ) pCanon := by
            refine Finset.sum_congr rfl fun g _ => (polyEval_normPoly _ _ _).symm
      _ = polyEval (edges6 E) ξ (expandGroup g48Range pCanon) :=
            sum_G48_eq_expandGroup hW.psd.isHermitian ξ pCanon
      _ = polyEval (edges6 E) ξ (normPoly (expandGroup g48Range pCanon)) :=
            (polyEval_normPoly _ _ _).symm
      _ = polyEval (edges6 E) ξ (normPoly (scalePoly (targetScale : Int) target4D31Poly)) := by
            rw [hPolyId]
      _ = polyEval (edges6 E) ξ (scalePoly (targetScale : Int) target4D31Poly) :=
            polyEval_normPoly _ _ _
      _ = (targetScale : ℂ) * polyEval (edges6 E) ξ target4D31Poly := by
            simpa using polyEval_scalePoly (edges6 E) ξ (targetScale : Int) target4D31Poly
      _ = ((4 * targetScale : ℝ) : ℂ) *
            (star ξ ⬝ᵥ ((permanent E • 1 - fourierBlock std31Rep E) *ᵥ ξ)) := by
            rw [target4D31Poly_eval_eq hW.psd.isHermitian hW.diag_one ξ]
            push_cast; ring
  rw [hsum_eq, re_ofReal_mul] at hsum_nn
  have hpos : (0 : ℝ) < 4 * (targetScale : ℝ) := by positivity
  nlinarith

/-- **Master Piece 3b (`K_rem`) Certificate Soundness Theorem**. -/
theorem krem_cert_sound
    (diags : List DiagTerm) (comps : List CompData) (frees : List FreeTerm)
    (wits : List Nat) (targetScale : Nat) (hScale : 0 < targetScale)
    (hDiags : diags.all (checkDiag isKremCone) = true)
    (hComps : comps.all (checkCompDD isKremCone) = true)
    (hFrees : frees.all checkFree = true)
    (hPolyId :
      let pRaw := expandCertRaw diags comps frees
      let pCanon := normPoly (applyWitnesses g12To48 pRaw wits)
      normPoly (expandGroup g12List pCanon) =
        normPoly (scalePoly (targetScale : Int) target4D31Poly))
    {E : MatN 4} (hW : IsW4 E)
    (hr0 : vdeg E 0 ≤ 1 / 5) (hmin : ∀ i : Fin 4, vdeg E 0 ≤ vdeg E i)
    (hc1 : 1 / 5 ≤ cut01 E) (hc2 : 1 / 5 ≤ cut02 E) (hc3 : 1 / 5 ≤ cut03 E)
    (hgrem : 0 ≤ 6 * vdeg E 0 * (trNG (E.submatrix Fin.succ Fin.succ)).re -
      (detNG (E.submatrix Fin.succ Fin.succ)).re) :
    (permanent E • 1 - fourierBlock std31Rep E).PosSemidef := by
  have hHerm : (permanent E • 1 - fourierBlock std31Rep E).IsHermitian := by
    rw [std31_deficit_eq]
    have hN := coordDeficit_isHermitian hW.psd.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hN.eq, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun ξ => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (isHermitian_quadForm_im_zero hHerm ξ).symm⟩
  let pRaw := expandCertRaw diags comps frees
  let pCanon := normPoly (applyWitnesses g12To48 pRaw wits)
  have hsum_nn : 0 ≤ (∑ k : Fin 12,
      polyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ) pRaw).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun k _ =>
      expandCertRaw_nonneg (actMat_isW4 hW (g12Idx k)) (actXi (g12Idx k) ξ) isKremCone
        (fun c hc => krem_cones_psd hW hr0 hmin hc1 hc2 hc3 hgrem k c hc)
        diags comps frees hDiags hComps hFrees
  have hsum_eq :
      ∑ k : Fin 12, polyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ) pRaw =
        ((4 * targetScale : ℝ) : ℂ) *
          (star ξ ⬝ᵥ ((permanent E • 1 - fourierBlock std31Rep E) *ᵥ ξ)) := by
    calc
      ∑ k : Fin 12, polyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ) pRaw
          = ∑ k : Fin 12, polyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ)
              (applyWitnesses g12To48 pRaw wits) :=
            sum_G12_applyWitnesses hW.psd.isHermitian ξ pRaw wits
      _ = ∑ k : Fin 12, polyEval (edges6 (actMat (g12Idx k) E)) (actXi (g12Idx k) ξ) pCanon := by
            refine Finset.sum_congr rfl fun k _ => (polyEval_normPoly _ _ _).symm
      _ = polyEval (edges6 E) ξ (expandGroup g12List pCanon) :=
            sum_G12_eq_expandGroup hW.psd.isHermitian ξ pCanon
      _ = polyEval (edges6 E) ξ (normPoly (expandGroup g12List pCanon)) :=
            (polyEval_normPoly _ _ _).symm
      _ = polyEval (edges6 E) ξ (normPoly (scalePoly (targetScale : Int) target4D31Poly)) := by
            rw [hPolyId]
      _ = polyEval (edges6 E) ξ (scalePoly (targetScale : Int) target4D31Poly) :=
            polyEval_normPoly _ _ _
      _ = (targetScale : ℂ) * polyEval (edges6 E) ξ target4D31Poly := by
            simpa using polyEval_scalePoly (edges6 E) ξ (targetScale : Int) target4D31Poly
      _ = ((4 * targetScale : ℝ) : ℂ) *
            (star ξ ⬝ᵥ ((permanent E • 1 - fourierBlock std31Rep E) *ᵥ ξ)) := by
            rw [target4D31Poly_eval_eq hW.psd.isHermitian hW.diag_one ξ]
            push_cast; ring
  rw [hsum_eq, re_ofReal_mul] at hsum_nn
  have hpos : (0 : ℝ) < 4 * (targetScale : ℝ) := by positivity
  nlinarith

end
end LiebSolvable
