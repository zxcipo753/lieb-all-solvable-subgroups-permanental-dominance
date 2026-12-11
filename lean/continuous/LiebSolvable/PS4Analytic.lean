module

public import LiebSolvable.LiebCore
public import LiebSolvable.LiebBaselines
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section

namespace LiebSolvable

/-!
Partial implementation. This file gives proofs for the universal determinant
bound, the diagonal-complement identity and its positivity corollary, and
transfer of these bounds to unitary representations. It includes the trivial
and sign blocks. The unconditional S₃ theorem, the singular-correlation
reduction, the remaining S₄ block estimates, and the window bridge are
outstanding. This source has not been compiled.
-/

namespace PS4AnalyticAux

abbrev Pm (n : ℕ) := Equiv.Perm (Fin n)

abbrev Whole (n : ℕ) := ↥(⊤ : Subgroup (Pm n))

abbrev cj : ℂ →+* ℂ := starRingEnd ℂ

def rowWeight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (g : Pm n) : ℂ :=
  ∏ i, A i (g i)

theorem gram_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (h k : Whole n) :
    orbitGram ⊤ A h k = ∏ i, A (h.1 i) (k.1 i) := by
  first
  | rfl
  | simpa [orbitGram, permWeight, Equiv.Perm.mul_apply] using
      (h.1.prod_comp (fun i => A i ((k.1 * h.1⁻¹) i))).symm
  | simpa [orbitGram, permWeight, Equiv.Perm.mul_apply] using
      (k.1.prod_comp (fun i => A ((h.1 * k.1⁻¹) i) i)).symm

def colInner {ι : Type*} [Fintype ι] (x y : ι → ℂ) : ℂ :=
  ∑ i, cj (x i) * y i

theorem colInner_star {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    cj (colInner x y) = colInner y x := by
  simp [colInner, cj, mul_comm]

theorem colInner_scale_left {ι : Type*} [Fintype ι] (z : ℂ) (x y : ι → ℂ) :
    colInner (fun i => z * x i) y = cj z * colInner x y := by
  simp [colInner, Finset.mul_sum, mul_assoc]

theorem colInner_scale_right {ι : Type*} [Fintype ι] (z : ℂ) (x y : ι → ℂ) :
    colInner x (fun i => z * y i) = z * colInner x y := by
  simp [colInner, Finset.mul_sum, mul_left_comm, mul_assoc]

theorem colInner_sub_left {ι : Type*} [Fintype ι] (x y z : ι → ℂ) :
    colInner (fun i => x i - y i) z = colInner x z - colInner y z := by
  simp [colInner, sub_mul, Finset.sum_sub_distrib]

theorem colInner_sub_right {ι : Type*} [Fintype ι] (x y z : ι → ℂ) :
    colInner x (fun i => y i - z i) = colInner x y - colInner x z := by
  simp [colInner, mul_sub, Finset.sum_sub_distrib]

theorem colInner_self {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    colInner x x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
  change (∑ i, cj (x i) * x i) = Complex.ofRealHom (∑ i, Complex.normSq (x i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    cj (x i) * x i = x i * cj (x i) := mul_comm _ _
    _ = _ := by
      first
      | exact Complex.mul_conj _
      | apply Complex.ext <;>
          simp [cj, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- Split off the direction of the first vector, including a zero first vector. -/
theorem split_first {ι : Type*} [Fintype ι] {n : ℕ}
    (u : Fin (n + 1) → ι → ℂ) :
    ∃ (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ι → ℂ),
      r 0 = 0 ∧ ∀ i j,
        colInner (u i) (u j) = cj (c i) * c j + colInner (r i) (r j) := by
  classical
  by_cases h0 : u 0 = 0
  · exact ⟨0, u, h0, by simp⟩
  obtain ⟨k, hk⟩ : ∃ k, u 0 k ≠ 0 := by
    by_contra! h
    exact h0 (funext h)
  let s : ℝ := ∑ k, Complex.normSq (u 0 k)
  have hs : 0 < s := by
    apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    refine ⟨k, Finset.mem_univ _, ?_⟩
    first
    | exact Complex.normSq_pos.mpr hk
    | exact lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (by simpa using hk))
  let a : ℂ := (Real.sqrt s : ℝ)
  have ha : a ≠ 0 := by
    change (↑(Real.sqrt s) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.2 hs).ne'
  have hsa : cj a = a := by simp [a, cj]
  have haa : a * a = colInner (u 0) (u 0) := by
    rw [colInner_self]
    change (↑(Real.sqrt s) : ℂ) * ↑(Real.sqrt s) = ↑s
    exact_mod_cast (show Real.sqrt s * Real.sqrt s = s by
      simpa only [pow_two] using Real.sq_sqrt hs.le)
  let e : ι → ℂ := fun i => a⁻¹ * u 0 i
  have he : colInner e e = 1 := by
    change colInner (fun i => a⁻¹ * u 0 i) (fun i => a⁻¹ * u 0 i) = 1
    rw [colInner_scale_left, colInner_scale_right, map_inv₀, hsa, ← haa]
    field_simp [ha]
  have hu : u 0 = fun k => a * e k := by
    funext k
    simp [e, ← mul_assoc, ha]
  let c : Fin (n + 1) → ℂ := fun i => colInner e (u i)
  let r : Fin (n + 1) → ι → ℂ := fun i k => u i k - c i * e k
  have hc0 : c 0 = a := by
    calc
      c 0 = colInner e (fun k => a * e k) := congrArg (colInner e) hu
      _ = a := by rw [colInner_scale_right, he, mul_one]
  have ho (j) : colInner e (r j) = 0 := by
    change colInner e (fun k => u j k - c j * e k) = 0
    rw [colInner_sub_right, colInner_scale_right, he, mul_one]
    exact sub_self _
  refine ⟨c, r, ?_, ?_⟩
  · funext k
    change u 0 k - c 0 * e k = 0
    rw [hc0]
    exact sub_eq_zero.mpr (congrFun hu k)
  · intro i j
    have hs' : colInner (u i) e = cj (c i) := (colInner_star e (u i)).symm
    have h₁ : colInner (r i) (r j) = colInner (u i) (r j) := by
      change colInner (fun k => u i k - c i * e k) (r j) = _
      rw [colInner_sub_left, colInner_scale_left, ho, mul_zero, sub_zero]
    have h₂ : colInner (u i) (r j) =
        colInner (u i) (u j) - c j * cj (c i) := by
      change colInner (u i) (fun k => u j k - c j * e k) = _
      rw [colInner_sub_right, colInner_scale_right, hs']
    rw [h₁, h₂]
    ring

/-- Triangular Gram coordinates. No independence assumption is needed. -/
theorem triangular_columns {ι : Type*} [Fintype ι] (n : ℕ)
    (u : Fin n → ι → ℂ) :
    ∃ T : Matrix (Fin n) (Fin n) ℂ,
      (∀ i j, j < i → T i j = 0) ∧
      ∀ i j, (∑ a, cj (T a i) * T a j) = colInner (u i) (u j) := by
  induction n with
  | zero =>
    exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨c, r, hr, hs⟩ := split_first u
    obtain ⟨S, hS, hG⟩ := ih (fun i => r i.succ)
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      fun a b => Fin.cases (c b) (fun s => Fin.cases 0 (fun j => S s j) b) a
    have htail (i j : Fin (n + 1)) :
        (∑ a : Fin n, cj (T a.succ i) * T a.succ j) = colInner (r i) (r j) := by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [T, hr, colInner]
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp [T, hr, colInner]
        · simpa [T] using hG i j
    refine ⟨T, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · intro h
        exact (Nat.not_lt_zero _ h).elim
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro _
          simp [T]
        · intro h
          have hh : j < i := by simpa using h
          simpa [T] using hS i j hh
    · intro i j
      rw [Fin.sum_univ_succ, htail, hs i j] <;> rfl

theorem has_square_factor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : ∃ U : Matrix (Fin n) (Fin n) ℂ, A = Uᴴ * U := by
  first
  | exact exists_gram_factor hA
  | obtain ⟨V, hV⟩ := exists_gram_factor hA
    first
    | exact ⟨V, hV.symm⟩
    | exact ⟨Vᴴ, by simpa using hV⟩
    | exact ⟨Vᴴ, by simpa using hV.symm⟩
  | exact Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA
  | exact?

theorem permutation_crossing {n : ℕ} (p q : Pm n) (h : p ≠ q) :
    ∃ i, q i < p i := by
  classical
  by_contra! hle
  have hlt : ∃ i, p i < q i := by
    by_contra! hge
    exact h (Equiv.ext fun i => le_antisymm (hle i) (hge i))
  obtain ⟨i, hi⟩ := hlt
  have hsum : (∑ j, (p j).val) = ∑ j, (q j).val :=
    (Fintype.sum_equiv p (fun j => (p j).val) (fun j => j.val) fun _ => rfl).trans
      (Fintype.sum_equiv q (fun j => (q j).val) (fun j => j.val) fun _ => rfl).symm
  have hl : (∑ j, (p j).val) < ∑ j, (q j).val :=
    Finset.sum_lt_sum (fun j _ => show (p j).val ≤ (q j).val from hle j)
      ⟨i, Finset.mem_univ _, hi⟩
  exact hl.ne hsum

theorem triangular_perm_product {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ i j, j < i → T i j = 0) (p q : Pm n) :
    (∏ i, T (p i) (q i)) = if p = q then ∏ i, T i i else 0 := by
  classical
  by_cases he : p = q
  · subst q
    simp only [↓reduceIte]
    exact Fintype.prod_equiv p (fun i => T (p i) (p i)) (fun i => T i i) fun _ => rfl
  · simp only [he, ↓reduceIte]
    obtain ⟨i, hi⟩ := permutation_crossing p q he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hT _ _ hi)

theorem triangular_det {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ i j, j < i → T i j = 0) : T.det = ∏ i, T i i := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Pm n)] <;>
    first
    | intro p _ hp
      have h₁ := triangular_perm_product T hT p 1
      have h₂ := triangular_perm_product T hT 1 p
      simp only [if_neg hp, if_neg (Ne.symm hp), Equiv.Perm.one_apply] at h₁ h₂
      simp [h₁, h₂]
    | simp

def feature {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin n → Fin n) (h : Whole n) : ℂ := ∏ i, T (f i) (h.1 i)

theorem feature_perm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ i j, j < i → T i j = 0) (p : Pm n) (h : Whole n) :
    feature T p h = if p = h.1 then ∏ i, T i i else 0 :=
  triangular_perm_product T hT p h.1

theorem gram_features {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (h k : Whole n) :
    orbitGram ⊤ (Tᴴ * T) h k =
      ∑ f : Fin n → Fin n, cj (feature T f h) * feature T f k := by
  classical
  rw [gram_entry]
  change (∏ i, ∑ j, cj (T j (h.1 i)) * T j (k.1 i)) = _
  calc
    _ = ∑ f : Fin n → Fin n, ∏ i, cj (T (f i) (h.1 i)) * T (f i) (k.1 i) := by
      first
      | rw [Fintype.prod_sum]
      | rw [Finset.prod_univ_sum]
      | exact?
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [feature, map_prod, Finset.prod_mul_distrib]

theorem psd_gram {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Z : Matrix ι κ ℂ) : (Zᴴ * Z).PosSemidef := by
  first
  | exact Matrix.posSemidef_conjTranspose_mul_self Z
  | exact?

end PS4AnalyticAux

open PS4AnalyticAux

/-- In triangular Gram coordinates, the features indexed by permutations
contribute exactly the determinant times the identity. -/
theorem orbitGram_sub_det_posSemidef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosSemidef) :
    (orbitGram (⊤ : Subgroup (Equiv.Perm (Fin n))) C -
      C.det • (1 : Matrix _ _ ℂ)).PosSemidef := by
  classical
  by_cases hz : C.det = 0
  · simpa [hz] using orbitGram_posSemidef (⊤ : Subgroup (Pm n)) hC
  obtain ⟨U, hU⟩ := has_square_factor hC
  obtain ⟨T, ht, hg⟩ := triangular_columns n (fun i j => U j i)
  have hGram : Tᴴ * T = C := by
    apply Matrix.ext
    intro i j
    simpa [hU, Matrix.mul_apply, Matrix.conjTranspose_apply, colInner, cj] using hg i j
  rw [← hGram]
  let D : ℂ := ∏ i, T i i
  have hd : (Tᴴ * T).det = cj D * D := by
    simp [D, Matrix.det_mul, Matrix.det_conjTranspose, triangular_det T ht, cj]
  let S : Finset (Fin n → Fin n) :=
    Finset.univ.image (fun p : Pm n => (p : Fin n → Fin n))
  let Z : Matrix (Fin n → Fin n) (Whole n) ℂ :=
    fun f h => if f ∈ S then 0 else feature T f h
  have hinj : Function.Injective (fun p : Pm n => (p : Fin n → Fin n)) :=
    fun _ _ e => Equiv.ext fun i => congrFun e i
  have hs (h k : Whole n) :
      (∑ f ∈ S, cj (feature T f h) * feature T f k) =
        if h = k then cj D * D else 0 := by
    dsimp only [S]
    rw [Finset.sum_image (fun _ _ _ _ e => hinj e)]
    rw [Finset.sum_eq_single h.1]
    · by_cases e : h = k
      · subst k
        simp [feature_perm T ht, D]
      · have e' : h.1 ≠ k.1 := fun t => e (Subtype.ext t)
        simp [feature_perm T ht, e, e']
    · intro b _ hb
      simp [feature_perm T ht, hb]
    · simp
  have filterSum (w : (Fin n → Fin n) → ℂ) :
      (∑ f, if f ∈ S then w f else 0) = ∑ f ∈ S, w f := by
    have e : Finset.univ.filter (fun f : Fin n → Fin n => f ∈ S) = S := by
      ext f
      simp
    rw [← Finset.sum_filter, e]
  have split (h k : Whole n) :
      (∑ f, cj (feature T f h) * feature T f k) =
      (∑ f ∈ S, cj (feature T f h) * feature T f k) +
        ∑ f, cj (Z f h) * Z f k := by
    rw [← filterSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : f ∈ S <;> simp [Z, hf]
  have factor :
      orbitGram ⊤ (Tᴴ * T) - (Tᴴ * T).det • (1 : Matrix (Whole n) (Whole n) ℂ) =
        Zᴴ * Z := by
    apply Matrix.ext
    intro h k
    rw [Matrix.sub_apply, gram_features, split, hs, hd]
    by_cases e : h = k <;>
      simp [e, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, cj]
  rw [factor]
  exact psd_gram Z

/-- The permutations with four moving points and square equal to the identity. -/
def doubleTranspositions (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun d =>
    (Finset.univ.filter fun i => d i ≠ i).card = 4 ∧ ∀ i, d (d i) = i

def rightShiftMatrix {n : ℕ} (d : Equiv.Perm (Fin n)) :
    Matrix (Whole n) (Whole n) ℂ :=
  fun h k => if k.1 = d * h.1 then 1 else 0

def signDiagonal (n : ℕ) : Matrix (Whole n) (Whole n) ℂ :=
  Matrix.diagonal fun h => ((Equiv.Perm.sign h.1 : ℤ) : ℂ)

namespace PS4AnalyticAux

def sgn {n : ℕ} (g : Pm n) : ℂ := ((Equiv.Perm.sign g : ℤ) : ℂ)

@[simp] theorem sgn_one (n : ℕ) : sgn (1 : Pm n) = 1 := by simp [sgn]

theorem sgn_mul {n : ℕ} (p q : Pm n) : sgn (p * q) = sgn p * sgn q := by
  simp [sgn]

theorem sign_cases {n : ℕ} (p : Pm n) :
    Equiv.Perm.sign p = 1 ∨ Equiv.Perm.sign p = -1 := by
  first
  | exact Int.units_eq_one_or _
  | exact?

theorem sgn_sq {n : ℕ} (p : Pm n) : sgn p * sgn p = 1 := by
  rcases sign_cases p with h | h <;> simp [sgn, h]

theorem sgn_inv {n : ℕ} (p : Pm n) : sgn p⁻¹ = sgn p := by
  rcases sign_cases p with h | h <;> simp [sgn, h]

def invertEquiv (G : Type*) [Group G] : G ≃ G where
  toFun g := g⁻¹
  invFun g := g⁻¹
  left_inv := inv_inv
  right_inv := inv_inv

theorem colWeight_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (g : Pm n) :
    (∏ i, A (g i) i) = rowWeight A g⁻¹ := by
  unfold rowWeight
  exact Fintype.prod_equiv g (fun i => A (g i) i) (fun i => A i (g⁻¹ i))
    (fun i => by simp)

theorem weighted_col_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (s : Pm n → ℂ) (hs : ∀ g, s g⁻¹ = s g) :
    (∑ g, s g * ∏ i, A (g i) i) = ∑ g, s g * rowWeight A g := by
  calc
    _ = ∑ g : Pm n, (fun p => s p * rowWeight A p) g⁻¹ := by
      apply Finset.sum_congr rfl
      intro g _
      dsimp only
      rw [colWeight_eq, hs]
    _ = _ := Fintype.sum_equiv (invertEquiv (Pm n)) _ _ fun _ => rfl

theorem per_row {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    permanent A = ∑ g, rowWeight A g :=
  Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem det_row {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.det = ∑ g, sgn g * rowWeight A g := by
  first
  | simpa [sgn, rowWeight, Units.smul_def, zsmul_eq_mul] using Matrix.det_apply' A
  | rw [Matrix.det_apply]
    calc
      _ = ∑ g : Pm n, sgn g * ∏ i, A (g i) i := by
        apply Finset.sum_congr rfl
        intro g _
        simp [sgn, Units.smul_def, zsmul_eq_mul]
      _ = _ := weighted_col_sum A sgn sgn_inv

def reg {n : ℕ} (f : Pm n → ℂ) : Matrix (Whole n) (Whole n) ℂ :=
  ∑ g, f g • rightShiftMatrix g

theorem reg_entry {n : ℕ} (f : Pm n → ℂ) (h k : Whole n) :
    reg f h k = f (k.1 * h.1⁻¹) := by
  classical
  have he (d : Pm n) : k.1 = d * h.1 ↔ d = k.1 * h.1⁻¹ := by
    constructor
    · intro e
      simp [e, mul_assoc]
    · intro e
      simp [e, mul_assoc]
  simp [reg, Matrix.sum_apply, Matrix.smul_apply, rightShiftMatrix, he,
    smul_eq_mul, mul_ite]

theorem gram_reg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    orbitGram ⊤ A = reg (rowWeight A) := by
  apply Matrix.ext
  intro h k
  rw [gram_entry, reg_entry]
  unfold rowWeight
  exact Fintype.prod_equiv h.1 (fun i => A (h.1 i) (k.1 i))
    (fun i => A i ((k.1 * h.1⁻¹) i)) (fun i => by simp [Equiv.Perm.mul_apply])

@[simp] theorem shift_one (n : ℕ) :
    rightShiftMatrix (1 : Pm n) = 1 := by
  classical
  apply Matrix.ext
  intro h k
  have he : k.1 = h.1 ↔ h = k := ⟨fun e => Subtype.ext e.symm, fun e => by rw [e]⟩
  simp [rightShiftMatrix, Matrix.one_apply, he]

theorem shift_mul {n : ℕ} (d e : Pm n) :
    rightShiftMatrix d * rightShiftMatrix e = rightShiftMatrix (e * d) := by
  classical
  apply Matrix.ext
  intro h k
  let a : Whole n := ⟨d * h.1, by trivial⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [a, rightShiftMatrix, mul_assoc]
  · intro b _ hb
    have hne : b.1 ≠ d * h.1 := fun t => hb (Subtype.ext t)
    simp [rightShiftMatrix, hne]
  · simp

theorem shift_transpose {n : ℕ} (g : Pm n) :
    (rightShiftMatrix g)ᵀ = rightShiftMatrix g⁻¹ := by
  apply Matrix.ext
  intro h k
  have e : h.1 = g * k.1 ↔ k.1 = g⁻¹ * h.1 := by
    constructor <;> intro he <;> simp [he, ← mul_assoc]
  simp [rightShiftMatrix, Matrix.transpose_apply, e]

theorem shift_adjoint {n : ℕ} (g : Pm n) :
    (rightShiftMatrix g)ᴴ = rightShiftMatrix g⁻¹ := by
  rw [← shift_transpose]
  apply Matrix.ext
  intro h k
  by_cases he : h.1 = g * k.1 <;>
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, rightShiftMatrix, he]

theorem sign_adjoint (n : ℕ) : (signDiagonal n)ᴴ = signDiagonal n := by
  classical
  apply Matrix.ext
  intro h k
  by_cases e : h = k
  · subst k
    simp [signDiagonal, Matrix.conjTranspose_apply]
  · simp [signDiagonal, Matrix.conjTranspose_apply, Matrix.diagonal_apply, e, Ne.symm e]

theorem sign_shift {n : ℕ} (d : Pm n) :
    signDiagonal n * rightShiftMatrix d * signDiagonal n = sgn d • rightShiftMatrix d := by
  classical
  apply Matrix.ext
  intro h k
  change ((Matrix.diagonal (fun a : Whole n => sgn a.1) * rightShiftMatrix d) *
    Matrix.diagonal (fun a : Whole n => sgn a.1)) h k = _
  by_cases e : k.1 = d * h.1
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      smul_eq_mul, rightShiftMatrix, e, ↓reduceIte, sgn_mul, mul_one]
    linear_combination (sgn d) * sgn_sq h.1
  · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      rightShiftMatrix, e]

theorem sign_square (n : ℕ) : signDiagonal n * signDiagonal n = 1 := by
  simpa using sign_shift (1 : Pm n)

abbrev twoPairs {n : ℕ} (g : Pm n) : Prop :=
  (Finset.univ.filter fun i => g i ≠ i).card = 4 ∧ ∀ i, g (g i) = i

@[simp] theorem mem_double {n : ℕ} (g : Pm n) :
    g ∈ doubleTranspositions n ↔ twoPairs g := by
  simp [doubleTranspositions]

def offParity {n : ℕ} (g : Pm n) : ℤ :=
  ∏ i, if g i = i then 1 else -1

/-- A permutation of a list is built by moving its first element and then
permuting the tail. The integer records the sign without evaluating a
noncomputable permutation-sign implementation. -/
def swapWords {α : Type*} [DecidableEq α] :
    List α → List (Equiv.Perm α × ℤ)
  | [] => [(1, 1)]
  | i :: l =>
    (i :: l).flatMap fun j =>
      (swapWords l).map fun w =>
        (Equiv.swap i j * w.1, (if i = j then 1 else -1) * w.2)

theorem swap_sign_int {α : Type*} [Fintype α] [DecidableEq α] (i j : α) :
    (Equiv.Perm.sign (Equiv.swap i j) : ℤ) = if i = j then 1 else -1 := by
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Equiv.Perm.sign_swap h]

theorem mem_swapWords {α : Type*} [Fintype α] [DecidableEq α]
    (l : List α) (p : Equiv.Perm α) (hf : ∀ k, k ∉ l → p k = k) :
    (p, (Equiv.Perm.sign p : ℤ)) ∈ swapWords l := by
  induction l generalizing p with
  | nil =>
    have he : p = 1 := Equiv.ext fun k => hf k (by simp)
    simp [he, swapWords]
  | cons i l ih =>
    have hpi : p i ∈ i :: l := by
      by_contra hn
      have hh : p i = i := p.injective (hf _ hn)
      exact hn (by simp [hh])
    let q : Equiv.Perm α := Equiv.swap i (p i) * p
    have hq : ∀ k, k ∉ l → q k = k := by
      intro k hk
      by_cases he : k = i
      · subst k
        simp [q, Equiv.Perm.mul_apply]
      · have hn : k ∉ i :: l := by simp [he, hk]
        have hj : k ≠ p i := fun t => hn (t ▸ hpi)
        simp [q, Equiv.Perm.mul_apply, hf k hn, Equiv.swap_apply_def, he, hj]
    have hrec : Equiv.swap i (p i) * q = p := by
      apply Equiv.ext
      intro k
      simp [q, Equiv.Perm.mul_apply]
    apply List.mem_flatMap.mpr
    refine ⟨p i, hpi, List.mem_map.mpr ⟨(q, (Equiv.Perm.sign q : ℤ)), ih q hq, ?_⟩⟩
    apply Prod.ext
    · exact hrec
    · calc
        (if i = p i then (1 : ℤ) else -1) * (Equiv.Perm.sign q : ℤ) =
            (Equiv.Perm.sign (Equiv.swap i (p i) * q) : ℤ) := by
              rw [← swap_sign_int i (p i), ← Units.val_mul, ← map_mul]
        _ = _ := by rw [hrec]

def smallClassCheck {n : ℕ} (w : Pm n × ℤ) : Bool :=
  decide ((w.2 * offParity w.1 =
      if (∀ i, w.1 i = i) ∨ twoPairs w.1 then (1 : ℤ) else -1) ∧
    (twoPairs w.1 → ∀ i, w.1 i ≠ i))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem smallClassTable (n : ℕ) (hn : n ≤ 4) :
    (swapWords (List.finRange n)).all smallClassCheck = true := by
  interval_cases n <;> decide

theorem smallClass {n : ℕ} (hn : n ≤ 4) (g : Pm n) :
    ((Equiv.Perm.sign g : ℤ) * offParity g =
      if (∀ i, g i = i) ∨ twoPairs g then (1 : ℤ) else -1) ∧
    (twoPairs g → ∀ i, g i ≠ i) := by
  have hm := mem_swapWords (List.finRange n) g (by simp)
  have h := List.all_eq_true.mp (smallClassTable n hn) _ hm
  simpa only [smallClassCheck, decide_eq_true_eq] using h

def complement {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := (2 : ℂ) • Matrix.diagonal A.diag - A

theorem weight_complement {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (g : Pm n) :
    rowWeight (complement A) g = (offParity g : ℂ) * rowWeight A g := by
  classical
  have hc : (offParity g : ℂ) =
      ∏ i, if g i = i then (1 : ℂ) else -1 := by
    change Int.castRingHom ℂ (∏ i, if g i = i then (1 : ℤ) else -1) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> simp
  unfold rowWeight
  rw [hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases e : g i = i
  · simp [complement, Matrix.diag, Matrix.smul_apply, smul_eq_mul, e] <;> ring
  · simp [complement, Matrix.diagonal_apply, Matrix.smul_apply, e, Ne.symm e]

theorem signed_complement {n : ℕ} (hn : n ≤ 4)
    (A : Matrix (Fin n) (Fin n) ℂ) (g : Pm n) :
    sgn g * rowWeight (complement A) g =
      (if g = 1 ∨ g ∈ doubleTranspositions n then (1 : ℂ) else -1) *
        rowWeight A g := by
  classical
  have id_iff : (∀ i, g i = i) ↔ g = 1 :=
    ⟨fun h => Equiv.ext h, fun h => by simp [h]⟩
  have h : (Equiv.Perm.sign g : ℤ) * offParity g =
      if g = 1 ∨ g ∈ doubleTranspositions n then 1 else -1 := by
    simpa only [id_iff, mem_double] using (smallClass hn g).1
  rw [weight_complement, ← mul_assoc]
  congr 1
  by_cases e : g = 1 ∨ g ∈ doubleTranspositions n <;>
    simp only [e, if_true, if_false] at h ⊢ <;>
    change ((Equiv.Perm.sign g : ℤ) : ℂ) * (offParity g : ℂ) = _ <;>
    exact_mod_cast h

theorem weight_involution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (g : Pm n) (hg : ∀ i, g (g i) = i) : permWeight A g = rowWeight A g := by
  first
  | rfl
  | change (∏ i, A (g i) i) = ∏ i, A i (g i)
    simpa only [hg] using g.prod_comp (fun i => A i (g i))

theorem top_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    permanent A • (1 : Matrix (Whole n) (Whole n) ℂ) - orbitGram ⊤ A =
      ∑ g, rowWeight A g • (1 - rightShiftMatrix g) := by
  rw [per_row, gram_reg]
  simp only [reg, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]

theorem signed_bottom_sum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    signDiagonal n * (orbitGram ⊤ B - B.det • 1) * signDiagonal n =
      ∑ g, (sgn g * rowWeight B g) • (rightShiftMatrix g - 1) := by
  classical
  rw [gram_reg, det_row]
  simp only [reg, Finset.sum_smul, ← Finset.sum_sub_distrib,
    Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    sign_shift, sign_square, smul_smul, smul_sub, mul_comm]

end PS4AnalyticAux

theorem complement_identity_le4 {n : ℕ} (hn : n ≤ 4)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    permanent A • (1 : Matrix (Whole n) (Whole n) ℂ) - orbitGram ⊤ A =
      signDiagonal n *
        (orbitGram ⊤ ((2 : ℂ) • Matrix.diagonal A.diag - A) -
          ((2 : ℂ) • Matrix.diagonal A.diag - A).det • 1) *
        signDiagonal n +
      (2 : ℂ) • ∑ d ∈ doubleTranspositions n,
        permWeight A d • (1 - rightShiftMatrix d) := by
  classical
  change _ = signDiagonal n *
    (orbitGram ⊤ (complement A) - (complement A).det • 1) * signDiagonal n + _
  rw [top_sum, signed_bottom_sum]
  have corr :
      (2 : ℂ) • ∑ d ∈ doubleTranspositions n, permWeight A d • (1 - rightShiftMatrix d) =
      ∑ d : Pm n, if d ∈ doubleTranspositions n then
        (2 : ℂ) • (rowWeight A d • (1 - rightShiftMatrix d)) else 0 := by
    have he : Finset.univ.filter (fun d : Pm n => d ∈ doubleTranspositions n) =
        doubleTranspositions n := by ext d; simp
    rw [Finset.smul_sum, ← Finset.sum_filter, he]
    apply Finset.sum_congr rfl
    intro d hd
    rw [weight_involution A d ((mem_double d).mp hd).2]
  rw [corr, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  rw [signed_complement hn A g]
  by_cases h1 : g = 1
  · subst g
    simp
  · have hm : rightShiftMatrix g - 1 = -(1 - rightShiftMatrix g) := by abel
    rw [hm]
    by_cases hd : g ∈ doubleTranspositions n
    · simp only [h1, hd, or_true, ↓reduceIte, one_mul, smul_neg, two_smul]
      abel
    · simp only [h1, hd, or_self, ↓reduceIte, add_zero, neg_mul, one_mul, neg_smul, smul_neg, neg_neg]

namespace PS4AnalyticAux

theorem psd_sum {α ι : Type*} [Fintype ι] (s : Finset α)
    (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    first
    | simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
    | simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun b hb => hf b (by simp [hb]))

theorem psd_compress {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (X : Matrix ι κ ℂ) :
    (Xᴴ * M * X).PosSemidef := by
  first
  | exact hM.conjTranspose_mul_mul_same X
  | exact?

theorem psd_square_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (z : ℂ) :
    ((cj z * z) • M).PosSemidef := by
  let X : Matrix ι ι ℂ := z • 1
  have hx : Xᴴ = cj z • (1 : Matrix ι ι ℂ) := by
    apply Matrix.ext
    intro i j
    by_cases e : i = j <;>
      simp [X, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        e, Ne.symm, smul_eq_mul, cj, eq_comm]
  have he : Xᴴ * M * X = (cj z * z) • M := by
    rw [hx]
    change (cj z • (1 : Matrix ι ι ℂ)) * M * (z • 1) = _
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, mul_comm]
  rw [← he]
  exact psd_compress hM X

theorem psd_real_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (r : ℝ) (hr : 0 ≤ r) :
    ((r : ℂ) • M).PosSemidef := by
  have e : cj (↑(Real.sqrt r) : ℂ) * ↑(Real.sqrt r) = (r : ℂ) := by
    have hc : cj (↑(Real.sqrt r) : ℂ) = ↑(Real.sqrt r) := by simp [cj]
    rw [hc]
    exact_mod_cast (show Real.sqrt r * Real.sqrt r = r by
      simpa only [pow_two] using Real.sq_sqrt hr)
  simpa only [e] using psd_square_scale hM (↑(Real.sqrt r) : ℂ)

theorem gap_shift_psd {n : ℕ} (d : Pm n) (h₂ : d * d = 1) :
    (1 - rightShiftMatrix d).PosSemidef := by
  classical
  have hi : d⁻¹ = d := by
    calc
      d⁻¹ = d⁻¹ * 1 := (mul_one _).symm
      _ = d⁻¹ * (d * d) := by rw [h₂]
      _ = d := by simp [← mul_assoc]
  let X := (1 : Matrix (Whole n) (Whole n) ℂ) - rightShiftMatrix d
  have hXX : Xᴴ * X = X + X := by
    simp only [X, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, shift_adjoint,
      hi, sub_mul, mul_sub, one_mul, mul_one, shift_mul, h₂, shift_one]
    abel
  have e : ((↑(1 / 2 : ℝ) : ℂ) • (Xᴴ * X)) = X := by
    rw [hXX, ← two_smul ℂ X, smul_smul]
    norm_num
  change X.PosSemidef
  rw [← e]
  exact psd_real_scale (psd_gram X) _ (by norm_num)

theorem double_weight_square {n : ℕ} (hn : n ≤ 4)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (g : Pm n) (hg : g ∈ doubleTranspositions n) :
    ∃ z : ℂ, permWeight A g = cj z * z := by
  classical
  have hp := (mem_double g).mp hg
  have hi := hp.2
  have hnfix := (smallClass hn g).2 hp
  let t (i : Fin n) := if i < g i then A i (g i) else 1
  have ha (i j : Fin n) : cj (A j i) = A i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) (show Aᴴ = A from hA)
  have hf (i : Fin n) : A i (g i) = t i * cj (t (g i)) := by
    by_cases h : i < g i
    · have hh : ¬ g i < i := not_lt_of_ge h.le
      simp [t, hi, h, hh]
    · have hh : g i < i := lt_of_le_of_ne (le_of_not_gt h) (hnfix i)
      simp [t, hi, h, hh, ha]
  have hc : (∏ i, cj (t (g i))) = cj (∏ i, t i) := by
    rw [map_prod]
    exact Fintype.prod_equiv g (fun i => cj (t (g i))) (fun i => cj (t i)) fun _ => rfl
  refine ⟨∏ i, t i, ?_⟩
  rw [weight_involution A g hi]
  unfold rowWeight
  calc
    (∏ i, A i (g i)) = ∏ i, t i * cj (t (g i)) :=
      Finset.prod_congr rfl fun i _ => hf i
    _ = _ := by rw [Finset.prod_mul_distrib, hc, mul_comm]

end PS4AnalyticAux

theorem posSemidef_of_complement_posSemidef {n : ℕ} (hn : n ≤ 4)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hB : ((2 : ℂ) • Matrix.diagonal A.diag - A).PosSemidef) :
    (permanent A • (1 : Matrix (Whole n) (Whole n) ℂ) -
      orbitGram ⊤ A).PosSemidef := by
  rw [complement_identity_le4 hn A]
  have hfirst := psd_compress (orbitGram_sub_det_posSemidef hB) (signDiagonal n)
  rw [sign_adjoint] at hfirst
  have hsum :
      (∑ d ∈ doubleTranspositions n, permWeight A d • (1 - rightShiftMatrix d)).PosSemidef := by
    apply psd_sum
    intro d hd
    obtain ⟨z, hz⟩ := double_weight_square hn hA.isHermitian d hd
    have h₂ : d * d = 1 := Equiv.ext ((mem_double d).mp hd).2
    rw [hz]
    exact psd_square_scale (gap_shift_psd d h₂) z
  have h2 : ((2 : ℂ) • ∑ d ∈ doubleTranspositions n, permWeight A d • (1 - rightShiftMatrix d)).PosSemidef := by
    simpa only [Complex.ofReal_ofNat] using psd_real_scale hsum 2 (by norm_num)
  exact hfirst.add h2

def fourierBlock {n : ℕ} {ι : Type*} (ρ : Equiv.Perm (Fin n) → Matrix ι ι ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix ι ι ℂ :=
  ∑ g, permWeight A g • ρ g

namespace PS4AnalyticAux

theorem psd_transposed {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (h : M.PosSemidef) : Mᵀ.PosSemidef := by
  first
  | exact h.transpose
  | exact Matrix.posSemidef_transpose_iff.mpr h
  | exact?

theorem reg_weights {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    reg (permWeight A) = orbitGram ⊤ A ∨ reg (permWeight A) = (orbitGram ⊤ A)ᵀ := by
  rw [gram_reg]
  first
  | exact Or.inl rfl
  | right
    apply Matrix.ext
    intro h k
    rw [Matrix.transpose_apply, reg_entry, reg_entry]
    simpa using colWeight_eq A (k.1 * h.1⁻¹)

def coefficientMatrix {n : ℕ} {ι : Type*} (ρ : Pm n → Matrix ι ι ℂ) (l : ι) :
    Matrix (Whole n) ι ℂ := fun h i => ρ h.1 i l

def compressSum {n : ℕ} {ι : Type*} [Fintype ι] (ρ : Pm n → Matrix ι ι ℂ)
    (M : Matrix (Whole n) (Whole n) ℂ) : Matrix ι ι ℂ :=
  ∑ l, (coefficientMatrix ρ l)ᴴ * M * coefficientMatrix ρ l

theorem compress_shift {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Pm n →* Matrix ι ι ℂ) (hρ : ∀ g, ρ g * (ρ g)ᴴ = 1) (d : Pm n) :
    compressSum ρ (rightShiftMatrix d) =
      (Fintype.card (Whole n) : ℂ) • (ρ d)ᵀ := by
  classical
  have hrow (h : Whole n) (l j : ι) :
      (rightShiftMatrix d * coefficientMatrix ρ l) h j = ρ (d * h.1) j l := by
    let a : Whole n := ⟨d * h.1, by trivial⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [a, rightShiftMatrix, coefficientMatrix]
    · intro b _ hb
      have hn : b.1 ≠ d * h.1 := fun e => hb (Subtype.ext e)
      simp [rightShiftMatrix, hn]
    · simp
  apply Matrix.ext
  intro i j
  have hcoef (h : Whole n) :
      (∑ l, cj (ρ h.1 i l) * ρ (d * h.1) j l) = ρ d j i := by
    have e : ρ (d * h.1) * (ρ h.1)ᴴ = ρ d := by
      rw [map_mul, Matrix.mul_assoc, hρ, Matrix.mul_one]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, cj, mul_comm] using
      congrArg (fun M : Matrix ι ι ℂ => M j i) e
  calc
    compressSum ρ (rightShiftMatrix d) i j =
        ∑ l, ∑ h : Whole n, cj (ρ h.1 i l) * ρ (d * h.1) j l := by
      simp only [compressSum, Matrix.sum_apply, Matrix.mul_assoc]
      apply Finset.sum_congr rfl
      intro l _
      rw [Matrix.mul_apply]
      simp only [hrow, Matrix.conjTranspose_apply, coefficientMatrix, cj,
        starRingEnd_apply]
    _ = ∑ h : Whole n, ∑ l, cj (ρ h.1 i l) * ρ (d * h.1) j l := Finset.sum_comm
    _ = _ := by
      simp_rw [hcoef]
      simp [Matrix.smul_apply, smul_eq_mul]

theorem fourier_of_reg_psd {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Pm n →* Matrix ι ι ℂ) (hρ : ∀ g, ρ g * (ρ g)ᴴ = 1)
    (f : Pm n → ℂ) (hf : (reg f).PosSemidef) :
    (∑ d, f d • ρ d).PosSemidef := by
  classical
  have hC : (compressSum ρ (reg f)).PosSemidef := by
    apply psd_sum
    intro l _
    exact psd_compress hf _
  have hlin :
      compressSum ρ (reg f) = ∑ d, f d • compressSum ρ (rightShiftMatrix d) := by
    simp only [compressSum, reg, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    exact Finset.sum_comm
  have he : compressSum ρ (reg f) =
      (Fintype.card (Whole n) : ℂ) • (∑ d, f d • ρ d)ᵀ := by
    rw [hlin]
    simp_rw [compress_shift ρ hρ]
    apply Matrix.ext
    intro i j
    simp [Matrix.sum_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm]
  rw [he] at hC
  let r : ℝ := Fintype.card (Whole n)
  have hr : 0 < r := by
    change 0 < (Fintype.card (Whole n) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Whole n))
  have hcancel : ((r⁻¹ : ℝ) : ℂ) * (Fintype.card (Whole n) : ℂ) = 1 := by
    change ((r⁻¹ : ℝ) : ℂ) * ↑(Fintype.card (Whole n)) = 1
    exact_mod_cast (show r⁻¹ * (Fintype.card (Whole n) : ℝ) = 1 from
      inv_mul_cancel₀ hr.ne')
  have hh := psd_real_scale hC r⁻¹ (inv_nonneg.mpr hr.le)
  rw [smul_smul, hcancel, one_smul] at hh
  simpa using psd_transposed hh

def atIdentity {n : ℕ} (a : ℂ) (d : Pm n) : ℂ := if d = 1 then a else 0

theorem sum_atIdentity {n : ℕ} {ι : Type*} (a : ℂ) (F : Pm n → Matrix ι ι ℂ) :
    (∑ d, atIdentity a d • F d) = a • F 1 := by
  classical
  rw [Finset.sum_eq_single (1 : Pm n)]
  · simp [atIdentity]
  · intro b _ hb
    simp [atIdentity, hb]
  · simp

end PS4AnalyticAux

theorem fourierBlock_le_of_orbitGram_le {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Pm n →* Matrix ι ι ℂ) (hρ : ∀ g, ρ g * (ρ g)ᴴ = 1)
    {A : Matrix (Fin n) (Fin n) ℂ} {a : ℂ}
    (h : (a • (1 : Matrix (Whole n) (Whole n) ℂ) - orbitGram ⊤ A).PosSemidef) :
    (a • 1 - fourierBlock ρ A).PosSemidef := by
  classical
  have hreg : (a • (1 : Matrix (Whole n) (Whole n) ℂ) - reg (permWeight A)).PosSemidef := by
    rcases reg_weights A with e | e
    · rwa [e]
    · rw [e]
      simpa using psd_transposed h
  let f : Pm n → ℂ := fun d => atIdentity a d - permWeight A d
  have hf : (reg f).PosSemidef := by
    simpa only [reg, f, sub_smul, Finset.sum_sub_distrib, sum_atIdentity, shift_one]
      using hreg
  simpa only [f, sub_smul, Finset.sum_sub_distrib, sum_atIdentity, map_one, fourierBlock]
    using fourier_of_reg_psd ρ hρ f hf

theorem fourierBlock_sub_det_posSemidef {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Pm n →* Matrix ι ι ℂ) (hρ : ∀ g, ρ g * (ρ g)ᴴ = 1)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    (fourierBlock ρ A - A.det • 1).PosSemidef := by
  classical
  have h := orbitGram_sub_det_posSemidef hA
  have hreg : (reg (permWeight A) - A.det • 1).PosSemidef := by
    rcases reg_weights A with e | e
    · rwa [e]
    · rw [e]
      simpa using psd_transposed h
  let f : Pm n → ℂ := fun d => permWeight A d - atIdentity A.det d
  have hf : (reg f).PosSemidef := by
    simpa only [reg, f, sub_smul, Finset.sum_sub_distrib, sum_atIdentity, shift_one]
      using hreg
  simpa only [f, sub_smul, Finset.sum_sub_distrib, sum_atIdentity, map_one, fourierBlock]
    using fourier_of_reg_psd ρ hρ f hf

theorem fourierBlock_le_of_complement_posSemidef {n : ℕ} (hn : n ≤ 4)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Pm n →* Matrix ι ι ℂ) (hρ : ∀ g, ρ g * (ρ g)ᴴ = 1)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hB : ((2 : ℂ) • Matrix.diagonal A.diag - A).PosSemidef) :
    (permanent A • 1 - fourierBlock ρ A).PosSemidef :=
  fourierBlock_le_of_orbitGram_le ρ hρ (posSemidef_of_complement_posSemidef hn hA hB)

def trivialRep (n : ℕ) : Pm n →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (one_mul _).symm

def signRep (n : ℕ) : Pm n →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := sgn g • 1
  map_one' := by simp
  map_mul' g h := by
    simp [sgn_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

namespace PS4AnalyticAux

theorem weighted_perm_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (s : Pm n → ℂ) (hs : ∀ g, s g⁻¹ = s g) :
    (∑ g, s g * permWeight A g) = ∑ g, s g * rowWeight A g := by
  first
  | rfl
  | exact weighted_col_sum A s hs

end PS4AnalyticAux

theorem fourierBlock_trivial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    fourierBlock (trivialRep n) A = permanent A • 1 := by
  classical
  change (∑ g : Pm n, permWeight A g • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = _
  rw [← Finset.sum_smul, per_row]
  have he := weighted_perm_sum A (fun _ => 1) (fun _ => rfl)
  simpa using congrArg (fun z : ℂ => z • (1 : Matrix (Fin 1) (Fin 1) ℂ)) he

theorem fourierBlock_sign {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    fourierBlock (signRep n) A = A.det • 1 := by
  classical
  change (∑ g : Pm n, permWeight A g • (sgn g • (1 : Matrix (Fin 1) (Fin 1) ℂ))) = _
  simp_rw [smul_smul]
  rw [← Finset.sum_smul, det_row]
  have he := weighted_perm_sum A sgn sgn_inv
  simpa only [mul_comm] using
    congrArg (fun z : ℂ => z • (1 : Matrix (Fin 1) (Fin 1) ℂ)) he

theorem fourierBlock_sign_le_permanent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) :
    (permanent A • 1 - fourierBlock (signRep n) A).PosSemidef := by
  have hu (g : Pm n) :
      trivialRep n g * (trivialRep n g)ᴴ = 1 := by
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ = 1
    simp
  simpa only [fourierBlock_sign, fourierBlock_trivial] using
    fourierBlock_sub_det_posSemidef (trivialRep n) hu hA

end LiebSolvable
