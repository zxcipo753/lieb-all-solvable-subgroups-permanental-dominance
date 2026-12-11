module

public import LiebSolvable.LiebCore
public import LiebSolvable.LiebBaselines
public import LiebSolvable.PS4Analytic

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section
namespace LiebSolvable

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
abbrev MatN (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def onesMat (n : ℕ) : MatN n := Matrix.of fun _ _ => 1

def coordRep (n : ℕ) : PermN n →* MatN n where
  toFun g := Matrix.of fun i j => if g j = i then 1 else 0
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]
  map_mul' g h := by
    ext i j
    change (if g (h j) = i then (1 : ℂ) else 0) =
      ∑ k, (if g k = i then 1 else 0) * (if h j = k then 1 else 0)
    simp [mul_ite]

theorem coord_adj {n : ℕ} (g : PermN n) :
    (coordRep n g)ᴴ = coordRep n g⁻¹ := by
  ext i j
  by_cases h : g i = j
  · have h' : g.symm j = i := by rw [← h, Equiv.symm_apply_apply]
    simp [coordRep, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.Perm.inv_def, h, h']
  · have h' : g.symm j ≠ i := fun e => h (by rw [← e, Equiv.apply_symm_apply])
    simp [coordRep, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.Perm.inv_def, h, h']

theorem ones_coord {n : ℕ} (g : PermN n) :
    onesMat n * coordRep n g = onesMat n := by
  ext i j
  change (∑ k, (1 : ℂ) * (if g j = k then 1 else 0)) = 1
  simp

theorem coord_ones {n : ℕ} (g : PermN n) :
    coordRep n g * onesMat n = onesMat n := by
  ext i j
  change (∑ k, (if g k = i then (1 : ℂ) else 0) * 1) = 1
  rw [Finset.sum_eq_single (g.symm i)]
  · simp
  · intro k _ hk
    have h : g k ≠ i := fun e => hk (g.injective (e.trans (g.apply_symm_apply i).symm))
    simp [h]
  · simp

theorem frame_comm {n d : ℕ} (V : Matrix (Fin n) (Fin d) ℂ)
    (c : ℂ) (hV : V * Vᴴ = 1 - c • onesMat n) (g : PermN n) :
    (V * Vᴴ) * coordRep n g = coordRep n g * (V * Vᴴ) := by
  rw [hV]
  simp [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, ones_coord, coord_ones]

def frameRep {n d : ℕ} (V : Matrix (Fin n) (Fin d) ℂ)
    (c : ℂ) (ho : Vᴴ * V = 1) (hp : V * Vᴴ = 1 - c • onesMat n) :
    PermN n →* MatN d where
  toFun g := Vᴴ * coordRep n g * V
  map_one' := by simp [ho]
  map_mul' g h := by
    have e : (V * Vᴴ) * (coordRep n h * V) = coordRep n h * V := by
      calc
        _ = (coordRep n h * (V * Vᴴ)) * V := by
          rw [← Matrix.mul_assoc, frame_comm V c hp]
        _ = _ := by simp [Matrix.mul_assoc, ho]
    symm
    calc
      (Vᴴ * coordRep n g * V) * (Vᴴ * coordRep n h * V) =
          (Vᴴ * coordRep n g) * ((V * Vᴴ) * (coordRep n h * V)) := by
            simp only [Matrix.mul_assoc]
      _ = Vᴴ * coordRep n (g * h) * V := by
            rw [e, map_mul]
            simp only [Matrix.mul_assoc]

theorem frame_adj {n d : ℕ} (V : Matrix (Fin n) (Fin d) ℂ)
    (c : ℂ) (ho hp) (g : PermN n) :
    (frameRep V c ho hp g)ᴴ = frameRep V c ho hp g⁻¹ := by
  change (Vᴴ * coordRep n g * V)ᴴ = Vᴴ * coordRep n g⁻¹ * V
  simp [coord_adj, Matrix.mul_assoc]

def fixedTrace {n : ℕ} (g : PermN n) : ℂ :=
  ∑ i, if g i = i then 1 else 0

theorem frame_trace {n d : ℕ} (V : Matrix (Fin n) (Fin d) ℂ)
    (c : ℂ) (ho hp) (g : PermN n) :
    (frameRep V c ho hp g).trace = fixedTrace g - c * (n : ℂ) := by
  calc
    (Vᴴ * coordRep n g * V).trace = (V * (Vᴴ * coordRep n g)).trace :=
      Matrix.trace_mul_comm _ _
    _ = ((1 - c • onesMat n) * coordRep n g).trace := by
      rw [← Matrix.mul_assoc, hp]
    _ = _ := by
      rw [sub_mul, one_mul, Matrix.smul_mul, ones_coord, Matrix.trace_sub, Matrix.trace_smul]
      simp [onesMat, fixedTrace, coordRep, Matrix.trace, Matrix.diag, mul_comm]

def a21 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) / 2
def b21 : ℂ := ((Real.sqrt 6 : ℝ) : ℂ) / 6

theorem a21_sq : a21 ^ 2 = (1 / 2 : ℂ) := by
  have h : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  norm_num [a21, div_pow, h]

theorem b21_sq : b21 ^ 2 = (1 / 6 : ℂ) := by
  have h : (((Real.sqrt 6 : ℝ) : ℂ)) ^ 2 = 6 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  norm_num [b21, div_pow, h]

theorem a21_star : star a21 = a21 := by simp [a21]
theorem b21_star : star b21 = b21 := by simp [b21]

def v21 : Matrix (Fin 3) (Fin 2) ℂ :=
  ![![a21, b21], ![-a21, b21], ![0, -(2 * b21)]]

def v31 : Matrix (Fin 4) (Fin 3) ℂ :=
  ![![1 / 2, 1 / 2, 1 / 2],
    ![1 / 2, -(1 / 2), -(1 / 2)],
    ![-(1 / 2), 1 / 2, -(1 / 2)],
    ![-(1 / 2), -(1 / 2), 1 / 2]]

theorem v21_orth : v21ᴴ * v21 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [v21, a21_star, b21_star] <;>
    (try ring_nf) <;> (try norm_num [a21_sq, b21_sq])

theorem v21_proj : v21 * v21ᴴ = 1 - (1 / 3 : ℂ) • onesMat 3 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [onesMat, v21, a21_star, b21_star] <;>
    (try ring_nf) <;> (try norm_num [a21_sq, b21_sq])

theorem v31_orth : v31ᴴ * v31 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [v31]

theorem v31_proj : v31 * v31ᴴ = 1 - (1 / 4 : ℂ) • onesMat 4 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [onesMat, v31]

def std21Rep : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℂ :=
  frameRep v21 (1 / 3) v21_orth v21_proj

def std31Rep : Equiv.Perm (Fin 4) →* Matrix (Fin 3) (Fin 3) ℂ :=
  frameRep v31 (1 / 4) v31_orth v31_proj

/-- The colors of the six edges are the three pairs of opposite edges. -/
def edgeColor : Fin 4 → Fin 4 → Fin 3
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2
  | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 1
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 0
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 0 | 3, 3 => 0

def matchAct (g : PermN 4) (i : Fin 3) : Fin 3 :=
  edgeColor (g 0) (g i.succ)

theorem colors_on_distinct_edges :
    ∀ a b c d : Fin 4,
      let f : Fin 4 → Fin 4 := ![a, b, c, d]
      Function.Injective f → ∀ x y : Fin 4, x ≠ y →
        edgeColor (f 0) (f (edgeColor x y).succ) = edgeColor (f x) (f y) := by
  unfold Function.Injective
  decide

theorem edge_equivariant (g : PermN 4) (x y : Fin 4) (hxy : x ≠ y) :
    matchAct g (edgeColor x y) = edgeColor (g x) (g y) := by
  let f : Fin 4 → Fin 4 := ![g 0, g 1, g 2, g 3]
  have hf : f = ⇑g := by funext k; fin_cases k <;> rfl
  have h : Function.Injective f → ∀ u v : Fin 4, u ≠ v →
      edgeColor (f 0) (f (edgeColor u v).succ) = edgeColor (f u) (f v) :=
    colors_on_distinct_edges (g 0) (g 1) (g 2) (g 3)
  rw [hf] at h
  exact h g.injective x y hxy

theorem matchAct_one (i : Fin 3) : matchAct 1 i = i := by
  fin_cases i <;> rfl

theorem matchAct_mul (g h : PermN 4) (i : Fin 3) :
    matchAct (g * h) i = matchAct g (matchAct h i) :=
  (edge_equivariant g (h 0) (h i.succ) (h.injective.ne (Ne.symm (Fin.succ_ne_zero i)))).symm

def matchingPerm (g : PermN 4) : PermN 3 where
  toFun := matchAct g
  invFun := matchAct g⁻¹
  left_inv i := by rw [← matchAct_mul, inv_mul_cancel, matchAct_one]
  right_inv i := by rw [← matchAct_mul, mul_inv_cancel, matchAct_one]

def matchingHom : PermN 4 →* PermN 3 where
  toFun := matchingPerm
  map_one' := Equiv.ext matchAct_one
  map_mul' g h := Equiv.ext (matchAct_mul g h)

def match22Rep : Equiv.Perm (Fin 4) →* Matrix (Fin 2) (Fin 2) ℂ :=
  std21Rep.comp matchingHom

def permDet (n : ℕ) : PermN n →* ℂ where
  toFun g := (coordRep n g).det
  map_one' := by simp
  map_mul' g h := by simp

theorem permDet_eq_sign {n : ℕ} (g : PermN n) :
    permDet n g = ((Equiv.Perm.sign g : ℤ) : ℂ) := by
  change (coordRep n g).det = _
  rw [Matrix.det_apply, Finset.sum_eq_single g]
  · have hprod : (∏ i : Fin n, coordRep n g (g i) i) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [coordRep]
    rw [hprod, Units.smul_def, zsmul_eq_mul, mul_one]
  · intro σ _ hσ
    have hex : ∃ i : Fin n, g i ≠ σ i := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext fun i => (hall i).symm)
    obtain ⟨i, hi⟩ := hex
    have hprod : (∏ j : Fin n, coordRep n g (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coordRep, hi])
    rw [hprod, smul_zero]
  · intro hg; exact absurd (Finset.mem_univ g) hg

theorem permDet_adj {n : ℕ} (g : PermN n) :
    star (permDet n g) = permDet n g⁻¹ := by
  change star (coordRep n g).det = (coordRep n g⁻¹).det
  rw [← coord_adj]
  simp

def twist {n d : ℕ} (r : PermN n →* MatN d) : PermN n →* MatN d where
  toFun g := permDet n g • r g
  map_one' := by simp
  map_mul' g h := by
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

def stdSign211Rep : Equiv.Perm (Fin 4) →* Matrix (Fin 3) (Fin 3) ℂ :=
  twist std31Rep

theorem std21_adj (g : PermN 3) : (std21Rep g)ᴴ = std21Rep g⁻¹ :=
  frame_adj _ _ _ _ g

theorem std31_adj (g : PermN 4) : (std31Rep g)ᴴ = std31Rep g⁻¹ :=
  frame_adj _ _ _ _ g

theorem match22_adj (g : PermN 4) : (match22Rep g)ᴴ = match22Rep g⁻¹ := by
  simpa [match22Rep] using std21_adj (matchingHom g)

theorem twist_adj {n d : ℕ} (r : PermN n →* MatN d)
    (hr : ∀ g, (r g)ᴴ = r g⁻¹) (g : PermN n) :
    (twist r g)ᴴ = twist r g⁻¹ := by
  simp [twist, Matrix.conjTranspose_smul, permDet_adj, hr]

theorem stdSign211_adj (g : PermN 4) :
    (stdSign211Rep g)ᴴ = stdSign211Rep g⁻¹ :=
  twist_adj _ std31_adj g

private theorem unitary_of_adj {G : Type*} [Group G] {d : ℕ}
    (r : G →* MatN d) (h : ∀ g, (r g)ᴴ = r g⁻¹) (g : G) :
    r g * (r g)ᴴ = 1 := by
  rw [h, ← map_mul]
  simp

theorem std21Rep_unitary (g : Equiv.Perm (Fin 3)) : std21Rep g * (std21Rep g)ᴴ = 1 :=
  unitary_of_adj _ std21_adj g

theorem std31Rep_unitary (g : Equiv.Perm (Fin 4)) : std31Rep g * (std31Rep g)ᴴ = 1 :=
  unitary_of_adj _ std31_adj g

theorem stdSign211Rep_unitary (g : Equiv.Perm (Fin 4)) :
    stdSign211Rep g * (stdSign211Rep g)ᴴ = 1 :=
  unitary_of_adj _ stdSign211_adj g

theorem match22Rep_unitary (g : Equiv.Perm (Fin 4)) :
    match22Rep g * (match22Rep g)ᴴ = 1 :=
  unitary_of_adj _ match22_adj g

private theorem std21_trace (g : PermN 3) : (std21Rep g).trace = fixedTrace g - 1 := by
  simpa [std21Rep] using frame_trace v21 (1 / 3) v21_orth v21_proj g

private theorem std31_trace (g : PermN 4) : (std31Rep g).trace = fixedTrace g - 1 := by
  simpa [std31Rep] using frame_trace v31 (1 / 4) v31_orth v31_proj g

private theorem match22_trace (g : PermN 4) :
    (match22Rep g).trace = fixedTrace (matchingHom g) - 1 :=
  std21_trace _

private theorem stdSign211_trace (g : PermN 4) :
    (stdSign211Rep g).trace = permDet 4 g * (fixedTrace g - 1) := by
  simp [stdSign211Rep, twist, Matrix.trace_smul, std31_trace]

private theorem psd_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {z : ℂ} (hz : 0 ≤ z) :
    (z • M).PosSemidef := by
  have hre : 0 ≤ z.re := (Complex.nonneg_iff.mp hz).1
  have him : z.im = 0 := (Complex.nonneg_iff.mp hz).2.symm
  have hz' : z = (z.re : ℂ) := Complex.ext rfl him
  let d : ℂ := ↑(Real.sqrt z.re)
  let E : Matrix ι ι ℂ := d • 1
  have hd : d * d = z := by
    rw [hz']; dsimp only [d]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hre]
  have hE : Eᴴ = E := by simp [E, d, Matrix.conjTranspose_smul]
  have h := hM.mul_mul_conjTranspose_same E
  rw [hE] at h
  simpa only [E, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hd] using h

private theorem psd_diag {d : ℕ} {v : Fin d → ℂ} (hv : ∀ i, 0 ≤ v i) :
    (Matrix.diagonal v).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr hv

private theorem psd_one {d : ℕ} : (1 : MatN d).PosSemidef :=
  Matrix.PosSemidef.one

private theorem fft_psd {n d : ℕ} (r : PermN n →* MatN d)
    (hr : ∀ g, r g * (r g)ᴴ = 1) {A : MatN n} (hA : A.PosSemidef) :
    (fourierBlock r A).PosSemidef := by
  have h : (fourierBlock r A - A.det • 1).PosSemidef := by
    apply fourierBlock_sub_det_posSemidef <;> assumption
  simpa only [sub_add_cancel] using h.add (psd_scale psd_one hA.det_nonneg)

private def eigConj {n : ℕ} {A : MatN n} (h : A.IsHermitian) (f : Fin n → ℂ) :
    MatN n :=
  (h.eigenvectorUnitary : MatN n) * Matrix.diagonal f * (h.eigenvectorUnitary : MatN n)ᴴ

private theorem eig_right {n : ℕ} {A : MatN n} (h : A.IsHermitian) :
    (h.eigenvectorUnitary : MatN n) * (h.eigenvectorUnitary : MatN n)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self h.eigenvectorUnitary

private theorem eig_left {n : ℕ} {A : MatN n} (h : A.IsHermitian) :
    (h.eigenvectorUnitary : MatN n)ᴴ * (h.eigenvectorUnitary : MatN n) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self h.eigenvectorUnitary

private theorem eig_self {n : ℕ} {A : MatN n} (h : A.IsHermitian) :
    A = eigConj h (fun i => (h.eigenvalues i : ℂ)) := by
  dsimp [eigConj]
  rw [← Matrix.star_eq_conjTranspose]
  simpa [Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h.spectral_theorem

private theorem eig_const {n : ℕ} {A : MatN n} (h : A.IsHermitian) (z : ℂ) :
    eigConj h (fun _ => z) = z • 1 := by
  have hd : Matrix.diagonal (fun _ : Fin n => z) = z • (1 : MatN n) := by
    ext i j
    by_cases e : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, e]
  dsimp [eigConj]
  rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, eig_right]

private theorem eig_sub {n : ℕ} {A : MatN n} (h : A.IsHermitian) (f g : Fin n → ℂ) :
    eigConj h (fun i => f i - g i) = eigConj h f - eigConj h g := by
  have hd : Matrix.diagonal (fun i => f i - g i) = Matrix.diagonal f - Matrix.diagonal g := by
    ext i j
    by_cases e : i = j <;> simp [e]
  dsimp [eigConj]
  rw [hd, Matrix.mul_sub, Matrix.sub_mul]

private theorem eig_shift {n : ℕ} {A : MatN n} (h : A.IsHermitian) (z : ℂ) :
    z • 1 - A = eigConj h (fun i => z - (h.eigenvalues i : ℂ)) := by
  rw [eig_sub, eig_const, ← eig_self]

private theorem eig_trace {n : ℕ} {A : MatN n} (h : A.IsHermitian) (f : Fin n → ℂ) :
    (eigConj h f).trace = ∑ i, f i := by
  let U : MatN n := h.eigenvectorUnitary
  calc
    (U * Matrix.diagonal f * Uᴴ).trace = (Uᴴ * (U * Matrix.diagonal f)).trace :=
      Matrix.trace_mul_comm _ _
    _ = _ := by
      rw [← Matrix.mul_assoc, show Uᴴ * U = 1 from eig_left h, one_mul]
      simp [Matrix.trace, Matrix.diag]

private theorem eig_det {n : ℕ} {A : MatN n} (h : A.IsHermitian) (f : Fin n → ℂ) :
    (eigConj h f).det = ∏ i, f i := by
  let U : MatN n := h.eigenvectorUnitary
  have hu : U.det * Uᴴ.det = 1 := by
    rw [← Matrix.det_mul, show U * Uᴴ = 1 from eig_right h]
    simp
  change (U * Matrix.diagonal f * Uᴴ).det = _
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  linear_combination (∏ i, f i) * hu

private theorem eig_psd {n : ℕ} {A : MatN n} (h : A.IsHermitian)
    (f : Fin n → ℂ) (hf : ∀ i, 0 ≤ f i) : (eigConj h f).PosSemidef := by
  let U : MatN n := h.eigenvectorUnitary
  first
  | exact (psd_diag hf).mul_mul_conjTranspose_same U
  | simpa [eigConj, U] using (psd_diag hf).conjTranspose_mul_mul_same Uᴴ

private theorem tr_spec {n : ℕ} {A : MatN n} (h : A.IsHermitian) :
    A.trace = ((∑ i, h.eigenvalues i : ℝ) : ℂ) := by
  calc
    _ = (eigConj h (fun i => (h.eigenvalues i : ℂ))).trace := congrArg Matrix.trace (eig_self h)
    _ = _ := by simp [eig_trace]

private theorem det_spec {n : ℕ} {A : MatN n} (h : A.IsHermitian) :
    A.det = ((∏ i, h.eigenvalues i : ℝ) : ℂ) := by
  calc
    _ = (eigConj h (fun i => (h.eigenvalues i : ℂ))).det := congrArg Matrix.det (eig_self h)
    _ = _ := by simp [eig_det]

private theorem det_shift {n : ℕ} {A : MatN n} (h : A.IsHermitian) (t : ℝ) :
    ((t : ℂ) • 1 - A).det = ((∏ i, (t - h.eigenvalues i) : ℝ) : ℂ) := by
  rw [eig_shift h, eig_det]
  simp [Complex.ofReal_prod]

private theorem tr_sq_spec {n : ℕ} {A : MatN n} (h : A.IsHermitian) :
    (A * A).trace = ((∑ i, h.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  let U : MatN n := h.eigenvectorUnitary
  let D : MatN n := Matrix.diagonal (fun i => (h.eigenvalues i : ℂ))
  have hm : A * A = eigConj h (fun i => (h.eigenvalues i : ℂ) ^ 2) := by
    calc
      _ = (U * D * Uᴴ) * (U * D * Uᴴ) := congrArg (fun X : MatN n => X * X) (eig_self h)
      _ = U * (D * (Uᴴ * U) * D) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [show Uᴴ * U = 1 from eig_left h, mul_one]
        simp [eigConj, U, D, Matrix.diagonal_mul_diagonal, pow_two, Pi.mul_def]
  rw [hm, eig_trace]
  simp

private theorem ev_nonneg {n : ℕ} {A : MatN n} (hA : A.PosSemidef) (i : Fin n) :
    0 ≤ hA.isHermitian.eigenvalues i :=
  hA.eigenvalues_nonneg i

private theorem deficit_of_trace {d : ℕ} {F : MatN d} (hF : F.PosSemidef) {p : ℂ}
    (hp : 0 ≤ p - F.trace) : (p • 1 - F).PosSemidef := by
  rw [eig_shift hF.isHermitian]
  apply eig_psd
  intro i
  have hi : hF.isHermitian.eigenvalues i ≤ ∑ j, hF.isHermitian.eigenvalues j :=
    Finset.single_le_sum (fun j _ => ev_nonneg hF j) (Finset.mem_univ i)
  have ht : 0 ≤ F.trace - (hF.isHermitian.eigenvalues i : ℂ) := by
    rw [tr_spec hF.isHermitian]
    exact_mod_cast sub_nonneg.mpr hi
  simpa only [sub_add_sub_cancel] using add_nonneg hp ht

theorem trace_smul_one_sub_posSemidef {d : ℕ} {F : Matrix (Fin d) (Fin d) ℂ}
    (hF : F.PosSemidef) : (F.trace • 1 - F).PosSemidef :=
  deficit_of_trace hF (by simp)

private theorem diag_one {n : ℕ} {A : MatN n} (hd : ∀ i, A i i = 1) :
    Matrix.diagonal A.diag = 1 := by
  ext i j
  by_cases e : i = j <;> simp [Matrix.diagonal_apply, Matrix.diag, Matrix.one_apply, e, hd]

private theorem corr_sum {n : ℕ} {A : MatN n} (h : A.IsHermitian)
    (hd : ∀ i, A i i = 1) : ∑ i, h.eigenvalues i = (n : ℝ) := by
  have e : ((∑ i, h.eigenvalues i : ℝ) : ℂ) = (n : ℂ) := by
    rw [← tr_spec h]
    simp [Matrix.trace, Matrix.diag, hd]
  exact_mod_cast e

private theorem corr_complement {n : ℕ} {A : MatN n} (h : A.IsHermitian)
    (hd : ∀ i, A i i = 1) (hb : ∀ i, h.eigenvalues i ≤ 2) :
    ((2 : ℂ) • Matrix.diagonal A.diag - A).PosSemidef := by
  rw [diag_one hd, eig_shift h]
  apply eig_psd
  intro i
  exact_mod_cast sub_nonneg.mpr (hb i)

private theorem prod_shift_neg {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i ≤ 4) (i : Fin n) (hi : 2 < v i) :
    ∏ j, (2 - v j) < 0 := by
  have hj (j : Fin n) (hne : j ≠ i) : v j < 2 := by
    have hle : ∑ k ∈ ({i, j} : Finset (Fin n)), v k ≤ ∑ k, v k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hv k)
    have hpair : v i + v j ≤ ∑ k, v k := by
      simpa [Finset.sum_insert, Ne.symm hne] using hle
    linarith
  rw [← Finset.mul_prod_erase Finset.univ (fun j => 2 - v j) (Finset.mem_univ i)]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hi)
    (Finset.prod_pos fun j hj' => sub_pos.mpr (hj j (Finset.mem_erase.mp hj').1))

private theorem sum_comp_equiv {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (e : α ≃ β) (f : β → M) : ∑ i, f (e i) = ∑ j, f j :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem prod_comp_equiv {α β M : Type*} [Fintype α] [Fintype β] [CommMonoid M]
    (e : α ≃ β) (f : β → M) : ∏ i, f (e i) = ∏ j, f j :=
  Fintype.prod_equiv e _ _ (fun _ => rfl)

/-- Extend a permutation across a new first coordinate. -/
private def extZero {n : ℕ} (g : PermN n) : PermN (n + 1) where
  toFun := Fin.cases 0 (fun j => (g j).succ)
  invFun := Fin.cases 0 (fun j => (g.symm j).succ)
  left_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp
  right_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp

private theorem extZero_inj {n : ℕ} : Function.Injective (@extZero n) := by
  intro f g e
  exact Equiv.ext fun j => by
    have h := congrArg (fun u : PermN (n + 1) => u j.succ) e
    simpa [extZero] using h

private theorem extZero_mul {n : ℕ} (f g : PermN n) :
    extZero (f * g) = extZero f * extZero g := by
  exact Equiv.ext fun k => Fin.cases rfl (fun _ => rfl) k

private theorem extZero_one {n : ℕ} : extZero (1 : PermN n) = 1 := by
  exact Equiv.ext fun k => Fin.cases rfl (fun _ => rfl) k

private def dropZero {n : ℕ} (g : PermN (n + 1)) (h : g 0 = 0) : PermN n := by
  have hi : g.symm 0 = 0 := (Equiv.symm_apply_eq g).mpr h.symm
  have hn (u : PermN (n + 1)) (hu : u 0 = 0) (j : Fin n) : u j.succ ≠ 0 :=
    fun e => Fin.succ_ne_zero j (u.injective (e.trans hu.symm))
  refine
    { toFun := fun j => (g j.succ).pred (hn g h j)
      invFun := fun j => (g.symm j.succ).pred (hn g.symm hi j)
      left_inv := ?_
      right_inv := ?_ }
  · intro j
    apply Fin.ext
    simp [Fin.pred]
  · intro j
    apply Fin.ext
    simp [Fin.pred]

private theorem ext_drop {n : ℕ} (g : PermN (n + 1)) (h : g 0 = 0) :
    extZero (dropZero g h) = g := by
  refine Equiv.ext fun k => Fin.cases ?_ (fun j => ?_) k
  · exact h.symm
  · simp [extZero, dropZero, Fin.succ_pred]

private def insertPerm {n : ℕ} (i : Fin (n + 1)) (g : PermN n) : PermN (n + 1) :=
  Equiv.swap 0 i * extZero g

private def permEnumeration (n : ℕ) : (Fin (n + 1) × PermN n) ≃ PermN (n + 1) :=
  Equiv.ofBijective (fun x => insertPerm x.1 x.2) (by
    constructor
    · rintro ⟨i, f⟩ ⟨j, g⟩ e
      have hij := congrArg (fun p : PermN (n + 1) => p 0) e
      have he : i = j := by
        simpa [insertPerm, extZero, Equiv.Perm.mul_apply] using hij
      subst j
      have hfg : extZero f = extZero g := mul_left_cancel e
      rw [extZero_inj hfg]
    · intro g
      let s := Equiv.swap 0 (g 0)
      let u := s⁻¹ * g
      have hu : u 0 = 0 := by
        apply s.injective
        simp [u, s, Equiv.Perm.mul_apply]
      refine ⟨⟨g 0, dropZero u hu⟩, ?_⟩
      change s * extZero (dropZero u hu) = g
      rw [ext_drop]
      simp [u])

private theorem perm_sum_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : PermN (n + 1) → M) :
    ∑ g, f g = ∑ i, ∑ h, f (insertPerm i h) := by
  calc
    _ = ∑ x : Fin (n + 1) × PermN n, f (permEnumeration n x) :=
      (sum_comp_equiv _ _).symm
    _ = _ := Fintype.sum_prod_type _

private theorem perm_all_succ {n : ℕ} (P : PermN (n + 1) → Prop) :
    (∀ g, P g) ↔ ∀ i h, P (insertPerm i h) := by
  constructor
  · exact fun k i h => k _
  · intro k g
    obtain ⟨⟨i, h⟩, rfl⟩ := (permEnumeration n).surjective g
    exact k i h

private theorem perm0_eq (g : PermN 0) : g = 1 := by
  ext i
  exact Fin.elim0 i

private theorem perm_sum_zero {M : Type*} [AddCommMonoid M] (f : PermN 0 → M) :
    ∑ g, f g = f 1 := by
  have h : (Finset.univ : Finset (PermN 0)) = {1} := by
    ext x
    simp [perm0_eq x]
  rw [h, Finset.sum_singleton]

private theorem perm_all_zero (P : PermN 0 → Prop) : (∀ g, P g) ↔ P 1 :=
  ⟨fun h => h _, fun h g => (perm0_eq g).symm ▸ h⟩

private theorem perm_eq_one {n : ℕ} (g : PermN n) :
    g = 1 ↔ ∀ i, g i = i :=
  ⟨fun e => by simp [e], fun h => Equiv.ext h⟩

private theorem per_sum {n : ℕ} (A : MatN n) :
    permanent A = ∑ g, permWeight A g := by
  unfold permanent permWeight
  refine Finset.sum_congr (by ext; simp) fun _ _ => rfl

private theorem ft_trace {n d : ℕ} (r : PermN n →* MatN d) (A : MatN n) :
    (fourierBlock r A).trace = ∑ g, permWeight A g * (r g).trace := by
  simp [fourierBlock, Matrix.trace_sum, Matrix.trace_smul]

private def unitLine (n : ℕ) : PermN n →* MatN 1 where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := by simp

private def detLine (n : ℕ) : PermN n →* MatN 1 := twist (unitLine n)

private theorem unitLine_adj {n : ℕ} (g : PermN n) :
    (unitLine n g)ᴴ = unitLine n g⁻¹ := by simp [unitLine]

private theorem detLine_adj {n : ℕ} (g : PermN n) :
    (detLine n g)ᴴ = detLine n g⁻¹ := twist_adj _ unitLine_adj g

private theorem unitLine_trace {n : ℕ} (g : PermN n) : (unitLine n g).trace = 1 := by
  simp [unitLine, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]

private theorem detLine_trace {n : ℕ} (g : PermN n) :
    (detLine n g).trace = permDet n g := by
  simp [detLine, twist, Matrix.trace_smul, unitLine_trace]

private theorem unitLine_ft {n : ℕ} (A : MatN n) :
    fourierBlock (unitLine n) A = permanent A • 1 := by
  simp [fourierBlock, unitLine, per_sum, Finset.sum_smul]

private def pairs4 (A : MatN 4) : ℂ :=
  (A 0 1 * A 1 0) * (A 2 3 * A 3 2) +
  (A 0 2 * A 2 0) * (A 1 3 * A 3 1) +
  (A 0 3 * A 3 0) * (A 1 2 * A 2 1)

private theorem pairs4_nonneg {A : MatN 4} (h : A.PosSemidef) : 0 ≤ pairs4 A := by
  have pair (i j : Fin 4) : 0 ≤ A i j * A j i := by
    have hc : star (A j i) = A i j := congrFun (congrFun h.isHermitian i) j
    rw [← hc]
    exact star_mul_self_nonneg _
  unfold pairs4
  exact add_nonneg (add_nonneg (mul_nonneg (pair _ _) (pair _ _))
    (mul_nonneg (pair _ _) (pair _ _))) (mul_nonneg (pair _ _) (pair _ _))

private def S3_list : List (PermN 3) :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 2 1]

private theorem S3_list_nodup : S3_list.Nodup := by decide

private theorem univ_eq_S3_list : (Finset.univ : Finset (PermN 3)) = S3_list.toFinset := by
  symm
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup S3_list_nodup]
  decide

private theorem sum_S3 {M : Type*} [AddCommMonoid M] (f : PermN 3 → M) :
    ∑ g : PermN 3, f g = (S3_list.map f).sum := by
  rw [univ_eq_S3_list, List.sum_toFinset _ S3_list_nodup]

private def S4_list : List (PermN 4) :=
  [1,
   Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3, Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3,
   Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 2 1,
   Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 3 1,
   Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 3 2,
   Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 3 2,
   Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3,
   Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1,
   Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2,
   Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1,
   Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3,
   Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2]

private theorem S4_list_nodup : S4_list.Nodup := by decide

private theorem univ_eq_S4_list : (Finset.univ : Finset (PermN 4)) = S4_list.toFinset := by
  symm
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup S4_list_nodup]
  decide

private theorem sum_S4 {M : Type*} [AddCommMonoid M] (f : PermN 4 → M) :
    ∑ g : PermN 4, f g = (S4_list.map f).sum := by
  rw [univ_eq_S4_list, List.sum_toFinset _ S4_list_nodup]

private theorem det_eq_sum_S3 (M : MatN 3) :
    M.det = (S3_list.map fun g => ((Equiv.Perm.sign g : ℤ) : ℂ) * ∏ i : Fin 3, M (g i) i).sum := by
  rw [Matrix.det_apply, sum_S3]
  simp only [Units.smul_def, zsmul_eq_mul]

private theorem det_eq_sum_S4 (M : MatN 4) :
    M.det = (S4_list.map fun g => ((Equiv.Perm.sign g : ℤ) : ℂ) * ∏ i : Fin 4, M (g i) i).sum := by
  rw [Matrix.det_apply, sum_S4]
  simp only [Units.smul_def, zsmul_eq_mul]

private theorem fixedTrace_match (g : PermN 4) :
    fixedTrace (matchingHom g) =
      (if edgeColor (g 0) (g 1) = 0 then (1 : ℂ) else 0) +
      (if edgeColor (g 0) (g 2) = 1 then 1 else 0) +
      (if edgeColor (g 0) (g 3) = 2 then 1 else 0) := by
  simp only [fixedTrace, Fin.sum_univ_three, matchingHom, MonoidHom.coe_mk, OneHom.coe_mk,
    matchingPerm, Equiv.coe_fn_mk, matchAct]
  rfl

private theorem detLine_ft (n : ℕ) (A : MatN n) : fourierBlock (detLine n) A = A.det • 1 := by
  ext i j
  fin_cases i
  fin_cases j
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [fourierBlock, Matrix.sum_apply, detLine, twist, unitLine,
    MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, mul_one, permDet_eq_sign, permWeight, Matrix.transpose_apply,
    Units.smul_def, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun g _ => by ring

private theorem detLine_ft3 (A : MatN 3) : fourierBlock (detLine 3) A = A.det • 1 :=
  detLine_ft 3 A

private theorem detLine_ft4 (A : MatN 4) : fourierBlock (detLine 4) A = A.det • 1 :=
  detLine_ft 4 A

private theorem std21_poly (A : MatN 3) (hd : ∀ i, A i i = 1) :
    permanent A - (fourierBlock std21Rep A).trace =
      (A.det - 3 * ((2 : ℂ) • 1 - A).det) / 2 := by
  rw [per_sum, ft_trace, sum_S3, sum_S3, det_eq_sum_S3, det_eq_sum_S3]
  simp only [std21_trace, permWeight, fixedTrace, S3_list, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_three, Fin.prod_univ_three,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
    Fin.reduceEq, ↓reduceIte, map_mul, map_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 3) ≠ 1),
    Units.val_mul, Units.val_one, Units.val_neg, Int.cast_mul, Int.cast_neg, Int.cast_one,
    hd]
  ring

private theorem match22_poly (A : MatN 4) (hd : ∀ i, A i i = 1) :
    permanent A - (fourierBlock match22Rep A).trace =
      (A.det - 3 * ((2 : ℂ) • 1 - A).det) / 2 := by
  rw [per_sum, ft_trace, sum_S4, sum_S4, det_eq_sum_S4, det_eq_sum_S4]
  simp only [match22_trace, fixedTrace_match, permWeight, S4_list, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.prod_univ_four,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
    edgeColor, Fin.reduceEq, ↓reduceIte, map_mul, map_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 2),
    Units.val_mul, Units.val_one, Units.val_neg, Int.cast_mul, Int.cast_neg, Int.cast_one,
    hd]
  ring

private theorem stdSign211_poly (A : MatN 4) (hd : ∀ i, A i i = 1) :
    permanent A - (fourierBlock stdSign211Rep A).trace =
      (A * A).trace - 6 + 2 * pairs4 A + (A.det - ((2 : ℂ) • 1 - A).det) / 2 := by
  rw [per_sum, ft_trace]
  simp_rw [stdSign211_trace, permDet_eq_sign]
  rw [sum_S4, sum_S4, det_eq_sum_S4, det_eq_sum_S4]
  simp only [fixedTrace, permWeight, pairs4,
    Matrix.trace, Matrix.diag, Matrix.mul_apply,
    S4_list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.sum_univ_four, Fin.prod_univ_four,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
    Fin.reduceEq, ↓reduceIte, map_mul, map_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 2),
    Units.val_mul, Units.val_one, Units.val_neg, Int.cast_mul, Int.cast_neg, Int.cast_one,
    hd]
  ring

private theorem std31_poly (A : MatN 4) (hd : ∀ i, A i i = 1) :
    permanent A - (fourierBlock std31Rep A).trace =
      4 * pairs4 A + 4 - (A * A).trace - (A.det + 3 * ((2 : ℂ) • 1 - A).det) / 2 := by
  rw [per_sum, ft_trace]
  simp_rw [std31_trace]
  rw [sum_S4, sum_S4, det_eq_sum_S4, det_eq_sum_S4]
  simp only [fixedTrace, permWeight, pairs4,
    Matrix.trace, Matrix.diag, Matrix.mul_apply,
    S4_list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.sum_univ_four, Fin.prod_univ_four,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
    Fin.reduceEq, ↓reduceIte, map_mul, map_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 2),
    Units.val_mul, Units.val_one, Units.val_neg, Int.cast_mul, Int.cast_neg, Int.cast_one,
    hd]
  ring

private theorem unitLine_upper {n : ℕ} (A : MatN n) :
    (permanent A • 1 - fourierBlock (unitLine n) A).PosSemidef := by
  rw [unitLine_ft, sub_self]
  exact Matrix.PosSemidef.zero

private theorem detLine_upper {n : ℕ} {A : MatN n} (hA : A.PosSemidef)
    (e : fourierBlock (detLine n) A = A.det • 1) :
    (permanent A • 1 - fourierBlock (detLine n) A).PosSemidef := by
  rw [e, ← unitLine_ft]
  apply fourierBlock_sub_det_posSemidef <;>
    first | exact hA | exact unitary_of_adj _ unitLine_adj

private theorem two_trace_upper {n d : ℕ} (hn : n ≤ 4) (r : PermN n →* MatN d)
    (hr : ∀ g, r g * (r g)ᴴ = 1) {A : MatN n} (hA : A.PosSemidef)
    (hd : ∀ i, A i i = 1)
    (e : permanent A - (fourierBlock r A).trace =
      (A.det - 3 * ((2 : ℂ) • 1 - A).det) / 2) :
    (permanent A • 1 - fourierBlock r A).PosSemidef := by
  by_cases hb : ∀ i, hA.isHermitian.eigenvalues i ≤ 2
  · have hc := corr_complement hA.isHermitian hd hb
    apply fourierBlock_le_of_complement_posSemidef <;> assumption
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    have hs : ∑ j, hA.isHermitian.eigenvalues j ≤ 4 := by
      rw [corr_sum hA.isHermitian hd]
      exact_mod_cast hn
    have hn' := prod_shift_neg _ (ev_nonneg hA) hs i hi
    have hp : 0 ≤ ∏ j, hA.isHermitian.eigenvalues j :=
      Finset.prod_nonneg fun j _ => ev_nonneg hA j
    apply deficit_of_trace (fft_psd r hr hA)
    rw [e, det_spec hA.isHermitian]
    have hbdet := det_shift hA.isHermitian 2
    norm_num only [Complex.ofReal_ofNat] at hbdet
    rw [hbdet]
    have hreal : 0 ≤ ((∏ j, hA.isHermitian.eigenvalues j) -
        3 * ∏ j, (2 - hA.isHermitian.eigenvalues j)) / 2 := by linarith
    exact_mod_cast hreal

private def diagScale {n : ℕ} (v : Fin n → ℂ) (A : MatN n) :=
  Matrix.diagonal v * A * Matrix.diagonal v

private theorem diagScale_entry {n : ℕ} (v : Fin n → ℂ) (A : MatN n) (i j : Fin n) :
    diagScale v A i j = v i * A i j * v j := by
  simp [diagScale, Matrix.diagonal_mul, Matrix.mul_diagonal]

private theorem weight_scale {n : ℕ} (v : Fin n → ℂ) (A : MatN n) (g : PermN n) :
    permWeight (diagScale v A) g = (∏ i, v i) ^ 2 * permWeight A g := by
  simp [permWeight, diagScale_entry, Finset.prod_mul_distrib,
    prod_comp_equiv g v, prod_comp_equiv g.symm v, pow_two,
    mul_comm, mul_left_comm, mul_assoc]

private theorem gap_scale {n d : ℕ} (r : PermN n →* MatN d) (v : Fin n → ℂ) (A : MatN n) :
    permanent (diagScale v A) • 1 - fourierBlock r (diagScale v A) =
      (∏ i, v i) ^ 2 • (permanent A • 1 - fourierBlock r A) := by
  simp [per_sum, fourierBlock, weight_scale, Finset.mul_sum, Finset.smul_sum,
    smul_sub, smul_smul, Finset.sum_smul]

private theorem row_zero {n : ℕ} {A : MatN n} (hA : A.PosSemidef)
    (i : Fin n) (hi : A i i = 0) (j : Fin n) : A i j = 0 := by
  let f : Fin 2 → Fin n := ![i, j]
  have h := (hA.submatrix f).det_nonneg
  have hc : star (A i j) = A j i := congrFun (congrFun hA.isHermitian j) i
  have hneg : 0 ≤ -(A i j * star (A i j)) := by
    simpa [Matrix.det_fin_two, Matrix.submatrix, f, hi, ← hc] using h
  have hz : A i j * star (A i j) = 0 :=
    le_antisymm (by simpa using hneg) (mul_star_self_nonneg _)
  simpa using hz

private theorem diag_entry_nonneg {n : ℕ} {A : MatN n} (hA : A.PosSemidef) (i : Fin n) :
    0 ≤ A i i := by
  first
  | exact hA.diag_nonneg i
  | simpa [Matrix.mulVec, dotProduct, Pi.single_apply, ite_mul, mul_ite]
      using hA.dotProduct_mulVec_nonneg (Pi.single i 1)

private theorem normalized_upper {n d : ℕ} (r : PermN n →* MatN d)
    {A : MatN n} (hA : A.PosSemidef)
    (H : ∀ C : MatN n, C.PosSemidef → (∀ i, C i i = 1) → (A.det = 0 → C.det = 0) →
      (permanent C • 1 - fourierBlock r C).PosSemidef) :
    (permanent A • 1 - fourierBlock r A).PosSemidef := by
  classical
  by_cases hz : ∃ i, A i i = 0
  · obtain ⟨i, hi⟩ := hz
    have hw (g : PermN n) : permWeight A g = 0 := by
      unfold permWeight
      first
      | exact Finset.prod_eq_zero (Finset.mem_univ i) (row_zero hA i hi _)
      | apply Finset.prod_eq_zero (Finset.mem_univ (g.symm i))
        simpa using row_zero hA i hi (g.symm i)
    simpa [per_sum, fourierBlock, hw] using (Matrix.PosSemidef.zero : (0 : MatN d).PosSemidef)
  · let v (i : Fin n) : ℂ := ((Real.sqrt (A i i).re : ℝ) : ℂ)
    have vsq (i : Fin n) : v i ^ 2 = A i i := by
      have hn := diag_entry_nonneg hA i
      have hr : 0 ≤ (A i i).re := hn.1
      have hc : star (A i i) = A i i := congrFun (congrFun hA.isHermitian i) i
      have him := congrArg Complex.im hc
      have hi : (A i i).im = 0 := by
        simp at him
        linarith
      calc
        _ = ((A i i).re : ℂ) := by
          dsimp [v]
          exact_mod_cast Real.sq_sqrt hr
        _ = _ := by apply Complex.ext <;> simp [hi]
    have vn (i : Fin n) : v i ≠ 0 := by
      intro e
      exact hz ⟨i, by rw [← vsq i, e]; norm_num⟩
    let w (i : Fin n) := (v i)⁻¹
    let C := diagScale w A
    have hwstar : (Matrix.diagonal w)ᴴ = Matrix.diagonal w := by
      ext i j
      by_cases h : i = j <;>
        simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, h, Ne.symm, v, w]
    have hC : C.PosSemidef := by
      simpa only [C, diagScale, hwstar] using hA.conjTranspose_mul_mul_same (Matrix.diagonal w)
    have hdiag (i : Fin n) : C i i = 1 := by
      change diagScale w A i i = 1
      rw [diagScale_entry, ← vsq i]
      simp [w, pow_two, vn, mul_assoc, mul_left_comm, mul_comm]
    have hdet (e : A.det = 0) : C.det = 0 := by simp [C, diagScale, Matrix.det_mul, e]
    have back : diagScale v C = A := by
      ext i j
      simp [C, diagScale_entry, w, vn, mul_assoc, mul_left_comm, mul_comm]
    have vnonneg (i : Fin n) : 0 ≤ v i := by
      dsimp [v]
      exact_mod_cast Real.sqrt_nonneg (A i i).re
    have hn : 0 ≤ (∏ i, v i) ^ 2 :=
      pow_nonneg (Finset.prod_nonneg fun i _ => vnonneg i) _
    have h := psd_scale (H C hC hdiag hdet) hn
    rwa [← gap_scale, back] at h

private theorem std21_upper {A : MatN 3} (hA : A.PosSemidef) :
    (permanent A • 1 - fourierBlock std21Rep A).PosSemidef := by
  apply normalized_upper _ hA
  intro C hC hd _
  exact two_trace_upper (by decide) _ std21Rep_unitary hC hd (std21_poly C hd)

theorem fourierBlock_match22_le_permanent {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A.PosSemidef) :
    (permanent A • 1 - fourierBlock match22Rep A).PosSemidef := by
  apply normalized_upper _ hA
  intro C hC hd _
  exact two_trace_upper (by decide) _ match22Rep_unitary hC hd (match22_poly C hd)

/-- Matrix coefficient reconstruction, with the multiplicity of each block
equal to its dimension. -/
private structure FourierRep (G : Type*) [Group G] where
  dim : ℕ
  rep : G →* MatN dim
  adj : ∀ g, (rep g)ᴴ = rep g⁻¹

private def coefficientLift {G : Type*} [Group G] (R : FourierRep G)
    (M : MatN R.dim) : Matrix G G ℂ :=
  Matrix.of fun g h => ((R.rep g)ᴴ * M * R.rep h).trace

private theorem psd_sum_finset {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset ι) (F : ι → Matrix κ κ ℂ) (h : ∀ a, (F a).PosSemidef) :
    (∑ a ∈ s, F a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix κ κ ℂ).PosSemidef)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a).add ih

private theorem lift_positive {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (R : FourierRep G) {M : MatN R.dim} (hM : M.PosSemidef) :
    (coefficientLift R M).PosSemidef := by
  let X (b : Fin R.dim) : Matrix (Fin R.dim) G ℂ := Matrix.of fun i g => R.rep g i b
  have e : coefficientLift R M = ∑ b, (X b)ᴴ * M * X b := by
    ext g h
    simp [coefficientLift, Matrix.trace, Matrix.diag, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, X]
  rw [e]
  exact psd_sum_finset _ _ (fun b => hM.conjTranspose_mul_mul_same (X b))

private theorem lift_entry {G : Type*} [Group G] [Fintype G] (R : FourierRep G)
    (p : ℂ) (f : G → ℂ) (g h : G) :
    coefficientLift R (p • 1 - ∑ y, f y • R.rep y) g h =
      p * (R.rep (g⁻¹ * h)).trace - ∑ y, f y * (R.rep (g⁻¹ * y * h)).trace := by
  simp [coefficientLift, R.adj, map_mul, mul_sub, sub_mul, Finset.mul_sum,
    Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_sum, Matrix.mul_assoc]

private def convMatrix {G : Type*} [Group G] (f : G → ℂ) : Matrix G G ℂ :=
  Matrix.of fun g h => f (g * h⁻¹)

private theorem regular_reconstruct {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k m : ℕ} (hm : 0 < m) (R : Fin k → FourierRep G)
    (hc : ∀ g, ∑ a, ((R a).dim : ℂ) * ((R a).rep g).trace =
      if g = 1 then (m : ℂ) else 0)
    (p : ℂ) (f : G → ℂ)
    (H : ∀ a, (p • 1 - ∑ y, f y • (R a).rep y).PosSemidef) :
    (p • 1 - convMatrix f).PosSemidef := by
  let B a := p • 1 - ∑ y, f y • (R a).rep y
  have hscale {X : Matrix G G ℂ} (hX : X.PosSemidef) {z : ℂ} (hz : 0 ≤ z) :
      (z • X).PosSemidef :=
    psd_scale hX hz
  have hs := psd_sum_finset Finset.univ
    (fun a => ((R a).dim : ℂ) • coefficientLift (R a) (B a))
    (fun a => hscale (lift_positive _ (H a)) (by exact_mod_cast Nat.zero_le (R a).dim))
  have E : (∑ a, ((R a).dim : ℂ) • coefficientLift (R a) (B a)) =
      (m : ℂ) • (p • 1 - convMatrix f) := by
    ext g h
    have cancel (y : G) : g⁻¹ * y * h = 1 ↔ y = g * h⁻¹ := by
      constructor
      · intro he
        calc
          y = g * (g⁻¹ * y * h) * h⁻¹ := by group
          _ = _ := by rw [he]; simp
      · rintro rfl
        group
    have cancel' : g⁻¹ * h = 1 ↔ g = h := by
      constructor
      · intro he
        calc g = g * (g⁻¹ * h) := by rw [he, mul_one]
             _ = h := by group
      · rintro rfl
        simp
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, B, lift_entry]
    calc
      _ = p * (∑ a, ((R a).dim : ℂ) * ((R a).rep (g⁻¹ * h)).trace) -
          ∑ y, f y * ∑ a, ((R a).dim : ℂ) * ((R a).rep (g⁻¹ * y * h)).trace := by
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib]
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
            · simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by
        simp_rw [hc, cancel, cancel']
        by_cases he : g = h <;>
          simp [convMatrix, mul_ite, he, mul_sub, mul_comm, mul_assoc]
  rw [E] at hs
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hp : 0 ≤ ((m : ℂ))⁻¹ := by
    have hr : 0 ≤ ((m : ℝ))⁻¹ := inv_nonneg.mpr (by positivity)
    rw [show ((m : ℂ))⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast hr
  simpa [smul_smul, hm'] using hscale hs hp

private def reps3 : Fin 3 → FourierRep (PermN 3) :=
  ![⟨1, unitLine 3, unitLine_adj⟩, ⟨1, detLine 3, detLine_adj⟩,
    ⟨2, std21Rep, std21_adj⟩]

private def reps4 : Fin 5 → FourierRep (PermN 4) :=
  ![⟨1, unitLine 4, unitLine_adj⟩, ⟨1, detLine 4, detLine_adj⟩,
    ⟨2, match22Rep, match22_adj⟩, ⟨3, std31Rep, std31_adj⟩,
    ⟨3, stdSign211Rep, stdSign211_adj⟩]

private theorem character3 : ∀ g : PermN 3,
    ∑ a, ((reps3 a).dim : ℂ) * ((reps3 a).rep g).trace =
      if g = 1 then 6 else 0 := by
  intro g
  have hg : g ∈ S3_list := List.mem_toFinset.mp (univ_eq_S3_list ▸ Finset.mem_univ g)
  have hsum : (∑ a : Fin 3, ((reps3 a).dim : ℂ) * ((reps3 a).rep g).trace) =
      (1 : ℂ) * (unitLine 3 g).trace + (1 : ℂ) * (detLine 3 g).trace +
      (2 : ℂ) * (std21Rep g).trace := by
    rw [Fin.sum_univ_three]
    change ((1 : ℕ) : ℂ) * (unitLine 3 g).trace + ((1 : ℕ) : ℂ) * (detLine 3 g).trace +
      ((2 : ℕ) : ℂ) * (std21Rep g).trace = _
    norm_num
  rw [hsum, unitLine_trace, detLine_trace, std21_trace, permDet_eq_sign]
  simp only [S3_list, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [fixedTrace, Fin.sum_univ_three, Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte, map_mul, map_one,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 3) ≠ 1),
      Units.val_mul, Units.val_one, Units.val_neg, Int.cast_mul, Int.cast_neg, Int.cast_one]
     try rw [if_pos rfl]
     try rw [if_neg (by decide)]
     norm_num)

private theorem character4 : ∀ g : PermN 4,
    ∑ a, ((reps4 a).dim : ℂ) * ((reps4 a).rep g).trace =
      if g = 1 then 24 else 0 := by
  intro g
  have hg : g ∈ S4_list := List.mem_toFinset.mp (univ_eq_S4_list ▸ Finset.mem_univ g)
  have hsum : (∑ a : Fin 5, ((reps4 a).dim : ℂ) * ((reps4 a).rep g).trace) =
      (1 : ℂ) * (unitLine 4 g).trace + (1 : ℂ) * (detLine 4 g).trace +
      (2 : ℂ) * (match22Rep g).trace + (3 : ℂ) * (std31Rep g).trace +
      (3 : ℂ) * (stdSign211Rep g).trace := by
    rw [Fin.sum_univ_five]
    change ((1 : ℕ) : ℂ) * (unitLine 4 g).trace + ((1 : ℕ) : ℂ) * (detLine 4 g).trace +
      ((2 : ℕ) : ℂ) * (match22Rep g).trace + ((3 : ℕ) : ℂ) * (std31Rep g).trace +
      ((3 : ℕ) : ℂ) * (stdSign211Rep g).trace = _
    norm_num
  rw [hsum, unitLine_trace, detLine_trace, match22_trace, fixedTrace_match,
    std31_trace, stdSign211_trace, permDet_eq_sign]
  simp only [S4_list, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [fixedTrace, Fin.sum_univ_four, Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, edgeColor, Fin.reduceEq, ↓reduceIte, map_mul, map_one,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 2),
      Units.val_mul, Units.val_one, Units.val_neg, Int.cast_mul, Int.cast_neg, Int.cast_one]
     try rw [if_pos rfl]
     try rw [if_neg (by decide)]
     norm_num)

private theorem submatrix_gap {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : Matrix ι ι ℂ} {p : ℂ}
    (hM : (p • 1 - M).PosSemidef) (e : κ → ι) (he : Function.Injective e) :
    (p • 1 - M.submatrix e e).PosSemidef := by
  convert hM.submatrix e using 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.submatrix, Matrix.one_apply]
  · simp [Matrix.submatrix, Matrix.one_apply, h, he.ne h]

private theorem orbit_of_regular {n : ℕ} (A : MatN n)
    (H : (permanent A • 1 - convMatrix (permWeight A)).PosSemidef) :
    (permanent A • 1 - orbitGram ⊤ A).PosSemidef := by
  let M := convMatrix (permWeight A)
  let e : (⊤ : Subgroup (PermN n)) → PermN n := Subtype.val
  let ei : (⊤ : Subgroup (PermN n)) → PermN n := fun g => (e g)⁻¹
  have he : Function.Injective e := Subtype.val_injective
  have hei : Function.Injective ei := inv_injective.comp he
  have HT : (permanent A • 1 - Mᵀ).PosSemidef := by
    have t : (permanent A • 1 - M)ᵀ.PosSemidef := H.transpose
    simpa using t
  have transport (N : Matrix (PermN n) (PermN n) ℂ)
      (hN : (permanent A • 1 - N).PosSemidef)
      (u : (⊤ : Subgroup (PermN n)) → PermN n) (hu : Function.Injective u)
      (hu' : orbitGram ⊤ A = N.submatrix u u) :
      (permanent A • 1 - orbitGram ⊤ A).PosSemidef := by
    rw [hu']
    exact submatrix_gap hN u hu
  first
  | apply transport M H e he
    ext x y
    first
    | rfl
    | unfold orbitGram convMatrix permWeight
      apply Fintype.prod_equiv x.val <;> simp [M, e, convMatrix, permWeight, Equiv.Perm.mul_apply]
    | unfold orbitGram convMatrix permWeight
      apply Fintype.prod_equiv y.val <;> simp [M, e, convMatrix, permWeight, Equiv.Perm.mul_apply]
  | apply transport Mᵀ HT e he
    ext x y
    first
    | rfl
    | apply Fintype.prod_equiv x.val <;> simp [orbitGram, M, e, convMatrix, permWeight,
        Matrix.submatrix, Equiv.Perm.mul_apply]
    | apply Fintype.prod_equiv y.val <;> simp [orbitGram, M, e, convMatrix, permWeight,
        Matrix.submatrix, Equiv.Perm.mul_apply]
  | apply transport M H ei hei
    ext x y
    simp [orbitGram, M, ei, e, convMatrix, permWeight, Matrix.submatrix, Equiv.Perm.mul_apply]
  | apply transport Mᵀ HT ei hei
    ext x y
    simp [orbitGram, M, ei, e, convMatrix, permWeight, Matrix.submatrix, Equiv.Perm.mul_apply]

private theorem orbit3_upper {A : MatN 3} (hA : A.PosSemidef) :
    (permanent A • 1 - orbitGram ⊤ A).PosSemidef := by
  apply orbit_of_regular
  apply regular_reconstruct (m := 6) (by decide) reps3 character3
  intro a
  fin_cases a
  · exact unitLine_upper A
  · exact detLine_upper hA (detLine_ft3 A)
  · exact std21_upper hA

private theorem orbit4_of_blocks {A : MatN 4}
    (h : ∀ a, (permanent A • 1 - fourierBlock (reps4 a).rep A).PosSemidef) :
    (permanent A • 1 - orbitGram ⊤ A).PosSemidef := by
  apply orbit_of_regular
  exact regular_reconstruct (m := 24) (by decide) reps4 character4 _ _ h

private theorem property_of_orbit {n : ℕ}
    (h : ∀ A : MatN n, A.PosSemidef → (permanent A • 1 - orbitGram ⊤ A).PosSemidef) :
    HasPropertyP (⊤ : Subgroup (PermN n)) := by
  first
  | exact h
  | intro A hA
    exact h A hA
  | apply hasPropertyP_of_correlation
    intros
    apply h
    assumption

theorem hasPropertyP_S3 : HasPropertyP (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
  property_of_orbit fun _ hA => orbit3_upper hA

/-- Increasing a single diagonal entry contributes precisely the Fourier
deficit of the complementary principal submatrix. -/
private def bump (i : Fin 4) (t : ℂ) : MatN 4 :=
  Matrix.of fun x y => if x = i ∧ y = i then t else 0

private def minorAt (i : Fin 4) (A : MatN 4) : MatN 3 :=
  A.submatrix (fun k => Equiv.swap 0 i k.succ) (fun k => Equiv.swap 0 i k.succ)

private def conjugatePerm {n : ℕ} (s : PermN n) : PermN n ≃ PermN n where
  toFun g := s * g * s⁻¹
  invFun g := s⁻¹ * g * s
  left_inv g := by group
  right_inv g := by group

private def stabilizerMap (i : Fin 4) : PermN 3 →* PermN 4 where
  toFun h := conjugatePerm (Equiv.swap 0 i) (extZero h)
  map_one' := by simp [conjugatePerm, extZero_one]
  map_mul' f g := by
    change _ * extZero (f * g) * _ = (_ * extZero f * _) * (_ * extZero g * _)
    rw [extZero_mul]
    group

private theorem sum_conjugated {M : Type*} [AddCommMonoid M] (i : Fin 4) (f : PermN 4 → M) :
    ∑ g, f g = ∑ j, ∑ h, f (conjugatePerm (Equiv.swap 0 i) (insertPerm j h)) := by
  calc
    _ = ∑ g, f (conjugatePerm (Equiv.swap 0 i) g) := (sum_comp_equiv _ _).symm
    _ = _ := perm_sum_succ _

private def weightRow {n : ℕ} (A : MatN n) (g : PermN n) := ∏ k, A k (g k)

private theorem bump_weight_row (A : MatN 4) (i j : Fin 4) (t : ℂ) (h : PermN 3) :
    let g := conjugatePerm (Equiv.swap 0 i) (insertPerm j h)
    weightRow (A + bump i t) g - weightRow A g =
      if j = 0 then t * weightRow (minorAt i A) h else 0 := by
  let s := Equiv.swap 0 i
  let p := insertPerm j h
  let g := conjugatePerm s p
  change weightRow (A + bump i t) g - weightRow A g = _
  have hs : s 0 = i := by simp [s]
  have hp : p 0 = j := by simp [p, insertPerm, extZero, Equiv.Perm.mul_apply]
  have hg (k : Fin 4) : g (s k) = s (p k) := by
    simp [g, conjugatePerm, Equiv.Perm.mul_apply]
  have hgi : g i = s j := by rw [← hs, hg, hp]
  have decomp (B : MatN 4) : weightRow B g =
      B i (s j) * ∏ k : Fin 3, B (s k.succ) (s (p k.succ)) := by
    change (∏ k, B k (g k)) = _
    rw [← prod_comp_equiv s (fun k => B k (g k)), Fin.prod_univ_succ]
    simp only [hg, hs, hp, hgi]
  have hs' (k : Fin 3) : s k.succ ≠ i :=
    fun e => Fin.succ_ne_zero k (s.injective (e.trans hs.symm))
  have hsj : s j = i ↔ j = 0 := by rw [← hs]; exact s.injective.eq_iff
  rw [decomp, decomp]
  by_cases hj : j = 0
  · have hpk (k : Fin 3) : p k.succ = (h k).succ := by
      simp [p, insertPerm, hj, extZero, Equiv.Perm.mul_apply]
    have hprod : (∏ k : Fin 3, (A + bump i t) (s k.succ) (s (p k.succ))) =
        weightRow (minorAt i A) h := by
      unfold weightRow minorAt
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [bump, hs' k, hpk k, s]
    have hprodA : (∏ k : Fin 3, A (s k.succ) (s (p k.succ))) =
        weightRow (minorAt i A) h := by
      unfold weightRow minorAt
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [hpk k, s]
    rw [hprod, hprodA]
    simp [hj, hs, bump, add_mul]
  · simp [bump, hs', hsj, hj]

private theorem bump_transpose (i : Fin 4) (t : ℂ) : (bump i t)ᵀ = bump i t := by
  ext x y
  simp [bump, and_comm]

private theorem bump_weight (A : MatN 4) (i j : Fin 4) (t : ℂ) (h : PermN 3) :
    let g := conjugatePerm (Equiv.swap 0 i) (insertPerm j h)
    permWeight (A + bump i t) g - permWeight A g =
      if j = 0 then t * permWeight (minorAt i A) h else 0 := by
  first
  | exact bump_weight_row A i j t h
  | change weightRow ((A + bump i t)ᵀ) _ - weightRow Aᵀ _ =
      if j = 0 then t * weightRow (minorAt i Aᵀ) h else 0
    rw [Matrix.transpose_add, bump_transpose]
    exact bump_weight_row Aᵀ i j t h

private theorem bump_sum {M : Type*} [AddCommGroup M] [Module ℂ M] (L : PermN 4 → M)
    (A : MatN 4) (i : Fin 4) (t : ℂ) :
    (∑ g, permWeight (A + bump i t) g • L g) - (∑ g, permWeight A g • L g) =
      t • ∑ h, permWeight (minorAt i A) h • L (stabilizerMap i h) := by
  let s := Equiv.swap 0 i
  let q (j : Fin 4) (h : PermN 3) := conjugatePerm s (insertPerm j h)
  calc
    _ = ∑ g, (permWeight (A + bump i t) g - permWeight A g) • L g := by
      simp [sub_smul, Finset.sum_sub_distrib]
    _ = ∑ j, ∑ h, (permWeight (A + bump i t) (q j h) - permWeight A (q j h)) • L (q j h) :=
      sum_conjugated i _
    _ = ∑ j : Fin 4, if j = 0 then
        t • ∑ h, permWeight (minorAt i A) h • L (stabilizerMap i h) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = 0
      · subst j
        have hq0 (h : PermN 3) : q 0 h = stabilizerMap i h := by
          simp [q, s, insertPerm, stabilizerMap, ← Equiv.Perm.one_def]
        simp only [q, s, bump_weight, ite_true]
        simp_rw [show ∀ h, conjugatePerm (Equiv.swap 0 i) (insertPerm 0 h) = stabilizerMap i h from hq0]
        simp [Finset.smul_sum, smul_smul]
      · simp [q, s, bump_weight, hj]
    _ = _ := by simp

private theorem bump_psd (i : Fin 4) (t : ℝ) (ht : 0 ≤ t) :
    (bump i (t : ℂ)).PosSemidef := by
  have e : bump i (t : ℂ) = Matrix.diagonal (fun j => if j = i then (t : ℂ) else 0) := by
    ext x y
    by_cases hx : x = i <;> by_cases hy : y = i <;> by_cases hxy : x = y <;>
      simp_all [bump, Matrix.diagonal_apply]
  rw [e]
  apply psd_diag
  intro j
  by_cases hj : j = i <;> simp [hj, show 0 ≤ (t : ℂ) by exact_mod_cast ht]

private theorem add_bump_upper {d : ℕ} (r : PermN 4 →* MatN d)
    (hr : ∀ g, r g * (r g)ᴴ = 1) {A : MatN 4} (hA : A.PosSemidef)
    (h : (permanent A • 1 - fourierBlock r A).PosSemidef) (i : Fin 4)
    (t : ℝ) (ht : 0 ≤ t) :
    (permanent (A + bump i (t : ℂ)) • 1 -
      fourierBlock r (A + bump i (t : ℂ))).PosSemidef := by
  let B := minorAt i A
  let u := r.comp (stabilizerMap i)
  have hB : B.PosSemidef := hA.submatrix _
  have hu (g : PermN 3) : u g * (u g)ᴴ = 1 := hr _
  have hb := orbit3_upper hB
  have hminor : (permanent B • 1 - fourierBlock u B).PosSemidef := by
    apply fourierBlock_le_of_orbitGram_le <;> assumption
  have hp : permanent (A + bump i (t : ℂ)) - permanent A = (t : ℂ) * permanent B := by
    simpa [per_sum, B, smul_eq_mul] using bump_sum (fun _ => (1 : ℂ)) A i (t : ℂ)
  have hf : fourierBlock r (A + bump i (t : ℂ)) - fourierBlock r A =
      (t : ℂ) • fourierBlock u B := bump_sum (fun g => r g) A i _
  have he : permanent (A + bump i (t : ℂ)) • 1 - fourierBlock r (A + bump i (t : ℂ)) =
      (permanent A • 1 - fourierBlock r A) +
      (t : ℂ) • (permanent B • 1 - fourierBlock u B) := by
    rw [sub_eq_iff_eq_add.mp hp, sub_eq_iff_eq_add.mp hf, add_smul, mul_smul, smul_sub]
    abel
  rw [he]
  exact h.add (psd_scale hminor (by exact_mod_cast ht))

theorem fourierBlock_S4_of_singular_correlation {d : ℕ}
    (ρ : Equiv.Perm (Fin 4) →* Matrix (Fin d) (Fin d) ℂ)
    (hρ : ∀ g, ρ g * (ρ g)ᴴ = 1)
    (hsing : ∀ E : Matrix (Fin 4) (Fin 4) ℂ, E.PosSemidef →
      (∀ i, E i i = 1) → E.det = 0 →
      (permanent E • 1 - fourierBlock ρ E).PosSemidef)
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (permanent A • 1 - fourierBlock ρ A).PosSemidef := by
  let v := hA.isHermitian.eigenvalues
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4)) v
    Finset.univ_nonempty
  let t := v k
  have ht : 0 ≤ t := ev_nonneg hA k
  let E := A - (t : ℂ) • 1
  have espec : E = eigConj hA.isHermitian (fun i => (v i : ℂ) - (t : ℂ)) := by
    rw [eig_sub, eig_const, ← eig_self]
  have hE : E.PosSemidef := by
    rw [espec]
    apply eig_psd
    intro i
    exact_mod_cast sub_nonneg.mpr (hk i (Finset.mem_univ i))
  have he0 : E.det = 0 := by
    rw [espec, eig_det]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
  have h0 : (permanent E • 1 - fourierBlock ρ E).PosSemidef :=
    normalized_upper ρ hE (fun C hC hd hc => hsing C hC hd (hc he0))
  let D (i : Fin 4) := bump i (t : ℂ)
  have h1 := add_bump_upper ρ hρ hE h0 0 t ht
  have hE1 := hE.add (bump_psd 0 t ht)
  have h2 := add_bump_upper ρ hρ hE1 h1 1 t ht
  have hE2 := hE1.add (bump_psd 1 t ht)
  have h3 := add_bump_upper ρ hρ hE2 h2 2 t ht
  have hE3 := hE2.add (bump_psd 2 t ht)
  have h4 := add_bump_upper ρ hρ hE3 h3 3 t ht
  have hD : D 0 + D 1 + D 2 + D 3 = (t : ℂ) • (1 : MatN 4) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, bump, Matrix.one_apply]
  have back : E + D 0 + D 1 + D 2 + D 3 = A := by
    calc
      _ = E + (D 0 + D 1 + D 2 + D 3) := by abel
      _ = A := by rw [hD]; exact sub_add_cancel _ _
  change (permanent (E + D 0 + D 1 + D 2 + D 3) • 1 -
    fourierBlock ρ (E + D 0 + D 1 + D 2 + D 3)).PosSemidef at h4
  rwa [back] at h4

theorem posSemidef_S4_of_singular_correlation
    (hsing : ∀ E : Matrix (Fin 4) (Fin 4) ℂ, E.PosSemidef →
      (∀ i, E i i = 1) → E.det = 0 →
      (permanent E • 1 - orbitGram ⊤ E).PosSemidef)
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (permanent A • 1 - orbitGram ⊤ A).PosSemidef := by
  apply orbit4_of_blocks
  intro a
  have hu := unitary_of_adj (reps4 a).rep (reps4 a).adj
  apply fourierBlock_S4_of_singular_correlation _ hu _ hA
  intro E hE hd hdet
  have he := hsing E hE hd hdet
  apply fourierBlock_le_of_orbitGram_le <;> assumption

private def orderPair (i j : Fin 4) : PermN 4 :=
  Equiv.swap 0 i * Equiv.swap 3 (Equiv.swap 0 i j)

private theorem orderPair_spec : ∀ i j : Fin 4, i ≠ j →
    orderPair i j 0 = i ∧ orderPair i j 3 = j := by
  decide

private theorem singular_parameters {E : MatN 4} (hE : E.PosSemidef)
    (hd : ∀ i, E i i = 1) (hz : E.det = 0) (k : Fin 4)
    (ha : 2 < hE.isHermitian.eigenvalues k) :
    let v := hE.isHermitian.eigenvalues
    ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ v k + b + c = 4 ∧
      (∑ i, v i ^ 2) = v k ^ 2 + b ^ 2 + c ^ 2 ∧
      (∏ i, (2 - v i)) = 2 * (2 - v k) * (2 - b) * (2 - c) := by
  let v := hE.isHermitian.eigenvalues
  have hvz : (∏ i, v i) = 0 := by
    have e := (det_spec hE.isHermitian).symm.trans hz
    exact_mod_cast e
  obtain ⟨j, hj⟩ : ∃ j, v j = 0 := by
    simpa using (Finset.prod_eq_zero_iff.mp hvz)
  have hkj : k ≠ j := by
    intro e
    have hk : v k = 0 := e ▸ hj
    change 2 < v k at ha
    linarith
  let s := orderPair k j
  obtain ⟨hs0, hs3⟩ := orderPair_spec k j hkj
  have hs0' : s 0 = k := hs0
  have hs3' : s 3 = j := hs3
  refine ⟨v (s 1), v (s 2), ev_nonneg hE _, ev_nonneg hE _, ?_, ?_, ?_⟩
  · have e := (sum_comp_equiv s v).trans (corr_sum hE.isHermitian hd)
    norm_num [Fin.sum_univ_succ, hs0', hs3', hj] at e
    linarith
  · rw [← sum_comp_equiv s (fun i => v i ^ 2)]
    simp only [Fin.sum_univ_four, hs0', hs3', hj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rfl
  · rw [← prod_comp_equiv s (fun i => 2 - v i)]
    simp only [Fin.prod_univ_four, hs0', hs3', hj, sub_zero]
    dsimp only [v]; ring

private theorem singular_211_upper {E : MatN 4} (hE : E.PosSemidef)
    (hd : ∀ i, E i i = 1) (hz : E.det = 0) :
    (permanent E • 1 - fourierBlock stdSign211Rep E).PosSemidef := by
  by_cases hb : ∀ i, hE.isHermitian.eigenvalues i ≤ 2
  · have hc := corr_complement hE.isHermitian hd hb
    apply fourierBlock_le_of_complement_posSemidef <;>
      first | assumption | exact stdSign211Rep_unitary | decide
  · push Not at hb
    obtain ⟨k, hk⟩ := hb
    let a := hE.isHermitian.eigenvalues k
    obtain ⟨b, c, hb0, hc0, hs, hs2, hp⟩ := singular_parameters hE hd hz k hk
    change a + b + c = 4 at hs
    change 2 < a at hk
    have hb2 : b ≤ 2 := by linarith
    have hc2 : c ≤ 2 := by linarith
    have ident : 2 * (a ^ 2 + b ^ 2 + c ^ 2 - 6) =
        (a - 2) * (3 * a - 2) + (b - c) ^ 2 := by
      rw [show c = 4 - a - b by linarith]
      ring
    have ht : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 - 6 := by
      nlinarith only [ident, sq_nonneg (b - c),
        mul_nonneg (sub_nonneg.mpr hk.le) (show 0 ≤ 3 * a - 2 by linarith)]
    have hprod := mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hb2)) (sub_nonneg.mpr hc2)
    have hn : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 - 6 -
        (2 * (2 - a) * (2 - b) * (2 - c)) / 2 := by
      nlinarith only [ht, hprod]
    apply deficit_of_trace (fft_psd _ stdSign211Rep_unitary hE)
    rw [stdSign211_poly E hd, hz, tr_sq_spec hE.isHermitian, hs2]
    have he := det_shift hE.isHermitian 2
    norm_num only [Complex.ofReal_ofNat] at he
    rw [he, hp]
    have hn' : 0 ≤ ((a ^ 2 + b ^ 2 + c ^ 2 - 6 -
        (2 * (2 - a) * (2 - b) * (2 - c)) / 2 : ℝ) : ℂ) := by exact_mod_cast hn
    convert add_nonneg hn' (mul_nonneg (by norm_num : (0 : ℂ) ≤ 2) (pairs4_nonneg hE)) using 1
    push_cast
    dsimp [a]
    ring

theorem fourierBlock_stdSign211_le_permanent {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A.PosSemidef) :
    (permanent A • 1 - fourierBlock stdSign211Rep A).PosSemidef :=
  fourierBlock_S4_of_singular_correlation _ stdSign211Rep_unitary
    (fun _ hE hd hz => singular_211_upper hE hd hz) hA

theorem fourierBlock_std31_le_permanent_of_complement {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A.PosSemidef) (hB : ((2 : ℂ) • Matrix.diagonal A.diag - A).PosSemidef) :
    (permanent A • 1 - fourierBlock std31Rep A).PosSemidef := by
  apply fourierBlock_le_of_complement_posSemidef <;>
    first | assumption | exact std31Rep_unitary | decide

theorem fourierBlock_std31_le_permanent_of_singular_ge3 {E : Matrix (Fin 4) (Fin 4) ℂ}
    (hE : E.PosSemidef) (hdiag : ∀ i, E i i = 1) (hdet : E.det = 0)
    (hlam : ∃ i, (3 : ℝ) ≤ hE.isHermitian.eigenvalues i) :
    (permanent E • 1 - fourierBlock std31Rep E).PosSemidef := by
  obtain ⟨k, hk⟩ := hlam
  let a := hE.isHermitian.eigenvalues k
  have hk' : 2 < hE.isHermitian.eigenvalues k := by linarith
  obtain ⟨b, c, hb, hc, hs, hs2, hp⟩ := singular_parameters hE hdiag hdet k hk'
  change 3 ≤ a at hk
  change a + b + c = 4 at hs
  have ident : 4 - (a ^ 2 + b ^ 2 + c ^ 2) -
      3 * (2 * (2 - a) * (2 - b) * (2 - c)) / 2 =
      4 * (a - 3) * (a - 1) + (3 * a - 4) * b * c := by
    rw [show c = 4 - a - b by linarith]
    ring
  have hn : 0 ≤ 4 - (a ^ 2 + b ^ 2 + c ^ 2) -
      3 * (2 * (2 - a) * (2 - b) * (2 - c)) / 2 := by
    rw [ident]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hk)) (by linarith))
      (mul_nonneg (mul_nonneg (by linarith) hb) hc)
  apply deficit_of_trace (fft_psd _ std31Rep_unitary hE)
  rw [std31_poly E hdiag, hdet, tr_sq_spec hE.isHermitian, hs2]
  have he := det_shift hE.isHermitian 2
  norm_num only [Complex.ofReal_ofNat] at he
  rw [he, hp]
  have hn' : 0 ≤ ((4 - (a ^ 2 + b ^ 2 + c ^ 2) -
      3 * (2 * (2 - a) * (2 - b) * (2 - c)) / 2 : ℝ) : ℂ) := by exact_mod_cast hn
  convert add_nonneg (mul_nonneg (by norm_num : (0 : ℂ) ≤ 4) (pairs4_nonneg hE)) hn' using 1
  push_cast
  dsimp [a]
  ring

theorem hasPropertyP_S4_of_std31_window
    (hwin : ∀ E : Matrix (Fin 4) (Fin 4) ℂ, (hE : E.PosSemidef) →
      (∀ i, E i i = 1) → E.det = 0 →
      (∃ i, (2 : ℝ) < hE.isHermitian.eigenvalues i) →
      (∀ i, hE.isHermitian.eigenvalues i < (3 : ℝ)) →
      (permanent E • 1 - fourierBlock std31Rep E).PosSemidef) :
    HasPropertyP (⊤ : Subgroup (Equiv.Perm (Fin 4))) := by
  apply property_of_orbit
  intro A hA
  apply posSemidef_S4_of_singular_correlation _ hA
  intro E hE hd hz
  apply orbit4_of_blocks
  intro a
  fin_cases a
  · exact unitLine_upper E
  · exact detLine_upper hE (detLine_ft4 E)
  · exact fourierBlock_match22_le_permanent hE
  · change (permanent E • 1 - fourierBlock std31Rep E).PosSemidef
    by_cases hlow : ∀ i, hE.isHermitian.eigenvalues i ≤ 2
    · exact fourierBlock_std31_le_permanent_of_complement hE
        (corr_complement hE.isHermitian hd hlow)
    · push Not at hlow
      by_cases hhigh : ∃ i, (3 : ℝ) ≤ hE.isHermitian.eigenvalues i
      · exact fourierBlock_std31_le_permanent_of_singular_ge3 hE hd hz hhigh
      · exact hwin E hE hd hz hlow (fun i => lt_of_not_ge fun hi => hhigh ⟨i, hi⟩)
  · exact fourierBlock_stdSign211_le_permanent hE

end LiebSolvable
