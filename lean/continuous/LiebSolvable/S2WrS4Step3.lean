module

public import LiebSolvable.LiebCore
public import LiebSolvable.LiebBaselines
public import LiebSolvable.FirstOrderFockCut
public import LiebSolvable.S2WrS4Analytic
public import LiebSolvable.S2WrS4Step2

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section
namespace LiebSolvable

/-!
Two-mode support of a diagonalized pair, terminal balanced-pair Fock estimate,
and three-pair variational compression for the pure-analytic proof of `P(S_2 ≀ S_4)`.
-/

private theorem wr_pairE_two_columns {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p q : κ → ℂ) :
    ∃ C : Matrix κ (Fin 2) ℂ, pairE p q = C * Cᴴ := by
  classical
  let C : Matrix κ (Fin 2) ℂ := fun i => ![p i, q i]
  refine ⟨C, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.conjTranspose_apply]
  simp [C, pairE]

private def wrPrincipalThree {κ : Type*} (M : Matrix κ κ ℂ) (i j k : κ) : ℂ :=
  M i i * (M j j * M k k - M j k * M k j) -
  M i j * (M j i * M k k - M j k * M k i) +
  M i k * (M j i * M k j - M j j * M k i)

private theorem wr_two_columns_three_diagonal {κ : Type*} [DecidableEq κ]
    (C : Matrix κ (Fin 2) ℂ) (e : κ → ℂ) (h : C * Cᴴ = Matrix.diagonal e)
    (i j k : κ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    e i = 0 ∨ e j = 0 ∨ e k = 0 := by
  have hz : wrPrincipalThree (C * Cᴴ) i j k = 0 := by
    simp only [wrPrincipalThree, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]
    ring
  rw [h] at hz
  simpa [wrPrincipalThree, Matrix.diagonal, hij, hik, hjk,
    Ne.symm hij, Ne.symm hik, Ne.symm hjk, mul_eq_zero] using hz

theorem wr_pairE_diagonal_support {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nontrivial κ] (p q : κ → ℂ) (U : Matrix κ κ ℂ) (e : κ → ℝ)
    (hdiag : Uᴴ * pairE p q * U = Matrix.diagonal fun k => (e k : ℂ)) :
    ∃ i j : κ, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → e k = 0 := by
  classical
  obtain ⟨C, hC⟩ := wr_pairE_two_columns p q
  let R := Uᴴ * C
  have hR : R * Rᴴ = Matrix.diagonal fun k => (e k : ℂ) := by
    rw [← hdiag, hC]
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  by_cases h₁ : ∃ i, e i ≠ 0
  · obtain ⟨i, hi⟩ := h₁
    by_cases h₂ : ∃ j, j ≠ i ∧ e j ≠ 0
    · obtain ⟨j, hji, hj⟩ := h₂
      refine ⟨i, j, Ne.symm hji, ?_⟩
      intro k hki hkj
      have hz := wr_two_columns_three_diagonal R _ hR i j k
        (Ne.symm hji) (Ne.symm hki) (Ne.symm hkj)
      simpa [hi, hj] using hz
    · obtain ⟨j, hj⟩ := exists_ne i
      refine ⟨i, j, Ne.symm hj, ?_⟩
      intro k hki _
      by_contra hk
      exact h₂ ⟨k, hki, hk⟩
  · obtain ⟨i, j, hij⟩ := exists_pair_ne κ
    refine ⟨i, j, hij, ?_⟩
    intro k _ _
    by_contra hk
    exact h₁ ⟨k, hk⟩

private theorem wr_re_star_mul_self (z : ℂ) :
    (star z * z).re = Complex.normSq z := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

private theorem wr_trace_square_bound {κ : Type*} [Fintype κ]
    (Y : Matrix κ κ ℂ) :
    (Y * Y).trace.re ≤ (Yᴴ * Y).trace.re := by
  classical
  have hp (a b : ℂ) :
      2 * (a * b).re ≤ Complex.normSq a + Complex.normSq b := by
    simp only [Complex.mul_re, Complex.normSq_apply]
    nlinarith only [sq_nonneg (a.re - b.re), sq_nonneg (a.im + b.im)]
  have h :
      (∑ i, ∑ j, 2 * (Y i j * Y j i).re) ≤
      ∑ i, ∑ j, (Complex.normSq (Y i j) + Complex.normSq (Y j i)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp _ _
  have hswap : (∑ i, ∑ j, Complex.normSq (Y i j)) =
      ∑ i, ∑ j, Complex.normSq (Y j i) := Finset.sum_comm
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h
  rw [hswap] at h
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, wr_re_star_mul_self]
  linarith only [h]

private theorem wr_trace_two_bound (T : Matrix (Fin 2) (Fin 2) ℂ) :
    T.trace.re ^ 2 ≤ 2 * (Tᴴ * T).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.add_re, wr_re_star_mul_self, Complex.normSq_apply]
  nlinarith only [sq_nonneg ((T 0 0).re - (T 1 1).re),
    sq_nonneg (T 0 0).im, sq_nonneg (T 1 1).im,
    sq_nonneg (T 0 1).re, sq_nonneg (T 0 1).im,
    sq_nonneg (T 1 0).re, sq_nonneg (T 1 0).im]

private theorem wr_rank_two_terminal_trace {κ : Type*} [Fintype κ]
    (C : Matrix κ (Fin 2) ℂ) (G : Matrix κ κ ℂ) (hG : G.IsHermitian) :
    (C * Cᴴ * G).trace.re ^ 2 ≤
      2 * (((C * Cᴴ) * (C * Cᴴ)) * (G * G)).trace.re := by
  classical
  let E := C * Cᴴ
  let V := Cᴴ * G
  have he : Eᴴ = E := by simp [E, Matrix.conjTranspose_mul]
  have hg : Gᴴ = G := hG
  have ht : (V * C)ᴴ = V * C := by
    simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hg, Matrix.mul_assoc]
  have hy : C * V = E * G := by simp only [V, E, Matrix.mul_assoc]
  have h₁ : (V * C).trace = (E * G).trace :=
    (Matrix.trace_mul_comm V C).trans (congrArg Matrix.trace hy)
  have h₂ : ((V * C) * (V * C)).trace = ((E * G) * (E * G)).trace := by
    calc
      _ = (V * ((C * V) * C)).trace := by simp only [Matrix.mul_assoc]
      _ = (((C * V) * C) * V).trace := Matrix.trace_mul_comm _ _
      _ = ((C * V) * (C * V)).trace := by rw [Matrix.mul_assoc (C * V) C V]
      _ = _ := by rw [hy]
  have h₃ : ((E * G)ᴴ * (E * G)).trace = ((E * E) * (G * G)).trace := by
    rw [Matrix.conjTranspose_mul, hg, he]
    calc
      _ = (G * ((E * E) * G)).trace := by simp only [Matrix.mul_assoc]
      _ = (((E * E) * G) * G).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [Matrix.mul_assoc (E * E) G G]
  have ha := wr_trace_two_bound (V * C)
  rw [ht, h₁, h₂] at ha
  have hb := wr_trace_square_bound (E * G)
  rw [h₃] at hb
  exact ha.trans (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem wr_terminal_balanced_fock {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p q v w : κ → ℂ)
    (hp : (∑ c, star (p c) * p c) = ∑ c, star (q c) * q c)
    (hv : (∑ c, star (v c) * v c) = ∑ c, star (w c) * w c) :
    (permanent (gramMatrix (![p, q] : Fin 2 → κ → ℂ))).re *
        (permanent (gramMatrix (![v, w] : Fin 2 → κ → ℂ))).re +
      2 * ((pairE p q * pairE v w).trace.re / 2) ^ 2 ≤
    (permanent (gramMatrix (Sum.elim (![p, q] : Fin 2 → κ → ℂ)
      (![v, w] : Fin 2 → κ → ℂ)))).re := by
  classical
  have hf := first_order_fock_cut (0 : Fin 2) (0 : Fin 2)
    (![p, q] : Fin 2 → κ → ℂ) (![v, w] : Fin 2 → κ → ℂ)
  rw [oneSlotDensity_pair_balanced p q hp, oneSlotDensity_pair_balanced v w hv] at hf
  norm_num [Fintype.card_fin, Nat.factorial] at hf
  obtain ⟨C, hC⟩ := wr_pairE_two_columns p q
  have ht := wr_rank_two_terminal_trace C (pairE v w) (pairE_isHermitian v w)
  rw [← hC] at ht
  nlinarith only [hf, ht]

def wrTailQuadratic (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : ℝ) : ℝ :=
  M 1 1 * x ^ 2 + 2 * M 1 2 * x * y + M 2 2 * y ^ 2

def wrTailCoupling (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : ℝ) : ℝ :=
  M 0 1 * x + M 0 2 * y

private theorem wr_real_psd_symm {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (i j : n) : M j i = M i j := by
  have h : Mᴴ = M := hM.isHermitian
  simpa [Matrix.conjTranspose_apply] using congrArg (fun N : Matrix n n ℝ => N i j) h

private theorem wr_three_test {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.PosSemidef) (u x y : ℝ) :
    0 ≤ wrTailQuadratic M x y + 2 * u * wrTailCoupling M x y + M 0 0 * u ^ 2 := by
  have h := hM.dotProduct_mulVec_nonneg (![u, x, y] : Fin 3 → ℝ)
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, wr_real_psd_symm hM 0 1,
    wr_real_psd_symm hM 0 2, wr_real_psd_symm hM 1 2] at h
  unfold wrTailQuadratic wrTailCoupling
  nlinarith only [h]

theorem wr_matrix_compression {B S : Matrix (Fin 3) (Fin 3) ℝ}
    (hBS : (B - S).PosSemidef) {r : ℝ} (hr : 1 ≤ r) (hs : 0 < S 0 0)
    (h00 : B 0 0 = r * S 0 0) (x y : ℝ) :
    wrTailQuadratic S x y + (6 / (11 * r - 6) / S 0 0) * (wrTailCoupling S x y) ^ 2 ≤
    wrTailQuadratic B x y + ((6 / 5 : ℝ) / B 0 0) * (wrTailCoupling B x y) ^ 2 := by
  let δ := (r - 1) * S 0 0
  let q := (6 / 5 : ℝ) / (r * S 0 0)
  let D := wrTailQuadratic (B - S) x y
  let a := wrTailCoupling S x y
  let b := wrTailCoupling (B - S) x y
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hδ : 0 ≤ δ := mul_nonneg (sub_nonneg.mpr hr) hs.le
  have hq : 0 < q := div_pos (by norm_num) (mul_pos hr' hs)
  have hd : (B - S) 0 0 = δ := by
    change B 0 0 - S 0 0 = (r - 1) * S 0 0
    rw [h00]
    ring
  have hR (u v : ℝ) :
      0 ≤ D + 2 * (u * (b : ℂ).re + v * (b : ℂ).im) + δ * (u ^ 2 + v ^ 2) := by
    have h := wr_three_test hBS u x y
    rw [hd] at h
    change 0 ≤ D + 2 * u * b + δ * u ^ 2 at h
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
    nlinarith only [h, mul_nonneg hδ (sq_nonneg v)]
  have hgain : 0 < 11 * r - 6 := by linarith only [hr]
  have hden : 0 < 1 + δ * q :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hδ hq.le)
  have hc : q / (1 + δ * q) = 6 / (11 * r - 6) / S 0 0 := by
    have h1 : 1 + δ * q = (11 * r - 6) / (5 * r) := by
      dsimp only [q, δ]
      have hrne : r ≠ 0 := hr'.ne'
      have hsne : S 0 0 ≠ 0 := hs.ne'
      field_simp
      ring
    rw [h1]
    dsimp only [q]
    have hgain' : 11 * r - 6 ≠ 0 := hgain.ne'
    have hrne : r ≠ 0 := hr'.ne'
    have hsne : S 0 0 ≠ 0 := hs.ne'
    field_simp
  have hab : a + b = wrTailCoupling B x y := by
    simp only [a, b, wrTailCoupling, Matrix.sub_apply]
    ring
  have hD : D = wrTailQuadratic B x y - wrTailQuadratic S x y := by
    simp only [D, wrTailQuadratic, Matrix.sub_apply]
    ring
  have hn (z : ℝ) : Complex.normSq (z : ℂ) = z ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
  have hv := wr_variational_compression hδ hq (a : ℂ) (b : ℂ) hR
  rw [← Complex.ofReal_add, hab, hc, hD] at hv
  simp only [hn] at hv
  rw [h00]
  change wrTailQuadratic S x y + (6 / (11 * r - 6) / S 0 0) * a ^ 2 ≤
    wrTailQuadratic B x y + q * (wrTailCoupling B x y) ^ 2
  linarith only [hv]

private def wrBinaryForm (a b x u v : ℝ) : ℝ :=
  a * u ^ 2 + 2 * x * u * v + b * v ^ 2

private theorem wr_binary_minors {a b x : ℝ}
    (h : ∀ u v, 0 ≤ wrBinaryForm a b x u v) :
    0 ≤ a ∧ 0 ≤ b ∧ x ^ 2 ≤ a * b := by
  have ha : 0 ≤ a := by simpa [wrBinaryForm] using h 1 0
  have hb : 0 ≤ b := by simpa [wrBinaryForm] using h 0 1
  refine ⟨ha, hb, ?_⟩
  by_cases hz : a = 0
  · have h₀ := h (-(b + 1)) x
    simp only [wrBinaryForm, hz, zero_mul, zero_add] at h₀ ⊢
    nlinarith only [h₀, mul_nonneg hb (sq_nonneg x)]
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    by_contra hn
    have hneg := mul_neg_of_pos_of_neg ha' (sub_neg.mpr (lt_of_not_ge hn))
    have ht := h (-x) a
    unfold wrBinaryForm at ht
    nlinarith only [hneg, ht]

private theorem wr_terminal_compare {a b x c d y F : ℝ}
    (h₀ : ∀ u v, 0 ≤ wrBinaryForm a b x u v)
    (h₁ : ∀ u v, wrBinaryForm a b x u v ≤ wrBinaryForm c d y u v)
    (hend : c * d + 2 * y ^ 2 ≤ F) :
    a * b + (5 / 3 : ℝ) * x ^ 2 ≤ F := by
  obtain ⟨ha, hb, hx⟩ := wr_binary_minors h₀
  have hdiff (u v : ℝ) : 0 ≤ wrBinaryForm (c - a) (d - b) (y - x) u v := by
    have h := h₁ u v
    unfold wrBinaryForm at h ⊢
    nlinarith only [h]
  obtain ⟨hc, hd, hy⟩ := wr_binary_minors hdiff
  calc
    _ ≤ (a + (c - a)) * (b + (d - b)) + 2 * (x + (y - x)) ^ 2 :=
      wr_terminal_transfer_of_minors ha hb hc hd hx hy
    _ = c * d + 2 * y ^ 2 := by ring
    _ ≤ F := hend

theorem wr_three_pair_elimination {S B : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) (hBS : (B - S).PosSemidef) (hs : 0 < S 0 0)
    (ha : 0 ≤ S 0 1) (hb : 0 ≤ S 0 2) (hd : 0 ≤ S 1 2)
    (hp : 0 < S 1 1 * S 2 2 + (S 1 2) ^ 2) {m n z F : ℝ}
    (hnext : ∀ x y, wrTailQuadratic B x y +
      ((6 / 5 : ℝ) / B 0 0) * (wrTailCoupling B x y) ^ 2 ≤
      m * x ^ 2 + 2 * z * x * y + n * y ^ 2)
    (hend : m * n + 2 * z ^ 2 ≤ F) :
    S 0 0 * (S 1 1 * S 2 2 + (S 1 2) ^ 2) +
      (S 1 1 * (S 0 2) ^ 2 + S 2 2 * (S 0 1) ^ 2 + 2 * S 0 1 * S 0 2 * S 1 2) +
      (2 / 3 : ℝ) * S 0 0 * (S 1 2) ^ 2 ≤ B 0 0 * F := by
  let r := B 0 0 / S 0 0
  have hdiff : 0 ≤ B 0 0 - S 0 0 := by
    simpa [wrTailQuadratic, wrTailCoupling] using wr_three_test hBS 1 0 0
  have hr : 1 ≤ r := (le_div_iff₀ hs).2 (by simpa using sub_nonneg.mp hdiff)
  have h00 : B 0 0 = r * S 0 0 := by
    dsimp only [r]
    exact (div_mul_cancel₀ _ hs.ne').symm
  let u := 6 / (11 * r - 6)
  let α := u / S 0 0
  let c := S 1 1 + α * (S 0 1) ^ 2
  let e := S 2 2 + α * (S 0 2) ^ 2
  let d := S 1 2 + α * S 0 1 * S 0 2
  have hα : 0 ≤ α :=
    div_nonneg (div_nonneg (by norm_num) (by linarith only [hr])) hs.le
  have hform (x y : ℝ) : wrBinaryForm c e d x y =
      wrTailQuadratic S x y + α * (wrTailCoupling S x y) ^ 2 := by
    simp only [wrBinaryForm, c, e, d, wrTailQuadratic, wrTailCoupling]
    ring
  have h₀ (x y : ℝ) : 0 ≤ wrBinaryForm c e d x y := by
    rw [hform]
    have ht : 0 ≤ wrTailQuadratic S x y := by simpa using wr_three_test hS 0 x y
    exact add_nonneg ht (mul_nonneg hα (sq_nonneg _))
  have h₁ (x y : ℝ) : wrBinaryForm c e d x y ≤ wrBinaryForm m n z x y := by
    rw [hform]
    exact (wr_matrix_compression hBS hr hs h00 x y).trans (hnext x y)
  have hZ := wr_terminal_compare h₀ h₁ hend
  have hc : 0 ≤ S 1 1 := by
    simpa [wrTailQuadratic, wrTailCoupling] using wr_three_test hS 0 1 0
  have he : 0 ≤ S 2 2 := by
    simpa [wrTailQuadratic, wrTailCoupling] using wr_three_test hS 0 0 1
  have hQ : 0 ≤ S 1 1 * (S 0 2) ^ 2 + S 2 2 * (S 0 1) ^ 2 +
      2 * S 0 1 * S 0 2 * S 1 2 :=
    add_nonneg (add_nonneg (mul_nonneg hc (sq_nonneg _)) (mul_nonneg he (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb) hd)
  have hR := wr_rank_one_pair_compression hr hs ha hb hd hp hQ
    (by simpa only [mul_assoc] using wr_three_pair_Q_upper hS hs)
  have hfactor :
      (S 1 1 + u * (S 0 1) ^ 2 / S 0 0) * (S 2 2 + u * (S 0 2) ^ 2 / S 0 0) +
        (5 / 3 : ℝ) * (S 1 2 + u * S 0 1 * S 0 2 / S 0 0) ^ 2 =
      c * e + (5 / 3 : ℝ) * d ^ 2 := by
    simp only [c, e, d, α, div_eq_mul_inv]
    ring
  change _ ≤ r * S 0 0 *
    ((S 1 1 + u * (S 0 1) ^ 2 / S 0 0) * (S 2 2 + u * (S 0 2) ^ 2 / S 0 0) +
      (5 / 3 : ℝ) * (S 1 2 + u * S 0 1 * S 0 2 / S 0 0) ^ 2) at hR
  rw [hfactor] at hR
  calc
    _ ≤ r * S 0 0 * (c * e + (5 / 3 : ℝ) * d ^ 2) := hR
    _ ≤ r * S 0 0 * F :=
      mul_le_mul_of_nonneg_left hZ (mul_nonneg (by linarith only [hr]) hs.le)
    _ = B 0 0 * F := by rw [h00]

end LiebSolvable
