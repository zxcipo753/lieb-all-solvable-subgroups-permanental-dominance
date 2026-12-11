module

public import LiebSolvable.LiebCore
public import LiebSolvable.LiebBaselines
public import LiebSolvable.S2WrS4Analytic
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section
namespace LiebSolvable

/-
Partial module. The results below cover the slot-product estimates, the
diagonal-basis Hilbert–Schmidt estimate, variational compression, and the
three-pair polynomial bound.

I did not complete the identification of the single-swap Fock term with
the slot energy or the transport through the successive pair balancings.
The three requested end-to-end theorems therefore remain unproved here.
No Lean build was run.
-/

theorem wr_four_slot_product (l μ : Fin 4 → ℝ)
    (h : ∀ i, l i ^ 4 = 1 + 8 * μ i) :
    (∏ i, l i) ≤ 1 + 2 * ∑ i, μ i := by
  have four (a b c d : ℝ) :
      4 * (a * b * c * d) ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
    nlinarith only [sq_nonneg (a ^ 2 - b ^ 2),
      sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a * b - c * d)]
  simp [Fin.prod_univ_succ, Fin.sum_univ_succ]
  nlinarith only [four (l 0) (l 1) (l 2) (l 3), h 0, h 1, h 2, h 3]

theorem wr_six_slot_product (l μ : Fin 6 → ℝ)
    (h : ∀ i, l i ^ 6 = 1 + 12 * μ i) :
    (∏ i, l i) ≤ 1 + 2 * ∑ i, μ i := by
  have three (a b c : ℝ) :
      3 * (a * b * c) ^ 2 ≤ a ^ 6 + b ^ 6 + c ^ 6 := by
    have hs : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
    have hd : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 +
        (c ^ 2 - a ^ 2) ^ 2 := by positivity
    nlinarith only [mul_nonneg hs hd]
  simp [Fin.prod_univ_succ, Fin.sum_univ_succ]
  nlinarith only [three (l 0) (l 1) (l 2), three (l 3) (l 4) (l 5),
    sq_nonneg (l 0 * l 1 * l 2 - l 3 * l 4 * l 5),
    h 0, h 1, h 2, h 3, h 4, h 5]

/-- The factors stay positive when either mode has zero weight. -/
theorem wr_four_mode_factors {a b u v : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (hu : u ^ 4 = 1 + 8 * a ^ 2) (hv : v ^ 4 = 1 + 8 * b ^ 2) :
    ∃ g h : ℝ, 0 < g ∧ 0 < h ∧
      a ^ 2 = g * (u ^ 2 - 1) ∧ b ^ 2 = h * (v ^ 2 - 1) ∧
      (6 / 5 : ℝ) * (g + h) ≤ 1 := by
  refine ⟨(u ^ 2 + 1) / 8, (v ^ 2 + 1) / 8,
    by positivity, by positivity, ?_, ?_, ?_⟩
  · nlinarith only [hu]
  · nlinarith only [hv]
  · nlinarith only [hu, hv, hab, sq_nonneg (u ^ 2 - v ^ 2),
      sq_nonneg (u ^ 2 + v ^ 2 - 14 / 3)]

private theorem wr_le_of_cube_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (h : x ^ 3 ≤ y ^ 3) : x ≤ y := by
  by_contra! hxy
  have hp : 0 < (x - y) * (x ^ 2 + x * y + y ^ 2) :=
    mul_pos (sub_pos.mpr hxy) (by positivity)
  nlinarith only [hp, h]

private theorem wr_six_mode_sum {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u ^ 3 + v ^ 3 = 14) :
    (10 / 11 : ℝ) * ((u ^ 2 + u + 1) / 12 + (v ^ 2 + v + 1) / 12) ≤ 1 := by
  have h₁ : u + v ≤ 383 / 100 := by
    apply wr_le_of_cube_le (add_nonneg hu hv) (by norm_num)
    calc
      (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) := by
        nlinarith only [mul_nonneg (sq_nonneg (u - v)) (add_nonneg hu hv)]
      _ ≤ (383 / 100 : ℝ) ^ 3 := by rw [hs]; norm_num
  have h₂ : u ^ 2 + v ^ 2 ≤ 732 / 100 := by
    apply wr_le_of_cube_le (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    calc
      (u ^ 2 + v ^ 2) ^ 3 ≤ 2 * (u ^ 3 + v ^ 3) ^ 2 := by
        have hp : 0 ≤ (u - v) ^ 2 *
            (u ^ 4 + 2 * u ^ 3 * v + 2 * u * v ^ 3 + v ^ 4) := by positivity
        nlinarith only [hp]
      _ ≤ (732 / 100 : ℝ) ^ 3 := by rw [hs]; norm_num
  linarith only [h₁, h₂]

theorem wr_six_mode_factors {a b u v : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (hu : u ^ 6 = 1 + 12 * a ^ 2) (hv : v ^ 6 = 1 + 12 * b ^ 2) :
    ∃ g h : ℝ, 0 < g ∧ 0 < h ∧
      a ^ 2 = g * (u ^ 2 - 1) ∧ b ^ 2 = h * (v ^ 2 - 1) ∧
      (10 / 11 : ℝ) * (g + h) ≤ 1 := by
  refine ⟨(u ^ 4 + u ^ 2 + 1) / 12, (v ^ 4 + v ^ 2 + 1) / 12,
    by positivity, by positivity, ?_, ?_, ?_⟩
  · nlinarith only [hu]
  · nlinarith only [hv]
  · have hs : (u ^ 2) ^ 3 + (v ^ 2) ^ 3 = 14 := by
      nlinarith only [hu, hv, hab]
    nlinarith only [wr_six_mode_sum (sq_nonneg u) (sq_nonneg v) hs]

private theorem wr_two_mode_cauchy {g h t : ℝ} (hg : 0 < g) (hh : 0 < h)
    (ht : 0 ≤ t) (hgain : t * (g + h) ≤ 1) (z w : ℂ) :
    t * Complex.normSq (z + w) ≤ Complex.normSq z / g + Complex.normSq w / h := by
  let D := Complex.normSq z / g + Complex.normSq w / h
  have hD : 0 ≤ D := add_nonneg
    (div_nonneg (Complex.normSq_nonneg _) hg.le)
    (div_nonneg (Complex.normSq_nonneg _) hh.le)
  have hid : (g + h) * D - Complex.normSq (z + w) =
      ((h * z.re - g * w.re) ^ 2 + (h * z.im - g * w.im) ^ 2) / (g * h) := by
    dsimp only [D]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    field_simp [hg.ne', hh.ne']; ring
  have hcs : Complex.normSq (z + w) ≤ (g + h) * D := by
    apply sub_nonneg.mp
    rw [hid]
    exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos hg hh).le
  calc
    t * Complex.normSq (z + w) ≤ t * ((g + h) * D) :=
      mul_le_mul_of_nonneg_left hcs ht
    _ = (t * (g + h)) * D := by ring
    _ ≤ D := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hgain hD

theorem wr_diagonal_hs_bound {κ : Type*} [Fintype κ]
    (l : κ → ℝ) (hl : ∀ k, 1 ≤ l k) {i j : κ} (hij : i ≠ j)
    {a b g h t : ℝ} (hg : 0 < g) (hh : 0 < h) (ht : 0 ≤ t)
    (hgain : t * (g + h) ≤ 1)
    (ha : a ^ 2 = g * (l i ^ 2 - 1)) (hb : b ^ 2 = h * (l j ^ 2 - 1))
    (X : Matrix κ κ ℂ) :
    t * Complex.normSq ((a : ℂ) * X i i + (b : ℂ) * X j j) ≤
      ∑ k, ∑ m, (l k * l m - 1) * Complex.normSq (X k m) := by
  classical
  let F (k m : κ) := (l k * l m - 1) * Complex.normSq (X k m)
  have hF (k m : κ) : 0 ≤ F k m := by
    have hp : 1 ≤ l k * l m := by
      simpa only [one_mul] using
        mul_le_mul (hl k) (hl m) (zero_le_one : (0 : ℝ) ≤ 1)
          (le_trans zero_le_one (hl k))
    exact mul_nonneg (sub_nonneg.mpr hp) (Complex.normSq_nonneg _)
  have entry (c d v : ℝ) (hv : 0 < v) (hc : c ^ 2 = v * (d ^ 2 - 1)) (z : ℂ) :
      Complex.normSq ((c : ℂ) * z) / v = (d * d - 1) * Complex.normSq z := by
    calc
      _ = (c ^ 2 * Complex.normSq z) / v := by
        simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      _ = _ := by rw [hc]; field_simp [hv.ne']
  have hc := wr_two_mode_cauchy hg hh ht hgain ((a : ℂ) * X i i) ((b : ℂ) * X j j)
  rw [entry a (l i) g hg ha _, entry b (l j) h hh hb _] at hc
  calc
    _ ≤ F i i + F j j := hc
    _ = ∑ k ∈ ({i, j} : Finset κ), F k k := by simp [hij]
    _ ≤ ∑ k, F k k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hF k k)
    _ ≤ ∑ k, ∑ m, F k m := Finset.sum_le_sum fun k _ =>
      Finset.single_le_sum (fun m _ => hF k m) (Finset.mem_univ k)

/-- Terminal transfer for the entries of two positive semidefinite summands. -/
theorem wr_terminal_transfer_of_minors {a b c d x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x ^ 2 ≤ a * b) (hy : y ^ 2 ≤ c * d) :
    a * b + (5 / 3 : ℝ) * x ^ 2 ≤ (a + c) * (b + d) + 2 * (x + y) ^ 2 := by
  have hp : x ^ 2 * y ^ 2 ≤ (a * b) * (c * d) :=
    mul_le_mul hx hy (sq_nonneg y) (mul_nonneg ha hb)
  have hs : 0 ≤ a * d + b * c := add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hc)
  have hcross : 0 ≤ a * d + b * c + 2 * x * y := by
    by_contra! hn
    have h₁ : 0 < -(2 * x * y) - (a * d + b * c) := by linarith only [hn]
    have h₂ : 0 < -(2 * x * y) + (a * d + b * c) := by linarith only [hn, hs]
    nlinarith only [mul_pos h₁ h₂, hp, sq_nonneg (a * d - b * c)]
  nlinarith only [hcross, hy, sq_nonneg (x + 3 * y)]

/-- Here `δ` is the leading diagonal entry of the residual matrix.
The same test vector works for `δ = 0`. -/
theorem wr_variational_compression {D δ q : ℝ} (hδ : 0 ≤ δ) (hq : 0 < q)
    (a b : ℂ)
    (hR : ∀ u v : ℝ, 0 ≤ D + 2 * (u * b.re + v * b.im) + δ * (u ^ 2 + v ^ 2)) :
    q / (1 + δ * q) * Complex.normSq a ≤ D + q * Complex.normSq (a + b) := by
  let m := 1 + δ * q
  have hm : 0 < m := by dsimp [m]; positivity
  have htest := hR (q * a.re / m) (q * a.im / m)
  have hsquare : 0 ≤ q * ((a.re + b.re - a.re / m) ^ 2 +
      (a.im + b.im - a.im / m) ^ 2) :=
    mul_nonneg hq.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply sub_nonneg.mp
  calc
    0 ≤ (D + 2 * ((q * a.re / m) * b.re + (q * a.im / m) * b.im) +
          δ * ((q * a.re / m) ^ 2 + (q * a.im / m) ^ 2)) +
          q * ((a.re + b.re - a.re / m) ^ 2 + (a.im + b.im - a.im / m) ^ 2) :=
      add_nonneg htest hsquare
    _ = D + q * Complex.normSq (a + b) - q / (1 + δ * q) * Complex.normSq a := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
      dsimp only [m]
      field_simp [show 1 + δ * q ≠ 0 from hm.ne']; ring

private theorem wr_Q_upper_of_quadratic_form {s a b c d e : ℝ} (hs : 0 < s)
    (H : ∀ x y z : ℝ, 0 ≤ s * x ^ 2 + c * y ^ 2 + e * z ^ 2 +
      2 * a * x * y + 2 * b * x * z + 2 * d * y * z) :
    c * b ^ 2 + e * a ^ 2 + 2 * a * b * d ≤ 2 * s * (c * e + d ^ 2) := by
  have hR (y z : ℝ) : 0 ≤ (s * c - a ^ 2) * y ^ 2 +
      2 * (s * d - a * b) * y * z + (s * e - b ^ 2) * z ^ 2 := by
    by_contra! hn
    nlinarith only [mul_neg_of_pos_of_neg hs hn, H (-(a * y + b * z)) (s * y) (s * z)]
  have hc : 0 ≤ s * c - a ^ 2 := by simpa using hR 1 0
  have he : 0 ≤ s * e - b ^ 2 := by simpa using hR 0 1
  by_contra! hn
  nlinarith only [mul_neg_of_pos_of_neg hs (sub_neg.mpr hn), hR b a,
    mul_nonneg hc he, sq_nonneg (s * d - a * b)]

theorem wr_three_pair_Q_upper {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) (hs : 0 < S 0 0) :
    S 1 1 * (S 0 2) ^ 2 + S 2 2 * (S 0 1) ^ 2 +
      2 * S 0 1 * S 0 2 * S 1 2 ≤
      2 * S 0 0 * (S 1 1 * S 2 2 + (S 1 2) ^ 2) := by
  classical
  apply wr_Q_upper_of_quadratic_form hs
  intro x y z
  let v : Fin 3 → ℝ := ![x, y, z]
  have hq : 0 ≤ star v ⬝ᵥ (S *ᵥ v) := hS.dotProduct_mulVec_nonneg v
  have hsym (i j : Fin 3) : S j i = S i j := by
    have hh : S.conjTranspose = S := hS.isHermitian
    simpa [Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hh
  have hraw :
      0 ≤ x * (S 0 0 * x + S 0 1 * y + S 0 2 * z) +
          y * (S 1 0 * x + S 1 1 * y + S 1 2 * z) +
          z * (S 2 0 * x + S 2 1 * y + S 2 2 * z) := by
    simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc] using hq
  rw [hsym 0 1, hsym 0 2, hsym 1 2] at hraw
  nlinarith only [hraw]

theorem wr_rank_one_pair_compression {r s a b c d e : ℝ}
    (hr : 1 ≤ r) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hp : 0 < c * e + d ^ 2) (hq₀ : 0 ≤ c * b ^ 2 + e * a ^ 2 + 2 * a * b * d)
    (hq₂ : c * b ^ 2 + e * a ^ 2 + 2 * a * b * d ≤ 2 * (s * (c * e + d ^ 2))) :
    let u := 6 / (11 * r - 6)
    s * (c * e + d ^ 2) + (c * b ^ 2 + e * a ^ 2 + 2 * a * b * d) +
      (2 / 3 : ℝ) * s * d ^ 2 ≤
      r * s * ((c + u * a ^ 2 / s) * (e + u * b ^ 2 / s) +
        (5 / 3 : ℝ) * (d + u * a * b / s) ^ 2) := by
  let u := 6 / (11 * r - 6)
  let p := c * e + d ^ 2
  let Q := c * b ^ 2 + e * a ^ 2 + 2 * a * b * d
  let C := c + u * a ^ 2 / s
  let E := e + u * b ^ 2 / s
  let z := d + u * a * b / s
  have hu : 0 ≤ u := div_nonneg (by norm_num) (by linarith only [hr])
  have hp' : 0 < p := hp
  have hsp : 0 < s * p := mul_pos hs hp'
  have h₀ : 0 ≤ Q / (s * p) := div_nonneg hq₀ hsp.le
  have h₂ : Q / (s * p) ≤ 2 := (div_le_iff₀ hsp).2 hq₂
  have hgain : 1 + Q / (s * p) ≤ r * (1 + u * (Q / (s * p))) :=
    wr_compression_gain hr h₀ h₂
  have hbase : s * p + Q ≤ r * (s * p + u * Q) := calc
    s * p + Q = (1 + Q / (s * p)) * (s * p) := by
      field_simp [hs.ne', hp'.ne']
    _ ≤ (r * (1 + u * (Q / (s * p)))) * (s * p) :=
      mul_le_mul_of_nonneg_right hgain hsp.le
    _ = r * (s * p + u * Q) := by field_simp [hs.ne', hp'.ne']
  have hupdate : s * p + u * Q ≤ s * (C * E + z ^ 2) := by
    apply sub_nonneg.mp
    calc
      0 ≤ 2 * (u * a * b) ^ 2 / s := by positivity
      _ = s * (C * E + z ^ 2) - (s * p + u * Q) := by
        dsimp only [C, E, z, p, Q]
        field_simp [hs.ne']; ring
  have hz : d ≤ z := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (mul_nonneg hu ha) hb) hs.le)
  have hz₂ : d ^ 2 ≤ z ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (add_nonneg (hd.trans hz) hd)]
  have hsurplus : s * d ^ 2 ≤ r * (s * z ^ 2) := calc
    s * d ^ 2 ≤ s * z ^ 2 := mul_le_mul_of_nonneg_left hz₂ hs.le
    _ ≤ r * (s * z ^ 2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg hs.le (sq_nonneg z))]
  have hper := hbase.trans (mul_le_mul_of_nonneg_left hupdate (le_trans zero_le_one hr))
  change s * p + Q + (2 / 3 : ℝ) * s * d ^ 2 ≤
    r * s * (C * E + (5 / 3 : ℝ) * z ^ 2)
  nlinarith only [hper, hsurplus]

end LiebSolvable
