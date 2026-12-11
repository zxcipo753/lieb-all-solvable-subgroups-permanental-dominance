module

public import LiebSolvable.LiebCore

@[expose] public section

/-!
# FirstOrderFockCut: Universal First-Order Fock Cut Inequality

Proves the universal first-order Fock cut inequality directly on top of
`LiebSolvable.LiebCore`'s `sum_fockSwapTerm` and `fockSwapTerm_nonneg`:
for any finite nonempty `α, β` and Gram vector families `u : α → κ → ℂ`, `v : β → κ → ℂ`,
```
(per (gramMatrix u)).re * (per (gramMatrix v)).re +
  (|α| * |β| / (|α|! * |β|!)) * (oneSlotDensity u i₀ * oneSlotDensity v j₀).trace.re
  ≤ (per (gramMatrix (Sum.elim u v))).re
```
This single theorem simultaneously supplies:
- Pass 18's `eq:frame-cut` for `FrameInductionComplete`,
- Eq. (3) (both `ν = 4` and `ν = 6`) for `S2WrS4Complete`,
- Eq. (6) (`P_end ≥ P_k P_l + Tr(E_k^2 E_l^2)`) for `S2WrS4Complete`.
-/

open Matrix BigOperators ComplexOrder
open scoped Kronecker Classical

noncomputable section
namespace LiebSolvable

/-- Unnormalized one-slot reduced density matrix of `symTensor u` at slot `i₀`,
    with the SAME Hermitian orientation (`symTensor * star symTensor`) as the frame operator `V * Vᴴ`. -/
def oneSlotDensity {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq α]
    (u : α → κ → ℂ) (i₀ : α) : Matrix κ κ ℂ :=
  fun a b =>
    ∑ γ : {i : α // i ≠ i₀} → κ,
      symTensor u (fun i => if h : i = i₀ then a else γ ⟨i, h⟩) *
      star (symTensor u (fun i => if h : i = i₀ then b else γ ⟨i, h⟩))

/-- Pair rank-2 Hermitian operator `E = p pᴴ + q qᴴ`. -/
def pairE {κ : Type*} (p q : κ → ℂ) : Matrix κ κ ℂ :=
  fun a b => p a * star (p b) + q a * star (q b)

lemma pairE_isHermitian {κ : Type*} (p q : κ → ℂ) : (pairE p q).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pairE, star_add, star_mul', star_star]
  ring

lemma pairE_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ] (p q : κ → ℂ) :
    (pairE p q).PosSemidef := by
  let V : Matrix κ (Fin 2) ℂ := fun a j => if j = 0 then p a else q a
  have hEq : pairE p q = (Vᴴ)ᴴ * Vᴴ := by
    ext a b
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    simp [pairE, V]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self Vᴴ

lemma oneSlotDensity_posSemidef {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq α]
    (u : α → κ → ℂ) (i₀ : α) : (oneSlotDensity u i₀).PosSemidef := by
  let V : Matrix κ ({i : α // i ≠ i₀} → κ) ℂ :=
    fun a γ => symTensor u (fun i => if h : i = i₀ then a else γ ⟨i, h⟩)
  have hEq : oneSlotDensity u i₀ = (Vᴴ)ᴴ * Vᴴ := by
    ext a b
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_apply]
    refine Finset.sum_congr (by ext; simp) fun γ _ => ?_
    rw [Matrix.conjTranspose_apply]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self Vᴴ

/-- Independence of `oneSlotDensity u i₀` from the distinguished slot `i₀`. -/
lemma oneSlotDensity_indep {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq α]
    (u : α → κ → ℂ) (i₀ i₁ : α) :
    oneSlotDensity u i₀ = oneSlotDensity u i₁ := by
  ext a b
  unfold oneSlotDensity
  let sw : Equiv.Perm α := Equiv.swap i₀ i₁
  let eSub : {i : α // i ≠ i₀} ≃ {i : α // i ≠ i₁} :=
    { toFun := fun x => ⟨sw x.1, fun h => x.2 (by
        have h1 : sw x.1 = sw i₀ := by simpa [sw] using h
        exact sw.injective h1)⟩
      invFun := fun y => ⟨sw y.1, fun h => y.2 (by
        have h1 : sw y.1 = sw i₁ := by simpa [sw] using h
        exact sw.injective h1)⟩
      left_inv := fun x => Subtype.ext (Equiv.swap_apply_self _ _ _)
      right_inv := fun y => Subtype.ext (Equiv.swap_apply_self _ _ _) }
  let eFun : ({i : α // i ≠ i₀} → κ) ≃ ({i : α // i ≠ i₁} → κ) :=
    Equiv.arrowCongr eSub (Equiv.refl κ)
  refine Fintype.sum_equiv eFun _ _ fun γ => ?_
  have harg : ∀ c : κ,
      (fun i : α => if h : i = i₀ then c else γ ⟨i, h⟩) =
      (fun i : α => if h : i = i₁ then c else eFun γ ⟨i, h⟩) ∘ sw := by
    intro c
    ext i
    dsimp [Function.comp, eFun, eSub, sw]
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceDIte, Equiv.swap_apply_left]
    · have hsw : Equiv.swap i₀ i₁ i ≠ i₁ := fun h =>
        hi (by have := (Equiv.swap i₀ i₁).injective (h.trans (Equiv.swap_apply_left i₀ i₁).symm); exact this)
      simp only [hi, hsw, ↓reduceDIte]
      congr 1
      ext
      simp [Equiv.swap_apply_self]
  rw [harg a, harg b, symTensor_perm_invariant, symTensor_perm_invariant]

/-- Trace of `oneSlotDensity u i₀` equals `|α|! * permanent (gramMatrix u)`. -/
lemma oneSlotDensity_trace {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq α]
    (u : α → κ → ℂ) (i₀ : α) :
    (oneSlotDensity u i₀).trace =
      ((Fintype.card α).factorial : ℂ) * permanent (gramMatrix u) := by
  let hbij : (α → κ) ≃ κ × ({i : α // i ≠ i₀} → κ) :=
    { toFun := fun f => (f i₀, fun x => f x.1)
      invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun f => by ext i; by_cases h : i = i₀ <;> simp [h]
      right_inv := fun ⟨a, γ⟩ => Prod.ext (by simp) (by ext x; simp [x.2]) }
  rw [Matrix.trace]
  simp only [Matrix.diag, oneSlotDensity]
  rw [← Fintype.sum_prod_type']
  have hsum : (∑ p : κ × ({i : α // i ≠ i₀} → κ),
        symTensor u (fun i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩) *
        star (symTensor u (fun i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩))) =
      ∑ f : α → κ, star (symTensor u f) * symTensor u f := by
    refine (Fintype.sum_equiv hbij _ _ fun f => ?_).symm
    have hfun : (fun i => if i = i₀ then f i₀ else f i) = f := by
      ext i; by_cases h : i = i₀ <;> simp [h]
    dsimp [hbij]
    rw [hfun, mul_comm]
  rw [hsum]
  exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans (sum_star_mul_symTensor u)

/-- For a balanced pair `p, q` (`∑ c, ‖p c‖² = ∑ c, ‖q c‖²`), the 1-slot reduced density matrix
    equals `pairE p q * pairE p q`. -/
lemma oneSlotDensity_pair_balanced {κ : Type*} [Fintype κ]
    (p q : κ → ℂ) (hbal : (∑ c : κ, star (p c) * p c) = ∑ c : κ, star (q c) * q c) :
    oneSlotDensity (![p, q] : Fin 2 → κ → ℂ) 0 = pairE p q * pairE p q := by
  have hsym2 : ∀ a c : κ,
      symTensor (![p, q] : Fin 2 → κ → ℂ) (fun i => if h : i = 0 then a else c) =
      p a * q c + q a * p c := by
    intro a c
    let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by
      intro h; have := Equiv.congr_fun h 0; simp [sw] at this
    have hmem : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = sw := by
      intro σ
      have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (h0.trans h1.symm) h01
      · left; apply Equiv.ext; intro x; fin_cases x; exact h0; exact h1
      · right; apply Equiv.ext; intro x; fin_cases x
        · exact h0.trans (Equiv.swap_apply_left (0 : Fin 2) 1).symm
        · exact h1.trans (Equiv.swap_apply_right (0 : Fin 2) 1).symm
      · exact absurd (h0.trans h1.symm) h01
    have hsum : symTensor (![p, q] : Fin 2 → κ → ℂ) (fun i => if h : i = 0 then a else c) =
        ∑ σ ∈ ({1, sw} : Finset (Equiv.Perm (Fin 2))),
          ∏ i : Fin 2, (![p, q] : Fin 2 → κ → ℂ) (σ i) (if h : i = 0 then a else c) :=
      Finset.sum_congr (by ext σ; simp [hmem σ]) fun _ _ => rfl
    rw [hsum, Finset.sum_pair hne]
    simp [Fin.prod_univ_two, sw]
  ext a b
  unfold oneSlotDensity
  let e1 : ({i : Fin 2 // i ≠ 0} → κ) ≃ κ :=
    { toFun := fun γ => γ ⟨1, by decide⟩
      invFun := fun c _ => c
      left_inv := fun γ => by
        ext ⟨i, hi⟩
        have h1 : i = 1 := by omega
        subst h1; rfl
      right_inv := fun _ => rfl }
  have hreidx : (∑ γ : {i : Fin 2 // i ≠ 0} → κ,
        symTensor (![p, q] : Fin 2 → κ → ℂ) (fun i => if h : i = 0 then a else γ ⟨i, h⟩) *
        star (symTensor (![p, q] : Fin 2 → κ → ℂ) (fun i => if h : i = 0 then b else γ ⟨i, h⟩))) =
      ∑ c : κ, (p a * q c + q a * p c) * star (p b * q c + q b * p c) := by
    refine Fintype.sum_equiv e1 _ _ fun γ => ?_
    have hfun : ∀ x : κ, (fun i : Fin 2 => if h : i = 0 then x else γ ⟨i, h⟩) =
        (fun i : Fin 2 => if h : i = 0 then x else e1 γ) := by
      intro x; ext i; by_cases h : i = 0
      · simp [h]
      · have h1 : i = 1 := by omega
        subst h1; simp [e1]
    rw [hfun a, hfun b, hsym2 a (e1 γ), hsym2 b (e1 γ)]
  rw [hreidx]
  simp only [Matrix.mul_apply, pairE, star_add, star_mul']
  have hexp : ∀ c : κ,
      (p a * q c + q a * p c) * (star (p b) * star (q c) + star (q b) * star (p c)) -
      (p a * star (p c) + q a * star (q c)) * (p c * star (p b) + q c * star (q b)) =
      (p a * star (p b) - q a * star (q b)) * (star (q c) * q c - star (p c) * p c) := by
    intro c; ring
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, hbal, sub_self, mul_zero]

/-- Exact evaluation of `fockSwapTerm u v` at a single swap `Equiv.swap (Sum.inl i₀) (Sum.inr j₀)`:
    equals `(oneSlotDensity u i₀ * oneSlotDensity v j₀).trace`. -/
lemma fockSwapTerm_single_swap {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    [DecidableEq α] [DecidableEq β]
    (u : α → κ → ℂ) (v : β → κ → ℂ) (i₀ : α) (j₀ : β) :
    fockSwapTerm u v (Equiv.swap (Sum.inl i₀) (Sum.inr j₀)) =
      (oneSlotDensity u i₀ * oneSlotDensity v j₀).trace := by
  let sw : Equiv.Perm (α ⊕ β) := Equiv.swap (Sum.inl i₀) (Sum.inr j₀)
  let eDom : ((α ⊕ β) → κ) ≃
      (κ × κ) × (({i : α // i ≠ i₀} → κ) × ({j : β // j ≠ j₀} → κ)) :=
    { toFun := fun γ =>
        ((γ (Sum.inl i₀), γ (Sum.inr j₀)),
         (fun x => γ (Sum.inl x.1), fun y => γ (Sum.inr y.1)))
      invFun := fun p z =>
        match z with
        | Sum.inl i => if h : i = i₀ then p.1.1 else p.2.1 ⟨i, h⟩
        | Sum.inr j => if h : j = j₀ then p.1.2 else p.2.2 ⟨j, h⟩
      left_inv := fun γ => by
        ext z; cases z with
        | inl i => by_cases h : i = i₀ <;> simp [h]
        | inr j => by_cases h : j = j₀ <;> simp [h]
      right_inv := fun ⟨⟨a, b⟩, ⟨γα, γβ⟩⟩ =>
        Prod.ext (Prod.ext (by simp) (by simp))
          (Prod.ext (by ext x; simp [x.2]) (by ext y; simp [y.2])) }
  unfold fockSwapTerm
  have hreidx :
      (∑ γ : (α ⊕ β) → κ,
        star (symTensor u (γ ∘ Sum.inl) * symTensor v (γ ∘ Sum.inr)) *
          (symTensor u ((γ ∘ sw) ∘ Sum.inl) * symTensor v ((γ ∘ sw) ∘ Sum.inr))) =
      ∑ p : (κ × κ) × (({i : α // i ≠ i₀} → κ) × ({j : β // j ≠ j₀} → κ)),
        star (symTensor u ((eDom.symm p) ∘ Sum.inl) * symTensor v ((eDom.symm p) ∘ Sum.inr)) *
          (symTensor u (((eDom.symm p) ∘ sw) ∘ Sum.inl) *
           symTensor v (((eDom.symm p) ∘ sw) ∘ Sum.inr)) :=
    (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans
      (Fintype.sum_equiv eDom.symm _ _ fun _ => rfl).symm
  trans (∑ p : (κ × κ) × (({i : α // i ≠ i₀} → κ) × ({j : β // j ≠ j₀} → κ)),
        star (symTensor u ((eDom.symm p) ∘ Sum.inl) * symTensor v ((eDom.symm p) ∘ Sum.inr)) *
          (symTensor u (((eDom.symm p) ∘ sw) ∘ Sum.inl) *
           symTensor v (((eDom.symm p) ∘ sw) ∘ Sum.inr)))
  · exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans hreidx
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, oneSlotDensity]
  -- Swap sums on LHS to put (a, b) outside and (γα, γβ) inside
  have harg : ∀ (a b : κ) (γα : {i : α // i ≠ i₀} → κ) (γβ : {j : β // j ≠ j₀} → κ),
      let γ := eDom.symm ((a, b), (γα, γβ))
      star (symTensor u (γ ∘ Sum.inl) * symTensor v (γ ∘ Sum.inr)) *
        (symTensor u ((γ ∘ sw) ∘ Sum.inl) * symTensor v ((γ ∘ sw) ∘ Sum.inr)) =
      (symTensor u (fun i => if h : i = i₀ then b else γα ⟨i, h⟩) *
        star (symTensor u (fun i => if h : i = i₀ then a else γα ⟨i, h⟩))) *
      (symTensor v (fun j => if h : j = j₀ then a else γβ ⟨j, h⟩) *
        star (symTensor v (fun j => if h : j = j₀ then b else γβ ⟨j, h⟩))) := by
    intro a b γα γβ
    dsimp only
    have h1 : (eDom.symm ((a, b), (γα, γβ))) ∘ Sum.inl =
        fun i => if h : i = i₀ then a else γα ⟨i, h⟩ := rfl
    have h2 : (eDom.symm ((a, b), (γα, γβ))) ∘ Sum.inr =
        fun j => if h : j = j₀ then b else γβ ⟨j, h⟩ := rfl
    have h3 : ((eDom.symm ((a, b), (γα, γβ))) ∘ sw) ∘ Sum.inl =
        fun i => if h : i = i₀ then b else γα ⟨i, h⟩ := by
      ext i; dsimp [Function.comp, sw]
      by_cases hi : i = i₀
      · subst hi; simp [eDom]
      · have hne : (Sum.inl i : α ⊕ β) ≠ Sum.inl i₀ := fun h => hi (Sum.inl.inj h)
        have hne2 : (Sum.inl i : α ⊕ β) ≠ Sum.inr j₀ := by simp
        rw [Equiv.swap_apply_of_ne_of_ne hne hne2]
        simp [eDom, hi]
    have h4 : ((eDom.symm ((a, b), (γα, γβ))) ∘ sw) ∘ Sum.inr =
        fun j => if h : j = j₀ then a else γβ ⟨j, h⟩ := by
      ext j; dsimp [Function.comp, sw]
      by_cases hj : j = j₀
      · subst hj; simp [eDom]
      · have hne : (Sum.inr j : α ⊕ β) ≠ Sum.inl i₀ := by simp
        have hne2 : (Sum.inr j : α ⊕ β) ≠ Sum.inr j₀ := fun h => hj (Sum.inr.inj h)
        rw [Equiv.swap_apply_of_ne_of_ne hne hne2]
        simp [eDom, hj]
    rw [h1, h2, h3, h4, star_mul']
    ring
  simp_rw [Fintype.sum_prod_type]
  have hlhs :
      (∑ a : κ, ∑ b : κ, ∑ γα : {i : α // i ≠ i₀} → κ, ∑ γβ : {j : β // j ≠ j₀} → κ,
        star (symTensor u ((eDom.symm ((a, b), (γα, γβ))) ∘ Sum.inl) *
              symTensor v ((eDom.symm ((a, b), (γα, γβ))) ∘ Sum.inr)) *
        (symTensor u (((eDom.symm ((a, b), (γα, γβ))) ∘ sw) ∘ Sum.inl) *
         symTensor v (((eDom.symm ((a, b), (γα, γβ))) ∘ sw) ∘ Sum.inr))) =
      ∑ a : κ, ∑ b : κ,
        (∑ γα : {i : α // i ≠ i₀} → κ,
          symTensor u (fun i => if h : i = i₀ then b else γα ⟨i, h⟩) *
          star (symTensor u (fun i => if h : i = i₀ then a else γα ⟨i, h⟩))) *
        (∑ γβ : {j : β // j ≠ j₀} → κ,
          symTensor v (fun j => if h : j = j₀ then a else γβ ⟨j, h⟩) *
          star (symTensor v (fun j => if h : j = j₀ then b else γβ ⟨j, h⟩))) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp_rw [harg a b, Finset.sum_mul_sum]
  rw [hlhs, Finset.sum_comm]

/-- Universal First-Order Fock Cut Inequality:
    keeps both the `k = 0` block-preserving permutations and all `|α| |β| |α|! |β|!`
    single-swap permutations in `sum_fockSwapTerm`. -/
theorem first_order_fock_cut {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    [DecidableEq α] [DecidableEq β]
    (i₀ : α) (j₀ : β) (u : α → κ → ℂ) (v : β → κ → ℂ) :
    (permanent (gramMatrix u)).re * (permanent (gramMatrix v)).re +
      ((Fintype.card α * Fintype.card β : ℝ) /
        (((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ))) *
        (oneSlotDensity u i₀ * oneSlotDensity v j₀).trace.re ≤
      (permanent (gramMatrix (Sum.elim u v))).re := by
  let f0 : Equiv.Perm α × Equiv.Perm β → Equiv.Perm (α ⊕ β) :=
    fun pq => Equiv.sumCongr pq.1 pq.2
  have hf0_inj : Function.Injective f0 := by
    rintro ⟨p1, q1⟩ ⟨p2, q2⟩ h
    ext x
    · exact Sum.inl.inj (Equiv.congr_fun h (Sum.inl x))
    · exact Sum.inr.inj (Equiv.congr_fun h (Sum.inr x))
  let f1 : (α × β) × (Equiv.Perm α × Equiv.Perm β) → Equiv.Perm (α ⊕ β) :=
    fun x => Equiv.sumCongr x.2.1 x.2.2 * Equiv.swap (Sum.inl x.1.1) (Sum.inr x.1.2)
  have hf1_inj : Function.Injective f1 := by
    rintro ⟨⟨i1, j1⟩, ⟨p1, q1⟩⟩ ⟨⟨i2, j2⟩, ⟨p2, q2⟩⟩ h
    have hi : i1 = i2 := by
      by_contra hne
      have hval := Equiv.congr_fun h (Sum.inl i1)
      dsimp [f1, Equiv.Perm.mul_apply] at hval
      have hl : Equiv.swap (Sum.inl i1) (Sum.inr j1) (Sum.inl i1) = Sum.inr j1 :=
        Equiv.swap_apply_left _ _
      have hr : Equiv.swap (Sum.inl i2) (Sum.inr j2) (Sum.inl i1) = Sum.inl i1 :=
        Equiv.swap_apply_of_ne_of_ne (fun h => hne (Sum.inl.inj h)) (by simp)
      rw [hl, hr] at hval
      simp at hval
    have hj : j1 = j2 := by
      by_contra hne
      have hval := Equiv.congr_fun h (Sum.inr j1)
      dsimp [f1, Equiv.Perm.mul_apply] at hval
      have hl : Equiv.swap (Sum.inl i1) (Sum.inr j1) (Sum.inr j1) = Sum.inl i1 :=
        Equiv.swap_apply_right _ _
      have hr : Equiv.swap (Sum.inl i2) (Sum.inr j2) (Sum.inr j1) = Sum.inr j1 :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (fun h => hne (Sum.inr.inj h))
      rw [hl, hr] at hval
      simp at hval
    subst hi; subst hj
    have hmul : Equiv.sumCongr p1 q1 = Equiv.sumCongr p2 q2 := mul_right_cancel h
    have hpq := hf0_inj (show f0 (p1, q1) = f0 (p2, q2) from hmul)
    exact Prod.ext rfl hpq
  let S0 : Finset (Equiv.Perm (α ⊕ β)) := Finset.univ.image f0
  let S1 : Finset (Equiv.Perm (α ⊕ β)) := Finset.univ.image f1
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro σ h0 h1
    rcases Finset.mem_image.mp h0 with ⟨⟨p0, q0⟩, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨⟨⟨i, j⟩, ⟨p1, q1⟩⟩, _, hEq⟩
    have hval := Equiv.congr_fun hEq (Sum.inl i)
    dsimp [f0, f1, Equiv.Perm.mul_apply] at hval
    simp at hval
  have htot := congr_arg Complex.re (sum_fockSwapTerm u v)
  rw [Complex.re_sum] at htot
  have hsub : (∑ σ ∈ S0 ∪ S1, (fockSwapTerm u v σ).re) ≤
      ∑ σ : Equiv.Perm (α ⊕ β), (fockSwapTerm u v σ).re :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun σ _ _ => (fockSwapTerm_nonneg u v σ).1)
  rw [Finset.sum_union hdisj] at hsub
  have hS0 : (∑ σ ∈ S0, (fockSwapTerm u v σ).re) =
      (((Fintype.card α).factorial * (Fintype.card β).factorial : ℝ) ^ 2) *
        ((permanent (gramMatrix u)).re * (permanent (gramMatrix v)).re) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hf0_inj h)]
    have hval : ∀ pq : Equiv.Perm α × Equiv.Perm β,
        (fockSwapTerm u v (f0 pq)).re =
        ((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ) *
          ((permanent (gramMatrix u)).re * (permanent (gramMatrix v)).re) := by
      intro pq
      have h1 : fockSwapTerm u v (f0 pq) =
          ((Fintype.card α).factorial : ℂ) * ((Fintype.card β).factorial : ℂ) *
            permanent (gramMatrix u) * permanent (gramMatrix v) := by
        simpa [f0] using fockSwapTerm_sumCongr u v pq.1 pq.2
      rw [h1]
      have hu_im : (permanent (gramMatrix u)).im = 0 := permanent_im_eq_zero (gramMatrix_posSemidef u)
      have hv_im : (permanent (gramMatrix v)).im = 0 := permanent_im_eq_zero (gramMatrix_posSemidef v)
      simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        hu_im, hv_im, mul_zero, zero_mul, sub_zero, add_zero]
      ring
    simp_rw [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_perm]
    push_cast; ring
  have hS1 : (∑ σ ∈ S1, (fockSwapTerm u v σ).re) =
      ((Fintype.card α * Fintype.card β : ℝ) *
        ((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ)) *
        (oneSlotDensity u i₀ * oneSlotDensity v j₀).trace.re := by
    rw [Finset.sum_image (fun _ _ _ _ h => hf1_inj h)]
    have hval : ∀ x : (α × β) × (Equiv.Perm α × Equiv.Perm β),
        (fockSwapTerm u v (f1 x)).re =
          (oneSlotDensity u i₀ * oneSlotDensity v j₀).trace.re := by
      rintro ⟨⟨i, j⟩, ⟨p, q⟩⟩
      dsimp [f1]
      rw [fockSwapTerm_mul_left_sumCongr, fockSwapTerm_single_swap,
        oneSlotDensity_indep u i i₀, oneSlotDensity_indep v j j₀]
    simp_rw [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_perm]
    push_cast; ring
  have hfac_pos : (0 : ℝ) < ((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ) := by
    positivity
  have htot_re : (∑ σ : Equiv.Perm (α ⊕ β), (fockSwapTerm u v σ).re) =
      (((Fintype.card α).factorial * (Fintype.card β).factorial : ℝ) ^ 2) *
        (permanent (gramMatrix (Sum.elim u v))).re := by
    have hbridge : (∑ σ : Equiv.Perm (α ⊕ β), (fockSwapTerm u v σ).re) =
        (((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 *
          permanent (gramMatrix (Sum.elim u v))).re :=
      (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans htot
    rw [hbridge]
    have hreal : ((((Fintype.card α).factorial * (Fintype.card β).factorial) ^ 2 : ℂ)) =
        (((((Fintype.card α).factorial * (Fintype.card β).factorial : ℝ) ^ 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, re_ofReal_mul]
  rw [hS0, hS1, htot_re] at hsub
  have hsq_pos : (0 : ℝ) < (((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ)) ^ 2 :=
    pow_pos hfac_pos 2
  have hdiv := (div_le_div_iff_of_pos_right hsq_pos).mpr hsub
  have hlhs_eq :
      ((((Fintype.card α).factorial * (Fintype.card β).factorial : ℝ) ^ 2) *
        ((permanent (gramMatrix u)).re * (permanent (gramMatrix v)).re) +
       ((Fintype.card α * Fintype.card β : ℝ) *
        ((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ)) *
        (oneSlotDensity u i₀ * oneSlotDensity v j₀).trace.re) /
      (((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ)) ^ 2 =
      (permanent (gramMatrix u)).re * (permanent (gramMatrix v)).re +
        ((Fintype.card α * Fintype.card β : ℝ) /
          (((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ))) *
          (oneSlotDensity u i₀ * oneSlotDensity v j₀).trace.re := by
    field_simp [hfac_pos.ne']
  have hrhs_eq :
      ((((Fintype.card α).factorial * (Fintype.card β).factorial : ℝ) ^ 2) *
        (permanent (gramMatrix (Sum.elim u v))).re) /
      (((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ)) ^ 2 =
      (permanent (gramMatrix (Sum.elim u v))).re := by
    field_simp [hfac_pos.ne']
  linarith

end LiebSolvable
end
