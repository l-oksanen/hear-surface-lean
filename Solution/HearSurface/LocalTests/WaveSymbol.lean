module

public import Solution.HearSurface.Kernels.WaveDecay

/-!
# Symbols of the heat semigroup on plane waves

A symbol is a finite sum of the monomials `z^a ξ₀^m ξ₁^n τ^p c(y)`. The coefficient `c` is smooth
on a set `K` with derivatives of order `N` of size `O(λ^N)`. The class `Sym lam K e A` contains the
symbols with `a ≤ A` and `m + n + e ≤ 2 a` in every monomial. Here `z` is the parameter of the heat
semigroup, `ξ` is a momentum and `τ` is a time.

The class is closed under the operations that produce the expansion of the heat semigroup on a
plane wave: products (`Sym.mul`), scaled derivatives (`Sym.pd`), and integrals in `τ`
(`Sym.exists_primitive`). A symbol has polynomial bounds in `z` and `ξ` (`Sym.exists_bound`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Set Filter Topology
open scoped ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {κ : Type*} {lam : κ → ℝ} {K : Set E2}

/-- The coefficients of symbols: families that are smooth on `K` with derivatives of order `N` of
size `O(λ^N)`. -/
def Coef (lam : κ → ℝ) (K : Set E2) (c : κ → E2 → ℂ) : Prop :=
  ∀ N, WBd lam N 0 (fun _ ↦ K) c

/-- The **symbols** with weight at least `e` and degree at most `A` in `z`. -/
inductive Sym (lam : κ → ℝ) (K : Set E2) : ℤ → ℕ → (κ → ℂ → E2 → ℝ → E2 → ℂ) → Prop
  | mono {e : ℤ} {A a m n p : ℕ} (ha : a ≤ A) (he : e + m + n ≤ 2 * a) {c : κ → E2 → ℂ}
      (hc : Coef lam K c) :
      Sym lam K e A fun k z ξ τ y ↦ z ^ a * (ξ 0 : ℂ) ^ m * (ξ 1 : ℂ) ^ n * (τ : ℂ) ^ p * c k y
  | add {e : ℤ} {A : ℕ} {q r : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : Sym lam K e A q)
      (hr : Sym lam K e A r) : Sym lam K e A fun k z ξ τ y ↦ q k z ξ τ y + r k z ξ τ y
  | congr {e : ℤ} {A : ℕ} {q r : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : Sym lam K e A q)
      (h : ∀ k, ∀ y ∈ K, ∀ᶠ y' in 𝓝 y, ∀ z ξ τ, r k z ξ τ y' = q k z ξ τ y') : Sym lam K e A r

namespace Sym

variable {e e' : ℤ} {A A' : ℕ} {q r : κ → ℂ → E2 → ℝ → E2 → ℂ}

theorem congr' (hq : Sym lam K e A q) (h : ∀ k z ξ τ y, r k z ξ τ y = q k z ξ τ y) :
    Sym lam K e A r :=
  hq.congr fun k _ _ ↦ Eventually.of_forall fun y' z ξ τ ↦ h k z ξ τ y'

theorem weaken (hq : Sym lam K e A q) (he : e' ≤ e) (hA : A ≤ A') : Sym lam K e' A' q := by
  induction hq with
  | mono ha h hc => exact .mono (ha.trans hA) (by omega) hc
  | add _ _ h1 h2 => exact .add h1 h2
  | congr _ h h1 => exact .congr h1 h

theorem of_coef {c : κ → E2 → ℂ} (hc : Coef lam K c) : Sym lam K 0 0 fun k _ _ _ y ↦ c k y :=
  (Sym.mono (a := 0) (m := 0) (n := 0) (p := 0) le_rfl (by simp) hc).congr' fun k z ξ τ y ↦ by simp

theorem const (hl : ∀ k, 1 ≤ lam k) {c : κ → ℂ} {M : ℝ} (hc : ∀ k, ‖c k‖ ≤ M) :
    Sym lam K 0 0 fun k _ _ _ _ ↦ c k :=
  of_coef fun _ ↦ WBd.const hl _ hc

theorem zero (hl : ∀ k, 1 ≤ lam k) (A : ℕ) : Sym lam K 0 A fun _ _ _ _ _ ↦ 0 :=
  (const hl (c := fun _ ↦ 0) (M := 0) (by simp)).weaken le_rfl (Nat.zero_le _)

theorem z_mem (hl : ∀ k, 1 ≤ lam k) : Sym lam K 2 1 fun _ z _ _ _ ↦ z :=
  (Sym.mono (a := 1) (m := 0) (n := 0) (p := 0) le_rfl (by simp)
    (c := fun _ _ ↦ 1) fun _ ↦ WBd.const hl _ (C := 1) (by simp)).congr' fun k z ξ τ y ↦ by simp

theorem tau_mem (hl : ∀ k, 1 ≤ lam k) : Sym lam K 0 0 fun _ _ _ τ _ ↦ (τ : ℂ) :=
  (Sym.mono (a := 0) (m := 0) (n := 0) (p := 1) le_rfl (by simp)
    (c := fun _ _ ↦ 1) fun _ ↦ WBd.const hl _ (C := 1) (by simp)).congr' fun k z ξ τ y ↦ by simp

theorem xi_mem (hl : ∀ k, 1 ≤ lam k) (j : Fin 2) :
    Sym lam K (-1) 0 fun _ _ ξ _ _ ↦ (ξ j : ℂ) := by
  have hc : Coef lam K fun _ _ ↦ (1 : ℂ) := fun _ ↦ WBd.const hl _ (C := 1) (by simp)
  fin_cases j
  · exact (Sym.mono (a := 0) (m := 1) (n := 0) (p := 0) le_rfl (by simp) hc).congr'
      fun k z ξ τ y ↦ by simp
  · exact (Sym.mono (a := 0) (m := 0) (n := 1) (p := 0) le_rfl (by simp) hc).congr'
      fun k z ξ τ y ↦ by simp

/-- **Products of symbols.** -/
theorem mul (hl : ∀ k, 1 ≤ lam k) (hq : Sym lam K e A q) (hr : Sym lam K e' A' r) :
    Sym lam K (e + e') (A + A') fun k z ξ τ y ↦ q k z ξ τ y * r k z ξ τ y := by
  induction hq with
  | @mono a m n p ha he c hc =>
    induction hr with
    | @mono a' m' n' p' ha' he' c' hc' =>
      refine (Sym.mono (a := a + a') (m := m + m') (n := n + n') (p := p + p')
        (c := fun k y ↦ c k y * c' k y) (add_le_add ha ha') (by push_cast; omega)
        fun N ↦ (hc N).bilinear hl (ContinuousLinearMap.mul ℝ ℂ) (hc' N)).congr'
        fun k z ξ τ y ↦ ?_
      ring
    | add _ _ h1 h2 => exact (Sym.add h1 h2).congr' fun k z ξ τ y ↦ by ring
    | congr _ h h1 =>
      refine h1.congr fun k y hy ↦ ?_
      filter_upwards [h k y hy] with y' h' z ξ τ
      rw [h']
  | add _ _ h1 h2 => exact (Sym.add h1 h2).congr' fun k z ξ τ y ↦ by ring
  | congr _ h h1 =>
    refine h1.congr fun k y hy ↦ ?_
    filter_upwards [h k y hy] with y' h' z ξ τ
    rw [h']

theorem const_mul (hl : ∀ k, 1 ≤ lam k) {c : κ → ℂ} {M : ℝ} (hc : ∀ k, ‖c k‖ ≤ M)
    (hq : Sym lam K e A q) : Sym lam K e A fun k z ξ τ y ↦ c k * q k z ξ τ y :=
  ((const hl hc).mul hl hq).weaken (by simp) (by simp)

theorem coef_mul (hl : ∀ k, 1 ≤ lam k) {c : κ → E2 → ℂ} (hc : Coef lam K c)
    (hq : Sym lam K e A q) : Sym lam K e A fun k z ξ τ y ↦ c k y * q k z ξ τ y :=
  ((of_coef hc).mul hl hq).weaken (by simp) (by simp)

theorem neg (hl : ∀ k, 1 ≤ lam k) (hq : Sym lam K e A q) :
    Sym lam K e A fun k z ξ τ y ↦ -q k z ξ τ y :=
  (hq.const_mul hl (c := fun _ ↦ -1) (M := 1) (by simp)).congr' fun k z ξ τ y ↦ by ring

theorem sum {q : Fin 2 → κ → ℂ → E2 → ℝ → E2 → ℂ}
    (hq : ∀ i, Sym lam K e A (q i)) : Sym lam K e A fun k z ξ τ y ↦ ∑ i, q i k z ξ τ y := by
  simp only [Fin.sum_univ_two]
  exact (hq 0).add (hq 1)

/-- A symbol in the momentum `ξ + η`, for a bounded shift `η`. -/
theorem momentum (hl : ∀ k, 1 ≤ lam k) {η : κ → E2} {M : ℝ} (hη : ∀ k, ‖η k‖ ≤ M) (j : Fin 2) :
    Sym lam K (-1) 0 fun k _ ξ _ _ ↦ ((ξ + η k) j : ℂ) := by
  refine ((xi_mem hl j).add ((const hl (c := fun k ↦ (η k j : ℂ)) (M := M) fun k ↦ ?_).weaken
    (by simp) le_rfl)).congr' fun k z ξ τ y ↦ by simp
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le (η k) j).trans (hη k)

/-- The symbol at a time that depends on the parameter. -/
theorem freeze (hl : ∀ k, 1 ≤ lam k) (hq : Sym lam K e A q) {t : κ → ℝ} (ht : ∀ k, t k ∈ Icc 0 1) :
    Sym lam K e A fun k z ξ _ y ↦ q k z ξ (t k) y := by
  induction hq with
  | @mono a m n p ha he c hc =>
    refine (Sym.mono (a := a) (m := m) (n := n) (p := 0) (c := fun k y ↦ (t k : ℂ) ^ p * c k y)
      ha he fun N ↦ (WBd.const hl _ (C := 1) (c := fun k ↦ (t k : ℂ) ^ p) fun k ↦ ?_).bilinear hl
        (ContinuousLinearMap.mul ℝ ℂ) (hc N)).congr' fun k z ξ τ y ↦ by ring
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (ht k).1]
    exact pow_le_one₀ (ht k).1 (ht k).2
  | add _ _ h1 h2 => exact .add h1 h2
  | congr _ h h1 =>
    refine h1.congr fun k y hy ↦ ?_
    filter_upwards [h k y hy] with y' h' z ξ τ
    rw [h']

/-- The symbol at the opposite momentum. -/
theorem neg_xi (hl : ∀ k, 1 ≤ lam k) (hq : Sym lam K e A q) :
    Sym lam K e A fun k z ξ τ y ↦ q k z (-ξ) τ y := by
  induction hq with
  | @mono a m n p ha he c hc =>
    refine (Sym.const_mul hl (c := fun _ ↦ (-1) ^ (m + n)) (M := 1) (by simp)
      (Sym.mono (a := a) (m := m) (n := n) (p := p) ha he hc)).congr' fun k z ξ τ y ↦ ?_
    simp only [PiLp.neg_apply, Complex.ofReal_neg]
    rw [neg_pow (ξ 0 : ℂ), neg_pow (ξ 1 : ℂ)]
    ring
  | add _ _ h1 h2 => exact .add h1 h2
  | congr _ h h1 =>
    refine h1.congr fun k y hy ↦ ?_
    filter_upwards [h k y hy] with y' h' z ξ τ
    rw [h']

/-- Reindexing of the parameters. -/
theorem comp_index {κ' : Type*} (hq : Sym lam K e A q) (f : κ' → κ) :
    Sym (lam ∘ f) K e A fun k ↦ q (f k) := by
  induction hq with
  | mono ha he hc => exact .mono ha he fun N ↦ (hc N).comp_index f
  | add _ _ h1 h2 => exact .add h1 h2
  | congr _ h h1 => exact .congr h1 fun k ↦ h (f k)

/-- **The bound of a symbol.** -/
theorem exists_bound (hq : Sym lam K 0 A q) : ∃ C, 0 ≤ C ∧ ∀ k z ξ, ∀ τ ∈ Icc (0 : ℝ) 1,
    ∀ y ∈ K, ‖q k z ξ τ y‖ ≤ C * (1 + ‖z‖) ^ A * (1 + ‖ξ‖) ^ (2 * A) := by
  induction hq with
  | @mono a m n p ha he c hc =>
    obtain ⟨C, hC⟩ := (hc 0).2 0 le_rfl
    refine ⟨|C|, abs_nonneg C, fun k z ξ τ hτ y hy ↦ ?_⟩
    have h1 : ‖c k y‖ ≤ |C| := by simpa using (hC k y hy).trans (by simpa using le_abs_self C)
    have hz : ‖z‖ ^ a ≤ (1 + ‖z‖) ^ A :=
      (pow_le_pow_left₀ (norm_nonneg z) (by linarith) a).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg z]) ha)
    have hx : |ξ 0| ^ m * |ξ 1| ^ n ≤ (1 + ‖ξ‖) ^ (2 * A) := by
      have h0 : |ξ 0| ≤ 1 + ‖ξ‖ := by
        have := PiLp.norm_apply_le ξ 0; rw [Real.norm_eq_abs] at this; linarith
      have h2 : |ξ 1| ≤ 1 + ‖ξ‖ := by
        have := PiLp.norm_apply_le ξ 1; rw [Real.norm_eq_abs] at this; linarith
      calc _ ≤ (1 + ‖ξ‖) ^ m * (1 + ‖ξ‖) ^ n := by gcongr
        _ = (1 + ‖ξ‖) ^ (m + n) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) (by omega)
    have ht : |τ| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg hτ.1]; exact hτ.2)
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc ‖z‖ ^ a * |ξ 0| ^ m * |ξ 1| ^ n * |τ| ^ p * ‖c k y‖
        = ‖z‖ ^ a * (|ξ 0| ^ m * |ξ 1| ^ n) * (|τ| ^ p * ‖c k y‖) := by ring
      _ ≤ (1 + ‖z‖) ^ A * (1 + ‖ξ‖) ^ (2 * A) * (1 * |C|) := by gcongr
      _ = _ := by ring
  | add _ _ h1 h2 =>
    obtain ⟨C, hC0, hC⟩ := h1
    obtain ⟨C', hC0', hC'⟩ := h2
    refine ⟨C + C', by positivity, fun k z ξ τ hτ y hy ↦ (norm_add_le _ _).trans ?_⟩
    rw [add_mul, add_mul]
    exact add_le_add (hC k z ξ τ hτ y hy) (hC' k z ξ τ hτ y hy)
  | congr _ h h1 =>
    obtain ⟨C, hC0, hC⟩ := h1
    refine ⟨C, hC0, fun k z ξ τ hτ y hy ↦ ?_⟩
    rw [(h k y hy).self_of_nhds]
    exact hC k z ξ τ hτ y hy

/-- A symbol is smooth on `K`. -/
theorem contDiffAt (hq : Sym lam K e A q) (k : κ) (z : ℂ) (ξ : E2) (τ : ℝ) {y : E2} (hy : y ∈ K) :
    ContDiffAt ℝ ∞ (q k z ξ τ) y := by
  induction hq with
  | mono ha he hc => exact contDiffAt_const.mul ((hc 0).1 k y hy)
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ h h1 => exact h1.congr_of_eventuallyEq ((h k y hy).mono fun y' h' ↦ h' z ξ τ)

/-- A symbol is continuous in all variables on `K`. -/
theorem continuousAt (hq : Sym lam K e A q) (k : κ) (p : ℂ × E2 × ℝ × E2) (hy : p.2.2.2 ∈ K) :
    ContinuousAt (fun p : ℂ × E2 × ℝ × E2 ↦ q k p.1 p.2.1 p.2.2.1 p.2.2.2) p := by
  have hs : ContinuousAt (fun p : ℂ × E2 × ℝ × E2 ↦ p.2.2.2) p := by fun_prop
  induction hq with
  | mono ha he hc =>
    refine ContinuousAt.mul ?_ (((hc 0).1 k _ hy).continuousAt.comp
      (f := fun p : ℂ × E2 × ℝ × E2 ↦ p.2.2.2) hs)
    have : Continuous fun p : ℂ × E2 × ℝ × E2 ↦ ((p.2.1 0 : ℝ) : ℂ) := by fun_prop
    have : Continuous fun p : ℂ × E2 × ℝ × E2 ↦ ((p.2.1 1 : ℝ) : ℂ) := by fun_prop
    fun_prop
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ h h1 => exact h1.congr ((hs.eventually (h k _ hy)).mono fun p' h' ↦ (h' _ _ _).symm)

/-- **The scaled derivatives of a symbol.** -/
theorem pd (hl : ∀ k, 1 ≤ lam k) (hq : Sym lam K e A q) (j : Fin 2) :
    Sym lam K e A fun k z ξ τ y ↦ ((lam k)⁻¹ : ℝ) * pd j (q k z ξ τ) y := by
  induction hq with
  | @mono a m n p ha he c hc =>
    refine (Sym.mono (a := a) (m := m) (n := n) (p := p)
      (c := fun k y ↦ ((lam k)⁻¹ : ℝ) * HearSurface.pd j (c k) y) ha he fun N ↦ ?_).congr'
      fun k z ξ τ y ↦ ?_
    · have h1 := ((hc (N + 1)).fderiv_wBd).clm
        (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1 : E2))
      refine ⟨fun p z hz ↦ contDiffAt_const.mul (h1.1 p z hz), fun a ha ↦ ?_⟩
      obtain ⟨C, hC⟩ := h1.2 a ha
      refine ⟨C, fun p z hz ↦ ?_⟩
      have hl0 : 0 < lam p := zero_lt_one.trans_le (hl p)
      have h2 : (fun z ↦ (((lam p)⁻¹ : ℝ) : ℂ) * HearSurface.pd j (c p) z) =
          fun z ↦ (lam p)⁻¹ • HearSurface.pd j (c p) z := by
        funext z; rw [Complex.real_smul]
      have h3 : ContDiffAt ℝ a (HearSurface.pd j (c p)) z :=
        (h1.1 p z hz).of_le (by exact_mod_cast le_top)
      change ‖iteratedFDeriv ℝ a (fun z ↦ (((lam p)⁻¹ : ℝ) : ℂ) * HearSurface.pd j (c p) z) z‖ ≤ _
      rw [h2, iteratedFDeriv_const_smul_apply' h3,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl0.le), inv_mul_le_iff₀ hl0]
      exact (hC p z hz).trans (le_of_eq (by ring))
    · set s : ℂ := z ^ a * (ξ 0 : ℂ) ^ m * (ξ 1 : ℂ) ^ n * (τ : ℂ) ^ p
      have : HearSurface.pd j (fun y ↦ s * c k y) y = s * HearSurface.pd j (c k) y := by
        have h1 : fderiv ℝ (s • c k) y = s • fderiv ℝ (c k) y :=
          congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := c k) s) y
        simp only [HearSurface.pd]
        change fderiv ℝ (s • c k) y _ = _
        rw [h1]; rfl
      rw [this]; ring
  | @add q r hq hr h1 h2 =>
    refine (h1.add h2).congr fun k y hy ↦ ?_
    have hd : ∀ {q : κ → ℂ → E2 → ℝ → E2 → ℂ}, Sym lam K e A q →
        ∀ᶠ y' in 𝓝 y, ∀ z ξ τ, DifferentiableAt ℝ (q k z ξ τ) y' := by
      intro q hq
      induction hq with
      | mono ha he hc =>
        have h3 := (((hc 0).1 k y hy).of_le (m := 1) (by exact_mod_cast le_top)).eventually
          (by simp)
        filter_upwards [h3] with y' h' z ξ τ
        exact (h'.differentiableAt one_ne_zero).const_mul _
      | add _ _ h1 h2 =>
        filter_upwards [h1, h2] with y' h3 h4 z ξ τ
        exact (h3 z ξ τ).add (h4 z ξ τ)
      | congr _ h h1 =>
        filter_upwards [h1, (h k y hy).eventually_nhds] with y' h3 h4 z ξ τ
        exact (h3 z ξ τ).congr_of_eventuallyEq (h4.mono fun _ h5 ↦ h5 z ξ τ)
    filter_upwards [hd hq, hd hr] with y' h3 h4 z ξ τ
    simp only [HearSurface.pd]
    have := fderiv_fun_add (h3 z ξ τ) (h4 z ξ τ)
    rw [this]
    exact mul_add _ _ _
  | congr _ h h1 =>
    refine h1.congr fun k y hy ↦ ?_
    filter_upwards [(h k y hy).eventually_nhds] with y' h' z ξ τ
    simp only [HearSurface.pd]
    rw [(show _ =ᶠ[𝓝 y'] _ from h'.mono fun _ h5 ↦ h5 z ξ τ).fderiv_eq]

/-- **A primitive in the time variable.** The primitive vanishes at the time `0`, and at every
point where the symbol vanishes at all times. -/
theorem exists_primitive (hl : ∀ k, 1 ≤ lam k) (hq : Sym lam K e A q)
    (hs : ∀ k z ξ τ y, y ∉ K → q k z ξ τ y = 0) :
    ∃ Q, Sym lam K e A Q ∧ (∀ k z ξ y, Q k z ξ 0 y = 0) ∧
      (∀ k z ξ τ y, y ∉ K → Q k z ξ τ y = 0) ∧
      ∀ k z ξ τ y, HasDerivAt (fun τ ↦ Q k z ξ τ y) (q k z ξ τ y) τ := by
  classical
  obtain ⟨Q, hQ, h0, hd⟩ : ∃ Q, Sym lam K e A Q ∧ (∀ k z ξ y, Q k z ξ 0 y = 0) ∧
      ∀ k, ∀ y ∈ K, ∀ᶠ y' in 𝓝 y, ∀ z ξ τ,
        HasDerivAt (fun τ ↦ Q k z ξ τ y') (q k z ξ τ y') τ := by
    clear hs
    induction hq with
    | @mono a m n p ha he c hc =>
      refine ⟨_, Sym.mono (a := a) (m := m) (n := n) (p := p + 1)
        (c := fun k y ↦ ((p + 1 : ℕ) : ℂ)⁻¹ * c k y) ha he fun N ↦
          (WBd.const hl _ (C := ‖((p + 1 : ℕ) : ℂ)⁻¹‖) fun k ↦ le_rfl).bilinear hl
            (ContinuousLinearMap.mul ℝ ℂ) (hc N), fun k z ξ y ↦ by simp, fun k y _ ↦ Eventually.of_forall fun y z ξ τ ↦ ?_⟩
      have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) ^ (p + 1)) (((p + 1 : ℕ) : ℂ) * (τ : ℂ) ^ p) τ := by
        simpa using (hasDerivAt_pow (p + 1) (τ : ℂ)).comp_ofReal
      have h2 : ((p + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.succ_ne_zero
      convert (h1.const_mul (z ^ a * (ξ 0 : ℂ) ^ m * (ξ 1 : ℂ) ^ n)).mul_const
        (((p + 1 : ℕ) : ℂ)⁻¹ * c k y) using 1
      field_simp
    | add _ _ h1 h2 =>
      obtain ⟨Q, hQ, h0, hd⟩ := h1
      obtain ⟨Q', hQ', h0', hd'⟩ := h2
      exact ⟨_, hQ.add hQ', fun k z ξ y ↦ by simp [h0, h0'], fun k y hy ↦ by
        filter_upwards [hd k y hy, hd' k y hy] with y' h3 h4 z ξ τ
        exact (h3 z ξ τ).add (h4 z ξ τ)⟩
    | congr _ h h1 =>
      obtain ⟨Q, hQ, h0, hd⟩ := h1
      refine ⟨Q, hQ, h0, fun k y hy ↦ ?_⟩
      filter_upwards [hd k y hy, h k y hy] with y' h3 h4 z ξ τ
      rw [h4]
      exact h3 z ξ τ
  refine ⟨fun k z ξ τ y ↦ if y ∈ K then Q k z ξ τ y else 0, hQ.congr fun k y hy ↦ ?_,
    fun k z ξ y ↦ by simp [h0], fun k z ξ τ y hy ↦ by simp [hy], fun k z ξ τ y ↦ ?_⟩
  · filter_upwards [hd k y hy] with y' h3 z ξ τ
    by_cases hy' : y' ∈ K
    · simp [hy']
    · have h4 : ∀ t, HasDerivAt (fun τ ↦ Q k z ξ τ y') 0 t := fun t ↦ by
        rw [← hs k z ξ t y' hy']; exact h3 z ξ t
      have h5 := is_const_of_deriv_eq_zero (fun t ↦ (h4 t).differentiableAt)
        (fun t ↦ (h4 t).deriv) τ 0
      simp only [hy', ite_false]
      rw [h5, h0]
  · by_cases hy : y ∈ K
    · simp only [hy, ite_true]
      exact (hd k y hy).self_of_nhds z ξ τ
    · simp only [hy, ite_false, hs k z ξ τ y hy]
      exact hasDerivAt_const _ _

end Sym

end HearSurface
