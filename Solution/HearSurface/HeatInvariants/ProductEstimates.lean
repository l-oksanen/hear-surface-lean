module

public import Solution.HearSurface.HeatInvariants.JetClass
public import Solution.HearSurface.HeatBound

/-!
# Gagliardo–Nirenberg estimates of products of derivatives

Let `u_s` be compactly supported smooth functions on `ℝ²` with `|∂u_s| ≤ C` and
`‖D^m u_s‖_{L²} ≤ C M`. A product `∏ ∂^{α_i} u_{s_i}` with `1 ≤ |α_i| ≤ m` has the norm at most
`C M^{J/(m-1)}` in `L^{2(m-1)/J}`, for `J = ∑ (|α_i| - 1)`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem norm_eb (i : Fin 2) : ‖(eb i : E2)‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i

/-- A bounded continuous function in `L^∞`. -/
theorem eLpNorm_top_le {f : E2 → ℝ} (hf : Continuous f) {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
    eLpNorm f ⊤ volume ≤ ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall h)

/-- The iterated partial derivatives as values of the iterated derivative. -/
theorem pd_eq_iteratedFDeriv {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (l : List (Fin 2)) (x : E2) :
    pdl l f x = iteratedFDeriv ℝ l.length f x fun i ↦ eb (l.get i) := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    have h1 : pdl l f = fun x ↦ iteratedFDeriv ℝ l.length f x fun i ↦ eb (l.get i) :=
      funext fun x ↦ ih x
    have h2 : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length f) x :=
      (hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) x
    rw [pd_cons, pd1_apply, h1]
    simp only [List.length_cons]
    rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply h2]
    rfl

theorem abs_pd_le {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (l : List (Fin 2)) (x : E2) :
    |pdl l f x| ≤ ‖iteratedFDeriv ℝ l.length f x‖ := by
  rw [pd_eq_iteratedFDeriv hf, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ l.length f x).le_opNorm fun i ↦ (eb (l.get i) : E2)).trans ?_
  simp [norm_eb]

theorem contDiff_pdl {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (l : List (Fin 2)) : ContDiff ℝ ∞ (pdl l f) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_pd hf.contDiffAt l

theorem pd_eq_zero_of_notMem {f : E2 → ℝ} (l : List (Fin 2)) {x : E2} (hx : x ∉ tsupport f) :
    pdl l f x = 0 := by
  have h1 : f =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have h2 : ∀ l : List (Fin 2), pdl l (fun _ : E2 ↦ (0 : ℝ)) = fun _ ↦ 0 := fun l ↦ by
    induction l with
    | nil => rfl
    | cons i l ih => rw [pd_cons, ih]; funext y; exact pd1_const i 0
  rw [(pd_congr h1 l).self_of_nhds, h2]

theorem hasCompactSupport_pd {f : E2 → ℝ} (hf : HasCompactSupport f) (l : List (Fin 2)) :
    HasCompactSupport (pdl l f) :=
  HasCompactSupport.intro hf fun _ hx ↦ pd_eq_zero_of_notMem l hx

/-- The derivatives of a partial derivative. -/
theorem norm_iteratedFDeriv_pd1_le {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) (n : ℕ) (x : E2) :
    ‖iteratedFDeriv ℝ n (pdl [i] f) x‖ ≤ ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  have h1 : pdl [i] f = (ContinuousLinearMap.apply ℝ ℝ (eb i : E2)) ∘ fderiv ℝ f := rfl
  have h2 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  rw [h1, ← norm_iteratedFDeriv_fderiv]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ h2.contDiffAt
    (by exact_mod_cast le_top)).trans ?_
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  simpa [norm_eb] using A.le_opNorm (eb i : E2)

/-- The exponent `2(m - 1)/J`. -/
def gnExp (m J : ℕ) : ℝ≥0∞ := (ENNReal.ofReal ((J : ℝ) / (2 * ((m : ℝ) - 1))))⁻¹

theorem gnExp_zero (m : ℕ) : gnExp m 0 = ⊤ := by simp [gnExp]

theorem holderTriple_gnExp {m : ℕ} (hm : 2 ≤ m) (J J' : ℕ) :
    ENNReal.HolderTriple (gnExp m J) (gnExp m J') (gnExp m (J + J')) := by
  have h1 : (0 : ℝ) < 2 * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨?_⟩
  simp only [gnExp, inv_inv]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  push_cast; ring

/-- **The estimate of one factor.** -/
theorem exists_eLpNorm_pd_le {m : ℕ} (hm : 2 ≤ m) (l : List (Fin 2)) (hl : l ≠ [])
    (hlm : l.length ≤ m) {C : ℝ} (hC : 0 ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u : E2 → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → ∀ M : ℝ, 1 ≤ M →
      (∀ x, ‖fderiv ℝ u x‖ ≤ C) → eLpNorm (iteratedFDeriv ℝ m u) 2 volume ≤ ENNReal.ofReal (C * M) →
      eLpNorm (pdl l u) (gnExp m (l.length - 1)) volume ≤
        ENNReal.ofReal (C' * M ^ (((l.length - 1 : ℕ) : ℝ) / ((m : ℝ) - 1))) := by
  obtain ⟨l', i, rfl⟩ : ∃ l' i, l = l' ++ [i] := ⟨_, _, (List.dropLast_append_getLast hl).symm⟩
  have hlen : (l' ++ [i]).length - 1 = l'.length := by simp
  rw [hlen]
  have hjm : l'.length ≤ m - 1 := by simp at hlm; omega
  set j := l'.length
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  -- facts on `g = ∂_i u`
  have key : ∀ u : E2 → ℝ, ContDiff ℝ ∞ u → ∀ M : ℝ, (∀ x, ‖fderiv ℝ u x‖ ≤ C) →
      eLpNorm (iteratedFDeriv ℝ m u) 2 volume ≤ ENNReal.ofReal (C * M) →
      (∀ x, |pdl [i] u x| ≤ C) ∧ eLpNorm (iteratedFDeriv ℝ (m - 1) (pdl [i] u)) 2 volume ≤
        ENNReal.ofReal (C * M) := fun u hu M h1 h2 ↦ by
    refine ⟨fun x ↦ ?_, (eLpNorm_mono ((contDiff_pdl hu [i]).continuous_iteratedFDeriv
      (by simp)).aestronglyMeasurable fun x ↦ ?_).trans h2⟩
    · refine ((fderiv ℝ u x).le_opNorm (eb i)).trans ?_
      rw [norm_eb, mul_one]; exact h1 x
    · have := norm_iteratedFDeriv_pd1_le hu i (m - 1) x
      rwa [show m - 1 + 1 = m by omega] at this
  have hpt : ∀ u : E2 → ℝ, ContDiff ℝ ∞ u → ∀ x, ‖pdl (l' ++ [i]) u x‖ ≤
      ‖iteratedFDeriv ℝ j (pdl [i] u) x‖ := fun u hu x ↦ by
    rw [pd_append]; exact abs_pd_le (contDiff_pdl hu [i]) l' x
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · refine ⟨C, hC, fun u hu hc M hM h1 h2 ↦ ?_⟩
    rw [hj0, gnExp_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    refine eLpNorm_top_le (contDiff_pdl hu _).continuous fun x ↦ ?_
    have := hpt u hu x
    rw [hj0, norm_iteratedFDeriv_zero] at this
    exact this.trans ((key u hu M h1 h2).1 x)
  rcases hjm.lt_or_eq with hj1 | hj1
  · obtain ⟨A, hA⟩ := gagliardoNirenberg (m - 1) j hj0 hj1
    set θ := (j : ℝ) / ((m : ℝ) - 1) with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by
      rw [hθ, div_le_one hm1, ← hcast]; exact_mod_cast hjm
    refine ⟨A * (C ^ (1 - θ) * C ^ θ), by positivity, fun u hu hc M hM h1 h2 ↦ ?_⟩
    obtain ⟨k1, k2⟩ := key u hu M h1 h2
    have h3 := hA (pdl [i] u) (contDiff_pdl hu [i]) (hasCompactSupport_pd hc [i])
    have hexp : gnExp m j = (2 * ((m - 1 : ℕ) : ℝ≥0∞) / j) := by
      rw [gnExp, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.inv_div (by simp) (by
        left; exact (ENNReal.ofReal_pos.2 (by positivity)).ne')]
      congr 1
      · rw [ENNReal.ofReal_mul (by norm_num), ← hcast, ENNReal.ofReal_natCast]; simp
      · simp
    rw [hexp]
    refine (eLpNorm_mono (contDiff_pdl hu _).continuous.aestronglyMeasurable (hpt u hu)).trans (h3.trans ?_)
    rw [hcast, ← hθ]
    have h4 : eLpNorm (pdl [i] u) ⊤ volume ≤ ENNReal.ofReal C :=
      eLpNorm_top_le (contDiff_pdl hu [i]).continuous k1
    calc _ ≤ (A : ℝ≥0∞) * ENNReal.ofReal C ^ (1 - θ) * ENNReal.ofReal (C * M) ^ θ := by
          gcongr
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hC (by linarith),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow hC (by linarith)]
        congr 1; ring
  · refine ⟨C, hC, fun u hu hc M hM h1 h2 ↦ ?_⟩
    have hexp : gnExp m j = 2 := by
      rw [gnExp, hj1, hcast, show ((m : ℝ) - 1) / (2 * ((m : ℝ) - 1)) = 2⁻¹ by field_simp,
        ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv]
      simp
    rw [hexp, hj1, hcast, div_self hm1.ne', Real.rpow_one]
    have h3 := (key u hu M h1 h2).2
    rw [← hj1] at h3
    exact (eLpNorm_mono (contDiff_pdl hu _).continuous.aestronglyMeasurable (hpt u hu)).trans h3

variable {σ : Type*}

/-- The product of derivatives of functions on `ℝ²`. -/
def gprod (u : σ → E2 → ℝ) (L : List (σ × List (Fin 2))) (x : E2) : ℝ :=
  (L.map fun p ↦ pdl p.2 (u p.1) x).prod

theorem continuous_gprod {u : σ → E2 → ℝ} (hu : ∀ s, ContDiff ℝ ∞ (u s))
    (L : List (σ × List (Fin 2))) : Continuous (gprod u L) := by
  induction L with
  | nil => exact continuous_const
  | cons p L ih => exact (contDiff_pdl (hu p.1) p.2).continuous.mul ih

/-- The number `∑ (|α_i| - 1)`. -/
def excess (L : List (σ × List (Fin 2))) : ℕ := (L.map fun p ↦ p.2.length - 1).sum

theorem excess_add_length {L : List (σ × List (Fin 2))} (hL : ∀ p ∈ L, p.2 ≠ []) :
    excess L + L.length = tot L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have h1 := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    have h2 := List.length_pos_iff.2 (hL p List.mem_cons_self)
    simp only [excess, tot, List.map_cons, List.sum_cons, List.length_cons] at h1 ⊢
    omega

/-- **The estimate of the products of derivatives.** -/
theorem exists_eLpNorm_gprod_le {m : ℕ} (hm : 2 ≤ m) (L : List (σ × List (Fin 2)))
    (hL : ∀ p ∈ L, p.2 ≠ [] ∧ p.2.length ≤ m) {C : ℝ} (hC : 0 ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u : σ → E2 → ℝ, (∀ s, ContDiff ℝ ∞ (u s)) →
      (∀ s, HasCompactSupport (u s)) → ∀ M : ℝ, 1 ≤ M → (∀ s x, ‖fderiv ℝ (u s) x‖ ≤ C) →
      (∀ s, eLpNorm (iteratedFDeriv ℝ m (u s)) 2 volume ≤ ENNReal.ofReal (C * M)) →
      eLpNorm (gprod u L) (gnExp m (excess L)) volume ≤
        ENNReal.ofReal (C' * M ^ ((excess L : ℝ) / ((m : ℝ) - 1))) := by
  induction L with
  | nil =>
    refine ⟨1, zero_le_one, fun u hu _ M hM _ _ ↦ ?_⟩
    simp only [excess, List.map_nil, List.sum_nil, gnExp_zero, Nat.cast_zero, zero_div,
      Real.rpow_zero, mul_one]
    refine eLpNorm_top_le (continuous_gprod hu []) fun x ↦ ?_
    simp [gprod]
  | cons p L ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨h2, h3⟩ := hL p List.mem_cons_self
    obtain ⟨C₂, hC₂, h₂⟩ := exists_eLpNorm_pd_le hm p.2 h2 h3 hC
    refine ⟨C₂ * C₁, by positivity, fun u hu hc M hM k1 k2 ↦ ?_⟩
    have a1 := h₁ u hu hc M hM k1 k2
    have a2 := h₂ (u p.1) (hu p.1) (hc p.1) M hM (k1 p.1) (k2 p.1)
    have e : excess (p :: L) = (p.2.length - 1) + excess L := rfl
    have := holderTriple_gnExp hm (p.2.length - 1) (excess L)
    rw [e]
    have e2 : gprod u (p :: L) = pdl p.2 (u p.1) • gprod u L := rfl
    rw [e2]
    refine (eLpNorm_smul_le_mul_eLpNorm (contDiff_pdl (hu p.1) p.2).continuous.aestronglyMeasurable
      (continuous_gprod hu L).aestronglyMeasurable).trans ((mul_le_mul' a2 a1).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq ?_
    congr 1
    have : (0 : ℝ) < M := by linarith
    push_cast
    rw [add_div, Real.rpow_add this]; ring

/-- **The estimate of the integrals of products of derivatives**, for a weight `w` with `|w| ≤ A` and
support in a fixed compact set. -/
theorem exists_abs_integral_gprod_le {m : ℕ} (hm : 2 ≤ m) (L : List (σ × List (Fin 2)))
    (hL : ∀ p ∈ L, p.2 ≠ [] ∧ p.2.length ≤ m) (hJ : excess L ≤ 2 * (m - 1)) {C : ℝ} (hC : 0 ≤ C)
    {K : Set E2} (hK : IsCompact K) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u : σ → E2 → ℝ, (∀ s, ContDiff ℝ ∞ (u s)) →
      (∀ s, HasCompactSupport (u s)) → ∀ M : ℝ, 1 ≤ M → (∀ s x, ‖fderiv ℝ (u s) x‖ ≤ C) →
      (∀ s, eLpNorm (iteratedFDeriv ℝ m (u s)) 2 volume ≤ ENNReal.ofReal (C * M)) →
      ∀ w : E2 → ℝ, Continuous w → (∀ x ∉ K, w x = 0) → ∀ A : ℝ, 0 ≤ A → (∀ x, |w x| ≤ A) →
      |∫ x, w x * gprod u L x| ≤ C' * A * M ^ ((excess L : ℝ) / ((m : ℝ) - 1)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_gprod_le hm L hL hC
  set q : ℝ := (excess L : ℝ) / (2 * ((m : ℝ) - 1)) with hq
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (by positivity)]
    have : (excess L : ℝ) ≤ ((2 * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hJ
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat] at this
  set p : ℝ≥0∞ := (ENNReal.ofReal (1 - q))⁻¹
  have hpq : ENNReal.HolderTriple p (gnExp m (excess L)) 1 := ⟨by
    simp only [gnExp, inv_inv, p, ← hq]
    rw [← ENNReal.ofReal_add (by linarith) hq0]; simp⟩
  have hvK : volume K < ⊤ := hK.measure_lt_top
  set V := eLpNorm (K.indicator fun _ : E2 ↦ (1 : ℝ)) p volume with hV
  have hVt : V ≠ ⊤ := ((memLp_indicator_const p hK.measurableSet.nullMeasurableSet (1 : ℝ) (Or.inr hvK.ne)).eLpNorm_lt_top).ne
  refine ⟨V.toReal * C₁, by positivity, fun u hu hc M hM k1 k2 w hw hwK A hA hwA ↦ ?_⟩
  have a1 := h₁ u hu hc M hM k1 k2
  have a2 : eLpNorm w p volume ≤ ENNReal.ofReal A * V := by
    have h1 : eLpNorm w p volume ≤ eLpNorm (A • K.indicator fun _ : E2 ↦ (1 : ℝ)) p volume := by
      refine eLpNorm_mono hw.aestronglyMeasurable fun x ↦ ?_
      by_cases hx : x ∈ K
      · simpa [hx, abs_of_nonneg hA] using hwA x
      · simp [hx, hwK x hx]
    refine h1.trans_eq ?_
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hA]
  have a3 := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := gnExp m (excess L)) (r := 1) (μ := volume)
    hw.aestronglyMeasurable (continuous_gprod hu L).aestronglyMeasurable
  have a4 : ENNReal.ofReal |∫ x, w x * gprod u L x| ≤
      ENNReal.ofReal (V.toReal * C₁ * A * M ^ ((excess L : ℝ) / ((m : ℝ) - 1))) := by
    calc ENNReal.ofReal |∫ x, w x * gprod u L x| = ‖∫ x, w x * gprod u L x‖ₑ := by
          rw [← Real.norm_eq_abs, ofReal_norm]
      _ ≤ ∫⁻ x, ‖w x * gprod u L x‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm (w • gprod u L) 1 volume := by
          rw [eLpNorm_one_eq_lintegral_enorm (hw.smul (continuous_gprod hu L)).aestronglyMeasurable]
          rfl
      _ ≤ _ := a3.trans (mul_le_mul' a2 a1)
      _ = _ := by
        rw [← ENNReal.ofReal_toReal hVt, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 a4

end HearSurface
