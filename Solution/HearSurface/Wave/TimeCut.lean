module

public import Solution.HearSurface.Wave.TestFn
public import TauCeti.Analysis.Fourier.NonstationaryPhase.Parametric

/-!
# The time cutoff

`exists_norm_integral_timeCut_le`: the integral over `r ∈ ℛ` of `b(r) (1 - χ_T(2rt)) e^{i(tr² - rT)/h}` is
at most `C_N h^N (1 + |t|)^{-N}`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff

/-- The oscillating factor `e^{i(tr² - rT)/h}`. -/
def timePhase (T h t r : ℝ) : ℂ := Complex.exp (Complex.I * (t * r ^ 2 - r * T) / h)

/-- The oscillating factor has absolute value one. -/
theorem norm_timePhase (T h t r : ℝ) : ‖timePhase T h t r‖ = 1 := by
  rw [timePhase, show Complex.I * (t * r ^ 2 - r * T) / h =
    (((t * r ^ 2 - r * T) / h : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The points of `ℛ` exceed `1/2`. -/
theorem half_lt_of_mem_waveR' {r : ℝ} (hr : r ∈ waveR) : 1 / 2 < r := by
  have h3 : √3 < 1.9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : 1 / 1.9 < 1 / √3 := one_div_lt_one_div_of_lt (by positivity) h3
  have := hr.1
  norm_num at h1 this ⊢
  linarith

/-- **The time cutoff has a rapid effect** (integration by parts in `r`). -/
theorem exists_norm_integral_timeCut_le {T : ℝ} (hT : 0 < T) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Ioo (T / 2) (2 * T)) (hχ1 : ∀ᶠ s in 𝓝 T, χ s = 1) {b : ℝ → ℂ}
    (hb : ContDiff ℝ ∞ b) (hbs : tsupport b ⊆ waveR) (hbc : HasCompactSupport b) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t : ℝ,
      ‖∫ r, b r * (1 - χ (2 * r * t)) * timePhase T h t r‖ ≤ C * h ^ N * (1 + |t|)⁻¹ ^ N := by
  set T₁ := 2 * T + 1
  have hT₁ : 0 < T₁ := by positivity
  have hpi := Real.pi_pos
  -- bounded times
  set a : ℝ × ℝ → ℂ := fun q ↦ b q.2 * (1 - χ (2 * q.2 * q.1)) with ha
  have hac : ContDiff ℝ ∞ a := (hb.comp contDiff_snd).mul (contDiff_const.sub
    (Complex.ofRealCLM.contDiff.comp (hχ.comp ((contDiff_const.mul contDiff_snd).mul contDiff_fst))))
  have hasupp : tsupport a ⊆ univ ×ˢ tsupport b :=
    closure_minimal (fun q hq ↦ ⟨mem_univ _, subset_tsupport _ fun h ↦ hq (by simp [ha, h])⟩)
      (isClosed_univ.prod (isClosed_tsupport b))
  set θ : ℝ × ℝ → ℝ := fun q ↦ (q.1 * q.2 ^ 2 - q.2 * T) / (2 * Real.pi) with hθ
  have hθd : ∀ t r, HasDerivAt (fun r ↦ θ (t, r)) ((2 * r * t - T) / (2 * Real.pi)) r := fun t r ↦ by
    have := ((((hasDerivAt_id r).pow 2).const_mul t).sub ((hasDerivAt_id r).mul_const T)).div_const
      (2 * Real.pi)
    exact this.congr_deriv (by simp; ring)
  obtain ⟨C₁, hC₁⟩ := TauCeti.exists_forall_abs_pow_mul_norm_integral_le (μ := volume) (a := a)
    (θ := θ) hac (by simp only [hθ]; fun_prop) hbc.isCompact hasupp (isCompact_Icc (a := -T₁) (b := T₁))
    (fun q hq _ h0 ↦ by
      have h1 : (2 * q.2 * q.1 - T) / (2 * Real.pi) = 0 := by
        rw [← (hθd q.1 q.2).deriv, ← fderiv_apply_one_eq_deriv, h0]; rfl
      have h2 : 2 * q.2 * q.1 = T := by
        rw [div_eq_zero_iff] at h1; rcases h1 with h1 | h1
        · linarith
        · linarith
      have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 q, a p = 0 := by
        have hc : ContinuousAt (fun p : ℝ × ℝ ↦ 2 * p.2 * p.1) q := by fun_prop
        have := hc.eventually (p := fun s ↦ χ s = 1)
          (by change ∀ᶠ s in 𝓝 (2 * q.2 * q.1), χ s = 1; rw [h2]; exact hχ1)
        filter_upwards [this] with p hp
        simp [ha, hp]
      exact (notMem_tsupport_iff_eventuallyEq.2 h3) hq) N
  -- large times
  set θ' : ℝ × ℝ → ℝ := fun q ↦ (q.2 ^ 2 - q.1 * T * q.2) / (2 * Real.pi) with hθ'
  have hθd' : ∀ u r, HasDerivAt (fun r ↦ θ' (u, r)) ((2 * r - u * T) / (2 * Real.pi)) r := by
    intro u r
    have := (((hasDerivAt_id r).pow 2).sub ((hasDerivAt_id r).const_mul (u * T))).div_const
      (2 * Real.pi)
    exact this.congr_deriv (by simp)
  obtain ⟨C₂, hC₂⟩ := TauCeti.exists_forall_abs_pow_mul_norm_integral_mul_fourierChar_le
    (μ := volume) hb hbc (θ := θ') (by simp only [hθ']; fun_prop)
    (isCompact_Icc (a := -(1 / T₁)) (b := 1 / T₁)) (fun u hu r hr h0 ↦ by
      have h1 : (2 * r - u * T) / (2 * Real.pi) = 0 := by
        rw [← (hθd' u r).deriv, ← fderiv_apply_one_eq_deriv, h0]; rfl
      have h2 : 2 * r = u * T := by
        rw [div_eq_zero_iff] at h1; rcases h1 with h1 | h1
        · linarith
        · linarith
      have h3 := half_lt_of_mem_waveR' (hbs hr)
      have h4 : u * T ≤ 1 / T₁ * T := mul_le_mul_of_nonneg_right hu.2 hT.le
      have h5 : 1 / T₁ * T < 1 := by
        rw [one_div, inv_mul_lt_iff₀ hT₁]; simp only [T₁]; linarith
      linarith) N
  refine ⟨|C₁| * (1 + T₁) ^ N + |C₂| * (1 + 1 / T₁) ^ N, by positivity, fun h hh t ↦ ?_⟩
  have hh0 := hh.1
  have h1t : 0 < 1 + |t| := by positivity
  rw [mul_assoc, ← mul_pow, ← div_eq_mul_inv]
  by_cases ht : |t| ≤ T₁
  · have h1 := hC₁ t (abs_le.1 ht) (1 / h)
    have e1 : ∀ r, a (t, r) * (𝐞 (1 / h * θ (t, r)) : ℂ) =
        b r * (1 - χ (2 * r * t)) * timePhase T h t r := fun r ↦ by
      simp only [ha, hθ, timePhase, Real.fourierChar_apply]
      congr 2; push_cast; field_simp
    simp only [e1] at h1
    set I := ‖∫ r, b r * (1 - χ (2 * r * t)) * timePhase T h t r‖
    have h2 : I ≤ |C₁| * h ^ N := by
      rw [abs_of_pos (by positivity), one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
      nlinarith [le_abs_self C₁, pow_pos hh0 N]
    have h3 : h ^ N ≤ (1 + T₁) ^ N * (h / (1 + |t|)) ^ N := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ hh0.le ?_ N
      rw [mul_div_assoc', le_div_iff₀ h1t]; nlinarith
    calc I ≤ |C₁| * ((1 + T₁) ^ N * (h / (1 + |t|)) ^ N) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      _ ≤ _ := by
          have : 0 ≤ |C₂| * (1 + 1 / T₁) ^ N * (h / (1 + |t|)) ^ N := by positivity
          linarith
  · have ht' := (not_le.1 ht)
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht'; linarith
    have h1 := hC₂ (1 / t) (abs_le.1 (by
      rw [abs_div, abs_one]; exact one_div_le_one_div_of_le hT₁ ht'.le)) (t / h)
    have e1 : ∀ r, b r * (𝐞 (t / h * θ' (1 / t, r)) : ℂ) =
        b r * (1 - χ (2 * r * t)) * timePhase T h t r := fun r ↦ by
      by_cases hr : r ∈ tsupport b
      · have hr2 := half_lt_of_mem_waveR' (hbs hr)
        have hz : χ (2 * r * t) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
          have h3 := hχs hmem
          rcases le_or_gt 0 t with h4 | h4
          · rw [abs_of_nonneg h4] at ht'
            have : 2 * T + 1 < 2 * r * t := by simp only [T₁] at ht'; nlinarith
            linarith [h3.2]
          · have : 2 * r * t < 0 := by nlinarith
            linarith [h3.1]
        rw [hz]
        simp only [hθ', timePhase, Real.fourierChar_apply, Complex.ofReal_zero, sub_zero, mul_one]
        congr 2; push_cast; field_simp
      · rw [image_eq_zero_of_notMem_tsupport hr]; simp
    simp only [e1] at h1
    set I := ‖∫ r, b r * (1 - χ (2 * r * t)) * timePhase T h t r‖
    have ht1 : 0 < |t| := abs_pos.2 ht0
    have h2 : I ≤ |C₂| * (h / |t|) ^ N := by
      rw [abs_div, abs_of_pos hh0] at h1
      have e : (h / |t|) ^ N * (|t| / h) ^ N = 1 := by
        rw [← mul_pow]; field_simp; simp
      calc I = (h / |t|) ^ N * ((|t| / h) ^ N * I) := by rw [← mul_assoc, e, one_mul]
        _ ≤ (h / |t|) ^ N * |C₂| :=
            mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (by positivity)
        _ = _ := mul_comm _ _
    have h3 : (h / |t|) ^ N ≤ (1 + 1 / T₁) ^ N * (h / (1 + |t|)) ^ N := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ N
      rw [mul_div_assoc', div_le_div_iff₀ ht1 h1t]
      have : 1 ≤ 1 / T₁ * |t| := by rw [one_div, inv_mul_eq_div, le_div_iff₀ hT₁]; linarith
      nlinarith
    calc I ≤ |C₂| * ((1 + 1 / T₁) ^ N * (h / (1 + |t|)) ^ N) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      _ ≤ _ := by
          have : 0 ≤ |C₁| * (1 + T₁) ^ N * (h / (1 + |t|)) ^ N := by positivity
          linarith

end HearSurface
