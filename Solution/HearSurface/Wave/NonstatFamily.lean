module

public import Solution.HearSurface.Kernels.WeightedBounds
public import Solution.HearSurface.Wave.NonstatJets
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Nonstationary phase along families, with rough factors in the fixed variables

* `integral_mul_fderiv_eq_zero`: the integral of `m ∂_v G` vanishes if the weight `m` does not
  change along `v`.
* `exists_family_nonstationary_le`: nonstationary phase for families of phases and amplitudes in the
  classes `WMap` and `WBd`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set Filter Topology
open scoped ContDiff

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Integration by parts against a weight that is constant along `v`.** -/
theorem integral_mul_fderiv_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] {m : E → ℂ}
    (hm : LocallyIntegrable m μ) {v : E} (hv : ∀ y (t : ℝ), m (y + t • v) = m y) {G : E → ℂ}
    (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) : ∫ y, m y * fderiv ℝ G y v ∂μ = 0 := by
  set K : Set E := (fun p : E × ℝ ↦ p.1 - p.2 • v) '' (tsupport G ×ˢ Icc (-1) 1) with hK
  have hKc : IsCompact K := (hc.prod isCompact_Icc).image (by fun_prop)
  have hd : Continuous fun y ↦ fderiv ℝ G y v :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : HasCompactSupport fun y ↦ fderiv ℝ G y v := hc.fderiv_apply ℝ v
  obtain ⟨B, hB⟩ := hdc.exists_bound_of_continuous hd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hsupp : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y ∉ K, fderiv ℝ G (y + t • v) v = 0 := by
    intro t ht y hy
    have h1 : y + t • v ∉ tsupport G := fun h ↦ hy ⟨(y + t • v, t), ⟨h, ht.1.le, ht.2.le⟩, by simp⟩
    have h2 := fun h ↦ h1 (support_fderiv_subset ℝ h)
    rw [Function.notMem_support.1 h2, zero_apply]
  have hconst : ∀ t : ℝ, ∫ y, m y * G (y + t • v) ∂μ = ∫ y, m y * G y ∂μ := fun t ↦ by
    rw [← integral_add_right_eq_self (fun y ↦ m y * G y) (t • v)]
    simp only [hv]
  have hcontG : ∀ t : ℝ, Integrable (fun y ↦ m y * G (y + t • v)) μ := fun t ↦ by
    have h1 := integrable_mul_of_tsupport (hc.comp_homeomorph (Homeomorph.addRight (t • v))) hm
      (hG.continuous.comp (continuous_id.add continuous_const)) subset_rfl
    exact h1
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ)
    (F := fun t y ↦ m y * G (y + t • v)) (F' := fun t y ↦ m y * fderiv ℝ G (y + t • v) v)
    (x₀ := 0) (s := Ioo (-1) 1) (bound := fun y ↦ K.indicator (fun y ↦ ‖m y‖ * B) y)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t ↦ (hcontG t).aestronglyMeasurable) (hcontG 0)
    (hm.aestronglyMeasurable.mul (hd.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun y t ht ↦ by
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy, norm_mul]
        exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
      · rw [indicator_of_notMem hy, hsupp t ht y hy, mul_zero, norm_zero])
    ((integrable_indicator_iff hKc.measurableSet).2
      (((hm.integrableOn_isCompact hKc).norm).mul_const B))
    (Eventually.of_forall fun y t _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ y + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add y
      exact ((hG.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1).const_mul (m y))
  have h2 := hder.2
  simp only [hconst] at h2
  have h3 := h2.unique (hasDerivAt_const (0 : ℝ) (∫ y, m y * G y ∂μ))
  simpa using h3

end Translation

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ B : Type*} [Fintype B]
  {lam : κ → ℝ} {D : κ → Set E} {Φ : κ → E → ℝ} {a : κ → E → ℂ}

theorem WBd.exists_jetBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : κ → E → F}
    (hl : ∀ k, 1 ≤ lam k) {N : ℕ} (hf : WBd lam N 0 D f) :
    ∃ C ≥ (0 : ℝ), ∀ k, ∀ y ∈ D k, JetBound N (f k) y C (lam k) := by
  obtain ⟨C, hC1, hC⟩ := hf.exists_const hl
  exact ⟨C, zero_le_one.trans hC1, fun k y hy ↦ ⟨(hf.1 k y hy).of_le (by exact_mod_cast le_top),
    fun a ha ↦ hC a ha k y hy⟩⟩

/-- A family that vanishes near the points outside `D` is smooth, with support in `D`. -/
theorem contDiff_of_eventuallyEq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {D : Set E} (h1 : ∀ y ∈ D, ContDiffAt ℝ ∞ f y) (h0 : ∀ y ∉ D, f =ᶠ[𝓝 y] 0) :
    ContDiff ℝ ∞ f ∧ tsupport f ⊆ D := by
  refine ⟨contDiff_iff_contDiffAt.2 fun y ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hy : y ∈ D
    · exact h1 y hy
    · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq (h0 y hy)
  · by_contra hyD
    exact (notMem_tsupport_iff_eventuallyEq.2 (h0 y hyD)) hy

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Nonstationary phase along a family.** The phases are in the class `WMap` and the amplitudes in
the class `WBd` of frequencies `λ_k`. The directions `v_b` have the constant weights `w_b`, and the
rough factor `m` does not change along the directions of nonzero weight. -/
theorem exists_family_nonstationary_le (μ : Measure E) [μ.IsAddHaarMeasure] (v : B → E)
    (w : B → ℝ) (hl : ∀ k, 1 ≤ lam k)
    (hΦ : ∀ N, WMap lam N D Φ) (ha : ∀ N, WBd lam N 0 D a) (h0 : ∀ k, ∀ y ∉ D k, a k =ᶠ[𝓝 y] 0)
    {c : ℝ} (hc : 0 < c) (hns : ∀ k, ∀ y ∈ D k, c ≤ gradSq v (fun b _ ↦ w b) (Φ k) y) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ k (m : E → ℂ) (K : Set E) (M h : ℝ), IsCompact K → D k ⊆ K →
      LocallyIntegrable m μ → ∫ y in K, ‖m y‖ ∂μ ≤ M →
      (∀ b, w b ≠ 0 → ∀ y (t : ℝ), m (y + t • v b) = m y) → 0 < h →
        ‖∫ y, m y * (oscPhase (Φ k) h y * a k y) ∂μ‖ ≤ C * (h * lam k) ^ N * M := by
  obtain ⟨C₀, hC₀, hC₀'⟩ : ∃ C₀ ≥ (0 : ℝ), ∀ k, ∀ y ∈ D k, ∀ b,
      JetBound N (fun y ↦ fderiv ℝ (Φ k) y (v b)) y C₀ (lam k) := by
    have h1 := fun b ↦ (((hΦ (N + 1)).fderiv_wBd).clm (ContinuousLinearMap.apply ℝ ℝ (v b))
      ).exists_jetBound hl
    choose C hC0 hC using h1
    refine ⟨∑ b, C b, Finset.sum_nonneg fun b _ ↦ hC0 b, fun k y hy b ↦ ?_⟩
    exact (hC b k y hy).mono le_rfl (Finset.single_le_sum (f := C) (fun b _ ↦ hC0 b)
      (Finset.mem_univ b)) (zero_le_one.trans (hl k)) le_rfl
  obtain ⟨A, hA, hA'⟩ := (ha N).exists_jetBound hl
  obtain ⟨C, hC, H⟩ := exists_nonstationary_le v (fun b _ ↦ w b) (∑ b, |w b|) C₀ hc N
  refine ⟨C * A, by positivity, fun k m K M h hK hDK hm hM hmv hh ↦ ?_⟩
  obtain ⟨has, hat⟩ := contDiff_of_eventuallyEq_zero (ha 0 |>.1 k) (h0 k)
  have hl0 := zero_le_one.trans (hl k)
  refine (H μ m K M (Φ k) h (lam k) hK hm hM (fun b G hG hGc ↦ ?_) hh (hl k) (a k) A hA has
    (hat.trans hDK) (fun b y _ ↦ contDiffAt_const) (fun y hy ↦ (hΦ 0).1 k y (hat hy))
    fun y hy ↦ ⟨hA' k y (hat hy), fun b ↦ ?_, hC₀' k y (hat hy), hns k y (hat hy)⟩).trans
      (le_of_eq (by ring))
  · have h1 : ∀ y, fderiv ℝ (fun y ↦ ((w b : ℝ) : ℂ) * G y) y (v b) =
        (w b : ℂ) * fderiv ℝ G y (v b) := fun y ↦ by
      rw [((hG.differentiable one_ne_zero y).hasFDerivAt.const_mul ((w b : ℝ) : ℂ)).fderiv]
      rfl
    simp only [h1]
    by_cases hb : w b = 0
    · simp [hb]
    · have h2 := integral_mul_fderiv_eq_zero μ hm (hmv b hb) hG hGc
      calc _ = ∫ y, (w b : ℂ) * (m y * fderiv ℝ G y (v b)) ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            simp only; ring
        _ = 0 := by rw [integral_const_mul, h2, mul_zero]
  · refine (JetBound.const (a := N) (x := y) (w b) hl0).mono le_rfl ?_ hl0 le_rfl
    exact Finset.single_le_sum (f := fun b ↦ |w b|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)

end Family

end HearSurface
