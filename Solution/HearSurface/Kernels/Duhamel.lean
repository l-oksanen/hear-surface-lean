module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Duhamel's formula for a scalar linear equation

If `η' = ε - a η` on `(0, u]` and `η(v) → η₀` as `v → 0⁺`, then
`η(u) = e^{-au} η₀ + ∫₀ᵘ e^{-a(u-v)} ε(v) dv` (`eq_exp_mul_add_integral_of_hasDerivAt`). This is
the formula for each eigenfunction coefficient of the heat remainder.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Filter Set
open scoped Topology Interval

/-- **Duhamel's formula for `η' = ε - a η`.** If `η' = ε - a η` on `(0, u]`, `η(v) → η₀` as
`v → 0⁺` and `ε` is integrable on `[0, u]`, then
`η(u) = e^{-au} η₀ + ∫₀ᵘ e^{-a(u-v)} ε(v) dv`. -/
theorem eq_exp_mul_add_integral_of_hasDerivAt {η ε : ℝ → ℂ} {a η₀ : ℂ} {u : ℝ} (hu : 0 < u)
    (hd : ∀ v ∈ Ioc 0 u, HasDerivAt η (ε v - a * η v) v)
    (h0 : Tendsto η (𝓝[>] 0) (𝓝 η₀)) (hε : IntervalIntegrable ε volume 0 u) :
    η u = Complex.exp (-(a * u)) * η₀ +
      ∫ v in (0 : ℝ)..u, Complex.exp (-(a * (u - v))) * ε v := by
  set E : ℝ → ℂ := fun v ↦ Complex.exp (a * v)
  have hE : ∀ v : ℝ, HasDerivAt E (a * E v) v := fun v ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ a * (v : ℂ)) a v := by
      simpa using ((hasDerivAt_id v).ofReal_comp).const_mul a
    simpa [E, mul_comm] using h1.cexp
  have hEc : Continuous E := by fun_prop
  set φ : ℝ → ℂ := fun v ↦ E v * η v
  set G : ℝ → ℂ := fun v ↦ E v * ε v
  have hφ : ∀ v ∈ Ioc 0 u, HasDerivAt φ (G v) v := fun v hv ↦ by
    have := (hE v).mul (hd v hv)
    convert this using 1
    simp only [G]
    ring
  have hG : IntervalIntegrable G volume 0 u := hε.continuousOn_mul hEc.continuousOn
  -- `φ u - φ δ = ∫_δ^u G` for `0 < δ < u`
  have hFTC : ∀ δ ∈ Ioo 0 u, φ u - φ δ = ∫ v in δ..u, G v := fun δ hδ ↦ by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv ↦ ?_) ?_).symm
    · rw [uIcc_of_le hδ.2.le] at hv
      exact hφ v ⟨hδ.1.trans_le hv.1, hv.2⟩
    · exact hG.mono_set (by
        rw [uIcc_of_le hδ.2.le, uIcc_of_le hu.le]
        exact Icc_subset_Icc hδ.1.le le_rfl)
  -- the limits as `δ → 0⁺`
  have hprim : Tendsto (fun δ ↦ ∫ v in (0 : ℝ)..δ, G v) (𝓝[>] 0) (𝓝 0) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hG
      (show (0 : ℝ) ∈ [[0, u]] from left_mem_uIcc) 0 left_mem_uIcc
    rw [uIcc_of_le hu.le] at hc
    have := hc.tendsto
    rw [intervalIntegral.integral_same] at this
    exact this.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT hu))
  have hlim1 : Tendsto φ (𝓝[>] 0) (𝓝 η₀) := by
    have : Tendsto E (𝓝[>] 0) (𝓝 1) := by
      have := (hEc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [E] using this
    simpa using this.mul h0
  have hlim2 : Tendsto φ (𝓝[>] 0) (𝓝 (φ u - ∫ v in (0 : ℝ)..u, G v)) := by
    have h := (tendsto_const_nhds (x := φ u - ∫ v in (0 : ℝ)..u, G v)).add hprim
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hu] with δ hδ
    have h1 := hFTC δ hδ
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hG.mono_set (by rw [uIcc_of_le hδ.1.le, uIcc_of_le hu.le]; exact Icc_subset_Icc le_rfl hδ.2.le))
      (hG.mono_set (by rw [uIcc_of_le hδ.2.le, uIcc_of_le hu.le]; exact Icc_subset_Icc hδ.1.le le_rfl))
    rw [← h2]
    linear_combination h1
  have hη₀ : η₀ = φ u - ∫ v in (0 : ℝ)..u, G v := tendsto_nhds_unique hlim1 hlim2
  have hEu : Complex.exp (-(a * u)) * E u = 1 := by
    rw [← Complex.exp_add]; simp
  have hint : ∫ v in (0 : ℝ)..u, Complex.exp (-(a * (u - v))) * ε v =
      Complex.exp (-(a * u)) * ∫ v in (0 : ℝ)..u, G v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    simp only [G, E, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hint, hη₀, mul_sub, sub_add_cancel]
  simp only [φ, ← mul_assoc, hEu, one_mul]

end HearSurface
