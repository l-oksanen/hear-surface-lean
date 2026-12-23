module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The complex Gaussian approximate identity in the plane

For `Re z > 0` and `v > 0`, the complex Gaussian `G_v(Z) = (4π z v)⁻¹ e^{-|Z|²/(4zv)}` on `ℝ²`
has integral one. This module proves that `G_v` is an approximate identity as `v → 0⁺`: for a
bounded measurable function `H` that is continuous at the origin, `∫ H G_v → H(0)`.

## Main results

* `HearSurface.integral_planeGauss`: `∫ G_v = 1`.
* `HearSurface.tendsto_integral_mul_planeGauss`: `∫ H G_v → H(0)` as `v → 0⁺`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set

/-- The plane `ℝ²`. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The complex Gaussian `(4π z v)⁻¹ e^{-t/(4zv)}` as a function of `t = |Z|²`. -/
def planeGauss (z : ℂ) (v t : ℝ) : ℂ :=
  (4 * Real.pi * z * v)⁻¹ * Complex.exp (-(t : ℂ) / (4 * z * v))

theorem re_inv_four_mul_pos {z : ℂ} (hz : 0 < z.re) : 0 < (1 / (4 * z)).re := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
  have h4 : (4 * z).re = 4 * z.re := by simp
  rw [h4]
  have : 0 < ‖4 * z‖ := norm_pos_iff.2 (mul_ne_zero (by norm_num) hz0)
  positivity

/-- The Gaussian at time `1` written with `b = 1 / (4z)`. -/
theorem planeGauss_one_eq (z : ℂ) (W : E2) :
    planeGauss z 1 (‖W‖ ^ 2) =
      (4 * Real.pi * z)⁻¹ * Complex.exp (-(1 / (4 * z)) * (‖W‖ : ℂ) ^ 2) := by
  simp only [planeGauss, Complex.ofReal_one, mul_one]
  congr 2
  push_cast
  ring

/-- The complex Gaussian at time `1` is integrable. -/
theorem integrable_planeGauss_one {z : ℂ} (hz : 0 < z.re) :
    Integrable fun W : E2 ↦ planeGauss z 1 (‖W‖ ^ 2) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E2)
    (re_inv_four_mul_pos hz) 0 0
  simp only [zero_mul, add_zero] at h
  simp_rw [planeGauss_one_eq]
  exact h.const_mul _

/-- **The complex Gaussian has integral one** at time `1`. -/
theorem integral_planeGauss_one {z : ℂ} (hz : 0 < z.re) :
    ∫ W : E2, planeGauss z 1 (‖W‖ ^ 2) = 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  simp_rw [planeGauss_one_eq]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm (re_inv_four_mul_pos hz)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
  rw [show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- The change of variables `Z = √v W`. -/
theorem integral_mul_planeGauss_eq (H : E2 → ℂ) (z : ℂ) {v : ℝ} (hv : 0 < v) :
    ∫ Z : E2, H Z * planeGauss z v (‖Z‖ ^ 2) =
      ∫ W : E2, H (Real.sqrt v • W) * planeGauss z 1 (‖W‖ ^ 2) := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have h := Measure.integral_comp_smul (μ := (volume : Measure E2))
    (fun Z ↦ H Z * planeGauss z v (‖Z‖ ^ 2)) (Real.sqrt v)
  simp only [finrank_euclideanSpace, Fintype.card_fin, hsq] at h
  rw [abs_of_pos (inv_pos.2 hv)] at h
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hpt : ∀ W : E2, H (Real.sqrt v • W) * planeGauss z 1 (‖W‖ ^ 2) =
      (v : ℂ) * (H (Real.sqrt v • W) * planeGauss z v (‖Real.sqrt v • W‖ ^ 2)) := by
    intro W
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow, hsq]
    simp only [planeGauss, Complex.ofReal_one, mul_one]
    push_cast
    by_cases hz : z = 0
    · simp [hz]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, h, Complex.real_smul, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ hv', one_mul]

/-- **The complex Gaussian approximate identity.** For `Re z > 0` and a bounded measurable `H`
continuous at the origin, `∫ H(Z) (4π z v)⁻¹ e^{-|Z|²/(4zv)} dZ → H(0)` as `v → 0⁺`. -/
theorem tendsto_integral_mul_planeGauss {z : ℂ} (hz : 0 < z.re) {H : E2 → ℂ}
    (hm : Measurable H) {M : ℝ} (hM : ∀ Z, ‖H Z‖ ≤ M) (hc : ContinuousAt H 0) :
    Tendsto (fun v ↦ ∫ Z : E2, H Z * planeGauss z v (‖Z‖ ^ 2)) (𝓝[>] 0) (𝓝 (H 0)) := by
  have hev : (fun v ↦ ∫ W : E2, H (Real.sqrt v • W) * planeGauss z 1 (‖W‖ ^ 2)) =ᶠ[𝓝[>] 0]
      fun v ↦ ∫ Z : E2, H Z * planeGauss z v (‖Z‖ ^ 2) :=
    eventually_nhdsWithin_of_forall fun v hv ↦ (integral_mul_planeGauss_eq H z hv).symm
  refine Tendsto.congr' hev ?_
  have hG := integrable_planeGauss_one (z := z) hz
  have hlim : ∫ W : E2, H 0 * planeGauss z 1 (‖W‖ ^ 2) = H 0 := by
    rw [integral_const_mul, integral_planeGauss_one hz, mul_one]
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun W ↦ M * ‖planeGauss z 1 (‖W‖ ^ 2)‖)
    ?_ ?_ (hG.norm.const_mul M) ?_
  · refine Eventually.of_forall fun v ↦ ?_
    exact ((hm.comp (measurable_const_smul (Real.sqrt v))).aestronglyMeasurable).mul
      hG.aestronglyMeasurable
  · refine Eventually.of_forall fun v ↦ Eventually.of_forall fun W ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  · refine Eventually.of_forall fun W ↦ ?_
    refine Tendsto.mul_const _ ?_
    have h1 : Tendsto (fun v : ℝ ↦ Real.sqrt v • W) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun v : ℝ ↦ Real.sqrt v • W) (𝓝 0) (𝓝 (Real.sqrt 0 • W)) :=
        (Real.continuous_sqrt.smul continuous_const).tendsto 0
      rw [Real.sqrt_zero, zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp h1

end HearSurface
