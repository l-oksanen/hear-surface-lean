module

public import Solution.HearSurface.Kernels.PlaneWave
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The Fourier transform at scale `h` on the plane

`scaledFourier h v θ = (2πh)^{-2} ∫ e^{-iz·θ/h} v(z) dz`. It has the inversion formula
`v(z) = ∫ e^{iz·θ/h} scaledFourier h v θ dθ` (`integral_phase_mul_scaledFourier`) and the identity
of Plancherel `∫ |scaledFourier h v|² = (2πh)^{-2} ∫ |v|²` (`integral_norm_sq_scaledFourier`). The
derivatives of a superposition of plane waves are bounded in `norm_iteratedFDeriv_superposition_le`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff InnerProductSpace FourierTransform

/-- **The Fourier transform at scale `h`**: `(2πh)^{-2} ∫ e^{-iz·θ/h} v(z) dz`. -/
def scaledFourier (h : ℝ) (v : E2 → ℂ) (θ : E2) : ℂ :=
  (((2 * Real.pi * h)⁻¹ ^ 2 : ℝ) : ℂ) * ∫ z, phase h (-θ) z * v z

variable {h : ℝ} {v : E2 → ℂ}

theorem phase_eq_exp (hh : h ≠ 0) (θ z : E2) :
    phase h θ z = Complex.exp (((2 * Real.pi * ⟪z, (2 * Real.pi * h)⁻¹ • θ⟫_ℝ : ℝ) : ℂ) *
      Complex.I) := by
  rw [phase, real_inner_smul_right]
  congr 1
  have h1 : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem scaledFourier_eq (hh : h ≠ 0) (v : E2 → ℂ) (θ : E2) : scaledFourier h v θ =
    (((2 * Real.pi * h)⁻¹ ^ 2 : ℝ) : ℂ) * 𝓕 v ((2 * Real.pi * h)⁻¹ • θ) := by
  rw [scaledFourier, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change phase h (-θ) z * v z = _ • v z
  rw [phase_eq_exp hh, smul_eq_mul]
  congr 3
  rw [smul_neg, inner_neg_right]
  push_cast; ring

theorem continuous_scaledFourier (hh : h ≠ 0) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    Continuous (scaledFourier h v) := by
  rw [funext (scaledFourier_eq hh v)]
  have h1 : Continuous (𝓕 v) := (𝓕 (hc.toSchwartzMap hv)).continuous
  exact continuous_const.mul (h1.comp (continuous_const_smul _))

theorem integrable_scaledFourier (hh : 0 < h) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    Integrable (scaledFourier h v) := by
  rw [funext (scaledFourier_eq hh.ne' v)]
  have h1 : Integrable (𝓕 v) := (𝓕 (hc.toSchwartzMap hv)).integrable
  exact (h1.comp_smul (by have := Real.pi_pos; positivity)).const_mul _

theorem finrank_E2 : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin

/-- **Inversion of the Fourier transform at scale `h`.** -/
theorem integral_phase_mul_scaledFourier (hh : 0 < h) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (z : E2) : ∫ θ, phase h θ z * scaledFourier h v θ = v z := by
  set R : ℝ := (2 * Real.pi * h)⁻¹
  have hR : 0 < R := by have := Real.pi_pos; positivity
  have hF : 𝓕⁻ (𝓕 v) = v := hv.continuous.fourierInv_fourier_eq
    (hv.continuous.integrable_of_hasCompactSupport hc) (𝓕 (hc.toSchwartzMap hv)).integrable
  have h1 : ∀ θ, phase h θ z * scaledFourier h v θ = ((R ^ 2 : ℝ) : ℂ) *
      (fun ξ ↦ Complex.exp ((↑(2 * Real.pi * ⟪ξ, z⟫_ℝ) * Complex.I)) • 𝓕 v ξ) (R • θ) := fun θ ↦ by
    rw [scaledFourier_eq hh.ne', phase_eq_exp hh.ne', real_inner_comm]
    simp only [smul_eq_mul]
    ring
  rw [funext h1, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun ξ ↦ Complex.exp ((↑(2 * Real.pi * ⟪ξ, z⟫_ℝ) * Complex.I)) • 𝓕 v ξ) R (hR := hR.le),
    finrank_E2, ← Real.fourierInv_eq', hF, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-- **The identity of Plancherel** at scale `h`. -/
theorem integral_norm_sq_scaledFourier (hh : 0 < h) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) :
    ∫ θ, ‖scaledFourier h v θ‖ ^ 2 = (2 * Real.pi * h)⁻¹ ^ 2 * ∫ z, ‖v z‖ ^ 2 := by
  set R : ℝ := (2 * Real.pi * h)⁻¹
  have hR : 0 < R := by have := Real.pi_pos; positivity
  have h1 : ∀ θ, ‖scaledFourier h v θ‖ ^ 2 = R ^ 4 * (fun ξ ↦ ‖𝓕 v ξ‖ ^ 2) (R • θ) := fun θ ↦ by
    rw [scaledFourier_eq hh.ne', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  have h2 : ∫ ξ, ‖𝓕 v ξ‖ ^ 2 = ∫ z, ‖v z‖ ^ 2 :=
    SchwartzMap.integral_norm_sq_fourier (hc.toSchwartzMap hv)
  rw [funext h1, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun ξ ↦ ‖𝓕 v ξ‖ ^ 2) R (hR := hR.le), finrank_E2, h2,
    smul_eq_mul, ← mul_assoc]
  congr 1
  field_simp

/-- **Derivatives of a superposition of plane waves.** -/
theorem norm_iteratedFDeriv_superposition_le (hh : 0 < h) {b : E2 → ℂ} {m : ℕ}
    (hb : AEStronglyMeasurable b) (hi : ∀ n ≤ m, Integrable fun θ : E2 ↦ ‖θ‖ ^ n * ‖b θ‖)
    {j : ℕ} (hj : j ≤ m) (z : E2) :
    ‖iteratedFDeriv ℝ j (fun z ↦ ∫ θ, phase h θ z * b θ) z‖ ≤
      h⁻¹ ^ j * ∫ θ, ‖θ‖ ^ j * ‖b θ‖ := by
  set R : ℝ := (2 * Real.pi * h)⁻¹
  have hR : 0 < R := by have := Real.pi_pos; positivity
  set L : E2 →L[ℝ] E2 →L[ℝ] ℝ := (-R) • innerSL ℝ
  have hL : ‖L‖ ≤ R := by
    refine ContinuousLinearMap.opNorm_le_bound₂ _ hR.le fun x y ↦ ?_
    change ‖(-R) * ⟪x, y⟫_ℝ‖ ≤ _
    rw [norm_mul, norm_neg, Real.norm_of_nonneg hR.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) hR.le
  have h1 : (fun z ↦ ∫ θ, phase h θ z * b θ) =
      VectorFourier.fourierIntegral 𝐞 volume L.toLinearMap₁₂ b := by
    funext z
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    change phase h θ z * b θ = 𝐞 (-(-R * ⟪θ, z⟫_ℝ)) • b θ
    rw [phase_eq_exp hh.ne', Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      real_inner_smul_right, real_inner_comm z θ]
    change Complex.exp (((2 * Real.pi * (R * ⟪z, θ⟫_ℝ) : ℝ) : ℂ) * Complex.I) * b θ = _
    congr 3
    push_cast; ring
  have hhalf : 2 * Real.pi * ‖L‖ ≤ h⁻¹ := by
    calc 2 * Real.pi * ‖L‖ ≤ 2 * Real.pi * R := by have := Real.pi_pos; gcongr
      _ = h⁻¹ := by have := Real.pi_pos.ne'; simp only [R]; field_simp
  rw [h1, VectorFourier.iteratedFDeriv_fourierIntegral (N := (m : ℕ∞)) L
    (fun n hn ↦ hi n (by exact_mod_cast hn)) hb (by exact_mod_cast hj)]
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((hi j hj).const_mul _) (Eventually.of_forall fun θ ↦ ?_)
  refine (VectorFourier.norm_fourierPowSMulRight_le L b θ j).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by have := Real.pi_pos; positivity) hhalf j)
    (by positivity)

/-- `(1 + ‖θ‖²)^{-2}` is integrable on the plane. -/
theorem integrable_japanese : Integrable fun θ : E2 ↦ (1 + ‖θ‖ ^ 2)⁻¹ ^ 2 := by
  have h1 := integrable_rpow_neg_one_add_norm_sq (E := E2) (μ := volume) (r := 4)
    (by rw [finrank_E2]; norm_num)
  refine h1.congr (Eventually.of_forall fun θ ↦ ?_)
  change (1 + ‖θ‖ ^ 2) ^ (-(4 : ℝ) / 2) = _
  rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast]
  exact (inv_pow _ _).symm

end HearSurface
