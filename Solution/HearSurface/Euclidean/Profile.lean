module

public import Solution.HearSurface.Euclidean.Equation

/-!
# Fourier transforms of the maximizing profiles (Lemma 17, item 1; Corollary 18, item 4)

* `fourierP_eucMult`: the multiplier formula `(B(|D|) F)^(ξ) = B(|ξ|) F̂(ξ)` for integrable `F`.
* `eucMaximizer_fourier`: a Euclidean maximizer is integrable and has a continuous Fourier
  transform supported in the annulus `{ξ : a(|ξ|) ≠ 0}`. Taking the Fourier transform of the
  equation `L U = a(|D|)((a(|D|) U)²)` gives `L Û(ξ) = a(|ξ|) ((a(|D|) U)²)^(ξ)`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped InnerProductSpace ENNReal Convolution FourierTransform SchwartzMap

variable {B : ℝ → ℝ}

/-- The Fourier transform of an integrable function is continuous. -/
theorem continuous_fourier_of_integrable {F : E2 → ℂ} (hF : Integrable F) : Continuous (𝓕 F) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hF

theorem continuous_fourierP_of_integrable {F : E2 → ℂ} (hF : Integrable F) :
    Continuous (fourierP F) :=
  (continuous_fourier_of_integrable hF).comp (continuous_const_smul _)

theorem integrable_eucMult (hB : IsTestFn B) {F : E2 → ℝ} (hF : Integrable F) :
    Integrable (eucMult B F) := by
  rw [eucMult_eq_convolution]
  exact hB.integrable_eucKernelRe.integrable_convolution _ hF

/-- **The multiplier formula** `(B(|D|) F)^(ξ) = B(|ξ|) F̂(ξ)` for integrable `F`. -/
theorem fourierP_eucMult (hB : IsTestFn B) {F : E2 → ℝ} (hF : Integrable F) (ξ : E2) :
    fourierP (fun X ↦ (eucMult B F X : ℂ)) ξ = B ‖ξ‖ * fourierP (fun X ↦ (F X : ℂ)) ξ := by
  have hk : Integrable (eucKernel fun p ↦ (B p : ℂ)) := by
    rw [← coe_eucKernelSchwartz hB.ofReal]
    exact (eucKernelSchwartz hB.ofReal).integrable
  have hc : (fun X ↦ (eucMult B F X : ℂ)) =
      (eucKernel fun p ↦ (B p : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        fun X ↦ (F X : ℂ) := by
    ext X
    rw [eucMult_eq_convolution, convolution_def, convolution_def, ← integral_complex_ofReal]
    congr 1
    ext t
    simp [← ofReal_eucKernelRe]
  have h2 := Real.fourier_mul_convolution_eq (R := ℂ) hk hF.ofReal ((2 * Real.pi)⁻¹ • ξ)
  rw [fourierP, fourierP, hc]
  refine h2.trans ?_
  congr 1
  have h := congrArg (fun φ : 𝓢(E2, ℂ) ↦ φ ((2 * Real.pi)⁻¹ • ξ))
    (fourier_eucKernelSchwartz hB.ofReal)
  simp only [SchwartzMap.fourier_coe, coe_eucKernelSchwartz] at h
  rw [h]
  simp only [radialSymbolSchwartz, HasCompactSupport.toSchwartzMap_toFun, radialSymbol,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Real.two_pi_pos]
  congr 2
  field_simp

/-- **Lemma 17, item 1**, Euclidean form: a Euclidean maximizer is integrable and has a
continuous Fourier transform vanishing where `a(|ξ|) = 0`. -/
theorem eucMaximizer_fourier {a : ℝ → ℝ} (ha : IsTestFn a) {U : L2E} (hU : IsEucMaximizer a U)
    (hL : 0 < supJ0 a) :
    Integrable (U : E2 → ℝ) ∧ Continuous (fourierP fun X ↦ (U X : ℂ)) ∧
      ∀ ξ : E2, a ‖ξ‖ = 0 → fourierP (fun X ↦ (U X : ℂ)) ξ = 0 := by
  have hUi := integrable_of_isEucMaximizer ha hU hL
  refine ⟨hUi, continuous_fourierP_of_integrable hUi.ofReal, fun ξ hξ ↦ ?_⟩
  set F := fun Y ↦ eucMult a U Y ^ 2
  have hF : Integrable F := integrable_sq_eucMult ha U
  have heq : (fun X ↦ (U X : ℂ)) =ᵐ[volume]
      fun X ↦ ((supJ0 a)⁻¹ : ℂ) * (eucMult a F X : ℂ) := by
    filter_upwards [eucMaximizer_equation ha hU] with X hX
    rw [← hX]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hL.ne'), one_mul]
  rw [fourierP, Real.fourier_congr_ae heq]
  have h1 : 𝓕 (fun X ↦ ((supJ0 a)⁻¹ : ℂ) * (eucMult a F X : ℂ)) ((2 * Real.pi)⁻¹ • ξ) =
      ((supJ0 a)⁻¹ : ℂ) * fourierP (fun X ↦ (eucMult a F X : ℂ)) ξ := by
    rw [fourierP, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    congr 1
    ext v
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [h1, fourierP_eucMult ha hF, hξ]
  simp

end HearSurface
