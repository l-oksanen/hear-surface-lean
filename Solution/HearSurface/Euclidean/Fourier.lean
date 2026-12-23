module

public import Solution.HearSurface.Euclidean.Basic
public import Mathlib.Analysis.Fourier.Convolution

/-!
# The kernel of a real radial multiplier is real and even

For a real symbol `B` the kernel `k_B = 𝓕⁻ (η ↦ B(2π|η|))` is real and even, so `Re k_B` loses
nothing (`ofReal_eucKernelRe`), and `𝓕 k_B` is the symbol (`fourier_eucKernelSchwartz`).
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set Complex
open scoped ContDiff InnerProductSpace ENNReal FourierTransform SchwartzMap ComplexConjugate

/-- For an even function the Fourier transform and its inverse agree. -/
theorem fourierInv_eq_fourier_of_even {g : E2 → ℂ} (hg : ∀ ξ, g (-ξ) = g ξ) : 𝓕⁻ g = 𝓕 g := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  simp_rw [hg]

/-- The Fourier transform of an even function is even. -/
theorem fourier_neg_of_even {g : E2 → ℂ} (hg : ∀ ξ, g (-ξ) = g ξ) (w : E2) :
    𝓕 g (-w) = 𝓕 g w := by
  rw [← Real.fourierInv_eq_fourier_neg, fourierInv_eq_fourier_of_even hg]

/-- The conjugate of the Fourier transform of a real function is its inverse transform. -/
theorem conj_fourier_ofReal (r : E2 → ℝ) (w : E2) :
    conj (𝓕 (fun ξ ↦ (r ξ : ℂ)) w) = 𝓕⁻ (fun ξ ↦ (r ξ : ℂ)) w := by
  rw [Real.fourier_eq', Real.fourierInv_eq', ← integral_conj]
  congr 1
  ext v
  simp only [smul_eq_mul, map_mul, conj_ofReal, ← exp_conj, conj_I]
  congr 2
  push_cast
  ring

/-- The Fourier transform of a real even function is real. -/
theorem fourier_ofReal_im_of_even {r : E2 → ℝ} (hr : ∀ ξ, r (-ξ) = r ξ) (w : E2) :
    (𝓕 (fun ξ ↦ (r ξ : ℂ)) w).im = 0 := by
  rw [← conj_eq_iff_im, conj_fourier_ofReal, fourierInv_eq_fourier_of_even (by simp [hr])]

theorem radialSymbol_neg (B : ℝ → ℂ) (ξ : E2) : radialSymbol B (-ξ) = radialSymbol B ξ := by
  simp [radialSymbol]

/-- `k_B = 𝓕 (η ↦ B(2π|η|))`. -/
theorem eucKernel_eq_fourier (B : ℝ → ℂ) : eucKernel B = 𝓕 (radialSymbol B) :=
  fourierInv_eq_fourier_of_even (radialSymbol_neg B)

/-- The kernel of a real symbol is real. -/
theorem eucKernel_ofReal_im (B : ℝ → ℝ) (Y : E2) : (eucKernel (fun p ↦ (B p : ℂ)) Y).im = 0 := by
  rw [eucKernel_eq_fourier]
  exact fourier_ofReal_im_of_even (r := fun ξ ↦ B (2 * Real.pi * ‖ξ‖)) (by simp) Y

/-- The kernel of a real symbol is the real kernel `Re k_B`. -/
theorem ofReal_eucKernelRe (B : ℝ → ℝ) (Y : E2) :
    (eucKernelRe B Y : ℂ) = eucKernel (fun p ↦ (B p : ℂ)) Y := by
  apply Complex.ext <;> simp [eucKernelRe, eucKernel_ofReal_im]

/-- The kernel is even. -/
theorem eucKernel_neg (B : ℝ → ℂ) (Y : E2) : eucKernel B (-Y) = eucKernel B Y := by
  rw [eucKernel_eq_fourier]
  exact fourier_neg_of_even (radialSymbol_neg B) Y

theorem eucKernelRe_neg (B : ℝ → ℝ) (Y : E2) : eucKernelRe B (-Y) = eucKernelRe B Y := by
  simp [eucKernelRe, eucKernel_neg]

/-- `𝓕 k_B` is the symbol `η ↦ B(2π|η|)`. -/
theorem fourier_eucKernelSchwartz {B : ℝ → ℂ} (hB : IsTestFnC B) :
    𝓕 (eucKernelSchwartz hB) = radialSymbolSchwartz hB := by
  simp [eucKernelSchwartz]

/-- The product of test functions is a test function. -/
theorem IsTestFn.mul {A B : ℝ → ℝ} (hA : IsTestFn A) (hB : IsTestFn B) :
    IsTestFn fun p ↦ A p * B p where
  smooth := hA.smooth.mul hB.smooth
  hasCompactSupport := hA.hasCompactSupport.mul_right
  tsupport_subset := (tsupport_mul_subset_left).trans hA.tsupport_subset

end HearSurface
