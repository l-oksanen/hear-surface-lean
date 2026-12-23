module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Convolution.Young
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Euclidean Fourier multipliers on the plane (§4.1)

* `E2`: the plane `ℝ²`; `L2E`: the real space `L²(ℝ²)`.
* `eucKernel B`: the Euclidean convolution kernel `k_B` of the Fourier multiplier `B(|D|)`;
  `eucMult B U = k_B * U`: the multiplier `B(|D|)` applied to `U`.
* `fourierP U`: the Fourier transform `Û(ξ) = ∫ e^{-i X·ξ} U(X) dX` with the paper's phase.
* `IsTestFn`, `IsTestFnC`: real and complex test functions on `(0, ∞)`.

Conventions. Mathlib's Fourier transform `𝓕` has the kernel `e^{-2π i ⟪x, ξ⟫}`; the paper's has
`e^{-i X·ξ}` and the inverse has the measure `(2π)^{-2} dξ`. Thus `Û(ξ) = 𝓕 U (ξ / 2π)` and
`k_B(Y) = (2π)^{-2} ∫ e^{i Y·ξ} B(|ξ|) dξ = 𝓕⁻ (η ↦ B(2π |η|)) (Y)`.

For a test function `B` the symbol `η ↦ B(2π |η|)` is smooth with compact support, so `k_B` is a
Schwartz function (`eucKernelSchwartz`), and `B(|D|)` maps `L²(ℝ²)` to itself
(`memLp_eucMult`).
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff InnerProductSpace ENNReal FourierTransform SchwartzMap Convolution

/-! ### Definitions -/

/-- The plane `ℝ²`. -/
abbrev E2 : Type :=
  EuclideanSpace ℝ (Fin 2)

/-- The real space `L²(ℝ²)`. -/
abbrev L2E : Type :=
  Lp ℝ 2 (volume : Measure E2)

/-- The Euclidean convolution kernel `k_B(Y) = (2π)^{-2} ∫ e^{i Y·ξ} B(|ξ|) dξ` of the Fourier
multiplier `B(|D|)`, for a complex function `B` on `[0, ∞)`. In Mathlib's normalization it is
`𝓕⁻ (η ↦ B(2π |η|))`. -/
def eucKernel (B : ℝ → ℂ) (Y : E2) : ℂ :=
  𝓕⁻ (fun ξ : E2 ↦ B (2 * Real.pi * ‖ξ‖)) Y

/-- The Fourier multiplier `B(|D|)` with the real symbol `B(|ξ|)` applied to a real function
`U`: the convolution `(k_B * U)(X) = ∫ k_B(X - Y) U(Y) dY`. For real `B` the kernel `k_B` is
real and even (it is radial), so the real part loses nothing. -/
def eucMult (B : ℝ → ℝ) (U : E2 → ℝ) (X : E2) : ℝ :=
  ∫ Y, (eucKernel (fun p ↦ (B p : ℂ)) (X - Y)).re * U Y

/-- The Fourier transform with the paper's phase, `Û(ξ) = ∫ e^{-i X·ξ} U(X) dX = 𝓕 U (ξ/2π)`. -/
def fourierP (U : E2 → ℂ) (ξ : E2) : ℂ :=
  𝓕 U ((2 * Real.pi)⁻¹ • ξ)

/-- A real **test function on `(0, ∞)`**: smooth with compact support in `(0, ∞)`. -/
structure IsTestFn (B : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ B
  hasCompactSupport : HasCompactSupport B
  tsupport_subset : tsupport B ⊆ Ioi 0

/-- A complex test function on `(0, ∞)`. -/
structure IsTestFnC (B : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ B
  hasCompactSupport : HasCompactSupport B
  tsupport_subset : tsupport B ⊆ Ioi 0

/-! ### The radial symbol -/

/-- A real test function gives a complex test function. -/
theorem IsTestFn.ofReal {B : ℝ → ℝ} (hB : IsTestFn B) : IsTestFnC fun p ↦ (B p : ℂ) where
  smooth := Complex.ofRealCLM.contDiff.comp hB.smooth
  hasCompactSupport := hB.hasCompactSupport.comp_left Complex.ofReal_zero
  tsupport_subset := (tsupport_comp_subset Complex.ofReal_zero _).trans hB.tsupport_subset

/-- A test function on `(0, ∞)` vanishes near `0`. -/
theorem IsTestFnC.eventually_eq_zero {B : ℝ → ℂ} (hB : IsTestFnC B) :
    ∃ ε > 0, ∀ p < ε, B p = 0 := by
  rcases (tsupport B).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun p _ ↦ image_eq_zero_of_notMem_tsupport (by simp [h])⟩
  · obtain ⟨m, hm, hmin⟩ := hB.hasCompactSupport.isCompact.exists_isMinOn h continuousOn_id
    refine ⟨m, hB.tsupport_subset hm, fun p hp ↦ image_eq_zero_of_notMem_tsupport fun hp' ↦ ?_⟩
    exact absurd (hmin hp') (not_le.2 hp)

/-- The radial symbol `η ↦ B(2π |η|)` of `B(|D|)` in Mathlib's normalization. -/
def radialSymbol (B : ℝ → ℂ) (ξ : E2) : ℂ :=
  B (2 * Real.pi * ‖ξ‖)

theorem IsTestFnC.contDiff_radialSymbol {B : ℝ → ℂ} (hB : IsTestFnC B) :
    ContDiff ℝ ∞ (radialSymbol B) := by
  obtain ⟨ε, hε, hB0⟩ := hB.eventually_eq_zero
  refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    have : Metric.ball (0 : E2) (ε / (2 * Real.pi)) ∈ 𝓝 (0 : E2) := Metric.ball_mem_nhds _
      (by positivity)
    filter_upwards [this] with η hη
    refine hB0 _ ?_
    rw [mem_ball_zero_iff] at hη
    rw [lt_div_iff₀ (by positivity)] at hη
    linarith
  · exact hB.smooth.contDiffAt.comp ξ (contDiffAt_const.mul (contDiffAt_norm ℝ hξ))

theorem IsTestFnC.hasCompactSupport_radialSymbol {B : ℝ → ℂ} (hB : IsTestFnC B) :
    HasCompactSupport (radialSymbol B) := by
  obtain ⟨R, hR⟩ := hB.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) R) ?_
  intro ξ hξ
  have h1 := hR (subset_tsupport _ hξ)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
  rw [Metric.mem_closedBall, dist_zero_right]
  have h2 : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by
    have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith [norm_nonneg ξ]
  have h3 := (le_abs_self _).trans h1
  linarith

/-- The radial symbol of a test function, as a Schwartz function. -/
def radialSymbolSchwartz {B : ℝ → ℂ} (hB : IsTestFnC B) : 𝓢(E2, ℂ) :=
  hB.hasCompactSupport_radialSymbol.toSchwartzMap hB.contDiff_radialSymbol

/-- The kernel `k_B`, as a Schwartz function. -/
def eucKernelSchwartz {B : ℝ → ℂ} (hB : IsTestFnC B) : 𝓢(E2, ℂ) :=
  𝓕⁻ (radialSymbolSchwartz hB)

theorem coe_eucKernelSchwartz {B : ℝ → ℂ} (hB : IsTestFnC B) :
    ⇑(eucKernelSchwartz hB) = eucKernel B := by
  rw [eucKernelSchwartz, SchwartzMap.fourierInv_coe]
  rfl

/-! ### The real kernel -/

/-- The real part `Re k_B` of the kernel of a real symbol, the kernel used in `eucMult`. -/
def eucKernelRe (B : ℝ → ℝ) (Y : E2) : ℝ :=
  (eucKernel (fun p ↦ (B p : ℂ)) Y).re

theorem IsTestFn.integrable_eucKernelRe {B : ℝ → ℝ} (hB : IsTestFn B) :
    Integrable (eucKernelRe B) := by
  have := (eucKernelSchwartz hB.ofReal).integrable (μ := volume)
  rw [coe_eucKernelSchwartz] at this
  exact this.re

theorem IsTestFn.memLp_eucKernelRe {B : ℝ → ℝ} (hB : IsTestFn B) {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemLp (eucKernelRe B) p := by
  have := (eucKernelSchwartz hB.ofReal).memLp p hp (μ := volume)
  rw [coe_eucKernelSchwartz] at this
  exact this.re

theorem IsTestFn.continuous_eucKernelRe {B : ℝ → ℝ} (hB : IsTestFn B) :
    Continuous (eucKernelRe B) := by
  have := (eucKernelSchwartz hB.ofReal).continuous
  rw [coe_eucKernelSchwartz] at this
  exact Complex.continuous_re.comp this

/-- `eucMult B U` is the convolution `Re k_B ⋆ U`. -/
theorem eucMult_eq_convolution (B : ℝ → ℝ) (U : E2 → ℝ) :
    eucMult B U = eucKernelRe B ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] U := by
  ext X
  rw [convolution_eq_swap]
  rfl

/-- **The Euclidean multiplier of a test function maps `L²(ℝ²)` to itself**: `k_B` is a
Schwartz function. -/
theorem memLp_eucMult {B : ℝ → ℝ} (hB : IsTestFn B) (U : L2E) :
    MemLp (eucMult B U) 2 volume := by
  rw [eucMult_eq_convolution]
  exact hB.integrable_eucKernelRe.memLp_convolution _ (Lp.memLp U) (by norm_num)

end HearSurface
