module

public import Solution.HearSurface.Euclidean.Cubic
public import Solution.HearSurface.Euclidean.Fourier

/-!
# Positivity of the Euclidean cubic (§4.3, proof of Lemma 14)

`J₀` takes a positive value if the filter `a` is not identically zero. Take `U = Re k_a`, so
that `a(|D|) U = k_{a²}` and `Û = a`. With `r(ξ) = a(2π|ξ|)²` the Fourier representation of
`J₀` gives `J₀(U) = ∫ r (r ⋆ r)` (`cubicJ0_kernel_eq`). The integrand is nonnegative, and it is
positive near three vectors of equal length with sum zero.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff InnerProductSpace ENNReal FourierTransform SchwartzMap Convolution

variable {a : ℝ → ℝ}

/-- The test vector `U = Re k_a ∈ L²(ℝ²)`. -/
def kernelVec (ha : IsTestFn a) : L2E :=
  (ha.memLp_eucKernelRe two_ne_zero).toLp (eucKernelRe a)

/-- The symbol `r(ξ) = a(2π|ξ|)²` of `a(|D|)²`. -/
def sqSymbol (a : ℝ → ℝ) (ξ : E2) : ℝ :=
  a (2 * Real.pi * ‖ξ‖) * a (2 * Real.pi * ‖ξ‖)

theorem pairing_radialSymbolSchwartz (ha : IsTestFn a) :
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (radialSymbolSchwartz ha.ofReal)
      (radialSymbolSchwartz ha.ofReal) = radialSymbolSchwartz (ha.mul ha).ofReal := by
  ext ξ
  simp [radialSymbolSchwartz, radialSymbol]

/-- `k_a ⋆ k_a = k_{a²}` as Schwartz functions. -/
theorem convolution_eucKernelSchwartz (ha : IsTestFn a) :
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (eucKernelSchwartz ha.ofReal)
      (eucKernelSchwartz ha.ofReal) = eucKernelSchwartz (ha.mul ha).ofReal := by
  have h := SchwartzMap.fourier_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (eucKernelSchwartz ha.ofReal) (eucKernelSchwartz ha.ofReal)
  rw [fourier_eucKernelSchwartz ha.ofReal, pairing_radialSymbolSchwartz ha] at h
  conv_rhs => rw [eucKernelSchwartz, ← h]
  simp

/-- `a(|D|) (Re k_a) = Re k_{a²}`. -/
theorem eucMult_kernelVec (ha : IsTestFn a) :
    eucMult a (kernelVec ha) = eucKernelRe (fun p ↦ a p * a p) := by
  ext X
  rw [kernelVec, eucMult_congr_ae (ha.memLp_eucKernelRe two_ne_zero).coeFn_toLp]
  apply Complex.ofReal_injective
  rw [ofReal_eucKernelRe, eucMult, ← integral_complex_ofReal]
  have h1 := SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ)
    (eucKernelSchwartz ha.ofReal) (eucKernelSchwartz ha.ofReal) X
  rw [convolution_eq_swap, convolution_eucKernelSchwartz ha, coe_eucKernelSchwartz] at h1
  rw [h1]
  congr 1
  ext Y
  simp [coe_eucKernelSchwartz, ← ofReal_eucKernelRe]

theorem sqSymbol_eq (ha : IsTestFn a) (ξ : E2) :
    (sqSymbol a ξ : ℂ) = radialSymbolSchwartz (ha.mul ha).ofReal ξ := by
  simp [sqSymbol, radialSymbolSchwartz, radialSymbol]

theorem sqSymbol_neg (ξ : E2) : sqSymbol a (-ξ) = sqSymbol a ξ := by
  simp [sqSymbol]

/-- The convolution of two complex Schwartz functions with real values is real. -/
theorem convolution_ofReal_apply {r : E2 → ℝ} (G : 𝓢(E2, ℂ)) (hG : ∀ ξ, G ξ = r ξ) (ξ : E2) :
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) G G ξ =
      ((r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] r) ξ : ℂ) := by
  rw [SchwartzMap.convolution_apply, convolution_def, convolution_def, ← integral_complex_ofReal]
  congr 1
  ext t
  simp [hG]

/-- **The Fourier representation of `J₀` at `U = Re k_a`**: `J₀(U) = ∫ r (r ⋆ r)` with
`r(ξ) = a(2π|ξ|)²`. -/
theorem cubicJ0_kernelVec (ha : IsTestFn a) :
    cubicJ0 a (kernelVec ha) =
      ∫ ξ, sqSymbol a ξ * (sqSymbol a ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] sqSymbol a) ξ := by
  have hb := ha.mul ha
  set G := radialSymbolSchwartz hb.ofReal
  set F := eucKernelSchwartz hb.ofReal
  have hG : ∀ ξ, G ξ = (sqSymbol a ξ : ℂ) := fun ξ ↦ (sqSymbol_eq ha ξ).symm
  -- `F = 𝓕 G`, since `G` is even
  have hFG : F = 𝓕 G := by
    ext x
    rw [show F = 𝓕⁻ G from rfl, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
    exact congrFun (fourierInv_eq_fourier_of_even (g := ⇑G)
      fun ξ ↦ (radialSymbol_neg (fun p ↦ ((a p * a p : ℝ) : ℂ)) ξ :)) x
  -- `F² = 𝓕 (G ⋆ G)`
  have hF2 : SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) F F =
      𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) G G) := by
    rw [SchwartzMap.fourier_convolution, hFG]
  apply Complex.ofReal_injective
  rw [cubicJ0, eucMult_kernelVec, ← integral_complex_ofReal, ← integral_complex_ofReal]
  calc ∫ X, ((eucKernelRe (fun p ↦ a p * a p) X ^ 3 : ℝ) : ℂ)
      = ∫ X, F X * SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) F F X := by
        have hFX : ∀ X, F X = (eucKernelRe (fun p ↦ a p * a p) X : ℂ) := fun X ↦ by
          rw [ofReal_eucKernelRe, coe_eucKernelSchwartz]
        congr 1
        ext X
        simp only [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply', hFX]
        push_cast
        ring
    _ = ∫ ξ, 𝓕 F ξ * SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) G G ξ := by
        rw [hF2, SchwartzMap.integral_fourier_mul_eq]
    _ = _ := by
        congr 1
        ext ξ
        rw [show 𝓕 F = G by simp [F, eucKernelSchwartz, G], convolution_ofReal_apply G hG, hG]
        push_cast
        ring

theorem continuous_sqSymbol (ha : IsTestFn a) : Continuous (sqSymbol a) := by
  have h := ha.smooth.continuous
  unfold sqSymbol
  fun_prop

theorem hasCompactSupport_sqSymbol (ha : IsTestFn a) : HasCompactSupport (sqSymbol a) := by
  have h := (ha.mul ha).ofReal.hasCompactSupport_radialSymbol
  have e : sqSymbol a = Complex.re ∘ radialSymbol (fun p ↦ ((a p * a p : ℝ) : ℂ)) := by
    ext ξ
    simp [sqSymbol, radialSymbol]
  rw [e]
  exact h.comp_left Complex.zero_re

theorem norm_vec2 (x y : ℝ) : ‖(!₂[x, y] : E2)‖ = √(x ^ 2 + y ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- **`J₀` takes a positive value** for a filter that is not identically zero (proof of
Lemma 14, item 1). -/
theorem exists_cubicJ0_pos {a : ℝ → ℝ} (ha : IsTestFn a) (_hnn : ∀ p, 0 ≤ a p)
    (hne : ∃ p, 0 < a p) : ∃ U, 0 < cubicJ0 a U := by
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₀pos : 0 < p₀ := ha.tsupport_subset (subset_tsupport _ hp₀.ne')
  set ρ := p₀ / (2 * Real.pi)
  have hρ : 0 < ρ := by positivity
  have hr : ∀ ξ : E2, ‖ξ‖ = ρ → 0 < sqSymbol a ξ := fun ξ hξ ↦ by
    have : 2 * Real.pi * ‖ξ‖ = p₀ := by rw [hξ]; simp only [ρ]; field_simp
    simp only [sqSymbol, this]
    positivity
  set r := sqSymbol a
  have hrc := continuous_sqSymbol ha
  have hrs := hasCompactSupport_sqSymbol ha
  have hr0 : 0 ≤ r := fun ξ ↦ mul_self_nonneg _
  set ξ₀ : E2 := !₂[ρ, 0]
  set η₀ : E2 := !₂[ρ / 2, ρ * √3 / 2]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hξ₀ : ‖ξ₀‖ = ρ := by
    rw [norm_vec2]
    simp [Real.sqrt_sq hρ.le]
  have hη₀ : ‖η₀‖ = ρ := by
    rw [norm_vec2, show (ρ / 2) ^ 2 + (ρ * √3 / 2) ^ 2 = ρ ^ 2 by nlinarith, Real.sqrt_sq hρ.le]
  have hξη : ‖ξ₀ - η₀‖ = ρ := by
    have : ξ₀ - η₀ = !₂[ρ / 2, -(ρ * √3 / 2)] := by
      ext i; fin_cases i <;> simp [ξ₀, η₀]; ring
    rw [this, norm_vec2, show (ρ / 2) ^ 2 + (-(ρ * √3 / 2)) ^ 2 = ρ ^ 2 by nlinarith,
      Real.sqrt_sq hρ.le]
  -- `r ⋆ r` is continuous, nonnegative, compactly supported and positive at `ξ₀`
  set c := r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] r
  have hcc : Continuous c := hrs.continuous_convolution_left _ hrc hrc.locallyIntegrable
  have hcs : HasCompactSupport c := hrs.convolution _ hrs
  have hc0 : 0 ≤ c := fun ξ ↦ by
    simp only [c, convolution_def, ContinuousLinearMap.mul_apply']
    exact integral_nonneg fun t ↦ mul_nonneg (hr0 _) (hr0 _)
  have hcξ : 0 < c ξ₀ := by
    simp only [c, convolution_def, ContinuousLinearMap.mul_apply']
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := η₀) (by fun_prop)
      (hrs.mul_right) (fun t ↦ mul_nonneg (hr0 _) (hr0 _)) ?_
    exact (mul_pos (hr _ hη₀) (hr _ hξη)).ne'
  refine ⟨kernelVec ha, ?_⟩
  rw [cubicJ0_kernelVec ha]
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := ξ₀) (hrc.mul hcc)
    hrs.mul_right (fun ξ ↦ mul_nonneg (hr0 _) (hc0 _)) (mul_pos (hr _ hξ₀) hcξ).ne'

end HearSurface
