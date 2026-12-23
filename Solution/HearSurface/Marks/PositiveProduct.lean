module

public import Solution.HearSurface.Concentration
public import Solution.HearSurface.Euclidean.PositiveProfile

/-!
# Positivity of the product of a filtered profile and a square (proof of Lemma 20)

* `integral_mul_sq_eq_of_fourier`: the Fourier representation `∫ f u² = ∫ g (k * k)` for
  integrable `f`, `u` with the real, continuous, compactly supported Fourier transforms `g`, `k`.
* `integral_mul_sq_pos_of_fourier`: the integral is positive if `g, k ≥ 0` and
  `g(ζ) k(η) k(ζ - η) > 0` for some `ζ, η`.
* `integrable_of_fourier_ne_zero`: a function with a nonzero value of its Fourier integral is
  integrable.
* `exists_isosceles`: a planar isosceles triangle with given side lengths.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped InnerProductSpace ENNReal Convolution FourierTransform ComplexConjugate

/-- A function with a nonzero value of its Fourier integral is integrable. -/
theorem integrable_of_fourier_ne_zero {U : E2 → ℝ} {ζ : E2}
    (h : 𝓕 (fun X ↦ (U X : ℂ)) ζ ≠ 0) : Integrable U := by
  rw [Real.fourier_eq] at h
  have h1 : Integrable fun X ↦ Real.fourierChar (-⟪X, ζ⟫_ℝ) • (U X : ℂ) := by
    by_contra hn
    exact h (integral_undef hn)
  have h2 := (Real.fourierIntegral_convergent_iff (f := fun X ↦ (U X : ℂ)) (μ := volume) ζ).1 h1
  simpa using h2.re

/-- **The Fourier representation of `∫ f u²`**. -/
theorem integral_mul_sq_eq_of_fourier {f u g k : E2 → ℝ} (hf : Integrable f) (hu : Integrable u)
    (hg : ∀ ζ, 𝓕 (fun X ↦ (f X : ℂ)) ζ = g ζ) (hk : ∀ ζ, 𝓕 (fun X ↦ (u X : ℂ)) ζ = k ζ)
    (hkcs : HasCompactSupport k) :
    ∫ X, f X * u X ^ 2 = ∫ ζ, g ζ * ∫ η, k η * k (ζ - η) := by
  set K : E2 → ℂ := 𝓕 (fun X ↦ (u X : ℂ))
  have hKk : K = fun ζ ↦ (k ζ : ℂ) := funext hk
  have hKc : Continuous K := continuous_fourier_of_integrable hu.ofReal
  have hKcs : HasCompactSupport K := by
    rw [hKk]; exact hkcs.comp_left Complex.ofReal_zero
  have hKi : Integrable K := hKc.integrable_of_hasCompactSupport hKcs
  have hKK : Integrable (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) :=
    hKi.integrable_convolution _ hKi
  have hsq : (fun X ↦ ((u X ^ 2 : ℝ) : ℂ)) =ᵐ[volume]
      𝓕 (fun ζ ↦ (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) (-ζ)) := by
    filter_upwards [hu.ofReal.fourierInv_fourier_ae_eq hKi] with X hX
    rw [← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_mul_convolution_eq hKi hKi]
    change _ = 𝓕⁻ (𝓕 (fun X ↦ (u X : ℂ))) X * 𝓕⁻ (𝓕 (fun X ↦ (u X : ℂ))) X
    rw [hX]
    push_cast
    ring
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (L := innerₗ E2) (f := fun X ↦ (f X : ℂ))
    (g := fun ζ ↦ (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) (-ζ)) Real.continuous_fourierChar
    (by exact continuous_inner) hf.ofReal hKK.comp_neg
  have hgn : ∀ ζ, g (-ζ) = g ζ := fun ζ ↦ by
    have h := fourier_ofReal_neg f ζ
    rw [hg, hg, Complex.conj_ofReal] at h
    exact_mod_cast h
  have hconv : ∀ ζ, (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) ζ =
      ((∫ η, k η * k (ζ - η) : ℝ) : ℂ) := fun ζ ↦ by
    rw [convolution_def, ← integral_complex_ofReal]
    simp [hKk]
  have h : ((∫ X, f X * u X ^ 2 : ℝ) : ℂ) = ((∫ ζ, g ζ * ∫ η, k η * k (ζ - η) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    calc ∫ X, ((f X * u X ^ 2 : ℝ) : ℂ)
        = ∫ X, (f X : ℂ) • 𝓕 (fun ζ ↦ (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) (-ζ)) X := by
          refine integral_congr_ae ?_
          filter_upwards [hsq] with X hX
          rw [← hX]; simp
      _ = ∫ ζ, 𝓕 (fun X ↦ (f X : ℂ)) ζ • (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) (-ζ) := by
          rw [show (innerₗ E2).flip = innerₗ E2 from by ext x y; simp] at hflip
          exact hflip.symm
      _ = ∫ ζ, 𝓕 (fun X ↦ (f X : ℂ)) (-ζ) • (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K) ζ := by
          rw [← integral_neg_eq_self]; simp
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
          simp only [hg, hgn, hconv, smul_eq_mul]
          push_cast; rfl
  exact_mod_cast h

/-- **Positivity of `∫ f u²`** for nonnegative Fourier transforms. -/
theorem integral_mul_sq_pos_of_fourier {f u g k : E2 → ℝ} (hf : Integrable f)
    (hu : Integrable u)
    (hg : ∀ ζ, 𝓕 (fun X ↦ (f X : ℂ)) ζ = g ζ) (hk : ∀ ζ, 𝓕 (fun X ↦ (u X : ℂ)) ζ = k ζ)
    (hgcs : HasCompactSupport g) (hkcs : HasCompactSupport k) (hg0 : ∀ ζ, 0 ≤ g ζ)
    (hk0 : ∀ ζ, 0 ≤ k ζ) {ζ₀ η₀ : E2} (h1 : 0 < g ζ₀) (h2 : 0 < k η₀) (h3 : 0 < k (ζ₀ - η₀)) :
    0 < ∫ X, f X * u X ^ 2 := by
  rw [integral_mul_sq_eq_of_fourier hf hu hg hk hkcs]
  have hgc : Continuous g := by
    have : g = fun ζ ↦ (𝓕 (fun X ↦ (f X : ℂ)) ζ).re := by ext ζ; simp [hg]
    rw [this]
    exact Complex.continuous_re.comp (continuous_fourier_of_integrable hf.ofReal)
  have hkc : Continuous k := by
    have : k = fun ζ ↦ (𝓕 (fun X ↦ (u X : ℂ)) ζ).re := by ext ζ; simp [hk]
    rw [this]
    exact Complex.continuous_re.comp (continuous_fourier_of_integrable hu.ofReal)
  have hcc : Continuous fun ζ ↦ ∫ η, k η * k (ζ - η) :=
    hkcs.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hkc
      (hkc.integrable_of_hasCompactSupport hkcs).locallyIntegrable
  have hcnn : ∀ ζ, 0 ≤ ∫ η, k η * k (ζ - η) := fun ζ ↦
    integral_nonneg fun η ↦ mul_nonneg (hk0 _) (hk0 _)
  have hcpos : 0 < ∫ η, k η * k (ζ₀ - η) :=
    (hkc.mul (hkc.comp (continuous_const.sub continuous_id))).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hkcs.mul_right (fun η ↦ mul_nonneg (hk0 _) (hk0 _)) (x := η₀) (mul_pos h2 h3).ne'
  exact (hgc.mul hcc).integral_pos_of_hasCompactSupport_nonneg_ne_zero hgcs.mul_right
    (fun ζ ↦ mul_nonneg (hg0 _) (hcnn _)) (x := ζ₀) (mul_pos h1 hcpos).ne'

/-- A planar isosceles triangle with base `p` and sides `q`, `0 ≤ p ≤ 2 q`. -/
theorem exists_isosceles {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p ≤ 2 * q) :
    ∃ ζ η : E2, ‖ζ‖ = p ∧ ‖η‖ = q ∧ ‖ζ - η‖ = q := by
  have h0 : 0 ≤ q ^ 2 - (p / 2) ^ 2 := by nlinarith
  refine ⟨!₂[p, 0], !₂[p / 2, √(q ^ 2 - (p / 2) ^ 2)], ?_, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq hp]
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) hq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.sq_sqrt h0]
    ring
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) hq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_sub, neg_sq, Real.sq_sqrt h0]
    ring

/-- The Fourier transform of `a(|D|) U` for a profile `U` with a real nonnegative Fourier
transform that is positive in the open annulus of `a`. -/
theorem fourier_eucMult_profile {lo hi : ℝ} {a : ℝ → ℝ} (ha : IsBump lo hi a) (hlo : 0 < lo)
    (hlh : lo < hi) {U : L2E}
    (hU : ∀ ξ, (fourierP (fun X ↦ (U X : ℂ)) ξ).im = 0 ∧
      0 ≤ (fourierP (fun X ↦ (U X : ℂ)) ξ).re)
    (hUpos : ∀ ξ : E2, ‖ξ‖ ∈ Ioo lo hi → 0 < (fourierP (fun X ↦ (U X : ℂ)) ξ).re) :
    Integrable (eucMult a U) ∧ ∃ g : E2 → ℝ,
      (∀ ζ, 𝓕 (fun X ↦ (eucMult a U X : ℂ)) ζ = g ζ) ∧ HasCompactSupport g ∧ (∀ ζ, 0 ≤ g ζ) ∧
      ∀ ζ, 2 * Real.pi * ‖ζ‖ ∈ Ioo lo hi → 0 < g ζ := by
  have h2π := Real.two_pi_pos
  have ht := ha.isTestFn hlo
  have hUi : Integrable (U : E2 → ℝ) := by
    obtain ⟨ζ, -, hζ, -, -⟩ := exists_isosceles (p := (lo + hi) / 2) (q := (lo + hi) / 2)
      (by linarith) (by linarith) (by linarith)
    have h := hUpos ζ (by rw [hζ]; constructor <;> linarith)
    refine integrable_of_fourier_ne_zero (ζ := (2 * Real.pi)⁻¹ • ζ) fun h0 ↦ ?_
    rw [fourierP, h0] at h
    simp at h
  have hP : ∀ ζ : E2, 𝓕 (fun X ↦ (U X : ℂ)) ζ =
      fourierP (fun X ↦ (U X : ℂ)) ((2 * Real.pi) • ζ) := fun ζ ↦ by
    rw [fourierP, smul_smul, inv_mul_cancel₀ h2π.ne', one_smul]
  have hn : ∀ ζ : E2, ‖(2 * Real.pi) • ζ‖ = 2 * Real.pi * ‖ζ‖ := fun ζ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2π]
  refine ⟨integrable_eucMult ht hUi,
    fun ζ ↦ a (2 * Real.pi * ‖ζ‖) * (𝓕 (fun X ↦ (U X : ℂ)) ζ).re, fun ζ ↦ ?_, ?_, fun ζ ↦ ?_,
    fun ζ hζ ↦ ?_⟩
  · rw [fourier_eucMult ht hUi]
    have := (hU ((2 * Real.pi) • ζ)).1
    rw [← hP] at this
    apply Complex.ext <;> simp [this]
  · refine HasCompactSupport.mul_right ?_
    refine ht.ofReal.hasCompactSupport_radialSymbol.mono fun ζ hζ ↦ ?_
    simpa [Function.mem_support, radialSymbol] using hζ
  · beta_reduce; rw [hP]; exact mul_nonneg (ha.nonneg _) (hU _).2
  · beta_reduce; rw [hP]; exact mul_pos (ha.pos _ hζ) (hUpos _ (by rwa [hn]))

/-- **The positivity of Lemma 20**: `∫ (a₁(|D|) U₁) ((a₂(|D|) U₂) ∘ R)² > 0`, proof of
`integral_eucMult_mul_sq_comp_pos`. -/
theorem integral_eucMult_mul_sq_comp_pos_aux {lo₁ hi₁ lo₂ hi₂ : ℝ} {a₁ a₂ : ℝ → ℝ}
    (ha₁ : IsBump lo₁ hi₁ a₁) (ha₂ : IsBump lo₂ hi₂ a₂) (hlo₁ : (0.995 : ℝ) < lo₁)
    (hhi₁ : hi₁ < 1.005) (hlh₁ : lo₁ < hi₁) (hlo₂ : (0.995 : ℝ) < lo₂)
    (hlh₂ : lo₂ < hi₂) {U₁ U₂ : L2E}
    (hU₁ : ∀ ξ, (fourierP (fun X ↦ (U₁ X : ℂ)) ξ).im = 0 ∧
      0 ≤ (fourierP (fun X ↦ (U₁ X : ℂ)) ξ).re)
    (hU₁pos : ∀ ξ : E2, ‖ξ‖ ∈ Ioo lo₁ hi₁ → 0 < (fourierP (fun X ↦ (U₁ X : ℂ)) ξ).re)
    (hU₂ : ∀ ξ, (fourierP (fun X ↦ (U₂ X : ℂ)) ξ).im = 0 ∧
      0 ≤ (fourierP (fun X ↦ (U₂ X : ℂ)) ξ).re)
    (hU₂pos : ∀ ξ : E2, ‖ξ‖ ∈ Ioo lo₂ hi₂ → 0 < (fourierP (fun X ↦ (U₂ X : ℂ)) ξ).re)
    (R : E2 ≃ₗᵢ[ℝ] E2) :
    0 < ∫ X, eucMult a₁ U₁ X * eucMult a₂ U₂ (R X) * eucMult a₂ U₂ (R X) := by
  have h2π := Real.two_pi_pos
  obtain ⟨hf, g, hg, hgcs, hg0, hgpos⟩ :=
    fourier_eucMult_profile ha₁ (by linarith) hlh₁ hU₁ hU₁pos
  obtain ⟨hu, k, hk, hkcs, hk0, hkpos⟩ :=
    fourier_eucMult_profile ha₂ (by linarith) hlh₂ hU₂ hU₂pos
  obtain ⟨ζ, η, h1, h2, h3⟩ := exists_isosceles (p := (lo₁ + hi₁) / 2 / (2 * Real.pi))
    (q := (lo₂ + hi₂) / 2 / (2 * Real.pi)) (div_nonneg (by linarith) h2π.le)
    (div_nonneg (by linarith) h2π.le) (by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) h2π.le)
  have hc : ∀ t : ℝ, 2 * Real.pi * (t / (2 * Real.pi)) = t := fun t ↦ by field_simp
  have h := integral_mul_sq_pos_of_fourier (f := eucMult a₁ U₁)
    (u := fun X ↦ eucMult a₂ U₂ (R X)) (g := g) (k := fun ζ ↦ k (R ζ)) hf
    (R.measurePreserving.integrable_comp_of_integrable hu) hg
    (fun ζ ↦ by
      rw [← hk, ← Real.fourier_comp_linearIsometry]
      rfl) hgcs
    (hkcs.comp_homeomorph R.toHomeomorph) hg0 (fun ζ ↦ hk0 _) (ζ₀ := ζ) (η₀ := η)
    (hgpos _ (by rw [h1, hc]; constructor <;> linarith))
    (hkpos _ (by rw [R.norm_map, h2, hc]; constructor <;> linarith))
    (hkpos _ (by rw [R.norm_map, h3, hc]; constructor <;> linarith))
  convert h using 3 with X
  ring

end HearSurface
