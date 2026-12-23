module

public import Solution.HearSurface.Euclidean.Moments
public import Solution.HearSurface.Euclidean.Fourier
public import Solution.HearSurface.Euclidean.Propagation
public import TauCeti.Analysis.Fourier.L1Inversion
public import TauCeti.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Fourier.LpSpace

/-!
# A maximizer with positive Fourier transform (Lemma 17, item 2)

The Fourier transform here is `𝓕`, with the kernel `e^{-2πi⟨x, ξ⟩}`; then
`fourierP U ξ = 𝓕 U(ξ / 2π)`. Write `H = 𝓕 U` and `G = 𝓕(a(|D|) U)`, so that
`G(ζ) = a(2π|ζ|) H(ζ)`.

* `fourier_eucMult`: the multiplier formula `𝓕(B(|D|) F)(ζ) = B(2π|ζ|) 𝓕 F(ζ)`.
* `fourier_sq_of_ae_eq`, `fourier_sq_eucMult`: `𝓕(f²) = G * G` if `f = 𝓕⁻ G`; in particular
  `𝓕((a(|D|) U)²) = G * G`, the convolution of `G` with itself.
* `integral_cube_eq_of_ae_eq`: the Fourier representation `∫ f³ = ∫ conj((G * G)(ζ)) G(ζ) dζ`
  if `f = 𝓕⁻ G`.
* `fourier_eucMaximizer_eq`: the Fourier transform of the equation of a maximizer,
  `L H(ζ) = a(2π|ζ|) (G * G)(ζ)`.
* `exists_eucMaximizer_fourier_nonneg`: some maximizer has a real nonnegative Fourier transform.
  If `U` is a maximizer, then `V = 𝓕⁻|Û|` has `‖V‖₂ = ‖U‖₂` by Plancherel, and
  `𝓕(a(|D|) V) = |G|`; the Fourier representation gives `J₀(U) ≤ J₀(V)`.
* `fourier_pos_of_eucMaximizer`: a maximizer with a real nonnegative Fourier transform has a
  Fourier transform positive in the open annulus.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped InnerProductSpace ENNReal Convolution FourierTransform ComplexConjugate

variable {a B : ℝ → ℝ}

/-- **The multiplier formula** `𝓕(B(|D|) F)(ζ) = B(2π|ζ|) 𝓕 F(ζ)` for integrable `F`. -/
theorem fourier_eucMult (hB : IsTestFn B) {F : E2 → ℝ} (hF : Integrable F) (ζ : E2) :
    𝓕 (fun X ↦ (eucMult B F X : ℂ)) ζ = B (2 * Real.pi * ‖ζ‖) * 𝓕 (fun X ↦ (F X : ℂ)) ζ := by
  have h := fourierP_eucMult hB hF ((2 * Real.pi) • ζ)
  have h2 : (2 * Real.pi)⁻¹ • (2 * Real.pi) • ζ = ζ := by
    rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  rw [fourierP, fourierP, h2, norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos] at h
  exact h

/-- **The Fourier transform of a square**: if `f =ᵐ 𝓕⁻ G` with `G` continuous and compactly
supported and `f²` is integrable, then `𝓕(f²) = G * G`. -/
theorem fourier_sq_of_ae_eq {f : E2 → ℝ} {G : E2 → ℂ} (hGc : Continuous G)
    (hGcs : HasCompactSupport G) (hf : (fun X ↦ (f X : ℂ)) =ᵐ[volume] 𝓕⁻ G)
    (hf2 : Integrable fun X ↦ f X ^ 2) :
    𝓕 (fun X ↦ ((f X ^ 2 : ℝ) : ℂ)) = G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G := by
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport hGcs
  have hGG : Integrable (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G) :=
    hGi.integrable_convolution _ hGi
  have hsq : (fun X ↦ ((f X ^ 2 : ℝ) : ℂ)) =ᵐ[volume]
      𝓕⁻ (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G) := by
    filter_upwards [hf] with X hX
    rw [Real.fourierInv_mul_convolution_eq hGi hGi, ← hX]
    push_cast
    ring
  have hsqi : Integrable (𝓕⁻ (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G)) :=
    hf2.ofReal.congr hsq
  rw [show 𝓕 (fun X ↦ ((f X ^ 2 : ℝ) : ℂ)) =
      𝓕 (𝓕⁻ (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G)) from
    funext fun ζ ↦ Real.fourier_congr_ae hsq ζ]
  have h2 := hGG.fourier_fourierInv_ae_eq hsqi
  have hc1 : Continuous (𝓕 (𝓕⁻ (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G))) :=
    continuous_fourier_of_integrable hsqi
  have hc2 : Continuous (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G) :=
    hGcs.continuous_convolution_left _ hGc hGi.locallyIntegrable
  exact (hc1.ae_eq_iff_eq volume hc2).1 h2

/-- **The Fourier representation of the cubic** (§4.1): if `f =ᵐ 𝓕⁻ G` with `G` continuous and
compactly supported, `f ∈ L²` and `f² ∈ L¹ ∩ L²`, then
`∫ f³ = ∫ conj((G * G)(ζ)) G(ζ) dζ`. -/
theorem integral_cube_eq_of_ae_eq {f : E2 → ℝ} {G : E2 → ℂ} (hGc : Continuous G)
    (hGcs : HasCompactSupport G) (hf : (fun X ↦ (f X : ℂ)) =ᵐ[volume] 𝓕⁻ G)
    (hf₂ : MemLp f 2 volume) (hf2 : Integrable fun X ↦ f X ^ 2)
    (hf22 : MemLp (fun X ↦ f X ^ 2) 2 volume) :
    ((∫ X, f X ^ 3 : ℝ) : ℂ) =
      ∫ ζ, conj ((G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G) ζ) * G ζ := by
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport hGcs
  have hG2 : MemLp G 2 volume := hGc.memLp_of_hasCompactSupport hGcs
  have hφm : MemLp (fun X ↦ ((f X ^ 2 : ℝ) : ℂ)) 2 volume := hf22.ofReal
  have hψm : MemLp (fun X ↦ (f X : ℂ)) 2 volume := hf₂.ofReal
  set φ : Lp ℂ 2 (volume : Measure E2) := hφm.toLp _
  set ψ : Lp ℂ 2 (volume : Measure E2) := hψm.toLp _
  have h := Lp.inner_fourier_eq φ ψ
  rw [L2.inner_def, L2.inner_def] at h
  have hψ : ψ = 𝓕⁻ (hG2.toLp G) := by
    refine Lp.ext ?_
    filter_upwards [hψm.coeFn_toLp, hf, hGi.coeFn_fourierInv_toLp hG2] with X h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have hFψ : 𝓕 ψ = hG2.toLp G := by rw [hψ, FourierInvPair.fourier_fourierInv_eq]
  have hFφ := hf2.ofReal.coeFn_fourier_toLp hφm
  rw [fourier_sq_of_ae_eq hGc hGcs hf hf2] at hFφ
  calc ((∫ X, f X ^ 3 : ℝ) : ℂ) = ∫ X, ⟪φ X, ψ X⟫_ℂ := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae ?_
        filter_upwards [hφm.coeFn_toLp, hψm.coeFn_toLp] with X h₁ h₂
        rw [h₁, h₂, RCLike.inner_apply]
        simp only [Complex.conj_ofReal]
        push_cast
        ring
    _ = ∫ ζ, ⟪(𝓕 φ : Lp ℂ 2 (volume : Measure E2)) ζ, (𝓕 ψ : Lp ℂ 2 (volume : Measure E2)) ζ⟫_ℂ :=
        h.symm
    _ = _ := by
        refine integral_congr_ae ?_
        rw [hFψ]
        filter_upwards [hFφ, hG2.coeFn_toLp] with ζ h₁ h₂
        rw [h₁, h₂, RCLike.inner_apply, mul_comm]

/-- The Fourier transform `𝓕(a(|D|) F)` of an integrable `F` has compact support. -/
theorem hasCompactSupport_fourier_eucMult (ha : IsTestFn a) {F : E2 → ℝ} (hF : Integrable F) :
    HasCompactSupport (𝓕 (fun X ↦ (eucMult a F X : ℂ))) := by
  refine ha.ofReal.hasCompactSupport_radialSymbol.mono fun ζ hζ h0 ↦ hζ ?_
  simp only [radialSymbol] at h0
  rw [fourier_eucMult ha hF, h0, zero_mul]

/-- **The Fourier transform of a square**: `𝓕((a(|D|) U)²)` is the convolution of
`G = 𝓕(a(|D|) U)` with itself, for integrable `U`. -/
theorem fourier_sq_eucMult (ha : IsTestFn a) {U : L2E} (hU : Integrable (U : E2 → ℝ))
    (ζ : E2) :
    𝓕 (fun X ↦ ((eucMult a U X ^ 2 : ℝ) : ℂ)) ζ =
      ∫ η, 𝓕 (fun X ↦ (eucMult a U X : ℂ)) η * 𝓕 (fun X ↦ (eucMult a U X : ℂ)) (ζ - η) := by
  have hfi : Integrable (eucMult a U) := integrable_eucMult ha hU
  have hGc := continuous_fourier_of_integrable hfi.ofReal
  have hGcs := hasCompactSupport_fourier_eucMult ha hU
  have hGi : Integrable (𝓕 (fun X ↦ (eucMult a U X : ℂ))) := hGc.integrable_of_hasCompactSupport hGcs
  rw [fourier_sq_of_ae_eq hGc hGcs (hfi.ofReal.fourierInv_fourier_ae_eq hGi).symm
    (integrable_sq_eucMult ha U), convolution_def]
  simp

/-- **The Fourier transform of the equation** of a maximizer:
`L H(ζ) = a(2π|ζ|) (G * G)(ζ)`. -/
theorem fourier_eucMaximizer_eq (ha : IsTestFn a) {U : L2E} (hU : IsEucMaximizer a U)
    (hL : 0 < supJ0 a) (ζ : E2) :
    (supJ0 a : ℂ) * 𝓕 (fun X ↦ (U X : ℂ)) ζ = a (2 * Real.pi * ‖ζ‖) *
      ∫ η, 𝓕 (fun X ↦ (eucMult a U X : ℂ)) η * 𝓕 (fun X ↦ (eucMult a U X : ℂ)) (ζ - η) := by
  have hUi := integrable_of_isEucMaximizer ha hU hL
  set F := fun Y ↦ eucMult a U Y ^ 2
  have hF : Integrable F := integrable_sq_eucMult ha U
  have heq : (fun X ↦ (U X : ℂ)) =ᵐ[volume]
      fun X ↦ ((supJ0 a)⁻¹ : ℂ) * (eucMult a F X : ℂ) := by
    filter_upwards [eucMaximizer_equation ha hU] with X hX
    rw [← hX]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hL.ne'), one_mul]
  rw [Real.fourier_congr_ae heq]
  have h1 : 𝓕 (fun X ↦ ((supJ0 a)⁻¹ : ℂ) * (eucMult a F X : ℂ)) ζ =
      ((supJ0 a)⁻¹ : ℂ) * 𝓕 (fun X ↦ (eucMult a F X : ℂ)) ζ := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    congr 1
    ext v
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [h1, fourier_eucMult ha hF, ← fourier_sq_eucMult ha hUi, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hL.ne'), one_mul]

/-- The Fourier transform of a real function at `-ζ` is the conjugate of its value at `ζ`. -/
theorem fourier_ofReal_neg (r : E2 → ℝ) (ζ : E2) :
    𝓕 (fun X ↦ (r X : ℂ)) (-ζ) = conj (𝓕 (fun X ↦ (r X : ℂ)) ζ) := by
  rw [conj_fourier_ofReal, Real.fourierInv_eq_fourier_neg]

/-- **Lemma 17, item 2**, first step: replacing `Û` by `|Û|` gives a maximizer with a real
nonnegative Fourier transform. -/
theorem exists_eucMaximizer_fourier_nonneg (ha : IsTestFn a) (hnn : ∀ p, 0 ≤ a p)
    (hL : 0 < supJ0 a) (hex : ∃ U, IsEucMaximizer a U) :
    ∃ U, IsEucMaximizer a U ∧
      ∀ ζ, (𝓕 (fun X ↦ (U X : ℂ)) ζ).im = 0 ∧ 0 ≤ (𝓕 (fun X ↦ (U X : ℂ)) ζ).re := by
  obtain ⟨U, hU⟩ := hex
  have hUi := integrable_of_isEucMaximizer ha hU hL
  have hU2 : MemLp (U : E2 → ℝ) 2 volume := Lp.memLp U
  set H := 𝓕 (fun X ↦ (U X : ℂ)) with hHdef
  set s : E2 → ℝ := fun ζ ↦ a (2 * Real.pi * ‖ζ‖)
  have hHc : Continuous H := continuous_fourier_of_integrable hUi.ofReal
  have hHcs : HasCompactSupport H := by
    refine ha.ofReal.hasCompactSupport_radialSymbol.mono fun ζ hζ h0 ↦ hζ ?_
    simp only [radialSymbol] at h0
    have h := fourier_eucMaximizer_eq ha hU hL ζ
    rw [h0, zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hL.ne')
  -- `K = |H|` and `W = 𝓕⁻ K`
  set K : E2 → ℂ := fun ζ ↦ ((‖H ζ‖ : ℝ) : ℂ)
  have hKc : Continuous K := Complex.continuous_ofReal.comp hHc.norm
  have hKcs : HasCompactSupport K := hHcs.mono fun ζ hζ h0 ↦ hζ (by simp [K, h0])
  have hKi : Integrable K := hKc.integrable_of_hasCompactSupport hKcs
  have hK2 : MemLp K 2 volume := hKc.memLp_of_hasCompactSupport hKcs
  have hneven : ∀ ζ, ‖H (-ζ)‖ = ‖H ζ‖ := fun ζ ↦ by
    rw [hHdef, fourier_ofReal_neg, Complex.norm_conj]
  have hKeven : ∀ ζ, K (-ζ) = K ζ := fun ζ ↦ by simp only [K, hneven]
  set W := 𝓕⁻ K
  have hWF : W = 𝓕 K := fourierInv_eq_fourier_of_even hKeven
  have hWim : ∀ X, (W X).im = 0 := fun X ↦ by
    rw [hWF]
    exact fourier_ofReal_im_of_even (r := fun ζ ↦ ‖H ζ‖) hneven X
  set V₀ : E2 → ℝ := fun X ↦ (W X).re
  have hV₀ : ∀ X, (V₀ X : ℂ) = W X := fun X ↦ Complex.ext (by simp [V₀]) (by simp [hWim])
  have hW2 : MemLp W 2 volume := by rw [hWF]; exact hKi.memLp_fourier_two hK2
  have hV₀2 : MemLp V₀ 2 volume := hW2.re
  set V : L2E := hV₀2.toLp V₀
  have hVV₀ : (V : E2 → ℝ) =ᵐ[volume] V₀ := hV₀2.coeFn_toLp
  -- `‖V‖ = 1`
  have hVn : ‖V‖ = 1 := by
    rw [Lp.norm_toLp]
    have e1 : eLpNorm V₀ 2 volume = eLpNorm W 2 volume :=
      eLpNorm_congr_norm_ae hV₀2.aestronglyMeasurable hW2.aestronglyMeasurable
        (Eventually.of_forall fun X ↦ by rw [← hV₀, Complex.norm_real])
    have e2 : eLpNorm K 2 volume = eLpNorm H 2 volume :=
      eLpNorm_congr_norm_ae hK2.aestronglyMeasurable hHc.aestronglyMeasurable
        (Eventually.of_forall fun ζ ↦ by simp [K])
    have e3 : eLpNorm (fun X ↦ (U X : ℂ)) 2 volume = eLpNorm U 2 volume :=
      eLpNorm_congr_norm_ae hU2.ofReal.aestronglyMeasurable hU2.aestronglyMeasurable
        (Eventually.of_forall fun X ↦ by simp)
    rw [e1, hWF, hKi.eLpNorm_fourier_two_eq hK2, e2, hHdef,
      hUi.ofReal.eLpNorm_fourier_two_eq hU2.ofReal, e3, ← Lp.norm_def, hU.1]
  -- the Fourier transforms `G_U` and `G_V = |G_U|` of the filtered functions
  set GU := 𝓕 (fun X ↦ (eucMult a U X : ℂ))
  set g : E2 → ℝ := fun ζ ↦ ‖GU ζ‖
  have hfUi : Integrable (eucMult a U) := integrable_eucMult ha hUi
  have hGUc : Continuous GU := continuous_fourier_of_integrable hfUi.ofReal
  have hGUcs : HasCompactSupport GU := hasCompactSupport_fourier_eucMult ha hUi
  have hGUi : Integrable GU := hGUc.integrable_of_hasCompactSupport hGUcs
  have hgc : Continuous g := hGUc.norm
  have hgcs : HasCompactSupport g := hGUcs.norm
  have hg : ∀ ζ, ((g ζ : ℝ) : ℂ) = (s ζ : ℂ) * K ζ := fun ζ ↦ by
    simp only [g, GU, K, s]
    rw [fourier_eucMult ha hUi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn _)]
    push_cast
    rfl
  set GV : E2 → ℂ := fun ζ ↦ ((g ζ : ℝ) : ℂ)
  have hGVc : Continuous GV := Complex.continuous_ofReal.comp hgc
  have hGVcs : HasCompactSupport GV := hgcs.comp_left Complex.ofReal_zero
  -- `a(|D|) V = 𝓕⁻ G_V`
  have hk : Integrable (fun X ↦ (eucKernelRe a X : ℂ)) := ha.integrable_eucKernelRe.ofReal
  have hfV : ∀ X, (eucMult a V X : ℂ) = 𝓕⁻ GV X := fun X ↦ by
    rw [eucMult_congr_ae hVV₀, eucMult_eq_convolution, convolution_def, ← integral_complex_ofReal]
    have h := Real.convolution_fourierInv_eq (ContinuousLinearMap.mul ℂ ℂ) hk hKi X
    rw [convolution_def] at h
    have hkF : ∀ ζ, 𝓕 (fun X ↦ (eucKernelRe a X : ℂ)) ζ = (s ζ : ℂ) := fun ζ ↦ by
      have e : (fun X ↦ (eucKernelRe a X : ℂ)) = (eucKernelSchwartz ha.ofReal : E2 → ℂ) := by
        ext Y
        rw [coe_eucKernelSchwartz, ofReal_eucKernelRe]
      rw [e, ← SchwartzMap.fourier_coe, fourier_eucKernelSchwartz]
      simp [radialSymbolSchwartz, radialSymbol, s]
    simp only [ContinuousLinearMap.mul_apply', hkF] at h
    rw [show GV = fun ξ ↦ (s ξ : ℂ) * K ξ from funext hg, ← h]
    congr 1
    ext t
    rw [ContinuousLinearMap.mul_apply', Complex.ofReal_mul]
    congr 1
    exact hV₀ _
  have hfVae : (fun X ↦ (eucMult a V X : ℂ)) =ᵐ[volume] 𝓕⁻ GV :=
    Eventually.of_forall hfV
  have hfUae : (fun X ↦ (eucMult a U X : ℂ)) =ᵐ[volume] 𝓕⁻ GU :=
    (hfUi.ofReal.fourierInv_fourier_ae_eq hGUi).symm
  have hrepU := integral_cube_eq_of_ae_eq hGUc hGUcs hfUae (memLp_eucMult ha U)
    (integrable_sq_eucMult ha U) (memLp_sq_eucMult ha U)
  have hrepV := integral_cube_eq_of_ae_eq hGVc hGVcs hfVae (memLp_eucMult ha V)
    (integrable_sq_eucMult ha V) (memLp_sq_eucMult ha V)
  -- the real convolution `c = g * g`
  set c : E2 → ℝ := g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g
  have hcc : Continuous c := hgcs.continuous_convolution_left _ hgc
    (hgc.integrable_of_hasCompactSupport hgcs).locallyIntegrable
  have hcgi : Integrable fun ζ ↦ c ζ * g ζ :=
    (hcc.mul hgc).integrable_of_hasCompactSupport hgcs.mul_left
  have hGVGV : ∀ ζ, (GV ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] GV) ζ = (c ζ : ℂ) := fun ζ ↦ by
    simp only [convolution_def, c, GV, ContinuousLinearMap.mul_apply']
    rw [← integral_complex_ofReal]
    push_cast
    rfl
  have hJV : cubicJ0 a V = ∫ ζ, c ζ * g ζ := by
    have h := hrepV
    simp only [hGVGV, GV, Complex.conj_ofReal, ← Complex.ofReal_mul] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  have hJU : cubicJ0 a U ≤ ∫ ζ, c ζ * g ζ := by
    have h1 : cubicJ0 a U = (∫ ζ, conj ((GU ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] GU) ζ) *
        GU ζ).re := by
      rw [← hrepU, Complex.ofReal_re]
      rfl
    rw [h1]
    refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    refine integral_mono_of_nonneg (Eventually.of_forall fun ζ ↦ norm_nonneg _) hcgi
      (Eventually.of_forall fun ζ ↦ ?_)
    simp only [norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [convolution_def]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [c, convolution_def, ContinuousLinearMap.mul_apply', norm_mul, g]
  -- `V` is a maximizer
  have hVmax : IsEucMaximizer a V := by
    refine ⟨hVn, le_antisymm ?_ ?_⟩
    · simpa [hVn] using cubicJ0_le_supJ0_mul ha V
    · rw [← hU.2, hJV]
      exact hJU
  refine ⟨V, hVmax, fun ζ ↦ ?_⟩
  -- the Fourier transform of `V` is `K`
  have hVi := integrable_of_isEucMaximizer ha hVmax hL
  have hWi : Integrable W := by
    refine hVi.ofReal.congr ?_
    filter_upwards [hVV₀] with X hX
    rw [hX]
    exact hV₀ X
  have hFV : 𝓕 (fun X ↦ (V X : ℂ)) = K := by
    have e : 𝓕 (fun X ↦ (V X : ℂ)) = 𝓕 W := funext fun ζ ↦ Real.fourier_congr_ae (by
      filter_upwards [hVV₀] with X hX
      rw [hX]
      exact hV₀ X) ζ
    rw [e]
    exact ((continuous_fourier_of_integrable hWi).ae_eq_iff_eq volume hKc).1
      (hKi.fourier_fourierInv_ae_eq hWi)
  rw [hFV]
  simp [K]

/-- A continuous function with support in `[lo, hi]` is positive only in `(lo, hi)`. -/
theorem mem_Ioo_of_pos {lo hi : ℝ} (ha : Continuous a) (hsupp : Function.support a ⊆ Icc lo hi)
    {p : ℝ} (hp : 0 < a p) : p ∈ Ioo lo hi := by
  have h : Function.support a ⊆ interior (Icc lo hi) :=
    (isOpen_ne_fun ha continuous_const).subset_interior_iff.2 hsupp
  rw [interior_Icc] at h
  exact h (Function.mem_support.2 hp.ne')

/-- **Lemma 17, item 2**, second step: a maximizer with a real nonnegative Fourier transform has a
Fourier transform positive in the open annulus `lo < 2π|ζ| < hi`. -/
theorem fourier_pos_of_eucMaximizer (ha : IsTestFn a) {lo hi : ℝ} (hlo : 0 < lo)
    (hhi : hi ≤ 2 * lo) (hnn : ∀ p, 0 ≤ a p) (hsupp : Function.support a ⊆ Icc lo hi)
    (hpos : ∀ p ∈ Ioo lo hi, 0 < a p) (hL : 0 < supJ0 a) {U : L2E} (hU : IsEucMaximizer a U)
    (hH : ∀ ζ, (𝓕 (fun X ↦ (U X : ℂ)) ζ).im = 0 ∧ 0 ≤ (𝓕 (fun X ↦ (U X : ℂ)) ζ).re) :
    ∀ ζ : E2, 2 * Real.pi * ‖ζ‖ ∈ Ioo lo hi → 0 < (𝓕 (fun X ↦ (U X : ℂ)) ζ).re := by
  have hUi := integrable_of_isEucMaximizer ha hU hL
  set H := 𝓕 (fun X ↦ (U X : ℂ))
  set f := eucMult a U
  set G := 𝓕 (fun X ↦ (f X : ℂ))
  set s : E2 → ℝ := fun ζ ↦ a (2 * Real.pi * ‖ζ‖)
  set g : E2 → ℝ := fun ζ ↦ s ζ * (H ζ).re
  have hfi : Integrable f := integrable_eucMult ha hUi
  have hGg : ∀ ζ, G ζ = (g ζ : ℂ) := fun ζ ↦ by
    simp only [G, f]
    rw [fourier_eucMult ha hUi]
    apply Complex.ext <;> simp [g, s, H, (hH ζ).1]
  have hgnn : ∀ ζ, 0 ≤ g ζ := fun ζ ↦ mul_nonneg (hnn _) (hH ζ).2
  have hGc : Continuous G := continuous_fourier_of_integrable hfi.ofReal
  have hgc : Continuous g := by
    have : g = fun ζ ↦ (G ζ).re := by ext ζ; simp [hGg]
    rw [this]
    exact Complex.continuous_re.comp hGc
  have hsc : HasCompactSupport s := by
    have h := ha.ofReal.hasCompactSupport_radialSymbol
    refine h.mono fun ζ hζ ↦ ?_
    simp only [Function.mem_support, radialSymbol, ne_eq, Complex.ofReal_eq_zero] at hζ ⊢
    exact hζ
  have hgcs : HasCompactSupport g := hsc.mul_right
  set c : E2 → ℝ := fun ζ ↦ ∫ η, g η * g (ζ - η)
  have hconvc : ∀ ζ, ∫ η, G η * G (ζ - η) = (c ζ : ℂ) := fun ζ ↦ by
    simp only [hGg, c, ← Complex.ofReal_mul]
    exact integral_complex_ofReal
  -- the real part of the equation
  have heq : ∀ ζ, supJ0 a * (H ζ).re = s ζ * c ζ := fun ζ ↦ by
    have h := congrArg Complex.re (fourier_eucMaximizer_eq ha hU hL ζ)
    rw [hconvc] at h
    simpa [H, s] using h
  have hprod : ∀ ζ, Continuous (fun η ↦ g η * g (ζ - η)) ∧
      HasCompactSupport (fun η ↦ g η * g (ζ - η)) := fun ζ ↦
    ⟨hgc.mul (hgc.comp (continuous_const.sub continuous_id)), hgcs.mul_right⟩
  have hcpos : ∀ ζ η, 0 < g η → 0 < g (ζ - η) → 0 < c ζ := fun ζ η h₁ h₂ ↦
    (hprod ζ).1.integral_pos_of_hasCompactSupport_nonneg_ne_zero (hprod ζ).2
      (fun η ↦ mul_nonneg (hgnn _) (hgnn _)) (mul_pos h₁ h₂).ne'
  have hcex : ∀ ζ, 0 < c ζ → ∃ η, 0 < g η ∧ 0 < g (ζ - η) := fun ζ hc ↦ by
    by_contra hne
    push Not at hne
    have h0 : (fun η ↦ g η * g (ζ - η)) = 0 := by
      ext η
      rcases (hgnn η).lt_or_eq with h | h
      · have := hne η h
        have h' : g (ζ - η) = 0 := le_antisymm this (hgnn _)
        simp [h']
      · simp [← h]
    simp only [c, h0] at hc
    simp at hc
  have hs_pos : ∀ ζ, 0 < s ζ ↔ 2 * Real.pi * ‖ζ‖ ∈ Ioo lo hi := fun ζ ↦
    ⟨fun h ↦ mem_Ioo_of_pos ha.smooth.continuous hsupp h, fun h ↦ hpos _ h⟩
  have hgpos : ∀ ζ, 0 < g ζ ↔ 0 < s ζ ∧ 0 < (H ζ).re := fun ζ ↦ by
    constructor
    · intro h
      by_contra hne
      rw [not_and_or] at hne
      rcases hne with h' | h'
      · have : s ζ = 0 := le_antisymm (not_lt.1 h') (hnn _)
        simp [g, this] at h
      · have : (H ζ).re = 0 := le_antisymm (not_lt.1 h') (hH ζ).2
        simp [g, this] at h
    · rintro ⟨h₁, h₂⟩
      exact mul_pos h₁ h₂
  have h2π := Real.two_pi_pos
  have hmem : ∀ ζ : E2, 2 * Real.pi * ‖ζ‖ ∈ Ioo lo hi ↔
      lo / (2 * Real.pi) < ‖ζ‖ ∧ ‖ζ‖ < hi / (2 * Real.pi) := fun ζ ↦ by
    rw [div_lt_iff₀ h2π, lt_div_iff₀ h2π, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have key := pos_of_mem_annulus (r₀ := lo / (2 * Real.pi)) (r₁ := hi / (2 * Real.pi))
    (div_pos hlo h2π) (by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hhi h2π.le)
    hgc (fun ζ ↦ by simp only [g, s, norm_neg, H, fourier_ofReal_neg, Complex.conj_re])
    (by
      by_contra hne
      push Not at hne
      have hG0 : ∀ ζ, G ζ = 0 := fun ζ ↦ by
        rw [hGg, le_antisymm (hne ζ) (hgnn ζ), Complex.ofReal_zero]
      have hH0 : ∀ ζ, H ζ = 0 := fun ζ ↦ by
        have h := fourier_eucMaximizer_eq ha hU hL ζ
        have hG0' : ∀ η, 𝓕 (fun X ↦ (eucMult a U X : ℂ)) η = 0 := hG0
        simp only [hG0', integral_zero, mul_zero] at h
        exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hL.ne')
      have hU0 : (fun X ↦ (U X : ℂ)) =ᵐ[volume] 0 := by
        have h := hUi.ofReal.fourierInv_fourier_ae_eq (by
          rw [show 𝓕 (fun X ↦ (U X : ℂ)) = 0 from funext hH0]
          exact integrable_zero _ _ _)
        rw [show 𝓕 (fun X ↦ (U X : ℂ)) = 0 from funext hH0] at h
        refine h.symm.trans (Eventually.of_forall fun ζ ↦ ?_)
        simp [Real.fourierInv_eq]
      have hU0' : U = 0 := by
        refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
        filter_upwards [hU0] with X hX
        simpa using hX
      have := hU.1
      rw [hU0', norm_zero] at this
      exact zero_ne_one this)
    (fun ζ hζ ↦ by
      obtain ⟨h₁, h₂⟩ := (hgpos ζ).1 hζ
      refine ⟨(hmem ζ).1 ((hs_pos ζ).1 h₁), hcex ζ ?_⟩
      have := heq ζ
      have : 0 < s ζ * c ζ := by rw [← this]; exact mul_pos hL h₂
      exact pos_of_mul_pos_right this (hnn _))
    (fun ζ h₁ h₂ η hη₁ hη₂ ↦ by
      have hs : 0 < s ζ := (hs_pos ζ).2 ((hmem ζ).2 ⟨h₁, h₂⟩)
      refine (hgpos ζ).2 ⟨hs, ?_⟩
      have : 0 < supJ0 a * (H ζ).re := by rw [heq ζ]; exact mul_pos hs (hcpos ζ η hη₁ hη₂)
      exact pos_of_mul_pos_right this hL.le)
  intro ζ hζ
  obtain ⟨h₁, h₂⟩ := (hmem ζ).1 hζ
  exact ((hgpos ζ).1 (key ζ h₁ h₂)).2

/-- **Lemma 17, item 2**: some Euclidean maximizer has a Fourier transform `fourierP U` that is
real and nonnegative everywhere and positive in the open annulus `lo < |ξ| < hi`. -/
theorem exists_eucMaximizer_fourierP_pos (ha : IsTestFn a) {lo hi : ℝ} (hlo : 0 < lo)
    (hhi : hi ≤ 2 * lo) (hnn : ∀ p, 0 ≤ a p) (hsupp : Function.support a ⊆ Icc lo hi)
    (hpos : ∀ p ∈ Ioo lo hi, 0 < a p) (hL : 0 < supJ0 a) (hex : ∃ U, IsEucMaximizer a U) :
    ∃ U, IsEucMaximizer a U ∧
      (∀ ξ, (fourierP (fun X ↦ (U X : ℂ)) ξ).im = 0 ∧
        0 ≤ (fourierP (fun X ↦ (U X : ℂ)) ξ).re) ∧
      ∀ ξ : E2, ‖ξ‖ ∈ Ioo lo hi → 0 < (fourierP (fun X ↦ (U X : ℂ)) ξ).re := by
  obtain ⟨U, hU, hH⟩ := exists_eucMaximizer_fourier_nonneg ha hnn hL hex
  refine ⟨U, hU, fun ξ ↦ hH _, fun ξ hξ ↦ ?_⟩
  refine fourier_pos_of_eucMaximizer ha hlo hhi hnn hsupp hpos hL hU hH _ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Real.two_pi_pos, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  exact hξ

end HearSurface
