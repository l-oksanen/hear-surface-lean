module

public import Solution.HearSurface.Kernels.WaveError

/-!
# The coefficients of the remainder of the propagator

The coefficient `r_k(t)` of the remainder of the expansion (18) for `Ξ(λ) e^{-itλ/h}` on the eigenfunction
`e_k` satisfies `|r_k(t)| ≤ |r_k(0)| + (|t|/h) sup |⟨A_s, e_k⟩|`, where `A_s` is the error `waveError` of the
approximate propagator (`norm_eigCoeff_remainder_propFn_le`). This is Duhamel's formula for the
Schrödinger equation (Step 4 of the proof of Lemma 23).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### The Gaussian as a function of the complex time -/

/-- The derivative of the heat integral (19) in `z` is `v / z` times its derivative in `v`. -/
theorem hasDerivAt_heatGauss_time {z : ℂ} (hz : z ≠ 0) (j : ℕ) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasDerivAt (fun z ↦ heatGauss z v j t) (v / z * heatGaussD z j v t) z := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : HasDerivAt (fun z : ℂ ↦ (z * v) ^ j) (j * (z * v) ^ j / z) z := by
    have h := ((hasDerivAt_id z).mul_const (v : ℂ)).pow j
    refine h.congr_deriv ?_
    rcases j with _ | j
    · simp
    · simp only [id, Nat.add_sub_cancel]
      rw [pow_succ]
      field_simp
  have h2 := (h1.mul (hasDerivAt_inv hz)).mul (hasDerivAt_heatGauss_zero hz hv t)
  have h3 : (fun z ↦ heatGauss z v j t) =ᶠ[𝓝 z] fun z ↦
      (z * v) ^ j * z⁻¹ * (z * heatGauss z v 0 t) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    have hw' : w ≠ 0 := hw
    simp only [heatGauss, pow_zero, one_mul]
    field_simp
  refine (h2.congr_of_eventuallyEq h3).congr_deriv ?_
  rw [heatGaussD_eq hz j hv]
  simp only [heatGauss, pow_zero, one_mul, Pi.mul_apply]
  field_simp
  ring

theorem hasDerivAt_zL (ξ : ℝ) : HasDerivAt zL (-Complex.I) ξ := by
  have := ((hasDerivAt_id ξ).ofReal_comp.const_mul Complex.I).const_sub (1 / 2 : ℂ)
  simp only [Complex.ofReal_one, mul_one] at this
  exact this

/-- The heat integral (19) is a smooth function of `ξ` and `t`, for `z = 1/2 - iξ`. -/
theorem contDiff_heatGauss_zL {v : ℝ} (hv : 0 < v) (j : ℕ) (c : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ heatGauss (zL (p.1 + c)) v j p.2 := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ zL (p.1 + c) := by
    unfold zL
    exact contDiff_const.sub (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_fst.add contDiff_const)))
  have h1 : ∀ p : ℝ × ℝ, 4 * (Real.pi : ℂ) * zL (p.1 + c) * (v : ℂ) ≠ 0 := fun p ↦ by
    have := zL_ne_zero (p.1 + c); have := hv.ne'; have := Real.pi_ne_zero
    simp_all
  have h2 : ∀ p : ℝ × ℝ, 4 * zL (p.1 + c) * (v : ℂ) ≠ 0 := fun p ↦ by
    have := zL_ne_zero (p.1 + c); have := hv.ne'
    simp_all
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ (p.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  unfold heatGauss
  exact (((h0.mul contDiff_const).pow j).mul
    (((contDiff_const.mul h0).mul contDiff_const).inv h1)).mul
    ((h3.neg.mul (((contDiff_const.mul h0).mul contDiff_const).inv h2)).cexp)

/-! ### The coefficients of the approximate heat kernel along the line `Re z = 1/2` -/

/-- **The equation of the coefficients in `ξ`.** -/
theorem hasDerivAt_eigCoeff_approx_zL (g : Metric X) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (J : ℕ)
    (y : X) (k : ℕ) {v : ℝ} (hv : 0 < v) (η : ℝ) :
    HasDerivAt (fun ξ ↦ eigCoeff g (fun x ↦ approxKernel g 1 (heatFn (zL ξ) v) ψ J x y) k)
      (-Complex.I * (v * (zL η)⁻¹ * eigCoeff g (fun x ↦ heatError g (zL η) ψ J v x y) k -
        v * eigenvalue g k * eigCoeff g (fun x ↦ approxKernel g 1 (heatFn (zL η) v) ψ J x y) k)) η := by
  have he : Continuous fun x ↦ (eigenfunction g k x : ℂ) :=
    Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn k).contMDiff.continuous
  have hz := zL_ne_zero η
  have h1 : ∀ j, HasDerivAt (fun ξ ↦ ∫ x, (cutTransport g ψ j y x * eigenfunction g k x) *
      heatGauss (zL ξ) v j (distSq g y x) ∂(vol g))
      (-Complex.I * (v / zL η) * ∫ x, (cutTransport g ψ j y x * eigenfunction g k x) *
        heatGaussD (zL η) j v (distSq g y x) ∂(vol g)) η := fun j ↦ by
    have hG := (contDiff_heatGauss_zL hv j (η - 1)).of_le (n := ∞) (m := 1) (by simp)
    have h2 := hasDerivAt_integral_mul_param (μ := vol g) hG.contDiffOn
      ((continuous_cutTransport g hψ j y).mul he) (continuous_distSq g y) one_pos
    have h3 : HasDerivAt (fun ξ : ℝ ↦ ξ - (η - 1)) 1 η := (hasDerivAt_id η).sub_const _
    have h4 := HasDerivAt.scomp (h := fun ξ : ℝ ↦ ξ - (η - 1)) η
      (by rw [show η - (η - 1) = 1 by ring]; exact h2) h3
    simp only [one_smul, Function.comp_def, sub_add_cancel] at h4
    refine h4.congr_deriv ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have h5 := hasDerivAt_param_of_contDiffOn (G := fun p : ℝ × ℝ ↦ heatGauss (zL (p.1 + (η - 1))) v j p.2)
      hG.contDiffOn one_pos (distSq g y x)
    have h6 : HasDerivAt (fun s : ℝ ↦ zL (s + (η - 1))) (-Complex.I) 1 :=
      (hasDerivAt_zL (1 + (η - 1))).comp_add_const 1 (η - 1)
    have h7 := HasDerivAt.comp (1 : ℝ) (h := fun s : ℝ ↦ zL (s + (η - 1)))
      (h₂ := fun z ↦ heatGauss z v j (distSq g y x))
      (by rw [show 1 + (η - 1) = η by ring]; exact hasDerivAt_heatGauss_time hz j hv _) h6
    have h8 := h5.unique h7
    change _ * _ = _ * (_ * _)
    rw [h8]
    simp only [Pi.mul_apply]
    ring
  have h2 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range (J + 1)) ↦ h1 j
  have h3 : (fun ξ ↦ eigCoeff g (fun x ↦ approxKernel g 1 (heatFn (zL ξ) v) ψ J x y) k) = fun ξ ↦
      ∑ j ∈ Finset.range (J + 1), ∫ x, (cutTransport g ψ j y x * eigenfunction g k x) *
        heatGauss (zL ξ) v j (distSq g y x) ∂(vol g) :=
    funext fun ξ ↦ eigCoeff_approxKernel_heatFn_eq g (zL_re_pos ξ) hψ J y k hv
  rw [h3]
  refine h2.congr_deriv ?_
  rw [eigCoeff_heatError_eq g (zL_re_pos η) hψ J y k hv, ← Finset.mul_sum]
  field_simp
  ring

/-! ### Superpositions and coefficients -/

/-- **The coefficients of a superposition.** -/
theorem eigCoeff_superposition (g : Metric X) (k : ℕ) {w : ℝ → ℂ} (hc : Continuous w) {N : ℕ}
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ N * ‖w ξ‖) {Φ : ℝ → X → ℂ}
    (hΦ : Continuous fun p : ℝ × WithMetric g ↦ Φ p.1 p.2.ofWithMetric) {C : ℝ}
    (hb : ∀ ξ (x : WithMetric g), ‖Φ ξ x.ofWithMetric‖ ≤ C * (1 + ‖zL ξ‖) ^ N) :
    eigCoeff g (fun x ↦ ∫ ξ, w ξ * Φ ξ x) k = ∫ ξ, w ξ * eigCoeff g (Φ ξ) k := by
  have he : Continuous fun x ↦ (eigenfunction g k x : ℂ) :=
    Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn k).contMDiff.continuous
  have hei : Integrable (fun x ↦ ‖(eigenfunction g k x : ℂ)‖) (vol g) :=
    (integrable_vol_of_continuous g he).norm
  unfold eigCoeff
  simp only [← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [mul_assoc])
  · refine ((hei.mul_prod hint).const_mul C).mono' (Continuous.aestronglyMeasurable ?_)
      (Eventually.of_forall fun p ↦ ?_)
    · exact ((hc.comp continuous_snd).mul (hΦ.comp continuous_swap)).mul (he.comp continuous_fst)
    · simp only [Function.uncurry]
      rw [norm_mul, norm_mul]
      calc _ ≤ ‖w p.2‖ * (C * (1 + ‖zL p.2‖) ^ N) * ‖(eigenfunction g k p.1 : ℂ)‖ := by
            gcongr; exact hb _ _
        _ = _ := by ring

/-- The coefficients of a family with a bound that is polynomial in `ξ`. -/
theorem norm_eigCoeff_le_of_sup (g : Metric X) (k : ℕ) {F : X → ℂ} {S : ℝ}
    (hb : ∀ x, ‖F x‖ ≤ S) :
    ‖eigCoeff g F k‖ ≤ S * ∫ x, |eigenfunction g k x| ∂(vol g) := by
  have he : Continuous fun x ↦ eigenfunction g k x :=
    ((eigenbasis g).eigenfn k).contMDiff.continuous
  rw [eigCoeff, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((continuous_const.mul he.abs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

/-- The approximate heat kernel on the line `Re z = 1/2`: continuity and growth. -/
theorem approx_zL_growth (g : Metric X) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X)
    {v : ℝ} (hv : 0 < v) :
    (Continuous fun p : ℝ × WithMetric g ↦
      approxKernel g 1 (heatFn (zL p.1) v) ψ J p.2.ofWithMetric y) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ (x : WithMetric g), ‖approxKernel g 1 (heatFn (zL ξ) v) ψ J x.ofWithMetric y‖ ≤
      C * (1 + ‖zL ξ‖) ^ J := by
  have hK : ∀ j, Continuous fun p : ℝ × WithMetric g ↦ heatGauss (zL p.1) v j (distSq g y p.2) :=
    fun j ↦ by
      have h1 := (contDiff_heatGauss_zL hv j 0).continuous.comp
        (continuous_fst.prodMk ((continuous_distSq g y).comp continuous_snd) :
          Continuous fun p : ℝ × WithMetric g ↦ (p.1, distSq g y p.2))
      simpa only [Function.comp_def, add_zero] using h1
  have hA : ∀ j, ∃ A, ∀ x, ‖cutTransport g ψ j y x‖ ≤ A := fun j ↦ by
    obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_cutTransport g hψ j y).continuousOn
    exact ⟨A, fun x ↦ hA x (mem_univ x)⟩
  choose A hA using hA
  have hA0 : ∀ j, 0 ≤ A j := fun j ↦ (norm_nonneg _).trans (hA j (toW g y))
  constructor
  · simp only [approxKernel_heatFn_eq_sum g (zL_re_pos _) hv]
    exact continuous_finsetSum _ fun j _ ↦
      ((continuous_cutTransport g hψ j y).comp continuous_snd).mul (hK j)
  · refine ⟨∑ j ∈ Finset.range (J + 1), A j * (v ^ j * v⁻¹),
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA0 j) (by positivity), fun ξ x ↦ ?_⟩
    rw [approxKernel_heatFn_eq_sum g (zL_re_pos ξ) hv, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [norm_mul]
    have h1 := norm_heatGauss_le_pow (half_le_norm_zL ξ) (zL_re_pos ξ) hv j
      (sq_nonneg _ : 0 ≤ distSq g y x)
    have h2 : (1 + ‖zL ξ‖) ^ j ≤ (1 + ‖zL ξ‖) ^ J :=
      pow_le_pow_right₀ (by linarith [norm_nonneg (zL ξ)]) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    have h3 := hA j x
    have h4 := hA0 j
    calc _ ≤ A j * ((1 + ‖zL ξ‖) ^ J * (v ^ j * v⁻¹)) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring

/-- The error in the heat equation on the line `Re z = 1/2`: continuity and growth. -/
theorem heatError_zL_growth (g : Metric X) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X)
    {v : ℝ} (hv : 0 < v) :
    (Continuous fun p : ℝ × WithMetric g ↦
      (v : ℂ) * (zL p.1)⁻¹ * heatError g (zL p.1) ψ J v p.2.ofWithMetric y) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ (x : WithMetric g),
      ‖(v : ℂ) * (zL ξ)⁻¹ * heatError g (zL ξ) ψ J v x.ofWithMetric y‖ ≤ C * (1 + ‖zL ξ‖) ^ J := by
  have hK : ∀ j, Continuous fun p : ℝ × WithMetric g ↦ heatGauss (zL p.1) v j (distSq g y p.2) :=
    fun j ↦ by
      have h1 := (contDiff_heatGauss_zL hv j 0).continuous.comp
        (continuous_fst.prodMk ((continuous_distSq g y).comp continuous_snd) :
          Continuous fun p : ℝ × WithMetric g ↦ (p.1, distSq g y p.2))
      simpa only [Function.comp_def, add_zero] using h1
  have hL : ∀ {f : WithMetric g → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f →
      Continuous fun x ↦ negLapAt g f x := fun {f} hf ↦ by
    have := (contMDiff_laplaceBeltrami (I := 𝓡 2) (M := WithMetric g) (n := 0) (m := ∞)
      (k := ∞) (by simp) (by simp) (hf.of_le (by simp))).continuous
    simpa [negLapAt] using this.neg
  have ha : ∀ j, Continuous fun x ↦ negLapAt g (cutTransportR g ψ j y) x := fun j ↦
    hL (contMDiff_cutTransportR g hψ j y)
  have hb : ∀ j, Continuous (heatErrorCoeff g ψ j y) := fun j ↦
    (continuous_const.mul (contMDiff_cutTransportR g hψ j y).continuous).add
      ((((continuous_distSq g y).mul (ha j)).sub
        (hL (contMDiff_cutTransportR_mul_distSq g hψ j y))).div_const 4)
  have hA : ∀ j, ∃ A, ∀ x, ‖negLapAt g (cutTransportR g ψ j y) x‖ ≤ A := fun j ↦ by
    obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn (ha j).continuousOn
    exact ⟨A, fun x ↦ hA x (mem_univ x)⟩
  have hB : ∀ j, ∃ B, ∀ x, ‖heatErrorCoeff g ψ j y x‖ ≤ B := fun j ↦ by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hb j).continuousOn
    exact ⟨B, fun x ↦ hB x (mem_univ x)⟩
  choose A hA using hA
  choose B hB using hB
  have hA0 : ∀ j, 0 ≤ A j := fun j ↦ (norm_nonneg _).trans (hA j (toW g y))
  have hB0 : ∀ j, 0 ≤ B j := fun j ↦ (norm_nonneg _).trans (hB j (toW g y))
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have e : ∀ ξ (x : WithMetric g), (v : ℂ) * (zL ξ)⁻¹ * heatError g (zL ξ) ψ J v x.ofWithMetric y =
      ∑ j ∈ Finset.range (J + 1), heatGauss (zL ξ) v j (distSq g y x) *
        (v * negLapAt g (cutTransportR g ψ j y) x + (zL ξ)⁻¹ * heatErrorCoeff g ψ j y x) :=
    fun ξ x ↦ by
      rw [heatError_eq_sum g (zL_re_pos ξ) hψ J y hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := zL_ne_zero ξ
      field_simp
  have hzi : Continuous fun ξ ↦ (zL ξ)⁻¹ := continuous_zL.inv₀ zL_ne_zero
  constructor
  · simp only [e]
    exact continuous_finsetSum _ fun j _ ↦ (hK j).mul
      ((continuous_const.mul (Complex.continuous_ofReal.comp ((ha j).comp continuous_snd))).add
        ((hzi.comp continuous_fst).mul (Complex.continuous_ofReal.comp ((hb j).comp continuous_snd))))
  · refine ⟨∑ j ∈ Finset.range (J + 1), (v ^ j * v⁻¹) * (v * A j + 2 * B j),
      Finset.sum_nonneg fun j _ ↦ by have := hA0 j; have := hB0 j; positivity, fun ξ x ↦ ?_⟩
    rw [e, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have h1 := norm_heatGauss_le_pow (half_le_norm_zL ξ) (zL_re_pos ξ) hv j
      (sq_nonneg _ : 0 ≤ distSq g y x)
    have h2 : (1 + ‖zL ξ‖) ^ j ≤ (1 + ‖zL ξ‖) ^ J :=
      pow_le_pow_right₀ (by linarith [norm_nonneg (zL ξ)]) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    have h3 : ‖(zL ξ)⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      exact (inv_anti₀ (by norm_num) (half_le_norm_zL ξ)).trans (by norm_num)
    have h4 : ‖(v : ℂ) * negLapAt g (cutTransportR g ψ j y) x +
        (zL ξ)⁻¹ * heatErrorCoeff g ψ j y x‖ ≤ v * A j + 2 * B j := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hv.le]
      have := hA j x
      have := hB j x
      gcongr
    have h5 := hA0 j
    have h6 := hB0 j
    rw [norm_mul]
    calc _ ≤ ((1 + ‖zL ξ‖) ^ J * (v ^ j * v⁻¹)) * (v * A j + 2 * B j) := by
          gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring

/-! ### The equation in time -/

/-- **The coefficients of the approximate propagator** satisfy the Schrödinger equation up to the
coefficients of `waveError`. -/
theorem hasDerivAt_integral_eigCoeff (g : Metric X) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (J : ℕ)
    (y : X) (k : ℕ) {v : ℝ} (hv : 0 < v) {w : ℝ → ℂ} (hc : Continuous w)
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ J * ‖w ξ‖) (τ : ℝ) :
    HasDerivAt (fun τ ↦ ∫ ξ, w (ξ + τ) *
        eigCoeff g (fun x ↦ approxKernel g 1 (heatFn (zL ξ) v) ψ J x y) k)
      (Complex.I * eigCoeff g (fun x ↦ waveError g ψ J v (fun ξ ↦ w (ξ + τ)) x y) k -
        Complex.I * v * eigenvalue g k * ∫ ξ, w (ξ + τ) *
          eigCoeff g (fun x ↦ approxKernel g 1 (heatFn (zL ξ) v) ψ J x y) k) τ := by
  set I₀ := ∫ x, |eigenfunction g k x| ∂(vol g) with hI₀
  have hI0 : 0 ≤ I₀ := integral_nonneg fun x ↦ abs_nonneg _
  obtain ⟨-, C₁, hC₁0, hC₁⟩ := approx_zL_growth g hψ J y hv
  obtain ⟨hEc, C₂, hC₂0, hC₂⟩ := heatError_zL_growth g hψ J y hv
  set c : ℝ → ℂ := fun ξ ↦ eigCoeff g (fun x ↦ approxKernel g 1 (heatFn (zL ξ) v) ψ J x y) k with hcdef
  set e : ℝ → ℂ := fun ξ ↦ eigCoeff g (fun x ↦ v * (zL ξ)⁻¹ * heatError g (zL ξ) ψ J v x y) k with hedef
  have hee : ∀ ξ, e ξ = v * (zL ξ)⁻¹ * eigCoeff g (fun x ↦ heatError g (zL ξ) ψ J v x y) k := fun ξ ↦ by
    simp only [hedef, eigCoeff]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [mul_assoc])
  have hcd : ∀ η, HasDerivAt c (-Complex.I * (e η - v * eigenvalue g k * c η)) η := fun η ↦ by
    rw [hee]
    exact hasDerivAt_eigCoeff_approx_zL g hψ J y k hv η
  have hcb : ∀ ξ, ‖c ξ‖ ≤ C₁ * I₀ * (1 + ‖zL ξ‖) ^ J := fun ξ ↦
    (norm_eigCoeff_le_of_sup g k (F := fun x ↦ approxKernel g 1 (heatFn (zL ξ) v) ψ J x y)
      fun x ↦ hC₁ ξ (toW g x)).trans (le_of_eq (by ring))
  have heb : ∀ ξ, ‖e ξ‖ ≤ C₂ * I₀ * (1 + ‖zL ξ‖) ^ J := fun ξ ↦
    (norm_eigCoeff_le_of_sup g k (F := fun x ↦ v * (zL ξ)⁻¹ * heatError g (zL ξ) ψ J v x y)
      fun x ↦ hC₂ ξ (toW g x)).trans (le_of_eq (by ring))
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun η ↦ (hcd η).continuousAt
  have hec : Continuous e := by
    have he : Continuous fun x ↦ (eigenfunction g k x : ℂ) :=
      Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn k).contMDiff.continuous
    exact continuous_parametric_integral_of_continuous (μ := vol g)
      (f := fun ξ x ↦ (v * (zL ξ)⁻¹ * heatError g (zL ξ) ψ J v x.ofWithMetric y) *
        (eigenfunction g k x : ℂ)) (hEc.mul (he.comp continuous_snd)) isCompact_univ |>.congr
        fun ξ ↦ by simp only [Measure.restrict_univ]; rfl
  have hl := eigenvalue_nonneg g k
  set D : ℝ → ℂ := fun ξ ↦ e ξ - v * eigenvalue g k * c ξ with hD
  have hDb : ∀ ξ, ‖D ξ‖ ≤ (C₂ * I₀ + v * eigenvalue g k * (C₁ * I₀)) * (1 + ‖zL ξ‖) ^ J := fun ξ ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hv.le,
      Real.norm_of_nonneg hl, add_mul]
    refine add_le_add (heb ξ) ?_
    rw [mul_assoc (v * eigenvalue g k)]
    exact mul_le_mul_of_nonneg_left (hcb ξ) (by positivity)
  have hDc : Continuous D := hec.sub (continuous_const.mul hcc)
  set K : ℝ := C₂ * I₀ + v * eigenvalue g k * (C₁ * I₀) with hK
  have hK0 : 0 ≤ K := by positivity
  -- the translation of the variable
  have hshift : ∀ (F : ℝ → ℂ) (s : ℝ), ∫ ξ, w (ξ + s) * F ξ = ∫ ξ, w ξ * F (ξ - s) := fun F s ↦ by
    have h := integral_add_right_eq_self (μ := volume) (fun ξ ↦ w ξ * F (ξ - s)) s
    simpa only [add_sub_cancel_right] using h
  have hbd : ∀ s ∈ Metric.ball τ 1, ∀ ξ, (1 + ‖zL (ξ - s)‖) ^ J ≤
      (2 + |τ|) ^ J * (1 + ‖zL ξ‖) ^ J := fun s hs ξ ↦ by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ((one_add_norm_zL_sub_le ξ s).trans ?_) J
    have h1 : |s - τ| < 1 := by simpa [Real.dist_eq] using hs
    have h2 := abs_add_le τ (s - τ)
    rw [add_sub_cancel] at h2
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s ξ ↦ w ξ * c (ξ - s)) (F' := fun s ξ ↦ w ξ * (Complex.I * D (ξ - s)))
    (bound := fun ξ ↦ K * (2 + |τ|) ^ J * ((1 + ‖zL ξ‖) ^ J * ‖w ξ‖))
    (Metric.ball_mem_nhds τ one_pos)
    (Eventually.of_forall fun s ↦ (hc.mul (hcc.comp (by fun_prop))).aestronglyMeasurable)
    ((hint.const_mul (C₁ * I₀ * (2 + |τ|) ^ J)).mono' (hc.mul (hcc.comp (by fun_prop))).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [norm_mul]
        have h1 := (hcb (ξ - τ)).trans (mul_le_mul_of_nonneg_left
          (hbd τ (Metric.mem_ball_self one_pos) ξ) (by positivity))
        calc _ ≤ ‖w ξ‖ * (C₁ * I₀ * ((2 + |τ|) ^ J * (1 + ‖zL ξ‖) ^ J)) := by gcongr
          _ = _ := by ring))
    (hc.mul (continuous_const.mul (hDc.comp (by fun_prop)))).aestronglyMeasurable
    (Eventually.of_forall fun ξ s hs ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      have h1 := (hDb (ξ - s)).trans (mul_le_mul_of_nonneg_left (hbd s hs ξ) hK0)
      calc _ ≤ ‖w ξ‖ * (K * ((2 + |τ|) ^ J * (1 + ‖zL ξ‖) ^ J)) := by gcongr
        _ = _ := by ring)
    (hint.const_mul _) (Eventually.of_forall fun ξ s _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ ξ - s) (-1) s := (hasDerivAt_id s).const_sub ξ
      have h2 := HasDerivAt.scomp (h := fun s : ℝ ↦ ξ - s) s (hcd (ξ - s)) h1
      refine (h2.const_mul (w ξ)).congr_deriv ?_
      simp only [hD, neg_smul, one_smul]
      ring)).2
  simp only [← hshift] at main
  refine main.congr_deriv ?_
  have i1 : Integrable fun ξ ↦ w ξ * c (ξ - τ) := by
    refine (hint.const_mul (C₁ * I₀ * (2 + |τ|) ^ J)).mono' (hc.mul (hcc.comp (by fun_prop))).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [norm_mul]
        have h1 := (hcb (ξ - τ)).trans (mul_le_mul_of_nonneg_left
          (hbd τ (Metric.mem_ball_self one_pos) ξ) (by positivity))
        calc _ ≤ ‖w ξ‖ * (C₁ * I₀ * ((2 + |τ|) ^ J * (1 + ‖zL ξ‖) ^ J)) := by gcongr
          _ = _ := by ring)
  have i2 : Integrable fun ξ ↦ w ξ * e (ξ - τ) := by
    refine (hint.const_mul (C₂ * I₀ * (2 + |τ|) ^ J)).mono' (hc.mul (hec.comp (by fun_prop))).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [norm_mul]
        have h1 := (heb (ξ - τ)).trans (mul_le_mul_of_nonneg_left
          (hbd τ (Metric.mem_ball_self one_pos) ξ) (by positivity))
        calc _ ≤ ‖w ξ‖ * (C₂ * I₀ * ((2 + |τ|) ^ J * (1 + ‖zL ξ‖) ^ J)) := by gcongr
          _ = _ := by ring)
  have hF := eigCoeff_superposition g k (hc.comp (continuous_id.add continuous_const))
    (integrable_translate hc hint τ)
    (Φ := fun ξ x ↦ v * (zL ξ)⁻¹ * heatError g (zL ξ) ψ J v x y) hEc hC₂
  have hF' : eigCoeff g (fun x ↦ waveError g ψ J v (fun ξ ↦ w (ξ + τ)) x y) k =
      ∫ ξ, w (ξ + τ) * e ξ := hF
  change _ = _ - _ * ∫ ξ, w (ξ + τ) * c ξ
  rw [hF', hshift, hshift, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (i2.const_mul _) (i1.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [hD]
  ring

/-- **The approximate kernel of a superposition**, in terms of the approximate heat kernel at the time
`h²`. -/
theorem IsLaplaceWeight.approxKernel_eq_integral {f w : ℝ → ℂ} (hw : IsLaplaceWeight f w) {J : ℕ}
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ J * ‖w ξ‖) (g : Metric X) {h : ℝ} (hh : 0 < h)
    (ψ : ℝ → ℝ) (x y : X) : approxKernel g h f ψ J x y =
      ∫ ξ, w ξ * approxKernel g 1 (heatFn (zL ξ) (h ^ 2)) ψ J x y := by
  have hv : 0 < h ^ 2 := pow_pos hh 2
  have hi : ∀ j ∈ Finset.range (J + 1), Integrable fun ξ ↦
      w ξ * heatGauss (zL ξ) (h ^ 2) j (gdist g x y ^ 2) := fun j hj ↦
    integrable_heatGauss_zL hw.1 (integrable_pow_of_le hw.1
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hint) hv (sq_nonneg _)
  have e : ∀ ξ, w ξ * approxKernel g 1 (heatFn (zL ξ) (h ^ 2)) ψ J x y =
      ∑ j ∈ Finset.range (J + 1), cutTransport g ψ j y (toW g x) *
        (w ξ * heatGauss (zL ξ) (h ^ 2) j (gdist g x y ^ 2)) := fun ξ ↦ by
    have h1 := approxKernel_heatFn_eq_sum g (zL_re_pos ξ) hv ψ J y (toW g x)
    change approxKernel g 1 (heatFn (zL ξ) (h ^ 2)) ψ J x y = _ at h1
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  simp only [e]
  rw [integral_finsetSum _ fun j hj ↦ (hi j hj).const_mul _, approxKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, ← hw.euclidKr_eq_integral (integrable_pow_of_le hw.1
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hint) hh, ← mul_assoc]
  congr 1
  simp only [cutTransport]
  push_cast
  rfl

/-- The approximate kernel of a test function is continuous in the first variable. -/
theorem continuous_approxKernel_test (g : Metric X) {R : ℝ} {f : ℝ → ℂ} (hf : IsTestFnBelow R f)
    {h : ℝ} (hh : 0 < h) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) :
    Continuous fun x : WithMetric g ↦ approxKernel g h f ψ J x.ofWithMetric y := by
  obtain ⟨C, -, hC⟩ := exists_smooth_euclidKr R J
  obtain ⟨G, hG, hGe, -⟩ := hC f hf h hh
  refine (continuous_approxKernel (J := J) le_rfl hψ fun j _ ↦ ?_).comp
    (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
  rw [show euclidKr h f j = fun r ↦ G j (r ^ 2) from funext (hGe j)]
  exact (hG j).continuous.comp (continuous_id.pow 2)

/-- The kernel of a test function is continuous in the first variable. -/
theorem continuous_kerP_test (g : Metric X) {R : ℝ} {f : ℝ → ℂ} (hf : IsTestFnBelow R f)
    {h : ℝ} (hh : 0 < h ∧ h ≤ 1) (y : X) :
    Continuous fun x : WithMetric g ↦ kerP g h f x.ofWithMetric y := by
  simp only [kerP, toW, WithMetric.toWithMetric_ofWithMetric]
  exact (continuous_kernel g (hf.fastDecay_scale hh)).comp (continuous_id.prodMk continuous_const)

/-- **The coefficients of the remainder of a superposition.** -/
theorem eigCoeff_remainder_eq (g : Metric X) {R : ℝ} {f w : ℝ → ℂ} (hf : IsTestFnBelow R f)
    (hw : IsLaplaceWeight f w) {J : ℕ} (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ J * ‖w ξ‖) {h : ℝ}
    (hh : 0 < h ∧ h ≤ 1) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (y : X) (k : ℕ) :
    eigCoeff g (fun x ↦ remainderKernel g h f ψ J x y) k =
      f (h ^ 2 * eigenvalue g k) * eigenfunction g k (toW g y) - ∫ ξ, w ξ *
        eigCoeff g (fun x ↦ approxKernel g 1 (heatFn (zL ξ) (h ^ 2)) ψ J x y) k := by
  have he : Continuous fun x ↦ (eigenfunction g k x : ℂ) :=
    Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn k).contMDiff.continuous
  have h1 : eigCoeff g (fun x ↦ remainderKernel g h f ψ J x y) k =
      eigCoeff g (fun x ↦ kerP g h f x y) k - eigCoeff g (fun x ↦ approxKernel g h f ψ J x y) k := by
    simp only [eigCoeff, remainderKernel, sub_mul]
    exact integral_sub (integrable_vol_of_continuous g ((continuous_kerP_test g hf hh y).mul he))
      (integrable_vol_of_continuous g ((continuous_approxKernel_test g hf hh.1 hψ J y).mul he))
  have h2 : eigCoeff g (fun x ↦ kerP g h f x y) k =
      f (h ^ 2 * eigenvalue g k) * eigenfunction g k (toW g y) :=
    eigCoeff_kernel g (hf.fastDecay_scale hh) (toW g y) k
  obtain ⟨hc, C, -, hC⟩ := approx_zL_growth g hψ J y (pow_pos hh.1 2)
  rw [h1, h2]
  congr 1
  simp only [hw.approxKernel_eq_integral hint g hh.1 ψ _ y]
  exact eigCoeff_superposition g k hw.1 hint
    (Φ := fun ξ x ↦ approxKernel g 1 (heatFn (zL ξ) (h ^ 2)) ψ J x y) hc hC

theorem propFn_zero (Ξ : ℝ → ℂ) (h : ℝ) : propFn Ξ h 0 = Ξ := by
  funext x; simp [propFn]

/-- **Duhamel's bound of the coefficients of the remainder of the propagator** (Step 4 of the proof of
Lemma 23). -/
theorem norm_eigCoeff_remainder_propFn_le (g : Metric X) {R : ℝ} {Ξ w : ℝ → ℂ}
    (hΞ : IsTestFnBelow R Ξ) (hw : IsLaplaceWeight Ξ w) {J : ℕ}
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ J * ‖w ξ‖) {h : ℝ} (hh : 0 < h ∧ h ≤ 1) {ψ : ℝ → ℝ}
    (hψ : IsCutoff (injRad g) ψ) (y : X) (k : ℕ) {T S : ℝ}
    (hS : ∀ s, |s| ≤ T → ∀ x, ‖waveError g ψ J (h ^ 2) (fun ξ ↦ w (ξ + s / h)) x y‖ ≤ S) {t : ℝ}
    (ht : |t| ≤ T) :
    ‖eigCoeff g (fun x ↦ remainderKernel g h (propFn Ξ h t) ψ J x y) k‖ ≤
      ‖eigCoeff g (fun x ↦ remainderKernel g h Ξ ψ J x y) k‖ +
        S * (∫ x, |eigenfunction g k x| ∂(vol g)) * (T * h⁻¹) := by
  have hh0 := hh.1
  have hv : 0 < h ^ 2 := pow_pos hh0 2
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  set lam := eigenvalue g k with hlam
  set I₀ := ∫ x, |eigenfunction g k x| ∂(vol g) with hI₀
  have hI0 : 0 ≤ I₀ := integral_nonneg fun x ↦ abs_nonneg _
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS t ht y)
  set c : ℝ → ℂ := fun τ ↦ ∫ ξ, w (ξ + τ) *
    eigCoeff g (fun x ↦ approxKernel g 1 (heatFn (zL ξ) (h ^ 2)) ψ J x y) k with hc
  set α : ℝ → ℂ := fun τ ↦ eigCoeff g (fun x ↦ waveError g ψ J (h ^ 2) (fun ξ ↦ w (ξ + τ)) x y) k
    with hα
  set E : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * (h ^ 2 : ℝ) * lam * τ) with hE
  have hr : ∀ s, E (s / h) * eigCoeff g (fun x ↦ remainderKernel g h (propFn Ξ h s) ψ J x y) k =
      Ξ (h ^ 2 * lam) * eigenfunction g k (toW g y) - E (s / h) * c (s / h) := fun s ↦ by
    rw [eigCoeff_remainder_eq g (hΞ.propFn h s) (hw.propFn h s) (integrable_translate hw.1 hint _) hh
      hψ y k, mul_sub]
    congr 1
    rw [propFn, ← mul_assoc, mul_left_comm (E _), ← Complex.exp_add]
    have : Complex.I * ((h ^ 2 : ℝ) : ℂ) * lam * ((s / h : ℝ) : ℂ) +
        -(Complex.I * s * ((h ^ 2 * eigenvalue g k : ℝ) : ℂ) / h) = 0 := by
      push_cast; field_simp; ring
    rw [this, Complex.exp_zero, mul_one]
  have hEn : ∀ τ, ‖E τ‖ = 1 := fun τ ↦ by
    simp only [hE]
    rw [show Complex.I * ((h ^ 2 : ℝ) : ℂ) * lam * τ = ((h ^ 2 * lam * τ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hEd : ∀ τ, HasDerivAt E (Complex.I * (h ^ 2 : ℝ) * lam * E τ) τ := fun τ ↦ by
    have h1 := ((hasDerivAt_id τ).ofReal_comp).const_mul (Complex.I * ((h ^ 2 : ℝ) : ℂ) * lam)
    simp only [Complex.ofReal_one, mul_one] at h1
    exact h1.cexp.congr_deriv (mul_comm _ _)
  have hcd : ∀ τ, HasDerivAt (fun τ ↦ E τ * c τ) (E τ * (Complex.I * α τ)) τ := fun τ ↦ by
    refine ((hEd τ).mul (hasDerivAt_integral_eigCoeff g hψ J y k hv hw.1 hint τ)).congr_deriv ?_
    simp only [hα]
    ring
  have hmem : ∀ s, |s| ≤ T → s / h ∈ Icc (-(T * h⁻¹)) (T * h⁻¹) := fun s hs ↦ by
    have h1 := abs_le.1 hs
    have h2 : 0 ≤ h⁻¹ := by positivity
    rw [div_eq_mul_inv]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right h1.1 h2], mul_le_mul_of_nonneg_right h1.2 h2⟩
  have hb : ∀ τ ∈ Icc (-(T * h⁻¹)) (T * h⁻¹), ‖E τ * (Complex.I * α τ)‖ ≤ S * I₀ := fun τ hτ ↦ by
    rw [norm_mul, norm_mul, hEn, Complex.norm_I, one_mul, one_mul]
    have h1 : |τ * h| ≤ T := by
      rw [abs_mul, abs_of_pos hh0, ← le_div_iff₀ hh0, div_eq_mul_inv]
      exact abs_le.2 hτ
    refine norm_eigCoeff_le_of_sup g k fun x ↦ ?_
    have h2 := hS (τ * h) h1 x
    rwa [mul_div_cancel_right₀ _ hh0.ne'] at h2
  have h3 := (convex_Icc (-(T * h⁻¹)) (T * h⁻¹)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ _ ↦ (hcd τ).hasDerivWithinAt) hb (hmem 0 (by simpa using hT)) (hmem t ht)
  have e0 := hr 0
  have et := hr t
  rw [propFn_zero] at e0
  have hE0 : E (0 / h) = 1 := by simp [hE]
  have key : E (t / h) * eigCoeff g (fun x ↦ remainderKernel g h (propFn Ξ h t) ψ J x y) k =
      eigCoeff g (fun x ↦ remainderKernel g h Ξ ψ J x y) k -
        (E (t / h) * c (t / h) - E (0 / h) * c (0 / h)) := by
    rw [et]
    rw [hE0, one_mul] at e0
    rw [e0, hE0]; ring
  have h4 : ‖t / h - 0 / h‖ ≤ T * h⁻¹ := by
    rw [zero_div, sub_zero]; exact abs_le.2 (hmem t ht)
  calc _ = ‖E (t / h) * eigCoeff g (fun x ↦ remainderKernel g h (propFn Ξ h t) ψ J x y) k‖ := by
        rw [norm_mul, hEn, one_mul]
    _ ≤ _ := by
        rw [key]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl (h3.trans ?_))
        exact mul_le_mul_of_nonneg_left h4 (mul_nonneg hS0 hI0)

end HearSurface
