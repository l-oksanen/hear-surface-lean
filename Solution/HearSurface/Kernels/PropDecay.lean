module

public import Solution.HearSurface.Kernels.CrudeTest

/-!
# Decay of the Euclidean propagator away from the origin

For `f_t(λ) = Ξ(λ) e^{-itλ/h}` the Euclidean integral `K_0^{f_t}(Z)` is `O(h^M)` for every `M`, if `|Z|`
is bounded below and `|t|` is small (`exists_decay_euclidKr_propFn`). Indeed the phase
`Z·ξ - t|ξ|²` has no critical point on the support of `Ξ(|ξ|²)`. The integration by parts is the identity
`|Z|² K_0^F = -4 h² K_0^{(λ F')'}` (`euclidKr_zero_laplace`): applied to `F = Ξ₁ e^{-itλ/h}` it expresses
`(|Z|² - 4 t² λ) Ξ₁` as `h` times another multiplier.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff InnerProductSpace

/-! ### The identity for the square of the distance -/

/-- The support of an extension of a function that vanishes on `[R, ∞)`. -/
theorem tsupport_subset_of_halfLine {G H : ℝ → ℂ} {R : ℝ} (hGR : ∀ x, R ≤ x → G x = 0)
    (hHR : ∀ R : ℝ, (∀ x, R ≤ x → G x = 0) → ∀ x, max R 0 ≤ |x| → H x = 0) :
    tsupport H ⊆ Icc (-max R 0) (max R 0) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra hni
  refine hx (hHR R hGR x ?_)
  rw [mem_Icc, not_and_or, not_le, not_le] at hni
  rcases hni with h | h
  · rw [abs_of_neg (by linarith [le_max_right R 0])]; linarith
  · rw [abs_of_pos (by linarith [le_max_right R 0])]; linarith

/-- The derivative of the weight: `w_H' = -i w_{uH}`. -/
theorem hasDerivAt_laplaceWeight {H : ℝ → ℂ} (hH : Continuous H) {a b : ℝ}
    (hsupp : tsupport H ⊆ Icc a b) (t : ℝ) :
    HasDerivAt (laplaceWeight H) (-Complex.I * laplaceWeight (fun u ↦ (u : ℂ) * H u) t) t := by
  have hHc : HasCompactSupport H := isCompact_Icc.of_isClosed_subset (isClosed_tsupport H) hsupp
  have hE : ∀ s, Continuous (lwExp s) := fun s ↦ continuous_lwExp.comp (Continuous.prodMk_right s)
  have hK : Continuous fun u : ℝ ↦ (u : ℂ) * H u := Complex.continuous_ofReal.mul hH
  have hi : ∀ {G : ℝ → ℂ}, Continuous G → HasCompactSupport G → ∀ s,
      Integrable fun u ↦ lwExp s u * G u := fun hG hc s ↦
    ((hE s).mul hG).integrable_of_hasCompactSupport hc.mul_left
  have hKc : HasCompactSupport fun u : ℝ ↦ (u : ℂ) * H u := hHc.mul_left
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := univ) (x₀ := t)
    (F := fun s u ↦ lwExp s u * H u) (F' := fun s u ↦ lwExp s u * (-(Complex.I * u) * H u))
    (bound := fun u ↦ ‖lwExp 0 u * ((u : ℂ) * H u)‖) univ_mem
    (Eventually.of_forall fun s ↦ ((hE s).mul hH).aestronglyMeasurable) (hi hH hHc t)
    (((hE t).mul (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun u s _ ↦ le_of_eq (by
      simp only [norm_mul, norm_lwExp, norm_neg, Complex.norm_I, one_mul]))
    (hi hK hKc 0).norm (Eventually.of_forall fun u s _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(Complex.I * s * u)) (-(Complex.I * u)) s := by
        have := (((hasDerivAt_id s).ofReal_comp).const_mul Complex.I).mul_const (u : ℂ) |>.neg
        simp only [Complex.ofReal_one, mul_one] at this
        exact this
      refine ((h1.cexp.mul_const _).mul_const (H u)).congr_deriv ?_
      rw [lwExp]; ring)).2
  have h2 := h.const_mul (2 * Real.pi : ℂ)⁻¹
  refine h2.congr_deriv ?_
  have h3 : ∫ u, lwExp t u * (-(Complex.I * u) * H u) =
      -Complex.I * ∫ u, lwExp t u * ((u : ℂ) * H u) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    change lwExp t u * (-(Complex.I * u) * H u) = -Complex.I * (lwExp t u * ((u : ℂ) * H u))
    ring
  rw [laplaceWeight_eq, h3]
  ring

/-- The derivative of the Gaussian of index `0` in the complex time. -/
theorem hasDerivAt_heatGauss_zero {z : ℂ} (hz : z ≠ 0) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasDerivAt (fun z ↦ z * heatGauss z v 0 t) ((t / (4 * v) : ℂ) * z⁻¹ * heatGauss z v 0 t) z := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : HasDerivAt (fun z : ℂ ↦ -(t : ℂ) / (4 * z * v)) (t / (4 * v) * (z ^ 2)⁻¹) z := by
    have h := (((hasDerivAt_id z).const_mul (4 : ℂ)).mul_const (v : ℂ)).inv
      (mul_ne_zero (mul_ne_zero (by norm_num) hz) hv')
    refine (h.const_mul (-(t : ℂ))).congr_deriv ?_
    simp only [id]
    field_simp
  have h2 := h1.cexp.const_mul ((4 * Real.pi * v : ℂ)⁻¹)
  have h3 : (fun z ↦ z * heatGauss z v 0 t) =ᶠ[𝓝 z] fun z ↦
      (4 * Real.pi * v : ℂ)⁻¹ * Complex.exp (-(t : ℂ) / (4 * z * v)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    have hw' : w ≠ 0 := hw
    rw [heatGauss, pow_zero, one_mul]
    field_simp
  refine (h2.congr_of_eventuallyEq h3).congr_deriv ?_
  rw [heatGauss, pow_zero, one_mul]
  field_simp

/-- **The identity for the square of the distance**: `|Z|² K_0^F = -4 h² K_0^{(λ F')'}`, for a
test function `F`. -/
theorem euclidKr_zero_laplace {R : ℝ} {F : ℝ → ℂ} (hF : IsTestFnBelow R F) {h : ℝ} (hh : 0 < h)
    (r : ℝ) : ((r ^ 2 : ℝ) : ℂ) * euclidKr h F 0 r =
      -(4 * (h : ℂ) ^ 2) * euclidKr h (fun x ↦ deriv F x + x * deriv (deriv F) x) 0 r := by
  have hv : 0 < h ^ 2 := pow_pos hh 2
  obtain ⟨A, -, hA⟩ := exists_halfLine_extension 6
  obtain ⟨H, hH, hHF, hHR, -⟩ := hA F hF.1
  have hsupp : tsupport H ⊆ Icc (-max R 0) (max R 0) := tsupport_subset_of_halfLine hF.2 hHR
  have hHc : HasCompactSupport H := isCompact_Icc.of_isClosed_subset (isClosed_tsupport H) hsupp
  have hH1 : ContDiff ℝ 5 (deriv H) := by
    have := (contDiff_succ_iff_deriv (n := 5)).1 (by exact_mod_cast hH)
    exact this.2.2
  have hHs1 : tsupport (deriv H) ⊆ Icc (-max R 0) (max R 0) := tsupport_deriv_subset.trans hsupp
  set P : ℝ → ℂ := fun u ↦ (u : ℂ) * deriv H u with hP
  have hPd : ContDiff ℝ 5 P := (Complex.ofRealCLM.contDiff).mul hH1
  have hPs : tsupport P ⊆ Icc (-max R 0) (max R 0) := (tsupport_mul_subset_right).trans hHs1
  have hPc : HasCompactSupport P := isCompact_Icc.of_isClosed_subset (isClosed_tsupport P) hPs
  have hP1 : ContDiff ℝ 4 (deriv P) := by
    have := (contDiff_succ_iff_deriv (n := 4)).1 (by exact_mod_cast hPd)
    exact this.2.2
  have hPs1 : tsupport (deriv P) ⊆ Icc (-max R 0) (max R 0) := tsupport_deriv_subset.trans hPs
  -- the derivatives on the half-line
  have hdH : ∀ x, 0 < x → ∀ᶠ y in 𝓝 x, H y = F y := fun x hx ↦ by
    filter_upwards [Ioi_mem_nhds hx] with y hy using hHF y (le_of_lt hy)
  have hrep : ∀ x : ℝ, 0 < x → deriv F x + x * deriv (deriv F) x = deriv P x := fun x hx ↦ by
    have h1 : deriv H =ᶠ[𝓝 x] deriv F := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using Filter.EventuallyEq.deriv_eq (hdH y hy)
    have h2 : DifferentiableAt ℝ (deriv H) x := (hH1.differentiable (by norm_num)) x
    have h3 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h4 : HasDerivAt P (1 * deriv H x + x * deriv (deriv H) x) x := h3.mul h2.hasDerivAt
    rw [h4.deriv, h1.deriv_eq, h1.self_of_nhds]
    ring
  have hFc1 : Continuous (deriv F) := hF.1.continuous_deriv (by simp)
  have hFc2 : Continuous (deriv (deriv F)) := by
    have := hF.1.continuous_iteratedDeriv 2 (by simp)
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  have hrep' : ∀ x : ℝ, 0 ≤ x → deriv F x + x * deriv (deriv F) x = deriv P x := by
    have hcl : IsClosed {x : ℝ | deriv F x + x * deriv (deriv F) x = deriv P x} :=
      isClosed_eq (hFc1.add (Complex.continuous_ofReal.mul hFc2)) hP1.continuous
    intro x hx
    have : closure (Ioi (0 : ℝ)) ⊆ {x : ℝ | deriv F x + x * deriv (deriv F) x = deriv P x} :=
      hcl.closure_subset_iff.2 fun y hy ↦ hrep y hy
    rw [closure_Ioi] at this
    exact this hx
  -- the weights
  have hint : ∀ {G : ℝ → ℂ}, ContDiff ℝ 4 G → tsupport G ⊆ Icc (-max R 0) (max R 0) →
      Integrable (fun ξ ↦ (1 + ‖zL ξ‖) ^ 2 * ‖laplaceWeight G ξ‖) ∧
      Integrable (fun ξ ↦ (1 + ‖zL ξ‖) ^ 0 * ‖laplaceWeight G ξ‖) := fun {G} hG hGs ↦ by
    have hGc : HasCompactSupport G := isCompact_Icc.of_isClosed_subset (isClosed_tsupport G) hGs
    have hb : ∃ M : ℝ, ∀ j ≤ 4, ∀ u, ‖iteratedDeriv j G u‖ ≤ M := by
      have : ∀ j : ℕ, ∃ M : ℝ, j ≤ 4 → ∀ u, ‖iteratedDeriv j G u‖ ≤ M := fun j ↦ by
        by_cases hj : j ≤ 4
        · obtain ⟨M, hM⟩ := (hG.continuous_iteratedDeriv j (by exact_mod_cast hj)).norm
            |>.bddAbove_range_of_hasCompactSupport
              (show HasCompactSupport (iteratedDeriv j G) from hGc.of_isClosed_subset
                (isClosed_tsupport _) (tsupport_iteratedDeriv_subset_tsupport j)).norm
          exact ⟨M, fun _ u ↦ hM ⟨u, rfl⟩⟩
        · exact ⟨0, fun h ↦ absurd h hj⟩
      choose M hM using this
      exact ⟨∑ j ∈ Finset.range 5, |M j|, fun j hj u ↦ (hM j hj u).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun j ↦ |M j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.2 (by omega))))⟩
    obtain ⟨M, hM⟩ := hb
    obtain ⟨C₂, hC₂⟩ := integral_laplaceWeight_le (-max R 0) (max R 0) 2
    obtain ⟨C₀, hC₀⟩ := integral_laplaceWeight_le (-max R 0) (max R 0) 0
    exact ⟨(hC₂ G hG hGs M hM).1, (hC₀ G (hG.of_le (by norm_num)) hGs M
      fun j hj ↦ hM j (by omega)).1⟩
  have hL1 : IsLaplaceWeight F (laplaceWeight H) := ⟨continuous_laplaceWeight hH.continuous hsupp,
    fun x hx ↦ by
      rw [← hHF x hx]
      exact (integral_laplaceWeight_mul_exp (hH.of_le (by norm_num)) hsupp x).symm⟩
  have hL2 : IsLaplaceWeight (fun x ↦ deriv F x + x * deriv (deriv F) x) (laplaceWeight (deriv P)) :=
    ⟨continuous_laplaceWeight hP1.continuous hPs1, fun x hx ↦ by
      change deriv F x + x * deriv (deriv F) x = _
      rw [hrep' x hx]
      exact (integral_laplaceWeight_mul_exp (hP1.of_le (by norm_num)) hPs1 x).symm⟩
  rw [hL1.euclidKr_eq_integral (hint (hH.of_le (by norm_num)) hsupp).2 hh r,
    hL2.euclidKr_eq_integral (hint hP1 hPs1).2 hh r]
  -- integration by parts in the weight
  set Φ : ℝ → ℂ := fun ξ ↦ zL ξ * heatGauss (zL ξ) (h ^ 2) 0 (r ^ 2) with hΦ
  set Φ' : ℝ → ℂ := fun ξ ↦ -Complex.I * (((r ^ 2 : ℝ) / (4 * (h ^ 2 : ℝ)) : ℂ) * (zL ξ)⁻¹ *
    heatGauss (zL ξ) (h ^ 2) 0 (r ^ 2)) with hΦ'
  have hΦd : ∀ ξ, HasDerivAt Φ (Φ' ξ) ξ := fun ξ ↦ by
    have h1 : HasDerivAt zL (-Complex.I) ξ := by
      have := ((hasDerivAt_id ξ).ofReal_comp.const_mul Complex.I).const_sub (1 / 2 : ℂ)
      simp only [Complex.ofReal_one, mul_one] at this
      exact this
    refine ((hasDerivAt_heatGauss_zero (zL_ne_zero ξ) hv (r ^ 2)).comp ξ h1).congr_deriv ?_
    simp only [hΦ']; ring
  have hzre : ∀ ξ, 0 < (zL ξ).re := fun ξ ↦ by rw [zL_re]; norm_num
  have hgb : ∀ ξ, ‖heatGauss (zL ξ) (h ^ 2) 0 (r ^ 2)‖ ≤ (h ^ 2)⁻¹ := fun ξ ↦ by
    simpa using norm_heatGauss_le_pow (half_le_norm_zL ξ) (hzre ξ) hv 0 (sq_nonneg r)
  have hgc : Continuous fun ξ ↦ heatGauss (zL ξ) (h ^ 2) 0 (r ^ 2) := by
    simpa using continuous_heatGauss_zL hv 0 0 (r ^ 2)
  have hcz := continuous_zL
  have hzi : Continuous fun ξ ↦ (zL ξ)⁻¹ := hcz.inv₀ zL_ne_zero
  have hw1 : Continuous (laplaceWeight (deriv H)) := continuous_laplaceWeight hH1.continuous hHs1
  have hwP : Continuous (laplaceWeight P) := continuous_laplaceWeight hPd.continuous hPs
  have hi1 := (hint (hH1.of_le (by norm_num)) hHs1)
  have hiP := (hint (hPd.of_le (by norm_num)) hPs)
  have hzle : ∀ ξ, ‖zL ξ‖ ≤ (1 + ‖zL ξ‖) ^ 2 := fun ξ ↦ by nlinarith [norm_nonneg (zL ξ)]
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := laplaceWeight (deriv H))
    (u' := fun ξ ↦ -Complex.I * laplaceWeight P ξ) (v := Φ) (v' := Φ')
    (fun ξ _ ↦ hasDerivAt_laplaceWeight hH1.continuous hHs1 ξ) (fun ξ _ ↦ hΦd ξ)
    ((hi1.2.const_mul (r ^ 2 / (4 * h ^ 2) * 2 * (h ^ 2)⁻¹)).mono'
      (hw1.mul (by simp only [hΦ']; fun_prop)).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
        have h1 : ‖(zL ξ)⁻¹‖ ≤ 2 := by
          rw [norm_inv]
          exact (inv_anti₀ (by norm_num) (half_le_norm_zL ξ)).trans (by norm_num)
        have h2 : ‖((r ^ 2 : ℝ) : ℂ) / (4 * ((h ^ 2 : ℝ) : ℂ))‖ = r ^ 2 / (4 * h ^ 2) := by
          rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_ofNat,
            Real.norm_of_nonneg (sq_nonneg r), Real.norm_of_nonneg hv.le]
        simp only [Pi.mul_apply, hΦ', norm_mul, norm_neg, Complex.norm_I, one_mul, pow_zero, h2]
        rw [mul_comm]
        have := hgb ξ
        gcongr))
    ((hiP.1.const_mul (h ^ 2)⁻¹).mono'
      ((continuous_const.mul hwP).mul (hcz.mul hgc)).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        simp only [Pi.mul_apply, hΦ, norm_mul, norm_neg, Complex.norm_I, one_mul]
        have h1 := hgb ξ
        have h2 := hzle ξ
        calc _ ≤ ‖laplaceWeight P ξ‖ * ((1 + ‖zL ξ‖) ^ 2 * (h ^ 2)⁻¹) := by gcongr
          _ = _ := by ring))
    ((hi1.1.const_mul (h ^ 2)⁻¹).mono' (hw1.mul (hcz.mul hgc)).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        simp only [Pi.mul_apply, hΦ, norm_mul]
        have h1 := hgb ξ
        have h2 := hzle ξ
        calc _ ≤ ‖laplaceWeight (deriv H) ξ‖ * ((1 + ‖zL ξ‖) ^ 2 * (h ^ 2)⁻¹) := by gcongr
          _ = _ := by ring))
  have e1 : ∀ ξ, laplaceWeight (deriv H) ξ * Φ' ξ = Complex.I *
      (((r ^ 2 : ℝ) / (4 * (h ^ 2 : ℝ)) : ℂ) *
        (laplaceWeight H ξ * heatGauss (zL ξ) (h ^ 2) 0 (r ^ 2))) := fun ξ ↦ by
    rw [laplaceWeight_deriv (hH.of_le (by norm_num)) hHc ξ]
    have := zL_ne_zero ξ
    change -(zL ξ) * _ * _ = _
    simp only [hΦ']
    field_simp
  have e2 : ∀ ξ, -Complex.I * laplaceWeight P ξ * Φ ξ = Complex.I *
      (laplaceWeight (deriv P) ξ * heatGauss (zL ξ) (h ^ 2) 0 (r ^ 2)) := fun ξ ↦ by
    rw [laplaceWeight_deriv (hPd.of_le (by norm_num)) hPc ξ]
    change _ = Complex.I * (-(zL ξ) * _ * _)
    simp only [hΦ]
    ring
  simp only [e1, e2] at hibp
  rw [integral_const_mul, integral_const_mul, integral_const_mul] at hibp
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hibp2 := congrArg (fun x ↦ -Complex.I * x) hibp
  have hII : ∀ x : ℂ, -Complex.I * (Complex.I * x) = x := fun x ↦ by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  simp only [mul_neg, hII] at hibp2
  push_cast at hibp2 ⊢
  field_simp at hibp2
  linear_combination hibp2

end HearSurface
