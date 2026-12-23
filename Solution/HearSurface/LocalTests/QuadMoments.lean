module

public import Solution.HearSurface.LocalTests.QuadOperator

/-!
# The multipliers of the quadratic coefficient as averages

For a test `f` the multipliers of (31) are averages over `q = s(1 - s)`:

* `K(λ) = ∫₀¹ f(qλ) ds`;
* `4K' + 2K/λ + λK'' = ∫₀¹ (f'(qλ) + q² λ f''(qλ)) ds` (`curvature_multiplier_eq`).

If `f` is the integral of `e^{-zu}` against a weight, these averages are the integrals of
`e^{-zqλ}` and of `-z(1 + q z ∂_z) e^{-zqλ}` against the weight.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff

/-- The derivative of a weighted average over `q = s(1 - s)`. -/
theorem hasDerivAt_weighted_mean {w G : ℝ → ℝ} (hw : Continuous w) (hG : ContDiff ℝ 1 G)
    {M : ℝ} (hM : ∀ v, |deriv G v| ≤ M) (lam : ℝ) :
    HasDerivAt (fun lam ↦ ∫ s in (0 : ℝ)..1, w s * G (s * (1 - s) * lam))
      (∫ s in (0 : ℝ)..1, w s * (s * (1 - s)) * deriv G (s * (1 - s) * lam)) lam := by
  have hG' : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hGc : Continuous G := hG.continuous
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (s := univ) (x₀ := lam)
    (F := fun lam s ↦ w s * G (s * (1 - s) * lam))
    (F' := fun lam s ↦ w s * (s * (1 - s)) * deriv G (s * (1 - s) * lam))
    (bound := fun s ↦ |w s * (s * (1 - s))| * M) univ_mem
    (Eventually.of_forall fun x ↦ (by fun_prop : Continuous fun s ↦
      w s * G (s * (1 - s) * x)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun s ↦ w s * G (s * (1 - s) * lam)).intervalIntegrable _ _)
    (by fun_prop : Continuous fun s ↦
      w s * (s * (1 - s)) * deriv G (s * (1 - s) * lam)).aestronglyMeasurable
    (Eventually.of_forall fun s _ x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _))
    ((by fun_prop : Continuous fun s ↦ |w s * (s * (1 - s))| * M).intervalIntegrable _ _)
    (Eventually.of_forall fun s _ x _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ s * (1 - s) * x) (s * (1 - s)) x := by
        simpa using (hasDerivAt_id x).const_mul (s * (1 - s))
      have h2 := ((hG.differentiable one_ne_zero _).hasDerivAt.comp x h1).const_mul (w s)
      exact h2.congr_deriv (by ring))).2

/-- **The curvature multiplier as an average**: for `f(0) = 0` and `λ > 0`,
`4K' + 2K/λ + λK'' = ∫₀¹ (f'(qλ) + q² λ f''(qλ)) ds`. The first two terms combine by an integration
by parts in `s`. -/
theorem curvature_multiplier_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (h0 : f 0 = 0) {lam : ℝ} (hl : 0 < lam) :
    4 * deriv (fun lam ↦ ∫ s in (0 : ℝ)..1, f (s * (1 - s) * lam)) lam +
        2 * (∫ s in (0 : ℝ)..1, f (s * (1 - s) * lam)) / lam +
        lam * iteratedDeriv 2 (fun lam ↦ ∫ s in (0 : ℝ)..1, f (s * (1 - s) * lam)) lam =
      ∫ s in (0 : ℝ)..1, (deriv f (s * (1 - s) * lam) +
        (s * (1 - s)) ^ 2 * lam * deriv (deriv f) (s * (1 - s) * lam)) := by
  have hf1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hf2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 hf1).2
  obtain ⟨M1, hM1⟩ := hf1.continuous.bounded_above_of_compact_support hfc.deriv
  obtain ⟨M2, hM2⟩ := hf2.continuous.bounded_above_of_compact_support hfc.deriv.deriv
  simp only [Real.norm_eq_abs] at hM1 hM2
  have c0 := hf.continuous
  have c1 := hf1.continuous
  have c2 := hf2.continuous
  have hK : (fun lam ↦ ∫ s in (0 : ℝ)..1, f (s * (1 - s) * lam)) =
      fun lam ↦ ∫ s in (0 : ℝ)..1, (fun _ ↦ (1 : ℝ)) s * f (s * (1 - s) * lam) := by simp
  have d1 : deriv (fun lam ↦ ∫ s in (0 : ℝ)..1, f (s * (1 - s) * lam)) =
      fun lam ↦ ∫ s in (0 : ℝ)..1, (fun s ↦ 1 * (s * (1 - s))) s *
        deriv f (s * (1 - s) * lam) := by
    rw [hK]
    exact funext fun lam ↦ (hasDerivAt_weighted_mean continuous_const (hf.of_le (by simp)) hM1
      lam).deriv
  have d2 : iteratedDeriv 2 (fun lam ↦ ∫ s in (0 : ℝ)..1, f (s * (1 - s) * lam)) lam =
      ∫ s in (0 : ℝ)..1, 1 * (s * (1 - s)) * (s * (1 - s)) *
        deriv (deriv f) (s * (1 - s) * lam) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, d1]
    exact (hasDerivAt_weighted_mean (by fun_prop) (hf1.of_le (by simp)) hM2 lam).deriv
  -- the integration by parts
  have hparts : ∫ s in (0 : ℝ)..1, (1 - 2 * s) * ((1 - 2 * s) * lam * deriv f (s * (1 - s) * lam)) =
      2 * ∫ s in (0 : ℝ)..1, f (s * (1 - s) * lam) := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := fun s ↦ 1 - 2 * s) (u' := fun _ ↦ -2) (v := fun s ↦ f (s * (1 - s) * lam))
      (v' := fun s ↦ (1 - 2 * s) * lam * deriv f (s * (1 - s) * lam)) (fun s _ ↦ by
        simpa using ((hasDerivAt_id s).const_mul 2).const_sub 1) (fun s _ ↦ by
        have e1 : HasDerivAt (fun s : ℝ ↦ s * (1 - s) * lam) ((1 - 2 * s) * lam) s := by
          have := ((hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 1)).mul_const lam
          refine this.congr_deriv ?_
          simp only [id]; ring
        have e2 := (hf.differentiable (by simp) (s * (1 - s) * lam)).hasDerivAt.comp s e1
        exact e2.congr_deriv (mul_comm _ _))
      (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ ↦
        (1 - 2 * s) * lam * deriv f (s * (1 - s) * lam)).intervalIntegrable _ _)
    rw [h1, intervalIntegral.integral_const_mul]
    simp [h0]
  have hKl : 2 * (∫ s in (0 : ℝ)..1, f (s * (1 - s) * lam)) / lam =
      ∫ s in (0 : ℝ)..1, (1 - 2 * s) ^ 2 * deriv f (s * (1 - s) * lam) := by
    rw [← hparts, div_eq_iff hl.ne', ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  rw [hKl, d2, d1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s : ℝ ↦ 4 * (1 * (s * (1 - s)) *
        deriv f (s * (1 - s) * lam))).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - 2 * s) ^ 2 *
        deriv f (s * (1 - s) * lam)).intervalIntegrable _ _),
    ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s : ℝ ↦ 4 * (1 * (s * (1 - s)) * deriv f (s * (1 - s) * lam)) +
        (1 - 2 * s) ^ 2 * deriv f (s * (1 - s) * lam)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ ↦ lam * (1 * (s * (1 - s)) * (s * (1 - s)) *
        deriv (deriv f) (s * (1 - s) * lam))).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

/-- An integral over the parameters of the weight, with the integral over `ξ` first. -/
theorem integral_quadMeas_swap {F : ℝ × ℝ → ℂ} (hF : Integrable F quadMeas) :
    ∫ o, F o ∂quadMeas = ∫ s in (0 : ℝ)..1, ∫ ξ, F (ξ, s) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_prod_symm _ hF

section Weight

variable {f : ℝ → ℝ} {W : ℝ → ℂ}

/-- The average `K` as an integral against the weight. -/
theorem mean_eq_integral_heatFn (hWc : Continuous W) (hW : Integrable W)
    (hrep : ∀ u : ℝ, (f u : ℂ) = ∫ ξ, W ξ * Complex.exp (-(zPt ξ * u))) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ((∫ s in (0 : ℝ)..1, f (s * (1 - s) * lam) : ℝ) : ℂ) =
      ∫ o, W o.1 * heatFn (zPt o.1) (o.2 * (1 - o.2)) lam ∂quadMeas := by
  have hzc := continuous_zPt
  have hint : Integrable (fun o : ℝ × ℝ ↦ W o.1 * heatFn (zPt o.1) (o.2 * (1 - o.2)) lam)
      quadMeas := by
    refine (integrable_quadMeas_fst hW.norm).mono' (by unfold heatFn; fun_prop : Continuous
      fun o : ℝ × ℝ ↦ W o.1 * heatFn (zPt o.1) (o.2 * (1 - o.2)) lam).aestronglyMeasurable ?_
    filter_upwards [ae_quadMeas_mem] with o ho
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_heatFn_zPt_le (mul_nonneg ho.1.le (by linarith [ho.2])) hlam)
  rw [integral_quadMeas_swap hint, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only
  rw [hrep]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [heatFn]
  push_cast
  ring_nf

/-- The average of the curvature multiplier as an integral against the weight. -/
theorem mean_deriv_eq_integral_heatE (hWc : Continuous W)
    (hW : Integrable fun ξ ↦ (1 + ‖zPt ξ‖) ^ 2 * ‖W ξ‖)
    (hrep1 : ∀ u : ℝ, ((deriv f u : ℝ) : ℂ) = ∫ ξ, W ξ * -zPt ξ * Complex.exp (-(zPt ξ * u)))
    (hrep2 : ∀ u : ℝ, ((deriv (deriv f) u : ℝ) : ℂ) =
      ∫ ξ, W ξ * (-zPt ξ) ^ 2 * Complex.exp (-(zPt ξ * u))) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((∫ s in (0 : ℝ)..1, (deriv f (s * (1 - s) * lam) +
        (s * (1 - s)) ^ 2 * lam * deriv (deriv f) (s * (1 - s) * lam)) : ℝ) : ℂ) =
      -∫ o, W o.1 * heatE (zPt o.1) (o.2 * (1 - o.2)) lam ∂quadMeas := by
  have hzc := continuous_zPt
  have hint : Integrable (fun o : ℝ × ℝ ↦ W o.1 * heatE (zPt o.1) (o.2 * (1 - o.2)) lam)
      quadMeas := by
    refine ((integrable_quadMeas_fst hW).const_mul 2).mono'
      (by unfold heatE heatDer heatFn; fun_prop : Continuous
      fun o : ℝ × ℝ ↦ W o.1 * heatE (zPt o.1) (o.2 * (1 - o.2)) lam).aestronglyMeasurable ?_
    filter_upwards [ae_quadMeas_mem] with o ho
    rw [norm_mul]
    have := norm_heatE_zPt_le (ξ := o.1) (q := o.2 * (1 - o.2))
      (mul_nonneg ho.1.le (by linarith [ho.2])) (by nlinarith [ho.1, ho.2]) hlam
    calc _ ≤ ‖W o.1‖ * (2 * (1 + ‖zPt o.1‖) ^ 2) := by gcongr
      _ = _ := by ring
  rw [integral_quadMeas_swap hint, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hu : 0 ≤ s * (1 - s) * lam := mul_nonneg (mul_nonneg hs.1 (by linarith [hs.2])) hlam
  have hi : ∀ j ≤ 2, Integrable fun ξ ↦ W ξ * (-zPt ξ) ^ j *
      Complex.exp (-(zPt ξ * ((s * (1 - s) * lam : ℝ) : ℂ))) := fun j hj ↦ by
    refine hW.mono' (by fun_prop : Continuous fun ξ ↦ W ξ * (-zPt ξ) ^ j *
      Complex.exp (-(zPt ξ * ((s * (1 - s) * lam : ℝ) : ℂ)))).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    have h1 : ‖Complex.exp (-(zPt ξ * ((s * (1 - s) * lam : ℝ) : ℂ)))‖ ≤ 1 := by
      have := norm_heatFn_zPt_le (ξ := ξ) zero_le_one hu
      simpa [heatFn] using this
    rw [norm_mul, norm_mul, norm_pow, norm_neg]
    have h2 : ‖zPt ξ‖ ^ j ≤ (1 + ‖zPt ξ‖) ^ 2 := by
      have h3 := norm_nonneg (zPt ξ)
      calc ‖zPt ξ‖ ^ j ≤ (1 + ‖zPt ξ‖) ^ j := by gcongr; linarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hj
    calc _ ≤ ‖W ξ‖ * (1 + ‖zPt ξ‖) ^ 2 * 1 := by gcongr
      _ = _ := by ring
  simp only
  push_cast
  have r1 := hrep1 (s * (1 - s) * lam)
  have r2 := hrep2 (s * (1 - s) * lam)
  rw [r1, r2, ← integral_const_mul, ← integral_neg, ← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [heatE, heatDer, heatFn]
    push_cast
    ring_nf
  · simpa using hi 1 (by norm_num)
  · exact (hi 2 le_rfl).const_mul _

end Weight

end HearSurface
