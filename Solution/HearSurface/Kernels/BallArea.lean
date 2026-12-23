module

public import Solution.HearSurface.MetricDep
public import Solution.HearSurface.Reduction.Distance
public import Solution.HearSurface.Spectral.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Normal
public import TauCeti.Geometry.Euclidean.Volume.UnitBall

/-!
# Areas of geodesic balls

This module proves that the geodesic balls of a smooth metric on a closed surface have area at
most `C r²`, uniformly in the center and the radius. For small radii the ball is the image of a
tangent ball under the exponential map, whose Jacobian is `1 + O(r²)`; for large radii the area
of the surface gives the bound.

## Main results

* `HearSurface.exists_vol_ball_le_of_metric`: `area(B(y, r)) ≤ C r²`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal TauCeti.MetricCInfty

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **Areas of balls.** The balls of a smooth metric on a closed surface have area at most
`C r²`, uniformly in the center and the radius. -/
theorem exists_vol_ball_le_of_metric (g : Metric X) : ∃ C ≥ (0 : ℝ), ∀ (y : X) (r : ℝ), 0 < r →
    vol g {x : WithMetric g | gdist g x.ofWithMetric y < r} ≤ ENNReal.ofReal (C * r ^ 2) := by
  have hη : Tendsto (fun _ : ℕ ↦ g) atTop (𝓝 g) := tendsto_const_nhds
  obtain ⟨r₁, hr₁, C₁, hJ⟩ := exists_abs_normDet_sub_one_le_of_tendsto hη
  obtain ⟨R, hR, hinj⟩ := exists_injRadius_lower_of_tendsto hη
  obtain ⟨n, hJn, hinjn⟩ := (hJ.and hinj).exists
  set ρ := min r₁ R with hρ
  have hρ0 : 0 < ρ := lt_min hr₁ hR
  set V := (vol g univ).toReal
  set C := (1 + |C₁| * ρ ^ 2) * Real.pi + V / ρ ^ 2
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨C, by positivity, fun y r hr ↦ ?_⟩
  by_cases hrρ : r ≤ ρ
  · let _ : MetricSpace (WithMetric g) := withMetricSpace g
    set p : WithMetric g := WithMetric.toWithMetric g y
    have hset : {x : WithMetric g | gdist g x.ofWithMetric y < r} = Metric.ball p r := by
      ext x
      simp only [mem_ofPred_eq, Metric.mem_ball, gdist_eq_dist, WithMetric.toWithMetric_ofWithMetric,
        p]
    have hN : IsNormalDomain (𝓡 2) (WithMetric g) p (Metric.ball 0 R) :=
      isNormalDomain_ball_of_le_injectivityRadiusAt hR (hinjn y)
    let A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] TangentSpace (𝓡 2) p :=
      ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex
        (finCongr finrank_euclideanSpace_fin)).repr.symm
    have hball : Metric.ball (0 : TangentSpace (𝓡 2) p) r ⊆ Metric.ball 0 R :=
      Metric.ball_subset_ball (hrρ.trans (min_le_right _ _))
    rw [hset, hN.riemannianVolume_ball_eq_setLIntegral_normDet A hball]
    have hbd : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        ENNReal.ofReal (LinearMap.normDet (U := TangentSpace (𝓡 2) p)
          (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) p) (𝓡 2) (riemannianExp (𝓡 2) (WithMetric g) p)
            (A v)).toLinearMap) ≤ ENNReal.ofReal (1 + |C₁| * ρ ^ 2) := by
      intro v hv
      have hAv : ‖A v‖ < r := by rw [LinearIsometryEquiv.norm_map]; simpa using hv
      have h := hJn y (A v) (hAv.trans_le (hrρ.trans (min_le_left _ _)))
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : C₁ * ‖A v‖ ^ 2 ≤ |C₁| * ρ ^ 2 :=
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hAv.le.trans hrρ) 2)
            (abs_nonneg _))
      linarith [(abs_le.1 h).2]
    calc ∫⁻ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, _
        ≤ ∫⁻ _v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
            ENNReal.ofReal (1 + |C₁| * ρ ^ 2) :=
          setLIntegral_mono' measurableSet_ball hbd
      _ = ENNReal.ofReal (1 + |C₁| * ρ ^ 2) * ENNReal.ofReal (r ^ 2 * Real.pi) := by
          rw [setLIntegral_const, EuclideanSpace.volume_ball_fin_two_eq_ofReal _ hr.le]
      _ = ENNReal.ofReal ((1 + |C₁| * ρ ^ 2) * Real.pi * r ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      _ ≤ ENNReal.ofReal (C * r ^ 2) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg r))
          have : 0 ≤ V / ρ ^ 2 := by positivity
          linarith
  · push Not at hrρ
    have hfin : vol g univ ≠ ⊤ := measure_ne_top _ _
    calc vol g {x : WithMetric g | gdist g x.ofWithMetric y < r} ≤ vol g univ :=
          measure_mono (subset_univ _)
      _ = ENNReal.ofReal V := (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal (C * r ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : V ≤ V / ρ ^ 2 * r ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hrρ.le 2) hV0
          have h2 : V / ρ ^ 2 * r ^ 2 ≤ C * r ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg r)
            have : 0 ≤ (1 + |C₁| * ρ ^ 2) * Real.pi := by positivity
            linarith
          linarith

end HearSurface
