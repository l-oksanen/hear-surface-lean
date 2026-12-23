module

public import Solution.HearSurface.Kernels
public import Solution.HearSurface.MetricDep
public import Solution.HearSurface.Wave.GeodesicLoopC2
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.RadialConvexity

/-!
# A uniform convex radius on a `C²` neighborhood (§8.2)

For a metric `β₀` there are a `C²` neighborhood `𝒰₀` of `β₀` and `ρ > 0` such that for every
`β ∈ 𝒰₀` the injectivity radius of `β` is at least `4ρ` and the balls of radius `2ρ` are convex
normal neighborhoods (`exists_convexRadius_C2`).

* `exists_C2_nhds_scalarCurvature_le`: the scalar curvatures are bounded above uniformly on a
  `C²` neighborhood.
* `exists_C2_nhds_geodesicLoop_lower`: no geodesic loops shorter than a common `ℓ > 0` on a
  `C²` neighborhood.
* `exists_C2_nhds_injRad_ge`: a common lower bound of the injectivity radii on a `C²`
  neighborhood (Klingenberg).
* `isConvexNormal_ball_of_scalarCurvature_le`: for one metric with curvature at most `κ`, the
  balls of radius `t` are convex normal if `8t` is at most the injectivity radius and
  `8 √κ t ≤ π`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The scalar curvatures are bounded uniformly on a `C²` neighborhood.** The scalar curvature
depends jointly continuously on the metric in the chart `C²` topology and on the point, and `S`
is compact. -/
theorem exists_C2_nhds_scalarCurvature_le (β₀ : Metric S) :
    ∃ 𝒰 ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀, ∃ κ > 0, ∀ β ∈ 𝒰, ∀ y : S,
      β.scalarCurvature y ≤ 2 * κ := by
  let := ContMDiffRiemannianMetric.chartC2Topology (I := 𝓡 2) (M := S)
  have hc := ContMDiffRiemannianMetric.continuous_scalarCurvature_chartC2 (I := 𝓡 2) (M := S)
  obtain ⟨C, hC⟩ := (isCompact_univ.image (β₀.continuous_scalarCurvature)).isBounded.bddAbove
  set κ := max (C + 1) 1 / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨_, (isCompact_univ (X := S)).eventually_forall_of_forall_eventually
    (P := fun β y ↦ β.scalarCurvature y < C + 1) fun y _ ↦ ?_, κ, hκ0, fun β hβ y ↦ ?_⟩
  · refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    have := hC ⟨y, mem_univ _, rfl⟩
    simp only at this ⊢
    linarith
  · have := hβ y (mem_univ _)
    have : C + 1 ≤ max (C + 1) 1 := le_max_left _ _
    rw [hκ]
    linarith

/-- **No short geodesic loops, uniformly on a `C²` neighborhood.** There are a `C²` neighborhood
`𝒰` of `β₀` and `ℓ > 0` such that for every `β ∈ 𝒰` no nonzero `z ∈ T_x S` with
`‖z‖_β ≤ ℓ` has `exp_x z = x`. Read the geodesics in finitely many charts: they solve
`γ'' = -Γ(γ)(γ', γ')`, and the Christoffel symbols `Γ` of the metrics of a `C²` (even `C¹`)
neighborhood are bounded uniformly on compact chart pieces, and the metrics are uniformly
equivalent to `β₀`. A geodesic of length `L` thus has `|γ'(t) - γ'(0)| = O(L)` in the chart, so
`γ(L) - γ(0) = L γ'(0) + O(L²) ≠ 0` for small `L`. -/
theorem exists_C2_nhds_geodesicLoop_lower (β₀ : Metric S) :
    ∃ 𝒰 ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀, ∃ ℓ > 0, ∀ β ∈ 𝒰, ∀ x : S,
      ∀ z : TangentSpace (𝓡 2) (pt β x), z ≠ 0 → ‖z‖ ≤ ℓ →
        riemannianExp (𝓡 2) (WithMetric β) (pt β x) z ≠ pt β x := by
  let := ContMDiffRiemannianMetric.chartC2Topology (I := 𝓡 2) (M := S)
  obtain ⟨ℓ, hℓ, h⟩ := exists_geodesicLoop_lower_of_tendsto_C2
    (η := fun β : Metric S ↦ β) (tendsto_id (x := 𝓝 β₀))
  exact ⟨_, h, ℓ, hℓ, fun β hβ ↦ hβ⟩

/-- **A common lower bound of the injectivity radii on a `C²` neighborhood**, from the uniform
curvature bound and the uniform absence of short geodesic loops (Klingenberg's lemma,
`ofReal_le_injRadiusAt_of_forall`). -/
theorem exists_C2_nhds_injRad_ge (β₀ : Metric S) :
    ∃ 𝒰 ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀, ∃ r > 0, ∀ β ∈ 𝒰,
      r ≤ injRad β := by
  obtain ⟨𝒰₁, h𝒰₁, κ, hκ, hK⟩ := exists_C2_nhds_scalarCurvature_le β₀
  obtain ⟨𝒰₂, h𝒰₂, ℓ, hℓ, hloop⟩ := exists_C2_nhds_geodesicLoop_lower β₀
  have hpi : 0 < Real.pi / √κ := div_pos Real.pi_pos (Real.sqrt_pos.2 hκ)
  set r := min (ℓ / 2) (Real.pi / √κ / 2) with hr
  have hr0 : 0 < r := lt_min (half_pos hℓ) (half_pos hpi)
  refine ⟨𝒰₁ ∩ 𝒰₂, @Filter.inter_mem _ (@nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀)
    _ _ h𝒰₁ h𝒰₂, r, hr0, fun β hβ ↦ ?_⟩
  have hx : ∀ x : S, ENNReal.ofReal r ≤ injRadiusAt β x := fun x ↦
    ofReal_le_injRadiusAt_of_forall (hK β hβ.1) hr0
      (fun _ ↦ (min_le_right _ _).trans_lt (half_lt_self hpi))
      (by linarith [min_le_left (ℓ / 2) (Real.pi / √κ / 2)]) (hloop β hβ.2 x)
  have hle : ENNReal.ofReal r ≤ injectivityRadius (𝓡 2) (WithMetric β) := by
    rw [injectivityRadius_def]
    exact le_iInf fun p ↦ hx p.ofWithMetric
  have := ENNReal.toReal_mono (injectivityRadius_ne_top β) hle
  rwa [ENNReal.toReal_ofReal hr0.le] at this

/-- **Small balls are convex for a curvature bound** (Whitehead; the convexity radius is at least
`min(inj / 2, π / (2 √κ))`). Let the sectional curvature `Scal / 2` of `β` be at most `κ > 0`,
and let `0 < t` with `8t ≤ inj(β)` and `8 √κ t ≤ π`. Then every ball `B(x, t)` is a convex normal
neighborhood. For `p, q ∈ B(x, t)` the distance `d(p, q) < 2t` is below the injectivity radius;
the minimizing geodesic `γ` from `p` to `q` stays in `B(x, 3t)`, where `d(x, ·)²` is smooth and,
by the Hessian comparison theorem (`3t < π / (2√κ)`), strictly convex along geodesics; so
`d(x, γ(τ))² < t²` on `[0, 1]`. -/
theorem isConvexNormal_ball_of_scalarCurvature_le (β : Metric S) {κ t : ℝ} (hκ : 0 < κ)
    (hK : ∀ y : S, β.scalarCurvature y ≤ 2 * κ) (ht : 0 < t) (hinj : 8 * t ≤ injRad β)
    (hπ : 8 * √κ * t ≤ Real.pi) (x : S) : IsConvexNormal β {y | gdist β x y < t} := by
  have hinjx : ∀ p, ENNReal.ofReal (injRad β) ≤ injRadiusAt β p := fun p ↦
    ENNReal.ofReal_toReal_le.trans (injectivityRadius_le _)
  have hpq : ∀ p q, gdist β x p < t → gdist β x q < t → gdist β p q < 2 * t := by
    intro p q hp hq
    have := gdist_triangle β p x q
    rw [gdist_comm β p x] at this
    linarith
  have hlt : ∀ p q, gdist β x p < t → gdist β x q < t →
      ENNReal.ofReal (gdist β p q) < injRadiusAt β p := fun p q hp hq ↦
    ((ENNReal.ofReal_lt_ofReal_iff (injRad_pos β)).2
      (by linarith [hpq p q hp hq])).trans_le (hinjx p)
  refine ⟨isOpen_ball β x t, fun p hp q hq ↦ by rw [← ofReal_gdist]; exact hlt p q hp hq,
    fun p hp q hq τ hτ ↦ ?_⟩
  let := withMetricSpace β
  have : IsRiemannianManifold (𝓡 2) (WithMetric β) := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨hl1, hl2⟩ := expX_logMap β (hlt p q hp hq)
  set v := logMap β p q
  set γ : ℝ → WithMetric β := fun s ↦ riemannianExp (𝓡 2) (WithMetric β) (pt β p) (s • v)
  have hγ : IsGeodesicCurve (𝓡 2) γ := by
    have h := (isGeodesicCurveOnFrom_riemannianExp_smul (I := 𝓡 2) (M := WithMetric β)
      (pt β p) v).isGeodesicCurveOn
    rw [(isGeodesicallyCompleteAt_of_compactSpace (pt β p)).geodesicInterval_eq_univ v] at h
    exact isGeodesicCurveOn_univ.1 h
  have hdist : ∀ s ∈ Icc (0 : ℝ) 1, gdist β x (γ s).ofWithMetric < 3 * t := by
    intro s hs
    have h1 : ‖s • v‖ < 2 * t := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (hl2 ▸ hpq p q hp hq)
    have h2 : gdist β p (expX β p (s • v)) = ‖s • v‖ := gdist_expX β
      (((ENNReal.ofReal_lt_ofReal_iff (injRad_pos β)).2 (by linarith)).trans_le (hinjx p))
    have h3 := gdist_triangle β x p (expX β p (s • v))
    have hp' : gdist β x p < t := hp
    change gdist β x (expX β p (s • v)) < 3 * t
    linarith
  have hdom := isNormalDomain_injRad β (pt β x)
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  have hconv := hdom.convexOn_dist_sq_comp_geodesic (R := 3 * t) (κ := κ) (a := 0) (b := 1)
    (γ := γ) (Metric.ball_subset_ball (by linarith))
    (fun q _ _ w hw ↦ by
      rw [sectionalCurvature_withMetric β q _ _ hw]
      linarith [hK q.ofWithMetric])
    (fun _ ↦ by rw [le_div_iff₀ (by positivity)]; nlinarith)
    ((isGeodesicCurveOn_univ.2 hγ).mono (uniqueDiffOn_Icc zero_lt_one) (subset_univ _))
    (fun s hs ↦ by
      rw [Metric.mem_ball, dist_comm]
      exact hdist s hs)
  have h := hconv.le_max_of_mem_Icc (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hτ
  have e : ∀ s, dist (pt β x) (γ s) = gdist β x (γ s).ofWithMetric := fun s ↦ rfl
  have e0 : (γ 0).ofWithMetric = p := by
    simp only [γ, zero_smul, riemannianExp_zero, WithMetric.ofWithMetric_toWithMetric]
  have e1 : (γ 1).ofWithMetric = q := by
    simp only [γ, one_smul]
    exact hl1
  simp only [e, e0, e1] at h
  have hsq : ∀ y, gdist β x y < t → gdist β x y ^ 2 < t ^ 2 := fun y hy ↦
    pow_lt_pow_left₀ hy (gdist_nonneg β x y) two_ne_zero
  exact lt_of_pow_lt_pow_left₀ 2 ht.le (h.trans_lt (max_lt (hsq p hp) (hsq q hq)))

/-- **A uniform convex radius** (§8.2): there are a `C²` neighborhood `𝒰₀` of `β₀` and `ρ > 0`
such that for every `β ∈ 𝒰₀` the balls of radius `2ρ` are convex normal neighborhoods and `4ρ` is
at most the injectivity radius. -/
theorem exists_convexRadius_C2 (β₀ : Metric S) :
    ∃ 𝒰₀ ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀, ∃ ρ > 0, ∀ β ∈ 𝒰₀,
      4 * ρ ≤ injRad β ∧ ∀ x : S, IsConvexNormal β {y | gdist β x y < 2 * ρ} := by
  obtain ⟨𝒰₁, h𝒰₁, κ, hκ, hK⟩ := exists_C2_nhds_scalarCurvature_le β₀
  obtain ⟨𝒰₂, h𝒰₂, r, hr, hinj⟩ := exists_C2_nhds_injRad_ge β₀
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  set ρ := min (r / 16) (Real.pi / (16 * √κ)) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (div_pos Real.pi_pos (by positivity))
  refine ⟨𝒰₁ ∩ 𝒰₂, @Filter.inter_mem _ (@nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀)
    _ _ h𝒰₁ h𝒰₂, ρ, hρ0, fun β hβ ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · have := hinj β hβ.2
    have : ρ ≤ r / 16 := min_le_left _ _
    linarith [hr]
  · refine isConvexNormal_ball_of_scalarCurvature_le β hκ (hK β hβ.1) (by positivity) ?_ ?_ x
    · have := hinj β hβ.2
      have : ρ ≤ r / 16 := min_le_left _ _
      linarith
    · have h1 : ρ ≤ Real.pi / (16 * √κ) := min_le_right _ _
      have h2 : ρ * (16 * √κ) ≤ Real.pi := (le_div_iff₀ (by positivity)).1 h1
      nlinarith

end HearSurface
