module

public import Solution.HearSurface.GeodesicLoop
public import Solution.HearSurface.Perimeters.Triangles

/-!
# The exponential map in a chart, uniformly along converging metrics

Let `η_n → η₀` be smooth metrics on a closed surface converging in `C^∞`.

* `coordVec x₀ x v`: the coordinates of `v ∈ T_x S` in the chart at `x₀`.
* `norm_extChartAt_expX_sub_le`: `|φ(exp_x v) - φ(x) - [v]| ≤ (B/a) |v|²` for one metric whose
  chart metric is elliptic with the constant `a` and has Christoffel symbols bounded by `B`.
* `exists_expX_expansion`: the same with one constant for all large `n`, all `x` near `x₀` and all
  short `v`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function Module
open CovariantDerivative
open scoped Manifold ContDiff TauCeti.MetricCInfty NNReal

local notation "E²" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The coordinates of a tangent vector `v ∈ T_x S` in the chart at `x₀`: the image of `v` in the
trivialization of the tangent bundle at `x₀`. -/
def coordVec (x₀ x : S) : TangentSpace (𝓡 2) x →L[ℝ] E² :=
  (trivializationAt E² (TangentSpace (𝓡 2)) x₀).continuousLinearMapAt ℝ x

theorem coordVec_eq_tangentCoordChange {x₀ x : S} (hx : x ∈ (extChartAt (𝓡 2) x₀).source)
    (v : TangentSpace (𝓡 2) x) : coordVec x₀ x v = tangentCoordChange (𝓡 2) x x₀ x v := by
  have hb : x ∈ (trivializationAt E² (TangentSpace (𝓡 2)) x₀).baseSet := by simpa using hx
  rw [coordVec, Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hb]
  exact TangentBundle.trivializationAt_snd_eq_tangentCoordChange _

/-- The inner product of a metric in the coordinates of a chart. -/
theorem inner_eq_chartMetric_coordVec (g : Metric S) {x₀ x : S}
    (hx : x ∈ (extChartAt (𝓡 2) x₀).source) (v w : TangentSpace (𝓡 2) x) :
    g.inner x v w = g.toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ x)
      (coordVec x₀ x v) (coordVec x₀ x w) := by
  have h := g.toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt hx v w
  rwa [ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at h

/-- The square of the norm of a tangent vector in the coordinates of a chart. -/
theorem norm_sq_eq_chartMetric_coordVec (g : Metric S) {x₀ x : S}
    (hx : x ∈ (extChartAt (𝓡 2) x₀).source) (v : TangentSpace (𝓡 2) (pt g x)) :
    ‖v‖ ^ 2 = g.toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ x)
      (coordVec x₀ x v) (coordVec x₀ x v) := by
  rw [← real_inner_self_eq_norm_sq, WithMetric.inner_toWithMetric]
  exact inner_eq_chartMetric_coordVec g hx v v

/-- **The exponential map in a chart**, for one metric: if the radial geodesic of `v` stays on
`[0, 1]` in a set `K` on which the chart metric is at least `a` and the Christoffel symbols are at
most `B`, then `|φ(exp_x v) - φ(x) - [v]| ≤ (B/a) |v|²`. -/
theorem norm_extChartAt_expX_sub_le (g : Metric S) (x₀ x : S) {K : Set E²} {a B : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B)
    (hlow : ∀ y ∈ K, ∀ v, a * ‖v‖ ^ 2 ≤ g.toNondegenerateMetric.chartMetric x₀ y v v)
    (hΓ : ∀ y ∈ K, ∀ u v,
      ‖christoffelSecondKind (g.toNondegenerateMetric.chartMetric x₀) y u v‖ ≤ B * ‖u‖ * ‖v‖)
    (v : TangentSpace (𝓡 2) (pt g x))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1,
      expX g x (t • v) ∈ (extChartAt (𝓡 2) x₀).source ∧
        extChartAt (𝓡 2) x₀ (expX g x (t • v)) ∈ K) :
    ‖extChartAt (𝓡 2) x₀ (expX g x v) - extChartAt (𝓡 2) x₀ x - coordVec x₀ x v‖ ≤
      B / a * ‖v‖ ^ 2 := by
  have hnW : ‖v‖ ^ 2 = g.inner x v v := by
    rw [← real_inner_self_eq_norm_sq, WithMetric.inner_toWithMetric]
  let _ : RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ E² (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 E² (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have hexp : ∀ w : TangentSpace (𝓡 2) (pt g x), expX g x w = riemannianExp (𝓡 2) S x w :=
    fun w ↦ by
      rw [expX, WithMetric.ofWithMetric_riemannianExp_toWithMetric,
        WithMetric.mfderiv_ofWithMetric_apply]
  set γ : ℝ → S := fun t ↦ riemannianExp (𝓡 2) S x (t • (v : TangentSpace (𝓡 2) x)) with hγdef
  have hγ : IsGeodesicCurve (𝓡 2) γ := isGeodesicCurve_riemannianExp_smul x v
  have hv0 : curveVelocity (𝓡 2) γ 0 = v := curveVelocity_riemannianExp_smul_zero x v
  have hγ0 : γ 0 = x := by
    change riemannianExp (𝓡 2) S x ((0 : ℝ) • (v : TangentSpace (𝓡 2) x)) = x
    rw [zero_smul]
    exact riemannianExp_zero x
  have hγt : ∀ t : ℝ, γ t = expX g x (t • v) := fun t ↦ (hexp _).symm
  have key : ∀ p : S, p = x → g.inner p v v = g.inner x v v := by
    rintro p rfl
    rfl
  set c := ‖curveVelocity (𝓡 2) γ 0‖ with hcdef
  have hc2 : c ^ 2 = ‖v‖ ^ 2 := by
    rw [hcdef, ← real_inner_self_eq_norm_sq (curveVelocity (𝓡 2) γ 0), hv0, hnW]
    exact (g.inner_riemannianBundle (γ 0) v v).trans (key _ hγ0)
  have hspeed : ∀ t, ‖curveVelocity (𝓡 2) γ t‖ = c := fun t ↦ by
    have := (isGeodesicCurveOn_univ.2 hγ).norm_curveVelocityWithin_eq isPreconnected_univ
      (mem_univ t) (mem_univ 0)
    simpa only [curveVelocityWithin_univ] using this
  have hin' : ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∈ (extChartAt (𝓡 2) x₀).source ∧ extChartAt (𝓡 2) x₀ (γ t) ∈ K := fun t ht ↦ by
    rw [hγt]; exact hin t ht
  set w := chartVelocity γ x₀ with hwdef
  have hwt : ∀ t, γ t ∈ (extChartAt (𝓡 2) x₀).source →
      w t = coordVec x₀ (γ t) (curveVelocity (𝓡 2) γ t) := fun t ht ↦
    (coordVec_eq_tangentCoordChange ht _).symm
  have hG : ∀ t, γ t ∈ (extChartAt (𝓡 2) x₀).source →
      g.toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ (γ t)) (w t) (w t) = c ^ 2 := by
    intro t ht
    rw [hwt t ht, ← inner_eq_chartMetric_coordVec g ht, ← hspeed t, ← real_inner_self_eq_norm_sq]
    rfl
  have hLC : g.toNondegenerateMetric.IsLeviCivitaConnection (leviCivitaConnection (𝓡 2) S) :=
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
      fun x v w ↦ (g.toNondegenerateMetric_apply x v w).trans rfl).2
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 2))
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖-christoffelMap (finBasis ℝ E²)
          ((leviCivitaConnection (𝓡 2) S).isCovariantDerivativeOn
            (s := (trivializationAt E² (TangentSpace (𝓡 2)) x₀).baseSet)) (γ t)
          (w t) (w t)‖ ≤ B / a * ‖v‖ ^ 2 := by
    intro t ht
    obtain ⟨hs, hK⟩ := hin' t ht
    rw [norm_neg, hLC.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ E²) (by simp) hs
      (by simp)]
    have hW : ‖w t‖ ^ 2 ≤ ‖v‖ ^ 2 / a := by
      rw [le_div_iff₀ ha]
      have := hlow _ hK (w t)
      rw [hG t hs, hc2] at this
      linarith
    calc _ ≤ B * ‖w t‖ * ‖w t‖ := hΓ _ hK _ _
      _ = B * ‖w t‖ ^ 2 := by ring
      _ ≤ B * (‖v‖ ^ 2 / a) := mul_le_mul_of_nonneg_left hW hB
      _ = _ := by ring
  have hode := norm_sub_sub_le_of_hasDerivAt (u := extChartAt (𝓡 2) x₀ ∘ γ) (w := w)
    (fun t ht ↦ (hasDerivAt_extChartAt_comp_geodesic hγ x₀ (hin' t ht).1).1)
    (fun t ht ↦ (hasDerivAt_extChartAt_comp_geodesic hγ x₀ (hin' t ht).1).2) hD
  have hw0 : w 0 = coordVec x₀ x v := by
    rw [hwt 0 (hin' 0 ⟨le_rfl, zero_le_one⟩).1, hv0]
    have : ∀ p : S, p = x → coordVec x₀ p v = coordVec x₀ x v := by rintro p rfl; rfl
    exact this _ hγ0
  rw [hw0, comp_apply, comp_apply, hγ0, hγt, one_smul] at hode
  exact hode

/-- The radial geodesic moves by at most the length of its initial vector. -/
theorem gdist_expX_le (g : Metric S) (x : S) (v : TangentSpace (𝓡 2) (pt g x)) :
    gdist g x (expX g x v) ≤ ‖v‖ := by
  have hcompl := isGeodesicallyCompleteAt_of_compactSpace (I := 𝓡 2) (pt g x)
  have h := riemannianEDist_riemannianExp_smul_le (I := 𝓡 2) (M := WithMetric g)
    (p := pt g x) (v := v) (zero_le_one (α := ℝ))
    (by rw [hcompl.geodesicInterval_eq_univ]; trivial)
    (by rw [hcompl.geodesicInterval_eq_univ]; trivial)
  rw [zero_smul, riemannianExp_zero, sub_zero, one_smul] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_ofReal zero_le_one, mul_one] at h'
  exact h'

/-- **The exponential map in a chart, uniformly along converging metrics.** There are `ρ > 0`
and `C` such that for all large `n`, all `x` with `d₀(x₀, x) < ρ` and all `v ∈ T_x S` with
`|v|_{η_n} ≤ ρ`, the points `x` and `exp_x v` lie in the chart domain at `x₀` and
`|φ(exp_x v) - φ(x) - [v]| ≤ C |v|²`. -/
theorem exists_expX_expansion {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) (x₀ : S) :
    ∃ ρ > 0, ∃ C, 0 ≤ C ∧ ∃ a > 0, ∃ Λ, ∀ᶠ n in atTop, ∀ x, gdist η₀ x₀ x < ρ →
      x ∈ (extChartAt (𝓡 2) x₀).source ∧
      (∀ v, a * ‖v‖ ^ 2 ≤ (η n).toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ x) v v ∧
        (η n).toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ x) v v ≤ Λ * ‖v‖ ^ 2) ∧
      ∀ v : TangentSpace (𝓡 2) (pt (η n) x), ‖v‖ ≤ ρ →
        expX (η n) x v ∈ (extChartAt (𝓡 2) x₀).source ∧
        ‖extChartAt (𝓡 2) x₀ (expX (η n) x v) - extChartAt (𝓡 2) x₀ x - coordVec x₀ x v‖ ≤
          C * ‖v‖ ^ 2 := by
  obtain ⟨K, hKn, hKt, hKc⟩ := local_compact_nhds
    ((isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds (mem_extChartAt_target x₀))
  set W : Set S := (extChartAt (𝓡 2) x₀).source ∩ extChartAt (𝓡 2) x₀ ⁻¹' interior K
  have hWo : IsOpen W := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) isOpen_interior
  have hx₀W : x₀ ∈ W := ⟨mem_extChartAt_source x₀, mem_interior_iff_mem_nhds.mpr hKn⟩
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ y, gdist η₀ x₀ y < δ → y ∈ W := by
    let := withMetricSpace η₀
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 (hWo.preimage (WithMetric.continuous_ofWithMetric
      (g := η₀))) (WithMetric.toWithMetric η₀ x₀) hx₀W
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have h2 : WithMetric.toWithMetric η₀ y ∈ Metric.ball (WithMetric.toWithMetric η₀ x₀) δ := by
      rw [Metric.mem_ball, dist_comm, ← gdist_eq_dist]
      exact hy
    exact h h2
  obtain ⟨a, ha, Λ, B, hB, hev⟩ := exists_chartMetric_bounds hη x₀ hKc hKt
  refine ⟨δ / 4, by positivity, B / a, by positivity, a, ha, Λ, ?_⟩
  filter_upwards [eventually_gdist_le hη one_lt_two, hev] with n hdist hbd x hx
  have hxW := hball x (by linarith)
  refine ⟨hxW.1, fun v ↦ ⟨(hbd _ (interior_subset hxW.2)).1 v, (hbd _ (interior_subset hxW.2)).2.1 v⟩,
    fun v hv ↦ ?_⟩
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, expX (η n) x (t • v) ∈ W := fun t ht ↦ by
    apply hball
    have h1 := gdist_expX_le (η n) x (t • v)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
    have h2 := (hdist x (expX (η n) x (t • v))).2
    have h3 : gdist η₀ x₀ (expX (η n) x (t • v)) ≤ gdist η₀ x₀ x +
        gdist η₀ x (expX (η n) x (t • v)) := by
      simp only [gdist_eq_dist]
      let := withMetricSpace η₀
      exact dist_triangle _ _ _
    have h4 : t * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
    linarith
  refine ⟨by simpa using (hin 1 ⟨zero_le_one, le_rfl⟩).1, ?_⟩
  exact norm_extChartAt_expX_sub_le (η n) x₀ x ha hB (fun y hy ↦ (hbd y hy).1)
    (fun y hy ↦ (hbd y hy).2.2) v fun t ht ↦ ⟨(hin t ht).1, interior_subset (hin t ht).2⟩

end HearSurface
