module

public import Solution.HearSurface.GeodesicLoop
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Coordinates
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
public import TauCeti.Geometry.Manifold.Flow.Parametric

/-!
# Geodesic sprays and exponential maps of smooth families of metrics

For a family of metrics `r s`, `s ∈ ℝ`, jointly smooth in the parameter and the point, the geodesic
sprays form a smooth family of vector fields on the tangent bundle (`contMDiff_sprayField`). On a
compact manifold the exponential maps are jointly smooth in the parameter and the tangent vector
(`contMDiff_expField`), by the smooth dependence of flows on parameters.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function Module
open CovariantDerivative
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The geodesic spray of the metric `g`, a vector field on the tangent bundle of `M`. -/
def sprayField (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (z : TangentBundle I M) : TangentSpace I.tangent z :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  geodesicSpray I M z

/-- The exponential map of the metric `g` on the tangent bundle of `M`. -/
def expField (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (z : TangentBundle I M) : M :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  riemannianExp I M z.proj z.snd

/-- In the trivialization centred at `z₀`, the spray of `g` is `(x, v) ↦ (v, -Γₓ(v, v))` with the
Christoffel map of the Levi-Civita connection of `g`. -/
theorem trivializationAt_sprayField
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (z₀ z : TangentBundle I M) (hz : z.proj ∈ (chartAt H z₀.proj).source) :
    let e := trivializationAt E (TangentSpace I) z₀.proj
    let eT := trivializationAt (E × E) (TangentSpace I.tangent) z₀
    (eT (TotalSpace.mk' (E × E) z (sprayField g z))).2 =
      ((e z).2, -christoffelMap (finBasis ℝ E)
        (g.toNondegenerateMetric.leviCivitaConnection.isCovariantDerivativeOn
          (s := e.baseSet)) z.proj (e z).2 (e z).2) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  dsimp only
  have hbase : z.proj ∈ (extChartAt I z₀.proj).source := by
    rw [extChartAt_source I z₀.proj]
    exact hz
  have hze : z.proj ∈ (trivializationAt E (TangentSpace I) z₀.proj).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hz
  have hzT : z ∈ (trivializationAt (E × E) (TangentSpace I.tangent) z₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact (TangentBundle.mem_chart_source_iff z z₀).2 hz
  have hcong : christoffelMap (finBasis ℝ E)
      (g.toNondegenerateMetric.leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) z₀.proj).baseSet)) z.proj =
      christoffelMap (finBasis ℝ E)
      ((leviCivitaConnection I M).isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) z₀.proj).baseSet)) z.proj := by
    refine christoffelMap_congr _ _ _ fun _ Y hY ↦ ?_
    have h1 : g.toNondegenerateMetric.leviCivitaConnection.IsLeviCivitaConnection :=
      (g.toNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
        (fun x v w ↦ g.toNondegenerateMetric_apply x v w)).mp
        g.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection
    exact ContinuousLinearMap.ext fun v ↦ h1.uniqueness I
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I) hY v
  rw [hcong]
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hzT,
    ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hze,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hz,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hzT]
  exact tangentCoordChange_geodesicSpray (I := I) (M := M) hbase z.snd

variable {r : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

/-- **The geodesic sprays of a smooth family of metrics form a smooth family of vector fields.** -/
theorem contMDiff_sprayField (hr : IsSmoothMetricFamilyOn r univ) :
    ContMDiff (𝓘(ℝ).prod I.tangent) I.tangent.tangent ∞
      (fun q : ℝ × TangentBundle I M ↦
        (⟨q.2, sprayField (r q.1) q.2⟩ : TangentBundle I.tangent (TangentBundle I M))) := by
  obtain ⟨G, hG⟩ := ContMDiffNondegenerateMetricFamily.exists_metric_eq_toNondegenerateMetric
    (IP := 𝓘(ℝ)) r (by
      have := hr.contMDiffOn
      rwa [univ_prod_univ, contMDiffOn_univ] at this)
  rintro ⟨s₀, z₀⟩
  let e := trivializationAt E (TangentSpace I) z₀.proj
  let eT := trivializationAt (E × E) (TangentSpace I.tangent) z₀
  have hz₀e : z₀ ∈ e.source := by
    simpa only [e, TangentBundle.trivializationAt_source, mem_preimage] using
      mem_chart_source H z₀.proj
  have hz₀ : z₀ ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  rw [eT.contMDiffAt_iff ((Trivialization.mem_source eT).2 hz₀)]
  refine ⟨contMDiffAt_snd, ?_⟩
  have hv : ContMDiffAt (𝓘(ℝ).prod I.tangent) 𝓘(ℝ, E) ∞
      (fun q : ℝ × TangentBundle I M ↦ (e q.2).2) (s₀, z₀) :=
    ContMDiffAt.comp (g := fun z : TangentBundle I M ↦ (e z).2) (f := Prod.snd) (s₀, z₀)
      ((e.contMDiffOn (n := ∞) (IB := I) z₀ hz₀e).contMDiffAt (e.open_source.mem_nhds hz₀e)).snd
      contMDiffAt_snd
  have hp : ContMDiffAt (𝓘(ℝ).prod I.tangent) (𝓘(ℝ).prod I) ∞
      (fun q : ℝ × TangentBundle I M ↦ (q.1, q.2.proj)) (s₀, z₀) :=
    contMDiffAt_fst.prodMk ((Bundle.contMDiff_proj (TangentSpace I)).contMDiffAt.comp
      (s₀, z₀) contMDiffAt_snd)
  have hΓ := (G.contMDiffAt_christoffelMap (finBasis ℝ E) z₀.proj (q := (s₀, z₀.proj))
    (mem_extChartAt_source z₀.proj)).comp (s₀, z₀) hp
  have h1 := hv.prodMk_space ((hΓ.clm_apply hv).clm_apply hv).neg
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds (e.open_source.mem_nhds hz₀e)] with q hq
  have hqb : q.2.proj ∈ (chartAt H z₀.proj).source := by
    simpa only [e, TangentBundle.trivializationAt_source, mem_preimage] using hq
  rw [trivializationAt_sprayField (r q.1) z₀ q.2 hqb]
  simp only [comp_apply]
  rw [← hG q.1]

/-- **The exponential maps of a smooth family of metrics are jointly smooth** on a compact
manifold. -/
theorem contMDiff_expField [I.Boundaryless] [T2Space M] [CompactSpace M]
    (hr : IsSmoothMetricFamilyOn r univ) :
    ContMDiff (𝓘(ℝ).prod I.tangent) I ∞
      (fun q : ℝ × TangentBundle I M ↦ expField (r q.1) q.2) := by
  rintro ⟨s₀, z₀⟩
  have hP : ((1 : ℝ), z₀) ∈ flowDomain (sprayField (r s₀)) := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(r s₀).toRiemannianMetric⟩
    have : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle (r s₀)
    rw [mem_flowDomain]
    change (1 : ℝ) ∈ maximalIntegralCurveInterval (geodesicSpray I M)
      (TotalSpace.mk' E z₀.proj z₀.snd)
    rw [maximalIntegralCurveInterval_geodesicSpray,
      (isGeodesicallyCompleteAt_of_compactSpace (I := I) z₀.proj).geodesicInterval_eq_univ]
    trivial
  have h1 := contMDiffAt_flowOf_param (J := 𝓘(ℝ)) (n := ⊤)
    (v := fun (s : ℝ) (z : TangentBundle I M) ↦ sprayField (r s) z) (a₀ := s₀) le_top (contMDiff_sprayField hr) hP
  have h2 : ContMDiffAt (𝓘(ℝ).prod I.tangent) (𝓘(ℝ).prod (𝓘(ℝ).prod I.tangent)) ∞
      (fun q : ℝ × TangentBundle I M ↦ (q.1, (1 : ℝ), q.2)) (s₀, z₀) :=
    contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk contMDiffAt_snd)
  have h3 := (Bundle.contMDiff_proj (TangentSpace I) (IB := I) (n := ∞)).contMDiffAt.comp
    (s₀, z₀) (h1.comp (s₀, z₀) h2)
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(r q.1).toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle (r q.1)
  change riemannianExp I M q.2.proj q.2.snd = _
  rw [riemannianExp_def, maximalGeodesic_def]
  simp only [comp_apply, flowOf_apply]
  rfl

end HearSurface
