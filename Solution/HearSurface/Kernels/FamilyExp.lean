module

public import Solution.HearSurface.Kernels.ChartGeodesic
public import Solution.HearSurface.Kernels.ChartBounds
public import Solution.HearSurface.Kernels.WeightedFlow

/-!
# Uniform bounds of the exponential maps of a family of metrics in a chart

Let `β i` be a family of metrics with the bounds `ChartFamily lam N β x₀ K₁` on a compact set `K₁`
of coordinates of the chart at `x₀`.

* `exists_confined`: there is a radius `ρ`, which depends only on the ellipticity constants, such
  that the geodesics with initial velocity of components of length less than `ρ` stay in `K₁` up
  to the time `1`.
* `wMap_geo`: the geodesic flows are in the class `WMap`, uniformly in the time.
* `exists_expC_near_id`: for a smaller radius, the differential of the exponential map in the
  velocity is within `1 / 2` of the identity.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance instNACGDualFE : NormedAddCommGroup (E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSDualFE : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNACGBilinFE : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinFE : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNACGTriFE : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSTriFE : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ### Elliptic bilinear forms -/

/-- The bilinear forms `A` with `‖A‖ ≤ R` and `c ‖v‖² ≤ A(v, v)`. -/
def ellSet (c R : ℝ) : Set (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  {A | ‖A‖ ≤ R ∧ ∀ v, c * ‖v‖ ^ 2 ≤ A v v}

theorem isCompact_ellSet (c R : ℝ) : IsCompact (ellSet c R) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h : ellSet c R = Metric.closedBall 0 R ∩ ⋂ v : E2, {A | c * ‖v‖ ^ 2 ≤ A v v} := by
      ext A
      simp [ellSet]
    rw [h]
    refine Metric.isClosed_closedBall.inter (isClosed_iInter fun v ↦ ?_)
    exact isClosed_le continuous_const
      ((continuous_id.clm_apply continuous_const).clm_apply continuous_const)
  · exact (Metric.isBounded_closedBall (x := 0) (r := R)).subset fun A hA ↦
      mem_closedBall_zero_iff.2 hA.1

theorem isInvertible_of_mem_ellSet {c R : ℝ} (hc : 0 < c) {A : E2 →L[ℝ] E2 →L[ℝ] ℝ}
    (hA : A ∈ ellSet c R) : A.IsInvertible := by
  refine ContinuousLinearMap.isInvertible_of_separatingLeft fun v hv ↦ ?_
  have h1 := hA.2 v
  have h2 : A v v = 0 := hv v
  rw [h2] at h1
  have h3 : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (le_antisymm h3 (sq_nonneg _)))

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X] {ι : Type}

/-- The values of the chart metrics of a family are in one set `ellSet c R`. -/
theorem ChartFamily.exists_ellSet {lam : ι → ℝ} {N : ℕ} {β : ι → Metric X} {x₀ : X} {K : Set E2}
    (h : ChartFamily lam N β x₀ K) :
    ∃ c > 0, ∃ R > 0, ∀ i, ∀ z ∈ K, chartG (β i) x₀ z ∈ ellSet c R := by
  obtain ⟨c, hc, h1⟩ := h.elliptic
  obtain ⟨R, hR⟩ := h.metric.exists_bound
  exact ⟨c, hc, |R| + 1, by positivity, fun i z hz ↦
    ⟨(hR i z hz).trans ((le_abs_self R).trans (by linarith)), h1 i z hz⟩⟩

/-- **Fixed smooth functions of the jet of the metric** are in the second class. -/
theorem ChartFamily.jet_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {lam : ι → ℝ}
    {N : ℕ} {β : ι → Metric X} {x₀ : X} {K : Set E2} (h : ChartFamily lam N β x₀ K)
    {Ψ : (E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) → F}
    (hΨ : ContDiffOn ℝ ∞ Ψ {p | p.1.IsInvertible}) :
    WMap lam N (fun _ ↦ K) fun i ↦ Ψ ∘ chartJet (β i) x₀ := by
  obtain ⟨c, hc, R, hR, h1⟩ := h.exists_ellSet
  obtain ⟨R', hR'⟩ := h.deriv.exists_bound
  exact (h.metric.prodMk h.one_le h.deriv).fixed_comp h.one_le
    (isOpen_setOf_isInvertible_bilin.preimage continuous_fst) hΨ
    ((isCompact_ellSet c R).prod (isCompact_closedBall (0 : E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) R'))
    (fun p hp ↦ isInvertible_of_mem_ellSet hc hp.1) fun i z hz ↦
      ⟨h1 i z hz, mem_closedBall_zero_iff.2 (hR' i z hz)⟩

/-! ### The geodesic flow of a metric on `X` -/

/-- The copy of a closed surface that carries a metric is a closed surface. -/
local instance instIsClosedSurfaceWithMetric (g : Metric X) : IsClosedSurface (WithMetric g) where

/-- The point at time `t` of the geodesic of `g` with initial data of coordinates `(z, v)`, read in
the chart at `x₀`. -/
def geoC (g : Metric X) (x₀ : X) (t : ℝ) (q : E2 × E2) : E2 :=
  chartGeo (S := WithMetric g) (toW g x₀) t q

/-- The velocity of the geodesic of `g` with initial data of coordinates `(z, v)`. -/
def velC (g : Metric X) (x₀ : X) (t : ℝ) (q : E2 × E2) : E2 :=
  chartVel (S := WithMetric g) (toW g x₀) t q

/-- The exponential map of `g` in the chart: `(z, v) ↦ exp_z v`. -/
def expC (g : Metric X) (x₀ : X) (q : E2 × E2) : E2 := geoC g x₀ 1 q

/-- The geodesic of `g` with initial data of coordinates `(z, v)` is in the domain of the chart at
the time `t`. -/
def InDom (g : Metric X) (x₀ : X) (t : ℝ) (q : E2 × E2) : Prop :=
  surfGeo (S := WithMetric g) (toW g x₀) t q ∈ (extChartAt (𝓡 2) (toW g x₀)).source

theorem metric_inner (g : Metric X) (x : WithMetric g) (v w : TangentSpace (𝓡 2) x) :
    (WithMetric.metric g).inner x v w = inner ℝ v w :=
  ((WithMetric.metric g).inner_riemannianBundle x v w).symm

theorem chartG_toW (g : Metric X) (x₀ : X) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    chartG (WithMetric.metric g) (toW g x₀) z = chartG g x₀ z :=
  chartMetric_metric_toWithMetric g x₀ hz

theorem chartG_toW_eventuallyEq (g : Metric X) (x₀ : X) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    chartG (WithMetric.metric g) (toW g x₀) =ᶠ[𝓝 z] chartG g x₀ :=
  mem_of_superset ((isOpen_extChartAt_target x₀).mem_nhds hz) fun _ hy ↦ chartG_toW g x₀ hy

theorem hasDerivAt_geoC (g : Metric X) (x₀ : X) {t : ℝ} {q : E2 × E2}
    (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) (h : InDom g x₀ t q)
    (hu : geoC g x₀ t q ∈ (extChartAt (𝓡 2) x₀).target) :
    HasDerivAt (fun s ↦ geoC g x₀ s q) (velC g x₀ t q) t ∧
      HasDerivAt (fun s ↦ velC g x₀ s q)
        (-christoffelSecondKindOfJet (chartJet g x₀ (geoC g x₀ t q)) (velC g x₀ t q)
          (velC g x₀ t q)) t := by
  obtain ⟨h1, h2⟩ := hasDerivAt_chartGeo (S := WithMetric g) (toW g x₀) (WithMetric.metric g)
    (metric_inner g) (by rwa [extChartAt_toWithMetric_target]) h
  refine ⟨h1, ?_⟩
  have he := chartG_toW_eventuallyEq g x₀ hu
  rw [christoffelSecondKind_def] at h2
  have h3 : fderiv ℝ (chartG (WithMetric.metric g) (toW g x₀)) (geoC g x₀ t q) =
      fderiv ℝ (chartG g x₀) (geoC g x₀ t q) := he.fderiv_eq
  have h4 : chartG (WithMetric.metric g) (toW g x₀) (geoC g x₀ t q) =
      chartG g x₀ (geoC g x₀ t q) := he.self_of_nhds
  unfold chartJet
  rw [← h3, ← h4]
  exact h2

theorem contDiffAt_geoC (g : Metric X) (x₀ : X) {t : ℝ} {q : E2 × E2}
    (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) (h : InDom g x₀ t q) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (E2 × E2) ↦ geoC g x₀ p.1 p.2) (t, q) :=
  contDiffAt_chartGeo (S := WithMetric g) (toW g x₀) (by rwa [extChartAt_toWithMetric_target]) h

theorem contDiffAt_velC (g : Metric X) (x₀ : X) {t : ℝ} {q : E2 × E2}
    (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) (h : InDom g x₀ t q) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (E2 × E2) ↦ velC g x₀ p.1 p.2) (t, q) :=
  contDiffAt_chartVel (S := WithMetric g) (toW g x₀) (by rwa [extChartAt_toWithMetric_target]) h

theorem geoC_zero (g : Metric X) (x₀ : X) {q : E2 × E2}
    (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) : geoC g x₀ 0 q = q.1 :=
  chartGeo_zero (S := WithMetric g) (toW g x₀) (by rwa [extChartAt_toWithMetric_target])

theorem velC_zero (g : Metric X) (x₀ : X) {q : E2 × E2}
    (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) : velC g x₀ 0 q = q.2 :=
  chartVel_zero (S := WithMetric g) (toW g x₀) (by rwa [extChartAt_toWithMetric_target])

theorem geoC_eq_expC (g : Metric X) (x₀ : X) {q : E2 × E2}
    (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) (t : ℝ) :
    geoC g x₀ t q = expC g x₀ (q.1, t • q.2) := by
  have h := chartGeo_smul (S := WithMetric g) (toW g x₀) (q := q)
    (by rwa [extChartAt_toWithMetric_target]) t 1
  rw [one_mul] at h
  exact h.symm

/-! ### Uniform confinement -/

/-- **Confinement.** The geodesics with initial data in `U × B(0, ρ)` stay in `K₁` for
`0 ≤ t ≤ 1`, and their velocities have length at most `1` in the chart. -/
def Confined (β : ι → Metric X) (x₀ : X) (K₁ U : Set E2) (ρ : ℝ) : Prop :=
  ∀ i, ∀ q ∈ U ×ˢ Metric.ball (0 : E2) ρ, ∀ t ∈ Icc (0 : ℝ) 1,
    InDom (β i) x₀ t q ∧ geoC (β i) x₀ t q ∈ K₁ ∧ ‖velC (β i) x₀ t q‖ ≤ 1

theorem Confined.mono {β : ι → Metric X} {x₀ : X} {K₁ U U' : Set E2} {ρ ρ' : ℝ}
    (h : Confined β x₀ K₁ U ρ) (hU : U' ⊆ U) (hρ : ρ' ≤ ρ) : Confined β x₀ K₁ U' ρ' :=
  fun i q hq t ht ↦ h i q ⟨hU hq.1, Metric.ball_subset_ball hρ hq.2⟩ t ht

theorem ChartFamily.exists_confined {lam : ι → ℝ} {N : ℕ} {β : ι → Metric X} {x₀ : X}
    {K₁ : Set E2} (h : ChartFamily lam N β x₀ K₁) (hK₁ : IsCompact K₁)
    (hK₁t : K₁ ⊆ (extChartAt (𝓡 2) x₀).target) {U : Set E2} {δ : ℝ} (hδ : 0 < δ)
    (hU : ∀ z ∈ U, Metric.ball z δ ⊆ K₁) : ∃ ρ > 0, Confined β x₀ K₁ U ρ := by
  obtain ⟨c, hc, R, hR, h1⟩ := h.exists_ellSet
  set M := √(R / c)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  refine ⟨min δ 1 / (M + 1), by positivity, fun i q hq t ht ↦ ?_⟩
  have hq2 : ‖q.2‖ < min δ 1 / (M + 1) := mem_ball_zero_iff.1 hq.2
  have hlt : M * ‖q.2‖ < min δ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hq2
    nlinarith [norm_nonneg q.2]
  obtain ⟨h2, h3, -, h4⟩ := chartGeo_mem (S := WithMetric (β i)) (toW (β i) x₀)
    (WithMetric.metric (β i)) (metric_inner (β i)) (q := q) hK₁
    (by rwa [extChartAt_toWithMetric_target]) (a := c) (L := R) (δ := δ) hc
    (fun y hy v ↦ by rw [chartG_toW _ _ (hK₁t hy)]; exact (h1 i y hy).2 v)
    (fun y hy v ↦ by
      rw [chartG_toW _ _ (hK₁t hy)]
      refine (Real.le_norm_self _).trans ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_)
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (h1 i y hy).1 (sq_nonneg _))
    (hU _ hq.1) (hlt.trans_le (min_le_left _ _)) t ht
  exact ⟨h2, h3, h4.trans (hlt.le.trans (min_le_right _ _))⟩

/-! ### Uniform bounds of the flow -/

/-- The vector field `(u, w) ↦ (w, -Γ(u)(w, w))` of the geodesic flow, as a fixed function of the
jet of the metric. -/
def sprayJet (p : ((E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ)) × E2) : E2 × E2 :=
  (p.2, -christoffelSecondKindOfJet p.1 p.2 p.2)

theorem contDiffOn_sprayJet : ContDiffOn ℝ ∞ sprayJet {p | p.1.1.IsInvertible} := fun p hp ↦ by
  have h1 : ContDiffAt ℝ ∞ (fun p : ((E2 →L[ℝ] E2 →L[ℝ] ℝ) ×
      (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ)) × E2 ↦ christoffelSecondKindOfJet p.1) p :=
    ContDiffAt.comp (g := christoffelSecondKindOfJet) p
      (ContinuousLinearMap.IsInvertible.contDiffAt_christoffelSecondKindOfJet hp) contDiffAt_fst
  exact (contDiffAt_snd.prodMk
    ((h1.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg).contDiffWithinAt

/-- **Uniform bounds of the geodesic flow.** -/
theorem ChartFamily.wMap_geo {lam : ι → ℝ} {N : ℕ} {β : ι → Metric X} {x₀ : X} {K₁ : Set E2}
    (h : ChartFamily lam (N + 1) β x₀ K₁) (hK₁ : IsCompact K₁)
    (hK₁t : K₁ ⊆ (extChartAt (𝓡 2) x₀).target) {U : Set E2} (hU : IsOpen U) (hUK : U ⊆ K₁)
    {ρ : ℝ} (hc : Confined β x₀ K₁ U ρ) :
    WMap (fun p : ι × Icc (0 : ℝ) 1 ↦ lam p.1) N (fun _ ↦ U ×ˢ Metric.ball (0 : E2) ρ)
      fun p q ↦ (geoC (β p.1) x₀ p.2 q, velC (β p.1) x₀ p.2 q) := by
  have hl := h.one_le
  have hXb : WMap lam (N + 1) (fun _ : ι ↦ K₁ ×ˢ Metric.closedBall (0 : E2) 1)
      fun i q ↦ sprayJet (chartJet (β i) x₀ q.1, q.2) := by
    obtain ⟨c, hc, R, hR, h1⟩ := h.exists_ellSet
    obtain ⟨R', hR'⟩ := h.deriv.exists_bound
    obtain ⟨R₁, hR₁⟩ := hK₁.isBounded.exists_norm_le
    have hfst : WMap lam (N + 1) (fun _ : ι ↦ K₁ ×ˢ Metric.closedBall (0 : E2) 1)
        fun _ (q : E2 × E2) ↦ q.1 :=
      WMap.linear hl _ (.fst ℝ E2 E2) fun k q hq ↦ hR₁ _ hq.1
    have hsnd : WMap lam (N + 1) (fun _ : ι ↦ K₁ ×ˢ Metric.closedBall (0 : E2) 1)
        fun _ (q : E2 × E2) ↦ q.2 :=
      WMap.linear hl _ (.snd ℝ E2 E2) fun k q hq ↦ mem_closedBall_zero_iff.1 hq.2
    have hj := (h.metric.prodMk hl h.deriv).comp hl hfst fun i q hq ↦ hq.1
    exact (hj.prodMk hl hsnd).fixed_comp hl (Φ := sprayJet)
      (isOpen_setOf_isInvertible_bilin.preimage (continuous_fst.comp continuous_fst))
      contDiffOn_sprayJet
      (((isCompact_ellSet c R).prod
        (isCompact_closedBall (0 : E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) R')).prod
        (isCompact_closedBall (0 : E2) 1))
      (fun p hp ↦ isInvertible_of_mem_ellSet hc hp.1.1) fun i q hq ↦
        ⟨⟨h1 i _ hq.1, mem_closedBall_zero_iff.2 (hR' i _ hq.1)⟩, hq.2⟩
  refine WMap.flow N hl (V := fun _ : ι ↦ K₁ ×ˢ Metric.closedBall (0 : E2) 1)
    (D := fun _ ↦ U ×ˢ Metric.ball (0 : E2) ρ)
    (Φ := fun i t q ↦ (geoC (β i) x₀ t q, velC (β i) x₀ t q)) (fun _ ↦ hU.prod Metric.isOpen_ball)
    hXb ?_ ?_ ?_ ?_ ?_
  · intro i t ht q hq
    exact (contDiffAt_geoC (β i) x₀ (hK₁t (hUK hq.1)) (hc i q hq t ht).1).prodMk
      (contDiffAt_velC (β i) x₀ (hK₁t (hUK hq.1)) (hc i q hq t ht).1)
  · intro i t ht q hq
    obtain ⟨h1, h2⟩ := hasDerivAt_geoC (β i) x₀ (hK₁t (hUK hq.1)) (hc i q hq t ht).1
      (hK₁t (hc i q hq t ht).2.1)
    exact h1.prodMk h2
  · intro i q hq
    simp only [geoC_zero (β i) x₀ (hK₁t (hUK hq.1)), velC_zero (β i) x₀ (hK₁t (hUK hq.1))]
  · intro i t ht q hq
    exact ⟨(hc i q hq t ht).2.1, mem_closedBall_zero_iff.2 (hc i q hq t ht).2.2⟩
  · obtain ⟨R₁, hR₁⟩ := hK₁.isBounded.exists_norm_le
    exact ⟨max R₁ 1, fun _ q hq ↦ max_le_max (hR₁ _ hq.1) (mem_closedBall_zero_iff.1 hq.2)⟩

/-- **Uniform bounds of the exponential maps.** -/
theorem ChartFamily.wMap_expC {lam : ι → ℝ} {N : ℕ} {β : ι → Metric X} {x₀ : X} {K₁ : Set E2}
    (h : ChartFamily lam (N + 1) β x₀ K₁) (hK₁ : IsCompact K₁)
    (hK₁t : K₁ ⊆ (extChartAt (𝓡 2) x₀).target) {U : Set E2} (hU : IsOpen U) (hUK : U ⊆ K₁)
    {ρ : ℝ} (hc : Confined β x₀ K₁ U ρ) :
    WMap lam N (fun _ ↦ U ×ˢ Metric.ball (0 : E2) ρ) fun i ↦ expC (β i) x₀ :=
  ((h.wMap_geo hK₁ hK₁t hU hUK hc).comp_index
    (fun i ↦ (i, ⟨1, zero_le_one, le_rfl⟩) : ι → ι × Icc (0 : ℝ) 1)).clm (.fst ℝ E2 E2)

/-! ### The exponential maps near the zero vector -/

/-- The differential of the exponential map at a zero vector, in the direction of the velocity. -/
theorem fderiv_expC_zero (g : Metric X) (x₀ : X) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (v : E2) : fderiv ℝ (expC g x₀) (z, 0) (0, v) = v := by
  have hdom0 : ∀ v, InDom g x₀ 0 (z, v) := fun v ↦ by
    unfold InDom
    rw [surfGeo_zero]
    exact (extChartAt (𝓡 2) (toW g x₀)).map_target (by rwa [extChartAt_toWithMetric_target])
  have hdom : InDom g x₀ 1 (z, 0) := by
    have h1 := surfGeo_eq_chartExp (S := WithMetric g) (toW g x₀) (q := (z, (0 : E2)))
      (by rwa [extChartAt_toWithMetric_target])
    have h0 := hdom0 0
    unfold InDom at h0 ⊢
    rw [h1] at h0 ⊢
    simpa using h0
  have hd : DifferentiableAt ℝ (expC g x₀) (z, (0 : E2)) :=
    ((contDiffAt_geoC g x₀ hz hdom).comp (z, (0 : E2))
      (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
  have h1 : HasDerivAt (fun s : ℝ ↦ (z, s • v)) ((0 : E2), v) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v)
    simpa using (hasDerivAt_const (0 : ℝ) z).prodMk this
  have h2 : HasDerivAt (fun s : ℝ ↦ expC g x₀ (z, s • v))
      (fderiv ℝ (expC g x₀) (z, 0) (0, v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (z, s • v)) (0 : ℝ)
      (by rw [zero_smul]; exact hd.hasFDerivAt) h1
  have h3 := (hasDerivAt_geoC g x₀ (q := (z, v)) hz (hdom0 v)
    (by rw [geoC_zero g x₀ hz]; exact hz)).1
  rw [velC_zero g x₀ hz] at h3
  have h4 : (fun s ↦ geoC g x₀ s (z, v)) = fun s ↦ expC g x₀ (z, s • v) :=
    funext fun s ↦ geoC_eq_expC g x₀ (q := (z, v)) hz s
  rw [h4] at h3
  exact h2.unique h3

/-- **The exponential maps are uniformly close to translations.** With bounds of weight `1` for
the derivatives of the metrics of order at most `4`, there is a radius `ρ' ≤ ρ` such that the
differential of `v ↦ exp_z v` is within `1 / 2` of the identity for `|v| < ρ'`. -/
theorem ChartFamily.exists_expC_near_id {β : ι → Metric X} {x₀ : X} {K₁ : Set E2}
    (h : ChartFamily (fun _ ↦ 1) 3 β x₀ K₁) (hK₁ : IsCompact K₁)
    (hK₁t : K₁ ⊆ (extChartAt (𝓡 2) x₀).target) {U : Set E2} (hU : IsOpen U) (hUK : U ⊆ K₁)
    {ρ : ℝ} (hρ : 0 < ρ) (hc : Confined β x₀ K₁ U ρ) :
    ∃ ρ' > 0, ρ' ≤ ρ ∧ ∀ i, ∀ z ∈ U, ∀ v ∈ Metric.ball (0 : E2) ρ',
      ‖(fderiv ℝ (expC (β i) x₀) (z, v)).comp (.inr ℝ E2 E2) - .id ℝ E2‖ ≤ 1 / 2 := by
  have hE := h.wMap_expC (N := 2) hK₁ hK₁t hU hUK hc
  obtain ⟨C, hC⟩ := hE.2 2 le_rfl
  set C' := |C| + 1
  refine ⟨min ρ (1 / (2 * C')), by positivity, min_le_left _ _, fun i z hz v hv ↦ ?_⟩
  have hv1 : ‖v‖ < ρ := (mem_ball_zero_iff.1 hv).trans_le (min_le_left _ _)
  have hv2 : ‖v‖ < 1 / (2 * C') := (mem_ball_zero_iff.1 hv).trans_le (min_le_right _ _)
  have hmv := (convex_ball (0 : E2) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w ↦ fderiv ℝ (expC (β i) x₀) (z, w))
    (f' := fun w ↦ (fderiv ℝ (fderiv ℝ (expC (β i) x₀)) (z, w)).comp (.inr ℝ E2 E2)) (C := C')
    (fun w hw ↦ by
      have h1 := ((hE.1 i (z, w) ⟨hz, hw⟩).fderiv_right (m := 1) (by simp)).differentiableAt
        one_ne_zero
      exact (HasFDerivAt.comp w (f := fun w ↦ (z, w)) h1.hasFDerivAt
        (hasFDerivAt_prodMk_right z w)).hasFDerivWithinAt)
    (fun w hw ↦ by
      have h1 := hC i (z, w) ⟨hz, hw⟩
      rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_zero, one_pow, mul_one] at h1
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h2 := ContinuousLinearMap.norm_inr_le_one ℝ E2 E2
      have h3 := norm_nonneg (fderiv ℝ (fderiv ℝ (expC (β i) x₀)) (z, w))
      have h4 := le_abs_self C
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ (expC (β i) x₀)) (z, w)‖ * 1 :=
            mul_le_mul_of_nonneg_left h2 h3
        _ ≤ C' := by rw [mul_one]; linarith)
    (Metric.mem_ball_self hρ) (mem_ball_zero_iff.2 hv1)
  rw [sub_zero] at hmv
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
  have h1 : ((fderiv ℝ (expC (β i) x₀) (z, v)).comp (.inr ℝ E2 E2) - .id ℝ E2) w =
      (fderiv ℝ (expC (β i) x₀) (z, v) - fderiv ℝ (expC (β i) x₀) (z, 0)) (0, w) := by
    simp [fderiv_expC_zero (β i) x₀ (hK₁t (hUK hz)) w]
  rw [h1]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h2 : ‖((0 : E2), w)‖ = ‖w‖ := by simp [Prod.norm_def]
  rw [h2]
  refine mul_le_mul_of_nonneg_right (hmv.trans ?_) (norm_nonneg _)
  have hC' : 0 < C' := by positivity
  calc C' * ‖v‖ ≤ C' * (1 / (2 * C')) := mul_le_mul_of_nonneg_left hv2.le hC'.le
    _ = 1 / 2 := by field_simp

/-- The exponential map of a point is injective with inverse of Lipschitz constant `2` where its
differential is within `1 / 2` of the identity. -/
theorem norm_sub_le_of_near_id {F : E2 → E2} {ρ : ℝ}
    (hd : ∀ v ∈ Metric.ball (0 : E2) ρ, ∃ F' : E2 →L[ℝ] E2, HasFDerivAt F F' v ∧
      ‖F' - .id ℝ E2‖ ≤ 1 / 2) {v w : E2} (hv : v ∈ Metric.ball (0 : E2) ρ)
    (hw : w ∈ Metric.ball (0 : E2) ρ) : ‖v - w‖ ≤ 2 * ‖F v - F w‖ := by
  choose! F' hF' hF'n using hd
  have hG : ∀ v ∈ Metric.ball (0 : E2) ρ, HasFDerivWithinAt (fun v ↦ F v - v)
      (F' v - .id ℝ E2) (Metric.ball (0 : E2) ρ) v := fun v hv ↦
    ((hF' v hv).fun_sub (hasFDerivAt_id v)).hasFDerivWithinAt
  have h : ‖(F v - v) - (F w - w)‖ ≤ 1 / 2 * ‖v - w‖ :=
    (convex_ball (0 : E2) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hG hF'n hw hv
  have h1 : v - w = (F v - F w) - ((F v - v) - (F w - w)) := by abel
  have h2 : ‖v - w‖ ≤ ‖F v - F w‖ + ‖(F v - v) - (F w - w)‖ := by
    conv_lhs => rw [h1]
    exact norm_sub_le _ _
  linarith

end HearSurface
