module

public import Solution.HearSurface.GeodesicLoop
public import Solution.HearSurface.LaplaceChart
public import Solution.HearSurface.Perimeters.UniformExp

/-!
# The geodesic flow in a chart

Let `S` be a closed surface with an installed metric `g`, and `x₀` a point of `S`.

* `chartGeo x₀ t (z, v)`: the point at time `t` of the geodesic with initial point of coordinates
  `z` and initial velocity of components `v`, read in the chart at `x₀`.
* `chartVel x₀ t (z, v)`: its velocity, read in the chart.
* `contDiffAt_chartGeo`, `contDiffAt_chartVel`: these maps are smooth in `(t, z, v)` while the
  geodesic is in the domain of the chart.
* `hasDerivAt_chartGeo`: the geodesic equation.
* `chartG_chartVel`: the speed is constant.
* `chartGeo_mem`: a slow geodesic stays in the chart up to the time `1`, with a bound that depends
  only on the ellipticity constants of the chart metric.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function Module
open CovariantDerivative
open scoped Manifold ContDiff TauCeti.MetricCInfty NNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S] [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S ↦ TangentSpace (𝓡 2) x)]

local instance instBundleOne : IsContMDiffRiemannianBundle (𝓡 2) 1 E2
    (fun x : S ↦ TangentSpace (𝓡 2) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The tangent vector with components `v` at the point with coordinates `z`. -/
def chartVec (x₀ : S) (q : E2 × E2) : TangentSpace (𝓡 2) ((extChartAt (𝓡 2) x₀).symm q.1) :=
  (trivializationAt E2 (TangentSpace (𝓡 2)) x₀).symm ((extChartAt (𝓡 2) x₀).symm q.1) q.2

/-- The geodesic with initial data of coordinates `(z, v)`, on the surface. -/
def surfGeo (x₀ : S) (t : ℝ) (q : E2 × E2) : S :=
  riemannianExp (𝓡 2) S ((extChartAt (𝓡 2) x₀).symm q.1) (t • chartVec x₀ q)

/-- The geodesic with initial data of coordinates `(z, v)`, read in the chart at `x₀`. -/
def chartGeo (x₀ : S) (t : ℝ) (q : E2 × E2) : E2 := extChartAt (𝓡 2) x₀ (surfGeo x₀ t q)

/-- The velocity of the geodesic with initial data of coordinates `(z, v)`, in the chart. -/
def chartVel (x₀ : S) (t : ℝ) (q : E2 × E2) : E2 := deriv (fun s ↦ chartGeo x₀ s q) t

section

variable (x₀ : S) {t : ℝ} {q : E2 × E2}

omit [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S ↦ TangentSpace (𝓡 2) x)] in
theorem symm_mem_baseSet {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    (extChartAt (𝓡 2) x₀).symm z ∈ (trivializationAt E2 (TangentSpace (𝓡 2)) x₀).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡 2)]
  exact (extChartAt (𝓡 2) x₀).map_target hz

omit [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S ↦ TangentSpace (𝓡 2) x)] in
theorem chartVec_smul (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) (t : ℝ) :
    chartVec x₀ (q.1, t • q.2) = t • chartVec x₀ q := by
  have hb := symm_mem_baseSet x₀ hq
  simp only [chartVec]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hb, ← Trivialization.symmL_apply (R := ℝ) _ hb,
    map_smul]

theorem surfGeo_eq_chartExp (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) (t : ℝ) :
    surfGeo x₀ t q = chartExp (𝓡 2) x₀ (q.1, t • q.2) := by
  have hb := symm_mem_baseSet x₀ hq
  have h : (trivializationAt E2 (TangentSpace (𝓡 2)) x₀).toOpenPartialHomeomorph.symm
      ((extChartAt (𝓡 2) x₀).symm q.1, t • q.2) =
      TotalSpace.mk' E2 ((extChartAt (𝓡 2) x₀).symm q.1) (chartVec x₀ (q.1, t • q.2)) :=
    ((trivializationAt E2 (TangentSpace (𝓡 2)) x₀).mk_symm hb _).symm
  unfold surfGeo chartExp bundleExp
  rw [h, chartVec_smul x₀ hq]

theorem surfGeo_zero (q : E2 × E2) : surfGeo x₀ 0 q = (extChartAt (𝓡 2) x₀).symm q.1 := by
  change riemannianExp (𝓡 2) S _ ((0 : ℝ) • chartVec x₀ q) = _
  rw [zero_smul]
  exact riemannianExp_zero _

theorem chartGeo_zero (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) : chartGeo x₀ 0 q = q.1 := by
  rw [chartGeo, surfGeo_zero, (extChartAt (𝓡 2) x₀).right_inv hq]

/-- The homogeneity of the geodesic flow. -/
theorem chartGeo_smul (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) (s t : ℝ) :
    chartGeo x₀ t (q.1, s • q.2) = chartGeo x₀ (t * s) q := by
  rw [chartGeo, chartGeo, surfGeo_eq_chartExp x₀ (q := (q.1, s • q.2)) hq,
    surfGeo_eq_chartExp x₀ hq, smul_smul]

theorem contMDiffAt_surfGeo (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ × (E2 × E2)) (𝓡 2) ∞ (fun p : ℝ × (E2 × E2) ↦ surfGeo x₀ p.1 p.2)
      (t, q) := by
  have ho : IsOpen {p : ℝ × (E2 × E2) | p.2.1 ∈ (extChartAt (𝓡 2) x₀).target} :=
    (isOpen_extChartAt_target x₀).preimage (continuous_fst.comp continuous_snd)
  have h1 : ContDiff ℝ ∞ fun p : ℝ × (E2 × E2) ↦ (p.2.1, p.1 • p.2.2) := by fun_prop
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × (E2 × E2)) (𝓡 2) ∞
      (fun p : ℝ × (E2 × E2) ↦ surfGeo x₀ p.1 p.2) {p | p.2.1 ∈ (extChartAt (𝓡 2) x₀).target} :=
    ((contMDiffOn_chartExp (I := 𝓡 2) x₀).comp h1.contMDiff.contMDiffOn
      fun p hp ↦ ⟨hp, mem_univ _⟩).congr fun p hp ↦ surfGeo_eq_chartExp x₀ hp p.1
  exact h2.contMDiffAt (ho.mem_nhds hq)

theorem contDiffAt_chartGeo (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target)
    (h : surfGeo x₀ t q ∈ (extChartAt (𝓡 2) x₀).source) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (E2 × E2) ↦ chartGeo x₀ p.1 p.2) (t, q) := by
  rw [← contMDiffAt_iff_contDiffAt]
  exact (contMDiffAt_extChartAt' (I := 𝓡 2) (x := x₀) (by simpa using h)).comp (t, q)
    (contMDiffAt_surfGeo x₀ hq t)

theorem eventually_surfGeo_mem (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target)
    (h : surfGeo x₀ t q ∈ (extChartAt (𝓡 2) x₀).source) :
    ∀ᶠ p : ℝ × (E2 × E2) in 𝓝 (t, q), p.2.1 ∈ (extChartAt (𝓡 2) x₀).target ∧
      surfGeo x₀ p.1 p.2 ∈ (extChartAt (𝓡 2) x₀).source := by
  have ho : IsOpen {p : ℝ × (E2 × E2) | p.2.1 ∈ (extChartAt (𝓡 2) x₀).target} :=
    (isOpen_extChartAt_target x₀).preimage (continuous_fst.comp continuous_snd)
  exact (show ∀ᶠ p : ℝ × (E2 × E2) in 𝓝 (t, q), p.2.1 ∈ (extChartAt (𝓡 2) x₀).target from
    ho.mem_nhds hq).and ((contMDiffAt_surfGeo x₀ hq t).continuousAt.eventually
      ((isOpen_extChartAt_source x₀).mem_nhds h))

theorem contDiffAt_chartVel (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target)
    (h : surfGeo x₀ t q ∈ (extChartAt (𝓡 2) x₀).source) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (E2 × E2) ↦ chartVel x₀ p.1 p.2) (t, q) := by
  have h1 := ((contDiffAt_chartGeo x₀ hq h).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((1 : ℝ), (0 : E2 × E2))))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_surfGeo_mem x₀ hq h] with p hp
  have h2 : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : E2 × E2)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, p.2)) p.1
    ((contDiffAt_chartGeo x₀ hp.1 hp.2).differentiableAt (by simp)).hasFDerivAt h2).deriv

variable (g : Metric S) (hg : ∀ x (v w : TangentSpace (𝓡 2) x), g.inner x v w = inner ℝ v w)

theorem isGeodesicCurve_surfGeo (q : E2 × E2) : IsGeodesicCurve (𝓡 2) (fun t ↦ surfGeo x₀ t q) := by
  exact isGeodesicCurve_riemannianExp_smul _ _

theorem chartVel_eq_chartVelocity (h : surfGeo x₀ t q ∈ (extChartAt (𝓡 2) x₀).source) :
    chartVel x₀ t q = chartVelocity (fun t ↦ surfGeo x₀ t q) x₀ t := by
  exact (hasDerivAt_extChartAt_comp_geodesic (isGeodesicCurve_surfGeo x₀ q) x₀ h).1.deriv

include hg in
/-- **The geodesic equation in the chart.** -/
theorem hasDerivAt_chartGeo (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target)
    (h : surfGeo x₀ t q ∈ (extChartAt (𝓡 2) x₀).source) :
    HasDerivAt (fun s ↦ chartGeo x₀ s q) (chartVel x₀ t q) t ∧
      HasDerivAt (fun s ↦ chartVel x₀ s q)
        (-christoffelSecondKind (chartG g x₀) (chartGeo x₀ t q) (chartVel x₀ t q)
          (chartVel x₀ t q)) t := by
  have hγ := isGeodesicCurve_surfGeo x₀ q
  obtain ⟨h1, h2⟩ := hasDerivAt_extChartAt_comp_geodesic hγ x₀ h
  have hLC : g.toNondegenerateMetric.IsLeviCivitaConnection (leviCivitaConnection (𝓡 2) S) :=
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
      fun x v w ↦ (g.toNondegenerateMetric_apply x v w).trans (hg x v w)).2
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 2))
  rw [hLC.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ E2) (by simp) h
      (by simp), ← chartVel_eq_chartVelocity x₀ h] at h2
  rw [← chartVel_eq_chartVelocity x₀ h] at h1
  refine ⟨h1, h2.congr_of_eventuallyEq ?_⟩
  have hev : ∀ᶠ s in 𝓝 t, surfGeo x₀ s q ∈ (extChartAt (𝓡 2) x₀).source :=
    ((Continuous.prodMk_left q).continuousAt.eventually (eventually_surfGeo_mem x₀ hq h)).mono
      fun s hs ↦ hs.2
  filter_upwards [hev] with s hs
  exact chartVel_eq_chartVelocity x₀ hs

theorem chartVel_zero (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) : chartVel x₀ 0 q = q.2 := by
  have hs : surfGeo x₀ 0 q ∈ (extChartAt (𝓡 2) x₀).source := by
    rw [surfGeo_zero]; exact (extChartAt (𝓡 2) x₀).map_target hq
  have hb := symm_mem_baseSet x₀ hq
  rw [chartVel_eq_chartVelocity x₀ hs]
  have hv : curveVelocity (𝓡 2) (fun t ↦ surfGeo x₀ t q) 0 = (chartVec x₀ q : E2) :=
    curveVelocity_riemannianExp_smul_zero _ _
  have key : ∀ p : S, p = (extChartAt (𝓡 2) x₀).symm q.1 →
      tangentCoordChange (𝓡 2) p x₀ p (chartVec x₀ q : E2) = q.2 := by
    rintro p rfl
    refine (TangentBundle.trivializationAt_snd_eq_tangentCoordChange (I := 𝓡 2)
      (x := x₀) (y := (extChartAt (𝓡 2) x₀).symm q.1) (chartVec x₀ q)).symm.trans ?_
    have := (trivializationAt E2 (TangentSpace (𝓡 2)) x₀).apply_mk_symm hb q.2
    exact congrArg Prod.snd this
  unfold chartVelocity
  rw [hv]
  exact key _ (surfGeo_zero x₀ q)

include hg in
/-- **The speed is constant.** -/
theorem chartG_chartVel (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target)
    (h : surfGeo x₀ t q ∈ (extChartAt (𝓡 2) x₀).source) :
    chartG g x₀ (chartGeo x₀ t q) (chartVel x₀ t q) (chartVel x₀ t q) =
      chartG g x₀ q.1 q.2 q.2 := by
  have hγ := isGeodesicCurve_surfGeo x₀ q
  have hs : surfGeo x₀ 0 q ∈ (extChartAt (𝓡 2) x₀).source := by
    rw [surfGeo_zero]; exact (extChartAt (𝓡 2) x₀).map_target hq
  have hspeed : ∀ t, ‖curveVelocity (𝓡 2) (fun t ↦ surfGeo x₀ t q) t‖ =
      ‖curveVelocity (𝓡 2) (fun t ↦ surfGeo x₀ t q) 0‖ := fun t ↦ by
    have := (isGeodesicCurveOn_univ.2 hγ).norm_curveVelocityWithin_eq isPreconnected_univ
      (mem_univ t) (mem_univ 0)
    simpa only [curveVelocityWithin_univ] using this
  have hG : ∀ t, surfGeo x₀ t q ∈ (extChartAt (𝓡 2) x₀).source →
      chartG g x₀ (chartGeo x₀ t q) (chartVel x₀ t q) (chartVel x₀ t q) =
        ‖curveVelocity (𝓡 2) (fun t ↦ surfGeo x₀ t q) 0‖ ^ 2 := by
    intro t ht
    have h := g.toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt ht
      (curveVelocity (𝓡 2) (fun t ↦ surfGeo x₀ t q) t)
      (curveVelocity (𝓡 2) (fun t ↦ surfGeo x₀ t q) t)
    have hb : surfGeo x₀ t q ∈ (trivializationAt E2 (TangentSpace (𝓡 2)) x₀).baseSet := by
      simpa using ht
    have hcl : (trivializationAt E2 (TangentSpace (𝓡 2)) x₀).continuousLinearMapAt ℝ
        (surfGeo x₀ t q) (curveVelocity (𝓡 2) (fun t ↦ surfGeo x₀ t q) t) = chartVel x₀ t q := by
      rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hb,
        chartVel_eq_chartVelocity x₀ ht]
      exact TangentBundle.trivializationAt_snd_eq_tangentCoordChange _
    rw [hcl, ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hg,
      real_inner_self_eq_norm_sq, hspeed] at h
    exact h.symm
  rw [hG t h, ← hG 0 hs, chartGeo_zero x₀ hq, chartVel_zero x₀ hq]

include hg in
/-- **A slow geodesic stays in the chart.** Let the chart metric satisfy
`a ‖v‖² ≤ G(v, v) ≤ Λ ‖v‖²` on the compact set `K₁`, which contains the ball of radius `δ` about
`z`. If `M = √(Λ / a) ‖v‖ < δ`, then the geodesic with initial data `(z, v)` stays in `K₁` for
`0 ≤ t ≤ 1`, and its velocity in the chart is at most `M`. -/
theorem chartGeo_mem {K₁ : Set E2} (hK₁ : IsCompact K₁)
    (hK₁t : K₁ ⊆ (extChartAt (𝓡 2) x₀).target) {a L δ : ℝ} (ha : 0 < a)
    (hlow : ∀ y ∈ K₁, ∀ v, a * ‖v‖ ^ 2 ≤ chartG g x₀ y v v)
    (hup : ∀ y ∈ K₁, ∀ v, chartG g x₀ y v v ≤ L * ‖v‖ ^ 2)
    (hball : Metric.ball q.1 δ ⊆ K₁) (hv : √(L / a) * ‖q.2‖ < δ) :
    ∀ t ∈ Icc (0 : ℝ) 1, surfGeo x₀ t q ∈ (extChartAt (𝓡 2) x₀).source ∧
      chartGeo x₀ t q ∈ K₁ ∧ ‖chartGeo x₀ t q - q.1‖ ≤ √(L / a) * ‖q.2‖ * t ∧
      ‖chartVel x₀ t q‖ ≤ √(L / a) * ‖q.2‖ := by
  set M := √(L / a) * ‖q.2‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have hδ : 0 < δ := hM0.trans_lt hv
  have hq1 : q.1 ∈ K₁ := hball (Metric.mem_ball_self hδ)
  have hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target := hK₁t hq1
  have hγc : Continuous fun t ↦ surfGeo x₀ t q := continuous_iff_continuousAt.2 fun t ↦
    (contMDiffAt_surfGeo x₀ hq t).continuousAt.comp (f := fun s : ℝ ↦ (s, q))
      (Continuous.prodMk_left q).continuousAt
  have hvel : ∀ t, surfGeo x₀ t q ∈ (extChartAt (𝓡 2) x₀).source → chartGeo x₀ t q ∈ K₁ →
      ‖chartVel x₀ t q‖ ≤ M := by
    intro t h1 h2
    have h3 := (hlow _ h2 (chartVel x₀ t q)).trans
      ((chartG_chartVel x₀ g hg hq h1).le.trans (hup _ hq1 q.2))
    have h4 : ‖chartVel x₀ t q‖ ^ 2 ≤ L / a * ‖q.2‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
    rw [hM, ← Real.sqrt_sq (norm_nonneg q.2), ← Real.sqrt_mul' _ (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le h4
  set C := (extChartAt (𝓡 2) x₀).symm '' K₁ with hC
  have hCc : IsClosed C :=
    (hK₁.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hK₁t)).isClosed
  have hCm : ∀ y, y ∈ C ↔ y ∈ (extChartAt (𝓡 2) x₀).source ∧ extChartAt (𝓡 2) x₀ y ∈ K₁ := by
    intro y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(extChartAt (𝓡 2) x₀).map_target (hK₁t hz), by
        rwa [(extChartAt (𝓡 2) x₀).right_inv (hK₁t hz)]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, (extChartAt (𝓡 2) x₀).left_inv h1⟩
  set s : Set ℝ := {t | surfGeo x₀ t q ∈ C ∧ ‖chartGeo x₀ t q - q.1‖ ≤ M * t} with hs
  have hcont : ContinuousOn (fun t ↦ chartGeo x₀ t q) ((fun t ↦ surfGeo x₀ t q) ⁻¹' C) :=
    (continuousOn_extChartAt x₀).comp hγc.continuousOn fun t ht ↦ ((hCm _).1 ht).1
  have hsc : IsClosed s := by
    have h1 : ContinuousOn (fun t ↦ ‖chartGeo x₀ t q - q.1‖ - M * t)
        ((fun t ↦ surfGeo x₀ t q) ⁻¹' C) :=
      ((hcont.sub continuousOn_const).norm).sub (by fun_prop)
    have h2 := h1.preimage_isClosed_of_isClosed (hCc.preimage hγc) (isClosed_Iic (a := (0 : ℝ)))
    convert h2 using 1
    ext t
    simp [hs]
  have hsub : Icc (0 : ℝ) 1 ⊆ s := by
    refine (hsc.inter isClosed_Icc).Icc_subset_of_forall_exists_gt ?_ ?_
    · refine ⟨?_, ?_⟩
      · rw [hCm, surfGeo_zero]
        exact ⟨(extChartAt (𝓡 2) x₀).map_target hq, by
          rwa [(extChartAt (𝓡 2) x₀).right_inv hq]⟩
      · rw [chartGeo_zero x₀ hq]; simp
    · rintro t ⟨⟨ht1, ht2⟩, ht0, ht1'⟩ y hy
      have hsrc := ((hCm _).1 ht1).1
      -- near `t` the geodesic stays in `K₁`
      have hlt : chartGeo x₀ t q ∈ Metric.ball q.1 δ := by
        rw [mem_ball_iff_norm]
        exact ht2.trans_lt ((mul_le_of_le_one_right hM0 ht1'.le).trans_lt hv)
      have hev : ∀ᶠ r in 𝓝 t, surfGeo x₀ r q ∈ (extChartAt (𝓡 2) x₀).source ∧
          chartGeo x₀ r q ∈ K₁ := by
        have h1 : ∀ᶠ r in 𝓝 t, surfGeo x₀ r q ∈ (extChartAt (𝓡 2) x₀).source :=
          hγc.continuousAt.eventually ((isOpen_extChartAt_source x₀).mem_nhds hsrc)
        have h2 : ContinuousAt (fun r ↦ chartGeo x₀ r q) t :=
          ((contDiffAt_chartGeo x₀ hq hsrc).continuousAt).comp (f := fun s : ℝ ↦ (s, q))
            (Continuous.prodMk_left q).continuousAt
        exact h1.and ((h2.eventually (Metric.isOpen_ball.mem_nhds hlt)).mono fun r hr ↦ hball hr)
      obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1 hev
      set r := min (t + ε / 2) y
      have hty : t < y := hy
      have hrt : t < r := lt_min (by linarith) hty
      have hin : ∀ u ∈ Icc t r, u ∈ Metric.ball t ε := fun u hu ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
        have := hu.2.trans (min_le_left _ _)
        linarith
      refine ⟨r, ⟨(hCm _).2 (hεb r (hin r ⟨hrt.le, le_rfl⟩)), ?_⟩, hrt, min_le_right _ _⟩
      have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u ↦ chartGeo x₀ u q)
        (f' := fun u ↦ chartVel x₀ u q) (C := M) (a := t) (b := r)
        (fun u hu ↦ (hasDerivAt_chartGeo x₀ g hg hq (hεb u (hin u hu)).1).1.hasDerivWithinAt)
        (fun u hu ↦ hvel u (hεb u (hin u (Ico_subset_Icc_self hu))).1
          (hεb u (hin u (Ico_subset_Icc_self hu))).2) r ⟨hrt.le, le_rfl⟩
      calc ‖chartGeo x₀ r q - q.1‖
          ≤ ‖chartGeo x₀ r q - chartGeo x₀ t q‖ + ‖chartGeo x₀ t q - q.1‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ M * (r - t) + M * t := add_le_add h1 ht2
        _ = M * r := by ring
  intro t ht
  obtain ⟨h1, h2⟩ := hsub ht
  obtain ⟨h3, h4⟩ := (hCm _).1 h1
  exact ⟨h3, h4, h2, hvel t h3 h4⟩

end

end HearSurface
