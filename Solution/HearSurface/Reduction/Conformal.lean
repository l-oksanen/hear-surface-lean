module

public import Solution.HearSurface.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartSectionTopology
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.FixedLocus
public import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The conformal class is a Baire space

The space of metrics on a closed surface is completely metrizable in the `C^∞` topology, and a
conformal class is closed in it. Hence a conformal class is a Baire space (§1.5 of the paper).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti Topology Filter Set TopologicalSpace
open scoped Manifold ContDiff TauCeti.MetricCInfty

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- The space of metrics on a closed surface is completely metrizable in the `C^∞` topology. -/
theorem isCompletelyMetrizableSpace_metric : IsCompletelyMetrizableSpace (Metric X) := by
  let e : X → Trivialization (symmetricBilinearMaps ℝ E² ℝ)
      (π (symmetricBilinearMaps ℝ E² ℝ)
        (fun x : X ↦ symmetricBilinearMaps ℝ (TangentSpace (𝓡 2) x) ℝ)) :=
    fun x ↦ trivializationAt _ _ x
  let U : X → Opens X := fun x ↦ ⟨(e x).baseSet, (e x).open_baseSet⟩
  have hU : ∀ x, (U x : Set X) ⊆ (e x).baseSet := fun _ ↦ subset_rfl
  have hcover : ∀ x, ∃ i, x ∈ U i := fun x ↦ ⟨x, mem_baseSet_trivializationAt _ _ x⟩
  have h := ContMDiffRiemannianMetric.chartCInftyTopology_eq_frameTopology (I := 𝓡 2)
    (M := X) e U hU hcover
  have := ContMDiffRiemannianMetric.isCompletelyMetrizableSpace_frameTopology (IB := 𝓡 2)
    (n := ∞) e U hU hcover
  change @IsCompletelyMetrizableSpace _ ContMDiffRiemannianMetric.chartCInftyTopology
  rw [h]
  exact this

/-- If `g` is pointwise proportional to `g₀`, then `g` is `g₀` times the quotient of the two metrics
on a vector `u` with `g₀ (u, u) > 0`. -/
theorem inner_eq_div_mul_of_proportional {g g₀ : Metric X} {x : X}
    (hg : ∀ u v w : TangentSpace (𝓡 2) x,
      g.inner x v w * g₀.inner x u u = g.inner x u u * g₀.inner x v w)
    {u : TangentSpace (𝓡 2) x} (hu : 0 < g₀.inner x u u) (v w : TangentSpace (𝓡 2) x) :
    g.inner x v w = g.inner x u u / g₀.inner x u u * g₀.inner x v w := by
  rw [div_mul_eq_mul_div, eq_div_iff hu.ne', hg u v w]

/-- The vector of the tangent space at `y` with coordinates `e` in the trivialization at `x₀`. -/
abbrev frameVec (x₀ y : X) (e : E²) : TangentSpace (𝓡 2) y :=
  (trivializationAt E² (TangentSpace (𝓡 2)) x₀).symm y e

theorem inner_frameVec (g : Metric X) {x₀ y : X} (hy : y ∈ (extChartAt (𝓡 2) x₀).source)
    (e : E²) :
    g.inner y (frameVec x₀ y e) (frameVec x₀ y e) =
      g.toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ y) e e := by
  rw [Manifold.ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply _ hy,
    ContMDiffRiemannianMetric.toNondegenerateMetric_apply]

theorem inner_frameVec_pos (g : Metric X) {x₀ y : X} (hy : y ∈ (extChartAt (𝓡 2) x₀).source)
    {e : E²} (he : e ≠ 0) : 0 < g.inner y (frameVec x₀ y e) (frameVec x₀ y e) := by
  rw [inner_frameVec g hy]
  exact ContMDiffRiemannianMetric.chartMetric_pos g ((extChartAt (𝓡 2) x₀).map_source hy) he

/-- A conformal class is closed in the `C^∞` topology. -/
theorem isClosed_conformalClass (g₀ : Metric X) : IsClosed g₀.conformalClass := by
  let P : Set (Metric X) := ⋂ (x : X) (u : TangentSpace (𝓡 2) x) (v : TangentSpace (𝓡 2) x)
    (w : TangentSpace (𝓡 2) x),
    {g | g.inner x v w * g₀.inner x u u = g.inner x u u * g₀.inner x v w}
  have hP : IsClosed P := by
    refine isClosed_iInter fun x ↦ isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
      isClosed_iInter fun w ↦ isClosed_eq ?_ ?_
    · exact (ContMDiffRiemannianMetric.continuous_inner_apply ⊤ x v w).mul continuous_const
    · exact (ContMDiffRiemannianMetric.continuous_inner_apply ⊤ x u u).mul continuous_const
  convert hP using 1
  ext g
  simp only [P, mem_iInter, mem_ofPred_eq]
  constructor
  · intro h x u v w
    obtain ⟨f, hf, hfpos, rfl⟩ := ContMDiffRiemannianMetric.mem_conformalClass_iff.1 h
    simp only [ContMDiffRiemannianMetric.rescale_inner]
    ring
  intro hg
  -- The conformal factor, read on a coordinate vector.
  let e₀ : E² := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by simp [e₀]
  let f : X → ℝ := fun y ↦ g.inner y (frameVec y y e₀) (frameVec y y e₀) /
    g₀.inner y (frameVec y y e₀) (frameVec y y e₀)
  have hpos (y : X) : 0 < g₀.inner y (frameVec y y e₀) (frameVec y y e₀) :=
    inner_frameVec_pos g₀ (mem_extChartAt_source y) he₀
  have hfpos (y : X) : 0 < f y :=
    div_pos (inner_frameVec_pos g (mem_extChartAt_source y) he₀) (hpos y)
  have hfeq (y : X) (v w : TangentSpace (𝓡 2) y) : g.inner y v w = f y * g₀.inner y v w :=
    inner_eq_div_mul_of_proportional (hg y) (hpos y) v w
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f := by
    intro x₀
    -- Near `x₀`, the factor is the quotient of the chart metrics at `x₀` on `e₀`.
    let A : Metric X → E² → ℝ := fun h z ↦ h.toNondegenerateMetric.chartMetric x₀ z e₀ e₀
    have hA (h : Metric X) : ContDiffAt ℝ ∞ (A h) (extChartAt (𝓡 2) x₀ x₀) := by
      have := ((h.toNondegenerateMetric.contDiffOn_chartMetric x₀).clm_apply
        (contDiffOn_const (c := e₀))).clm_apply (contDiffOn_const (c := e₀))
      exact this.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
    have hF : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞
        (fun y ↦ A g (extChartAt (𝓡 2) x₀ y) / A g₀ (extChartAt (𝓡 2) x₀ y)) x₀ :=
      ((hA g).comp_contMDiffAt (contMDiffAt_extChartAt)).div₀
        ((hA g₀).comp_contMDiffAt (contMDiffAt_extChartAt))
        (ContMDiffRiemannianMetric.chartMetric_pos g₀ (mem_extChartAt_target x₀) he₀).ne'
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) x₀] with y hy
    have hu := inner_frameVec_pos g₀ hy he₀
    simp only [A, ← inner_frameVec g hy, ← inner_frameVec g₀ hy]
    rw [hfeq y, mul_div_assoc, div_self hu.ne', mul_one]
  exact ContMDiffRiemannianMetric.mem_conformalClass_iff.2
    ⟨f, hf, hfpos, ContMDiffRiemannianMetric.ext fun y v w ↦ by
      rw [ContMDiffRiemannianMetric.rescale_inner, hfeq y v w]⟩

/-- **The conformal class is a Baire space** (§1.5): it is a closed subset of the completely
metrizable space of metrics. -/
theorem baireSpace_conformalClass' (g₀ : Metric X) : BaireSpace g₀.conformalClass := by
  have := isCompletelyMetrizableSpace_metric (X := X)
  have := (isClosed_conformalClass g₀).isCompletelyMetrizableSpace
  infer_instance

end HearSurface
