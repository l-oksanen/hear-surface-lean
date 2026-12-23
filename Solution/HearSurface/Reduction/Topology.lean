module

public import Solution.HearSurface.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Topology

/-!
# The topology of the space of metrics

The `C^∞` topology on the metrics of a closed surface is second countable and metrizable
(§1.2 of the paper).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- Finitely many chart domains cover a closed surface. -/
theorem exists_finite_chart_cover :
    ∃ S : Set Y, S.Finite ∧ ∀ y, ∃ x ∈ S, y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : Y ↦ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source)
    (fun x ↦ (chartAt _ x).open_source) (fun y _ ↦ mem_iUnion.2 ⟨y, mem_chart_source _ y⟩)
  refine ⟨s, s.finite_toSet, fun y ↦ ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hs (mem_univ y))
  exact ⟨x, hx, hy⟩

/-- The `C^∞` topology on `Met(Y)` is second countable and regular. -/
local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- The `C^∞` topology on `Met(Y)` is second countable and regular. -/
theorem secondCountable_regular_metric :
    SecondCountableTopology (Metric Y) ∧ RegularSpace (Metric Y) := by
  obtain ⟨S, hSf, hS⟩ := exists_finite_chart_cover (Y := Y)
  let : NormedAddCommGroup (E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E² →L[ℝ] E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E² →L[ℝ] E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have h := ContMDiffRiemannianMetric.chartCkTopology_eq_induced (I := 𝓡 2) (M := Y) ⊤ hS
  have : Countable S := hSf.countable.to_subtype
  have hV (m : ℕ) : SecondCountableTopology (E² [×m]→L[ℝ] (E² →L[ℝ] E² →L[ℝ] ℝ)) := by
    induction m with
    | zero =>
      exact (continuousMultilinearCurryFin0 ℝ E² (E² →L[ℝ] E² →L[ℝ] ℝ)).toHomeomorph
        |>.secondCountableTopology
    | succ m ih =>
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E²)
        (E² →L[ℝ] E² →L[ℝ] ℝ)).toHomeomorph.secondCountableTopology
  have hC (x : S) (m : {m : ℕ // (m : ℕ∞) ≤ ⊤}) :
      SecondCountableTopology C((extChartAt (𝓡 2) (x : Y)).target,
        E² [×m]→L[ℝ] (E² →L[ℝ] E² →L[ℝ] ℝ)) := by
    have := (isOpen_extChartAt_target (I := 𝓡 2) (x : Y)).locallyCompactSpace
    have := hV m
    exact ContinuousMap.instSecondCountableTopology
  have hR (x : S) (m : {m : ℕ // (m : ℕ∞) ≤ ⊤}) :
      RegularSpace C((extChartAt (𝓡 2) (x : Y)).target,
        E² [×m]→L[ℝ] (E² →L[ℝ] E² →L[ℝ] ℝ)) := inferInstance
  constructor
  · change @SecondCountableTopology _ (ContMDiffRiemannianMetric.chartCkTopology ⊤)
    rw [h]
    exact TopologicalSpace.secondCountableTopology_induced _ _ _
  · change @RegularSpace _ (ContMDiffRiemannianMetric.chartCkTopology ⊤)
    rw [h]
    exact regularSpace_induced _

/-- The `C^∞` topology on `Met(Y)` is metrizable. -/
theorem metrizableSpace_metric : TopologicalSpace.MetrizableSpace (Metric Y) := by
  have := (secondCountable_regular_metric (Y := Y)).1
  have := (secondCountable_regular_metric (Y := Y)).2
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable _

end HearSurface
