module

public import Solution.HearSurface.Perimeters.Basic

/-!
# Basic facts on the Riemannian distance of a metric on a closed surface

The distance `gdist g` is finite, symmetric, satisfies the triangle inequality, vanishes only on
the diagonal and is continuous.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal

section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

variable (g : Metric X)

theorem riemannianEDist_pt_ne_top (x y : X) :
    riemannianEDist (𝓡 2) (pt g x) (pt g y) ≠ ⊤ :=
  riemannianEDist_ne_top (𝓡 2) _ _

theorem ofReal_gdist (x y : X) :
    ENNReal.ofReal (gdist g x y) = riemannianEDist (𝓡 2) (pt g x) (pt g y) :=
  ENNReal.ofReal_toReal (riemannianEDist_pt_ne_top g x y)

theorem gdist_nonneg (x y : X) : 0 ≤ gdist g x y := ENNReal.toReal_nonneg

theorem gdist_comm (x y : X) : gdist g x y = gdist g y x := by
  simp only [gdist, riemannianEDist_comm]

@[simp] theorem gdist_self (x : X) : gdist g x x = 0 := by
  simp [gdist, riemannianEDist_self]

theorem gdist_triangle (x y z : X) : gdist g x z ≤ gdist g x y + gdist g y z := by
  simp only [gdist]
  rw [← ENNReal.toReal_add (riemannianEDist_pt_ne_top g x y) (riemannianEDist_pt_ne_top g y z)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨riemannianEDist_pt_ne_top g x y,
    riemannianEDist_pt_ne_top g y z⟩) riemannianEDist_triangle

theorem gdist_eq_zero {x y : X} : gdist g x y = 0 ↔ x = y := by
  simp only [gdist, ENNReal.toReal_eq_zero_iff, riemannianEDist_pt_ne_top, or_false,
    riemannianEDist_eq_zero, WithMetric.toWithMetric_inj]

theorem gdist_pos {x y : X} : 0 < gdist g x y ↔ x ≠ y := by
  rw [(gdist_nonneg g x y).lt_iff_ne, ne_comm, Ne, gdist_eq_zero]

/-- The distance of `g` is continuous. -/
theorem continuous_gdist : Continuous fun p : X × X ↦ gdist g p.1 p.2 := by
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  have h : Continuous fun p : X × X ↦ edist (pt g p.1) (pt g p.2) :=
    continuous_edist.comp ((WithMetric.continuous_toWithMetric (g := g)).prodMap
      (WithMetric.continuous_toWithMetric (g := g)))
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  have hp : edist (pt g p.1) (pt g p.2) ≠ ⊤ := riemannianEDist_pt_ne_top g p.1 p.2
  exact (ENNReal.continuousAt_toReal hp).comp (f := fun p : X × X ↦ edist (pt g p.1) (pt g p.2))
    h.continuousAt

theorem continuous_gdist_left (x : X) : Continuous fun y ↦ gdist g x y :=
  (continuous_gdist g).comp (continuous_const.prodMk continuous_id)

theorem isOpen_ball (x : X) (r : ℝ) : IsOpen {y | gdist g x y < r} :=
  isOpen_lt (continuous_gdist_left g x) continuous_const

theorem ball_mem_nhds (x : X) {r : ℝ} (hr : 0 < r) : {y | gdist g x y < r} ∈ 𝓝 x :=
  (isOpen_ball g x r).mem_nhds (by simpa using hr)

end

end HearSurface
