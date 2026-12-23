module

public import Solution.HearSurface.HeatBound
public import Solution.HearSurface.HeatInvariants.Basic
public import Solution.HearSurface.Kernels
public import Solution.HearSurface.Kernels.Traces
public import Solution.HearSurface.Perimeters.Distance

/-!
# The segments of conformal factors

The factors `ρ_s = ρ₀ + s (ρ₁ - ρ₀)` between two factors of a comparison class, and the integral
`∫ f U_m[ρ b](x, x) dA_b` of the variation of the heat invariants.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- The factor `ρ_s = ρ₀ + s (ρ₁ - ρ₀)`. -/
def segFactor (ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯) (s : ℝ) : C^∞⟮𝓡 2, Y; ℝ⟯ := ρ₀ + s • (ρ₁ - ρ₀)

omit [IsClosedSurface Y] in
theorem segFactor_apply (ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯) (s : ℝ) (y : Y) :
    segFactor ρ₀ ρ₁ s y = ρ₀ y + s * (ρ₁ y - ρ₀ y) := rfl

omit [IsClosedSurface Y] in
theorem segFactor_zero (ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯) : segFactor ρ₀ ρ₁ 0 = ρ₀ := by
  ext y; simp [segFactor_apply]

omit [IsClosedSurface Y] in
theorem segFactor_one (ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯) : segFactor ρ₀ ρ₁ 1 = ρ₁ := by
  ext y; simp [segFactor_apply]

omit [IsClosedSurface Y] in
theorem segFactor_pos {ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯} (h₀ : ∀ y, 0 < ρ₀ y) (h₁ : ∀ y, 0 < ρ₁ y) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (y : Y) : 0 < segFactor ρ₀ ρ₁ s y := by
  rw [segFactor_apply]
  have e : ρ₀ y + s * (ρ₁ y - ρ₀ y) = (1 - s) * ρ₀ y + s * ρ₁ y := by ring
  rw [e]
  rcases eq_or_lt_of_le hs.1 with rfl | h
  · simpa using h₀ y
  · have := mul_nonneg (sub_nonneg.2 hs.2) (h₀ y).le
    have := mul_pos h (h₁ y)
    linarith

/-- The factors of a comparison class form a convex set. -/
theorem ComparisonData.IsFactor.segFactor {G : ComparisonData Y} {ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯}
    (h₀ : G.IsFactor ρ₀) (h₁ : G.IsFactor ρ₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    G.IsFactor (HearSurface.segFactor ρ₀ ρ₁ s) := by
  have hs' : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have e : ∀ y, HearSurface.segFactor ρ₀ ρ₁ s y = (1 - s) * ρ₀ y + s * ρ₁ y := fun y ↦ by
    rw [segFactor_apply]; ring
  refine ⟨(HearSurface.segFactor ρ₀ ρ₁ s).contMDiff, fun y ↦ ?_, fun y y' ↦ ?_⟩
  · rw [e]
    obtain ⟨a, b⟩ := h₀.2.1 y
    obtain ⟨c, d⟩ := h₁.2.1 y
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left a hs', mul_le_mul_of_nonneg_left c hs.1]
    · nlinarith [mul_le_mul_of_nonneg_left b hs', mul_le_mul_of_nonneg_left d hs.1]
  · rw [e, e]
    have a := mul_le_mul_of_nonneg_left (h₀.2.2 y y') hs'
    have b := mul_le_mul_of_nonneg_left (h₁.2.2 y y') hs.1
    calc |(1 - s) * ρ₀ y + s * ρ₁ y - ((1 - s) * ρ₀ y' + s * ρ₁ y')|
        = |(1 - s) * (ρ₀ y - ρ₀ y') + s * (ρ₁ y - ρ₁ y')| := by congr 1; ring
      _ ≤ |(1 - s) * (ρ₀ y - ρ₀ y')| + |s * (ρ₁ y - ρ₁ y')| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs', abs_of_nonneg hs.1]
        linarith

/-- The integral `∫ f U_m(x, x) dA_b` for the transport coefficients `U_m` of `ρ b`. -/
def varTerm (b : Metric Y) (ρ f : C^∞⟮𝓡 2, Y; ℝ⟯) (m : ℕ) : ℝ :=
  ∫ x : WithMetric b, f x.ofWithMetric *
    transportX (conformal b ρ) m x.ofWithMetric x.ofWithMetric ∂(vol b)

theorem conformal_of_pos (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) (h : ∀ y, 0 < ρ y) :
    conformal b ρ = b.rescale ρ ρ.contMDiff h := by
  unfold conformal
  exact dite_eq_left_of_eq_true (eq_true ⟨ρ.contMDiff, h⟩)

end HearSurface
