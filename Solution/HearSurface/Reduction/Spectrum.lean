module

public import Solution.HearSurface.Reduction.Comparison
public import Solution.HearSurface.Spectral.Continuity

/-!
# Continuity of the spectrum

Limits of isospectral pairs are isospectral: this is the continuity of the eigenvalues used in
item 1 of Lemma 5. Each eigenvalue `λ_i` is continuous in the metric
(`HearSurface.continuous_eigenvalue`), and two metrics are isospectral exactly if they have the
same eigenvalue sequence (`HearSurface.isospectral_iff_eigenvalue_eq`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Topology Filter
open scoped TauCeti.MetricCInfty

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- **Continuity of the spectrum** (min–max): limits of isospectral pairs are isospectral. -/
theorem isospectral_of_tendsto' {g : ℕ → Metric X} {γ : ℕ → Metric Y} {gl : Metric X}
    {γl : Metric Y} (hg : Tendsto g atTop (𝓝 gl)) (hγ : Tendsto γ atTop (𝓝 γl))
    (h : ∀ i, Isospectral (g i) (γ i)) : Isospectral gl γl := by
  rw [isospectral_iff_eigenvalue_eq]
  funext k
  have h₁ := ((continuous_eigenvalue (X := X) k).tendsto gl).comp hg
  have h₂ := ((continuous_eigenvalue (X := Y) k).tendsto γl).comp hγ
  refine tendsto_nhds_unique h₁ (h₂.congr fun n ↦ ?_)
  simp only [Function.comp_apply, (isospectral_iff_eigenvalue_eq _ _).1 (h n)]

end HearSurface
