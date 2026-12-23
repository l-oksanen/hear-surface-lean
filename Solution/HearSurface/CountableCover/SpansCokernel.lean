module

public import Solution.HearSurface.CountableCover.SliceFamily

/-!
# Tensors that span the cokernel of the linear slice equation

Let `b` be a smooth metric on a closed surface `Y`. `SpansCokernel b q` says that the smooth
symmetric tensors `q₁, …, q_m` span a complement of the tensors `L_Z b + λ b`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function
open scoped Manifold ContDiff TauCeti.MetricCInfty

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- Every smooth symmetric tensor is `L_Z b + λ b + ∑ cᵢ qᵢ` for a smooth vector field `Z`, a
smooth function `λ` and real numbers `cᵢ`. -/
def SpansCokernel (b : Metric Y) {m : ℕ} (q : Fin m → SymTensor Y) : Prop :=
  ∀ h : SymTensor Y, ∃ (Z : SmoothField Y) (l : C^∞⟮𝓡 2, Y; ℝ⟯) (c : Fin m → ℝ), ∀ x v w,
    h.form x v w = b.lieDerivative Z x v w + l x * b.inner x v w + ∑ i, c i * (q i).form x v w

end HearSurface
