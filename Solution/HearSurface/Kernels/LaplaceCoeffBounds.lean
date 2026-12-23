module

public import Solution.HearSurface.Kernels.ChartBounds
public import Solution.HearSurface.LaplaceChart

/-!
# Bounds of the coefficients of the Laplacian in a chart

For a family of metrics with the bounds (16), the coefficients `b^{ij}` and `β^k` of the Laplacian
in a chart have derivatives of order `a` bounded by `C h^{-σa}` on every compact subset of the
chart target (`ChartFamily.lapCoeff2_wBd`, `ChartFamily.lapCoeff1_wBd`). The coefficients are fixed
smooth functions of the metric and its first derivatives. The values of the metric stay in a compact
set of invertible bilinear forms.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance instNACGDualLB : NormedAddCommGroup (E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSDualLB : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNACGBilinLB : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinLB : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNACGTriLB : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSTriLB : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The bilinear forms of norm at most `M` that are bounded below by `c ‖v‖²`. -/
def ellForms (c M : ℝ) : Set (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  {A | ‖A‖ ≤ M ∧ ∀ v, c * ‖v‖ ^ 2 ≤ A v v}

theorem isCompact_ellForms (c M : ℝ) : IsCompact (ellForms c M) := by
  have h1 : IsClosed (ellForms c M) := by
    have h0 : IsClosed {A : E2 →L[ℝ] E2 →L[ℝ] ℝ | ‖A‖ ≤ M} :=
      isClosed_le continuous_norm continuous_const
    suffices h1 : IsClosed {A : E2 →L[ℝ] E2 →L[ℝ] ℝ | ∀ v, c * ‖v‖ ^ 2 ≤ A v v} from h0.inter h1
    have : {A : E2 →L[ℝ] E2 →L[ℝ] ℝ | ∀ v, c * ‖v‖ ^ 2 ≤ A v v} =
        ⋂ v, {A | c * ‖v‖ ^ 2 ≤ A v v} := by ext; simp
    rw [this]
    refine isClosed_iInter fun v ↦ isClosed_le continuous_const ?_
    exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (ContinuousLinearMap.apply ℝ (E2 →L[ℝ] ℝ) v).continuous
  exact (isCompact_closedBall (0 : E2 →L[ℝ] E2 →L[ℝ] ℝ) M).of_isClosed_subset h1 fun A hA ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hA.1

theorem isInvertible_of_mem_ellForms {c M : ℝ} (hc : 0 < c) {A : E2 →L[ℝ] E2 →L[ℝ] ℝ}
    (hA : A ∈ ellForms c M) : A.IsInvertible := by
  refine ContinuousLinearMap.isInvertible_of_separatingLeft fun v hv ↦ ?_
  have h1 := hA.2 v
  have h2 : A v v = 0 := hv v
  rw [h2] at h1
  have h3 : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))

variable {ι : Type} {lam : ι → ℝ} {N : ℕ} {β : ι → Metric X} {x₀ : X} {K : Set E2}

/-- The bounds of the coefficients `b^{ij}`. -/
theorem ChartFamily.lapCoeff2_wBd (h : ChartFamily lam N β x₀ K) (i j : Fin 2) :
    WBd lam N 0 (fun _ ↦ K) fun p ↦ lapCoeff2 (β p) x₀ i j := by
  obtain ⟨c, hc, hell⟩ := h.elliptic
  obtain ⟨M, hM⟩ := h.metric.exists_bound
  exact (h.metric.wBd h.one_le).fixed_comp h.one_le isOpen_setOf_isInvertible_bilin
    (contDiffOn_invCoeff i j) (isCompact_ellForms c M)
    (fun A hA ↦ isInvertible_of_mem_ellForms hc hA) fun p z hz ↦ ⟨hM p z hz, hell p z hz⟩

/-- The bounds of the coefficients `β^k`. -/
theorem ChartFamily.lapCoeff1_wBd (h : ChartFamily lam N β x₀ K) (k : Fin 2) :
    WBd lam N 0 (fun _ ↦ K) fun p ↦ lapCoeff1 (β p) x₀ k := by
  obtain ⟨c, hc, hell⟩ := h.elliptic
  obtain ⟨M, hM⟩ := h.metric.exists_bound
  obtain ⟨M', hM'⟩ := h.deriv.exists_bound
  have h1 := ((h.metric.prodMk h.one_le h.deriv).wBd h.one_le).fixed_comp h.one_le
    (U := {p : (E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) | p.1.IsInvertible})
    (isOpen_setOf_isInvertible_bilin.preimage continuous_fst)
    (contDiffOn_jetCoeff k) ((isCompact_ellForms c M).prod
      (isCompact_closedBall (0 : E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) M'))
    (fun A hA ↦ isInvertible_of_mem_ellForms hc hA.1)
    fun p z hz ↦ ⟨⟨hM p z hz, hell p z hz⟩, by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hM' p z hz⟩
  refine h1.congr fun p z _ ↦ Eventually.of_forall fun y ↦ ?_
  rw [lapCoeff1_eq_jetCoeff]
  rfl

end HearSurface
