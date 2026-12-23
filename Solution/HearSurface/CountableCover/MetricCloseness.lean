module

public import Solution.HearSurface.CountableCover.JointDerivatives
public import Solution.HearSurface.CountableCover.SliceAmbient
public import Solution.HearSurface.CountableCover.Conformal

/-!
# Metrics that are close in the smooth topology are close in ambient coordinates

`AmbientData.eventually_c2Bound_amb_sub`: if a metric `γ` is close to `b` in the smooth topology,
then the ambient functions of `γ` and of `b` are close together with the derivatives up to order
two.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function
open Bundle.ContMDiffRiemannianMetric
open scoped Manifold ContDiff TauCeti.MetricCInfty

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

local notation "E²" => EuclideanSpace ℝ (Fin 2)

local instance instNormedGroupBilinD {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceBilinD {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- The metric `γ` in the chart at `x₀`. -/
def chartForm (x₀ : Y) (γ : Metric Y) (z : E²) : E² →L[ℝ] E² →L[ℝ] ℝ :=
  γ.toNondegenerateMetric.chartMetric x₀ z

theorem jointC_chartForm (b : Metric Y) (x₀ : Y) {z₀ : E²}
    (hz : z₀ ∈ (extChartAt (𝓡 2) x₀).target) (k : ℕ) : JointC b z₀ k (chartForm x₀) := by
  refine JointC.of_iteratedFDeriv ?_ fun m _ ↦ ?_
  · filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds hz)] with p hp
    exact (p.1.toNondegenerateMetric.contDiffOn_chartMetric x₀).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds hp)
  · exact continuousAt_iteratedFDeriv_chartMetric ⊤ x₀ le_top b hz

namespace AmbientData

variable (a : AmbientData Y)

/-- The ambient function of a metric in a chart. -/
theorem amb_eq_chartForm (γ : Metric Y) (x₀ : Y) {y : EuclideanSpace ℝ (Fin a.N)} (hy : y ∈ a.T)
    (hx : a.P y ∈ (extChartAt (𝓡 2) x₀).source) :
    a.amb γ.toSymmetricSection y =
      (a.χ y • restrictL (fderiv ℝ (extChartAt (𝓡 2) x₀ ∘ a.P) y))
        (chartForm x₀ γ (extChartAt (𝓡 2) x₀ (a.P y))) := by
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E²) (extChartAt (𝓡 2) x₀) (a.P y) :=
    mdifferentiableAt_extChartAt (by simpa using hx)
  have h2 := (a.fderiv_comp_P hy h1).fderiv
  ext v w
  change a.χ y * SymTensor.formAt γ.toSymmetricSection (a.P y) (a.dP y v) (a.dP y w) =
    a.χ y * chartForm x₀ γ (extChartAt (𝓡 2) x₀ (a.P y))
      (fderiv ℝ (extChartAt (𝓡 2) x₀ ∘ a.P) y v) (fderiv ℝ (extChartAt (𝓡 2) x₀ ∘ a.P) y w)
  rw [h2]
  refine congrArg (a.χ y * ·) ?_
  exact (toSymmetricSection_form γ _ _ _).trans
    (inner_eq_chartMetric_chartDeriv γ hx (a.dP y v) (a.dP y w))

theorem jointC_amb (b : Metric Y) {y₀ : EuclideanSpace ℝ (Fin a.N)} (hy : y₀ ∈ a.T) (k : ℕ) :
    JointC b y₀ k fun (γ : Metric Y) y ↦ a.amb γ.toSymmetricSection y := by
  set x₀ := a.P y₀ with hx₀
  have hP : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin a.N)) (𝓡 2) ∞ a.P y₀ :=
    (a.smooth_P y₀ hy).contMDiffAt (a.isOpen_T.mem_nhds hy)
  have hψ : ContDiffAt ℝ ∞ (extChartAt (𝓡 2) x₀ ∘ a.P) y₀ :=
    ((contMDiffAt_extChartAt (I := 𝓡 2) (n := ∞) (x := x₀)).comp y₀ hP).contDiffAt
  have hL : ContDiffAt ℝ ∞ (fun y ↦ a.χ y • restrictL (fderiv ℝ (extChartAt (𝓡 2) x₀ ∘ a.P) y))
      y₀ :=
    contDiffAt_smul_restrictL a.smooth_χ.contDiffAt (hψ.fderiv_right (by simp))
  have h1 := JointC.clm_comp hL hψ (jointC_chartForm b x₀ (z₀ := (extChartAt (𝓡 2) x₀ ∘ a.P) y₀)
    (mem_extChartAt_target x₀) k)
  refine h1.congr ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds (a.isOpen_T.mem_nhds hy),
    continuousAt_snd.preimage_mem_nhds (hP.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 2) x₀))] with p hp1 hp2
  exact a.amb_eq_chartForm p.1 x₀ hp1 hp2

/-- **Closeness in the smooth topology gives closeness in ambient coordinates.** -/
theorem eventually_c2Bound_amb_sub (b : Metric Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ γ in 𝓝 b,
      C2Bound (fun y ↦ a.amb γ.toSymmetricSection y - a.amb b.toSymmetricSection y) ε :=
  JointC.eventually_c2Bound (f := fun (γ : Metric Y) y ↦ a.amb γ.toSymmetricSection y)
    a.compact_χ.isCompact (fun _ hy ↦ a.jointC_amb b (a.tsupport_χ hy) 2)
    (fun γ ↦ a.contDiff_amb γ.toSymmetricSection)
    (fun γ y hy ↦ by
      ext v w
      change a.χ y * a.pull γ.toSymmetricSection y v w = 0
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]) hε

end AmbientData

end HearSurface
