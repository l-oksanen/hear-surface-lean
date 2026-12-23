module

public import Solution.HearSurface.HeatInvariants.FactorSetup

/-!
# The polar form of the leading energy

The polar form `polY m b f h` of the integrand of the leading energy is
`Δ^{m/2} f · Δ^{m/2} h` for even `m` and `⟨∇ Δ^{(m-1)/2} f, ∇ Δ^{(m-1)/2} h⟩` for odd `m`. It is
bilinear and symmetric, and it is positive semidefinite. In a chart it is the form `polE`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open TauCeti.Manifold
open scoped Manifold ContDiff TauCeti.MetricCInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

theorem lapY_add_smul (b : Metric Y) (f h : C^∞⟮𝓡 2, Y; ℝ⟯) (t : ℝ) :
    lapY b (f + t • h) = lapY b f + t • lapY b h := by
  have h1 : toWithMetricFun b (f + t • h) = toWithMetricFun b f + t • toWithMetricFun b h := by
    ext x; rfl
  ext x
  change smoothLaplaceBeltrami (𝓡 2) (WithMetric b) (toWithMetricFun b (f + t • h)) _ =
    smoothLaplaceBeltrami (𝓡 2) (WithMetric b) (toWithMetricFun b f) _ +
      t * smoothLaplaceBeltrami (𝓡 2) (WithMetric b) (toWithMetricFun b h) _
  rw [h1, map_add, map_smul]
  rfl

theorem iterate_lapY_add_smul (b : Metric Y) (n : ℕ) (f h : C^∞⟮𝓡 2, Y; ℝ⟯) (t : ℝ) :
    (lapY b)^[n] (f + t • h) = (lapY b)^[n] f + t • (lapY b)^[n] h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, lapY_add_smul,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- The polar form of the integrand of the leading energy. For odd `m` it is the inner product of
the gradients, in the form of the product rule of the Laplacian. -/
def polY (m : ℕ) (b : Metric Y) (f h : C^∞⟮𝓡 2, Y; ℝ⟯) (y : Y) : ℝ :=
  if Even m then (lapY b)^[m / 2] f y * (lapY b)^[m / 2] h y
  else (lapY b ((lapY b)^[m / 2] f * (lapY b)^[m / 2] h) y -
    (lapY b)^[m / 2] f y * lapY b ((lapY b)^[m / 2] h) y -
    (lapY b)^[m / 2] h y * lapY b ((lapY b)^[m / 2] f) y) / 2

theorem continuous_polY (m : ℕ) (b : Metric Y) (f h : C^∞⟮𝓡 2, Y; ℝ⟯) :
    Continuous (polY m b f h) := by
  have hc : ∀ u : C^∞⟮𝓡 2, Y; ℝ⟯, Continuous u := fun u ↦ u.contMDiff.continuous
  unfold polY
  split_ifs
  · exact (hc _).mul (hc _)
  · exact (((hc _).sub ((hc _).mul (hc _))).sub ((hc _).mul (hc _))).div_const 2

theorem polY_comm (m : ℕ) (b : Metric Y) (f h : C^∞⟮𝓡 2, Y; ℝ⟯) (y : Y) :
    polY m b f h y = polY m b h f y := by
  unfold polY
  split_ifs
  · ring
  · rw [mul_comm ((lapY b)^[m / 2] f)]; ring

theorem polY_add_smul (m : ℕ) (b : Metric Y) (f h h' : C^∞⟮𝓡 2, Y; ℝ⟯) (t : ℝ) (y : Y) :
    polY m b f (h + t • h') y = polY m b f h y + t * polY m b f h' y := by
  have e : ∀ u v : C^∞⟮𝓡 2, Y; ℝ⟯, (u + t • v) y = u y + t * v y := fun _ _ ↦ rfl
  unfold polY
  split_ifs
  · rw [iterate_lapY_add_smul, e]; ring
  · have h1 : ∀ u v w : C^∞⟮𝓡 2, Y; ℝ⟯, u * (v + t • w) = u * v + t • (u * w) := fun u v w ↦ by
      ext x
      change u x * (v x + t * w x) = u x * v x + t * (u x * w x)
      ring
    rw [iterate_lapY_add_smul, h1, lapY_add_smul, lapY_add_smul, e, e, e]; ring

theorem polY_self (m : ℕ) (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (x : WithMetric b) :
    polY m b f f x.ofWithMetric = leadingIntegrand m b f x := by
  set u := (lapY b)^[m / 2] f with hu
  have h1 : ((⇑(smoothLaplaceBeltrami (𝓡 2) (WithMetric b)))^[m / 2] (toWithMetricFun b f)) =
      toWithMetricFun b u := (toWithMetricFun_iterate_lapY b _ f).symm
  unfold polY leadingIntegrand
  simp only [h1, ← hu]
  split_ifs
  · rw [sq]; rfl
  · have h2 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 (toWithMetricFun b u) :=
      (toWithMetricFun b u).contMDiff.of_le (by simp)
    have h3 := laplaceBeltrami_mul (𝓡 2) h2 h2 x
    have h4 : ∀ v : C^∞⟮𝓡 2, Y; ℝ⟯, lapY b v x.ofWithMetric =
        laplaceBeltrami (𝓡 2) (toWithMetricFun b v) x := fun v ↦ by
      change smoothLaplaceBeltrami (𝓡 2) (WithMetric b) (toWithMetricFun b v) x = _
      rw [smoothLaplaceBeltrami_apply]
    have h5 : (toWithMetricFun b (u * u) : WithMetric b → ℝ) =
        (toWithMetricFun b u : WithMetric b → ℝ) * toWithMetricFun b u := rfl
    have h6 : u x.ofWithMetric = toWithMetricFun b u x := rfl
    rw [h4, h4, h5, h3, h6]
    ring

theorem polY_self_nonneg (m : ℕ) (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (y : Y) :
    0 ≤ polY m b f f y := by
  have := polY_self m b f (WithMetric.toWithMetric b y)
  rw [WithMetric.ofWithMetric_toWithMetric] at this
  rw [this]; exact leadingIntegrand_nonneg m b f _

/-- **The Cauchy–Schwarz inequality with a weight.** -/
theorem two_mul_abs_polY_le (m : ℕ) (b : Metric Y) (f h : C^∞⟮𝓡 2, Y; ℝ⟯) (y : Y) {η : ℝ}
    (hη : 0 < η) : 2 * |polY m b f h y| ≤ η * polY m b h h y + η⁻¹ * polY m b f f y := by
  have key : ∀ t : ℝ, 0 ≤ polY m b h h y + 2 * t * polY m b f h y + t ^ 2 * polY m b f f y := by
    intro t
    have h1 := polY_self_nonneg m b (h + t • f) y
    rw [polY_add_smul, polY_comm m b _ h, polY_comm m b _ f, polY_add_smul, polY_add_smul,
      polY_comm m b h f] at h1
    linarith
  have h1 := mul_nonneg hη.le (key η⁻¹)
  have h2 := mul_nonneg hη.le (key (-η⁻¹))
  have e : η * η⁻¹ = 1 := mul_inv_cancel₀ hη.ne'
  have e1 : η * (polY m b h h y + 2 * η⁻¹ * polY m b f h y + η⁻¹ ^ 2 * polY m b f f y) =
      η * polY m b h h y + 2 * polY m b f h y + η⁻¹ * polY m b f f y := by
    linear_combination (2 * polY m b f h y + η⁻¹ * polY m b f f y) * e
  have e2 : η * (polY m b h h y + 2 * -η⁻¹ * polY m b f h y + (-η⁻¹) ^ 2 * polY m b f f y) =
      η * polY m b h h y - 2 * polY m b f h y + η⁻¹ * polY m b f f y := by
    linear_combination (-2 * polY m b f h y + η⁻¹ * polY m b f f y) * e
  rw [e1] at h1
  rw [e2] at h2
  rcases abs_cases (polY m b f h y) with h3 | h3 <;> rw [h3.1] <;> linarith

/-! ### The polar form in a chart -/

theorem rd_lapY (b : Metric Y) (x₀ : Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    rd x₀ (lapY b f) z = ∑ i, ∑ j, lapCoeff2 b x₀ i j z * pdl [i, j] (rd x₀ f) z +
      ∑ i, lapCoeff1 b x₀ i z * pdl [i] (rd x₀ f) z := by
  change lapY b f _ = _
  rw [lapY_apply, lapAt_extChartAt_symm b x₀ f hz]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have h3 : DifferentiableAt ℝ (fderiv ℝ (rd x₀ f)) z :=
    ((contDiffAt_rd x₀ f hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  show _ = fderiv ℝ (fun x ↦ fderiv ℝ (rd x₀ f) x (eb j)) z (eb i)
  rw [fderiv_clm_apply h3 (differentiableAt_const _)]
  simp
  rfl

theorem rd_iterate_lapY {κ : Type} (b : κ → Metric Y) (k : κ) (x₀ : Y) (n : ℕ)
    (f : C^∞⟮𝓡 2, Y; ℝ⟯) : ∀ z ∈ (extChartAt (𝓡 2) x₀).target, rd x₀ ((lapY (b k))^[n] f) z =
      (JetSetup.lapV (fun i j k ↦ lapCoeff2 (b k) x₀ i j) (fun i k ↦ lapCoeff1 (b k) x₀ i) k)^[n]
        (rd x₀ f) z := by
  induction n with
  | zero => intro z _; rfl
  | succ n ih =>
    intro z hz
    have h1 := Filter.eventuallyEq_of_mem
      ((isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds hz) ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rd_lapY _ _ _ hz]
    simp only [JetSetup.lapV, fun l ↦ (pd_congr h1 l).self_of_nhds]

/-- **The polar form in a chart.** -/
theorem rd_polY {κ : Type} (b : κ → Metric Y) (k : κ) (x₀ : Y) (m : ℕ) (f h : C^∞⟮𝓡 2, Y; ℝ⟯)
    {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) : rd x₀ (polY m (b k) f h) z =
      JetSetup.polE (fun i j k ↦ lapCoeff2 (b k) x₀ i j) (fun i k ↦ lapCoeff1 (b k) x₀ i) m k
        (rd x₀ f) (rd x₀ h) z := by
  have hO := isOpen_extChartAt_target (I := 𝓡 2) x₀
  have hf := rd_iterate_lapY b k x₀ (m / 2) f
  have hh := rd_iterate_lapY b k x₀ (m / 2) h
  set F := (lapY (b k))^[m / 2] f with hF
  set H := (lapY (b k))^[m / 2] h with hH
  unfold JetSetup.polE
  change polY m (b k) f h _ = _
  unfold polY
  rw [← hF, ← hH]
  split_ifs
  · rw [← hf z hz, ← hh z hz]; rfl
  · have h1 : ∀ i, pdl [i] ((JetSetup.lapV _ _ k)^[m / 2] (rd x₀ f)) z = pdl [i] (rd x₀ F) z :=
      fun i ↦ (pd_congr (Filter.eventuallyEq_of_mem (hO.mem_nhds hz) hf) [i]).self_of_nhds.symm
    have h2 : ∀ i, pdl [i] ((JetSetup.lapV _ _ k)^[m / 2] (rd x₀ h)) z = pdl [i] (rd x₀ H) z :=
      fun i ↦ (pd_congr (Filter.eventuallyEq_of_mem (hO.mem_nhds hz) hh) [i]).self_of_nhds.symm
    simp only [h1, h2]
    have hs : ∀ u : C^∞⟮𝓡 2, Y; ℝ⟯, Sm (rd x₀ u) z := fun u ↦ by
      filter_upwards [hO.mem_nhds hz] with w hw using contDiffAt_rd x₀ u hw
    set one : C^∞⟮𝓡 2, Y; ℝ⟯ := ⟨fun _ ↦ 1, contMDiff_const⟩
    have h3 : ∀ u : C^∞⟮𝓡 2, Y; ℝ⟯, opL (b k) one x₀ (rd x₀ u) z = rd x₀ (lapY (b k) u) z :=
      fun u ↦ by
        rw [rd_lapY _ _ _ hz]
        have : rd x₀ one z = 1 := rfl
        simp only [opL, this, inv_one, one_mul]
    have h4 := opL_mul (b := b k) (ρ := one) hz (hs F) (hs H)
    have h5 : (fun y ↦ rd x₀ F y * rd x₀ H y) = rd x₀ (⇑(F * H)) := rfl
    have h6 : rd x₀ one z = 1 := rfl
    rw [h5, h3, h3, h3, h6] at h4
    change (rd x₀ (lapY (b k) (F * H)) z - rd x₀ F z * rd x₀ (lapY (b k) H) z -
      rd x₀ H z * rd x₀ (lapY (b k) F) z) / 2 = _
    have hsym := (invPair_lapCoeff2 (b k) x₀ hz).symB
    rw [h4]
    simp only [Fin.sum_univ_two, inv_one, one_mul, hsym]
    ring

/-! ### The integral over the charts of the partition -/

theorem integrable_withMetric (b : Metric Y) {F : Y → ℝ} (hF : Continuous F) :
    Integrable (fun x : WithMetric b ↦ F x.ofWithMetric) (vol b) := by
  have h1 : Continuous fun x : WithMetric b ↦ F x.ofWithMetric :=
    hF.comp WithMetric.continuous_ofWithMetric
  haveI : IsFiniteMeasure (vol b) := inferInstance
  exact h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The integral of a continuous function in the charts of the partition.** -/
theorem integral_eq_sum_charts (b : Metric Y) {F : Y → ℝ} (hF : Continuous F) :
    ∫ x : WithMetric b, F x.ofWithMetric ∂(vol b) = ∑ i, ∫ z,
      (chartPartition Y).ψ i z * (chartDensity b ((chartPartition Y).c i) z *
        rd ((chartPartition Y).c i) F z) := by
  set P := chartPartition Y
  have h1 : ∀ i y, chartFn (P.c i) (P.ψ i) y = (chartAt E2 (P.c i)).cutoffPullback
      (IsManifold.chart_mem_maximalAtlas (P.c i)) (P.ψ i) 1 y := fun i y ↦ by
    by_cases hy : y ∈ (chartAt E2 (P.c i)).source
    · rw [OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem _ _ hy, chartFn,
        indicator_of_mem hy]
      rfl
    · rw [OpenPartialHomeomorph.cutoffPullback_apply_of_notMem _ _ _ hy, chartFn,
        indicator_of_notMem hy]
  have h2 : ∀ i, Continuous (chartFn (P.c i) (P.ψ i)) := fun i ↦ by
    rw [funext (h1 i)]
    exact ContMDiff.continuous (I := 𝓡 2) (I' := 𝓘(ℝ)) (n := ∞) (ContMDiffMap.contMDiff _)
  have h3 : ∀ x : WithMetric b, F x.ofWithMetric =
      ∑ i, chartFn (P.c i) (P.ψ i) x.ofWithMetric * F x.ofWithMetric := fun x ↦ by
    rw [← Finset.sum_mul]
    simp only [h1, P.sum_eq_one, one_mul]
  rw [integral_congr_ae (Eventually.of_forall h3), integral_finsetSum _ fun i _ ↦
    integrable_withMetric b (F := fun y ↦ chartFn (P.c i) (P.ψ i) y * F y) ((h2 i).mul hF)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : tsupport (fun z ↦ ((P.ψ i z : ℝ) : ℂ)) ⊆ (extChartAt (𝓡 2) (P.c i)).target := by
    refine (closure_mono fun z hz ↦ ?_).trans
      ((P.ψ i).tsupport_subset.trans (by simp [extChartAt_target]))
    simpa using hz
  have h4 := integral_chartFn_mul b hsub fun y ↦ ((F y : ℝ) : ℂ)
  have h5 : ∀ y, chartFn (P.c i) (fun z ↦ ((P.ψ i z : ℝ) : ℂ)) y =
      ((chartFn (P.c i) (P.ψ i) y : ℝ) : ℂ) := fun y ↦ by
    by_cases hy : y ∈ (chartAt E2 (P.c i)).source <;> simp [chartFn, hy]
  simp only [h5, inChart, ← Complex.ofReal_mul] at h4
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at h4
  refine h4.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_))
  simp only [rd]; ring

end HearSurface
