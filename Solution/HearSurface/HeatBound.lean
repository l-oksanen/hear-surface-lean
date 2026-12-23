module

public import Solution.HearSurface.Basic
public import Solution.HearSurface.Elliptic
public import Solution.HearSurface.LaplaceChart
public import Solution.HearSurface.Spectral.Continuity
public import TauCeti.Geometry.Manifold.Sobolev.Completion
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Compactness
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Topology
public import TauCeti.Analysis.Normed.Module.Multilinear.SecondCountable
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding.Schwartz
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic

/-!
# Sobolev norms of conformal factors

The analytic facts behind Lemma 4 that do not involve the heat invariants.

* `ChartPartition Y`: finitely many cutoffs in charts of `Y` whose readings on `Y` add up to `1`;
  `chartPartition Y` is one of them, fixed once for all.
* `sobolevNorm m ρ`: the Sobolev norm `‖ρ‖_{H^m}` of a smooth function on `Y`, the norm of the chart
  readings of `ρ` (`TauCeti.chartReading`) for the partition `chartPartition Y`.
* `exists_norm_iteratedFDeriv_le_sobolevNorm`: the Sobolev embedding `H^{k+2} ⊆ C^k` in charts,
  and `exists_strictMono_tendsto_of_sobolevNorm_le`: a sequence bounded in every `H^m` has a
  smoothly converging subsequence.
* `ComparisonData.isFactor_of_tendsto`: the bounds of (1) pass to smooth limits.
* `tendsto_rescale`: conformal rescaling is jointly continuous in the metric and the factor.
* `secondCountableTopology_metric`: the smooth topology on `Met(Y)` is
  second countable (§1.2).
* `leadingTerm m b ρ`: the leading term `Q_m(ρ)` of `(-1)^m I_m(ρ b)` in the proof of Lemma 4.
* `exists_leadingTerm_bounds` (Step 2 of the proof of Lemma 4) and `gagliardoNirenberg` (the
  interpolation inequality of Step 3). Step 2 follows from the weight bounds `j⁻¹ ≤ ρ ≤ j` and from
  two uniform estimates for the unweighted leading term `leadingEnergy m b ρ` on the compact set
  `𝒦`: the elliptic estimate `exists_sobolevNorm_sq_le_leadingEnergy` and the bound
  `exists_leadingEnergy_le_sobolevNorm_sq`. Each of these follows, by compactness of `𝒦`, from the
  estimate for one metric and from the continuity in the metric
  `eventually_abs_leadingEnergy_sub_le`.
* The estimates for one metric come from the module `Elliptic` on the copy `WithMetric b`, whose
  chart norms are comparable to `sobolevNorm` (`exists_sobolevNorm_le_chartReading_withMetric`,
  `exists_chartReading_withMetric_le_sobolevNorm`).
* `lapY b`: the Laplacian of `b` on the functions on `Y`. The continuity in the metric follows
  from the continuity of `lapY b` as an operator `H^{s+2} → H^s`
  (`eventually_sobolevNorm_lapY_sub_le`) and from the pointwise comparison of nearby metrics.

The norm `sobolevNorm m` is the norm of the Sobolev space `H^m(Y)` of Taylor, *Partial
Differential Equations I*, Chapter 4, §3: the completion of the smooth functions in the norm
`(∑ᵢ ‖ψᵢ · (u ∘ eᵢ⁻¹)‖²_{H^m(ℝ²)})^{1/2}`. A change of the chart partition changes it by a
bounded factor (`TauCeti.exists_norm_chartReading_le`), and so does a change to the norm
`(∑_{k ≤ m} ∫ |∇^k u|² dA)^{1/2}` of a background metric. The paper's statements bound this norm
up to constants, so the choice of the partition does not matter.

The smooth topology on functions is the weak Whitney topology
(`ContMDiffMap.manifoldWeakWhitneyTopology`): uniform convergence of every coordinate derivative
on compact subsets of chart targets.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty Distributions TauCeti.ManifoldWeakWhitney

/-- Bounds `a ∫ F ≤ ∫ f F ≤ A ∫ F` for a nonnegative integrand `F` and a measurable weight
`a ≤ f ≤ A` with `a > 0`; no integrability of `F` is assumed. -/
theorem integral_mul_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α} {f F : α → ℝ}
    {a A : ℝ} (ha : 0 < a) (hf : AEStronglyMeasurable f μ) (hF : ∀ x, 0 ≤ F x)
    (hfa : ∀ x, a ≤ f x ∧ f x ≤ A) :
    a * ∫ x, F x ∂μ ≤ ∫ x, f x * F x ∂μ ∧ ∫ x, f x * F x ∂μ ≤ A * ∫ x, F x ∂μ := by
  by_cases hint : Integrable F μ
  · have hfF : Integrable (fun x ↦ f x * F x) μ :=
      hint.bdd_mul hf (c := max |a| |A|) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have := neg_abs_le a; have := le_max_left |a| |A|; linarith [(hfa x).1]
        · have := le_abs_self A; have := le_max_right |a| |A|; linarith [(hfa x).2])
    rw [← integral_const_mul, ← integral_const_mul]
    exact ⟨integral_mono (hint.const_mul a) hfF fun x ↦
        mul_le_mul_of_nonneg_right (hfa x).1 (hF x),
      integral_mono hfF (hint.const_mul A) fun x ↦ mul_le_mul_of_nonneg_right (hfa x).2 (hF x)⟩
  · have hfF : ¬ Integrable (fun x ↦ f x * F x) μ := by
      intro h
      refine hint ((h.bdd_mul (f := fun x ↦ (f x)⁻¹) (c := a⁻¹)
        hf.aemeasurable.inv.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)).congr
        (Eventually.of_forall fun x ↦ ?_))
      · have hfx : 0 < f x := ha.trans_le (hfa x).1
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hfx)]
        exact inv_anti₀ ha (hfa x).1
      · have hfx : f x ≠ 0 := (ha.trans_le (hfa x).1).ne'
        simp only
        field_simp
    rw [integral_undef hint, integral_undef hfF]
    simp

/-- A bound that holds with a constant near every point holds with one constant on a compact
set, if a larger constant is always allowed. -/
theorem exists_forall_of_eventually_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (P : ℝ → X → Prop) (hP : ∀ C C' x, C ≤ C' → P C x → P C' x)
    (hloc : ∀ x₀, ∃ C, ∀ᶠ x in 𝓝 x₀, P C x) : ∃ C, ∀ x ∈ K, P C x := by
  choose C hC using hloc
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x₀ ↦ {x | P (C x₀) x}) fun x₀ _ ↦ hC x₀
  refine ⟨∑ x₀ ∈ t, |C x₀|, fun x hx ↦ ?_⟩
  obtain ⟨x₀, hx₀, hxx₀⟩ := mem_iUnion₂.mp (ht hx)
  exact hP _ _ _ ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun x₀ ↦ |C x₀|) (fun _ _ ↦ abs_nonneg _) hx₀)) hxx₀

section

variable {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

variable (Y) in
/-- A partition of unity of `Y` by cutoffs in charts: points `cᵢ` and cutoffs `ψᵢ` with compact
supports in the targets of the preferred charts at the `cᵢ`, whose readings `ψᵢ ∘ chartAt cᵢ` on
`Y`, extended by `0`, add up to `1`. -/
structure ChartPartition where
  /-- The number of charts. -/
  N : ℕ
  /-- The centres of the charts. -/
  c : Fin N → Y
  /-- The cutoffs. -/
  ψ : ∀ i, 𝓓(⟨(chartAt (EuclideanSpace ℝ (Fin 2)) (c i)).target,
    (chartAt (EuclideanSpace ℝ (Fin 2)) (c i)).open_target⟩, ℝ)
  sum_eq_one : ∀ y, ∑ i, (chartAt (EuclideanSpace ℝ (Fin 2)) (c i)).cutoffPullback
    (IsManifold.chart_mem_maximalAtlas (c i)) (ψ i) 1 y = 1

theorem nonempty_chartPartition : Nonempty (ChartPartition Y) := by
  obtain ⟨N, c, ψ, h⟩ := (isCompact_univ (X := Y)).exists_sum_cutoffPullback_eq_one
    (E := EuclideanSpace ℝ (Fin 2))
  exact ⟨⟨N, c, ψ, fun y ↦ h y (mem_univ y)⟩⟩

variable (Y) in
/-- The chart partition of `Y` that defines its Sobolev norms. -/
def chartPartition : ChartPartition Y := Classical.choice nonempty_chartPartition

/-- A real smooth function as a complex smooth function. -/
def complexify (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) : C^∞⟮𝓡 2, Y; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun y ↦ (ρ y : ℂ), Complex.ofRealCLM.contDiff.comp_contMDiff ρ.contMDiff⟩

/-- The Sobolev norm `‖ρ‖_{H^m}` of a smooth function on `Y`: the norm of its chart readings
`(∑ᵢ ‖ψᵢ · (ρ ∘ eᵢ⁻¹)‖²_{H^m(ℝ²)})^{1/2}` for the chart partition `chartPartition Y`. -/
def sobolevNorm (m : ℕ) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) : ℝ :=
  ‖chartReading (fun i ↦ IsManifold.chart_mem_maximalAtlas ((chartPartition Y).c i))
    (chartPartition Y).ψ (m : ℝ) (complexify ρ)‖

theorem sobolevNorm_nonneg (m : ℕ) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) : 0 ≤ sobolevNorm m ρ :=
  norm_nonneg _

/-- The Sobolev norms increase with the order. -/
theorem sobolevNorm_mono {k m : ℕ} (h : k ≤ m) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) :
    sobolevNorm k ρ ≤ sobolevNorm m ρ :=
  norm_chartReading_le_of_le _ _ (by exact_mod_cast h) _

/-- **Sobolev embedding** `H^{k+2}(Y) ⊆ C^k(Y)`, read in a chart: on a compact subset of a chart
target, the derivatives of order `k` of a smooth function are bounded by its `H^{k+2}` norm. In
dimension two, `H^s(ℝ²) ⊆ C^k_b(ℝ²)` for `s > k + 1`. -/
theorem exists_norm_iteratedFDeriv_le_sobolevNorm (x : Y) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt (𝓡 2) x).target) (k : ℕ) :
    ∃ C : ℝ, ∀ (ρ : C^∞⟮𝓡 2, Y; ℝ⟯), ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (ρ ∘ (extChartAt (𝓡 2) x).symm) z‖ ≤ C * sobolevNorm (k + 2) ρ := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) x with he_def
  have hKT' : K ⊆ e.target := by simpa [extChartAt_target] using hKT
  have hsymm : ⇑(extChartAt (𝓡 2) x).symm = e.symm := by simp [he_def]
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) hK hKT'
  obtain ⟨C1, hC1⟩ := exists_norm_chartReading_le
    (fun i ↦ IsManifold.chart_mem_maximalAtlas ((chartPartition Y).c i)) (chartPartition Y).ψ
    (fun _ : Unit ↦ IsManifold.chart_mem_maximalAtlas x) (fun _ ↦ χ)
    (chartPartition Y).sum_eq_one ((k + 2 : ℕ) : ℝ)
  obtain ⟨C2, hC20, hC2⟩ :=
    SchwartzMap.exists_norm_iteratedFDeriv_le_mul_norm_toBesselPotentialSpaceCLM
      (E := EuclideanSpace ℝ (Fin 2)) (F := ℂ) (s := ((k + 2 : ℕ) : ℝ)) (k := k)
      (by simp)
  refine ⟨C2 * C1, fun ρ z hz ↦ ?_⟩
  set φ := e.cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas x) χ (complexify ρ)
  have hev : (φ : EuclideanSpace ℝ (Fin 2) → ℂ) =ᶠ[𝓝 z]
      (Complex.ofRealLI ∘ (ρ ∘ (extChartAt (𝓡 2) x).symm) : EuclideanSpace ℝ (Fin 2) → ℂ) := by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hz)] with y hy
    rw [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply, hy, one_smul, hsymm]
    rfl
  have hsm : ContDiffAt ℝ k (ρ ∘ (extChartAt (𝓡 2) x).symm) z := by
    have h := contMDiffOn_iff_contDiffOn.mp
      ((ρ.contMDiff.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm x)
        fun _ _ ↦ mem_univ _)
    exact ((h.contDiffAt ((isOpen_extChartAt_target x).mem_nhds (hKT hz))).of_le
      (by exact_mod_cast le_top))
  rw [← Complex.ofRealLI.norm_iteratedFDeriv_comp_left hsm le_rfl, ← (hev.iteratedFDeriv ℝ k).eq_of_nhds]
  calc ‖iteratedFDeriv ℝ k (φ : EuclideanSpace ℝ (Fin 2) → ℂ) z‖
      ≤ C2 * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k + 2 : ℕ) : ℝ) 2 φ‖ := hC2 φ k le_rfl z
    _ ≤ C2 * (C1 * sobolevNorm (k + 2) ρ) := by
      refine mul_le_mul_of_nonneg_left ?_ hC20
      refine le_trans ?_ (hC1 (complexify ρ))
      rw [← chartReading_apply (fun _ : Unit ↦ IsManifold.chart_mem_maximalAtlas x) (fun _ ↦ χ)
        _ (complexify ρ) ()]
      exact PiLp.norm_apply_le _ ()
    _ = C2 * C1 * sobolevNorm (k + 2) ρ := by ring

/-- **Rellich compactness** in the form used for Lemma 4: a sequence of smooth functions on `Y`
that is bounded in `H^m` for every `m` has a subsequence converging in the smooth topology. -/
theorem exists_strictMono_tendsto_of_sobolevNorm_le (ρ : ℕ → C^∞⟮𝓡 2, Y; ℝ⟯)
    (hρ : ∀ m, ∃ R, ∀ i, sobolevNorm m (ρ i) ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρl : C^∞⟮𝓡 2, Y; ℝ⟯, Tendsto (ρ ∘ φ) atTop (𝓝 ρl) := by
  refine
    ContMDiffMap.exists_strictMono_tendsto_manifoldWeakWhitney_of_eventually_norm_iteratedFDeriv_le
      ρ fun x K hK hKT k ↦ ?_
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_sobolevNorm x hK hKT k
  obtain ⟨R, hR⟩ := hρ (k + 2)
  refine ⟨|C| * R, Eventually.of_forall fun i z hz ↦ (hC (ρ i) z hz).trans ?_⟩
  calc C * sobolevNorm (k + 2) (ρ i) ≤ |C| * sobolevNorm (k + 2) (ρ i) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (sobolevNorm_nonneg _ _)
    _ ≤ |C| * R := mul_le_mul_of_nonneg_left (hR i) (abs_nonneg C)

/-! ### Limits of comparison metrics -/

/-- **The bounds of (1) are closed**: a smooth limit of factors allowed by (1) is allowed by (1). -/
theorem ComparisonData.isFactor_of_tendsto (G : ComparisonData Y) {ρ : ℕ → C^∞⟮𝓡 2, Y; ℝ⟯}
    {ρl : C^∞⟮𝓡 2, Y; ℝ⟯} (h : ∀ i, G.IsFactor (ρ i)) (hl : Tendsto ρ atTop (𝓝 ρl)) :
    G.IsFactor ρl := by
  have hpt (y : Y) : Tendsto (fun i ↦ ρ i y) atTop (𝓝 (ρl y)) :=
    ((ContMDiffMap.continuous_eval_const_manifoldWeakWhitney y).tendsto ρl).comp hl
  refine ⟨ρl.contMDiff, fun y ↦ ⟨?_, ?_⟩, fun y y' ↦ ?_⟩
  · exact ge_of_tendsto (hpt y) (Eventually.of_forall fun i ↦ ((h i).2.1 y).1)
  · exact le_of_tendsto (hpt y) (Eventually.of_forall fun i ↦ ((h i).2.1 y).2)
  · exact le_of_tendsto ((hpt y).sub (hpt y')).abs
      (Eventually.of_forall fun i ↦ (h i).2.2 y y')

/-- Leibniz rule for uniform convergence: if all derivatives of `f_i` and `G_i` converge uniformly
on a compact set `K`, then so do those of `f_i • G_i`. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T K : Set E} (hT : UniqueDiffOn ℝ T) (hKT : K ⊆ T) (hK : IsCompact K)
    {f : ℕ → E → ℝ} {fl : E → ℝ} {G : ℕ → E → F} {Gl : E → F}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) T) (hfl : ContDiffOn ℝ ∞ fl T)
    (hG : ∀ i, ContDiffOn ℝ ∞ (G i) T) (hGl : ContDiffOn ℝ ∞ Gl T)
    (hfc : ∀ k, TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin ℝ k (f i) T)
      (iteratedFDerivWithin ℝ k fl T) atTop K)
    (hGc : ∀ k, TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin ℝ k (G i) T)
      (iteratedFDerivWithin ℝ k Gl T) atTop K)
    (n : ℕ) :
    TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin ℝ n (fun z ↦ f i z • G i z) T)
      (iteratedFDerivWithin ℝ n (fun z ↦ fl z • Gl z) T) atTop K := by
  -- Uniform bounds for the derivatives of the limits on `K`.
  have hbd (k : ℕ) : ∃ A, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ k fl T z‖ ≤ A ∧
      ‖iteratedFDerivWithin ℝ k Gl T z‖ ≤ A := by
    obtain ⟨A₁, hA₁⟩ := hK.exists_bound_of_continuousOn
      ((hfl.continuousOn_iteratedFDerivWithin (by simp) hT).mono hKT)
    obtain ⟨A₂, hA₂⟩ := hK.exists_bound_of_continuousOn
      ((hGl.continuousOn_iteratedFDerivWithin (by simp) hT).mono hKT)
    exact ⟨max A₁ A₂, fun z hz ↦ ⟨(hA₁ z hz).trans (le_max_left _ _),
      (hA₂ z hz).trans (le_max_right _ _)⟩⟩
  choose A hA using hbd
  set B := ∑ k ∈ Finset.range (n + 1), |A k| with hB
  have hAB (k : ℕ) (hk : k ∈ Finset.range (n + 1)) : A k ≤ B :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |A k|) (fun _ _ ↦ abs_nonneg _) hk)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set C : ℝ := 2 ^ n * (2 * B + 1)
  have hC : 0 < C := by positivity
  set δ := min 1 (ε / (2 * C)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * C < ε := by
    calc δ * C ≤ ε / (2 * C) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have hev : ∀ᶠ i in atTop, ∀ k ∈ Finset.range (n + 1), ∀ z ∈ K,
      dist (iteratedFDerivWithin ℝ k fl T z) (iteratedFDerivWithin ℝ k (f i) T z) < δ ∧
      dist (iteratedFDerivWithin ℝ k Gl T z) (iteratedFDerivWithin ℝ k (G i) T z) < δ := by
    rw [Filter.eventually_all_finset]
    intro k _
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hfc k) δ hδ0,
      Metric.tendstoUniformlyOn_iff.mp (hGc k) δ hδ0] with i h1 h2 z hz
    exact ⟨h1 z hz, h2 z hz⟩
  filter_upwards [hev] with i hi z hz
  have hzT := hKT hz
  -- Split the difference of the products.
  have hsplit : (fun z ↦ f i z • G i z) = (fun z ↦ (f i z - fl z) • G i z) +
      (fun z ↦ fl z • (G i z - Gl z)) + (fun z ↦ fl z • Gl z) := by
    funext z
    simp only [Pi.add_apply, sub_smul, smul_sub]
    abel
  have h1 : ContDiffOn ℝ ∞ (fun z ↦ (f i z - fl z) • G i z) T := ((hf i).sub hfl).smul (hG i)
  have h2 : ContDiffOn ℝ ∞ (fun z ↦ fl z • (G i z - Gl z)) T := hfl.smul ((hG i).sub hGl)
  have h3 : ContDiffOn ℝ ∞ (fun z ↦ fl z • Gl z) T := hfl.smul hGl
  have hle (m : ℕ) : ((m : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hn := hle n
  have h12 : ContDiffOn ℝ ∞ ((fun z ↦ (f i z - fl z) • G i z) +
      fun z ↦ fl z • (G i z - Gl z)) T := h1.add h2
  rw [hsplit, iteratedFDerivWithin_add_apply ((h12 z hzT).of_le hn) ((h3 z hzT).of_le hn)
    hT hzT, iteratedFDerivWithin_add_apply ((h1 z hzT).of_le hn) ((h2 z hzT).of_le hn) hT hzT,
    dist_eq_norm]
  -- Bound the two terms by the Leibniz estimate.
  have e1 := norm_iteratedFDerivWithin_smul_le ((hf i).sub hfl) (hG i) hT hzT (n := n)
    (le_of_lt (by exact_mod_cast WithTop.coe_lt_top _))
  have e2 := norm_iteratedFDerivWithin_smul_le hfl ((hG i).sub hGl) hT hzT (n := n)
    (le_of_lt (by exact_mod_cast WithTop.coe_lt_top _))
  have b1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
      ‖iteratedFDerivWithin ℝ k (fun z ↦ f i z - fl z) T z‖ *
        ‖iteratedFDerivWithin ℝ (n - k) (G i) T z‖ ≤
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * δ * (B + 1) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' : n - k ∈ Finset.range (n + 1) := by simp only [Finset.mem_range] at hk ⊢; omega
    have hd1 := (hi k hk z hz).1
    have hd2 := (hi (n - k) hk' z hz).2
    rw [show (fun z ↦ f i z - fl z) = f i - fl from rfl,
      iteratedFDerivWithin_sub_apply (((hf i) z hzT).of_le (hle _))
      ((hfl z hzT).of_le (hle _)) hT hzT]
    rw [dist_comm, dist_eq_norm] at hd1
    rw [dist_eq_norm] at hd2
    have hGi : ‖iteratedFDerivWithin ℝ (n - k) (G i) T z‖ ≤ B + 1 := by
      have h₁ := norm_le_insert' (iteratedFDerivWithin ℝ (n - k) (G i) T z)
        (iteratedFDerivWithin ℝ (n - k) Gl T z)
      have := (hA (n - k) z hz).2
      have := hAB (n - k) hk'
      rw [norm_sub_rev] at h₁
      linarith
    gcongr
  have b2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
      ‖iteratedFDerivWithin ℝ k fl T z‖ *
        ‖iteratedFDerivWithin ℝ (n - k) (fun z ↦ G i z - Gl z) T z‖ ≤
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * B * δ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' : n - k ∈ Finset.range (n + 1) := by simp only [Finset.mem_range] at hk ⊢; omega
    have hd2 := (hi (n - k) hk' z hz).2
    rw [show (fun z ↦ G i z - Gl z) = G i - Gl from rfl,
      iteratedFDerivWithin_sub_apply (((hG i) z hzT).of_le (hle _))
      ((hGl z hzT).of_le (hle _)) hT hzT]
    rw [dist_comm, dist_eq_norm] at hd2
    have := (hA k z hz).1
    have := hAB k hk
    gcongr
    linarith
  have hsum : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have hs1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * δ * (B + 1) = 2 ^ n * δ * (B + 1) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
  have hs2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * B * δ = 2 ^ n * B * δ := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
  rw [norm_sub_rev, add_sub_cancel_right]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 2 ^ n * δ * (B + 1) + 2 ^ n * B * δ := by
        rw [← hs1, ← hs2]; exact add_le_add (e1.trans b1) (e2.trans b2)
    _ = δ * C := by ring
    _ < ε := hδε

/-- The chart metric of a rescaled metric `f • g` is `f` times the chart metric of `g`. -/
theorem chartMetric_rescale (c : Metric Y) {f : Y → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    (hpos : ∀ y, 0 < f y) (x : Y) :
    (c.rescale f hf hpos).toNondegenerateMetric.chartMetric x =
      fun z ↦ f ((extChartAt (𝓡 2) x).symm z) • c.toNondegenerateMetric.chartMetric x z := by
  funext z
  simp only [TauCeti.Manifold.ContMDiffNondegenerateMetric.chartMetric_def,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.inCoordinates_eq_tangentBilinFormInCoordinates,
    TauCeti.Manifold.tangentBilinFormInCoordinates_def, ContinuousLinearMap.inCoordinates]
  have h : ((c.rescale f hf hpos).toNondegenerateMetric.toContMDiffSection)
      ((extChartAt (𝓡 2) x).symm z) = f ((extChartAt (𝓡 2) x).symm z) •
        (c.toNondegenerateMetric.toContMDiffSection) ((extChartAt (𝓡 2) x).symm z) := by
    ext v w
    simp only [smul_apply, smul_eq_mul]
    exact ((ContMDiffRiemannianMetric.toNondegenerateMetric_apply _ _ v w).trans
      (ContMDiffRiemannianMetric.rescale_inner _ _ _ _ _ v w)).trans
      (congrArg (f ((extChartAt (𝓡 2) x).symm z) * ·)
        (ContMDiffRiemannianMetric.toNondegenerateMetric_apply c _ v w).symm)
  rw [h, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

/-- **Conformal rescaling is continuous**: if `b_i → b` and `ρ_i → ρ` smoothly, with positive
`ρ_i` and `ρ`, then `ρ_i b_i → ρ b` smoothly. -/
theorem tendsto_rescale {b : ℕ → Metric Y} {bl : Metric Y} (hb : Tendsto b atTop (𝓝 bl))
    {ρ : ℕ → C^∞⟮𝓡 2, Y; ℝ⟯} {ρl : C^∞⟮𝓡 2, Y; ℝ⟯} (hρ : Tendsto ρ atTop (𝓝 ρl))
    (hpos : ∀ i y, 0 < ρ i y) (hlpos : ∀ y, 0 < ρl y) :
    Tendsto (fun i ↦ (b i).rescale (ρ i) (ρ i).contMDiff (hpos i)) atTop
      (𝓝 (bl.rescale ρl ρl.contMDiff hlpos)) := by
  let : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  rw [ContMDiffRiemannianMetric.tendsto_chartCk_iff] at hb ⊢
  intro x n _ K hKT hK
  simp only [chartMetric_rescale]
  set T := (extChartAt (𝓡 2) x).target
  have hTo : IsOpen T := isOpen_extChartAt_target x
  have hsm (u : C^∞⟮𝓡 2, Y; ℝ⟯) : ContDiffOn ℝ ∞ (fun z ↦ u ((extChartAt (𝓡 2) x).symm z)) T :=
    contMDiffOn_iff_contDiffOn.mp
      ((u.contMDiff.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm x)
        fun _ _ ↦ mem_univ _)
  have hρc (k : ℕ) : TendstoUniformlyOn
      (fun i ↦ iteratedFDerivWithin ℝ k (fun z ↦ ρ i ((extChartAt (𝓡 2) x).symm z)) T)
      (iteratedFDerivWithin ℝ k (fun z ↦ ρl ((extChartAt (𝓡 2) x).symm z)) T) atTop K := by
    have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact hTo).mp
      (ContMDiffMap.tendstoLocallyUniformlyOn_iteratedFDeriv_of_tendsto_manifoldWeakWhitney hρ x k
        (by exact_mod_cast le_top)) K hKT hK
    refine (h.congr (Eventually.of_forall fun i z hz ↦ ?_)).congr_right fun z hz ↦ ?_
    · exact (iteratedFDerivWithin_of_isOpen k hTo (hKT hz)).symm
    · exact (iteratedFDerivWithin_of_isOpen k hTo (hKT hz)).symm
  have hbc (k : ℕ) : TendstoUniformlyOn
      (fun i ↦ iteratedFDerivWithin ℝ k ((b i).toNondegenerateMetric.chartMetric x) T)
      (iteratedFDerivWithin ℝ k (bl.toNondegenerateMetric.chartMetric x) T) atTop K := by
    refine ((hb x k le_top K hKT hK).congr (Eventually.of_forall fun i z hz ↦ ?_)).congr_right
      fun z hz ↦ ?_
    · exact (iteratedFDerivWithin_of_isOpen k hTo (hKT hz)).symm
    · exact (iteratedFDerivWithin_of_isOpen k hTo (hKT hz)).symm
  have key := tendstoUniformlyOn_iteratedFDerivWithin_smul hTo.uniqueDiffOn hKT hK
    (fun i ↦ hsm (ρ i)) (hsm ρl)
    (fun i ↦ (b i).toNondegenerateMetric.contDiffOn_chartMetric x)
    (bl.toNondegenerateMetric.contDiffOn_chartMetric x) hρc hbc n
  refine (key.congr (Eventually.of_forall fun i z hz ↦ ?_)).congr_right fun z hz ↦ ?_
  · exact iteratedFDerivWithin_of_isOpen n hTo (hKT hz)
  · exact iteratedFDerivWithin_of_isOpen n hTo (hKT hz)

/-! ### The smooth topology on metrics -/

/-- Finitely many preferred charts cover `Y`. -/
theorem exists_finset_chart_cover :
    ∃ s : Finset Y, ∀ y : Y, ∃ x ∈ (s : Set Y),
      y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source := by
  obtain ⟨s, hs⟩ := (isCompact_univ (X := Y)).elim_finite_subcover
    (fun x : Y ↦ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source)
    (fun x ↦ (chartAt _ x).open_source) (fun y _ ↦ mem_iUnion.mpr ⟨y, mem_chart_source _ y⟩)
  exact ⟨s, fun y ↦ by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact ⟨x, hx, hy⟩⟩

/-- `Met(Y)` is second countable in the smooth topology (§1.2). -/
theorem secondCountableTopology_metric : SecondCountableTopology (Metric Y) := by
  obtain ⟨s, hs⟩ := exists_finset_chart_cover (Y := Y)
  have h := ContMDiffRiemannianMetric.chartCkTopology_eq_induced (I := 𝓡 2) (M := Y) ⊤ hs
  have : ∀ x : Y, LocallyCompactSpace (extChartAt (𝓡 2) x).target := fun x ↦
    (isOpen_extChartAt_target x).locallyCompactSpace
  change @SecondCountableTopology _ (ContMDiffRiemannianMetric.chartCkTopology ⊤)
  rw [h]
  let : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  apply TopologicalSpace.secondCountableTopology_induced

/-- Every closed surface carries a smooth metric. -/
theorem nonempty_metric : Nonempty (Metric Y) :=
  nonempty_contMDiffRiemannianMetric

/-! ### The leading term of the heat invariants (§11) -/

/-- A smooth function on `Y`, read on the copy `WithMetric b` of `Y`. -/
def toWithMetricFun (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) : C^∞⟮𝓡 2, WithMetric b; ℝ⟯ :=
  ⟨fun x ↦ ρ x.ofWithMetric, ρ.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩

/-- The leading term `Q_m(ρ)` of `(-1)^m I_m(ρ b_*)` in the proof of Lemma 4, in the form
`Q_m(ρ) = ∫_Y ρ^{-m-1} (Δ_*^{m/2} ρ)² dA_*` for even `m` and
`Q_m(ρ) = ∫_Y ρ^{-m-1} |∇_* Δ_*^{(m-1)/2} ρ|²_{b_*} dA_*` for odd `m`, where `Δ_*`, `∇_*` and
`dA_*` are those of `b_*`.

Deviation from the paper: (50) has the integrand `(d_m/4) ρ^{-m-1} |∇_*^{m-2} Δ_* ρ|²_{b_*}`.
The two quadratic forms have the same weight and the same principal symbol `|ξ|^{2m}_{b_*}`, so
their difference is, after integrations by parts, a sum of integrals of products of derivatives
of `ρ` of total order at most `2m` with at most one factor of order `m`, which Step 3 of the proof
bounds by `ε ‖ρ‖²_{H^m} + C_ε`. The constant `d_m/4` is part of the constant `d` of
`heatInvariant_sub_leadingTerm_le`. -/
def leadingTerm (m : ℕ) (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) : ℝ :=
  let u := toWithMetricFun b ρ
  let v := (⇑(smoothLaplaceBeltrami (𝓡 2) (WithMetric b)))^[m / 2] u
  ∫ x, (u x ^ (m + 1))⁻¹ *
      (if Even m then v x ^ 2 else inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) v x)
        (TauCeti.Manifold.mgradient (𝓡 2) v x))
    ∂riemannianVolume (𝓡 2) (WithMetric b)

/-- The integrand of the leading term `leadingTerm m b ρ` without its weight `ρ^{-m-1}`:
`(Δ_*^{m/2} ρ)²` for even `m` and `|∇_* Δ_*^{(m-1)/2} ρ|²_{b_*}` for odd `m`. -/
def leadingIntegrand (m : ℕ) (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) (x : WithMetric b) : ℝ :=
  let v := (⇑(smoothLaplaceBeltrami (𝓡 2) (WithMetric b)))^[m / 2] (toWithMetricFun b ρ)
  if Even m then v x ^ 2 else inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) v x)
    (TauCeti.Manifold.mgradient (𝓡 2) v x)

/-- The unweighted leading term `E_m(ρ)`: `‖Δ_*^{m/2} ρ‖²_{L²}` for even `m` and
`‖∇_* Δ_*^{(m-1)/2} ρ‖²_{L²}` for odd `m`, for the metric `b_*`. -/
def leadingEnergy (m : ℕ) (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) : ℝ :=
  ∫ x, leadingIntegrand m b ρ x ∂riemannianVolume (𝓡 2) (WithMetric b)

theorem leadingTerm_eq (m : ℕ) (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) :
    leadingTerm m b ρ = ∫ x, (toWithMetricFun b ρ x ^ (m + 1))⁻¹ * leadingIntegrand m b ρ x
      ∂riemannianVolume (𝓡 2) (WithMetric b) :=
  rfl

theorem leadingIntegrand_nonneg (m : ℕ) (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) (x : WithMetric b) :
    0 ≤ leadingIntegrand m b ρ x := by
  unfold leadingIntegrand
  split_ifs
  · positivity
  · exact real_inner_self_nonneg

/-- The unweighted leading term is the energy `E_m` of `ρ` on `WithMetric b`. -/
theorem leadingEnergy_eq_lapEnergy (m : ℕ) (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) :
    leadingEnergy m b ρ = lapEnergy m (toWithMetricFun b ρ) :=
  rfl

/-- A chart partition of `WithMetric b`. -/
theorem exists_chartPartition_withMetric (b : Metric Y) :
    ∃ (N : ℕ) (c : Fin N → WithMetric b)
      (ψ : ∀ i, 𝓓(⟨(chartAt (EuclideanSpace ℝ (Fin 2)) (c i)).target,
        (chartAt (EuclideanSpace ℝ (Fin 2)) (c i)).open_target⟩, ℝ)),
      ∀ y, ∑ i, (chartAt (EuclideanSpace ℝ (Fin 2)) (c i)).cutoffPullback
        (IsManifold.chart_mem_maximalAtlas (c i)) (ψ i) 1 y = 1 := by
  obtain ⟨N, c, ψ, h⟩ := (isCompact_univ (X := WithMetric b)).exists_sum_cutoffPullback_eq_one
    (E := EuclideanSpace ℝ (Fin 2))
  exact ⟨N, c, ψ, fun y ↦ h y (mem_univ y)⟩

/-- The Sobolev norm of `ρ` is bounded by the chart norm of its copy on `WithMetric b`, for any
chart partition of `WithMetric b`. -/
theorem exists_sobolevNorm_le_chartReading_withMetric (b : Metric Y) {N : ℕ}
    {c : Fin N → WithMetric b}
    {ψ : ∀ i, 𝓓(⟨(chartAt (EuclideanSpace ℝ (Fin 2)) (c i)).target,
        (chartAt (EuclideanSpace ℝ (Fin 2)) (c i)).open_target⟩, ℝ)}
    (hψ : ∀ y, ∑ i, (chartAt (EuclideanSpace ℝ (Fin 2)) (c i)).cutoffPullback
        (IsManifold.chart_mem_maximalAtlas (c i)) (ψ i) 1 y = 1) (s : ℝ) :
    ∃ C, ∀ ρ : C^∞⟮𝓡 2, Y; ℝ⟯,
      ‖chartReading (fun i ↦ IsManifold.chart_mem_maximalAtlas ((chartPartition Y).c i))
        (chartPartition Y).ψ s (complexify ρ)‖ ≤
      C * ‖chartReading (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ s
        (ContMDiffMap.ofReal (toWithMetricFun b ρ))‖ := by
  obtain ⟨C, hC⟩ := Diffeomorph.exists_norm_chartReading_compRightComplexAlgEquiv_le
    (WithMetric.diffeomorph b ∞).symm
    (he := fun i ↦ IsManifold.chart_mem_maximalAtlas ((chartPartition Y).c i))
    (ψ := (chartPartition Y).ψ) hψ s
  refine ⟨C, fun ρ ↦ ?_⟩
  convert hC (ContMDiffMap.ofReal (toWithMetricFun b ρ)) using 3
  ext x
  rw [Diffeomorph.compRightComplexAlgEquiv_apply, WithMetric.coe_diffeomorph_symm,
    ContMDiffMap.ofReal_apply]
  rfl

/-- The chart norm of the copy of `ρ` on `WithMetric b` is bounded by the Sobolev norm of
`ρ`. -/
theorem exists_chartReading_withMetric_le_sobolevNorm (b : Metric Y) {N : ℕ}
    {c : Fin N → WithMetric b}
    (ψ : ∀ i, 𝓓(⟨(chartAt (EuclideanSpace ℝ (Fin 2)) (c i)).target,
        (chartAt (EuclideanSpace ℝ (Fin 2)) (c i)).open_target⟩, ℝ)) (s : ℝ) :
    ∃ C, ∀ ρ : C^∞⟮𝓡 2, Y; ℝ⟯,
      ‖chartReading (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ s
        (ContMDiffMap.ofReal (toWithMetricFun b ρ))‖ ≤
      C * ‖chartReading (fun i ↦ IsManifold.chart_mem_maximalAtlas ((chartPartition Y).c i))
        (chartPartition Y).ψ s (complexify ρ)‖ := by
  obtain ⟨C, hC⟩ := Diffeomorph.exists_norm_chartReading_compRightComplexAlgEquiv_le
    (WithMetric.diffeomorph b ∞)
    (he := fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) (ψ := ψ)
    (chartPartition Y).sum_eq_one s
  refine ⟨C, fun ρ ↦ ?_⟩
  convert hC (complexify ρ) using 3
  ext x
  rw [Diffeomorph.compRightComplexAlgEquiv_apply, WithMetric.coe_diffeomorph,
    ContMDiffMap.ofReal_apply]
  rfl

/-- **Elliptic estimate** for one metric `b_*`: `‖ρ‖²_{H^m} ≤ C (E_m(ρ) + ‖ρ‖²_{L²})` for every
smooth `ρ`. For even `m` this is the elliptic estimate for `Δ_*^{m/2}`, of order `m`; for odd `m`
it is the elliptic estimate for `Δ_*^{(m-1)/2}`, of order `m - 1`, combined with
`‖v‖²_{H¹} ≤ C (‖∇_* v‖²_{L²} + ‖v‖²_{L²})` and the interpolation of `‖ρ‖_{H^{m-1}}` between
`‖ρ‖_{H^m}` and `‖ρ‖_{L²}`. -/
theorem exists_sobolevNorm_sq_le_leadingEnergy_of_metric (b : Metric Y) (m : ℕ) :
    ∃ C : ℝ, ∀ ρ : C^∞⟮𝓡 2, Y; ℝ⟯,
      sobolevNorm m ρ ^ 2 ≤ C * (leadingEnergy m b ρ +
        ∫ x, toWithMetricFun b ρ x ^ 2 ∂riemannianVolume (𝓡 2) (WithMetric b)) := by
  obtain ⟨N, c, ψ, hψ⟩ := exists_chartPartition_withMetric b
  obtain ⟨C1, hC1⟩ := exists_sobolevNorm_le_chartReading_withMetric b hψ m
  obtain ⟨C2, hC2⟩ := exists_norm_chartReading_sq_le_lapEnergy
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ hψ m
  refine ⟨C1 ^ 2 * C2, fun ρ ↦ ?_⟩
  have h1 := pow_le_pow_left₀ (sobolevNorm_nonneg m ρ) (hC1 ρ) 2
  have h2 := mul_le_mul_of_nonneg_left (hC2 (toWithMetricFun b ρ)) (sq_nonneg C1)
  rw [leadingEnergy_eq_lapEnergy, ← lapEnergy_zero]
  calc sobolevNorm m ρ ^ 2 ≤ _ := h1
    _ = C1 ^ 2 * _ := mul_pow _ _ _
    _ ≤ _ := h2
    _ = _ := by ring

/-- **Boundedness** of the unweighted leading term for one metric `b_*`:
`E_m(ρ) ≤ C ‖ρ‖²_{H^m}`, since `Δ_*^{m/2}` (or `∇_* Δ_*^{(m-1)/2}`) is a differential operator of
order `m` with smooth coefficients. -/
theorem exists_leadingEnergy_le_sobolevNorm_sq_of_metric (b : Metric Y) (m : ℕ) :
    ∃ C : ℝ, ∀ ρ : C^∞⟮𝓡 2, Y; ℝ⟯, leadingEnergy m b ρ ≤ C * sobolevNorm m ρ ^ 2 := by
  obtain ⟨N, c, ψ, hψ⟩ := exists_chartPartition_withMetric b
  obtain ⟨C1, hC1⟩ := exists_chartReading_withMetric_le_sobolevNorm b ψ m
  obtain ⟨C2, hC2⟩ := exists_lapEnergy_le_norm_chartReading_sq
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ hψ m
  refine ⟨|C2| * C1 ^ 2, fun ρ ↦ ?_⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC1 ρ) 2
  rw [leadingEnergy_eq_lapEnergy]
  calc _ ≤ C2 * _ := hC2 (toWithMetricFun b ρ)
    _ ≤ |C2| * _ := mul_le_mul_of_nonneg_right (le_abs_self C2) (sq_nonneg _)
    _ ≤ |C2| * (C1 * sobolevNorm m ρ) ^ 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C2)
    _ = _ := by ring

/-! ### Continuity of the leading term in the metric -/

omit [IsClosedSurface Y] in
theorem complexify_add (f g : C^∞⟮𝓡 2, Y; ℝ⟯) : complexify (f + g) = complexify f + complexify g := by
  ext x
  exact Complex.ofReal_add (f x) (g x)

omit [IsClosedSurface Y] in
theorem complexify_sub (f g : C^∞⟮𝓡 2, Y; ℝ⟯) : complexify (f - g) = complexify f - complexify g := by
  ext x
  exact Complex.ofReal_sub (f x) (g x)

omit [IsClosedSurface Y] in
theorem complexify_zero : complexify (0 : C^∞⟮𝓡 2, Y; ℝ⟯) = 0 := by
  ext x
  exact Complex.ofReal_zero

theorem sobolevNorm_zero (m : ℕ) : sobolevNorm m (0 : C^∞⟮𝓡 2, Y; ℝ⟯) = 0 := by
  simp [sobolevNorm, complexify_zero]

theorem sobolevNorm_add_le (m : ℕ) (f g : C^∞⟮𝓡 2, Y; ℝ⟯) :
    sobolevNorm m (f + g) ≤ sobolevNorm m f + sobolevNorm m g := by
  simp only [sobolevNorm, complexify_add, map_add]
  exact norm_add_le _ _

theorem sobolevNorm_sub_le (m : ℕ) (f g : C^∞⟮𝓡 2, Y; ℝ⟯) :
    sobolevNorm m (f - g) ≤ sobolevNorm m f + sobolevNorm m g := by
  simp only [sobolevNorm, complexify_sub, map_sub]
  exact norm_sub_le _ _

theorem toWithMetricFun_sub (b : Metric Y) (f g : C^∞⟮𝓡 2, Y; ℝ⟯) :
    toWithMetricFun b (f - g) = toWithMetricFun b f - toWithMetricFun b g := by
  ext x
  rfl

/-- The Laplacian `Δ_b = div_b grad_b` of a metric `b`, acting on the smooth functions on `Y`. -/
def lapY (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) : C^∞⟮𝓡 2, Y; ℝ⟯ :=
  ⟨fun x ↦ smoothLaplaceBeltrami (𝓡 2) (WithMetric b) (toWithMetricFun b f)
      (WithMetric.toWithMetric b x),
    (smoothLaplaceBeltrami (𝓡 2) (WithMetric b) (toWithMetricFun b f)).contMDiff.comp
      WithMetric.contMDiff_toWithMetric⟩

theorem toWithMetricFun_lapY (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) :
    toWithMetricFun b (lapY b f) = smoothLaplaceBeltrami (𝓡 2) (WithMetric b) (toWithMetricFun b f) := by
  ext x
  rfl

theorem toWithMetricFun_iterate_lapY (b : Metric Y) (k : ℕ) (f : C^∞⟮𝓡 2, Y; ℝ⟯) :
    toWithMetricFun b ((lapY b)^[k] f) =
      (⇑(smoothLaplaceBeltrami (𝓡 2) (WithMetric b)))^[k] (toWithMetricFun b f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toWithMetricFun_lapY, ih]

theorem lapY_sub (b : Metric Y) (f g : C^∞⟮𝓡 2, Y; ℝ⟯) :
    lapY b (f - g) = lapY b f - lapY b g := by
  ext x
  show smoothLaplaceBeltrami (𝓡 2) (WithMetric b) (toWithMetricFun b (f - g)) _ =
    smoothLaplaceBeltrami (𝓡 2) (WithMetric b) (toWithMetricFun b f) _ -
      smoothLaplaceBeltrami (𝓡 2) (WithMetric b) (toWithMetricFun b g) _
  rw [toWithMetricFun_sub, map_sub]
  rfl

/-- The leading term of order `m = j + 2k`, `j = m % 2`, is the energy of order `j` of
`Δ_b^k ρ`. -/
theorem leadingEnergy_eq_lapEnergy_iterate (m : ℕ) (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) :
    leadingEnergy m b ρ = lapEnergy (m % 2) (toWithMetricFun b ((lapY b)^[m / 2] ρ)) := by
  rw [leadingEnergy_eq_lapEnergy, toWithMetricFun_iterate_lapY, ← lapEnergy_add_two_mul,
    Nat.mod_add_div]

theorem lapY_apply (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (y : Y) : lapY b f y = lapAt b f y := by
  show smoothLaplaceBeltrami (𝓡 2) (WithMetric b) (toWithMetricFun b f)
    (WithMetric.toWithMetric b y) = _
  rw [smoothLaplaceBeltrami_apply]
  rfl

theorem complexify_lapY_sub_apply (b b₀ : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (y : Y) :
    complexify (lapY b f - lapY b₀ f) y = ((lapAt b f y - lapAt b₀ f y : ℝ) : ℂ) := by
  rw [← lapY_apply, ← lapY_apply]
  rfl

/-- **Continuity of the Laplacian in the metric**: as an operator `H^{s+2}(Y) → H^s(Y)`, `Δ_b`
tends to `Δ_{b₀}` in norm as `b → b₀` in the smooth topology. In a chart,
`Δ_b - Δ_{b₀} = ∑_{|α| ≤ 2} a_α ∂^α` with coefficients `a_α` built from `b`, `b⁻¹`, `√det b`
and their first derivatives, minus the same for `b₀`; these coefficients tend to `0` with all
their derivatives, uniformly on compact subsets of the chart targets, and
`‖a ∂^α u‖_{H^s} ≤ C ‖a‖_{C^s} ‖u‖_{H^{s+|α|}}` for a cutoff `u`. -/
theorem eventually_sobolevNorm_lapY_sub_le (b₀ : Metric Y) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 b₀, ∀ f : C^∞⟮𝓡 2, Y; ℝ⟯,
      sobolevNorm s (lapY b f - lapY b₀ f) ≤ ε * sobolevNorm (s + 2) f := by
  set P := chartPartition Y with hP
  have hloc (i : Fin P.N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ > 0, ∀ᶠ b in 𝓝 b₀, ∀ f : C^∞⟮𝓡 2, Y; ℝ⟯,
      ‖chartReading (fun i ↦ IsManifold.chart_mem_maximalAtlas (P.c i)) P.ψ (s : ℝ)
        (complexify (lapY b f - lapY b₀ f)) i‖ ≤ δ * (C * sobolevNorm (s + 2) f) := by
    obtain ⟨χ, hχ⟩ := exists_cutoff_eventually_norm_lap_sub_le b₀ (P.c i) (P.ψ i) (s : ℝ)
    obtain ⟨C, hC⟩ := exists_norm_chartReading_le
      (fun i ↦ IsManifold.chart_mem_maximalAtlas (P.c i)) P.ψ
      (fun _ : Unit ↦ IsManifold.chart_mem_maximalAtlas (P.c i)) (fun _ ↦ χ) P.sum_eq_one
      ((s + 2 : ℕ) : ℝ)
    refine ⟨|C|, abs_nonneg _, fun δ hδ ↦ ?_⟩
    filter_upwards [hχ δ hδ] with b hb f
    have h1 := hb f (complexify (lapY b f - lapY b₀ f)) (complexify f) (complexify_lapY_sub_apply b b₀ f)
      (fun y ↦ by rfl)
    have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM ((s : ℝ) + 2) 2
        ((chartAt (EuclideanSpace ℝ (Fin 2)) (P.c i)).cutoffPushforwardSchwartz
          (IsManifold.chart_mem_maximalAtlas (P.c i)) χ (complexify f))‖ ≤
        |C| * sobolevNorm (s + 2) f := by
      have h := hC (complexify f)
      rw [← chartReading_apply (fun _ : Unit ↦ IsManifold.chart_mem_maximalAtlas (P.c i))
        (fun _ ↦ χ) _ (complexify f) ()]
      have e : ((s : ℝ) + 2) = ((s + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [e]
      exact (PiLp.norm_apply_le _ ()).trans (h.trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)))
    rw [chartReading_apply]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hδ.le)
  choose C hC0 hC using hloc
  set S := ∑ i, C i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hC0 i
  have hδ : 0 < ε / (S + 1) := by positivity
  filter_upwards [Filter.eventually_all.2 fun i ↦ hC i _ hδ] with b hb f
  calc sobolevNorm s (lapY b f - lapY b₀ f)
      ≤ ∑ i, ‖chartReading (fun i ↦ IsManifold.chart_mem_maximalAtlas (P.c i)) P.ψ (s : ℝ)
        (complexify (lapY b f - lapY b₀ f)) i‖ := PiLp.norm_le_sum_norm _
    _ ≤ ∑ i, ε / (S + 1) * (C i * sobolevNorm (s + 2) f) :=
        Finset.sum_le_sum fun i _ ↦ hb i f
    _ = ε * (S / (S + 1)) * sobolevNorm (s + 2) f := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← hS]; field_simp
    _ ≤ ε * 1 * sobolevNorm (s + 2) f := by
        gcongr
        · exact sobolevNorm_nonneg _ _
        · rw [div_le_one (by linarith)]; linarith
    _ = ε * sobolevNorm (s + 2) f := by ring

/-- The Laplacian of one metric is bounded `H^{s+2}(Y) → H^s(Y)`. -/
theorem exists_sobolevNorm_lapY_le (b : Metric Y) (s : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ f : C^∞⟮𝓡 2, Y; ℝ⟯, sobolevNorm s (lapY b f) ≤ C * sobolevNorm (s + 2) f := by
  obtain ⟨N, c, ψ, hψ⟩ := exists_chartPartition_withMetric b
  obtain ⟨C1, hC1⟩ := exists_sobolevNorm_le_chartReading_withMetric b hψ s
  obtain ⟨C2, hC2⟩ := exists_norm_chartReading_laplace_le
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ hψ (s : ℝ)
  obtain ⟨C3, hC3⟩ := exists_chartReading_withMetric_le_sobolevNorm b ψ ((s + 2 : ℕ) : ℝ)
  refine ⟨|C1| * |C2| * |C3|, by positivity, fun f ↦ ?_⟩
  have h1 := hC1 (lapY b f)
  rw [toWithMetricFun_lapY] at h1
  have h2 := hC2 (toWithMetricFun b f)
  have h3 := hC3 f
  rw [show ((s + 2 : ℕ) : ℝ) = (s : ℝ) + 2 by push_cast; ring] at h3
  change ‖chartReading _ _ (s : ℝ) (complexify (lapY b f))‖ ≤ _ * ‖chartReading _ _ ((s + 2 : ℕ) : ℝ) (complexify f)‖
  rw [show ((s + 2 : ℕ) : ℝ) = (s : ℝ) + 2 by push_cast; ring]
  have hn1 := norm_nonneg (chartReading (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ (s : ℝ)
    (ContMDiffMap.ofReal (smoothLaplaceBeltrami (𝓡 2) (WithMetric b) (toWithMetricFun b f))))
  have hn2 := norm_nonneg (chartReading (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ
    ((s : ℝ) + 2) (ContMDiffMap.ofReal (toWithMetricFun b f)))
  calc _ ≤ C1 * _ := h1
    _ ≤ |C1| * _ := mul_le_mul_of_nonneg_right (le_abs_self _) hn1
    _ ≤ |C1| * (C2 * _) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ ≤ |C1| * (|C2| * _) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_abs_self _) hn2) (abs_nonneg _)
    _ ≤ |C1| * (|C2| * (C3 * _)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) (abs_nonneg _)
    _ ≤ |C1| * (|C2| * (|C3| * _)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
          (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by ring

/-- The powers of the Laplacian of one metric: `‖Δ_b^k f‖_{H^s} ≤ C ‖f‖_{H^{s+2k}}`. -/
theorem exists_sobolevNorm_iterate_lapY_le (b : Metric Y) (k : ℕ) :
    ∀ s : ℕ, ∃ C, 0 ≤ C ∧ ∀ f : C^∞⟮𝓡 2, Y; ℝ⟯,
      sobolevNorm s ((lapY b)^[k] f) ≤ C * sobolevNorm (s + 2 * k) f := by
  induction k with
  | zero => exact fun s ↦ ⟨1, zero_le_one, fun f ↦ by simp⟩
  | succ k ih =>
    intro s
    obtain ⟨C1, hC1, h1⟩ := exists_sobolevNorm_lapY_le b s
    obtain ⟨C2, hC2, h2⟩ := ih (s + 2)
    refine ⟨C2 * C1, by positivity, fun f ↦ ?_⟩
    rw [Function.iterate_succ_apply', show s + 2 * (k + 1) = s + 2 + 2 * k by ring]
    calc _ ≤ C1 * sobolevNorm (s + 2) ((lapY b)^[k] f) := h1 _
      _ ≤ C1 * (C2 * sobolevNorm (s + 2 + 2 * k) f) := mul_le_mul_of_nonneg_left (h2 f) hC1
      _ = _ := by ring

/-- **Continuity of the powers of the Laplacian in the metric**:
`‖Δ_b^k f - Δ_{b₀}^k f‖_{H^s} ≤ ε ‖f‖_{H^{s+2k}}` for `b` near `b₀`. -/
theorem eventually_sobolevNorm_iterate_lapY_sub_le (b₀ : Metric Y) (k : ℕ) :
    ∀ (s : ℕ) {ε : ℝ}, 0 < ε → ∀ᶠ b in 𝓝 b₀, ∀ f : C^∞⟮𝓡 2, Y; ℝ⟯,
      sobolevNorm s ((lapY b)^[k] f - (lapY b₀)^[k] f) ≤ ε * sobolevNorm (s + 2 * k) f := by
  induction k with
  | zero =>
    intro s ε hε
    refine Eventually.of_forall fun b f ↦ ?_
    simp only [Function.iterate_zero, id, sub_self, sobolevNorm_zero]
    exact mul_nonneg hε.le (sobolevNorm_nonneg _ _)
  | succ k ih =>
    intro s ε hε
    obtain ⟨C, hC, hCb⟩ := exists_sobolevNorm_lapY_le b₀ s
    obtain ⟨Ck, hCk, hCkb⟩ := exists_sobolevNorm_iterate_lapY_le b₀ k (s + 2)
    have hε1 : 0 < ε / (2 * (C + 1)) := by positivity
    have hε2 : 0 < ε / (2 * (Ck + 1)) := by positivity
    filter_upwards [ih (s + 2) hε1, eventually_sobolevNorm_lapY_sub_le b₀ s one_pos,
      eventually_sobolevNorm_lapY_sub_le b₀ s hε2] with b hk h1 h2 f
    set Db := (lapY b)^[k] f
    set D0 := (lapY b₀)^[k] f
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show s + 2 * (k + 1) = s + 2 + 2 * k by ring]
    have e : lapY b Db - lapY b₀ D0 =
        (lapY b (Db - D0) - lapY b₀ (Db - D0)) + lapY b₀ (Db - D0) +
          (lapY b D0 - lapY b₀ D0) := by
      rw [lapY_sub, lapY_sub]
      abel
    rw [e]
    have hx := hk f
    have hy := h1 (Db - D0)
    have hz := hCb (Db - D0)
    have hw := h2 D0
    have hv := hCkb f
    have hT := sobolevNorm_add_le s (lapY b (Db - D0) - lapY b₀ (Db - D0) + lapY b₀ (Db - D0))
      (lapY b D0 - lapY b₀ D0)
    have hT' := sobolevNorm_add_le s (lapY b (Db - D0) - lapY b₀ (Db - D0)) (lapY b₀ (Db - D0))
    set F := sobolevNorm (s + 2 + 2 * k) f
    have hF : 0 ≤ F := sobolevNorm_nonneg _ _
    have hDD : 0 ≤ sobolevNorm (s + 2) (Db - D0) := sobolevNorm_nonneg _ _
    have hD0 : 0 ≤ sobolevNorm (s + 2) D0 := sobolevNorm_nonneg _ _
    have hA : (1 + C) * sobolevNorm (s + 2) (Db - D0) ≤ (1 + C) * (ε / (2 * (C + 1)) * F) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    have hB : ε / (2 * (Ck + 1)) * sobolevNorm (s + 2) D0 ≤ ε / (2 * (Ck + 1)) * (Ck * F) :=
      mul_le_mul_of_nonneg_left hv hε2.le
    have hA' : (1 + C) * (ε / (2 * (C + 1)) * F) = ε / 2 * F := by
      field_simp
      ring
    have hB' : ε / (2 * (Ck + 1)) * (Ck * F) ≤ ε / 2 * F := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hε.le hF]
    linarith

/-- **Change of the metric in the energies of order `0` and `1`**: if `b` and `b₀` are comparable
with the factor `c² ≥ 1`, then `|E_j^b(w) - E_j^{b₀}(w)| ≤ (c⁴ - 1) E_j^{b₀}(w)` for `j ≤ 1`. -/
theorem abs_lapEnergy_withMetric_sub_le {b b₀ : Metric Y} {c : ℝ} (hc : 1 ≤ c)
    (h₁ : ∀ x (v : TangentSpace (𝓡 2) x), b.inner x v v ≤ c ^ 2 * b₀.inner x v v)
    (h₂ : ∀ x (v : TangentSpace (𝓡 2) x), b₀.inner x v v ≤ c ^ 2 * b.inner x v v)
    {j : ℕ} (hj : j ≤ 1) (w : C^∞⟮𝓡 2, Y; ℝ⟯) :
    |lapEnergy j (toWithMetricFun b w) - lapEnergy j (toWithMetricFun b₀ w)| ≤
      (c ^ 4 - 1) * lapEnergy j (toWithMetricFun b₀ w) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have hc4 : c ^ 2 ≤ c ^ 4 := pow_le_pow_right₀ hc (by norm_num)
  have hE0 := lapEnergy_nonneg j (toWithMetricFun b₀ w)
  interval_cases j
  · have hab : lapEnergy 0 (toWithMetricFun b w) ≤ c ^ 2 * lapEnergy 0 (toWithMetricFun b₀ w) := by
      rw [lapEnergy_zero, lapEnergy_zero]
      exact integral_sq_le_of_inner_le hc0 h₁ (map_continuous w)
    have hba : lapEnergy 0 (toWithMetricFun b₀ w) ≤ c ^ 2 * lapEnergy 0 (toWithMetricFun b w) := by
      rw [lapEnergy_zero, lapEnergy_zero]
      exact integral_sq_le_of_inner_le hc0 h₂ (map_continuous w)
    refine (abs_sub_le_of_le_mul hE0 hc2 hab hba).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hE0
  · have hc4' : 1 ≤ c ^ 4 := one_le_pow₀ hc
    have hab : lapEnergy 1 (toWithMetricFun b w) ≤ c ^ 4 * lapEnergy 1 (toWithMetricFun b₀ w) := by
      rw [lapEnergy_one, lapEnergy_one]
      exact integral_norm_sq_mgradient_le_of_inner_le hc0 h₁ h₂ w.contMDiff
    have hba : lapEnergy 1 (toWithMetricFun b₀ w) ≤ c ^ 4 * lapEnergy 1 (toWithMetricFun b w) := by
      rw [lapEnergy_one, lapEnergy_one]
      exact integral_norm_sq_mgradient_le_of_inner_le hc0 h₂ h₁ w.contMDiff
    exact abs_sub_le_of_le_mul hE0 hc4' hab hba

/-- The energies of order `j ≤ 1` for one metric, on `Y`: they are bounded quadratic forms on
`H^j(Y)`. -/
theorem exists_abs_lapEnergy_withMetric_sub_le (b₀ : Metric Y) {j : ℕ} (hj : j ≤ 1) :
    ∃ A, 0 ≤ A ∧ ∀ x y : C^∞⟮𝓡 2, Y; ℝ⟯,
      |lapEnergy j (toWithMetricFun b₀ x) - lapEnergy j (toWithMetricFun b₀ y)| ≤
          A * sobolevNorm j (x - y) * (sobolevNorm j x + sobolevNorm j y) ∧
        lapEnergy j (toWithMetricFun b₀ x) ≤ A * sobolevNorm j x ^ 2 := by
  obtain ⟨N, c, ψ, hψ⟩ := exists_chartPartition_withMetric b₀
  obtain ⟨A, hA, hAb⟩ := exists_abs_lapEnergy_sub_le
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ hψ hj
  obtain ⟨C, hC⟩ := exists_chartReading_withMetric_le_sobolevNorm b₀ ψ (j : ℝ)
  set D := |C|
  have hR (w : C^∞⟮𝓡 2, Y; ℝ⟯) :
      ‖chartReading (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ (j : ℝ)
        (ContMDiffMap.ofReal (toWithMetricFun b₀ w))‖ ≤ D * sobolevNorm j w :=
    (hC w).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sobolevNorm_nonneg _ _))
  have hD : 0 ≤ D := abs_nonneg _
  refine ⟨A * D ^ 2, by positivity, fun x y ↦ ⟨?_, ?_⟩⟩
  · have h := (hAb (toWithMetricFun b₀ x) (toWithMetricFun b₀ y)).1
    rw [← toWithMetricFun_sub] at h
    refine h.trans ?_
    have h1 := hR (x - y)
    have h2 := add_le_add (hR x) (hR y)
    calc _ ≤ A * (D * sobolevNorm j (x - y)) * (D * sobolevNorm j x + D * sobolevNorm j y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) h2 (by positivity)
            (mul_nonneg hA (mul_nonneg hD (sobolevNorm_nonneg _ _)))
      _ = _ := by ring
  · refine (hAb (toWithMetricFun b₀ x) (toWithMetricFun b₀ x)).2.trans ?_
    calc _ ≤ A * (D * sobolevNorm j x) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR x) 2) hA
      _ = _ := by ring

/-- For every `δ > 0` there is `c > 1` with `c⁴ - 1 ≤ δ`. -/
theorem exists_one_lt_pow_four_sub_one_le {δ : ℝ} (hδ : 0 < δ) : ∃ c, 1 < c ∧ c ^ 4 - 1 ≤ δ := by
  set t := min 1 (δ / 15)
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htd : t ≤ δ / 15 := min_le_right _ _
  refine ⟨1 + t, by linarith, ?_⟩
  nlinarith [mul_nonneg ht0.le ht0.le, mul_nonneg (mul_nonneg ht0.le ht0.le) ht0.le,
    mul_le_mul_of_nonneg_left ht1 ht0.le,
    mul_le_mul_of_nonneg_left ht1 (mul_nonneg ht0.le ht0.le),
    mul_le_mul_of_nonneg_left ht1 (mul_nonneg (mul_nonneg ht0.le ht0.le) ht0.le)]

/-- **Continuity in the metric** of the unweighted leading term and of the `L²` norm, uniformly
on bounded sets of `H^m`: for metrics `b` near `b₀` in the smooth topology,
`|E_m^b(ρ) - E_m^{b₀}(ρ)| ≤ ε ‖ρ‖²_{H^m}` and `|‖ρ‖²_{L²(b)} - ‖ρ‖²_{L²(b₀)}| ≤ ε ‖ρ‖²_{H^m}`.
The coefficients of the operator `Δ_b^{m/2}` (or `∇_b Δ_b^{(m-1)/2}`) and the density of `dA_b`
depend continuously on finitely many derivatives of `b`. -/
theorem eventually_abs_leadingEnergy_sub_le (b₀ : Metric Y) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 b₀, ∀ ρ : C^∞⟮𝓡 2, Y; ℝ⟯,
      |leadingEnergy m b ρ - leadingEnergy m b₀ ρ| ≤ ε * sobolevNorm m ρ ^ 2 ∧
      |∫ x, toWithMetricFun b ρ x ^ 2 ∂riemannianVolume (𝓡 2) (WithMetric b) -
        ∫ x, toWithMetricFun b₀ ρ x ^ 2 ∂riemannianVolume (𝓡 2) (WithMetric b₀)| ≤
        ε * sobolevNorm m ρ ^ 2 := by
  set j := m % 2
  set k := m / 2
  have hj : j ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt m two_pos)
  have hm : j + 2 * k = m := Nat.mod_add_div m 2
  obtain ⟨A, hA, hAb⟩ := exists_abs_lapEnergy_withMetric_sub_le b₀ hj
  obtain ⟨A0, hA0, hA0b⟩ := exists_abs_lapEnergy_withMetric_sub_le b₀ (j := 0) zero_le_one
  obtain ⟨B, hB, hBb⟩ := exists_sobolevNorm_iterate_lapY_le b₀ k j
  set K := A * (B + 1) ^ 2 + A0 + 1
  have hK : 0 < K := by positivity
  obtain ⟨c, hc1, hc4⟩ := exists_one_lt_pow_four_sub_one_le (δ := ε / (2 * K)) (by positivity)
  set η := min 1 (ε / (2 * (A * (2 * B + 1) + 1)))
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / (2 * (A * (2 * B + 1) + 1)) := min_le_right _ _
  filter_upwards [eventually_inner_le b₀ hc1,
    eventually_sobolevNorm_iterate_lapY_sub_le b₀ k j hη0] with b hb hdiff ρ
  have h₁ : ∀ x (v : TangentSpace (𝓡 2) x), b.inner x v v ≤ c ^ 2 * b₀.inner x v v :=
    fun x v ↦ (hb x v).1
  have h₂ : ∀ x (v : TangentSpace (𝓡 2) x), b₀.inner x v v ≤ c ^ 2 * b.inner x v v :=
    fun x v ↦ (hb x v).2
  set R := sobolevNorm m ρ
  have hR : 0 ≤ R := sobolevNorm_nonneg _ _
  have hc4' : 0 ≤ c ^ 4 - 1 := by nlinarith [one_le_pow₀ (n := 4) hc1.le]
  have hcK : (c ^ 4 - 1) * K ≤ ε / 2 := by
    calc (c ^ 4 - 1) * K ≤ ε / (2 * K) * K := mul_le_mul_of_nonneg_right hc4 hK.le
      _ = ε / 2 := by field_simp
  constructor
  · rw [leadingEnergy_eq_lapEnergy_iterate, leadingEnergy_eq_lapEnergy_iterate]
    set vb := (lapY b)^[k] ρ
    set v0 := (lapY b₀)^[k] ρ
    have hd : sobolevNorm j (vb - v0) ≤ η * R := by
      have := hdiff ρ
      rwa [hm] at this
    have h0 : sobolevNorm j v0 ≤ B * R := by
      have := hBb ρ
      rwa [hm] at this
    have hvb : sobolevNorm j vb ≤ (B + 1) * R := by
      have := sobolevNorm_add_le j (vb - v0) v0
      rw [sub_add_cancel] at this
      nlinarith [mul_le_mul_of_nonneg_right hη1 hR]
    have hS1 := abs_lapEnergy_withMetric_sub_le hc1.le h₁ h₂ hj vb
    have hS2 := (hAb vb v0).1
    have hS3 := (hAb vb vb).2
    have hvb0 := sobolevNorm_nonneg j vb
    have hv00 := sobolevNorm_nonneg j v0
    have hdd0 := sobolevNorm_nonneg j (vb - v0)
    have hT1 : (c ^ 4 - 1) * lapEnergy j (toWithMetricFun b₀ vb) ≤ ε / 2 * R ^ 2 := by
      have hvb2 : sobolevNorm j vb ^ 2 ≤ ((B + 1) * R) ^ 2 := pow_le_pow_left₀ hvb0 hvb 2
      calc _ ≤ (c ^ 4 - 1) * (A * sobolevNorm j vb ^ 2) := mul_le_mul_of_nonneg_left hS3 hc4'
        _ ≤ (c ^ 4 - 1) * (A * ((B + 1) * R) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvb2 hA) hc4'
        _ ≤ (c ^ 4 - 1) * (K * R ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hc4'
          have : A * ((B + 1) * R) ^ 2 = A * (B + 1) ^ 2 * R ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
        _ = (c ^ 4 - 1) * K * R ^ 2 := by ring
        _ ≤ ε / 2 * R ^ 2 := mul_le_mul_of_nonneg_right hcK (sq_nonneg R)
    have hT2 : A * sobolevNorm j (vb - v0) * (sobolevNorm j vb + sobolevNorm j v0) ≤
        ε / 2 * R ^ 2 := by
      have hsum : sobolevNorm j vb + sobolevNorm j v0 ≤ (2 * B + 1) * R := by linarith
      calc _ ≤ A * (η * R) * ((2 * B + 1) * R) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hd hA) hsum (by positivity) (by positivity)
        _ = η * (A * (2 * B + 1)) * R ^ 2 := by ring
        _ ≤ ε / 2 * R ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)
          have hpos : 0 < A * (2 * B + 1) + 1 := by positivity
          calc η * (A * (2 * B + 1)) ≤ ε / (2 * (A * (2 * B + 1) + 1)) * (A * (2 * B + 1) + 1) :=
                mul_le_mul hηε (by linarith) (by positivity) (by positivity)
            _ = ε / 2 := by field_simp
    have e : lapEnergy j (toWithMetricFun b vb) - lapEnergy j (toWithMetricFun b₀ v0) =
        (lapEnergy j (toWithMetricFun b vb) - lapEnergy j (toWithMetricFun b₀ vb)) +
          (lapEnergy j (toWithMetricFun b₀ vb) - lapEnergy j (toWithMetricFun b₀ v0)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  · have hS1 := abs_lapEnergy_withMetric_sub_le hc1.le h₁ h₂ (j := 0) zero_le_one ρ
    have hS3 := (hA0b ρ ρ).2
    rw [lapEnergy_zero, lapEnergy_zero] at hS1
    rw [lapEnergy_zero] at hS3
    have hmono : sobolevNorm 0 ρ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (sobolevNorm_nonneg _ _) (sobolevNorm_mono (Nat.zero_le m) ρ) 2
    refine hS1.trans ?_
    calc _ ≤ (c ^ 4 - 1) * (A0 * sobolevNorm 0 ρ ^ 2) := mul_le_mul_of_nonneg_left hS3 hc4'
      _ ≤ (c ^ 4 - 1) * (K * R ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hc4'
          refine (mul_le_mul_of_nonneg_left hmono hA0).trans ?_
          exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (B + 1)]) (sq_nonneg R)
      _ = (c ^ 4 - 1) * K * R ^ 2 := by ring
      _ ≤ ε / 2 * R ^ 2 := mul_le_mul_of_nonneg_right hcK (sq_nonneg R)
      _ ≤ ε * R ^ 2 := by nlinarith [sq_nonneg R]

theorem leadingEnergy_nonneg (m : ℕ) (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) :
    0 ≤ leadingEnergy m b ρ :=
  integral_nonneg (leadingIntegrand_nonneg m b ρ)

/-- **Uniform elliptic estimate** for the unweighted leading term: on a compact set `𝒦` of
metrics there is `C` with `‖ρ‖²_{H^m} ≤ C (E_m(ρ) + ‖ρ‖²_{L²})` for every `b_* ∈ 𝒦` and every
smooth `ρ`, where `E_m` and `L²` are those of `b_*`. For one metric this is the elliptic estimate
for `Δ_*^{m/2}` (even `m`) or for `∇_* Δ_*^{(m-1)/2}` (odd `m`); the constant depends on finitely
many derivatives of the metric and on its ellipticity constants, which are bounded on `𝒦`. It
follows from the estimate for one metric `exists_sobolevNorm_sq_le_leadingEnergy_of_metric` and the
continuity in the metric `eventually_abs_leadingEnergy_sub_le`. -/
theorem exists_sobolevNorm_sq_le_leadingEnergy {K : Set (Metric Y)} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ, ∀ b ∈ K, ∀ ρ : C^∞⟮𝓡 2, Y; ℝ⟯,
      sobolevNorm m ρ ^ 2 ≤ C * (leadingEnergy m b ρ +
        ∫ x, toWithMetricFun b ρ x ^ 2 ∂riemannianVolume (𝓡 2) (WithMetric b)) := by
  have hnn (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) : 0 ≤ leadingEnergy m b ρ +
      ∫ x, toWithMetricFun b ρ x ^ 2 ∂riemannianVolume (𝓡 2) (WithMetric b) :=
    add_nonneg (leadingEnergy_nonneg m b ρ) (integral_nonneg fun _ ↦ sq_nonneg _)
  refine exists_forall_of_eventually_of_isCompact hK _
    (fun C C' b h hb ρ ↦ (hb ρ).trans (mul_le_mul_of_nonneg_right h (hnn b ρ))) fun b₀ ↦ ?_
  obtain ⟨C₀, hC₀⟩ := exists_sobolevNorm_sq_le_leadingEnergy_of_metric b₀ m
  set D := max C₀ 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨2 * D, ?_⟩
  filter_upwards [eventually_abs_leadingEnergy_sub_le b₀ m (ε := (4 * D)⁻¹) (by positivity)]
    with b hb ρ
  obtain ⟨h1, h2⟩ := hb ρ
  rw [abs_le] at h1 h2
  have h0 := (hC₀ ρ).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (hnn b₀ ρ))
  have hS := sq_nonneg (sobolevNorm m ρ)
  have : D * (leadingEnergy m b₀ ρ +
        ∫ x, toWithMetricFun b₀ ρ x ^ 2 ∂riemannianVolume (𝓡 2) (WithMetric b₀)) ≤
      D * (leadingEnergy m b ρ +
        ∫ x, toWithMetricFun b ρ x ^ 2 ∂riemannianVolume (𝓡 2) (WithMetric b)) +
        D * (2 * ((4 * D)⁻¹ * sobolevNorm m ρ ^ 2)) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hD.le
  have hDe : D * (2 * ((4 * D)⁻¹ * sobolevNorm m ρ ^ 2)) = sobolevNorm m ρ ^ 2 / 2 := by
    field_simp
    ring
  linarith


/-- **Uniform boundedness** of the unweighted leading term: on a compact set `𝒦` of metrics there
is `C` with `E_m(ρ) ≤ C ‖ρ‖²_{H^m}` for every `b_* ∈ 𝒦` and every smooth `ρ`. The operator
`Δ_*^{m/2}` (or `∇_* Δ_*^{(m-1)/2}`) has order `m`, with coefficients bounded in every `C^k` on
`𝒦`. It follows from the bound for one metric `exists_leadingEnergy_le_sobolevNorm_sq_of_metric`
and the continuity in the metric `eventually_abs_leadingEnergy_sub_le`. -/
theorem exists_leadingEnergy_le_sobolevNorm_sq {K : Set (Metric Y)} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ, ∀ b ∈ K, ∀ ρ : C^∞⟮𝓡 2, Y; ℝ⟯, leadingEnergy m b ρ ≤ C * sobolevNorm m ρ ^ 2 := by
  refine exists_forall_of_eventually_of_isCompact hK _
    (fun C C' b h hb ρ ↦ (hb ρ).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)))
    fun b₀ ↦ ?_
  obtain ⟨C₀, hC₀⟩ := exists_leadingEnergy_le_sobolevNorm_sq_of_metric b₀ m
  refine ⟨C₀ + 1, ?_⟩
  filter_upwards [eventually_abs_leadingEnergy_sub_le b₀ m one_pos] with b hb ρ
  have h1 := (abs_le.mp (hb ρ).1).2
  have := hC₀ ρ
  linarith


/-- The areas of the metrics of a compact set are bounded. -/
theorem exists_volume_real_le {K : Set (Metric Y)} (hK : IsCompact K) :
    ∃ V : ℝ, ∀ b ∈ K, (riemannianVolume (𝓡 2) (WithMetric b)).real univ ≤ V := by
  obtain ⟨C, hC⟩ := exists_leadingEnergy_le_sobolevNorm_sq hK 0
  let one : C^∞⟮𝓡 2, Y; ℝ⟯ := ⟨fun _ ↦ 1, contMDiff_const⟩
  refine ⟨C * sobolevNorm 0 one ^ 2, fun b hb ↦ (le_of_eq ?_).trans (hC b hb one)⟩
  have h1 (x : WithMetric b) : leadingIntegrand 0 b one x = 1 := by
    simp only [leadingIntegrand, Nat.zero_div, Function.iterate_zero, Even.zero, ite_true]
    exact one_pow 2
  simp [leadingEnergy, h1]

/-- **Step 2 of the proof of Lemma 4** (uniform elliptic estimate): on a comparison class, the
leading term is comparable to the squared `H^m` norm of the conformal factor,
`c ‖ρ‖²_{H^m} - C ≤ Q_m(ρ) ≤ C ‖ρ‖²_{H^m}`. It follows from the elliptic estimate
`‖u‖_{H^m} ≤ C (‖Δ_*^{m/2} u‖_{L²} + ‖u‖_{L²})` (and its odd-order analogue), uniform for `b_*` in
the compact set `𝒦`, and from the bounds `j⁻¹ ≤ ρ ≤ j` of (1). -/
theorem exists_leadingTerm_bounds (G : ComparisonData Y) (m : ℕ) (hm : 3 ≤ m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b ∈ G.K, ∀ (ρ : Y → ℝ) (h : G.IsFactor ρ),
      c * sobolevNorm m ⟨ρ, h.1⟩ ^ 2 - C ≤ leadingTerm m b ⟨ρ, h.1⟩ ∧
        leadingTerm m b ⟨ρ, h.1⟩ ≤ C * sobolevNorm m ⟨ρ, h.1⟩ ^ 2 := by
  obtain ⟨C1, hC1⟩ := exists_sobolevNorm_sq_le_leadingEnergy G.isCompact_K m
  obtain ⟨C2, hC2⟩ := exists_leadingEnergy_le_sobolevNorm_sq G.isCompact_K m
  obtain ⟨V, hV⟩ := exists_volume_real_le G.isCompact_K
  set j : ℝ := (G.j : ℝ) with hj_def
  have hj : 1 ≤ j := by rw [hj_def]; exact_mod_cast G.j_pos
  have hj0 : 0 < j := zero_lt_one.trans_le hj
  set w : ℝ := j ^ (m + 1) with hw_def
  have hw0 : 0 < w := by positivity
  set D1 : ℝ := max C1 1
  set D2 : ℝ := max C2 0
  refine ⟨w⁻¹ / D1, w⁻¹ * (j ^ 2 * max V 0) + w * D2 + 1, by positivity, by positivity,
    fun b hb ρ h ↦ ?_⟩
  set r : C^∞⟮𝓡 2, Y; ℝ⟯ := ⟨ρ, h.1⟩
  set μ := riemannianVolume (𝓡 2) (WithMetric b)
  have hr (x : WithMetric b) : j⁻¹ ≤ toWithMetricFun b r x ∧ toWithMetricFun b r x ≤ j :=
    h.2.1 _
  have hweight (x : WithMetric b) : w⁻¹ ≤ (toWithMetricFun b r x ^ (m + 1))⁻¹ ∧
      (toWithMetricFun b r x ^ (m + 1))⁻¹ ≤ w := by
    obtain ⟨h1, h2⟩ := hr x
    have hpos : 0 < toWithMetricFun b r x := (inv_pos.2 hj0).trans_le h1
    constructor
    · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le h2 _)
    · calc (toWithMetricFun b r x ^ (m + 1))⁻¹ ≤ (j⁻¹ ^ (m + 1))⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 _)
        _ = w := by rw [inv_pow, inv_inv]
  have hcont : Continuous fun x : WithMetric b ↦ (toWithMetricFun b r x ^ (m + 1))⁻¹ :=
    ((toWithMetricFun b r).contMDiff.continuous.pow _).inv₀ fun x ↦
      (pow_pos ((inv_pos.2 hj0).trans_le (hr x).1) _).ne'
  obtain ⟨hlow, hup⟩ := integral_mul_bounds (μ := μ) (inv_pos.2 hw0)
    hcont.aestronglyMeasurable (leadingIntegrand_nonneg m b r) hweight
  rw [← leadingTerm_eq] at hlow hup
  change w⁻¹ * leadingEnergy m b r ≤ _ at hlow
  change _ ≤ w * leadingEnergy m b r at hup
  have hE0 : 0 ≤ leadingEnergy m b r :=
    integral_nonneg (leadingIntegrand_nonneg m b r)
  have hL2 : ∫ x, toWithMetricFun b r x ^ 2 ∂μ ≤ j ^ 2 * max V 0 := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := j ^ 2)
      (f := fun x ↦ toWithMetricFun b r x ^ 2) (Eventually.of_forall fun x ↦ by
        obtain ⟨h1, h2⟩ := hr x
        have hpos : 0 < toWithMetricFun b r x := (inv_pos.2 hj0).trans_le h1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ hpos.le h2 2)
    refine (le_abs_self _).trans (this.trans ?_)
    exact mul_le_mul_of_nonneg_left ((hV b hb).trans (le_max_left _ _)) (by positivity)
  have hS := hC1 b hb r
  have hS' : sobolevNorm m r ^ 2 ≤ D1 * (leadingEnergy m b r + j ^ 2 * max V 0) := by
    refine hS.trans ?_
    have : 0 ≤ leadingEnergy m b r + ∫ x, toWithMetricFun b r x ^ 2 ∂μ := by
      have : 0 ≤ ∫ x, toWithMetricFun b r x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
      positivity
    have hD1 : 0 ≤ D1 := zero_le_one.trans (le_max_right _ _)
    calc C1 * _ ≤ D1 * (leadingEnergy m b r + ∫ x, toWithMetricFun b r x ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hD1
  have hD1 : 0 < D1 := zero_lt_one.trans_le (le_max_right _ _)
  have hD2 : C2 ≤ D2 := le_max_left _ _
  have hD20 : 0 ≤ D2 := le_max_right _ _
  have hS0 : 0 ≤ sobolevNorm m r ^ 2 := sq_nonneg _
  constructor
  · have h1 : sobolevNorm m r ^ 2 / D1 ≤ leadingEnergy m b r + j ^ 2 * max V 0 := by
      rw [div_le_iff₀ hD1]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hw0).le
    have h3 : 0 ≤ w * D2 * sobolevNorm m r ^ 2 := by positivity
    calc w⁻¹ / D1 * sobolevNorm m r ^ 2 - _ = w⁻¹ * (sobolevNorm m r ^ 2 / D1) -
          (w⁻¹ * (j ^ 2 * max V 0) + w * D2 + 1) := by ring
      _ ≤ _ := by nlinarith
  · have h1 := mul_le_mul_of_nonneg_left ((hC2 b hb r).trans
      (mul_le_mul_of_nonneg_right hD2 hS0)) hw0.le
    have h2 : 0 ≤ w⁻¹ * (j ^ 2 * max V 0) := by positivity
    nlinarith


open scoped ENNReal NNReal in
/-- **Gagliardo–Nirenberg interpolation** (the tool of Step 3 of the proof of Lemma 4): for
`0 < i < k` and a compactly supported smooth function `v` on `ℝ²`,
`‖D^i v‖_{L^{2k/i}} ≤ C ‖v‖_{L^∞}^{1 - i/k} ‖D^k v‖_{L²}^{i/k}`. The paper applies it to the
localized first derivatives of `ρ`, with `k = m - 1`. -/
theorem gagliardoNirenberg (k i : ℕ) (hi : 0 < i) (hik : i < k) :
    ∃ C : ℝ≥0, ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      eLpNorm (iteratedFDeriv ℝ i v) (2 * k / i : ℝ≥0∞) volume ≤
        C * eLpNorm v ⊤ volume ^ (1 - (i : ℝ) / k) *
          eLpNorm (iteratedFDeriv ℝ k v) 2 volume ^ ((i : ℝ) / k) := by
  have hk : k ≠ 0 := by omega
  have hq : (k : ℝ≥0∞) * (2 * k / i : ℝ≥0∞)⁻¹ = i * 2⁻¹ := by
    have hi0 : (i : ℝ≥0∞) ≠ 0 := by exact_mod_cast hi.ne'
    have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
    rw [ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simpa using hi.ne')), div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    calc (k : ℝ≥0∞) * (i * (2⁻¹ * (k : ℝ≥0∞)⁻¹)) = i * 2⁻¹ * ((k : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹) := by
          ring
      _ = i * 2⁻¹ := by rw [ENNReal.mul_inv_cancel hk0 (by simp), mul_one]
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_iteratedFDeriv_le (E := EuclideanSpace ℝ (Fin 2))
    (F := ℝ) (μ := volume) (p := 2) (q := (2 * k / i : ℝ≥0∞)) ENNReal.one_lt_two ENNReal.ofNat_ne_top hk
    hik.le hq
  exact ⟨C, fun v hv hc ↦ hC v (hv.of_le (by exact_mod_cast le_top)) hc⟩

end

end HearSurface
