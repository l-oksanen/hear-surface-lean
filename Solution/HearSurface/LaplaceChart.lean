module

public import Solution.HearSurface.Surface
public import Solution.HearSurface.ChartCalculus
public import TauCeti.Geometry.Manifold.Sobolev.Completion
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
public import TauCeti.Analysis.Sobolev.BesselPotential.MatrixMultiplier
public import TauCeti.Analysis.Sobolev.BesselPotential.LineDeriv
public import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
public import TauCeti.Analysis.Calculus.ContDiff.Bounds
public import TauCeti.Analysis.Calculus.ContDiff.Indicator
public import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
public import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The Laplacian of a metric in a chart, and its continuity in the metric

Let `b` be a smooth metric on the closed surface `Y`, and let `e` be the chart of `Y` at a point
`x₀`. Read in `e`, the Laplacian `Δ_b` is a differential operator of order two,

`(Δ_b f) ∘ e⁻¹ = ∑ᵢⱼ b^{ij} ∂ᵢ∂ⱼ F + ∑ₖ βᵏ ∂ₖ F`, `F = f ∘ e⁻¹`,

whose coefficients `b^{ij}` (the inverse of the chart metric `G` of `b`) and
`βᵏ = -∑ᵢⱼ b^{ij} Γᵏᵢⱼ` (with the Christoffel symbols `Γ` of `G`) are smooth functions of `G`
and its first derivatives.

* `lapCoeff2 b x₀ i j`, `lapCoeff1 b x₀ k`: the coefficients `b^{ij}` and `βᵏ` on the chart
  target.
* `lapAt_extChartAt_symm`: the formula above.
* `tendstoUniformlyOn_iteratedFDeriv_lapCoeff2`, `tendstoUniformlyOn_iteratedFDeriv_lapCoeff1`:
  the coefficients converge with all their derivatives, uniformly on compact subsets of the chart
  target, as `b` tends to `b₀` in the smooth topology.
* `tendsto_besselMulBound`: the bound `2^{|s|/2} ∫ ⟨ζ⟩^{|s|} |φ̂(ζ)| dζ` of multiplication by a
  Schwartz function `φ` on `H^s(ℝⁿ)` tends to `0` if `φ` tends to `0` with all its derivatives,
  uniformly, inside a fixed compact set.
* `exists_cutoff_eventually_norm_lap_sub_le`: for a cutoff `ψ` in the chart at `x₀` there is a
  cutoff `χ` in the same chart such that
  `‖ψ · ((Δ_b f - Δ_{b₀} f) ∘ e⁻¹)‖_{H^s} ≤ ε ‖χ · (f ∘ e⁻¹)‖_{H^{s+2}}` for all smooth `f` and
  all `b` near `b₀`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set FourierTransform
open scoped Manifold ContDiff Distributions SchwartzMap BesselPotentialSpace TauCeti.MetricCInfty
  LineDeriv

/-! ### Multiplication and differentiation on `H^s(ℝⁿ)` -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The bound `2^{|s|/2} ∫ ⟨ζ⟩^{|s|} ‖φ̂(ζ)‖ dζ` of multiplication by the Schwartz function `φ`
on `H^s(E)` (`BesselPotentialSpace.norm_smulLeftCLM_apply_le`). -/
def besselMulBound (s : ℝ) (φ : 𝓢(E, ℂ)) : ℝ :=
  2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (|s| / 2) * ‖𝓕 φ ζ‖

theorem besselMulBound_nonneg (s : ℝ) (φ : 𝓢(E, ℂ)) : 0 ≤ besselMulBound s φ :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)

/-- **Multiplication by a Schwartz function** on `H^s(E)`, for Schwartz functions:
`‖φ u‖_{H^s} ≤ besselMulBound s φ ‖u‖_{H^s}`. -/
theorem norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (s : ℝ) (φ : 𝓢(E, ℂ)) (u : 𝓢(E, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (SchwartzMap.smulLeftCLM ℂ (φ : E → ℂ) u)‖ ≤
      besselMulBound s φ * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  rw [← BesselPotentialSpace.smulLeftCLM_toBesselPotentialSpaceCLM]
  exact BesselPotentialSpace.norm_smulLeftCLM_apply_le s φ _

/-- **Differentiation** on `H^s(E)`, for Schwartz functions: `‖∂_v u‖_{H^s} ≤ 2π ‖v‖ ‖u‖_{H^{s+1}}`. -/
theorem norm_toBesselPotentialSpaceCLM_lineDerivOp_le (s : ℝ) (v : E) (u : 𝓢(E, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (∂_{v} u)‖ ≤
      2 * Real.pi * ‖v‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 u‖ := by
  have h : SchwartzMap.toBesselPotentialSpaceCLM s 2 (∂_{v} u) =
      BesselPotentialSpace.lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v
        (SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 u) :=
    BesselPotentialSpace.ext (by
      simp [TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq])
  rw [h]
  exact BesselPotentialSpace.norm_lineDerivCLM_apply_le v _

/-- **Small multipliers.** Let `φ_i` be Schwartz functions supported in a fixed compact set `K`
whose derivatives of every order tend to `0` uniformly. Then the bound `besselMulBound s φ_i` of
multiplication by `φ_i` on `H^s` tends to `0`. -/
theorem tendsto_besselMulBound {ι : Type*} {l : Filter ι} (s : ℝ) {K : Set E} (hK : IsCompact K)
    (φ : ι → 𝓢(E, ℂ)) (hsupp : ∀ i, tsupport (φ i : E → ℂ) ⊆ K)
    (hφ : ∀ n : ℕ, TendstoUniformly (fun i ↦ iteratedFDeriv ℝ n (φ i : E → ℂ)) 0 l) :
    Tendsto (fun i ↦ besselMulBound s (φ i)) l (𝓝 0) := by
  set w : E → ℂ := fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ) with hw_def
  have hw : w.HasTemperateGrowth := by
    have := Function.hasTemperateGrowth_one_add_norm_sq_rpow E (|s| / 2)
    exact (Complex.ofRealCLM.hasTemperateGrowth).comp this
  let T : 𝓢(E, ℂ) →L[ℂ] Lp ℂ 1 (volume : Measure E) :=
    (SchwartzMap.toLpCLM ℂ ℂ 1 volume).comp
      ((SchwartzMap.smulLeftCLM ℂ w).comp (SchwartzMap.fourierTransformCLM ℂ))
  have hT (ψ : 𝓢(E, ℂ)) : besselMulBound s ψ = 2 ^ (|s| / 2) * ‖T ψ‖ := by
    simp only [besselMulBound, T, ContinuousLinearMap.comp_apply, SchwartzMap.toLpCLM_apply,
      SchwartzMap.norm_toLp_one, SchwartzMap.fourierTransformCLM_apply]
    congr 1
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply hw, norm_smul, hw_def]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  -- The `φ i` tend to `0` in the Schwartz space.
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have h0 : Tendsto φ l (𝓝 0) := by
    rw [(schwartz_withSeminorms ℂ E ℂ).tendsto_nhds φ 0]
    rintro ⟨k, n⟩ ε hε
    have hRk : 0 ≤ |R| ^ k := by positivity
    have hδ : 0 < ε / (2 * (|R| ^ k + 1)) := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.1 (hφ n) _ hδ] with i hi
    rw [sub_zero]
    refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n (φ i) (M := |R| ^ k *
      (ε / (2 * (|R| ^ k + 1)))) (by positivity) fun x ↦ ?_) ?_
    · by_cases hx : x ∈ K
      · have h1 : ‖x‖ ≤ |R| := by
          have := hR hx
          rw [Metric.mem_closedBall, dist_zero_right] at this
          exact this.trans (le_abs_self R)
        have h2 := hi x
        rw [Pi.zero_apply, dist_zero_left] at h2
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 k) h2.le (norm_nonneg _) hRk
      · have : iteratedFDeriv ℝ n (φ i : E → ℂ) x = 0 :=
          Function.notMem_support.1 fun h ↦ hx (hsupp i (support_iteratedFDeriv_subset n h))
        rw [this, norm_zero, mul_zero]
        positivity
    · calc |R| ^ k * (ε / (2 * (|R| ^ k + 1))) = ε / 2 * (|R| ^ k / (|R| ^ k + 1)) := by
            field_simp
        _ < ε / 2 * 1 + ε / 2 := by
            have : |R| ^ k / (|R| ^ k + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            nlinarith
        _ = ε := by ring
  have hlim := ((T.continuous.tendsto 0).comp h0).norm
  rw [map_zero, norm_zero] at hlim
  have := hlim.const_mul (2 ^ (|s| / 2))
  rw [mul_zero] at this
  exact this.congr fun i ↦ (hT (φ i)).symm

end Euclidean

/-! ### Uniform convergence of derivatives under composition -/

section Composition

/-- Uniform convergence on a set gives joint convergence in the parameter and the point, at a
point of continuity of the limit. -/
theorem tendsto_prod_nhdsWithin_of_tendstoUniformlyOn {ι α X : Type*} [TopologicalSpace α]
    [PseudoMetricSpace X] {l : Filter ι} {F : ι → α → X} {f : α → X} {K : Set α}
    (h : TendstoUniformlyOn F f l K) {x : α} (hf : ContinuousWithinAt f K x) :
    Tendsto (fun q : ι × α ↦ F q.1 q.2) (l ×ˢ 𝓝[K] x) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ z in 𝓝[K] x, z ∈ K ∧ dist (f z) (f x) < ε / 2 :=
    eventually_mem_nhdsWithin.and (Metric.tendsto_nhds.1 hf (ε / 2) (half_pos hε))
  filter_upwards [h1.prod_mk h2] with q hq
  have := dist_triangle (F q.1 q.2) (f q.2) (f x)
  have h3 : dist (F q.1 q.2) (f q.2) < ε / 2 := by rw [dist_comm]; exact hq.1 q.2 hq.2.1
  linarith [hq.2.2]

/-- On a compact set, joint convergence in the parameter and the point to a continuous limit is
uniform convergence. -/
theorem tendstoUniformlyOn_of_forall_tendsto_prod {ι α X : Type*} [TopologicalSpace α]
    [PseudoMetricSpace X] {l : Filter ι} {F : ι → α → X} {f : α → X} {K : Set α}
    (hK : IsCompact K) (hf : ContinuousOn f K)
    (h : ∀ x ∈ K, Tendsto (fun q : ι × α ↦ F q.1 q.2) (l ×ˢ 𝓝[K] x) (𝓝 (f x))) :
    TendstoUniformlyOn F f l K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun q : ι × α ↦ f q.2) (l ×ˢ 𝓝[K] x) (𝓝 (f x)) :=
    (hf x hx).tendsto.comp tendsto_snd
  simpa using h1.dist (h x hx)

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Composition with a smooth map.** If the derivatives of every order of the maps `g i`,
smooth on an open set `T`, converge uniformly on a compact set `K ⊆ T` to those of `g₀`, and `g₀`
maps `K` into an open set `U` on which `Φ` is smooth, then the derivatives of every order of
`Φ ∘ g i` converge uniformly on `K` to those of `Φ ∘ g₀`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_comp {ι : Type*} {l : Filter ι} {Φ : V → W}
    {U : Set V} (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) {T K : Set E} (hT : IsOpen T)
    (hKT : K ⊆ T) (hK : IsCompact K) {g : ι → E → V} {g₀ : E → V}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) T) (hg₀ : ContDiffOn ℝ ∞ g₀ T) (hg₀U : MapsTo g₀ K U)
    (hlim : ∀ m : ℕ, TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ m (g i))
      (iteratedFDeriv ℝ m g₀) l K) (m : ℕ) :
    TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ m (Φ ∘ g i)) (iteratedFDeriv ℝ m (Φ ∘ g₀))
      l K := by
  have hle (k : ℕ) : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hg₀z {z : E} (hz : z ∈ K) : ContDiffAt ℝ ∞ g₀ z := hg₀.contDiffAt (hT.mem_nhds (hKT hz))
  have hΦz {y : V} (hy : y ∈ U) : ContDiffAt ℝ ∞ Φ y := hΦ.contDiffAt (hU.mem_nhds hy)
  -- Joint convergence of the derivatives of `g i`.
  have hJ (k : ℕ) {x : E} (hx : x ∈ K) : Tendsto (fun q : ι × E ↦ iteratedFDeriv ℝ k (g q.1) q.2)
      (l ×ˢ 𝓝[K] x) (𝓝 (iteratedFDeriv ℝ k g₀ x)) :=
    tendsto_prod_nhdsWithin_of_tendstoUniformlyOn (hlim k)
      ((hg₀z hx).continuousAt_iteratedFDeriv (hle k)).continuousWithinAt
  have hJ0 {x : E} (hx : x ∈ K) : Tendsto (fun q : ι × E ↦ g q.1 q.2) (l ×ˢ 𝓝[K] x)
      (𝓝 (g₀ x)) := by
    have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) V 0).continuous.tendsto
      _).comp (hJ 0 hx)
    simpa [Function.comp_def, iteratedFDeriv_zero_apply] using h
  refine tendstoUniformlyOn_of_forall_tendsto_prod hK (fun z hz ↦ ?_) fun x hx ↦ ?_
  · exact (((hΦz (hg₀U hz)).comp z (hg₀z hz)).continuousAt_iteratedFDeriv
      (hle m)).continuousWithinAt
  -- Along the filter, the derivative of the composite is given by the Faà di Bruno formula.
  have hU' : ∀ᶠ q in l ×ˢ 𝓝[K] x, g q.1 q.2 ∈ U ∧ q.2 ∈ K :=
    ((hJ0 hx).eventually (hU.mem_nhds (hg₀U hx))).and
      (tendsto_snd.eventually self_mem_nhdsWithin)
  have hfdb : ∀ᶠ q in l ×ˢ 𝓝[K] x,
      (ftaylorSeries ℝ Φ (g q.1 q.2)).taylorComp (ftaylorSeries ℝ (g q.1) q.2) m =
        iteratedFDeriv ℝ m (Φ ∘ g q.1) q.2 := by
    filter_upwards [hU'] with q hq
    exact (iteratedFDeriv_comp (hΦz hq.1) ((hg q.1).contDiffAt (hT.mem_nhds (hKT hq.2)))
      (hle m)).symm
  rw [iteratedFDeriv_comp (hΦz (hg₀U hx)) (hg₀z hx) (hle m)]
  refine (Filter.Tendsto.taylorComp (fun k hk ↦ ?_) fun k _ _ ↦ hJ k hx).congr' hfdb
  exact (((hΦz (hg₀U hx)).continuousAt_iteratedFDeriv (hle k)).tendsto).comp (hJ0 hx)

end Composition

/-! ### The Laplacian in a chart -/

section Chart

local notation "E²" => EuclideanSpace ℝ (Fin 2)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- The standard basis vector `eᵢ` of `ℝ²`. -/
abbrev eb (i : Fin 2) : E² := EuclideanSpace.basisFun (Fin 2) ℝ i

/-- The Schwartz function `ψ · c`, with complex values, for a test function `ψ` on an open set
`Ω` and a function `c` that is smooth on `Ω`. -/
def cutoffMul {Ω : TopologicalSpace.Opens E²} (ψ : 𝓓(Ω, ℝ)) (c : E² → ℝ)
    (hc : ContDiffOn ℝ ∞ c Ω) : 𝓢(E², ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun z ↦ ((ψ z * c z : ℝ) : ℂ))
    ((ψ.hasCompactSupport.mul_right (f' := c)).comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp
      ((ψ.contDiff.contDiffOn.mul hc).contDiff_of_tsupport_subset Ω.isOpen
        ((tsupport_mul_subset_left).trans ψ.tsupport_subset)))

theorem cutoffMul_apply {Ω : TopologicalSpace.Opens E²} (ψ : 𝓓(Ω, ℝ)) (c : E² → ℝ)
    (hc : ContDiffOn ℝ ∞ c Ω) (z : E²) : cutoffMul ψ c hc z = ((ψ z * c z : ℝ) : ℂ) :=
  rfl

theorem tsupport_cutoffMul_subset {Ω : TopologicalSpace.Opens E²} (ψ : 𝓓(Ω, ℝ)) (c : E² → ℝ)
    (hc : ContDiffOn ℝ ∞ c Ω) : tsupport (cutoffMul ψ c hc : E² → ℂ) ⊆ tsupport (ψ : E² → ℝ) :=
  closure_mono fun z hz ↦ by
    rw [Function.mem_support] at hz ⊢
    intro h
    exact hz (by rw [cutoffMul_apply, h, zero_mul, Complex.ofReal_zero])

/-- If the derivatives of the functions `c_i`, smooth on `Ω`, converge to those of `c` uniformly on
the support of the test function `ψ`, then the derivatives of `ψ · (c_i - c)` tend to `0`
uniformly. -/
theorem tendstoUniformly_iteratedFDeriv_cutoffMul {ι : Type*} {l : Filter ι}
    {Ω : TopologicalSpace.Opens E²} (ψ : 𝓓(Ω, ℝ)) {c : ι → E² → ℝ} {c₀ : E² → ℝ}
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) Ω) (hc₀ : ContDiffOn ℝ ∞ c₀ Ω)
    (hlim : ∀ m : ℕ, TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ m (c i))
      (iteratedFDeriv ℝ m c₀) l (tsupport (ψ : E² → ℝ))) (n : ℕ) :
    TendstoUniformly (fun i ↦ iteratedFDeriv ℝ n
      (cutoffMul ψ (c i - c₀) ((hc i).sub hc₀) : E² → ℂ)) 0 l := by
  have hle (m : ℕ) : ((m : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hsub : ∀ j ≤ n, TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin ℝ j (c i - c₀) univ)
      (fun _ ↦ 0) l (univ ∩ tsupport (ψ : E² → ℝ)) := by
    intro j _
    have h := TauCeti.tendstoUniformlyOn_iteratedFDerivWithin_sub_zero_of_isOpen (𝕜 := ℝ)
      Ω.isOpen ψ.tsupport_subset (.of_forall fun i ↦ (hc i).of_le (hle j)) (hc₀.of_le (hle j))
      (hlim j)
    rw [univ_inter]
    refine h.congr (.of_forall fun i z hz ↦ ?_)
    rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen j Ω.isOpen
      (ψ.tsupport_subset hz)]
  have h := ContDiffOn.tendstoUniformlyOn_iteratedFDerivWithin_smul_of_tsupport_subset
    (c := (ψ : E² → ℝ)) (U := (Ω : Set E²)) (s := univ) (K := tsupport (ψ : E² → ℝ))
    (n := n) (ψ.contDiff.contDiffOn.of_le (hle n)) uniqueDiffOn_univ isClosed_univ Ω.isOpen
    ψ.hasCompactSupport ψ.tsupport_subset subset_rfl
    (.of_forall fun i ↦ ((hc i).sub hc₀).of_le (hle n) |>.mono inter_subset_right) hsub
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with i hi z
  have hz := hi z (mem_univ z)
  rw [iteratedFDerivWithin_univ] at hz
  rw [dist_zero_left] at hz
  rw [Pi.zero_apply, dist_zero_left]
  have hsm : ContDiffAt ℝ n (fun z ↦ ψ z • (c i - c₀) z) z := by
    have := ((ψ.contDiff.contDiffOn.mul ((hc i).sub hc₀)).contDiff_of_tsupport_subset Ω.isOpen
        ((tsupport_mul_subset_left).trans ψ.tsupport_subset))
    exact (this.of_le (hle n)).contDiffAt
  have e : (cutoffMul ψ (c i - c₀) ((hc i).sub hc₀) : E² → ℂ) =
      Complex.ofRealLI ∘ fun z ↦ ψ z • (c i - c₀) z := rfl
  rw [e, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hsm le_rfl]
  exact hz

/-- The first two derivatives of a complex function that agrees near `z` with a real function
`F` are those of `F`. -/
theorem fderiv_fderiv_eq_ofReal_of_eventuallyEq {G : E² → ℂ} {F : E² → ℝ} {z : E²}
    (hF : ContDiffAt ℝ 2 F z) (h : G =ᶠ[𝓝 z] fun w ↦ (F w : ℂ)) (u v : E²) :
    fderiv ℝ G z u = (fderiv ℝ F z u : ℂ) ∧
      fderiv ℝ (fderiv ℝ G) z u v = (fderiv ℝ (fderiv ℝ F) z u v : ℂ) := by
  have e (n : ℕ) (hn : n ≤ 2) : iteratedFDeriv ℝ n G z =
      Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ n F z) := by
    rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
    exact Complex.ofRealCLM.iteratedFDeriv_comp_left hF (by exact_mod_cast hn)
  constructor
  · have h1 := congrArg (fun A ↦ A ![u]) (e 1 (by norm_num))
    simpa [iteratedFDeriv_one_apply] using h1
  · have h2 := congrArg (fun A ↦ A ![u, v]) (e 2 le_rfl)
    simpa [iteratedFDeriv_two_apply] using h2

/-- The second derivative `∂_u ∂_v φ` of a Schwartz function at `z` is `D²φ(z)(u, v)`. -/
theorem lineDerivOp_lineDerivOp_apply (φ : 𝓢(E², ℂ)) (u v z : E²) :
    ∂_{u} (∂_{v} φ) z = fderiv ℝ (fderiv ℝ φ) z u v := by
  have h := SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv (m := ![u, v]) (f := φ) (x := z)
  rw [iteratedFDeriv_two_apply] at h
  simpa [LineDeriv.iteratedLineDerivOp_succ_left] using h

/-- The Laplacian `(Δ_b f)(y)` of the metric `b`, at a point `y` of `Y`, of a smooth function `f`
on `Y`: the Laplace–Beltrami operator of the copy `WithMetric b` of `Y`. -/
def lapAt (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (y : Y) : ℝ :=
  laplaceBeltrami (𝓡 2) (fun p : WithMetric b ↦ f p.ofWithMetric) (WithMetric.toWithMetric b y)

/-- The metric `b` read in the chart at `x₀`: the bilinear form `G(z)` on `ℝ²` at the point `z`
of the chart target. -/
abbrev chartG (b : Metric Y) (x₀ : Y) : E² → E² →L[ℝ] E² →L[ℝ] ℝ :=
  b.toNondegenerateMetric.chartMetric x₀

/-- The coefficient `b^{ij}(z)` of `∂ᵢ∂ⱼ` in the Laplacian of `b` read in the chart at `x₀`: the
entry `(i, j)` of the inverse of the matrix of the chart metric `G(z)`, that is, the `i`-th
coordinate of `G(z)⁻¹ eⱼ*`. -/
def lapCoeff2 (b : Metric Y) (x₀ : Y) (i j : Fin 2) (z : E²) : ℝ :=
  ((chartG b x₀ z).inverse (EuclideanSpace.proj j : E² →L[ℝ] ℝ)) i

/-- The coefficient `βᵏ(z) = -∑ᵢⱼ b^{ij}(z) Γᵏᵢⱼ(z)` of `∂ₖ` in the Laplacian of `b` read in the
chart at `x₀`, with the Christoffel symbols `Γ` of the chart metric. -/
def lapCoeff1 (b : Metric Y) (x₀ : Y) (k : Fin 2) (z : E²) : ℝ :=
  -∑ i, ∑ j, lapCoeff2 b x₀ i j z * christoffelSecondKind (chartG b x₀) z (eb i) (eb j) k

/-- **The Laplacian in a chart**: on the target of the chart `e` at `x₀`,
`(Δ_b f)(e⁻¹ z) = ∑ᵢⱼ b^{ij}(z) ∂ᵢ∂ⱼ F(z) + ∑ₖ βᵏ(z) ∂ₖ F(z)` with `F = f ∘ e⁻¹`. This is
`Δ_b f = tr_b Hess_b f` (`laplaceBeltrami_eq_sum_chartInvGramMatrix_hessian`) with
`Hess_b f(∂ᵢ, ∂ⱼ) = ∂ᵢ∂ⱼ F - Γᵏᵢⱼ ∂ₖ F`. -/
theorem lapAt_extChartAt_symm (b : Metric Y) (x₀ : Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) {z : E²}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    lapAt b f ((extChartAt (𝓡 2) x₀).symm z) =
      ∑ i, ∑ j, lapCoeff2 b x₀ i j z *
          fderiv ℝ (fderiv ℝ (f ∘ (extChartAt (𝓡 2) x₀).symm)) z (eb i) (eb j) +
        ∑ k, lapCoeff1 b x₀ k z * fderiv ℝ (f ∘ (extChartAt (𝓡 2) x₀).symm) z (eb k) := by
  let α : WithMetric b := WithMetric.toWithMetric b x₀
  let φ := extChartAt (𝓡 2) α
  let y : WithMetric b := φ.symm z
  let u : WithMetric b → ℝ := fun p ↦ f p.ofWithMetric
  let F : E² → ℝ := u ∘ φ.symm
  have hFeq : f ∘ (extChartAt (𝓡 2) x₀).symm = F := by
    funext w
    simp only [Function.comp_apply, F, u, φ, α, WithMetric.extChartAt_symm_apply,
      WithMetric.ofWithMetric_toWithMetric]
  have htarget : φ.target = (extChartAt (𝓡 2) x₀).target :=
    extChartAt_toWithMetric_target b x₀
  have hz' : z ∈ φ.target := htarget ▸ hz
  have hy : y ∈ φ.source := φ.map_target hz'
  have hyz : φ y = z := φ.right_inv hz'
  let et := trivializationAt E² (TangentSpace (𝓡 2)) α
  have hbase : y ∈ et.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; rwa [extChartAt_source] at hy
  let bas := EuclideanSpace.basisFun (Fin 2) ℝ
  -- The chart metric of the copy is that of `b`, near `z`.
  have hG : (WithMetric.metric b).toNondegenerateMetric.chartMetric α =ᶠ[𝓝 z] chartG b x₀ :=
    Filter.eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds hz)
      fun w hw ↦ chartMetric_metric_toWithMetric b x₀ hw
  have hΓ : christoffelSecondKind ((WithMetric.metric b).toNondegenerateMetric.chartMetric α) z =
      christoffelSecondKind (chartG b x₀) z := by
    rw [christoffelSecondKind_def, christoffelSecondKind_def, hG.eq_of_nhds, hG.fderiv_eq]
  -- Smoothness of `f` in the chart.
  have hF : ∀ w ∈ φ.target, ContDiffAt ℝ ∞ F w := fun w hw ↦ by
    rw [← hFeq]
    exact (f.contMDiff.contMDiffAt).contDiffAt_comp_extChartAt_symm_of_mem_target (htarget ▸ hw)
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u := f.contMDiff.comp WithMetric.contMDiff_ofWithMetric
  -- First derivatives in the chart.
  have hd1 : ∀ y' ∈ φ.source, ∀ v : E², mvfderiv (𝓡 2) u y' (et.symm y' v) = fderiv ℝ F (φ y') v :=
    fun y' hy' v ↦ by
    refine mvfderiv_trivializationAt_symm_of_eventuallyEq hy'
      ((hF _ (φ.map_source hy')).differentiableAt (by simp)) ?_ v
    filter_upwards [(isOpen_extChartAt_source α).mem_nhds hy'] with p hp
    exact congrArg u (φ.left_inv hp).symm
  -- Second derivatives in the chart.
  have hd2 : ∀ v w : E², mvfderiv (𝓡 2) (fun y' ↦ mvfderiv (𝓡 2) u y' (et.symm y' w)) y
      (et.symm y v) = fderiv ℝ (fderiv ℝ F) z v w := fun v w ↦ by
    have hFz : ContDiffAt ℝ ∞ F z := hF z hz'
    have hdiff : DifferentiableAt ℝ (fun z' ↦ fderiv ℝ F z' w) (φ y) := by
      rw [hyz]
      exact ((hFz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const w)
    rw [mvfderiv_trivializationAt_symm_of_eventuallyEq hy hdiff ?_ v, hyz]
    · rw [fderiv_clm_apply ((hFz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
        (differentiableAt_const w)]
      simp
    · filter_upwards [(isOpen_extChartAt_source α).mem_nhds hy] with p hp
      exact hd1 p hp w
  -- The Hessian on the coordinate fields.
  have hLC := (WithMetric.metric b).isLeviCivitaConnection_toNondegenerateMetric (by simp)
  have hH : ∀ i j, hessian (𝓡 2) u y (et.symm y (eb i)) (et.symm y (eb j)) =
      fderiv ℝ (fderiv ℝ F) z (eb i) (eb j) -
        fderiv ℝ F z (christoffelSecondKind (chartG b x₀) z (eb i) (eb j)) := fun i j ↦ by
    have hW := mdifferentiableAt_symm_of_mem_baseSet (I := 𝓡 2) (e := et) (eb j) hbase
    have h := hessian_apply_eq_mvfderiv_sub y (hu.contMDiffAt.of_le (by simp))
      (fun y' ↦ et.symm y' (eb i)) (fun y' ↦ et.symm y' (eb j)) hW
    rw [h, covariantDerivative_symm_apply_symm bas.toBasis
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (WithMetric b)).isCovariantDerivativeOn
      hbase (eb j) (eb i),
      hLC.christoffelMap_apply_eq_christoffelSecondKind bas.toBasis (by simp) hy (by simp)
        (eb j) (eb i), hyz, hΓ, hd1 y hy, hd2, hyz]
  -- The inverse Gram matrix of the coordinate frame.
  have hinv : ∀ i j,
      (Matrix.gram ℝ (et.basisAt bas.toBasis hbase))⁻¹ i j = lapCoeff2 b x₀ i j z := by
    intro i j
    have hsymm := (Matrix.isHermitian_gram ℝ (et.basisAt bas.toBasis hbase)).isSymm.inv
    rw [← hsymm.apply i j,
      ContMDiffRiemannianMetric.gram_basisAt_eq_chartMetric (WithMetric.metric b) bas.toBasis hy,
      inv_matrix_eq_inverse (chartG b x₀ z) (ContinuousLinearMap.isInvertible_of_separatingLeft
        (b.toNondegenerateMetric.nondegenerate_chartMetric hz).1) _ (fun i k ↦ ?_)]
    · rfl
    · rw [LinearMap.toMatrix₂Aux_apply, hyz, chartMetric_metric_toWithMetric b x₀ hz]
      rfl
  have hb : ∀ i, bas i = eb i := fun i ↦ rfl
  -- `Δ_b f = tr_b Hess_b f`, computed in the coordinate frame.
  have hyeq : WithMetric.toWithMetric b ((extChartAt (𝓡 2) x₀).symm z) = y :=
    (WithMetric.extChartAt_symm_apply α z).symm
  rw [lapAt, hFeq, hyeq]
  change laplaceBeltrami (𝓡 2) u y = _
  rw [ModelWithCorners.laplaceBeltrami_eq_metricTrace_hessianForm,
    LinearMap.BilinMap.metricTrace_eq_sum_inv_gram _ (et.basisAt bas.toBasis hbase)]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ModelWithCorners.hessianForm_apply, smul_eq_mul, hinv, TauCeti.Manifold.basisAt_apply _ hbase,
    Trivialization.symmL_apply _ hbase, OrthonormalBasis.coe_toBasis, hb, hH]
  simp only [lapCoeff1, dual_apply_eq_sum_basisFun (fderiv ℝ F z) (christoffelSecondKind _ _ _ _),
    Fin.sum_univ_two]
  ring

/-- The operator norm on the linear forms on `ℝ²`, cached to keep instance search short. -/
local instance instNormedAddCommGroupDual : NormedAddCommGroup (E² →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The operator norm on the linear forms on `ℝ²`, cached to keep instance search short. -/
local instance instNormedSpaceDual : NormedSpace ℝ (E² →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The operator norm on the bilinear forms on `ℝ²`, cached to keep instance search short. -/
local instance instNormedAddCommGroupBilin : NormedAddCommGroup (E² →L[ℝ] E² →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The operator norm on the bilinear forms on `ℝ²`, cached to keep instance search short. -/
local instance instNormedSpaceBilin : NormedSpace ℝ (E² →L[ℝ] E² →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The open set of invertible bilinear forms `A : ℝ² → (ℝ²)*`. -/
theorem isOpen_setOf_isInvertible_bilin :
    IsOpen {A : E² →L[ℝ] E² →L[ℝ] ℝ | A.IsInvertible} :=
  ContinuousLinearEquiv.isOpen

/-- The coefficient map `A ↦ (A⁻¹ eⱼ*)ᵢ`, of which `b^{ij}` is the composite with the chart
metric. -/
def invCoeff (i j : Fin 2) (A : E² →L[ℝ] E² →L[ℝ] ℝ) : ℝ :=
  (A.inverse (EuclideanSpace.proj j : E² →L[ℝ] ℝ)) i

theorem contDiffOn_invCoeff (i j : Fin 2) :
    ContDiffOn ℝ ∞ (invCoeff i j) {A : E² →L[ℝ] E² →L[ℝ] ℝ | A.IsInvertible} := fun A hA ↦ by
  have h : ContDiffAt ℝ ∞ (fun A : E² →L[ℝ] E² →L[ℝ] ℝ ↦
      A.inverse (EuclideanSpace.proj j : E² →L[ℝ] ℝ)) A :=
    (hA.contDiffAt_map_inverse).clm_apply contDiffAt_const
  exact ((EuclideanSpace.proj i : E² →L[ℝ] ℝ).contDiff.contDiffAt.comp A h).contDiffWithinAt

theorem lapCoeff2_eq_invCoeff (b : Metric Y) (x₀ : Y) (i j : Fin 2) :
    lapCoeff2 b x₀ i j = invCoeff i j ∘ chartG b x₀ :=
  rfl

/-- The chart metric is invertible on the chart target. -/
theorem isInvertible_chartG (b : Metric Y) (x₀ : Y) {z : E²}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) : (chartG b x₀ z).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_separatingLeft
    (b.toNondegenerateMetric.nondegenerate_chartMetric hz).1

theorem contDiffOn_chartG (b : Metric Y) (x₀ : Y) :
    ContDiffOn ℝ ∞ (chartG b x₀) (extChartAt (𝓡 2) x₀).target :=
  b.toNondegenerateMetric.contDiffOn_chartMetric x₀

/-- The coefficients `b^{ij}` are smooth on the chart target. -/
theorem contDiffOn_lapCoeff2 (b : Metric Y) (x₀ : Y) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (lapCoeff2 b x₀ i j) (extChartAt (𝓡 2) x₀).target := by
  rw [lapCoeff2_eq_invCoeff]
  exact (contDiffOn_invCoeff i j).comp (contDiffOn_chartG b x₀) fun z hz ↦
    isInvertible_chartG b x₀ hz

/-- The coefficient map `(A, B) ↦ -∑ᵢⱼ (A⁻¹ eⱼ*)ᵢ Γ(A, B)(eᵢ, eⱼ)ₖ` on metric jets, of which `βᵏ`
is the composite with the chart metric and its derivative. -/
def jetCoeff (k : Fin 2)
    (p : (E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ)) : ℝ :=
  -∑ i, ∑ j, invCoeff i j p.1 * christoffelSecondKindOfJet p (eb i) (eb j) k

theorem contDiffOn_jetCoeff (k : Fin 2) :
    ContDiffOn ℝ ∞ (jetCoeff k)
      {p : (E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) | p.1.IsInvertible} :=
  fun p hp ↦ by
  have hΓ (i j : Fin 2) : ContDiffAt ℝ ∞
      (fun p : (E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) ↦
        christoffelSecondKindOfJet p (eb i) (eb j) k) p :=
    (EuclideanSpace.proj k : E² →L[ℝ] ℝ).contDiff.contDiffAt.comp p
      ((hp.contDiffAt_christoffelSecondKindOfJet.clm_apply contDiffAt_const).clm_apply
        contDiffAt_const)
  have hA (i j : Fin 2) : ContDiffAt ℝ ∞
      (fun p : (E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) ↦ invCoeff i j p.1) p :=
    ((contDiffOn_invCoeff i j).contDiffAt (isOpen_setOf_isInvertible_bilin.mem_nhds hp)).comp p
      contDiffAt_fst
  have h : ContDiffAt ℝ ∞ (jetCoeff k) p :=
    (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ (hA i j).mul (hΓ i j)).neg
  exact h.contDiffWithinAt

/-- The metric jet `(G(z), DG(z))` of the chart metric. -/
def chartJet (b : Metric Y) (x₀ : Y) (z : E²) :
    (E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) :=
  (chartG b x₀ z, fderiv ℝ (chartG b x₀) z)

theorem lapCoeff1_eq_jetCoeff (b : Metric Y) (x₀ : Y) (k : Fin 2) :
    lapCoeff1 b x₀ k = jetCoeff k ∘ chartJet b x₀ := by
  funext z
  simp only [lapCoeff1, jetCoeff, chartJet, Function.comp_apply, christoffelSecondKind_def,
    lapCoeff2_eq_invCoeff]

theorem contDiffOn_chartJet (b : Metric Y) (x₀ : Y) :
    ContDiffOn ℝ ∞ (chartJet b x₀) (extChartAt (𝓡 2) x₀).target :=
  (contDiffOn_chartG b x₀).prodMk
    ((contDiffOn_chartG b x₀).fderiv_of_isOpen (isOpen_extChartAt_target x₀) (by simp))

/-- The coefficients `βᵏ` are smooth on the chart target. -/
theorem contDiffOn_lapCoeff1 (b : Metric Y) (x₀ : Y) (k : Fin 2) :
    ContDiffOn ℝ ∞ (lapCoeff1 b x₀ k) (extChartAt (𝓡 2) x₀).target := by
  rw [lapCoeff1_eq_jetCoeff]
  exact (contDiffOn_jetCoeff k).comp (contDiffOn_chartJet b x₀) fun z hz ↦
    isInvertible_chartG b x₀ hz

/-- The derivatives of every order of the chart metric converge uniformly on compact subsets of
the chart target as `b → b₀` in the smooth topology. -/
theorem tendstoUniformlyOn_iteratedFDeriv_chartG (b₀ : Metric Y) (x₀ : Y) {K : Set E²}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt (𝓡 2) x₀).target) (m : ℕ) :
    TendstoUniformlyOn (fun b ↦ iteratedFDeriv ℝ m (chartG b x₀))
      (iteratedFDeriv ℝ m (chartG b₀ x₀)) (𝓝 b₀) K :=
  (ContMDiffRiemannianMetric.tendsto_chartCk_iff (I := 𝓡 2) (M := Y) ⊤).1 tendsto_id x₀ m
    le_top K hKT hK

/-- **Continuity of the coefficients `b^{ij}` in the metric**: as `b → b₀` in the smooth
topology, the derivatives of every order of `b^{ij}` converge uniformly on every compact subset of
the chart target. They are smooth functions of the chart metric, whose derivatives converge
uniformly on compact sets (`ContMDiffRiemannianMetric.tendsto_chartCk_iff`). -/
theorem tendstoUniformlyOn_iteratedFDeriv_lapCoeff2 (b₀ : Metric Y) (x₀ : Y) (i j : Fin 2)
    {K : Set E²} (hK : IsCompact K) (hKT : K ⊆ (extChartAt (𝓡 2) x₀).target) (m : ℕ) :
    TendstoUniformlyOn (fun b ↦ iteratedFDeriv ℝ m (lapCoeff2 b x₀ i j))
      (iteratedFDeriv ℝ m (lapCoeff2 b₀ x₀ i j)) (𝓝 b₀) K := by
  simp only [lapCoeff2_eq_invCoeff]
  exact tendstoUniformlyOn_iteratedFDeriv_comp isOpen_setOf_isInvertible_bilin
    (contDiffOn_invCoeff i j) (isOpen_extChartAt_target x₀) hKT hK
    (fun b ↦ contDiffOn_chartG b x₀) (contDiffOn_chartG b₀ x₀)
    (fun z hz ↦ isInvertible_chartG b₀ x₀ (hKT hz))
    (tendstoUniformlyOn_iteratedFDeriv_chartG b₀ x₀ hK hKT) m

/-- The derivatives of every order of the jet `(G, DG)` of the chart metric converge uniformly on
compact subsets of the chart target as `b → b₀`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_chartJet (b₀ : Metric Y) (x₀ : Y) {K : Set E²}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt (𝓡 2) x₀).target) (m : ℕ) :
    TendstoUniformlyOn (fun b ↦ iteratedFDeriv ℝ m (chartJet b x₀))
      (iteratedFDeriv ℝ m (chartJet b₀ x₀)) (𝓝 b₀) K := by
  have hle : ((m : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hT := isOpen_extChartAt_target (I := 𝓡 2) x₀
  have hGz (b : Metric Y) {z : E²} (hz : z ∈ K) : ContDiffAt ℝ ∞ (chartG b x₀) z :=
    (contDiffOn_chartG b x₀).contDiffAt (hT.mem_nhds (hKT hz))
  have hDGz (b : Metric Y) {z : E²} (hz : z ∈ K) :
      ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (chartG b x₀) y) z :=
    (hGz b hz).fderiv_right (by simp)
  -- The derivatives of the jet are pairs of derivatives of `G` and of `DG`.
  have hjet (b : Metric Y) {z : E²} (hz : z ∈ K) :
      iteratedFDeriv ℝ m (chartJet b x₀) z =
        ContinuousMultilinearMap.prodL ℝ (fun _ : Fin m ↦ E²) _ _
          (iteratedFDeriv ℝ m (chartG b x₀) z,
            continuousMultilinearCurryRightEquiv' ℝ m E² (E² →L[ℝ] E² →L[ℝ] ℝ)
              (iteratedFDeriv ℝ (m + 1) (chartG b x₀) z)) := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply, ContinuousMultilinearMap.prodL_apply]
    exact iteratedFDeriv_prodMk (hGz b hz) (hDGz b hz) hle
  have h0 := tendstoUniformlyOn_iteratedFDeriv_chartG b₀ x₀ hK hKT m
  have h1 := tendstoUniformlyOn_iteratedFDeriv_chartG b₀ x₀ hK hKT (m + 1)
  rw [Metric.tendstoUniformlyOn_iff] at h0 h1 ⊢
  intro ε hε
  filter_upwards [h0 ε hε, h1 ε hε] with b hb0 hb1 z hz
  rw [hjet b hz, hjet b₀ hz, LinearIsometryEquiv.dist_map, Prod.dist_eq,
    LinearIsometryEquiv.dist_map]
  exact max_lt (hb0 z hz) (hb1 z hz)

/-- **Continuity of the coefficients `βᵏ` in the metric**: as `b → b₀` in the smooth topology,
the derivatives of every order of `βᵏ` converge uniformly on every compact subset of the chart
target. They are smooth functions of the chart metric and its first derivatives. -/
theorem tendstoUniformlyOn_iteratedFDeriv_lapCoeff1 (b₀ : Metric Y) (x₀ : Y) (k : Fin 2)
    {K : Set E²} (hK : IsCompact K) (hKT : K ⊆ (extChartAt (𝓡 2) x₀).target) (m : ℕ) :
    TendstoUniformlyOn (fun b ↦ iteratedFDeriv ℝ m (lapCoeff1 b x₀ k))
      (iteratedFDeriv ℝ m (lapCoeff1 b₀ x₀ k)) (𝓝 b₀) K := by
  simp only [lapCoeff1_eq_jetCoeff]
  exact tendstoUniformlyOn_iteratedFDeriv_comp
    (isOpen_setOf_isInvertible_bilin.preimage continuous_fst) (contDiffOn_jetCoeff k)
    (isOpen_extChartAt_target x₀) hKT hK (fun b ↦ contDiffOn_chartJet b x₀)
    (contDiffOn_chartJet b₀ x₀) (fun z hz ↦ isInvertible_chartG b₀ x₀ (hKT hz))
    (tendstoUniformlyOn_iteratedFDeriv_chartJet b₀ x₀ hK hKT) m

/-- **Continuity of the Laplacian in the metric, in one chart.** For a cutoff `ψ` in the chart
`e` at `x₀` there is a cutoff `χ` in the same chart such that, for every `ε > 0` and every metric
`b` near `b₀` in the smooth topology, every smooth function `f` on `Y` satisfies
`‖ψ · ((Δ_b f - Δ_{b₀} f) ∘ e⁻¹)‖_{H^s} ≤ ε ‖χ · (f ∘ e⁻¹)‖_{H^{s+2}}`. The complex functions
`u = Δ_b f - Δ_{b₀} f` and `v = f` are given with their values. -/
theorem exists_cutoff_eventually_norm_lap_sub_le (b₀ : Metric Y) (x₀ : Y)
    (ψ : 𝓓(⟨(chartAt E² x₀).target, (chartAt E² x₀).open_target⟩, ℝ)) (s : ℝ) :
    ∃ χ : 𝓓(⟨(chartAt E² x₀).target, (chartAt E² x₀).open_target⟩, ℝ), ∀ ε > 0,
      ∀ᶠ b in 𝓝 b₀, ∀ (f : C^∞⟮𝓡 2, Y; ℝ⟯) (u v : C^∞⟮𝓡 2, Y; 𝓘(ℝ, ℂ), ℂ⟯),
        (∀ y, u y = ((lapAt b f y - lapAt b₀ f y : ℝ) : ℂ)) → (∀ y, v y = (f y : ℂ)) →
        ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
            ((chartAt E² x₀).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas x₀)
              ψ u)‖ ≤
          ε * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 2) 2
            ((chartAt E² x₀).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas x₀)
              χ v)‖ := by
  have hTt : (extChartAt (𝓡 2) x₀).target = (chartAt E² x₀).target := by
    simp
  have hsymm : ⇑(extChartAt (𝓡 2) x₀).symm = (chartAt E² x₀).symm := by simp
  have hK : IsCompact (tsupport (ψ : E² → ℝ)) := ψ.hasCompactSupport
  have hKT : tsupport (ψ : E² → ℝ) ⊆ (chartAt E² x₀).target := ψ.tsupport_subset
  have hKT' : tsupport (ψ : E² → ℝ) ⊆ (extChartAt (𝓡 2) x₀).target := by
    rw [hTt]; exact hKT
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one
    (Ω := ⟨(chartAt E² x₀).target, (chartAt E² x₀).open_target⟩) (n := ⊤) hK hKT
  refine ⟨χ, fun ε hε ↦ ?_⟩
  have hc2 (b : Metric Y) (i j : Fin 2) :
      ContDiffOn ℝ ∞ (lapCoeff2 b x₀ i j) (chartAt E² x₀).target := by
    have := contDiffOn_lapCoeff2 b x₀ i j
    rwa [hTt] at this
  have hc1 (b : Metric Y) (k : Fin 2) :
      ContDiffOn ℝ ∞ (lapCoeff1 b x₀ k) (chartAt E² x₀).target := by
    have := contDiffOn_lapCoeff1 b x₀ k
    rwa [hTt] at this
  set φ2 : Metric Y → Fin 2 → Fin 2 → 𝓢(E², ℂ) := fun b i j ↦
    cutoffMul ψ (lapCoeff2 b x₀ i j - lapCoeff2 b₀ x₀ i j) ((hc2 b i j).sub (hc2 b₀ i j))
    with hφ2
  set φ1 : Metric Y → Fin 2 → 𝓢(E², ℂ) := fun b k ↦
    cutoffMul ψ (lapCoeff1 b x₀ k - lapCoeff1 b₀ x₀ k) ((hc1 b k).sub (hc1 b₀ k)) with hφ1
  set A : ℝ := 4 * Real.pi ^ 2 + 2 * Real.pi with hA_def
  have hA : 0 < A := by positivity
  -- The multiplier bounds of the coefficient differences tend to `0`.
  have hlim : Tendsto (fun b ↦ ∑ i, ∑ j, besselMulBound s (φ2 b i j) +
      ∑ k, besselMulBound s (φ1 b k)) (𝓝 b₀) (𝓝 0) := by
    have h2 (i j : Fin 2) : Tendsto (fun b ↦ besselMulBound s (φ2 b i j)) (𝓝 b₀) (𝓝 0) :=
      tendsto_besselMulBound s hK _ (fun b ↦ tsupport_cutoffMul_subset _ _ _)
        (tendstoUniformly_iteratedFDeriv_cutoffMul ψ (fun b ↦ hc2 b i j) (hc2 b₀ i j)
          (fun m ↦ tendstoUniformlyOn_iteratedFDeriv_lapCoeff2 b₀ x₀ i j hK hKT' m))
    have h1 (k : Fin 2) : Tendsto (fun b ↦ besselMulBound s (φ1 b k)) (𝓝 b₀) (𝓝 0) :=
      tendsto_besselMulBound s hK _ (fun b ↦ tsupport_cutoffMul_subset _ _ _)
        (tendstoUniformly_iteratedFDeriv_cutoffMul ψ (fun b ↦ hc1 b k) (hc1 b₀ k)
          (fun m ↦ tendstoUniformlyOn_iteratedFDeriv_lapCoeff1 b₀ x₀ k hK hKT' m))
    have := (tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun i _ ↦
      tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun j _ ↦ h2 i j).add
      (tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun k _ ↦ h1 k)
    simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds (a := ε / A) (by positivity))]
    with b hb f u v hu hv
  set F : E² → ℝ := f ∘ (extChartAt (𝓡 2) x₀).symm with hF_def
  set Fχ := (chartAt E² x₀).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas x₀) χ v
    with hFχ
  -- The reading of `Δ_b f - Δ_{b₀} f` is a combination of derivatives of the reading of `f`.
  have hid : (chartAt E² x₀).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas x₀) ψ u =
      (∑ i, ∑ j, SchwartzMap.smulLeftCLM ℂ (φ2 b i j : E² → ℂ) (∂_{eb i} (∂_{eb j} Fχ))) +
        ∑ k, SchwartzMap.smulLeftCLM ℂ (φ1 b k : E² → ℂ) (∂_{eb k} Fχ) := by
    ext z
    have hts (φ : 𝓢(E², ℂ)) := φ.hasTemperateGrowth
    simp only [add_apply, sum_apply, SchwartzMap.smulLeftCLM_apply_apply (hts _),
      OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply, hu, smul_eq_mul, hφ2, hφ1,
      cutoffMul_apply, Pi.sub_apply]
    by_cases hψz : ψ z = 0
    · simp [hψz]
    have hzK : z ∈ tsupport (ψ : E² → ℝ) := subset_tsupport _ hψz
    have hzT : z ∈ (extChartAt (𝓡 2) x₀).target := hKT' hzK
    have hb := lapAt_extChartAt_symm b x₀ f hzT
    have hb₀ := lapAt_extChartAt_symm b₀ x₀ f hzT
    rw [← hF_def] at hb hb₀
    have hz' : (chartAt E² x₀).symm z = (extChartAt (𝓡 2) x₀).symm z := by rw [hsymm]
    -- Near `z`, the reading of `f` with the cutoff `χ` is the reading `F` of `f`.
    have hev : (Fχ : E² → ℂ) =ᶠ[𝓝 z] fun w ↦ (F w : ℂ) := by
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hzK)] with w hw
      rw [hFχ, OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply, hw, one_smul, hv, hF_def,
        Function.comp_apply, hsymm]
    have hFs : ContDiffAt ℝ 2 F z := by
      have h := contMDiffOn_iff_contDiffOn.mp
        ((f.contMDiff.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm x₀)
          fun _ _ ↦ mem_univ _)
      exact (h.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hzT)).of_le (by simp)
    have hd := fderiv_fderiv_eq_ofReal_of_eventuallyEq hFs hev
    simp only [lineDerivOp_lineDerivOp_apply]
    have hd1 (w : E²) := (hd w 0).1
    have hd2 (w w' : E²) := (hd w w').2
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, hd1, hd2]
    rw [hz', hb, hb₀]
    push_cast
    rw [Complex.real_smul]
    simp only [Fin.sum_univ_two]
    ring
  rw [hid]
  set N := ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 2) 2 Fχ‖ with hN
  have heb (k : Fin 2) : ‖eb k‖ = 1 := by simp [eb]
  have hmono : ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 Fχ‖ ≤ N := by
    rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM (by linarith : s + 1 ≤ s + 2)]
    exact BesselPotentialSpace.norm_inclusion_apply_le _ _
  have hd1 (k : Fin 2) : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (∂_{eb k} Fχ)‖ ≤
      2 * Real.pi * N := by
    have := norm_toBesselPotentialSpaceCLM_lineDerivOp_le s (eb k) Fχ
    rw [heb, mul_one] at this
    exact this.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  have hd2 (i j : Fin 2) :
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (∂_{eb i} (∂_{eb j} Fχ))‖ ≤
        4 * Real.pi ^ 2 * N := by
    have h1 := norm_toBesselPotentialSpaceCLM_lineDerivOp_le s (eb i) (∂_{eb j} Fχ)
    have h2 := norm_toBesselPotentialSpaceCLM_lineDerivOp_le (s + 1) (eb j) Fχ
    rw [heb, mul_one] at h1 h2
    rw [show s + 1 + 1 = s + 2 by ring] at h2
    calc _ ≤ 2 * Real.pi * _ := h1
      _ ≤ 2 * Real.pi * (2 * Real.pi * N) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * Real.pi ^ 2 * N := by ring
  have hN0 : 0 ≤ N := norm_nonneg _
  rw [map_add, map_sum, map_sum]
  simp_rw [map_sum]
  calc _ ≤ ‖∑ i, ∑ j, SchwartzMap.toBesselPotentialSpaceCLM s 2
          (SchwartzMap.smulLeftCLM ℂ (φ2 b i j : E² → ℂ) (∂_{eb i} (∂_{eb j} Fχ)))‖ +
        ‖∑ k, SchwartzMap.toBesselPotentialSpaceCLM s 2
          (SchwartzMap.smulLeftCLM ℂ (φ1 b k : E² → ℂ) (∂_{eb k} Fχ))‖ := norm_add_le _ _
    _ ≤ ∑ i, ∑ j, besselMulBound s (φ2 b i j) * (4 * Real.pi ^ 2 * N) +
        ∑ k, besselMulBound s (φ1 b k) * (2 * Real.pi * N) := by
      gcongr
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
        exact (norm_toBesselPotentialSpaceCLM_smulLeftCLM_le s _ _).trans
          (mul_le_mul_of_nonneg_left (hd2 i j) (besselMulBound_nonneg _ _))
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        exact (norm_toBesselPotentialSpaceCLM_smulLeftCLM_le s _ _).trans
          (mul_le_mul_of_nonneg_left (hd1 k) (besselMulBound_nonneg _ _))
    _ ≤ ∑ i, ∑ j, besselMulBound s (φ2 b i j) * (A * N) +
        ∑ k, besselMulBound s (φ1 b k) * (A * N) := by
      gcongr with i _ j _ k
      · exact besselMulBound_nonneg _ _
      · rw [hA_def]; nlinarith [Real.pi_pos]
      · exact besselMulBound_nonneg _ _
      · rw [hA_def]; nlinarith [Real.pi_pos]
    _ = (∑ i, ∑ j, besselMulBound s (φ2 b i j) + ∑ k, besselMulBound s (φ1 b k)) * (A * N) := by
      simp only [Finset.sum_mul, add_mul]
    _ ≤ ε / A * (A * N) := mul_le_mul_of_nonneg_right hb.le (by positivity)
    _ = ε * N := by field_simp

end Chart

end HearSurface
