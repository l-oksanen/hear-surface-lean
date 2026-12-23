module

public import Solution.HearSurface.GeodesicLoop
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.SmoothSeries
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Interpolation
public import TauCeti.Analysis.Calculus.ContDiff.Bounds
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Coordinates

/-!
# Converging metrics on a smooth curve of metrics

Let `η_n → η₀` in the chart `C^∞` topology. A subsequence of `η_n` lies on a curve `s ↦ r s` of
metrics that is jointly smooth in the parameter and the point, with `r 0 = η₀`
(`exists_isSmoothMetricFamilyOn_of_tendsto`). The curve is
`r s = η₀ + ∑ⱼ ψⱼ(s) (η_{φ j} - η₀)`, with bump functions `ψⱼ` of disjoint supports. This is the
special curve lemma of Kriegl and Michor (*The Convenient Setting of Global Analysis*, 2.8).
-/

@[expose] public noncomputable section

namespace HearSurface

open Filter Set Function Topology
open scoped ContDiff

/-- The bump function of the parameter centred at `4⁻ʲ`, supported in
`(4⁻ʲ / 2, 3 • 4⁻ʲ / 2)`. -/
def curveBump (j : ℕ) : ContDiffBump ((4 : ℝ)⁻¹ ^ j) :=
  ⟨4⁻¹ ^ j / 4, 4⁻¹ ^ j / 2, by positivity, by
    have : (0 : ℝ) < 4⁻¹ ^ j := by positivity
    linarith⟩

theorem curveBump_self (j : ℕ) : curveBump j ((4 : ℝ)⁻¹ ^ j) = 1 :=
  (curveBump j).one_of_mem_closedBall (Metric.mem_closedBall_self (curveBump j).rIn_pos.le)

theorem curveBump_ne_zero_iff {j : ℕ} {s : ℝ} :
    curveBump j s ≠ 0 ↔ (4 : ℝ)⁻¹ ^ j / 2 < s ∧ s < 3 * 4⁻¹ ^ j / 2 := by
  have h0 : (curveBump j).rOut = 4⁻¹ ^ j / 2 := rfl
  rw [← mem_support, (curveBump j).support_eq, Metric.mem_ball, Real.dist_eq, abs_lt, h0]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem curveBump_zero (j : ℕ) : curveBump j 0 = 0 := by
  by_contra h
  linarith [(curveBump_ne_zero_iff.1 h).1, show (0 : ℝ) < 4⁻¹ ^ j by positivity]

/-- The supports of the bump functions are pairwise disjoint. -/
theorem eq_of_curveBump_ne_zero {i j : ℕ} {s : ℝ} (hi : curveBump i s ≠ 0)
    (hj : curveBump j s ≠ 0) : i = j := by
  have hle : ∀ {a b : ℕ}, a < b → (4 : ℝ)⁻¹ ^ b ≤ 4⁻¹ ^ a / 4 := fun {a b} hab ↦ by
    calc (4 : ℝ)⁻¹ ^ b ≤ 4⁻¹ ^ (a + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
      _ = 4⁻¹ ^ a / 4 := by rw [pow_succ, div_eq_mul_inv]
  rcases lt_trichotomy i j with h | h | h
  · linarith [hle h, (curveBump_ne_zero_iff.1 hi).1, (curveBump_ne_zero_iff.1 hj).2,
      show (0 : ℝ) < 4⁻¹ ^ i by positivity]
  · exact h
  · linarith [hle h, (curveBump_ne_zero_iff.1 hj).1, (curveBump_ne_zero_iff.1 hi).2,
      show (0 : ℝ) < 4⁻¹ ^ j by positivity]

/-- At every parameter at most one bump function is nonzero. -/
theorem exists_forall_ne_curveBump_eq_zero (s : ℝ) :
    ∃ j₀, ∀ j ≠ j₀, curveBump j s = 0 := by
  by_cases h : ∃ j₀, curveBump j₀ s ≠ 0
  · obtain ⟨j₀, hj₀⟩ := h
    exact ⟨j₀, fun j hj ↦ by_contra fun hs ↦ hj (eq_of_curveBump_ne_zero hs hj₀)⟩
  · push Not at h
    exact ⟨0, fun j _ ↦ h j⟩

/-- The derivatives of order at most `j` of the `j`-th bump function are bounded. -/
theorem exists_iteratedFDeriv_curveBump_le (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ j, ∀ s, ‖iteratedFDeriv ℝ i (curveBump j) s‖ ≤ C := by
  have h : ∀ i : ℕ, ∃ C, ∀ s, ‖iteratedFDeriv ℝ i (curveBump j) s‖ ≤ C := fun i ↦
    ((curveBump j).hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
      (((curveBump j).contDiff (n := i)).continuous_iteratedFDeriv le_rfl)
  choose C hC using h
  refine ⟨∑ i ∈ Finset.range (j + 1), |C i|, by positivity, fun i hi s ↦ (hC i s).trans ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |C i|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 (by omega)))

/-- **Smoothness of the interpolating series.** If finitely many sequences `D p n` of smooth
functions converge to zero with all their derivatives, uniformly, then along a subsequence `φ`
the series `∑ⱼ ψⱼ(s) D p (φ j) (u)` are smooth in `(s, u)`. -/
theorem exists_strictMono_contDiff_tsum_curveBump {E V P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Finite P]
    {D : P → ℕ → E → V} (hD : ∀ p n, ContDiff ℝ ∞ (D p n))
    (hlim : ∀ p k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ u, ‖iteratedFDeriv ℝ k (D p n) u‖ ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ p, ContDiff ℝ ∞
      (fun q : ℝ × E ↦ ∑' j, curveBump j q.1 • D p (φ j) q.2) := by
  choose C hC0 hC using exists_iteratedFDeriv_curveBump_le
  set δ : ℕ → ℝ := fun j ↦ 4⁻¹ ^ j / (C j + 1)
  have hδ : ∀ j, 0 < δ j := fun j ↦ div_pos (by positivity) (by linarith [hC0 j])
  obtain ⟨φ, hφ, hb⟩ := extraction_forall_of_eventually
    (P := fun j n ↦ ∀ p, ∀ k ∈ Iic j, ∀ u, ‖iteratedFDeriv ℝ k (D p n) u‖ ≤ δ j)
    fun j ↦ eventually_all.2 fun p ↦ (eventually_all_finite (finite_Iic j)).2 fun k _ ↦
      hlim p k _ (hδ j)
  refine ⟨φ, hφ, fun p ↦ ?_⟩
  have hs1 : ∀ j, ContDiff ℝ ∞ (fun q : ℝ × E ↦ curveBump j q.1) := fun j ↦
    (curveBump j).contDiff.comp contDiff_fst
  have hs2 : ∀ j, ContDiff ℝ ∞ (fun q : ℝ × E ↦ D p (φ j) q.2) := fun j ↦
    (hD p _).comp contDiff_snd
  refine contDiff_tsum_of_eventually (v := fun k j ↦ (2 : ℝ)⁻¹ ^ j)
    (fun j ↦ (hs1 j).smul (hs2 j))
    (fun k _ ↦ summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun k _ ↦ ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop k] with j hj q
  have h1 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun q : ℝ × E ↦ curveBump j q.1) q‖ ≤ C j := by
    intro i hi
    have h := (ContinuousLinearMap.fst ℝ ℝ E).iteratedFDeriv_comp_right
      (f := curveBump j) (n := ∞) (curveBump j).contDiff q (i := i) (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ i (curveBump j ∘ ContinuousLinearMap.fst ℝ ℝ E) q‖ ≤ _
    rw [h]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc _ ≤ C j * 1 ^ i := by
          gcongr
          · exact hC0 j
          · exact hC j i (hi.trans hj) _
          · exact ContinuousLinearMap.norm_fst_le ℝ ℝ E
      _ = C j := by simp
  have h2 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun q : ℝ × E ↦ D p (φ j) q.2) q‖ ≤ δ j := by
    intro i hi
    have h := (ContinuousLinearMap.snd ℝ ℝ E).iteratedFDeriv_comp_right
      (f := D p (φ j)) (n := ∞) (hD p _) q (i := i) (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ i (D p (φ j) ∘ ContinuousLinearMap.snd ℝ ℝ E) q‖ ≤ _
    rw [h]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc _ ≤ δ j * 1 ^ i := by
          gcongr
          · exact (hδ j).le
          · exact hb j p i (hi.trans hj) _
          · exact ContinuousLinearMap.norm_snd_le ℝ ℝ E
      _ = δ j := by simp
  have h3 := norm_iteratedFDeriv_smul_le (hs1 j) (hs2 j) q (n := k) (by exact_mod_cast le_top)
  refine h3.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C j * δ j := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
        refine mul_le_mul (mul_le_mul_of_nonneg_left (h1 i hik) (by positivity))
          (h2 _ (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (by positivity) (hC0 j))
    _ = 2 ^ k * (C j * δ j) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
        congr 1
        exact_mod_cast Nat.sum_range_choose k
    _ ≤ 2 ^ j * 4⁻¹ ^ j := by
        refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) ?_
          (mul_nonneg (hC0 j) (hδ j).le) (by positivity)
        change C j * (4⁻¹ ^ j / (C j + 1)) ≤ _
        rw [mul_div_assoc', div_le_iff₀ (by linarith [hC0 j])]
        have : (0 : ℝ) < 4⁻¹ ^ j := by positivity
        nlinarith [hC0 j]
    _ = 2⁻¹ ^ j := by rw [← mul_pow]; norm_num

/-! ### The curve of metrics -/

section Curve

open Bundle Manifold TauCeti TauCeti.Manifold
open scoped Manifold TauCeti.MetricCInfty

local notation "E²" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

local instance curveNormedAddCommGroup₁ : NormedAddCommGroup (E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance curveNormedSpace₁ : NormedSpace ℝ (E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance curveNormedAddCommGroup₂ : NormedAddCommGroup (E² →L[ℝ] E² →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance curveNormedSpace₂ : NormedSpace ℝ (E² →L[ℝ] E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance curveContinuousAdd (x : S) : ContinuousAdd (TangentSpace (𝓡 2) x →L[ℝ] ℝ) := inferInstance

/-- A family of metrics is jointly smooth if its coefficients in the charts are. -/
theorem isSmoothMetricFamilyOn_univ_of_chartMetric {r : ℝ → Metric S}
    (h : ∀ (s₀ : ℝ) (x : S), ∃ p : S, x ∈ (extChartAt (𝓡 2) p).source ∧ ContDiffAt ℝ ∞
      (fun q : ℝ × E² ↦ (r q.1).toNondegenerateMetric.chartMetric p q.2)
      (s₀, extChartAt (𝓡 2) p x)) :
    IsSmoothMetricFamilyOn r univ := by
  rw [isSmoothMetricFamilyOn_iff, univ_prod_univ, contMDiffOn_univ]
  rintro ⟨s₀, x⟩
  obtain ⟨p, hx, hp⟩ := h s₀ x
  let e := trivializationAt (E² →L[ℝ] E² →L[ℝ] ℝ)
    (fun x : S ↦ TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) p
  have hxs : x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) p).source := by
    simpa only [extChartAt_source] using hx
  rw [e.contMDiffAt_iff (by
    apply (Trivialization.mem_source e).mpr
    simp [e, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet, hxs])]
  refine ⟨contMDiffAt_snd, ?_⟩
  have hin : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × E²) ∞
      (fun z : ℝ × S ↦ (z.1, extChartAt (𝓡 2) p z.2)) (s₀, x) :=
    contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt' hxs).comp (s₀, x) contMDiffAt_snd)
  have h1 := ContMDiffAt.comp (s₀, x)
    (g := fun q : ℝ × E² ↦ (r q.1).toNondegenerateMetric.chartMetric p q.2) hp.contMDiffAt hin
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hx)]
    with z hz
  have hmetric : (r z.1).toNondegenerateMetric z.2 = (r z.1).inner z.2 := by
    ext v w
    exact ContMDiffRiemannianMetric.toNondegenerateMetric_apply _ _ _ _
  simp only [Function.comp_apply]
  rw [ContMDiffNondegenerateMetric.chartMetric_def, (extChartAt (𝓡 2) p).left_inv hz,
    ContMDiffNondegenerateMetric.inCoordinates_eq_tangentBilinFormInCoordinates,
    tangentBilinFormInCoordinates_def, hmetric]
  rfl

/-- **Converging metrics on a smooth curve.** Let `η_n → η₀` in the chart `C^∞` topology. There are
a subsequence `η_{φ j}`, parameters `c j → 0` and a jointly smooth curve `r` of metrics with
`r 0 = η₀` and `r (c j) = η_{φ j}`. -/
theorem exists_isSmoothMetricFamilyOn_of_tendsto {ηs : ℕ → Metric S} {η₀ : Metric S}
    (hlim : Tendsto ηs atTop (𝓝 η₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∃ r : ℝ → Metric S,
      IsSmoothMetricFamilyOn r univ ∧ r 0 = η₀ ∧ ∀ j, r (c j) = ηs (φ j) := by
  -- bump functions of the charts and a finite cover
  have hball : ∀ p : S, ∃ ρ > 0, Metric.closedBall (extChartAt (𝓡 2) p p) ρ ⊆
      (extChartAt (𝓡 2) p).target := fun p ↦ Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := 𝓡 2) p).mem_nhds (mem_extChartAt_target p))
  choose ρ hρ hρt using hball
  let χ : ∀ p : S, ContDiffBump (extChartAt (𝓡 2) p p) := fun p ↦
    ⟨ρ p / 2, ρ p, half_pos (hρ p), half_lt_self (hρ p)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : S ↦ (extChartAt (𝓡 2) p).source ∩
      extChartAt (𝓡 2) p ⁻¹' Metric.ball (extChartAt (𝓡 2) p p) (ρ p / 2))
    (fun p ↦ (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      Metric.isOpen_ball)
    fun p _ ↦ mem_iUnion.mpr ⟨p, mem_extChartAt_source p,
      Metric.mem_ball_self (half_pos (hρ p))⟩
  have hts : ∀ p, tsupport (χ p) = Metric.closedBall (extChartAt (𝓡 2) p p) (ρ p) := fun p ↦
    (χ p).tsupport_eq
  set M : Metric S → S → E² → (E² →L[ℝ] E² →L[ℝ] ℝ) := fun g p ↦
    g.toNondegenerateMetric.chartMetric p with hM
  have hMs : ∀ g p, ContDiffOn ℝ ∞ (M g p) (extChartAt (𝓡 2) p).target := fun g p ↦
    g.toNondegenerateMetric.contDiffOn_chartMetric p
  set D : t → ℕ → E² → (E² →L[ℝ] E² →L[ℝ] ℝ) := fun p n u ↦
    χ p.1 u • (M (ηs n) p u - M η₀ p u) with hD
  have hzero : ∀ (p : t) n u, u ∉ tsupport (χ p.1) → D p n =ᶠ[𝓝 u] fun _ ↦ 0 := by
    intro p n u hu
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hu] with v hv
    simp only [hD, image_eq_zero_of_notMem_tsupport hv, zero_smul]
  have hDs : ∀ p n, ContDiff ℝ ∞ (D p n) := by
    intro p n
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ tsupport (χ p.1)
    · have hut : u ∈ (extChartAt (𝓡 2) p.1).target := hρt _ (hts p.1 ▸ hu)
      have hn := (isOpen_extChartAt_target (I := 𝓡 2) p.1).mem_nhds hut
      exact (χ p.1).contDiff.contDiffAt.smul
        (((hMs _ _).contDiffAt hn).sub ((hMs _ _).contDiffAt hn))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero p n u hu)
  have hDlim : ∀ (p : t) k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ u, ‖iteratedFDeriv ℝ k (D p n) u‖ ≤ ε := by
    intro p k ε hε
    have hU : IsOpen (extChartAt (𝓡 2) p.1).target := isOpen_extChartAt_target p.1
    have hKU : Metric.closedBall (extChartAt (𝓡 2) p.1 p.1) (ρ p.1) ⊆
      (extChartAt (𝓡 2) p.1).target := hρt p.1
    have hK := isCompact_closedBall (extChartAt (𝓡 2) p.1 p.1) (ρ p.1)
    have hu : TendstoUniformlyOn (fun n z ↦ iteratedFDerivWithin ℝ k (D p n)
        (extChartAt (𝓡 2) p.1).target z) (fun _ ↦ 0) atTop
        (Metric.closedBall (extChartAt (𝓡 2) p.1 p.1) (ρ p.1)) := by
      have hχk : ContDiffOn ℝ k (χ p.1) (extChartAt (𝓡 2) p.1).target :=
        ((χ p.1).contDiff (n := k)).contDiffOn
      refine ContDiffOn.tendstoUniformlyOn_iteratedFDerivWithin_smul hχk hU.uniqueDiffOn
        hK hKU (.of_forall fun i ↦ contDiffOn_infty.mp
          ((hMs (ηs i) p).sub (hMs η₀ p)) k) fun j hj ↦ ?_
      exact TauCeti.tendstoUniformlyOn_iteratedFDerivWithin_sub_zero_of_isOpen hU hKU
        (.of_forall fun i ↦ contDiffOn_infty.mp (hMs (ηs i) p) j)
        (contDiffOn_infty.mp (hMs η₀ p) j)
        ((ContMDiffRiemannianMetric.tendsto_chartCk_iff (I := 𝓡 2) (M := S) ⊤).mp hlim p j
          le_top _ hKU hK)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n hn u
    by_cases hut : u ∈ tsupport (χ p.1)
    · have h1 := hn u (hts p.1 ▸ hut)
      rw [dist_zero_left, iteratedFDerivWithin_of_isOpen k hU (hKU (hts p.1 ▸ hut))] at h1
      exact h1.le
    · rw [(hzero p n u hut).iteratedFDeriv ℝ k |>.eq_of_nhds]
      simpa using hε.le
  obtain ⟨φ, hφ, hsum⟩ := exists_strictMono_contDiff_tsum_curveBump hDs hDlim
  -- the curve
  choose J hJ using exists_forall_ne_curveBump_eq_zero
  have hmem : ∀ s, curveBump (J s) s ∈ unitInterval := fun s ↦
    ⟨(curveBump (J s)).nonneg, (curveBump (J s)).le_one⟩
  set r : ℝ → Metric S := fun s ↦ η₀.convexCombination (ηs (φ (J s))) ⟨_, hmem s⟩ with hr
  have hrM : ∀ s p, ∀ u ∈ (extChartAt (𝓡 2) p).target, M (r s) p u =
      M η₀ p u + ∑' j, curveBump j s • (M (ηs (φ j)) p u - M η₀ p u) := by
    intro s p u hu
    rw [tsum_eq_single (J s) fun j hj ↦ by rw [hJ s j hj, zero_smul]]
    ext v w
    change M (r s) p u v w = M η₀ p u v w +
      curveBump (J s) s * (M (ηs (φ (J s))) p u v w - M η₀ p u v w)
    simp only [hM]
    rw [ContMDiffNondegenerateMetric.chartMetric_apply _ hu,
      ContMDiffNondegenerateMetric.chartMetric_apply _ hu,
      ContMDiffNondegenerateMetric.chartMetric_apply _ hu]
    simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hr,
      ContMDiffRiemannianMetric.convexCombination_inner]
    ring
  refine ⟨φ, hφ, fun j ↦ 4⁻¹ ^ j,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), r, ?_, ?_, fun j ↦ ?_⟩
  · refine isSmoothMetricFamilyOn_univ_of_chartMetric fun s₀ x ↦ ?_
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    refine ⟨p, hx.1, ?_⟩
    have hxt : extChartAt (𝓡 2) p x ∈ (extChartAt (𝓡 2) p).target :=
      (extChartAt (𝓡 2) p).map_source hx.1
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × E² ↦ M η₀ p q.2) (s₀, extChartAt (𝓡 2) p x) :=
      ((hMs η₀ p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds hxt)).comp
        (s₀, extChartAt (𝓡 2) p x) contDiffAt_snd
    refine (h1.add (hsum ⟨p, hp⟩).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hx.2)]
      with q hq
    change M (r q.1) p q.2 = _
    rw [hrM _ _ _ (hρt p (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (half_le_self (hρ p).le) hq)))]
    congr 1
    refine tsum_congr fun j ↦ ?_
    have h1 : χ p q.2 = 1 := (χ p).one_of_mem_closedBall (Metric.ball_subset_closedBall hq)
    simp only [hD, h1, one_smul]
  · ext x v w
    simp only [hr, ContMDiffRiemannianMetric.convexCombination_inner, curveBump_zero]
    ring
  · have hj : J ((4 : ℝ)⁻¹ ^ j) = j := by
      by_contra h
      have := hJ ((4 : ℝ)⁻¹ ^ j) j (Ne.symm h)
      rw [curveBump_self] at this
      exact one_ne_zero this
    ext x v w
    have h2 : ∀ i, i = j → curveBump i ((4 : ℝ)⁻¹ ^ j) = 1 := by
      rintro _ rfl
      exact curveBump_self _
    have h1 := h2 _ hj
    simp only [hr, ContMDiffRiemannianMetric.convexCombination_inner, hj]
    rw [h1]
    ring

end Curve

end HearSurface
