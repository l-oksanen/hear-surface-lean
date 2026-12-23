module

public import Solution.HearSurface.LaplaceChart
public import Solution.HearSurface.Kernels.JetBound

/-!
# The Laplacian on functions with bounded chart derivatives

Let the chart metric of `b` be elliptic at a chart point `z`, with derivatives bounded with one
frequency `N`. Then the coefficients of the Laplacian in the chart have derivatives bounded with the
same frequency (`exists_jetBound_lapCoeff`), and the Laplacian of a function whose derivatives are
bounded with the frequency `N` has the same property, with an amplitude larger by a constant times
`N²` (`jetBound_laplaceBeltrami`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

local notation "E²" => EuclideanSpace ℝ (Fin 2)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- The operator norm on the linear forms on `ℝ²`. -/
local instance instNormedAddCommGroupDualJet : NormedAddCommGroup (E² →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The operator norm on the linear forms on `ℝ²`. -/
local instance instNormedSpaceDualJet : NormedSpace ℝ (E² →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The operator norm on the bilinear forms on `ℝ²`. -/
local instance instNormedAddCommGroupBilinJet : NormedAddCommGroup (E² →L[ℝ] E² →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The operator norm on the bilinear forms on `ℝ²`. -/
local instance instNormedSpaceBilinJet : NormedSpace ℝ (E² →L[ℝ] E² →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The operator norm on the trilinear forms on `ℝ²`. -/
local instance instNormedAddCommGroupTrilinJet : NormedAddCommGroup (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The operator norm on the trilinear forms on `ℝ²`. -/
local instance instNormedSpaceTrilinJet : NormedSpace ℝ (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The set of the metric jets `(A, B)` with `A(v, v) ≥ c |v|²` and with `|A|, |B| ≤ M`. -/
def ellipticJets (c M : ℝ) : Set ((E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ)) :=
  {p | (∀ v, c * ‖v‖ ^ 2 ≤ p.1 v v) ∧ ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M}

theorem isCompact_ellipticJets (c M : ℝ) : IsCompact (ellipticJets c M) := by
  have hcl : IsClosed (ellipticJets c M) := by
    have h0 : IsClosed {p : (E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) |
        ∀ v, c * ‖v‖ ^ 2 ≤ p.1 v v} := by
      rw [ofPred_forall]
      refine isClosed_iInter fun v ↦ ?_
      have h : Continuous fun p : (E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) ↦
          p.1 v v := (continuous_fst.clm_apply continuous_const).clm_apply continuous_const
      exact isClosed_le continuous_const h
    have h1 : IsClosed {p : (E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) | ‖p.1‖ ≤ M} :=
      isClosed_le continuous_fst.norm continuous_const
    have h2 : IsClosed {p : (E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) | ‖p.2‖ ≤ M} :=
      isClosed_le continuous_snd.norm continuous_const
    exact h0.inter (h1.inter h2)
  refine Metric.isCompact_of_isClosed_isBounded hcl
    ((Metric.isBounded_closedBall (x := 0) (r := M)).subset fun p hp ↦ ?_)
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le hp.2.1 hp.2.2

theorem isInvertible_of_mem_ellipticJets {c M : ℝ} (hc : 0 < c)
    {p : (E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ)} (hp : p ∈ ellipticJets c M) :
    p.1.IsInvertible := by
  refine ContinuousLinearMap.isInvertible_of_separatingLeft fun v hv ↦ ?_
  have h1 := hp.1 v
  have h2 : p.1 v v = 0 := hv v
  rw [h2] at h1
  have h3 : ‖v‖ ^ 2 ≤ 0 := by
    by_contra h
    push Not at h
    nlinarith
  simpa using h3

/-- **The coefficients of the Laplacian in a chart.** If the chart metric is bounded below by
`c > 0` at `z` and the derivatives of the chart metric and of its first derivative are bounded by
`B N^k`, then the derivatives of the coefficients are bounded by `C N^k`, and `C` depends only on
`c`, `B` and the order. -/
theorem exists_jetBound_lapCoeff {c : ℝ} (hc : 0 < c) (B : ℝ) (a : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (b : Metric Y) (x₀ : Y), ∀ z ∈ (extChartAt (𝓡 2) x₀).target, ∀ N ≥ (1 : ℝ),
      (∀ v, c * ‖v‖ ^ 2 ≤ chartG b x₀ z v v) →
      (∀ k ≤ a, ‖iteratedFDeriv ℝ k (chartG b x₀) z‖ ≤ B * N ^ k) →
      (∀ k ≤ a, ‖iteratedFDeriv ℝ (k + 1) (chartG b x₀) z‖ ≤ B * N ^ k) →
      (∀ i j, JetBound a (lapCoeff2 b x₀ i j) z C N) ∧
        ∀ k, JetBound a (lapCoeff1 b x₀ k) z C N := by
  have hU : IsOpen {p : (E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) |
      p.1.IsInvertible} := isOpen_setOf_isInvertible_bilin.preimage continuous_fst
  have hSU : ellipticJets c B ⊆ {p | p.1.IsInvertible} := fun p hp ↦
    isInvertible_of_mem_ellipticJets hc hp
  -- a smooth function of the jet
  have key : ∀ Φ : (E² →L[ℝ] E² →L[ℝ] ℝ) × (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) → ℝ,
      ContDiffOn ℝ ∞ Φ {p | p.1.IsInvertible} → ∃ C ≥ (0 : ℝ), ∀ (b : Metric Y) (x₀ : Y),
      ∀ z ∈ (extChartAt (𝓡 2) x₀).target, ∀ N ≥ (1 : ℝ),
      (∀ v, c * ‖v‖ ^ 2 ≤ chartG b x₀ z v v) →
      (∀ k ≤ a, ‖iteratedFDeriv ℝ k (chartG b x₀) z‖ ≤ B * N ^ k) →
      (∀ k ≤ a, ‖iteratedFDeriv ℝ (k + 1) (chartG b x₀) z‖ ≤ B * N ^ k) →
      JetBound a (Φ ∘ chartJet b x₀) z C N := by
    intro Φ hΦ
    obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_le_of_isCompact hU hΦ
      (isCompact_ellipticJets c B) hSU a
    refine ⟨a.factorial * C * (2 * |B| + 1) ^ a, by positivity,
      fun b x₀ z hz N hN hell h0 h1 ↦ ?_⟩
    have hN0 : 0 ≤ N := zero_le_one.trans hN
    have hG : ContDiffAt ℝ ∞ (chartG b x₀) z :=
      (contDiffOn_chartG b x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
    have hJ0 : JetBound a (chartG b x₀) z |B| N := ⟨hG.of_le (by exact_mod_cast le_top),
      fun k hk ↦ (h0 k hk).trans (by gcongr; exact le_abs_self B)⟩
    have hJ1 : JetBound a (fderiv ℝ (chartG b x₀)) z |B| N := by
      refine ⟨hG.fderiv_right (by exact_mod_cast le_top), fun k hk ↦ ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact (h1 k hk).trans (by gcongr; exact le_abs_self B)
    have hJ : JetBound a (chartJet b x₀) z (2 * |B| + 1) N :=
      (hJ0.prodMk hJ1 hN0).mono le_rfl (by linarith) hN0 le_rfl
    have hmem : chartJet b x₀ z ∈ ellipticJets c B := by
      refine ⟨hell, ?_, ?_⟩
      · change ‖chartG b x₀ z‖ ≤ B
        simpa using h0 0 (Nat.zero_le a)
      · have := h1 0 (Nat.zero_le a)
        rw [← norm_iteratedFDeriv_fderiv] at this
        change ‖fderiv ℝ (chartG b x₀) z‖ ≤ B
        simpa using this
    have hB1 : 1 ≤ 2 * |B| + 1 := by linarith [abs_nonneg B]
    exact (JetBound.comp ((hΦ.contDiffAt (hU.mem_nhds (hSU hmem))).of_le
      (by exact_mod_cast le_top)) (fun k hk ↦ hC k hk _ hmem) hJ hN0 hB1).absorb hB1 hN0
  have h2 : ∀ i j, ContDiffOn ℝ ∞ (fun p : (E² →L[ℝ] E² →L[ℝ] ℝ) ×
      (E² →L[ℝ] E² →L[ℝ] E² →L[ℝ] ℝ) ↦ invCoeff i j p.1) {p | p.1.IsInvertible} := fun i j ↦
    (contDiffOn_invCoeff i j).comp contDiff_fst.contDiffOn fun p hp ↦ hp
  choose C2 hC20 hC2 using fun i j ↦ key _ (h2 i j)
  choose C1 hC10 hC1 using fun k ↦ key _ (contDiffOn_jetCoeff k)
  have hs2 : ∀ i j, C2 i j ≤ ∑ i, ∑ j, C2 i j := fun i j ↦
    (Finset.single_le_sum (f := fun j ↦ C2 i j) (fun j _ ↦ hC20 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, C2 i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC20 i j) (Finset.mem_univ i))
  have hs1 : ∀ k, C1 k ≤ ∑ k, C1 k := fun k ↦
    Finset.single_le_sum (f := C1) (fun k _ ↦ hC10 k) (Finset.mem_univ k)
  have h20 : 0 ≤ ∑ i, ∑ j, C2 i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC20 i j
  have h10 : 0 ≤ ∑ k, C1 k := Finset.sum_nonneg fun k _ ↦ hC10 k
  refine ⟨1 + ∑ i, ∑ j, C2 i j + ∑ k, C1 k, by linarith,
    fun b x₀ z hz N hN hell h0 h1 ↦ ⟨fun i j ↦ ?_, fun k ↦ ?_⟩⟩
  · exact (hC2 i j b x₀ z hz N hN hell h0 h1).mono le_rfl (by linarith [hs2 i j])
      (zero_le_one.trans hN) le_rfl
  · rw [lapCoeff1_eq_jetCoeff]
    exact (hC1 k b x₀ z hz N hN hell h0 h1).mono le_rfl (by linarith [hs1 k])
      (zero_le_one.trans hN) le_rfl

/-- The entry `(i, j)` of the matrix of the chart metric. -/
def chartEntry (b : Metric Y) (x₀ : Y) (i j : Fin 2) (z : E²) : ℝ :=
  chartG b x₀ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The chart metric is the sum of its coefficients times fixed bilinear forms. -/
theorem exists_norm_iteratedFDeriv_chartG_le (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsClosedSurface Y] :
    ∃ M ≥ (0 : ℝ), ∀ (g : Metric Y) (x₀ : Y), ∀ z ∈ (extChartAt (𝓡 2) x₀).target,
      ∀ (k : ℕ) (B : ℝ), (∀ i j, ‖iteratedFDeriv ℝ k (chartEntry g x₀ i j) z‖ ≤ B) →
        ‖iteratedFDeriv ℝ k (chartG g x₀) z‖ ≤ M * B := by
  set T : Fin 2 → Fin 2 → ℝ →L[ℝ] (E² →L[ℝ] E² →L[ℝ] ℝ) := fun i j ↦
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      ((EuclideanSpace.proj i : E² →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : E² →L[ℝ] ℝ)) with hT
  have hG : ∀ (g : Metric Y) (x₀ : Y), chartG g x₀ =
      fun z ↦ ∑ i, ∑ j, T i j (chartEntry g x₀ i j z) := fun g x₀ ↦ by
    funext z
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have hu : ∀ u : E², u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 :=
      fun u ↦ by ext i; fin_cases i <;> simp
    conv_lhs => rw [hu u, hu v]
    simp [hT, Fin.sum_univ_two, chartEntry]
    ring
  refine ⟨∑ i, ∑ j, ‖T i j‖, by positivity, fun g x₀ z hz k B hB ↦ ?_⟩
  have hs : ∀ i j, ContDiffAt ℝ k (chartEntry g x₀ i j) z := fun i j ↦ by
    have h1 : ContDiffAt ℝ ∞ (chartG g x₀) z :=
      (contDiffOn_chartG g x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
    exact ((h1.clm_apply contDiffAt_const).clm_apply contDiffAt_const).of_le
      (by exact_mod_cast le_top)
  have hTs : ∀ i j, ContDiffAt ℝ k (fun z ↦ T i j (chartEntry g x₀ i j z)) z := fun i j ↦
    (T i j).contDiff.contDiffAt.comp z (hs i j)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have hsum : ∀ (f : Fin 2 → E² → (E² →L[ℝ] E² →L[ℝ] ℝ)), (∀ i, ContDiffAt ℝ k (f i) z) →
      iteratedFDeriv ℝ k (fun z ↦ ∑ i, f i z) z = ∑ i, iteratedFDeriv ℝ k (f i) z := fun f hf ↦ by
    rw [← iteratedFDeriv_sum_apply fun i _ ↦ hf i]
    congr 1
  rw [hG, hsum _ fun i ↦ ContDiffAt.sum fun j _ ↦ hTs i j, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [hsum _ fun j ↦ hTs i j, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine ((T i j).norm_iteratedFDeriv_comp_left (hs i j) le_rfl).trans ?_
  exact mul_le_mul_of_nonneg_left (hB i j) (norm_nonneg _)

/-- The bounds of `exists_jetBound_lapCoeff`, in terms of the entries of the chart metric. -/
theorem exists_jetBound_lapCoeff_of_entries {c : ℝ} (hc : 0 < c) (B : ℝ) (a : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (b : Metric Y) (x₀ : Y), ∀ z ∈ (extChartAt (𝓡 2) x₀).target, ∀ N ≥ (1 : ℝ),
      (∀ v, c * ‖v‖ ^ 2 ≤ chartG b x₀ z v v) →
      (∀ k ≤ a, ∀ i j, ‖iteratedFDeriv ℝ k (chartEntry b x₀ i j) z‖ ≤ B * N ^ k) →
      (∀ k ≤ a, ∀ i j, ‖iteratedFDeriv ℝ (k + 1) (chartEntry b x₀ i j) z‖ ≤ B * N ^ k) →
      (∀ i j, JetBound a (lapCoeff2 b x₀ i j) z C N) ∧
        ∀ k, JetBound a (lapCoeff1 b x₀ k) z C N := by
  obtain ⟨M, -, hM⟩ := exists_norm_iteratedFDeriv_chartG_le Y
  obtain ⟨C, hC1, hC⟩ := exists_jetBound_lapCoeff (Y := Y) hc (M * B) a
  refine ⟨C, hC1, fun b x₀ z hz N hN hell h0 h1 ↦ hC b x₀ z hz N hN hell (fun k hk ↦ ?_)
    fun k hk ↦ ?_⟩
  · rw [mul_assoc]
    exact hM b x₀ z hz k _ (h0 k hk)
  · rw [mul_assoc]
    exact hM b x₀ z hz (k + 1) _ (h1 k hk)

/-- The function `F` on `WithMetric b` read in the chart at `x₀`. -/
def inChartW {V : Type*} (b : Metric Y) (x₀ : Y) (F : WithMetric b → V) (z : E²) : V :=
  F (WithMetric.toWithMetric b ((extChartAt (𝓡 2) x₀).symm z))

theorem contDiffAt_inChartW {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {b : Metric Y}
    {x₀ : Y} {F : WithMetric b → V} (hF : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ F) {z : E²}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) : ContDiffAt ℝ ∞ (inChartW b x₀ F) z :=
  ((hF.comp WithMetric.contMDiff_toWithMetric).contMDiffAt).contDiffAt_comp_extChartAt_symm_of_mem_target
    hz

/-- **The Laplacian of a function with bounded derivatives.** If the derivatives of order at most
`a + 2` of the smooth function `F` at the chart point `z` are bounded by `A N^k`, and those of the
coefficients of the Laplacian by `C N^k`, then the derivatives of order at most `a` of `Δ F` are
bounded by `6 · 2^a C A N² N^k`. -/
theorem jetBound_laplaceBeltrami {b : Metric Y} {x₀ : Y} {F : WithMetric b → ℝ}
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F) {z : E²} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    {a : ℕ} {C A N : ℝ} (hN : 1 ≤ N) (h2 : ∀ i j, JetBound a (lapCoeff2 b x₀ i j) z C N)
    (h1 : ∀ k, JetBound a (lapCoeff1 b x₀ k) z C N)
    (hA : JetBound (a + 2) (inChartW b x₀ F) z A N) :
    JetBound a (inChartW b x₀ (laplaceBeltrami (𝓡 2) F)) z (6 * (2 ^ a * (C * (A * N ^ 2)))) N := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hC := (h1 0).nonneg
  have hA0 := hA.nonneg
  have hev : inChartW b x₀ (laplaceBeltrami (𝓡 2) F) =ᶠ[𝓝 z] fun w ↦
      ∑ i, ∑ j, lapCoeff2 b x₀ i j w *
          fderiv ℝ (fderiv ℝ (inChartW b x₀ F)) w (eb i) (eb j) +
        ∑ k, lapCoeff1 b x₀ k w * fderiv ℝ (inChartW b x₀ F) w (eb k) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with w hw
    exact lapAt_extChartAt_symm b x₀
      ⟨fun y ↦ F (WithMetric.toWithMetric b y), hF.comp WithMetric.contMDiff_toWithMetric⟩ hw
  have heb : ∀ i, ‖(eb i : E²)‖ = 1 := fun i ↦ (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i
  have hD1 : JetBound (a + 1) (fderiv ℝ (inChartW b x₀ F)) z (A * N) N := hA.fderiv
  have hD2 : JetBound a (fderiv ℝ (fderiv ℝ (inChartW b x₀ F))) z (A * N * N) N := hD1.fderiv
  have hT1 : ∀ k, JetBound a (fun w ↦ fderiv ℝ (inChartW b x₀ F) w (eb k)) z (A * N ^ 2) N :=
    fun k ↦ by
    refine (hD1.clm_comp_of_le (T := ContinuousLinearMap.apply ℝ ℝ (eb k : E²)) ?_).mono
      (Nat.le_succ a) ?_ hN0 le_rfl
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
      simpa [heb k, mul_comm] using B.le_opNorm (eb k)
    · nlinarith [mul_nonneg hA0 hN0]
  have hT2 : ∀ i j, JetBound a (fun w ↦ fderiv ℝ (fderiv ℝ (inChartW b x₀ F)) w (eb i) (eb j)) z
      (A * N ^ 2) N := fun i j ↦ by
    refine (hD2.clm_comp_of_le (T := (ContinuousLinearMap.apply ℝ ℝ (eb j : E²)).comp
      (ContinuousLinearMap.apply ℝ (E² →L[ℝ] ℝ) (eb i : E²))) ?_).mono le_rfl
      (le_of_eq (by ring : A * N * N = A * N ^ 2)) hN0 le_rfl
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
    simpa [heb i, heb j, mul_comm] using B.le_opNorm₂ (eb i) (eb j)
  refine JetBound.congr ?_ hev
  refine ((JetBound.sum _ hN0 fun i _ ↦ JetBound.sum _ hN0 fun j _ ↦ (h2 i j).mul hN0 (hT2 i j)).add
    (JetBound.sum _ hN0 fun k _ ↦ (h1 k).mul hN0 (hT1 k))).mono le_rfl (le_of_eq ?_) hN0 le_rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end HearSurface
