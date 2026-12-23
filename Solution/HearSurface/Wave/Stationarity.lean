module

public import Solution.HearSurface.Wave.PathSum

/-!
# Paths without stationary points on a `C²` neighborhood

`PathData.exists_isNonstat`: if the phases of the closed paths of the metric `β₀` have no stationary
points on the support of the cutoffs, then the phases of the closed paths of all metrics of a `C²`
neighborhood have no stationary points, with a uniform bound, also for slightly longer momenta of
the plane waves.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance instNACGDualSt : NormedAddCommGroup (E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSDualSt : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNACGBilinSt : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinSt : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNACGPairSt : NormedAddCommGroup (E2 × E2 →L[ℝ] E2) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSPairSt : NormedSpace ℝ (E2 × E2 →L[ℝ] E2) := ContinuousLinearMap.toNormedSpace

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### The length of a covector for close metrics -/

theorem covNorm_le_of_le {g g' : Metric S} {p : S} {z : E2} (hz : z ∈ (extChartAt (𝓡 2) p).target)
    {d : ℝ} (hd : 0 < d) (h : ∀ v, chartG g' p z v v ≤ d ^ 2 * chartG g p z v v) (θ : E2) :
    covNorm g p z θ ≤ d * covNorm g' p z θ := by
  obtain ⟨c, hc, hell⟩ := exists_chartG_ge g' p hz
  have hbdd : BddAbove {r | ∃ v : E2, chartG g' p z v v ≤ 1 ∧ r = |⟪θ, v⟫_ℝ|} := by
    refine ⟨‖θ‖ * √c⁻¹, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    refine (abs_real_inner_le_norm θ v).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine Real.le_sqrt_of_sq_le ?_
    rw [← one_div, le_div_iff₀ hc]
    linarith [hell v]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro r ⟨w, hw, rfl⟩
  have hw' : chartG g' p z (d⁻¹ • w) (d⁻¹ • w) ≤ 1 := by
    rw [map_smul, map_smul]
    change d⁻¹ * (d⁻¹ * chartG g' p z w w) ≤ 1
    have h1 := h w
    have h2 : chartG g p z w w ≤ 1 := hw
    have h3 : chartG g' p z w w ≤ d ^ 2 := h1.trans (by nlinarith [sq_nonneg d])
    calc d⁻¹ * (d⁻¹ * chartG g' p z w w) ≤ d⁻¹ * (d⁻¹ * d ^ 2) := by gcongr
      _ = 1 := by field_simp
  have h4 : |⟪θ, d⁻¹ • w⟫_ℝ| ≤ covNorm g' p z θ := le_csSup hbdd ⟨_, hw', rfl⟩
  rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.2 hd), inv_mul_le_iff₀ hd] at h4
  exact h4

theorem eventually_covNorm_le (β₀ : Metric S) (p : S) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) p).target) {d : ℝ} (hd : 1 < d) :
    ∀ᶠ β in 𝓝 β₀, ∀ z ∈ K, ∀ θ, covNorm β₀ p z θ ≤ d * covNorm β p z θ := by
  obtain ⟨c, hc, hell⟩ := exists_pos_mul_sq_le_chartMetric β₀ p hK hKt
  have hε : 0 < c * (d ^ 2 - 1) := mul_pos hc (by nlinarith)
  filter_upwards [eventually_jet_close β₀ p hK hKt hε] with β hβ z hz θ
  refine covNorm_le_of_le (hKt hz) (by linarith) (fun v ↦ ?_) θ
  have h1 : ‖chartG β p z - chartG β₀ p z‖ ≤ c * (d ^ 2 - 1) :=
    (norm_fst_le (chartJet β p z - chartJet β₀ p z)).trans (hβ z hz).1
  have h2 : |(chartG β p z - chartG β₀ p z) v v| ≤ c * (d ^ 2 - 1) * ‖v‖ * ‖v‖ := by
    refine ((chartG β p z - chartG β₀ p z).le_opNorm₂ v v).trans ?_
    gcongr
  have h3 : (chartG β p z - chartG β₀ p z) v v = chartG β p z v v - chartG β₀ p z v v := rfl
  have h4 : c * ‖v‖ ^ 2 ≤ chartG β₀ p z v v := hell z hz v
  rw [h3] at h2
  have h5 := (abs_le.1 h2).2
  have h6 : (d ^ 2 - 1) * (c * ‖v‖ ^ 2) ≤ (d ^ 2 - 1) * chartG β₀ p z v v :=
    mul_le_mul_of_nonneg_left h4 (by nlinarith)
  nlinarith

theorem continuousOn_covNorm (g : Metric S) (p : S) :
    ContinuousOn (fun q : E2 × E2 ↦ covNorm g p q.1 q.2)
      ((extChartAt (𝓡 2) p).target ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : E2 × E2 ↦ covSq g p q.2 q.1)
      ((extChartAt (𝓡 2) p).target ×ˢ univ) := by
    unfold covSq
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact (contDiffOn_lapCoeff2 g p i j).continuousOn.comp continuousOn_fst fun q hq ↦ hq.1
  refine (Real.continuous_sqrt.comp_continuousOn h1).congr fun q hq ↦ ?_
  obtain ⟨h2, h3⟩ := covNorm_sq g p hq.1 q.2
  rw [Function.comp_apply, ← h2, Real.sqrt_sq h3]

/-! ### The derivative of the phase -/

/-- The derivative of the phase in the direction `w`, as a function of the normal coordinates `Z_j`
of the edges and the derivatives `DZ_j`. -/
def dPhase {n : ℕ} (pr : Fin n → Fin n) (J : Finset (Fin n)) (Z : Fin n → E2)
    (DZ : Fin n → (E2 × E2 →L[ℝ] E2)) (r : ℝ) (θ : Fin n → E2) (y w : PathVar n) : ℝ :=
  ∑ j, (⟪DZ j (w.1 j, w.1 (pr j)), y.2.1 j⟫_ℝ + ⟪Z j, w.2.1 j⟫_ℝ +
    2 * ⟪y.2.2 j, w.2.2 j⟫_ℝ * (r ^ 2 - ‖y.2.1 j‖ ^ 2) -
      ‖y.2.2 j‖ ^ 2 * (2 * ⟪y.2.1 j, w.2.1 j⟫_ℝ)) + ∑ j ∈ J, ⟪w.1 j, θ j⟫_ℝ

theorem fderiv_chartPhase (g : Metric S) (p : S) {n : ℕ} (pr : Fin n → Fin n) (J : Finset (Fin n))
    (r : ℝ) (θ : Fin n → E2) {y : PathVar n}
    (hy : ∀ j, DifferentiableAt ℝ (normalCoordChart g p) (y.1 j, y.1 (pr j))) (w : PathVar n) :
    fderiv ℝ (chartPhase g p pr J r θ) y w = dPhase pr J
      (fun j ↦ normalCoordChart g p (y.1 j, y.1 (pr j)))
      (fun j ↦ fderiv ℝ (normalCoordChart g p) (y.1 j, y.1 (pr j))) r θ y w := by
  have hz : ∀ j, HasFDerivAt (fun y : PathVar n ↦ y.1 j)
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Fin n → E2) _)) y := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E2) j).comp
      (ContinuousLinearMap.fst ℝ (Fin n → E2) ((Fin n → E2) × (Fin n → E2)))).hasFDerivAt
  have hx : ∀ j, HasFDerivAt (fun y : PathVar n ↦ y.2.1 j)
      ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℝ (Fin n → E2) _).comp
        (ContinuousLinearMap.snd ℝ (Fin n → E2) _))) y := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E2) j).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → E2) (Fin n → E2)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → E2) ((Fin n → E2) × (Fin n → E2))))).hasFDerivAt
  have hv : ∀ j, HasFDerivAt (fun y : PathVar n ↦ y.2.2 j)
      ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℝ (Fin n → E2) _).comp
        (ContinuousLinearMap.snd ℝ (Fin n → E2) _))) y := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E2) j).comp
      ((ContinuousLinearMap.snd ℝ (Fin n → E2) (Fin n → E2)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → E2) ((Fin n → E2) × (Fin n → E2))))).hasFDerivAt
  have hZ : ∀ j, HasFDerivAt (fun y : PathVar n ↦ normalCoordChart g p (y.1 j, y.1 (pr j))) _ y :=
    fun j ↦ HasFDerivAt.comp (g := normalCoordChart g p) (f := fun y : PathVar n ↦
      (y.1 j, y.1 (pr j))) y (hy j).hasFDerivAt ((hz j).prodMk (hz (pr j)))
  have h1 := (HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
    ((hZ j).inner ℝ (hx j)).add
      (((hv j).norm_sq).mul (((hx j).norm_sq).const_sub (r ^ 2)))).add
    (HasFDerivAt.fun_sum (u := J) fun j (_ : j ∈ J) ↦ (hz j).inner ℝ (hasFDerivAt_const (θ j) y))
  have h2 : fderiv ℝ (chartPhase g p pr J r θ) y = _ := HasFDerivAt.fderiv h1
  rw [h2, dPhase]
  simp only [add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [fderivInnerCLM_apply]
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [fderivInnerCLM_apply]

/-- The variables of the sum of the squares of the derivatives: the normal coordinates, their
derivatives, the radius, the momenta of the plane waves and the variables of the path. -/
abbrev PathTuple (n : ℕ) :=
  (Fin n → E2) × (Fin n → (E2 × E2 →L[ℝ] E2)) × ℝ × (Fin n → E2) × PathVar n

/-- The sum of the squares of the derivatives of the phase, as a function of a tuple. -/
def gradTuple {n : ℕ} (pr : Fin n → Fin n) (J : Finset (Fin n)) (τ : PathTuple n) : ℝ :=
  ∑ b, pathWeight J b *
    (dPhase pr J τ.1 τ.2.1 τ.2.2.1 τ.2.2.2.1 τ.2.2.2.2 (pathDir b)) ^ 2

theorem continuous_gradTuple {n : ℕ} (pr : Fin n → Fin n) (J : Finset (Fin n)) :
    Continuous (gradTuple pr J) := by
  unfold gradTuple dPhase
  refine continuous_finsetSum _ fun b _ ↦ continuous_const.mul (Continuous.pow ?_ 2)
  refine (continuous_finsetSum _ fun j _ ↦ ?_).add (continuous_finsetSum _ fun j _ ↦ ?_)
  · have h1 : Continuous fun τ : PathTuple n ↦ τ.2.1 j := by fun_prop
    have h2 := h1.clm_apply (continuous_const (y := ((pathDir b).1 j, (pathDir b).1 (pr j))))
    have h3 : Continuous fun τ : PathTuple n ↦ τ.2.2.2.2.2.1 j := by fun_prop
    have h4 : Continuous fun τ : PathTuple n ↦ τ.2.2.2.2.2.2 j := by fun_prop
    have h5 : Continuous fun τ : PathTuple n ↦ τ.1 j := by fun_prop
    have h6 : Continuous fun τ : PathTuple n ↦ τ.2.2.1 := by fun_prop
    exact (((h2.inner h3).add (h5.inner continuous_const)).add
      ((continuous_const.mul (h4.inner continuous_const)).mul
        ((h6.pow 2).sub (h3.norm.pow 2)))).sub
      ((h4.norm.pow 2).mul (continuous_const.mul (h3.inner continuous_const)))
  · have h1 : Continuous fun τ : PathTuple n ↦ τ.2.2.2.1 j := by fun_prop
    exact continuous_const.inner h1

/-- The tuple of a path of the metric `g`. -/
def tupleOf (g : Metric S) (p : S) {n : ℕ} (pr : Fin n → Fin n)
    (q : ℝ × (Fin n → E2) × PathVar n) : PathTuple n :=
  (fun j ↦ normalCoordChart g p (q.2.2.1 j, q.2.2.1 (pr j)),
    fun j ↦ fderiv ℝ (normalCoordChart g p) (q.2.2.1 j, q.2.2.1 (pr j)), q)

theorem gradSq_eq_gradTuple (g : Metric S) (p : S) {n : ℕ} (pr : Fin n → Fin n) (J : Finset (Fin n))
    (r : ℝ) (θ : Fin n → E2) {y : PathVar n}
    (hy : ∀ j, DifferentiableAt ℝ (normalCoordChart g p) (y.1 j, y.1 (pr j))) :
    gradSq pathDir (fun b _ ↦ pathWeight J b) (chartPhase g p pr J r θ) y =
      gradTuple pr J (tupleOf g p pr (r, θ, y)) := by
  simp only [gradSq, gradTuple, tupleOf, fderiv_chartPhase g p pr J r θ hy]

theorem pathWeight_nonneg {n : ℕ} (J : Finset (Fin n)) (b : Fin 3 × Fin n × Fin 2) :
    0 ≤ pathWeight J b := by
  rw [pathWeight]; split_ifs <;> norm_num

/-- The normal coordinates are smooth at pairs of points nearer than the injectivity radius. -/
theorem contDiffAt_normalCoordChart (g : Metric S) (p : S) {q : E2 × E2}
    (h1 : q.1 ∈ (extChartAt (𝓡 2) p).target) (h2 : q.2 ∈ (extChartAt (𝓡 2) p).target)
    (h : inCharts₂ p p (gdist g) q < injRad g) : ContDiffAt ℝ ∞ (normalCoordChart g p) q := by
  have hl : ContDiffAt ℝ ∞ (logC g p) (q.2, q.1) :=
    contDiffAt_logC g p h2 h1 (by rw [distC, gdist_comm]; exact h)
  have hG : ContDiffAt ℝ ∞ (fun q : E2 × E2 ↦ chartG g p q.2) q :=
    ((contDiffOn_chartG g p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds h2)).comp q
      contDiffAt_snd
  obtain ⟨c, hc, hell⟩ := exists_chartG_ge g p h2
  have hmem : chartG g p q.2 ∈ frameDom :=
    mem_frameDom_of_mem_ellSet (R := ‖chartG g p q.2‖) hc ⟨le_rfl, hell⟩
  have hF : ContDiffAt ℝ ∞ (fun q : E2 × E2 ↦ frameMap (chartG g p q.2)) q :=
    ContDiffAt.comp (g := frameMap) (f := fun q : E2 × E2 ↦ chartG g p q.2) q
      (contDiffOn_frameMap.contDiffAt (isOpen_frameDom.mem_nhds hmem)) hG
  have hl' : ContDiffAt ℝ ∞ (fun q : E2 × E2 ↦ logC g p (q.2, q.1)) q :=
    ContDiffAt.comp (g := logC g p) q hl (contDiffAt_snd.prodMk contDiffAt_fst)
  exact (hF.clm_apply hl').congr_of_eventuallyEq
    (Eventually.of_forall fun q' ↦ normalCoordChart_eq g p q')

/-- Positive functions on a finite set have a positive lower bound. -/
theorem exists_pos_le_of_finset {Q : Type*} (t : Finset Q) {f : Q → ℝ} (hf : ∀ q ∈ t, 0 < f q) :
    ∃ m > (0 : ℝ), ∀ q ∈ t, m ≤ f q := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a t _ ih =>
    obtain ⟨m, hm, h⟩ := ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)
    refine ⟨min m (f a), lt_min hm (hf a (Finset.mem_insert_self a t)), fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h q hq)

namespace PathData

variable {β₀ : Metric S} {A : WaveAtlas β₀} {n : ℕ} [NeZero n] (P : PathData A n)

/-- **No stationary points for the metric `β₀`**, for the paths with edges shorter than `r₀`. -/
def IsNonstatAt : Prop :=
  ∀ p ∈ A.t, ∀ r ∈ closure waveR, ∀ (θ : Fin n → E2) (y : PathVar n),
    (∀ j, y.1 j ∈ A.K' p) → (∀ j, inCharts₂ p p (gdist β₀) (y.1 j, y.1 (P.pr j)) < A.r₀) →
    2 * r * ∑ j, ‖y.2.2 j‖ ^ 2 ∈ Icc (P.T / 2) (2 * P.T) →
    ((fun j ↦ (extChartAt (𝓡 2) p).symm (y.1 j)), fun j ↦ ‖y.2.2 j‖ ^ 2) ∈ P.W →
    (∀ j ∈ P.J, covNorm β₀ p (y.1 j) (θ j) ≤ P.b j) →
    gradSq pathDir (fun b _ ↦ pathWeight P.J b) (chartPhase β₀ p P.pr P.J r θ) y ≠ 0

/-- The data with the bounds of the momenta of the plane waves increased by `s`. -/
def addB (s : ℝ) : PathData A n := { P with b := fun j ↦ P.b j + s }

/-- **The compact set of the configurations** of the metric `β₀` in the chart at `p` with edges of
length at most `r₂`, and with momenta of the plane waves that exceed the bounds by at most `s`. -/
theorem exists_compact_configs {p : S} (hp : p ∈ A.t) {r₂ : ℝ} (hr₂ : r₂ < A.r₀) {s : ℝ}
    (hs0 : 0 ≤ s) :
    ∃ 𝒞 : Set (ℝ × (Fin n → E2) × PathVar n), IsCompact 𝒞 ∧
      (∀ q, q ∈ 𝒞 ↔ q.1 ∈ closure waveR ∧ q.2.2 ∈ pathDom β₀ p P.pr (A.K' p) r₂ P.M ∧
        2 * q.1 * ∑ j, ‖q.2.2.2.2 j‖ ^ 2 ∈ Icc (P.T / 2) (2 * P.T) ∧
        ((fun j ↦ (extChartAt (𝓡 2) p).symm (q.2.2.1 j)), fun j ↦ ‖q.2.2.2.2 j‖ ^ 2) ∈ P.W ∧
        (∀ j ∈ P.J, covNorm β₀ p (q.2.2.1 j) (q.2.1 j) ≤ P.b j + s) ∧ ∀ j ∉ P.J, q.2.1 j = 0) ∧
      ContinuousOn (tupleOf β₀ p P.pr) 𝒞 ∧
      (∀ j, ContinuousOn (fun q ↦ covNorm β₀ p (q.2.2.1 j) (q.2.1 j)) 𝒞) ∧
      ContinuousOn (fun q j ↦ (extChartAt (𝓡 2) p).symm (q.2.2.1 j)) 𝒞 := by
  have hβ₀ : β₀ ∈ A.𝒰 := mem_of_mem_nhds A.nhds
  have hKc := A.isCompact_K' p hp
  have hKt := K'_subset_target (A := A) hp
  have hinj := A.lt_injRad hβ₀
  have hRc : IsCompact (closure waveR) := (Metric.isBounded_Ioo _ _).isCompact_closure
  -- a bound of the momenta of the plane waves
  obtain ⟨c, hc, hell⟩ := exists_pos_mul_sq_le_chartMetric β₀ p hKc hKt
  obtain ⟨M', hM'⟩ := hKc.exists_bound_of_continuousOn
    ((contDiffOn_chartG β₀ p).continuousOn.mono hKt)
  set M₁ := |M'| + 1
  have hM₁ : 0 < M₁ := by positivity
  set B : ℝ := ∑ j, (|P.b j| + s)
  have hBj : ∀ j, |P.b j| + s ≤ B := fun j ↦
    Finset.single_le_sum (f := fun j ↦ |P.b j| + s) (fun j _ ↦ by positivity) (Finset.mem_univ j)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ by positivity
  set Θ : ℝ := √(B ^ 2 / (c / M₁ ^ 2)) with hΘ
  have hΘj : ∀ (z θ : E2) (j : Fin n), z ∈ A.K' p → covNorm β₀ p z θ ≤ P.b j + s → ‖θ‖ ≤ Θ :=
    fun z θ j hz hθ ↦ by
      have h1 := (covNorm_bounds_of (hKt hz) hc hM₁ (fun v ↦ hell z hz v) (fun v w ↦ by
        refine ((chartG β₀ p z).le_opNorm₂ v w).trans ?_
        gcongr
        exact (hM' z hz).trans ((le_abs_self M').trans (by linarith))) θ).1
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine h1.trans (pow_le_pow_left₀ (covNorm_nonneg β₀ p (hKt hz) θ) ?_ 2)
      linarith [hBj j, le_abs_self (P.b j)]
  -- the compact set
  set box : Set (ℝ × (Fin n → E2) × PathVar n) :=
    closure waveR ×ˢ (Metric.closedBall 0 Θ ×ˢ pathBox n (A.K' p) P.M) with hbox
  have hboxc : IsCompact box :=
    hRc.prod ((isCompact_closedBall _ _).prod (isCompact_pathBox n hKc P.M))
  have hboxK : ∀ q ∈ box, ∀ j, q.2.2.1 j ∈ A.K' p := fun q hq j ↦ hq.2.2.1 j (mem_univ j)
  have hz : ∀ j, Continuous fun q : ℝ × (Fin n → E2) × PathVar n ↦ q.2.2.1 j := fun j ↦ by fun_prop
  have hS : ∀ j, ContinuousOn (fun q : ℝ × (Fin n → E2) × PathVar n ↦
      (extChartAt (𝓡 2) p).symm (q.2.2.1 j)) box := fun j ↦
    (continuousOn_extChartAt_symm p).comp (hz j).continuousOn fun q hq ↦ hKt (hboxK q hq j)
  have hd : ∀ j, ContinuousOn (fun q : ℝ × (Fin n → E2) × PathVar n ↦
      inCharts₂ p p (gdist β₀) (q.2.2.1 j, q.2.2.1 (P.pr j))) box := fun j ↦
    (continuous_gdist β₀).comp_continuousOn (f := fun q : ℝ × (Fin n → E2) × PathVar n ↦
      ((extChartAt (𝓡 2) p).symm (q.2.2.1 j), (extChartAt (𝓡 2) p).symm (q.2.2.1 (P.pr j))))
      ((hS j).prodMk (hS (P.pr j)))
  have hcov : ∀ j, ContinuousOn (fun q : ℝ × (Fin n → E2) × PathVar n ↦
      covNorm β₀ p (q.2.2.1 j) (q.2.1 j)) box := fun j ↦
    (continuousOn_covNorm β₀ p).comp (f := fun q : ℝ × (Fin n → E2) × PathVar n ↦
      ((q.2.2.1 j, q.2.1 j) : E2 × E2)) (by fun_prop) fun q hq ↦ ⟨hKt (hboxK q hq j), mem_univ _⟩
  set Ψ : ℝ × (Fin n → E2) × PathVar n → (Fin n → ℝ) × ℝ × ((Fin n → S) × (Fin n → ℝ)) ×
      (Fin n → ℝ) × (Fin n → E2) := fun q ↦
    (fun j ↦ inCharts₂ p p (gdist β₀) (q.2.2.1 j, q.2.2.1 (P.pr j)),
      2 * q.1 * ∑ j, ‖q.2.2.2.2 j‖ ^ 2,
      ((fun j ↦ (extChartAt (𝓡 2) p).symm (q.2.2.1 j)), fun j ↦ ‖q.2.2.2.2 j‖ ^ 2),
      (fun j ↦ covNorm β₀ p (q.2.2.1 j) (q.2.1 j)), q.2.1) with hΨ
  have hc1 : Continuous fun q : ℝ × (Fin n → E2) × PathVar n ↦
      2 * q.1 * ∑ j, ‖q.2.2.2.2 j‖ ^ 2 := by fun_prop
  have hc2 : Continuous fun q : ℝ × (Fin n → E2) × PathVar n ↦ fun j ↦ ‖q.2.2.2.2 j‖ ^ 2 := by
    fun_prop
  have hc3 : Continuous fun q : ℝ × (Fin n → E2) × PathVar n ↦ q.2.1 := by fun_prop
  have hΨc : ContinuousOn Ψ box :=
    (continuousOn_pi.2 hd).prodMk (hc1.continuousOn.prodMk
      (((continuousOn_pi.2 hS).prodMk hc2.continuousOn).prodMk
        ((continuousOn_pi.2 hcov).prodMk hc3.continuousOn)))
  set Tg : Set ((Fin n → ℝ) × ℝ × ((Fin n → S) × (Fin n → ℝ)) × (Fin n → ℝ) × (Fin n → E2)) :=
    {a | (∀ j, a.1 j ≤ r₂) ∧ a.2.1 ∈ Icc (P.T / 2) (2 * P.T) ∧ a.2.2.1 ∈ P.W ∧
      (∀ j ∈ P.J, a.2.2.2.1 j ≤ P.b j + s) ∧ ∀ j ∉ P.J, a.2.2.2.2 j = 0} with hTg
  have hTgc : IsClosed Tg := by
    have c1 : ∀ j, Continuous fun a : (Fin n → ℝ) × ℝ × ((Fin n → S) × (Fin n → ℝ)) ×
        (Fin n → ℝ) × (Fin n → E2) ↦ a.1 j := fun j ↦ (continuous_apply j).comp continuous_fst
    have c2 : ∀ j, Continuous fun a : (Fin n → ℝ) × ℝ × ((Fin n → S) × (Fin n → ℝ)) ×
        (Fin n → ℝ) × (Fin n → E2) ↦ a.2.2.2.1 j := fun j ↦ (continuous_apply j).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have c3 : ∀ j, Continuous fun a : (Fin n → ℝ) × ℝ × ((Fin n → S) × (Fin n → ℝ)) ×
        (Fin n → ℝ) × (Fin n → E2) ↦ a.2.2.2.2 j := fun j ↦ (continuous_apply j).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_)))
    · simp only [ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_le (c1 j) continuous_const
    · exact isClosed_Icc.preimage (continuous_fst.comp continuous_snd)
    · exact P.isClosed_W.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))
    · simp only [ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_iInter fun (_ : j ∈ P.J) ↦ isClosed_le (c2 j) continuous_const
    · simp only [ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_iInter fun (_ : j ∉ P.J) ↦ isClosed_eq (c3 j) continuous_const
  set 𝒞 := box ∩ Ψ ⁻¹' Tg with h𝒞
  have h𝒞c : IsCompact 𝒞 := by
    refine hboxc.of_isClosed_subset ?_ inter_subset_left
    exact hΨc.preimage_isClosed_of_isClosed hboxc.isClosed hTgc
  -- the smoothness of the normal coordinates
  have hsm : ∀ q ∈ 𝒞, ∀ j, ContDiffAt ℝ ∞ (normalCoordChart β₀ p)
      (q.2.2.1 j, q.2.2.1 (P.pr j)) := fun q hq j ↦
    contDiffAt_normalCoordChart β₀ p (hKt (hboxK q hq.1 j)) (hKt (hboxK q hq.1 (P.pr j)))
      ((hq.2.1 j).trans_lt (hr₂.trans hinj))
  have hτ : ContinuousOn (tupleOf β₀ p P.pr) 𝒞 := by
    refine ContinuousOn.prodMk (continuousOn_pi.2 fun j ↦ ?_)
      (ContinuousOn.prodMk (continuousOn_pi.2 fun j ↦ ?_) continuousOn_id)
    · intro q hq
      exact (ContinuousAt.comp (g := normalCoordChart β₀ p)
        (f := fun q : ℝ × (Fin n → E2) × PathVar n ↦ (q.2.2.1 j, q.2.2.1 (P.pr j)))
        (hsm q hq j).continuousAt (by fun_prop)).continuousWithinAt
    · intro q hq
      exact (ContinuousAt.comp (g := fderiv ℝ (normalCoordChart β₀ p))
        (f := fun q : ℝ × (Fin n → E2) × PathVar n ↦ (q.2.2.1 j, q.2.2.1 (P.pr j)))
        ((hsm q hq j).continuousAt_fderiv (by simp)) (by fun_prop)).continuousWithinAt
  refine ⟨𝒞, h𝒞c, fun q ↦ ⟨fun hq ↦ ⟨hq.1.1, ⟨hboxK q hq.1, hq.2.1, ?_, ?_⟩, hq.2.2.1, hq.2.2.2.1,
    hq.2.2.2.2.1, hq.2.2.2.2.2⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨h1, mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ ?_),
      pathDom_subset_pathBox _ _ _ _ _ P.M_pos.le h2⟩, h2.2.1, h3, h4, h5, h6⟩⟩, hτ,
    fun j ↦ (hcov j).mono inter_subset_left, (continuousOn_pi.2 hS).mono inter_subset_left⟩
  · exact (pi_norm_le_iff_of_nonneg P.M_pos.le).1 (mem_closedBall_zero_iff.1 hq.1.2.2.2.1)
  · exact (pi_norm_le_iff_of_nonneg P.M_pos.le).1 (mem_closedBall_zero_iff.1 hq.1.2.2.2.2)
  · by_cases hj : j ∈ P.J
    · exact hΘj (q.2.2.1 j) (q.2.1 j) j (h2.1 j) (h5 j hj)
    · rw [h6 j hj, norm_zero]; exact Real.sqrt_nonneg _

/-- The bound for the metric `β₀`: the sum of the squares of the derivatives and the excess of the
momenta are bounded below together. -/
theorem exists_bound_at (h0 : P.IsNonstatAt) {p : S} (hp : p ∈ A.t) {r₂ : ℝ} (hr₂ : r₂ < A.r₀) :
    ∃ μ > (0 : ℝ), ∃ C : ℝ, ∀ r ∈ closure waveR, ∀ (θ : Fin n → E2) (y : PathVar n),
      y ∈ pathDom β₀ p P.pr (A.K' p) r₂ P.M →
      2 * r * ∑ j, ‖y.2.2 j‖ ^ 2 ∈ Icc (P.T / 2) (2 * P.T) →
      ((fun j ↦ (extChartAt (𝓡 2) p).symm (y.1 j)), fun j ↦ ‖y.2.2 j‖ ^ 2) ∈ P.W →
      (∀ j ∈ P.J, covNorm β₀ p (y.1 j) (θ j) ≤ P.b j + 1) → (∀ j ∉ P.J, θ j = 0) →
      ‖tupleOf β₀ p P.pr (r, θ, y)‖ ≤ C ∧
      μ ≤ gradTuple P.pr P.J (tupleOf β₀ p P.pr (r, θ, y)) +
        ∑ j ∈ P.J, max (covNorm β₀ p (y.1 j) (θ j) - P.b j) 0 := by
  have hβ₀ : β₀ ∈ A.𝒰 := mem_of_mem_nhds A.nhds
  have hKt := K'_subset_target (A := A) hp
  obtain ⟨𝒞, h𝒞c, h𝒞, hτ, hcov, -⟩ := P.exists_compact_configs hp hr₂ zero_le_one
  obtain ⟨C, hC⟩ := h𝒞c.exists_bound_of_continuousOn hτ
  have hm : ContinuousOn (fun q : ℝ × (Fin n → E2) × PathVar n ↦
      ∑ j ∈ P.J, max (covNorm β₀ p (q.2.2.1 j) (q.2.1 j) - P.b j) 0) 𝒞 :=
    continuousOn_finsetSum _ fun j _ ↦
      ContinuousOn.sup ((hcov j).sub continuousOn_const) continuousOn_const
  obtain ⟨μ, hμ, hμ'⟩ := h𝒞c.exists_forall_le'
    (((continuous_gradTuple P.pr P.J).comp_continuousOn hτ).add hm) (a := 0) fun q hq ↦ by
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := (h𝒞 q).1 hq
      have h1 : 0 ≤ gradTuple P.pr P.J (tupleOf β₀ p P.pr q) :=
        Finset.sum_nonneg fun b _ ↦ mul_nonneg (pathWeight_nonneg _ _) (sq_nonneg _)
      have h2 : ∀ j ∈ P.J, 0 ≤ max (covNorm β₀ p (q.2.2.1 j) (q.2.1 j) - P.b j) 0 := fun _ _ ↦
        le_max_right _ _
      refine lt_of_le_of_ne (add_nonneg h1 (Finset.sum_nonneg h2)) fun h3 ↦ ?_
      have h4 := (add_eq_zero_iff_of_nonneg h1 (Finset.sum_nonneg h2)).1 h3.symm
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h4.2
      refine h0 p hp q.1 g1 q.2.1 q.2.2 g2.1 (fun j ↦ (g2.2.1 j).trans_lt hr₂)
        g3 g4 (fun j hj ↦ ?_) ?_
      · have := h5 j hj
        have h6 := le_max_left (covNorm β₀ p (q.2.2.1 j) (q.2.1 j) - P.b j) 0
        linarith
      · rw [gradSq_eq_gradTuple β₀ p P.pr P.J q.1 q.2.1 fun j ↦
          (contDiffAt_normalCoordChart β₀ p (hKt (g2.1 j)) (hKt (g2.1 (P.pr j)))
            ((g2.2.1 j).trans_lt (hr₂.trans (A.lt_injRad hβ₀)))).differentiableAt (by simp)]
        exact h4.1
  refine ⟨μ, hμ, C, fun r hr θ y hy h1 h2 h3 h4 ↦ ?_⟩
  have hq := (h𝒞 (r, θ, y)).2 ⟨hr, hy, h1, h2, h3, h4⟩
  exact ⟨hC _ hq, hμ' _ hq⟩

/-- The absence of stationary points on a set of metrics passes to subsets. -/
theorem IsNonstat.mono {P : PathData A n} {𝒱 𝒱' : Set (Metric S)} (h : P.IsNonstat 𝒱)
    (h𝒱 : 𝒱' ⊆ 𝒱) : P.IsNonstat 𝒱' := by
  obtain ⟨c, hc, H⟩ := h
  exact ⟨c, hc, fun β hβ ↦ H β (h𝒱 hβ)⟩

/-- **No stationary points on a `C²` neighborhood**, also for slightly longer momenta. -/
theorem exists_isNonstat (h0 : P.IsNonstatAt) :
    ∃ s > (0 : ℝ), ∃ 𝒱 ∈ 𝓝 β₀, 𝒱 ⊆ A.𝒰 ∧ (P.addB s).IsNonstat 𝒱 := by
  classical
  set r₂ := (P.r₁ + A.r₀) / 2 with hr₂
  have hr₁ := P.r₁_lt
  have hr₁0 := P.r₁_pos
  have h1 : r₂ < A.r₀ := by rw [hr₂]; linarith
  have h2 : P.r₁ < r₂ := by rw [hr₂]; linarith
  have hr₂0 : 0 < r₂ := hr₁0.trans h2
  choose! μ' hμ' C' hC' using fun p (hp : p ∈ A.t) ↦ P.exists_bound_at h0 hp h1
  obtain ⟨μ, hμ, hμle⟩ := exists_pos_le_of_finset A.t hμ'
  -- the uniform continuity
  have hδ : ∀ p ∈ A.t, ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ τ τ' : PathTuple n, ‖τ‖ ≤ C' p → ‖τ' - τ‖ ≤ δ →
      |gradTuple P.pr P.J τ' - gradTuple P.pr P.J τ| ≤ μ / 3 := fun p _ ↦ by
    have : ProperSpace (PathTuple n) := FiniteDimensional.proper ℝ _
    have huc := (isCompact_closedBall (0 : PathTuple n) (C' p + 1)).uniformContinuousOn_of_continuous
      (continuous_gradTuple P.pr P.J).continuousOn
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1 huc (μ / 3) (by positivity)
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun τ τ' hτ hττ ↦ ?_⟩
    have h3 := h τ' (by
      rw [mem_closedBall_zero_iff]
      have := norm_add_le (τ' - τ) τ
      rw [sub_add_cancel] at this
      linarith [min_le_right δ 1]) τ (by rw [mem_closedBall_zero_iff]; linarith)
      (by rw [dist_eq_norm]; exact hττ.trans (min_le_left _ _))
    rwa [Real.dist_eq] at h3
  choose! δ' hδ'0 hδ'1 hδ' using hδ
  -- the choice of the excess of the momenta
  obtain ⟨s, hs0, hs⟩ : ∃ s > (0 : ℝ), ∀ j, (1 + s) * (P.b j + s) ≤ P.b j + min 1 (μ / (3 * n)) := by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hη : 0 < min 1 (μ / (3 * n)) := lt_min one_pos (by positivity)
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, (1 + s) * (P.b j + s) < P.b j + min 1 (μ / (3 * n)) := by
      refine eventually_all.2 fun j ↦ ?_
      have h4 : Tendsto (fun s : ℝ ↦ (1 + s) * (P.b j + s)) (𝓝[>] 0) (𝓝 ((1 + 0) * (P.b j + 0))) :=
        ((by fun_prop : Continuous fun s : ℝ ↦ (1 + s) * (P.b j + s)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      exact h4.eventually_lt_const (by simpa using hη)
    obtain ⟨s, h5, h6⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨s, h6, fun j ↦ (h5 j).le⟩
  have hnc : ∀ᶠ β in 𝓝 β₀, ∀ p ∈ A.t, ∀ q : E2 × E2, q.swap ∈ logDom β p (A.U p) A.r₀ →
      q.swap ∈ logDom β₀ p (A.U p) A.r₀ →
      ‖normalCoordChart β p q - normalCoordChart β₀ p q‖ ≤ δ' p ∧
      ‖fderiv ℝ (normalCoordChart β p) q - fderiv ℝ (normalCoordChart β₀ p) q‖ ≤ δ' p :=
    (Filter.eventually_all_finset A.t).2 fun p hp ↦
      (A.chart p hp).eventually_normalCoord_close (hδ'0 p hp)
  have hcn : ∀ᶠ β in 𝓝 β₀, ∀ p ∈ A.t, ∀ z ∈ A.K' p, ∀ θ,
      covNorm β₀ p z θ ≤ (1 + s) * covNorm β p z θ :=
    (Filter.eventually_all_finset A.t).2 fun p hp ↦
      eventually_covNorm_le β₀ p (A.isCompact_K' p hp) (K'_subset_target (A := A) hp) (by linarith)
  have hgd := eventually_gdist_le_C2 (l := 𝓝 β₀) (g := id) tendsto_id
    (c := r₂ / P.r₁) ((one_lt_div hr₁0).2 h2)
  have hA : ∀ᶠ β in 𝓝 β₀, β ∈ A.𝒰 := A.nhds
  refine ⟨s, hs0, _, hA.and (hnc.and (hcn.and hgd)),
    fun β hβ ↦ hβ.1, μ / 3, by positivity, ?_⟩
  rintro β ⟨hβ𝒰, hβ1, hβ2, hβ3⟩ p hp r hr θ y hy hT hW hθ
  change y ∈ pathDom β p P.pr (A.K' p) P.r₁ P.M at hy
  have hKt := K'_subset_target (A := A) hp
  set θ' : Fin n → E2 := fun j ↦ if j ∈ P.J then θ j else 0 with hθ'
  have hθJ : ∀ j ∈ P.J, θ' j = θ j := fun j hj ↦ by simp [hθ', hj]
  have hph : chartPhase β p P.pr P.J r θ = chartPhase β p P.pr P.J r θ' := by
    funext y
    simp only [chartPhase]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hθJ j hj]
  have hd₀ : ∀ j, inCharts₂ p p (gdist β₀) (y.1 j, y.1 (P.pr j)) ≤ r₂ := fun j ↦ by
    refine (hβ3 _ _).2.trans ((mul_le_mul_of_nonneg_left (hy.2.1 j) (by positivity)).trans ?_)
    rw [div_mul_cancel₀ _ hr₁0.ne']
  have hy₀ : y ∈ pathDom β₀ p P.pr (A.K' p) r₂ P.M := ⟨hy.1, hd₀, hy.2.2.1, hy.2.2.2⟩
  have hcov : ∀ j ∈ P.J, covNorm β₀ p (y.1 j) (θ' j) ≤ P.b j + min 1 (μ / (3 * n)) := fun j hj ↦ by
    rw [hθJ j hj]
    refine (hβ2 p hp _ (hy.1 j) _).trans (le_trans ?_ (hs j))
    exact mul_le_mul_of_nonneg_left (hθ j hj) (by linarith)
  obtain ⟨h3, h4⟩ := hC' p hp r (subset_closure hr) θ' y hy₀ hT hW
    (fun j hj ↦ (hcov j hj).trans (by linarith [min_le_left 1 (μ / (3 * n))]))
    (fun j hj ↦ by simp [hθ', hj])
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h5 : ∑ j ∈ P.J, max (covNorm β₀ p (y.1 j) (θ' j) - P.b j) 0 ≤ μ / 3 := by
    calc _ ≤ ∑ _j ∈ P.J, μ / (3 * n) := Finset.sum_le_sum fun j hj ↦
          max_le (by linarith [hcov j hj, min_le_right 1 (μ / (3 * n))]) (by positivity)
      _ = P.J.card * (μ / (3 * n)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * (μ / (3 * n)) := by
          gcongr
          exact_mod_cast (Finset.card_le_univ P.J).trans (by simp)
      _ = μ / 3 := by field_simp
  have hinj := A.lt_injRad hβ𝒰
  have hdom : ∀ j, ∀ β' : Metric S, inCharts₂ p p (gdist β') (y.1 j, y.1 (P.pr j)) < A.r₀ →
      (y.1 j, y.1 (P.pr j)).swap ∈ logDom β' p (A.U p) A.r₀ := fun j β' h ↦
    ⟨A.K'_subset p hp (hy.1 _), hKt (hy.1 j), by
      rw [distC, gdist_comm]; exact h⟩
  have hclose := fun j ↦ hβ1 p hp (y.1 j, y.1 (P.pr j))
    (hdom j β ((hy.2.1 j).trans_lt hr₁)) (hdom j β₀ ((hd₀ j).trans_lt h1))
  have h6 : ‖tupleOf β p P.pr (r, θ', y) - tupleOf β₀ p P.pr (r, θ', y)‖ ≤ δ' p := by
    have h0' := (hδ'0 p hp).le
    refine max_le ((pi_norm_le_iff_of_nonneg h0').2 fun j ↦ (hclose j).1)
      (max_le ((pi_norm_le_iff_of_nonneg h0').2 fun j ↦ (hclose j).2) ?_)
    change ‖((r, θ', y) : ℝ × (Fin n → E2) × PathVar n) - (r, θ', y)‖ ≤ δ' p
    rw [sub_self, norm_zero]
    exact h0'
  have h7 := hδ' p hp _ _ h3 h6
  change μ / 3 ≤ gradSq pathDir (fun b _ ↦ pathWeight P.J b) (chartPhase β p P.pr P.J r θ) y
  rw [hph, gradSq_eq_gradTuple β p P.pr P.J r θ' fun j ↦
    (contDiffAt_normalCoordChart β p (hKt (hy.1 j)) (hKt (hy.1 (P.pr j)))
      ((hy.2.1 j).trans_lt (hr₁.trans hinj))).differentiableAt (by simp)]
  have h8 := hμle p hp
  have h9 := (abs_le.1 h7).1
  linarith

end PathData

end HearSurface
