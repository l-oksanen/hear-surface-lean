module

public import Solution.HearSurface.Kernels.TransportGlobal

/-!
# Normal coordinates in a fixed chart

This module proves the bounds of the normal coordinates `Z(x, y)` and of the matrix `A(x, y)` with
`Z = A(x, y)(x - y)`, uniformly over a family of metrics with the bounds (16).

* `frameMap A`: the positive square root of a positive form `A`, as a smooth function of `A`.
* `normalCoordChart_eq`: `Z = frameMap (G(y)) (log)`, with the logarithm of the chart.
* `LogChart.exists_near`: near points in the coordinates are near points for all the metrics.
* `HasBounds16.exists_coordinates`: the bounds.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance instNACGDualCO : NormedAddCommGroup (E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSDualCO : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNACGBilinCO : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinCO : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The space of the linear maps of `ℝ²` is complete. -/
local instance instCompleteEndCO : CompleteSpace (E2 →L[ℝ] E2) := FiniteDimensional.completeSpace ℝ _

/-! ### The square root of a form -/

/-- The standard basis vectors of `ℝ²`. -/
local notation "e₀" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2)
local notation "e₁" => (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2)

/-- The linear map with the matrix of the form `A` in the standard basis. -/
def formMap (A : E2 →L[ℝ] E2 →L[ℝ] ℝ) : E2 →L[ℝ] E2 :=
  ∑ k : Fin 2, ∑ l : Fin 2, A (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) •
    (EuclideanSpace.proj l : E2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single k (1 : ℝ) : E2)

/-- The positive square root of a positive form, as a linear map. -/
def frameMap (A : E2 →L[ℝ] E2 →L[ℝ] ℝ) : E2 →L[ℝ] E2 :=
  (√(A e₀ e₀ + A e₁ e₁ + 2 * √(detBil A)))⁻¹ • (formMap A + √(detBil A) • .id ℝ E2)

/-- The set of the forms with positive determinant and positive trace. -/
def frameDom : Set (E2 →L[ℝ] E2 →L[ℝ] ℝ) := {A | 0 < detBil A ∧ 0 < A e₀ e₀ + A e₁ e₁}

theorem contDiff_entry (v w : E2) : ContDiff ℝ ∞ fun A : E2 →L[ℝ] E2 →L[ℝ] ℝ ↦ A v w :=
  (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const

theorem isOpen_frameDom : IsOpen frameDom :=
  (isOpen_lt continuous_const contDiff_detBil.continuous).inter (isOpen_lt continuous_const
    ((contDiff_entry e₀ e₀).add (contDiff_entry e₁ e₁)).continuous)

theorem contDiffOn_frameMap : ContDiffOn ℝ ∞ frameMap frameDom := fun A hA ↦ by
  have h1 : ContDiffAt ℝ ∞ (fun A ↦ √(detBil A)) A := contDiff_detBil.contDiffAt.sqrt hA.1.ne'
  have h2 : 0 < A e₀ e₀ + A e₁ e₁ + 2 * √(detBil A) :=
    add_pos_of_pos_of_nonneg hA.2 (by positivity)
  have h3 : ContDiff ℝ ∞ formMap := ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦
    (contDiff_entry _ _).smul contDiff_const
  exact ((((((contDiff_entry e₀ e₀).add (contDiff_entry e₁ e₁)).contDiffAt.add
    (contDiffAt_const.mul h1)).sqrt h2.ne').inv (Real.sqrt_pos.2 h2).ne').smul
      (h3.contDiffAt.add (h1.smul contDiffAt_const))).contDiffWithinAt

theorem formMap_apply_zero (A : E2 →L[ℝ] E2 →L[ℝ] ℝ) (v : E2) :
    formMap A v 0 = A e₀ e₀ * v 0 + A e₀ e₁ * v 1 := by
  simp [formMap, Fin.sum_univ_two]

theorem formMap_apply_one (A : E2 →L[ℝ] E2 →L[ℝ] ℝ) (v : E2) :
    formMap A v 1 = A e₁ e₀ * v 0 + A e₁ e₁ * v 1 := by
  simp [formMap, Fin.sum_univ_two]

/-- **The square root is an isometry** from the form to the Euclidean norm. -/
theorem norm_frameMap_sq {A : E2 →L[ℝ] E2 →L[ℝ] ℝ} (hs : ∀ v w, A v w = A w v)
    (hA : A ∈ frameDom) (v : E2) : ‖frameMap A v‖ ^ 2 = A v v := by
  have hv : v = v 0 • e₀ + v 1 • e₁ := by
    ext i; fin_cases i <;> simp
  have h1 : A v v = A e₀ e₀ * v 0 ^ 2 + 2 * A e₀ e₁ * (v 0 * v 1) + A e₁ e₁ * v 1 ^ 2 := by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hs e₁ e₀]; ring
  have hT : 0 < A e₀ e₀ + A e₁ e₁ + 2 * √(detBil A) :=
    add_pos_of_pos_of_nonneg hA.2 (by positivity)
  have hD : √(detBil A) ^ 2 = A e₀ e₀ * A e₁ e₁ - A e₀ e₁ * A e₀ e₁ := by
    rw [Real.sq_sqrt hA.1.le, detBil_eq, hs e₁ e₀]
  set D := √(detBil A)
  have h2 : frameMap A v = (√(A e₀ e₀ + A e₁ e₁ + 2 * D))⁻¹ • (formMap A v + D • v) := rfl
  rw [h2, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hT.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, formMap_apply_zero, formMap_apply_one,
    Real.norm_eq_abs, sq_abs]
  rw [inv_mul_eq_iff_eq_mul₀ hT.ne', h1, hs e₁ e₀]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * hD

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X] {ι : Type}

theorem chartG_symm (g : Metric X) (x₀ : X) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (v w : E2) : chartG g x₀ z v w = chartG g x₀ z w v := by
  rw [← inner_vecC hz, ← inner_vecC hz, real_inner_comm]

theorem mem_frameDom_of_mem_ellSet {c R : ℝ} (hc : 0 < c) {A : E2 →L[ℝ] E2 →L[ℝ] ℝ}
    (hA : A ∈ ellSet c R) : A ∈ frameDom := by
  refine ⟨detBil_pos_of_mem_ellSet hc hA, ?_⟩
  have h0 := hA.2 e₀
  have h1 := hA.2 e₁
  have n0 : ‖e₀‖ = 1 := by simp
  have n1 : ‖e₁‖ = 1 := by simp
  rw [n0, one_pow, mul_one] at h0
  rw [n1, one_pow, mul_one] at h1
  linarith

theorem mul_norm_le_frameMap {A : E2 →L[ℝ] E2 →L[ℝ] ℝ} (hs : ∀ v w, A v w = A w v) {c R : ℝ}
    (hc : 0 < c) (hA : A ∈ ellSet c R) (v : E2) : √c * ‖v‖ ≤ ‖frameMap A v‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_frameMap_sq hs (mem_frameDom_of_mem_ellSet hc hA), mul_pow, Real.sq_sqrt hc.le]
  exact hA.2 v

/-- **The normal coordinates** in terms of the logarithm of the chart. -/
theorem normalCoordChart_eq (g : Metric X) (x₀ : X) (q : E2 × E2) :
    normalCoordChart g x₀ q = frameMap (chartG g x₀ q.2) (logC g x₀ (q.2, q.1)) := by
  have h1 : ∀ v : E2, Matrix.toEuclideanLin (sqrtPD2 (metricMatrix g x₀ q.2)) v =
      frameMap (chartG g x₀ q.2) v := fun v ↦ by
    have hdet : (metricMatrix g x₀ q.2).det = detBil (chartG g x₀ q.2) := rfl
    have htr : (metricMatrix g x₀ q.2).trace =
        chartG g x₀ q.2 e₀ e₀ + chartG g x₀ q.2 e₁ e₁ := by
      rw [Matrix.trace_fin_two]; rfl
    unfold sqrtPD2 frameMap
    rw [hdet, htr, map_smul, map_add, map_smul]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_apply, add_apply]
    congr 2
    · ext k
      fin_cases k
      · simp only [Fin.zero_eta, formMap_apply_zero]
        simp [Matrix.mulVec, dotProduct, metricMatrix, metricCoeff, Fin.sum_univ_two]
      · simp only [Fin.mk_one, formMap_apply_one]
        simp [Matrix.mulVec, dotProduct, metricMatrix, metricCoeff, Fin.sum_univ_two]
    · congr 1
      simp
  unfold normalCoordChart logC
  rw [h1, ptC_eq, ptC_eq]

/-! ### Near points -/

theorem expC_zero (g : Metric X) (x₀ : X) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    expC g x₀ (z, 0) = z := by
  have h := geoC_eq_expC g x₀ (q := (z, (0 : E2))) hz 0
  rw [geoC_zero g x₀ (q := (z, (0 : E2))) hz, zero_smul] at h
  exact h.symm

/-- **Quantitative surjectivity** of a map whose differential is within `1 / 2` of the identity. -/
theorem exists_preimage_of_near_id {F : E2 → E2} {ρ : ℝ}
    (hd : ∀ v ∈ Metric.ball (0 : E2) ρ, ∃ F' : E2 →L[ℝ] E2, HasFDerivAt F F' v ∧
      ‖F' - .id ℝ E2‖ ≤ 1 / 2) {ε : ℝ} (hε : 0 ≤ ε) (hερ : ε < ρ) {y : E2}
    (hy : ‖y - F 0‖ ≤ ε / 2) : ∃ v, ‖v‖ ≤ ε ∧ F v = y := by
  choose! F' hF' hF'n using hd
  have h1 : ApproximatesLinearOn F ((ContinuousLinearEquiv.refl ℝ E2 : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)
      (Metric.ball (0 : E2) ρ) (1 / 2) := fun v hv w hw ↦ by
    have := (convex_ball (0 : E2) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := .id ℝ E2) (fun v hv ↦ (hF' v hv).hasFDerivWithinAt) hF'n hw hv
    simpa using this
  have h2 := h1.surjOn_closedBall_of_nonlinearRightInverse
    (ContinuousLinearEquiv.refl ℝ E2).toNonlinearRightInverse (b := 0) hε
    (Metric.closedBall_subset_ball hερ)
  have hn : ((ContinuousLinearEquiv.refl ℝ E2).toNonlinearRightInverse.nnNorm : ℝ) = 1 := by
    show ‖(ContinuousLinearMap.id ℝ E2)‖ = 1
    exact ContinuousLinearMap.norm_id
  obtain ⟨v, hv, hv'⟩ := h2 (show y ∈ _ from mem_closedBall_iff_norm.2 (hy.trans (by
    rw [hn]; norm_num; linarith)))
  exact ⟨v, mem_closedBall_zero_iff.1 hv, hv'⟩

variable {β : ι → Metric X} {x₀ : X} {K₁ U : Set E2} {ρ r₀ : ℝ} {lam : ι → ℝ}

/-- The pairs `(z, w)` of coordinates with `w ∈ U` and `|z - w| < r`. -/
def nearC (U : Set E2) (r : ℝ) : Set (E2 × E2) := {q | q.2 ∈ U ∧ ‖q.1 - q.2‖ < r}

theorem isOpen_nearC (hU : IsOpen U) (r : ℝ) : IsOpen (nearC U r) :=
  (hU.preimage continuous_snd).inter
    (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const)

/-- The coordinate segment from the second point. -/
theorem nearC_segment {r : ℝ} {q : E2 × E2} (hq : q ∈ nearC U r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (q.2 + t • (q.1 - q.2), q.2) ∈ nearC U r := by
  refine ⟨hq.1, ?_⟩
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hq.2

namespace LogChart

variable (L : LogChart β x₀ K₁ U ρ r₀)
include L

theorem hasFDerivAt_expC {i : ι} {z v : E2} (hz : z ∈ U) (hv : v ∈ Metric.ball (0 : E2) ρ) :
    HasFDerivAt (fun v ↦ expC (β i) x₀ (z, v)) (dexpC (β i) x₀ (z, v)) v :=
  HasFDerivAt.comp v (f := fun v ↦ (z, v)) (((contDiffAt_expC (L.target hz)
    (L.inDom hz hv)).differentiableAt (by simp)).hasFDerivAt) (hasFDerivAt_prodMk_right z v)

/-- **Near points in the coordinates are near for all metrics of the family.** -/
theorem exists_near {N : ℕ} (hF : ChartFamily lam N β x₀ K₁) :
    ∃ r > 0, ∀ i, ∀ q ∈ nearC U r, (q.2, q.1) ∈ logDom (β i) x₀ U r₀ := by
  obtain ⟨c, hc, R, hR, hell⟩ := hF.exists_ellSet
  have hr₀ := L.pos
  by_cases hρ : 0 < ρ
  swap
  · refine ⟨1, one_pos, fun i q hq ↦ (hρ ?_).elim⟩
    have := L.small i q.2 hq.1 0 (by simpa using pow_pos hr₀ 2)
    simpa using this
  set ε := min (ρ / 2) (r₀ / (√R + 1))
  have hε : 0 < ε := by positivity
  have hερ : ε < ρ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨ε / 2, by positivity, fun i q hq ↦ ?_⟩
  have hwt := L.target hq.1
  obtain ⟨v, hv, hvq⟩ := exists_preimage_of_near_id (F := fun v ↦ expC (β i) x₀ (q.2, v))
    (fun v hv ↦ ⟨_, L.hasFDerivAt_expC hq.1 hv, L.near_id i q.2 hq.1 v hv⟩) hε.le hερ (y := q.1)
    (by rw [expC_zero _ _ hwt]; exact hq.2.le)
  have hvρ : v ∈ Metric.ball (0 : E2) ρ := mem_ball_zero_iff.2 (hv.trans_lt hερ)
  have h1 : chartG (β i) x₀ q.2 v v < r₀ ^ 2 := by
    have h2 : chartG (β i) x₀ q.2 v v ≤ R * ε ^ 2 := by
      refine (le_abs_self _).trans (((chartG (β i) x₀ q.2).le_opNorm₂ v v).trans ?_)
      rw [mul_assoc, ← sq]
      have := (hell i _ (L.subset hq.1)).1
      gcongr
    have h3 : √R * ε < r₀ := by
      have h4 : ε * (√R + 1) ≤ r₀ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith
    calc _ ≤ R * ε ^ 2 := h2
      _ = (√R * ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt hR.le]
      _ < r₀ ^ 2 := pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
  have h5 := distC_expC hwt (L.inDom hq.1 hvρ (i := i))
    (h1.trans_le (pow_le_pow_left₀ hr₀.le (L.le_injRad i) 2))
  have hvq' : expC (β i) x₀ (q.2, v) = q.1 := hvq
  rw [hvq'] at h5
  refine ⟨hq.1, hvq' ▸ L.subset_target (L.expC_mem hq.1 hvρ), ?_⟩
  exact lt_of_pow_lt_pow_left₀ 2 hr₀.le (h5.trans_lt h1)

theorem logC_self {i : ι} {w : E2} (hw : w ∈ U) : logC (β i) x₀ (w, w) = 0 := by
  have hρ : 0 < ρ := by
    have := L.small i w hw 0 (by simpa using pow_pos L.pos 2)
    simpa using this
  have h := logC_expC (v := 0) (L.target hw) (L.inDom hw (Metric.mem_ball_self hρ) (i := i))
    (by simpa using pow_pos (injRad_pos (β i)) 2)
  rwa [expC_zero _ _ (L.target hw)] at h

/-! ### The normal coordinates -/

variable {r : ℝ}

theorem wMap_snd (hl : ∀ i, 1 ≤ lam i) (N : ℕ) :
    WMap lam N (fun _ ↦ nearC U r) fun _ q ↦ q.2 := by
  obtain ⟨R₁, hR₁⟩ := L.isCompact.isBounded.exists_norm_le
  exact WMap.linear hl _ (.snd ℝ E2 E2) fun k q hq ↦ hR₁ _ (L.subset hq.1)

theorem wMap_swap (hl : ∀ i, 1 ≤ lam i) (N : ℕ) :
    WMap lam N (fun _ ↦ nearC U r) fun _ q ↦ (q.2, q.1) := by
  obtain ⟨R₁, hR₁⟩ := L.isCompact.isBounded.exists_norm_le
  refine (L.wMap_snd hl N).prodMk hl (WMap.linear hl _ (.fst ℝ E2 E2) (C := R₁ + r)
    fun k q hq ↦ ?_)
  have h1 := norm_add_le q.2 (q.1 - q.2)
  rw [add_sub_cancel] at h1
  exact h1.trans (add_le_add (hR₁ _ (L.subset hq.1)) hq.2.le)

/-- **Uniform bounds of the normal coordinates.** -/
theorem wMap_normalCoord {N : ℕ} (hF : ChartFamily lam (N + 2) β x₀ K₁)
    (hr : ∀ i, ∀ q ∈ nearC U r, (q.2, q.1) ∈ logDom (β i) x₀ U r₀) :
    WMap lam (N + 1) (fun _ ↦ nearC U r) fun i ↦ normalCoordChart (β i) x₀ := by
  have hl := hF.one_le
  obtain ⟨c, hc, R, hR, hell⟩ := hF.exists_ellSet
  have hS : WMap lam (N + 1) (fun _ ↦ nearC U r)
      fun i ↦ frameMap ∘ (chartG (β i) x₀ ∘ fun q : E2 × E2 ↦ q.2) :=
    ((hF.metric.mono (Nat.le_succ _) fun _ ↦ subset_rfl).comp hl (L.wMap_snd hl _)
      fun i q hq ↦ L.subset hq.1).fixed_comp hl isOpen_frameDom contDiffOn_frameMap
      (isCompact_ellSet c R) (fun A hA ↦ mem_frameDom_of_mem_ellSet hc hA)
      fun i q hq ↦ hell i _ (L.subset hq.1)
  have hlog : WMap lam (N + 1) (fun _ ↦ nearC U r)
      fun i ↦ logC (β i) x₀ ∘ fun q : E2 × E2 ↦ (q.2, q.1) :=
    (L.wMap_logC hF).comp hl (L.wMap_swap hl _) hr
  obtain ⟨R₁, hR₁⟩ := hS.exists_bound
  obtain ⟨R₂, hR₂⟩ := hlog.exists_bound
  have h := (hS.prodMk hl hlog).fixed_comp hl (Φ := fun p : (E2 →L[ℝ] E2) × E2 ↦ p.1 p.2)
    isOpen_univ (contDiff_fst.clm_apply contDiff_snd).contDiffOn
    ((isCompact_closedBall (0 : E2 →L[ℝ] E2) R₁).prod (isCompact_closedBall (0 : E2) R₂))
    (subset_univ _) fun i q hq ↦
      ⟨mem_closedBall_zero_iff.2 (hR₁ i q hq), mem_closedBall_zero_iff.2 (hR₂ i q hq)⟩
  exact h.congr fun i q _ ↦ Eventually.of_forall fun q' ↦ normalCoordChart_eq (β i) x₀ q'

theorem normalCoord_self {i : ι} {w : E2} (hw : w ∈ U) : normalCoordChart (β i) x₀ (w, w) = 0 := by
  rw [normalCoordChart_eq, L.logC_self hw, map_zero]

/-- The norm of the normal coordinates is the distance. -/
theorem norm_normalCoord {i : ι} {q : E2 × E2} (hq : (q.2, q.1) ∈ logDom (β i) x₀ U r₀) {c R : ℝ}
    (hc : 0 < c) (hell : chartG (β i) x₀ q.2 ∈ ellSet c R) :
    ‖normalCoordChart (β i) x₀ q‖ =
      gdist (β i) ((extChartAt (𝓡 2) x₀).symm q.1) ((extChartAt (𝓡 2) x₀).symm q.2) := by
  have hwt := L.target hq.1
  have h1 := norm_frameMap_sq (chartG_symm (β i) x₀ hwt) (mem_frameDom_of_mem_ellSet hc hell)
    (logC (β i) x₀ (q.2, q.1))
  have h2 := chartG_logC (q := (q.2, q.1)) hwt (hq.2.2.trans_le (L.le_injRad i))
  rw [h2, ← normalCoordChart_eq, distC, gdist_comm] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (gdist_nonneg _ _ _) two_ne_zero).1 h1

/-- The logarithms are uniformly nondegenerate in the end point. -/
theorem exists_hasFDerivAt_logC {i : ι} {q : E2 × E2} (hq : (q.2, q.1) ∈ logDom (β i) x₀ U r₀) :
    ∃ T : E2 →L[ℝ] E2, HasFDerivAt (fun z ↦ logC (β i) x₀ (q.2, z)) T q.1 ∧
      ∀ u, ‖u‖ ≤ 3 / 2 * ‖T u‖ := by
  have hlogd : HasFDerivAt (fun z ↦ logC (β i) x₀ (q.2, z))
      (fderiv ℝ (fun z ↦ logC (β i) x₀ (q.2, z)) q.1) q.1 := by
    have h1 := contDiffAt_logC (β i) x₀ (q := (q.2, q.1)) (L.target hq.1) hq.2.1
      (hq.2.2.trans_le (L.le_injRad i))
    exact ((h1.comp q.1 (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt
      (by simp)).hasFDerivAt
  generalize fderiv ℝ (fun z ↦ logC (β i) x₀ (q.2, z)) q.1 = T at hlogd
  refine ⟨T, hlogd, fun u ↦ ?_⟩
  have h3 := (L.hasFDerivAt_expC (i := i) hq.1 (L.logC_mem hq)).comp q.1 hlogd
  have h4 : (fun z ↦ expC (β i) x₀ (q.2, logC (β i) x₀ (q.2, z))) =ᶠ[𝓝 q.1] id := by
    have : ∀ᶠ z in 𝓝 q.1, (q.2, z) ∈ logDom (β i) x₀ U r₀ :=
      (Continuous.prodMk_right q.2).continuousAt.eventually ((L.isOpen_logDom i).mem_nhds hq)
    filter_upwards [this] with z hz
    exact L.expC_logC hz
  have h8 := L.near_id i _ hq.1 _ (L.logC_mem hq)
  have h5 : (dexpC (β i) x₀ (q.2, logC (β i) x₀ (q.2, q.1))).comp T = .id ℝ E2 :=
    h3.unique ((hasFDerivAt_id q.1).congr_of_eventuallyEq h4)
  simp only at h8
  generalize dexpC (β i) x₀ (q.2, logC (β i) x₀ (q.2, q.1)) = P at h5 h8
  have h6 : P (T u) = u := DFunLike.congr_fun h5 u
  have h7 := ((P - .id ℝ E2).le_opNorm (T u)).trans
    (mul_le_mul_of_nonneg_right h8 (norm_nonneg _))
  rw [sub_apply, h6, ContinuousLinearMap.id_apply] at h7
  have := norm_le_norm_sub_add u (T u)
  linarith

/-- **The normal coordinates are uniformly nondegenerate** in the first point. -/
theorem norm_le_fderiv_normalCoord {i : ι} {q : E2 × E2}
    (hq : (q.2, q.1) ∈ logDom (β i) x₀ U r₀) {c R : ℝ}
    (hc : 0 < c) (hell : chartG (β i) x₀ q.2 ∈ ellSet c R) (u : E2) :
    ‖u‖ ≤ 3 / (2 * √c) * ‖fderiv ℝ (fun z ↦ normalCoordChart (β i) x₀ (z, q.2)) q.1 u‖ := by
  obtain ⟨T, hT, hTu⟩ := L.exists_hasFDerivAt_logC hq
  have hsym := chartG_symm (β i) x₀ (L.target hq.1)
  simp only at hsym
  have h2 : (fun z ↦ normalCoordChart (β i) x₀ (z, q.2)) =
      fun z ↦ frameMap (chartG (β i) x₀ q.2) (logC (β i) x₀ (q.2, z)) :=
    funext fun z ↦ normalCoordChart_eq (β i) x₀ (z, q.2)
  rw [h2]
  generalize chartG (β i) x₀ q.2 = A at hell hsym
  have h9 := mul_norm_le_frameMap hsym hc hell (T u)
  have h3 : HasFDerivAt (fun z ↦ frameMap A (logC (β i) x₀ (q.2, z))) ((frameMap A).comp T) q.1 :=
    (frameMap A).hasFDerivAt.comp q.1 hT
  rw [h3.fderiv, ContinuousLinearMap.comp_apply]
  have hsc := Real.sqrt_pos.2 hc
  calc ‖u‖ ≤ 3 / 2 * ‖T u‖ := hTu u
    _ = 3 / (2 * √c) * (√c * ‖T u‖) := by field_simp
    _ ≤ _ := by gcongr

/-! ### The matrix of the normal coordinates -/

omit L in
/-- The first differential of the normal coordinates at the point `w + t (z - w)`. -/
theorem fderiv_slice_normalCoord {N : ℕ} (hZ : WMap lam N (fun _ ↦ nearC U r)
      fun i ↦ normalCoordChart (β i) x₀) {i : ι} {q : E2 × E2} (hq : q ∈ nearC U r) :
    HasFDerivAt (fun z ↦ normalCoordChart (β i) x₀ (z, q.2))
      ((fderiv ℝ (normalCoordChart (β i) x₀) q).comp (.inl ℝ E2 E2)) q.1 :=
  HasFDerivAt.comp q.1 (f := fun z ↦ (z, q.2))
    (((hZ.1 i q hq).differentiableAt (by simp)).hasFDerivAt) (hasFDerivAt_prodMk_left q.1 q.2)

omit L in
theorem normalCoordMatrix_eq {N : ℕ} (hZ : WMap lam N (fun _ ↦ nearC U r)
      fun i ↦ normalCoordChart (β i) x₀) {i : ι} {q : E2 × E2} (hq : q ∈ nearC U r) :
    normalCoordMatrix (β i) x₀ q = ∫ t in (0 : ℝ)..1,
      (fderiv ℝ (normalCoordChart (β i) x₀) (q.2 + t • (q.1 - q.2), q.2)).comp (.inl ℝ E2 E2) := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact (fderiv_slice_normalCoord hZ (nearC_segment hq ht)).fderiv

/-- **Uniform bounds of the matrix `A(x, y)`.** -/
theorem wBd_normalCoordMatrix {N : ℕ} (hl : ∀ i, 1 ≤ lam i) (hU : IsOpen U)
    (hZ : WMap lam (N + 1) (fun _ ↦ nearC U r) fun i ↦ normalCoordChart (β i) x₀) :
    WBd lam N 0 (fun _ ↦ nearC U r) fun i ↦ normalCoordMatrix (β i) x₀ := by
  let e : ι × Icc (0 : ℝ) 1 → ι := Prod.fst
  have hle : ∀ p, 1 ≤ (lam ∘ e) p := fun p ↦ hl p.1
  let P : (E2 × E2 →L[ℝ] E2) →L[ℝ] (E2 →L[ℝ] E2) :=
    (ContinuousLinearMap.compL ℝ E2 (E2 × E2) E2).flip (.inl ℝ E2 E2)
  have hD := hZ.fderiv_wBd
  have hfst : WMap lam N (fun _ : ι ↦ nearC U r) fun _ (q : E2 × E2) ↦ q.1 :=
    (L.wMap_swap hl N).clm (.snd ℝ E2 E2)
  have hdiff : WMap lam N (fun _ : ι ↦ nearC U r) fun _ (q : E2 × E2) ↦ q.1 - q.2 :=
    (hfst.prodMk hl (L.wMap_snd hl N)).clm (ContinuousLinearMap.fst ℝ E2 E2 - ContinuousLinearMap.snd ℝ E2 E2)
  have hseg : WMap (lam ∘ e) N (fun _ ↦ nearC U r)
      fun p (q : E2 × E2) ↦ (q.2 + (p.2 : ℝ) • (q.1 - q.2), q.2) :=
    ((((L.wMap_snd hl N).comp_index e).prodMk hle ((hdiff.comp_index e).smul_bdd hle
      (c := fun p ↦ (p.2 : ℝ)) fun p ↦ abs_le.2 ⟨by linarith [p.2.2.1], p.2.2.2⟩)).clm
        (ContinuousLinearMap.fst ℝ E2 E2 + ContinuousLinearMap.snd ℝ E2 E2)).prodMk hle ((L.wMap_snd hl N).comp_index e)
  have hint := WBd.integral (N := N) (m := 0) (lam := lam) (fun _ ↦ isOpen_nearC hU r)
    (f := fun i t q ↦ P (fderiv ℝ (normalCoordChart (β i) x₀) (q.2 + t • (q.1 - q.2), q.2))) ?_ ?_
  · refine hint.congr fun i q hq ↦ ?_
    filter_upwards [(isOpen_nearC hU r).mem_nhds hq] with q' hq'
    exact normalCoordMatrix_eq hZ hq'
  · intro i t ht q hq
    have k1 : ContDiff ℝ ∞ fun p : (E2 × E2) × ℝ ↦
        (p.1.2 + p.2 • (p.1.1 - p.1.2), p.1.2) :=
      (contDiff_fst.snd.add (contDiff_snd.smul (contDiff_fst.fst.sub contDiff_fst.snd))).prodMk
        contDiff_fst.snd
    exact P.contDiff.contDiffAt.comp (q, t)
      ((hD.1 i _ (nearC_segment hq ht)).comp (q, t) k1.contDiffAt)
  · exact ((hD.comp_index e).comp hle hseg fun p q hq ↦ nearC_segment hq p.2.2).clm P

/-- **The formula `Z = A(x, y)(x - y)`.** -/
theorem normalCoordMatrix_apply {N : ℕ} (hZ : WMap lam N (fun _ ↦ nearC U r)
      fun i ↦ normalCoordChart (β i) x₀) {i : ι} {q : E2 × E2} (hq : q ∈ nearC U r) :
    normalCoordMatrix (β i) x₀ q (q.1 - q.2) = normalCoordChart (β i) x₀ q := by
  set γ : ℝ → E2 × E2 := fun t ↦ (q.2 + t • (q.1 - q.2), q.2)
  set D : ℝ → E2 →L[ℝ] E2 := fun t ↦
    (fderiv ℝ (normalCoordChart (β i) x₀) (γ t)).comp (.inl ℝ E2 E2)
  have hγ : ContinuousOn D (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have h1 : ContinuousAt (fderiv ℝ (normalCoordChart (β i) x₀)) (γ t) :=
      ((hZ.1 i _ (nearC_segment hq ht)).fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : Continuous γ := by fun_prop
    exact ((ContinuousLinearMap.continuous ((ContinuousLinearMap.compL ℝ E2 (E2 × E2) E2).flip
      (.inl ℝ E2 E2))).continuousAt.comp (h1.comp h2.continuousAt)).continuousWithinAt
  have h3 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ normalCoordChart (β i) x₀ (γ t))
      (D t (q.1 - q.2)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have h4 : HasDerivAt (fun t : ℝ ↦ q.2 + t • (q.1 - q.2)) (q.1 - q.2) t := by
      simpa using ((hasDerivAt_id t).smul_const (q.1 - q.2)).const_add q.2
    exact HasFDerivAt.comp_hasDerivAt t (fderiv_slice_normalCoord hZ (nearC_segment hq ht)) h4
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt h3
    ((hγ.clm_apply continuousOn_const).intervalIntegrable)
  rw [normalCoordMatrix_eq hZ hq]
  rw [ContinuousLinearMap.intervalIntegral_apply hγ.intervalIntegrable, h5]
  have h6 : γ 1 = q := by simp [γ]
  have h7 : γ 0 = (q.2, q.2) := by simp [γ]
  rw [h6, h7, L.normalCoord_self hq.1, sub_zero]

/-- **Uniform invertibility of `A(x, y)`** near the diagonal. -/
theorem exists_norm_le_normalCoordMatrix
    (hF : ChartFamily (fun _ ↦ 1) 3 β x₀ K₁)
    (hr : ∀ i, ∀ q ∈ nearC U r, (q.2, q.1) ∈ logDom (β i) x₀ U r₀) :
    ∃ r' > 0, ∃ C₀ : ℝ, ∀ i, ∀ q ∈ nearC U r, ‖q.1 - q.2‖ < r' → ∀ v,
      ‖v‖ ≤ C₀ * ‖normalCoordMatrix (β i) x₀ q v‖ := by
  obtain ⟨c, hc, R, hR, hell⟩ := hF.exists_ellSet
  have hZ : WMap (fun _ ↦ 1) 2 (fun _ ↦ nearC U r) fun i ↦ normalCoordChart (β i) x₀ :=
    L.wMap_normalCoord (N := 1) hF hr
  obtain ⟨C, hC⟩ := hZ.fderiv_wBd.fderiv_wBd.2 0 le_rfl
  have hC' : ∀ i, ∀ q ∈ nearC U r,
      ‖fderiv ℝ (fderiv ℝ (normalCoordChart (β i) x₀)) q‖ ≤ |C| := fun i q hq ↦ by
    have := hC i q hq
    rw [norm_iteratedFDeriv_zero, one_pow, mul_one] at this
    exact this.trans (le_abs_self C)
  have hsc := Real.sqrt_pos.2 hc
  set M := 3 / (2 * √c)
  have hM : 0 < M := by positivity
  refine ⟨1 / (2 * M * (|C| + 1)), by positivity, 2 * M, fun i q hq hqr v ↦ ?_⟩
  set D : E2 → E2 →L[ℝ] E2 := fun z ↦
    (fderiv ℝ (normalCoordChart (β i) x₀) (z, q.2)).comp (.inl ℝ E2 E2)
  have hinl : ‖ContinuousLinearMap.inl ℝ E2 E2‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ E2 E2
  -- the differential varies slowly
  have h1 : ∀ z, ‖z - q.2‖ < r → ‖D z - D q.2‖ ≤ |C| * ‖z - q.2‖ := fun z hz ↦ by
    have hr0 : 0 < r := (norm_nonneg _).trans_lt hz
    have hd : ∀ y ∈ Metric.ball q.2 r, HasFDerivWithinAt
        (fun y ↦ fderiv ℝ (normalCoordChart (β i) x₀) (y, q.2))
        ((fderiv ℝ (fderiv ℝ (normalCoordChart (β i) x₀)) (y, q.2)).comp (.inl ℝ E2 E2))
        (Metric.ball q.2 r) y := fun y hy ↦ by
      have hyD : (y, q.2) ∈ nearC U r := ⟨hq.1, mem_ball_iff_norm.1 hy⟩
      exact (HasFDerivAt.comp y (f := fun y ↦ (y, q.2))
        (((hZ.1 i _ hyD).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
        (hasFDerivAt_prodMk_left y q.2)).hasFDerivWithinAt
    have h2 := (convex_ball q.2 r).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
      (C := |C|) (fun y hy ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hinl).trans
          (hC' i _ ⟨hq.1, mem_ball_iff_norm.1 hy⟩)))
      (Metric.mem_ball_self hr0) (mem_ball_iff_norm.2 hz)
    refine le_trans ?_ h2
    show ‖(fderiv ℝ (normalCoordChart (β i) x₀) (z, q.2)).comp (.inl ℝ E2 E2) -
      (fderiv ℝ (normalCoordChart (β i) x₀) (q.2, q.2)).comp (.inl ℝ E2 E2)‖ ≤ _
    rw [← ContinuousLinearMap.sub_comp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hinl)
  -- the differential at the diagonal
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hq.2
  have hdiag : (q.2, q.2) ∈ nearC U r := ⟨hq.1, by simpa using hr0⟩
  have h3 := L.norm_le_fderiv_normalCoord (hr i _ hdiag) hc (hell i _ (L.subset hq.1)) v
  simp only at h3
  rw [(fderiv_slice_normalCoord hZ (q := (q.2, q.2)) hdiag).fderiv] at h3
  -- the integral
  have hcont : ContinuousOn (fun t : ℝ ↦ D (q.2 + t • (q.1 - q.2))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have k1 : ContinuousAt (fderiv ℝ (normalCoordChart (β i) x₀))
        (q.2 + t • (q.1 - q.2), q.2) :=
      ((hZ.1 i _ (nearC_segment hq ht)).fderiv_right (m := 0) (by simp)).continuousAt
    have k2 : Continuous fun t : ℝ ↦ (q.2 + t • (q.1 - q.2), q.2) := by fun_prop
    exact ((ContinuousLinearMap.continuous ((ContinuousLinearMap.compL ℝ E2 (E2 × E2) E2).flip
      (.inl ℝ E2 E2))).continuousAt.comp (k1.comp (f := fun t : ℝ ↦ (q.2 + t • (q.1 - q.2), q.2))
        k2.continuousAt)).continuousWithinAt
  have h4 : ‖normalCoordMatrix (β i) x₀ q - D q.2‖ ≤ |C| * ‖q.1 - q.2‖ := by
    have e1 : normalCoordMatrix (β i) x₀ q - D q.2 =
        ∫ t in (0 : ℝ)..1, (D (q.2 + t • (q.1 - q.2)) - D q.2) := by
      rw [intervalIntegral.integral_sub hcont.intervalIntegrable
        intervalIntegrable_const, normalCoordMatrix_eq hZ hq]
      simp [D]
    rw [e1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ D (q.2 + t • (q.1 - q.2)) - D q.2) (C := |C| * ‖q.1 - q.2‖) fun t ht ↦ ?_
    · simpa using this
    · rw [uIoc_of_le zero_le_one] at ht
      have hle : ‖t • (q.1 - q.2)‖ ≤ ‖q.1 - q.2‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      refine (h1 _ (by rw [add_sub_cancel_left]; exact hle.trans_lt hq.2)).trans ?_
      rw [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  -- the conclusion
  have h5 : ‖D q.2 v‖ ≤ ‖normalCoordMatrix (β i) x₀ q v‖ + |C| * ‖q.1 - q.2‖ * ‖v‖ := by
    have k1 := (ContinuousLinearMap.le_opNorm (normalCoordMatrix (β i) x₀ q - D q.2) v).trans
      (mul_le_mul_of_nonneg_right h4 (norm_nonneg v))
    rw [sub_apply] at k1
    have k2 := norm_le_norm_add_norm_sub (normalCoordMatrix (β i) x₀ q v) (D q.2 v)
    linarith
  have h6 : M * (|C| * ‖q.1 - q.2‖) ≤ 1 / 2 := by
    have k1 : ‖q.1 - q.2‖ * (2 * M * (|C| + 1)) ≤ 1 :=
      ((lt_div_iff₀ (by positivity)).1 hqr).le
    have := norm_nonneg (q.1 - q.2)
    nlinarith [mul_nonneg hM.le this]
  have h7 : ‖v‖ ≤ M * ‖D q.2 v‖ := h3
  have h8 : M * (|C| * ‖q.1 - q.2‖) * ‖v‖ ≤ 1 / 2 * ‖v‖ :=
    mul_le_mul_of_nonneg_right h6 (norm_nonneg v)
  have h9 := mul_le_mul_of_nonneg_left h5 hM.le
  nlinarith

end LogChart

/-- **Lemma 23, item 5** (normal coordinates in a fixed chart), for the bounds of all orders. -/
theorem HasBounds16.exists_coordinates {σ : ℝ} (hσ : 0 ≤ σ) {h : ι → ℝ}
    (hb : HasBounds16 σ ⊤ β h) (x₀ : X) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ r > 0, ∃ C₀ : ℝ,
      (∀ i, ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ < r →
        normalCoordChart (β i) x₀ (z, w) = normalCoordMatrix (β i) x₀ (z, w) (z - w) ∧
        gdist (β i) ((extChartAt (𝓡 2) x₀).symm z) ((extChartAt (𝓡 2) x₀).symm w) =
          ‖normalCoordMatrix (β i) x₀ (z, w) (z - w)‖ ∧
        ∀ v, ‖v‖ ≤ C₀ * ‖normalCoordMatrix (β i) x₀ (z, w) v‖) ∧
      (∀ a : ℕ, ∃ C : ℝ, ∀ i, ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ < r →
        ‖iteratedFDeriv ℝ (a + 1) (normalCoordChart (β i) x₀) (z, w)‖ +
          ‖iteratedFDeriv ℝ a (normalCoordMatrix (β i) x₀) (z, w)‖ ≤
            C * h i ^ (-(σ * a))) ∧
      ∀ a j : ℕ, ∃ C : ℝ, ∀ i, ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ < r →
        ‖iteratedFDeriv ℝ a (inCharts₂ x₀ x₀ (transportX (β i) j)) (z, w)‖ ≤
          C * h i ^ (-(σ * (2 * j + a))) := by
  obtain ⟨K₁, U, hKU, ρ, -, R', hR', hL⟩ := hb.exists_logChart le_top x₀ hK hKt
  have L := hL R' hR' le_rfl
  have hF : ∀ N, ChartFamily (fun i ↦ h i ^ (-σ)) N β x₀ K₁ := fun N ↦
    hb.chartFamily hσ le_top x₀ L.isCompact L.subset_target
  have hF1 := hb.chartFamily_one le_top x₀ L.isCompact L.subset_target
  have hl := (hF 0).one_le
  obtain ⟨c, hc, R, hR, hell⟩ := hF1.exists_ellSet
  obtain ⟨r, hr0, hr⟩ := L.exists_near hF1
  obtain ⟨r', hr'0, C₀, hC₀⟩ := L.exists_norm_le_normalCoordMatrix hF1 hr
  have hmem : ∀ z, ∀ w ∈ K, ‖z - w‖ < min r r' → (z, w) ∈ nearC U r := fun z w hw hzw ↦
    ⟨hKU hw, hzw.trans_le (min_le_left _ _)⟩
  have hw : ∀ (i : ι) (a : ℕ), (h i ^ (-σ)) ^ a = h i ^ (-(σ * a)) := fun i a ↦ by
    rw [← Real.rpow_mul_natCast (hb.1 i).1.le, neg_mul]
  refine ⟨min r r', by positivity, C₀, fun i z hz w hwK hzw ↦ ?_, fun a ↦ ?_, fun a j ↦ ?_⟩
  · have hq := hmem z w hwK hzw
    have h1 := L.normalCoordMatrix_apply (L.wMap_normalCoord (N := 1) hF1 hr) (i := i) hq
    refine ⟨h1.symm, ?_, hC₀ i _ hq (hzw.trans_le (min_le_right _ _))⟩
    have h2 := L.norm_normalCoord (hr i _ hq) hc (hell i _ (L.subset hq.1))
    rw [← h1] at h2
    exact h2.symm
  · have hZ := L.wMap_normalCoord (N := a) (hF _) hr
    obtain ⟨C₁, hC₁⟩ := hZ.2 (a + 1) le_rfl
    obtain ⟨C₂, hC₂⟩ := (L.wBd_normalCoordMatrix hl L.isOpen hZ).2 a le_rfl
    refine ⟨C₁ + C₂, fun i z hz w hwK hzw ↦ ?_⟩
    have hq := hmem z w hwK hzw
    have h1 := hC₁ i _ hq
    have h2 := hC₂ i _ hq
    rw [Nat.add_sub_cancel, hw] at h1
    rw [add_zero, hw] at h2
    rw [add_mul]
    exact add_le_add h1 h2
  · have hu := (L.wBd_uC j (N := a) (hF _)).comp hl (L.wMap_swap (r := r) hl a) hr
    obtain ⟨C, hC⟩ := hu.2 a le_rfl
    refine ⟨C, fun i z hz w hwK hzw ↦ ?_⟩
    have h1 := hC i _ (hmem z w hwK hzw)
    rw [hw] at h1
    have h2 : inCharts₂ x₀ x₀ (transportX (β i) j) =
        uC (β i) x₀ j ∘ fun q : E2 × E2 ↦ (q.2, q.1) := by
      funext q
      simp only [inCharts₂, transportX, uC, Function.comp_apply, ptC_eq]
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    congr 3
    push_cast; ring

end HearSurface
