module

public import Solution.HearSurface.Kernels.ExpChart

/-!
# Uniform normal balls and uniform bounds of the logarithms

* `HasBounds16.exists_le_injRad`: finitely many bounds (16) give a common lower bound of the
  injectivity radii of the family.
* `LogChart β x₀ K₁ U ρ r₀`: the data of a chart in which the exponential maps of the family are
  uniformly invertible.
* `HasBounds16.exists_logChart`: these data exist around every compact set of coordinates.
* `LogChart.wMap_logC`: the logarithms are in the class `WMap`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X] {ι : Type}

/-- The partial differential of the exponential map in the velocity. -/
def dexpC (g : Metric X) (x₀ : X) (q : E2 × E2) : E2 →L[ℝ] E2 :=
  (fderiv ℝ (expC g x₀) q).comp (.inr ℝ E2 E2)

/-- A linear map within `1 / 2` of the identity has an inverse of norm at most `2`. -/
theorem exists_inverse_of_near_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {B : E →L[ℝ] E} (hB : ‖B - .id ℝ E‖ ≤ 1 / 2) :
    ∃ B' : E →L[ℝ] E, ‖B'‖ ≤ 2 ∧ B' ∘L B = .id ℝ E ∧ B ∘L B' = .id ℝ E := by
  have h1 : ∀ v, ‖v‖ ≤ 2 * ‖B v‖ := fun v ↦ by
    have h2 : ‖(B - .id ℝ E) v‖ ≤ 1 / 2 * ‖v‖ := ContinuousLinearMap.le_of_opNorm_le _ hB v
    have h3 : v = B v - (B - .id ℝ E) v := by simp
    have h4 : ‖v‖ ≤ ‖B v‖ + ‖(B - .id ℝ E) v‖ := by
      conv_lhs => rw [h3]
      exact norm_sub_le _ _
    linarith
  have hinj : Function.Injective (B : E →ₗ[ℝ] E) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have := h1 v
    rw [show B v = 0 from hv, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  set e := (LinearEquiv.ofInjectiveEndo (B : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  have he : ∀ v, e v = B v := fun v ↦ rfl
  refine ⟨(e.symm : E →L[ℝ] E), ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w ↦ ?_
    have := h1 (e.symm w)
    rwa [← he, e.apply_symm_apply] at this
  · ext1 v
    exact e.symm_apply_apply v
  · ext1 v
    exact e.apply_symm_apply v

/-! ### Uniform normal balls -/

/-- **A normal ball from the chart.** If the exponential map in the chart is within `1 / 2` of the
identity in the velocity on the ball of radius `ρ`, and the chart metric at `z` is at least `c`,
then the ball of radius `r` with `r² ≤ c ρ²` is normal. -/
theorem ofReal_le_injectivityRadiusAt (g : Metric X) (x₀ : X) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) {ρ c r : ℝ} (hρ : 0 < ρ)
    (hdom : ∀ v ∈ Metric.ball (0 : E2) ρ, InDom g x₀ 1 (z, v))
    (hnear : ∀ v ∈ Metric.ball (0 : E2) ρ, ‖dexpC g x₀ (z, v) - .id ℝ E2‖ ≤ 1 / 2)
    (hell : ∀ v, c * ‖v‖ ^ 2 ≤ chartG g x₀ z v v) (hc : 0 < c) (hr : 0 < r)
    (hrc : r ^ 2 ≤ c * ρ ^ 2) :
    ENNReal.ofReal r ≤ injectivityRadiusAt (𝓡 2) (WithMetric g) (ptC g x₀ z) := by
  -- the components of a vector of the ball
  have hcomp : ∀ V ∈ Metric.ball (0 : TangentSpace (𝓡 2) (ptC g x₀ z)) r,
      ∃ v ∈ Metric.ball (0 : E2) ρ, vecC g x₀ (z, v) = V := fun V hV ↦ by
    refine ⟨tangentCoord g x₀ _ V, ?_, vecC_tangentCoord hz V⟩
    rw [mem_ball_zero_iff] at hV ⊢
    have h1 := hell (tangentCoord g x₀ _ V)
    rw [← norm_vecC_sq hz, vecC_tangentCoord hz V] at h1
    have h2 : ‖V‖ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hV (norm_nonneg _) two_ne_zero
    refine lt_of_pow_lt_pow_left₀ 2 hρ.le (lt_of_mul_lt_mul_left ?_ hc.le)
    linarith
  have hdF : ∀ v ∈ Metric.ball (0 : E2) ρ, ∃ F' : E2 →L[ℝ] E2,
      HasFDerivAt (fun v ↦ expC g x₀ (z, v)) F' v ∧ ‖F' - .id ℝ E2‖ ≤ 1 / 2 := fun v hv ↦
    ⟨dexpC g x₀ (z, v), HasFDerivAt.comp v (f := fun w ↦ (z, w))
      ((contDiffAt_expC hz (hdom v hv)).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_right z v), hnear v hv⟩
  refine IsNormalDomain.ofReal_le_injectivityRadiusAt
    { isOpen := Metric.isOpen_ball
      zero_mem := Metric.mem_ball_self hr
      starConvex := (convex_ball _ _).starConvex (Metric.mem_ball_self hr)
      subset_expDomain := by simp [expDomain_eq_univ_of_compactSpace]
      injOn := ?_
      isLocalDiffeomorphOn := ?_ }
  · intro V hV W hW hVW
    obtain ⟨v, hv, rfl⟩ := hcomp V hV
    obtain ⟨w, hw, rfl⟩ := hcomp W hW
    rw [riemannianExp_vecC (hdom v hv), riemannianExp_vecC (hdom w hw)] at hVW
    have h1 := congrArg (extChartAt (𝓡 2) (toW g x₀)) hVW
    rw [ptC, ptC, (extChartAt (𝓡 2) (toW g x₀)).right_inv (mem_target_toW
      (expC_mem_target (hdom v hv))), (extChartAt (𝓡 2) (toW g x₀)).right_inv (mem_target_toW
      (expC_mem_target (hdom w hw)))] at h1
    have h2 := norm_sub_le_of_near_id hdF hv hw
    simp only [h1, sub_self, norm_zero, mul_zero] at h2
    rw [sub_eq_zero.1 (norm_le_zero_iff.1 h2)]
  · rintro ⟨V, hV⟩
    obtain ⟨v, hv, rfl⟩ := hcomp V hV
    refine isLocalDiffeomorphAt_of_injective_mfderiv (s := univ) ?_ isOpen_univ (mem_univ _)
      BoundarylessManifold.isInteriorPoint (by simp) ?_ (TauCeti.finrank_tangentSpace _)
    · have := contMDiffOn_riemannianExp (I := 𝓡 2) (ptC g x₀ z)
      rwa [expDomain_eq_univ_of_compactSpace] at this
    · refine (injective_iff_map_eq_zero _).2 fun W hW ↦ ?_
      have h1 := mfderiv_riemannianExp_vecC hz (hdom v hv) (tangentCoord g x₀ (ptC g x₀ z) W)
      rw [vecC_tangentCoord hz W] at h1
      have h2 : dexpC g x₀ (z, v) (tangentCoord g x₀ (ptC g x₀ z) W) = 0 := by
        refine Eq.trans h1.symm ?_
        rw [show mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (ptC g x₀ z)) (𝓡 2)
          (riemannianExp (𝓡 2) (WithMetric g) (ptC g x₀ z)) (vecC g x₀ (z, v)) W = 0 from hW]
        unfold tangentCoord
        exact map_zero _
      obtain ⟨B', -, h3, -⟩ := exists_inverse_of_near_id (hnear v hv)
      have h4 := DFunLike.congr_fun h3 (tangentCoord g x₀ (ptC g x₀ z) W)
      rw [ContinuousLinearMap.comp_apply, h2, map_zero] at h4
      have h5 : tangentCoord g x₀ (ptC g x₀ z) W = 0 := h4.symm
      have h6 : vecC g x₀ (z, (0 : E2)) = 0 := by rw [vecC_eq_symmL hz, map_zero]
      have h7 : vecC g x₀ (z, tangentCoord g x₀ (ptC g x₀ z) W) = W := vecC_tangentCoord hz W
      rw [h5] at h7
      exact h7.symm.trans h6

/-- **The data of a uniform chart.** In the chart at `x₀`, for base points of coordinates in the
open set `U` and velocities of length less than `ρ`, the geodesics of all metrics of the family
stay in the compact set `K₁`, and the exponential maps are within `1 / 2` of the identity in the
velocity. The radius `r₀` is at most the injectivity radii, and the vectors of norm less than `r₀`
have components of length less than `ρ`. -/
structure LogChart (β : ι → Metric X) (x₀ : X) (K₁ U : Set E2) (ρ r₀ : ℝ) : Prop where
  isOpen : IsOpen U
  subset : U ⊆ K₁
  isCompact : IsCompact K₁
  subset_target : K₁ ⊆ (extChartAt (𝓡 2) x₀).target
  confined : Confined β x₀ K₁ U ρ
  near_id : ∀ i, ∀ z ∈ U, ∀ v ∈ Metric.ball (0 : E2) ρ, ‖dexpC (β i) x₀ (z, v) - .id ℝ E2‖ ≤ 1 / 2
  pos : 0 < r₀
  le_injRad : ∀ i, r₀ ≤ injRad (β i)
  small : ∀ i, ∀ z ∈ U, ∀ v, chartG (β i) x₀ z v v < r₀ ^ 2 → ‖v‖ < ρ

/-- An open set of coordinates with a margin in a compact set. -/
theorem exists_margin {K T : Set E2} (hK : IsCompact K) (hT : IsOpen T) (hKT : K ⊆ T) :
    ∃ K₁ U : Set E2, ∃ δ > 0, IsCompact K₁ ∧ K₁ ⊆ T ∧ IsOpen U ∧ K ⊆ U ∧ U ⊆ K₁ ∧
      ∀ z ∈ U, Metric.ball z δ ⊆ K₁ := by
  obtain ⟨δ, hδ, h⟩ := hK.exists_cthickening_subset_open hT hKT
  refine ⟨Metric.cthickening δ K, Metric.thickening (δ / 2) K, δ / 2, by positivity,
    hK.cthickening, h, Metric.isOpen_thickening, Metric.self_subset_thickening (by positivity) K,
    (Metric.thickening_subset_cthickening _ _).trans (Metric.cthickening_mono (by linarith) _),
    fun z hz y hy ↦ ?_⟩
  obtain ⟨x, hx, hzx⟩ := Metric.mem_thickening_iff.1 hz
  refine Metric.thickening_subset_cthickening _ _ (Metric.mem_thickening_iff.2 ⟨x, hx, ?_⟩)
  have := dist_triangle y z x
  have := Metric.mem_ball.1 hy
  linarith

/-- The first part of the data of a uniform chart, without the injectivity radii. -/
theorem exists_preLogChart {σ : ℝ} {n : ℕ∞} {β : ι → Metric X} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) (hn : ((4 : ℕ) : ℕ∞) ≤ n) (x₀ : X) {K : Set E2}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ K₁ U : Set E2, ∃ ρ > 0, ∃ c > 0, IsOpen U ∧ K ⊆ U ∧ U ⊆ K₁ ∧ IsCompact K₁ ∧
      K₁ ⊆ (extChartAt (𝓡 2) x₀).target ∧ Confined β x₀ K₁ U ρ ∧
      (∀ i, ∀ z ∈ U, ∀ v ∈ Metric.ball (0 : E2) ρ, ‖dexpC (β i) x₀ (z, v) - .id ℝ E2‖ ≤ 1 / 2) ∧
      ∀ i, ∀ z ∈ U, ∀ v, c * ‖v‖ ^ 2 ≤ chartG (β i) x₀ z v v := by
  obtain ⟨K₁, U, δ, hδ, hK₁, hK₁t, hU, hKU, hUK, hball⟩ :=
    exists_margin hK (isOpen_extChartAt_target x₀) hKt
  have hF := hb.chartFamily_one hn x₀ hK₁ hK₁t
  obtain ⟨ρ, hρ, hc⟩ := hF.exists_confined hK₁ hK₁t hδ hball
  obtain ⟨ρ', hρ', hle, hnear⟩ := hF.exists_expC_near_id hK₁ hK₁t hU hUK hρ hc
  obtain ⟨c, hc0, hell⟩ := hF.elliptic
  exact ⟨K₁, U, ρ', hρ', c, hc0, hU, hKU, hUK, hK₁, hK₁t, hc.mono subset_rfl hle, hnear,
    fun i z hz v ↦ hell i z (hUK hz) v⟩

/-- **A common lower bound of the injectivity radii.** The bounds (16) of order at most `4` give
`r₀ > 0` with `r₀ ≤ inj(β i)` for all metrics of the family. -/
theorem HasBounds16.exists_le_injRad {σ : ℝ} {n : ℕ∞} {β : ι → Metric X} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) (hn : ((4 : ℕ) : ℕ∞) ≤ n) :
    ∃ r₀ > 0, ∀ i, r₀ ≤ injRad (β i) := by
  have hloc : ∀ x₀ : X, ∃ W : Set X, IsOpen W ∧ x₀ ∈ W ∧ ∃ r > 0, ∀ i, ∀ y ∈ W,
      ENNReal.ofReal r ≤ injectivityRadiusAt (𝓡 2) (WithMetric (β i)) (toW (β i) y) := by
    intro x₀
    obtain ⟨K₁, U, ρ, hρ, c, hc, hU, hKU, hUK, hK₁, hK₁t, hconf, hnear, hell⟩ :=
      exists_preLogChart hb hn x₀ (K := {extChartAt (𝓡 2) x₀ x₀}) isCompact_singleton
        (by simp)
    refine ⟨(extChartAt (𝓡 2) x₀).source ∩ extChartAt (𝓡 2) x₀ ⁻¹' U,
      (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) hU,
      ⟨mem_extChartAt_source x₀, hKU rfl⟩, √c * ρ, by positivity, fun i y hy ↦ ?_⟩
    have h1 := ofReal_le_injectivityRadiusAt (β i) x₀ (hK₁t (hUK hy.2)) hρ
      (fun v hv ↦ (hconf i (_, v) ⟨hy.2, hv⟩ 1 ⟨zero_le_one, le_rfl⟩).1) (hnear i _ hy.2)
      (hell i _ hy.2) hc (r := √c * ρ) (by positivity)
      (by rw [mul_pow, Real.sq_sqrt hc.le])
    rwa [ptC_eq, (extChartAt (𝓡 2) x₀).left_inv hy.1] at h1
  choose W hWo hxW r hr hrW using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
    fun y _ ↦ mem_iUnion.2 ⟨y, hxW y⟩
  obtain ⟨x₁⟩ : Nonempty X := inferInstance
  have htne : t.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (ht (mem_univ x₁))
    exact ⟨y, hy⟩
  refine ⟨t.inf' htne r, (Finset.lt_inf'_iff _).2 fun y _ ↦ hr y, fun i ↦ ?_⟩
  rw [injRad, ← ENNReal.ofReal_le_iff_le_toReal (injectivityRadius_ne_top (β i))]
  refine le_injectivityRadius_iff.2 fun p ↦ ?_
  obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (ht (mem_univ p.ofWithMetric))
  exact (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ hy)).trans (hrW y i _ hpy)

/-- **Uniform charts exist** around every compact set of coordinates, with every sufficiently small
radius `r₀`. -/
theorem HasBounds16.exists_logChart {σ : ℝ} {n : ℕ∞} {β : ι → Metric X} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) (hn : ((4 : ℕ) : ℕ∞) ≤ n) (x₀ : X) {K : Set E2}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ K₁ U : Set E2, K ⊆ U ∧ ∃ ρ > 0, ∃ R > 0, ∀ r₀, 0 < r₀ → r₀ ≤ R →
      LogChart β x₀ K₁ U ρ r₀ := by
  obtain ⟨K₁, U, ρ, hρ, c, hc, hU, hKU, hUK, hK₁, hK₁t, hconf, hnear, hell⟩ :=
    exists_preLogChart hb hn x₀ hK hKt
  obtain ⟨r₁, hr₁, hinj⟩ := hb.exists_le_injRad hn
  refine ⟨K₁, U, hKU, ρ, hρ, min r₁ (√c * ρ), by positivity, fun r₀ hr₀ hle ↦
    ⟨hU, hUK, hK₁, hK₁t, hconf, hnear, hr₀, fun i ↦ hle.trans ((min_le_left _ _).trans (hinj i)),
      fun i z hz v hv ↦ ?_⟩⟩
  have h1 := (hell i z hz v).trans_lt hv
  have h2 : r₀ ^ 2 ≤ c * ρ ^ 2 := by
    have := pow_le_pow_left₀ hr₀.le (hle.trans (min_le_right _ _)) 2
    rwa [mul_pow, Real.sq_sqrt hc.le] at this
  exact lt_of_pow_lt_pow_left₀ 2 hρ.le (lt_of_mul_lt_mul_left (h1.trans_le h2) hc.le)

/-! ### The logarithm -/

theorem contMDiffAt_ptC (g : Metric X) (x₀ : X) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    ContMDiffAt 𝓘(ℝ, E2) (𝓡 2) ∞ (ptC g x₀) z :=
  (contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) (toW g x₀)).contMDiffAt
    ((isOpen_extChartAt_target (toW g x₀)).mem_nhds (mem_target_toW hz))

theorem distC_eq (g : Metric X) (x₀ : X) (q : E2 × E2) :
    distC g x₀ q = gdist g (ptC g x₀ q.1).ofWithMetric (ptC g x₀ q.2).ofWithMetric := by
  rw [ptC_eq, ptC_eq]
  rfl

theorem continuousAt_distC (g : Metric X) (x₀ : X) {q : E2 × E2}
    (h1 : q.1 ∈ (extChartAt (𝓡 2) x₀).target) (h2 : q.2 ∈ (extChartAt (𝓡 2) x₀).target) :
    ContinuousAt (distC g x₀) q := by
  have h := (continuous_gdist g).continuousAt (x := ((extChartAt (𝓡 2) x₀).symm q.1,
    (extChartAt (𝓡 2) x₀).symm q.2))
  have hs : ∀ z ∈ (extChartAt (𝓡 2) x₀).target, ContinuousAt (extChartAt (𝓡 2) x₀).symm z :=
    fun z hz ↦ (continuousOn_extChartAt_symm x₀).continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)
  exact h.comp (f := fun q : E2 × E2 ↦ ((extChartAt (𝓡 2) x₀).symm q.1,
    (extChartAt (𝓡 2) x₀).symm q.2)) (((hs _ h1).comp continuousAt_fst).prodMk
      ((hs _ h2).comp continuousAt_snd))

/-- The logarithm is smooth at the pairs of points closer than the injectivity radius. -/
theorem contDiffAt_logC (g : Metric X) (x₀ : X) {q : E2 × E2}
    (h1 : q.1 ∈ (extChartAt (𝓡 2) x₀).target) (h2 : q.2 ∈ (extChartAt (𝓡 2) x₀).target)
    (h : distC g x₀ q < injRad g) : ContDiffAt ℝ ∞ (logC g x₀) q := by
  -- the section of the tangent bundle
  have hnd : ((ptC g x₀ q.2, ptC g x₀ q.1) : WithMetric g × WithMetric g) ∈ nearDiag g := by
    rw [distC_eq, gdist_comm] at h
    exact h
  have hL := contMDiffOn_smul_normalLog g
  have hpair : ContMDiffAt 𝓘(ℝ, E2 × E2) (((𝓡 2).prod (𝓡 2)).prod 𝓘(ℝ)) ∞
      (fun q : E2 × E2 ↦ (((ptC g x₀ q.2, ptC g x₀ q.1), (1 : ℝ)) :
        (WithMetric g × WithMetric g) × ℝ)) q :=
    (((contMDiffAt_ptC g x₀ h2).comp q contDiff_snd.contMDiff.contMDiffAt).prodMk
      ((contMDiffAt_ptC g x₀ h1).comp q contDiff_fst.contMDiff.contMDiffAt)).prodMk
      contMDiffAt_const
  have hev : ∀ᶠ q' : E2 × E2 in 𝓝 q, (((ptC g x₀ q'.2, ptC g x₀ q'.1), (1 : ℝ)) :
      (WithMetric g × WithMetric g) × ℝ) ∈ nearDiag g ×ˢ Icc (0 : ℝ) 1 := by
    have h3 := (continuous_fst.continuousAt.comp hpair.continuousAt).eventually
      ((isOpen_nearDiag g).mem_nhds hnd)
    exact h3.mono fun q' hq' ↦ ⟨hq', zero_le_one, le_rfl⟩
  have hS := (ContMDiffWithinAt.comp q (hL ((ptC g x₀ q.2, ptC g x₀ q.1), 1)
    ⟨hnd, zero_le_one, le_rfl⟩) hpair.contMDiffWithinAt (mapsTo_preimage _ _)).contMDiffAt hev
  -- its components
  set e := trivializationAt E2 (TangentSpace (𝓡 2)) (toW g x₀)
  have hbase : ∀ z ∈ (extChartAt (𝓡 2) x₀).target, ptC g x₀ z ∈ e.baseSet := fun z hz ↦
    symm_mem_baseSet (S := WithMetric g) (toW g x₀) (mem_target_toW hz)
  have hS' := ((e.contMDiffAt_iff (IB := 𝓡 2) (n := ∞) (by
    rw [e.mem_source]; exact hbase _ h1)).1 hS).2
  rw [← contMDiffAt_iff_contDiffAt]
  refine hS'.congr_of_eventuallyEq ?_
  have ho : ∀ᶠ q' : E2 × E2 in 𝓝 q, q'.1 ∈ (extChartAt (𝓡 2) x₀).target :=
    continuousAt_fst.eventually ((isOpen_extChartAt_target x₀).mem_nhds h1)
  filter_upwards [ho] with q' hq'
  have h4 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 2) (𝕜 := ℝ)
    (x₀ := toW g x₀) (x := ptC g x₀ q'.1) (by simpa using ptC_mem (g := g) hq')
  unfold logC
  rw [tangentCoord_eq, ← h4]
  refine (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e (hbase _ hq') _).trans ?_
  simp only [Function.comp_apply, one_smul]

/-- The pairs of coordinates `(w, z)` with `w ∈ U` of points at distance less than `r₀`. -/
def logDom (g : Metric X) (x₀ : X) (U : Set E2) (r₀ : ℝ) : Set (E2 × E2) :=
  {q | q.1 ∈ U ∧ q.2 ∈ (extChartAt (𝓡 2) x₀).target ∧ distC g x₀ q < r₀}

namespace LogChart

variable {β : ι → Metric X} {x₀ : X} {K₁ U : Set E2} {ρ r₀ : ℝ} (L : LogChart β x₀ K₁ U ρ r₀)
include L

theorem target {z : E2} (hz : z ∈ U) : z ∈ (extChartAt (𝓡 2) x₀).target :=
  L.subset_target (L.subset hz)

theorem isOpen_logDom (i : ι) : IsOpen (logDom (β i) x₀ U r₀) := by
  refine isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
  have h1 : ∀ᶠ q' : E2 × E2 in 𝓝 q, q'.1 ∈ U :=
    continuousAt_fst.eventually (L.isOpen.mem_nhds hq.1)
  have h2 : ∀ᶠ q' : E2 × E2 in 𝓝 q, q'.2 ∈ (extChartAt (𝓡 2) x₀).target :=
    continuousAt_snd.eventually ((isOpen_extChartAt_target x₀).mem_nhds hq.2.1)
  exact h1.and (h2.and ((continuousAt_distC (β i) x₀ (L.target hq.1) hq.2.1).eventually
    (gt_mem_nhds hq.2.2)))

/-- The components of `exp_y⁻¹ x` have length less than `ρ`. -/
theorem logC_mem {i : ι} {q : E2 × E2} (hq : q ∈ logDom (β i) x₀ U r₀) :
    logC (β i) x₀ q ∈ Metric.ball (0 : E2) ρ := by
  refine mem_ball_zero_iff.2 (L.small i q.1 hq.1 _ ?_)
  rw [chartG_logC (L.target hq.1) (hq.2.2.trans_le (L.le_injRad i))]
  refine pow_lt_pow_left₀ hq.2.2 ?_ two_ne_zero
  exact gdist_nonneg _ _ _

theorem inDom {i : ι} {z v : E2} (hz : z ∈ U) (hv : v ∈ Metric.ball (0 : E2) ρ) :
    InDom (β i) x₀ 1 (z, v) := (L.confined i (z, v) ⟨hz, hv⟩ 1 ⟨zero_le_one, le_rfl⟩).1

theorem expC_mem {i : ι} {z v : E2} (hz : z ∈ U) (hv : v ∈ Metric.ball (0 : E2) ρ) :
    expC (β i) x₀ (z, v) ∈ K₁ := (L.confined i (z, v) ⟨hz, hv⟩ 1 ⟨zero_le_one, le_rfl⟩).2.1

theorem expC_logC {i : ι} {q : E2 × E2} (hq : q ∈ logDom (β i) x₀ U r₀) :
    expC (β i) x₀ (q.1, logC (β i) x₀ q) = q.2 :=
  HearSurface.expC_logC (L.target hq.1) hq.2.1 (hq.2.2.trans_le (L.le_injRad i))
    (L.inDom hq.1 (L.logC_mem hq))

theorem snd_mem {i : ι} {q : E2 × E2} (hq : q ∈ logDom (β i) x₀ U r₀) : q.2 ∈ K₁ := by
  rw [← L.expC_logC hq]
  exact L.expC_mem hq.1 (L.logC_mem hq)

/-- The points of the segment from `y` to `x`. -/
theorem segment_mem {i : ι} {q : E2 × E2} (hq : q ∈ logDom (β i) x₀ U r₀) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    s • logC (β i) x₀ q ∈ Metric.ball (0 : E2) ρ ∧
    (q.1, expC (β i) x₀ (q.1, s • logC (β i) x₀ q)) ∈ logDom (β i) x₀ U r₀ ∧
    logC (β i) x₀ (q.1, expC (β i) x₀ (q.1, s • logC (β i) x₀ q)) = s • logC (β i) x₀ q := by
  have h1 := L.logC_mem hq
  have h2 : s • logC (β i) x₀ q ∈ Metric.ball (0 : E2) ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1] at *
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt h1
  have h0 : 0 ≤ distC (β i) x₀ q := gdist_nonneg _ _ _
  have h3 : chartG (β i) x₀ q.1 (s • logC (β i) x₀ q) (s • logC (β i) x₀ q) =
      (s * distC (β i) x₀ q) ^ 2 := by
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      chartG_logC (L.target hq.1) (hq.2.2.trans_le (L.le_injRad i))]
    ring
  have h4 : s * distC (β i) x₀ q < r₀ := (mul_le_of_le_one_left h0 hs.2).trans_lt hq.2.2
  have h5 : chartG (β i) x₀ q.1 (s • logC (β i) x₀ q) (s • logC (β i) x₀ q) <
      injRad (β i) ^ 2 := by
    rw [h3]
    exact pow_lt_pow_left₀ (h4.trans_le (L.le_injRad i)) (mul_nonneg hs.1 h0) two_ne_zero
  refine ⟨h2, ⟨hq.1, L.subset_target (L.expC_mem hq.1 h2), ?_⟩,
    logC_expC (L.target hq.1) (L.inDom hq.1 h2) h5⟩
  have h6 := distC_expC (L.target hq.1) (L.inDom hq.1 h2) h5
  rw [h3] at h6
  have h7 : 0 ≤ distC (β i) x₀ (q.1, expC (β i) x₀ (q.1, s • logC (β i) x₀ q)) :=
    gdist_nonneg _ _ _
  rwa [(pow_left_inj₀ h7 (mul_nonneg hs.1 h0) two_ne_zero).1 h6]

/-- **Uniform bounds of the logarithms.** -/
theorem wMap_logC {lam : ι → ℝ} {N : ℕ} (hF : ChartFamily lam (N + 2) β x₀ K₁) :
    WMap lam (N + 1) (fun i ↦ logDom (β i) x₀ U r₀) fun i ↦ logC (β i) x₀ := by
  have hl := hF.one_le
  have hE := hF.wMap_expC (N := N + 1) L.isCompact L.subset_target L.isOpen L.subset L.confined
  obtain ⟨R₁, hR₁⟩ := L.isCompact.isBounded.exists_norm_le
  have hfst : WMap lam (N + 1) (fun _ : ι ↦ U ×ˢ Metric.ball (0 : E2) ρ)
      fun _ (q : E2 × E2) ↦ q.1 :=
    WMap.linear hl _ (.fst ℝ E2 E2) fun k q hq ↦ hR₁ _ (L.subset hq.1)
  obtain ⟨C₁, hC₁⟩ := hE.fderiv_wBd.2 0 (Nat.zero_le _)
  have hC : ∀ i, ∀ q ∈ U ×ˢ Metric.ball (0 : E2) ρ, ‖fderiv ℝ (expC (β i) x₀) q‖ ≤ |C₁| :=
    fun i q hq ↦ by
      have := hC₁ i q hq
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
      exact this.trans (le_abs_self _)
  have hL := (hfst.prodMk hl hE).rightInverse hl
    (L := fun i q ↦ (q.1, logC (β i) x₀ q)) (D := fun i ↦ logDom (β i) x₀ U r₀)
    (C₀ := max R₁ ρ) (B := 1 + 2 * (1 + |C₁|)) ?_ ?_ ?_ ?_ ?_
  · exact hL.clm (.snd ℝ E2 E2)
  · exact fun i q hq ↦ contDiffAt_fst.prodMk (contDiffAt_logC (β i) x₀ (L.target hq.1) hq.2.1
      (hq.2.2.trans_le (L.le_injRad i)))
  · exact fun i q hq ↦ ⟨hq.1, L.logC_mem hq⟩
  · intro i q hq
    refine mem_of_superset ((L.isOpen_logDom i).mem_nhds hq) fun q' hq' ↦ ?_
    show (q'.1, expC (β i) x₀ (q'.1, logC (β i) x₀ q')) = q'
    rw [L.expC_logC hq']
  · exact fun i q hq ↦ max_le_max (hR₁ _ (L.subset hq.1)) (mem_ball_zero_iff.1 (L.logC_mem hq)).le
  · intro i q hq
    obtain ⟨B', hB'n, hB'1, hB'2⟩ := exists_inverse_of_near_id (L.near_id i q.1 hq.1 q.2 hq.2)
    set T := fderiv ℝ (expC (β i) x₀) q
    have hT : fderiv ℝ (fun q : E2 × E2 ↦ (q.1, expC (β i) x₀ q)) q =
        (ContinuousLinearMap.fst ℝ E2 E2).prod T :=
      (hasFDerivAt_fst.prodMk ((hE.1 i q hq).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hTs : ∀ a b, T (a, b) = T (a, 0) + dexpC (β i) x₀ q b := fun a b ↦ by
      show _ = _ + T (0, b)
      rw [← map_add]; simp
    have h1 : ∀ b, B' (dexpC (β i) x₀ q b) = b := fun b ↦ DFunLike.congr_fun hB'1 b
    have h2 : ∀ b, dexpC (β i) x₀ q (B' b) = b := fun b ↦ DFunLike.congr_fun hB'2 b
    refine ⟨(ContinuousLinearMap.fst ℝ E2 E2).prod (B' ∘L (ContinuousLinearMap.snd ℝ E2 E2 -
      T ∘L (.inl ℝ E2 E2) ∘L .fst ℝ E2 E2)), ?_, ?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
      have h3 : ‖T (p.1, 0)‖ ≤ |C₁| * ‖p‖ := by
        refine (T.le_opNorm _).trans (mul_le_mul (hC i q hq) ?_ (norm_nonneg _) (abs_nonneg _))
        simp [Prod.norm_def]
      have h4 : ‖B' (p.2 - T (p.1, 0))‖ ≤ 2 * ((1 + |C₁|) * ‖p‖) := by
        refine (B'.le_opNorm _).trans (mul_le_mul hB'n ?_ (norm_nonneg _) zero_le_two)
        have := norm_sub_le p.2 (T (p.1, 0))
        have := norm_snd_le p
        linarith
      have h5 := norm_fst_le p
      have h6 : 0 ≤ (1 + |C₁|) * ‖p‖ := by positivity
      refine max_le ?_ ?_
      · show ‖p.1‖ ≤ _
        nlinarith [norm_nonneg p]
      · show ‖B' (p.2 - T (p.1, 0))‖ ≤ _
        nlinarith [norm_nonneg p]
    · rw [hT]
      refine ContinuousLinearMap.ext fun p ↦ ?_
      show (p.1, B' (T p - T (p.1, 0))) = p
      have := hTs p.1 p.2
      rw [Prod.mk.eta] at this
      rw [this, add_sub_cancel_left, h1]
    · rw [hT]
      refine ContinuousLinearMap.ext fun p ↦ ?_
      show (p.1, T (p.1, B' (p.2 - T (p.1, 0)))) = p
      rw [hTs, h2, add_sub_cancel]

end LogChart

end HearSurface
