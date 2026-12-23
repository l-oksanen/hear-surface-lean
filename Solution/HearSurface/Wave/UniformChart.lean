module

public import Solution.HearSurface.Kernels.CoordBounds
public import Solution.HearSurface.Kernels.TransportGlobal
public import Solution.HearSurface.Wave.C2Flow
public import Solution.HearSurface.Wave.ConvexRadius

/-!
# Uniform charts on a `C²` neighborhood of a metric

The data `LogChart` of a uniform chart exist for all metrics of a `C²` neighborhood of a metric
`β₀` at once, with one radius. The normal coordinates of the metrics in these charts are close in
`C¹` to those of `β₀`.

* `exists_uniformChart`: uniform charts around a compact set of coordinates.
* `eventually_normalCoord_close`: the normal coordinates `Z(x, y)` and their first derivatives
  converge uniformly for metrics converging to `β₀` in `C²`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricC2 NNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance instNACGDualUC : NormedAddCommGroup (E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSDualUC : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNACGBilinUC : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinUC : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

section Abstract

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Composition with a smooth function preserves closeness in `C¹`.** -/
theorem exists_close_comp_C1 {Φ : F → G} {O C : Set F} (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hC : IsCompact C) (hCO : C ⊆ O) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (f f₀ : E → F) (x : E), DifferentiableAt ℝ f x → DifferentiableAt ℝ f₀ x →
      f₀ x ∈ C → ‖fderiv ℝ f₀ x‖ ≤ R → ‖f x - f₀ x‖ ≤ δ → ‖fderiv ℝ f x - fderiv ℝ f₀ x‖ ≤ δ →
      ‖Φ (f x) - Φ (f₀ x)‖ ≤ ε ∧
        ‖fderiv ℝ (fun y ↦ Φ (f y)) x - fderiv ℝ (fun y ↦ Φ (f₀ y)) x‖ ≤ ε := by
  have hdc : ContinuousOn (fderiv ℝ Φ) O := hΦ.continuousOn_fderiv_of_isOpen hO (by simp)
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (hdc.mono hCO)
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_close_comp hO hΦ.continuousOn hC hCO hε
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_close_comp hO hdc hC hCO (ε := ε / (2 * (|R| + 1)))
    (by positivity)
  refine ⟨min (min δ₁ δ₂) (min 1 (ε / (2 * (|B| + 1)))), by positivity,
    fun f f₀ x hf hf₀ hx hR h3 h4 ↦ ?_⟩
  obtain ⟨hO', h5⟩ := h1 _ hx (f x) (h3.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨-, h6⟩ := h2 _ hx (f x) (h3.trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨h5, ?_⟩
  have hd : ∀ y ∈ O, HasFDerivAt Φ (fderiv ℝ Φ y) y := fun y hy ↦
    ((hΦ.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have e1 : fderiv ℝ (fun y ↦ Φ (f y)) x = (fderiv ℝ Φ (f x)).comp (fderiv ℝ f x) :=
    ((hd _ hO').comp x hf.hasFDerivAt).fderiv
  have e2 : fderiv ℝ (fun y ↦ Φ (f₀ y)) x = (fderiv ℝ Φ (f₀ x)).comp (fderiv ℝ f₀ x) :=
    ((hd _ (hCO hx)).comp x hf₀.hasFDerivAt).fderiv
  have e3 : fderiv ℝ (fun y ↦ Φ (f y)) x - fderiv ℝ (fun y ↦ Φ (f₀ y)) x =
      (fderiv ℝ Φ (f x) - fderiv ℝ Φ (f₀ x)).comp (fderiv ℝ f x) +
        (fderiv ℝ Φ (f₀ x)).comp (fderiv ℝ f x - fderiv ℝ f₀ x) := by
    rw [e1, e2, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  have h7 : ‖fderiv ℝ f x‖ ≤ |R| + 1 := by
    have := norm_le_norm_add_norm_sub' (fderiv ℝ f x) (fderiv ℝ f₀ x)
    have := h4.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [le_abs_self R]
  have h8 : ‖fderiv ℝ f x - fderiv ℝ f₀ x‖ ≤ ε / (2 * (|B| + 1)) :=
    h4.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h9 : ‖fderiv ℝ Φ (f₀ x)‖ ≤ |B| + 1 := (hB _ hx).trans (by linarith [le_abs_self B])
  rw [e3]
  calc _ ≤ ‖fderiv ℝ Φ (f x) - fderiv ℝ Φ (f₀ x)‖ * ‖fderiv ℝ f x‖ +
        ‖fderiv ℝ Φ (f₀ x)‖ * ‖fderiv ℝ f x - fderiv ℝ f₀ x‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ ε / (2 * (|R| + 1)) * (|R| + 1) + (|B| + 1) * (ε / (2 * (|B| + 1))) := by gcongr
    _ = ε := by field_simp; ring

/-- The inverse of `(x, v) ↦ (x, T(x, v))` for a linear map `T` that is close to the identity in
the second variable. -/
theorem exists_inverse_prod [FiniteDimensional ℝ E] {T : E × E →L[ℝ] E} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ‖T‖ ≤ C)
    (hn : ‖T.comp (.inr ℝ E E) - .id ℝ E‖ ≤ 1 / 2) :
    ∃ A : E × E →L[ℝ] E × E, ‖A‖ ≤ 1 + 2 * (1 + C) ∧
      A.comp ((ContinuousLinearMap.fst ℝ E E).prod T) = .id ℝ (E × E) ∧
      ((ContinuousLinearMap.fst ℝ E E).prod T).comp A = .id ℝ (E × E) := by
  obtain ⟨B', hB'n, hB'1, hB'2⟩ := exists_inverse_of_near_id hn
  have hTs : ∀ a b, T (a, b) = T (a, 0) + T (0, b) := fun a b ↦ by rw [← map_add]; simp
  have h1 : ∀ b, B' (T (0, b)) = b := fun b ↦ DFunLike.congr_fun hB'1 b
  have h2 : ∀ b, T (0, B' b) = b := fun b ↦ DFunLike.congr_fun hB'2 b
  refine ⟨(ContinuousLinearMap.fst ℝ E E).prod (B' ∘L (ContinuousLinearMap.snd ℝ E E -
    T ∘L (.inl ℝ E E) ∘L .fst ℝ E E)), ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
    have h3 : ‖T (p.1, 0)‖ ≤ C * ‖p‖ := by
      refine (T.le_opNorm _).trans (mul_le_mul hC ?_ (norm_nonneg _) hC0)
      simp [Prod.norm_def]
    have h4 : ‖B' (p.2 - T (p.1, 0))‖ ≤ 2 * ((1 + C) * ‖p‖) := by
      refine (B'.le_opNorm _).trans (mul_le_mul hB'n ?_ (norm_nonneg _) zero_le_two)
      have := norm_sub_le p.2 (T (p.1, 0))
      have := norm_snd_le p
      linarith
    have h5 := norm_fst_le p
    have h6 : 0 ≤ (1 + C) * ‖p‖ := by positivity
    refine max_le ?_ ?_
    · show ‖p.1‖ ≤ _
      nlinarith [norm_nonneg p]
    · show ‖B' (p.2 - T (p.1, 0))‖ ≤ _
      nlinarith [norm_nonneg p]
  · refine ContinuousLinearMap.ext fun p ↦ ?_
    show (p.1, B' (T p - T (p.1, 0))) = p
    have := hTs p.1 p.2
    rw [Prod.mk.eta] at this
    rw [this, add_sub_cancel_left, h1]
  · refine ContinuousLinearMap.ext fun p ↦ ?_
    show (p.1, T (p.1, B' (p.2 - T (p.1, 0)))) = p
    rw [hTs, h2, add_sub_cancel]

/-- The inverses of close linear maps are close. -/
theorem norm_inverse_sub_le {A B A' B' : E →L[ℝ] E} (hA : A'.comp A = .id ℝ E)
    (hB : B.comp B' = .id ℝ E) {M : ℝ} (hA' : ‖A'‖ ≤ M) (hB' : ‖B'‖ ≤ M) :
    ‖A' - B'‖ ≤ M * ‖A - B‖ * M := by
  have h : A' - B' = (A'.comp (B - A)).comp B' := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hA,
      ContinuousLinearMap.comp_assoc, hB]
    simp
  have hM : 0 ≤ M := (norm_nonneg _).trans hA'
  rw [h, norm_sub_rev A B]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr

end Abstract

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- One metric is a family of one chart, with bounds of every order. -/
theorem chartFamily_const (β₀ : Metric S) (x₀ : S) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (N : ℕ) :
    ChartFamily (fun _ : Unit ↦ 1) N (fun _ ↦ β₀) x₀ K := by
  have ht := isOpen_extChartAt_target (I := 𝓡 2) x₀
  obtain ⟨μ, hμ, h⟩ := exists_pos_mul_sq_le_chartMetric β₀ x₀ hK hKt
  exact ⟨fun _ ↦ le_rfl, ⟨μ, hμ, fun _ z hz v ↦ h z hz v⟩,
    WMap.of_compact (fun _ ↦ le_rfl) ht (contDiffOn_chartG β₀ x₀) hK hKt N,
    WMap.of_compact (fun _ ↦ le_rfl) ht
      ((contDiffOn_chartG β₀ x₀).fderiv_of_isOpen ht (by simp)) hK hKt N⟩

/-- **The data of a uniform chart on a `C²` neighborhood** of `β₀`, around the compact set `K` of
coordinates of the chart at `x₀`: a compact set `K₁`, an open set `U`, a neighborhood `𝒰` and the
radii `ρ`, `R`. For every radius `r₀ ≤ R` they form a `LogChart` for the family of all metrics of
`𝒰`. The other conditions are bounds of the exponential map of `β₀`. -/
structure UniformChart (β₀ : Metric S) (x₀ : S) (K₁ U : Set E2) (𝒰 : Set (Metric S))
    (ρ R : ℝ) : Prop where
  nhds : 𝒰 ∈ 𝓝 β₀
  pos : 0 < ρ
  radius_pos : 0 < R
  logChart : ∀ r₀, 0 < r₀ → r₀ ≤ R → LogChart (fun β : 𝒰 ↦ (β : Metric S)) x₀ K₁ U ρ r₀
  elliptic : ∃ c > 0, ∃ C, ∀ β ∈ 𝒰, ∀ z ∈ K₁, chartG β x₀ z ∈ ellSet c C

/-- **Uniform charts exist** around every compact set of coordinates. -/
theorem exists_uniformChart (β₀ : Metric S) (x₀ : S) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ K₁ U 𝒰 ρ R, K ⊆ U ∧ UniformChart β₀ x₀ K₁ U 𝒰 ρ R := by
  obtain ⟨K₁, U, δ, hδ, hK₁, hK₁t, hU, hKU, hUK, hball⟩ :=
    exists_margin hK (isOpen_extChartAt_target x₀) hKt
  obtain ⟨𝒰₁, h𝒰₁, hF⟩ := exists_nhds_chartFamily β₀ x₀ hK₁ hK₁t
  obtain ⟨ρ, hρ, hc⟩ := hF.exists_confined hK₁ hK₁t hδ hball
  have hc₁ : ∀ β ∈ 𝒰₁, Confined (fun _ : Unit ↦ β) x₀ K₁ U ρ := fun β hβ _ ↦ hc ⟨β, hβ⟩
  -- the exponential map of `β₀`
  have hF₀ := chartFamily_const β₀ x₀ hK₁ hK₁t 3
  have hE₀ := hF₀.wMap_expC (N := 2) hK₁ hK₁t hU hUK (hc₁ β₀ (mem_of_mem_nhds h𝒰₁))
  obtain ⟨C, hC⟩ := hE₀.2 2 le_rfl
  set C' := |C| + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  set ρ' := min ρ (1 / (4 * C')) with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hnear₀ : ∀ z ∈ U, ∀ v ∈ Metric.ball (0 : E2) ρ', ‖dexpC β₀ x₀ (z, v) - .id ℝ E2‖ ≤ 1 / 4 := by
    intro z hz v hv
    have hv1 : ‖v‖ < ρ := (mem_ball_zero_iff.1 hv).trans_le (min_le_left _ _)
    have hv2 : ‖v‖ < 1 / (4 * C') := (mem_ball_zero_iff.1 hv).trans_le (min_le_right _ _)
    have hmv := (convex_ball (0 : E2) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w ↦ fderiv ℝ (expC β₀ x₀) (z, w))
      (f' := fun w ↦ (fderiv ℝ (fderiv ℝ (expC β₀ x₀)) (z, w)).comp (.inr ℝ E2 E2)) (C := C')
      (fun w hw ↦ by
        have h1 := ((hE₀.1 () (z, w) ⟨hz, hw⟩).fderiv_right (m := 1) (by simp)).differentiableAt
          one_ne_zero
        exact (HasFDerivAt.comp w (f := fun w ↦ (z, w)) h1.hasFDerivAt
          (hasFDerivAt_prodMk_right z w)).hasFDerivWithinAt)
      (fun w hw ↦ by
        have h1 := hC () (z, w) ⟨hz, hw⟩
        rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
          norm_iteratedFDeriv_zero, one_pow, mul_one] at h1
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h2 := ContinuousLinearMap.norm_inr_le_one ℝ E2 E2
        have h3 := norm_nonneg (fderiv ℝ (fderiv ℝ (expC β₀ x₀)) (z, w))
        have h4 := le_abs_self C
        calc _ ≤ ‖fderiv ℝ (fderiv ℝ (expC β₀ x₀)) (z, w)‖ * 1 :=
              mul_le_mul_of_nonneg_left h2 h3
          _ ≤ C' := by rw [mul_one]; linarith)
      (Metric.mem_ball_self hρ) (mem_ball_zero_iff.2 hv1)
    rw [sub_zero] at hmv
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    have h1 : (dexpC β₀ x₀ (z, v) - .id ℝ E2) w =
        (fderiv ℝ (expC β₀ x₀) (z, v) - fderiv ℝ (expC β₀ x₀) (z, 0)) (0, w) := by
      simp [dexpC, fderiv_expC_zero β₀ x₀ (hK₁t (hUK hz)) w]
    rw [h1]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h2 : ‖((0 : E2), w)‖ = ‖w‖ := by simp [Prod.norm_def]
    rw [h2]
    refine mul_le_mul_of_nonneg_right (hmv.trans ?_) (norm_nonneg _)
    calc C' * ‖v‖ ≤ C' * (1 / (4 * C')) := mul_le_mul_of_nonneg_left hv2.le hC'0.le
      _ = 1 / 4 := by field_simp
  have hclose := eventually_expC_close β₀ x₀ hU hK₁ hK₁t hUK
    (Filter.eventually_of_mem h𝒰₁ hc₁) (ε := 1 / 4) (by norm_num)
  obtain ⟨𝒰₂, h𝒰₂, r₁, hr₁, hconv⟩ := exists_convexRadius_C2 β₀
  obtain ⟨c, hc0, R, hR, hell⟩ := hF.exists_ellSet
  refine ⟨K₁, U, 𝒰₁ ∩ 𝒰₂ ∩ {β | ∀ q ∈ U ×ˢ Metric.ball (0 : E2) ρ,
      ‖expC β x₀ q - expC β₀ x₀ q‖ ≤ 1 / 4 ∧
      ‖fderiv ℝ (expC β x₀) q - fderiv ℝ (expC β₀ x₀) q‖ ≤ 1 / 4}, ρ', min r₁ (√c * ρ'), hKU,
    ⟨inter_mem (inter_mem h𝒰₁ h𝒰₂) hclose, hρ'0, by positivity, fun r₀ hr₀ hle ↦
      ⟨hU, hUK, hK₁, hK₁t, fun β q hq t ht ↦ hc₁ β β.2.1.1 () q
        ⟨hq.1, Metric.ball_subset_ball (min_le_left _ _) hq.2⟩ t ht, fun β z hz v hv ↦ ?_, hr₀,
        fun β ↦ ?_, fun β z hz v hv ↦ ?_⟩, c, hc0, R, fun β hβ z hz ↦ hell ⟨β, hβ.1.1⟩ z hz⟩⟩
  · have h1 := (β.2.2 (z, v) ⟨hz, Metric.ball_subset_ball (min_le_left _ _) hv⟩).2
    have h2 : dexpC (β : Metric S) x₀ (z, v) - .id ℝ E2 =
        (fderiv ℝ (expC (β : Metric S) x₀) (z, v) - fderiv ℝ (expC β₀ x₀) (z, v)).comp
          (.inr ℝ E2 E2) + (dexpC β₀ x₀ (z, v) - .id ℝ E2) := by
      simp only [dexpC, ContinuousLinearMap.sub_comp]
      abel
    rw [h2]
    have h3 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (expC (β : Metric S) x₀) (z, v) -
      fderiv ℝ (expC β₀ x₀) (z, v)) (.inr ℝ E2 E2)
    have h4 := mul_le_of_le_one_right (norm_nonneg (fderiv ℝ (expC (β : Metric S) x₀) (z, v) -
      fderiv ℝ (expC β₀ x₀) (z, v))) (ContinuousLinearMap.norm_inr_le_one ℝ E2 E2)
    have h5 := hnear₀ z hz v hv
    exact (norm_add_le _ _).trans (by linarith)
  · have := (hconv β β.2.1.2).1
    have := hle.trans (min_le_left _ _)
    linarith
  · have h1 := ((hell ⟨β, β.2.1.1⟩ z (hUK hz)).2 v).trans_lt hv
    have h2 : r₀ ^ 2 ≤ c * ρ' ^ 2 := by
      have := pow_le_pow_left₀ hr₀.le (hle.trans (min_le_right _ _)) 2
      rwa [mul_pow, Real.sq_sqrt hc0.le] at this
    exact lt_of_pow_lt_pow_left₀ 2 hρ'0.le (lt_of_mul_lt_mul_left (h1.trans_le h2) hc0.le)

namespace UniformChart

variable {β₀ : Metric S} {x₀ : S} {K₁ U : Set E2} {𝒰 : Set (Metric S)} {ρ R : ℝ}
  (H : UniformChart β₀ x₀ K₁ U 𝒰 ρ R)
include H

/-- The `LogChart` of one metric of the neighborhood. -/
theorem logChart_single {β : Metric S} (hβ : β ∈ 𝒰) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ R) :
    LogChart (fun _ : Unit ↦ β) x₀ K₁ U ρ r₀ := by
  have L := H.logChart r₀ hr₀ hr
  exact ⟨L.isOpen, L.subset, L.isCompact, L.subset_target, fun _ ↦ L.confined ⟨β, hβ⟩,
    fun _ ↦ L.near_id ⟨β, hβ⟩, L.pos, fun _ ↦ L.le_injRad ⟨β, hβ⟩, fun _ ↦ L.small ⟨β, hβ⟩⟩

theorem isOpen : IsOpen U := (H.logChart R H.radius_pos le_rfl).isOpen
theorem subset : U ⊆ K₁ := (H.logChart R H.radius_pos le_rfl).subset
theorem isCompact : IsCompact K₁ := (H.logChart R H.radius_pos le_rfl).isCompact
theorem subset_target : K₁ ⊆ (extChartAt (𝓡 2) x₀).target :=
  (H.logChart R H.radius_pos le_rfl).subset_target

/-- The components of the logarithm satisfy `(w, log(w, z))` inverse to `(w, exp(w, v))`, and the
differentials are inverse to one another. -/
theorem exists_inverse_fderiv {β : Metric S} (hβ : β ∈ 𝒰) {q : E2 × E2}
    (hq : q ∈ logDom β x₀ U R) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ‖fderiv ℝ (expC β x₀) (q.1, logC β x₀ q)‖ ≤ C) :
    ‖fderiv ℝ (fun q ↦ (q.1, logC β x₀ q)) q‖ ≤ 1 + 2 * (1 + C) ∧
    (fderiv ℝ (fun q ↦ (q.1, logC β x₀ q)) q).comp ((ContinuousLinearMap.fst ℝ E2 E2).prod
      (fderiv ℝ (expC β x₀) (q.1, logC β x₀ q))) = .id ℝ (E2 × E2) ∧
    ((ContinuousLinearMap.fst ℝ E2 E2).prod (fderiv ℝ (expC β x₀) (q.1, logC β x₀ q))).comp
      (fderiv ℝ (fun q ↦ (q.1, logC β x₀ q)) q) = .id ℝ (E2 × E2) := by
  have L := H.logChart_single hβ H.radius_pos le_rfl
  obtain ⟨A, hAn, hA1, hA2⟩ := exists_inverse_prod hC0 hC
    (L.near_id () q.1 hq.1 _ (L.logC_mem (i := ()) hq))
  set T := (ContinuousLinearMap.fst ℝ E2 E2).prod (fderiv ℝ (expC β x₀) (q.1, logC β x₀ q))
  set M := fderiv ℝ (fun q ↦ (q.1, logC β x₀ q)) q
  have hlog : DifferentiableAt ℝ (logC β x₀) q :=
    (contDiffAt_logC β x₀ (L.target hq.1) hq.2.1 (hq.2.2.trans_le (L.le_injRad ()))
      ).differentiableAt (by simp)
  have hM : HasFDerivAt (fun q ↦ (q.1, logC β x₀ q)) M q :=
    (differentiableAt_fst.prodMk hlog).hasFDerivAt
  have hexp : DifferentiableAt ℝ (expC β x₀) (q.1, logC β x₀ q) :=
    (contDiffAt_expC (L.target hq.1) (L.inDom (i := ()) hq.1 (L.logC_mem (i := ()) hq))
      ).differentiableAt (by simp)
  have hT : HasFDerivAt (fun p : E2 × E2 ↦ (p.1, expC β x₀ p)) T (q.1, logC β x₀ q) :=
    hasFDerivAt_fst.prodMk hexp.hasFDerivAt
  have hTM : T.comp M = .id ℝ (E2 × E2) := by
    have h1 := hT.comp q hM
    have h2 : ((fun p : E2 × E2 ↦ (p.1, expC β x₀ p)) ∘ fun q ↦ (q.1, logC β x₀ q)) =ᶠ[𝓝 q] id := by
      filter_upwards [(L.isOpen_logDom ()).mem_nhds hq] with q' hq'
      show (q'.1, expC β x₀ (q'.1, logC β x₀ q')) = q'
      rw [L.expC_logC (i := ()) hq']
    exact h1.unique ((hasFDerivAt_id q).congr_of_eventuallyEq h2)
  have hMA : M = A := by
    calc M = (A.comp T).comp M := by rw [hA1, ContinuousLinearMap.id_comp]
      _ = A := by rw [ContinuousLinearMap.comp_assoc, hTM, ContinuousLinearMap.comp_id]
  rw [hMA]
  exact ⟨hAn, hA1, hA2⟩

/-- The exponential map of `β₀` has bounded derivatives, and its first derivative is Lipschitz in
the velocity. -/
theorem exists_expC_bounds : ∃ C ≥ (0 : ℝ), ∀ z ∈ U, ∀ v ∈ Metric.ball (0 : E2) ρ,
    ‖fderiv ℝ (expC β₀ x₀) (z, v)‖ ≤ C ∧ ∀ v' ∈ Metric.ball (0 : E2) ρ,
      ‖fderiv ℝ (expC β₀ x₀) (z, v) - fderiv ℝ (expC β₀ x₀) (z, v')‖ ≤ C * ‖v - v'‖ := by
  have L := H.logChart_single (mem_of_mem_nhds H.nhds) H.radius_pos le_rfl
  have hE₀ := (chartFamily_const β₀ x₀ L.isCompact L.subset_target 3).wMap_expC (N := 2)
    L.isCompact L.subset_target L.isOpen L.subset L.confined
  obtain ⟨C₁, hC₁⟩ := hE₀.2 1 (by norm_num)
  obtain ⟨C₂, hC₂⟩ := hE₀.2 2 le_rfl
  refine ⟨max |C₁| |C₂|, (abs_nonneg _).trans (le_max_left _ _), fun z hz v hv ↦ ⟨?_,
    fun v' hv' ↦ ?_⟩⟩
  · have h1 := hC₁ () (z, v) ⟨hz, hv⟩
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, one_pow, mul_one] at h1
    exact h1.trans ((le_abs_self _).trans (le_max_left _ _))
  · refine (convex_ball (0 : E2) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w ↦ fderiv ℝ (expC β₀ x₀) (z, w))
      (f' := fun w ↦ (fderiv ℝ (fderiv ℝ (expC β₀ x₀)) (z, w)).comp (.inr ℝ E2 E2))
      (fun w hw ↦ ?_) (fun w hw ↦ ?_) hv' hv
    · have h1 := ((hE₀.1 () (z, w) ⟨hz, hw⟩).fderiv_right (m := 1) (by simp)).differentiableAt
        one_ne_zero
      exact (HasFDerivAt.comp w (f := fun w ↦ (z, w)) h1.hasFDerivAt
        (hasFDerivAt_prodMk_right z w)).hasFDerivWithinAt
    · have h1 := hC₂ () (z, w) ⟨hz, hw⟩
      rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_zero, one_pow, mul_one] at h1
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ℝ E2 E2)).trans ?_
      exact h1.trans ((le_abs_self _).trans (le_max_right _ _))

/-- **The logarithms are close in `C¹`.** -/
theorem eventually_logC_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝 β₀, ∀ q ∈ logDom β x₀ U R, q ∈ logDom β₀ x₀ U R →
      ‖logC β x₀ q - logC β₀ x₀ q‖ ≤ ε ∧
      ‖fderiv ℝ (logC β x₀) q - fderiv ℝ (logC β₀ x₀) q‖ ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := H.exists_expC_bounds
  set M := 1 + 2 * (1 + (C + 1)) with hM
  have hM0 : 0 < M := by positivity
  set δ := min 1 (min (ε / 2) (ε / (M * M * (1 + 2 * C)))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hc : ∀ᶠ β in 𝓝 β₀, Confined (fun _ : Unit ↦ β) x₀ K₁ U ρ :=
    Filter.eventually_of_mem H.nhds fun β hβ ↦
      (H.logChart_single hβ H.radius_pos le_rfl).confined
  filter_upwards [H.nhds, eventually_expC_close β₀ x₀ H.isOpen H.isCompact H.subset_target H.subset
    hc hδ0] with β hβ hcl q hq hq₀
  have L := H.logChart_single hβ H.radius_pos le_rfl
  have L₀ := H.logChart_single (mem_of_mem_nhds H.nhds) H.radius_pos le_rfl
  set v := logC β x₀ q
  set v₀ := logC β₀ x₀ q
  have hv : v ∈ Metric.ball (0 : E2) ρ := L.logC_mem (i := ()) hq
  have hv₀ : v₀ ∈ Metric.ball (0 : E2) ρ := L₀.logC_mem (i := ()) hq₀
  have h1 : ‖v - v₀‖ ≤ 2 * δ := by
    have h2 := norm_sub_le_of_near_id (F := fun v ↦ expC β₀ x₀ (q.1, v)) (ρ := ρ)
      (fun w hw ↦ ⟨_, L₀.hasFDerivAt_expC (i := ()) hq.1 hw, L₀.near_id () q.1 hq.1 w hw⟩) hv hv₀
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have h3 : expC β₀ x₀ (q.1, v₀) = expC β x₀ (q.1, v) :=
      (L₀.expC_logC (i := ()) hq₀).trans (L.expC_logC (i := ()) hq).symm
    simp only [h3]
    rw [norm_sub_rev]
    exact (hcl (q.1, v) ⟨hq.1, hv⟩).1
  refine ⟨h1.trans ?_, ?_⟩
  · have := (min_le_right _ _ : δ ≤ _).trans (min_le_left _ _)
    linarith
  have hd₀ := (hC q.1 hq.1 v₀ hv₀).1
  have hd : ‖fderiv ℝ (expC β x₀) (q.1, v)‖ ≤ C + 1 := by
    have h2 := norm_le_norm_add_norm_sub' (fderiv ℝ (expC β x₀) (q.1, v))
      (fderiv ℝ (expC β₀ x₀) (q.1, v))
    have h3 := (hcl (q.1, v) ⟨hq.1, hv⟩).2
    have h4 := (hC q.1 hq.1 v hv).1
    have : δ ≤ 1 := min_le_left _ _
    linarith
  obtain ⟨g1, g2, -⟩ := H.exists_inverse_fderiv hβ hq (by positivity) hd
  obtain ⟨g1', -, g3'⟩ := H.exists_inverse_fderiv (mem_of_mem_nhds H.nhds) hq₀
    (C := C + 1) (by positivity) (hd₀.trans (by linarith))
  have h5 := norm_inverse_sub_le g2 g3' g1 g1'
  have h6 : ‖(ContinuousLinearMap.fst ℝ E2 E2).prod (fderiv ℝ (expC β x₀) (q.1, v)) -
      (ContinuousLinearMap.fst ℝ E2 E2).prod (fderiv ℝ (expC β₀ x₀) (q.1, v₀))‖ ≤
        δ * (1 + 2 * C) := by
    have h7 : ‖fderiv ℝ (expC β x₀) (q.1, v) - fderiv ℝ (expC β₀ x₀) (q.1, v₀)‖ ≤
        δ * (1 + 2 * C) := by
      have h8 := (hcl (q.1, v) ⟨hq.1, hv⟩).2
      have h9 := (hC q.1 hq.1 v hv).2 v₀ hv₀
      have h10 := mul_le_mul_of_nonneg_left h1 hC0
      have h11 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (expC β x₀) (q.1, v))
        (fderiv ℝ (expC β₀ x₀) (q.1, v)) (fderiv ℝ (expC β₀ x₀) (q.1, v₀))
      linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have h12 : ((ContinuousLinearMap.fst ℝ E2 E2).prod (fderiv ℝ (expC β x₀) (q.1, v)) -
      (ContinuousLinearMap.fst ℝ E2 E2).prod (fderiv ℝ (expC β₀ x₀) (q.1, v₀))) w =
        (0, (fderiv ℝ (expC β x₀) (q.1, v) - fderiv ℝ (expC β₀ x₀) (q.1, v₀)) w) := by
      ext <;> simp
    rw [h12, Prod.norm_def]
    refine max_le (by simpa using by positivity) ?_
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h7 (norm_nonneg _))
  have hlog : ∀ β' ∈ 𝒰, q ∈ logDom β' x₀ U R → fderiv ℝ (logC β' x₀) q =
      (ContinuousLinearMap.snd ℝ E2 E2).comp (fderiv ℝ (fun q ↦ (q.1, logC β' x₀ q)) q) := by
    intro β' hβ' hq'
    have L' := H.logChart_single hβ' H.radius_pos le_rfl
    have h13 : DifferentiableAt ℝ (logC β' x₀) q :=
      (contDiffAt_logC β' x₀ (L'.target hq'.1) hq'.2.1 (hq'.2.2.trans_le (L'.le_injRad ()))
        ).differentiableAt (by simp)
    exact ((ContinuousLinearMap.snd ℝ E2 E2).hasFDerivAt.comp q
      (differentiableAt_fst.prodMk h13).hasFDerivAt).fderiv
  rw [hlog β hβ hq, hlog β₀ (mem_of_mem_nhds H.nhds) hq₀, ← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (ContinuousLinearMap.norm_snd_le ℝ E2 E2)).trans (h5.trans ?_))
  have h14 : δ ≤ ε / (M * M * (1 + 2 * C)) := (min_le_right _ _).trans (min_le_right _ _)
  calc _ ≤ M * (ε / (M * M * (1 + 2 * C)) * (1 + 2 * C)) * M := by
        gcongr
        exact h6.trans (by gcongr)
    _ = ε := by field_simp

/-- **The normal coordinates are close in `C¹`.** -/
theorem eventually_normalCoord_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝 β₀, ∀ q : E2 × E2, q.swap ∈ logDom β x₀ U R → q.swap ∈ logDom β₀ x₀ U R →
      ‖normalCoordChart β x₀ q - normalCoordChart β₀ x₀ q‖ ≤ ε ∧
      ‖fderiv ℝ (normalCoordChart β x₀) q - fderiv ℝ (normalCoordChart β₀ x₀) q‖ ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := H.exists_expC_bounds
  obtain ⟨c, hc, C₁, hell⟩ := H.elliptic
  have hβ₀ := mem_of_mem_nhds H.nhds
  have L₀ := H.logChart_single hβ₀ H.radius_pos le_rfl
  obtain ⟨B, hB⟩ := H.isCompact.exists_bound_of_continuousOn
    (f := fderiv ℝ (chartG β₀ x₀)) (((contDiffOn_chartG β₀ x₀).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target x₀) (by simp)).mono H.subset_target)
  set M := 1 + 2 * (1 + C) with hM
  -- `Z` is a fixed function of the metric and of the logarithm
  have hΦ : ContDiffOn ℝ ∞ (fun p : (E2 →L[ℝ] E2 →L[ℝ] ℝ) × E2 ↦ frameMap p.1 p.2)
      (frameDom ×ˢ univ) := fun p hp ↦
    ((contDiffOn_frameMap.contDiffAt (isOpen_frameDom.mem_nhds hp.1)).comp p contDiffAt_fst
      |>.clm_apply contDiffAt_snd).contDiffWithinAt
  obtain ⟨δ, hδ, h⟩ := exists_close_comp_C1 (E := E2 × E2) (isOpen_frameDom.prod isOpen_univ) hΦ
    ((isCompact_ellSet c C₁).prod (isCompact_closedBall (0 : E2) ρ))
    (prod_mono (fun A hA ↦ mem_frameDom_of_mem_ellSet hc hA) (subset_univ _)) (max B M) hε
  filter_upwards [H.nhds, H.eventually_logC_close hδ,
    eventually_jet_close β₀ x₀ H.isCompact H.subset_target hδ] with β hβ hlog hjet q hq hq₀
  have L := H.logChart_single hβ H.radius_pos le_rfl
  have hqU : q.2 ∈ U := hq.1
  have hqt := H.subset_target (H.subset hqU)
  have hG : ∀ β' : Metric S, HasFDerivAt (fun q : E2 × E2 ↦ chartG β' x₀ q.2)
      ((fderiv ℝ (chartG β' x₀) q.2).comp (.snd ℝ E2 E2)) q := fun β' ↦
    ((((contDiffOn_chartG β' x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hqt)
      ).differentiableAt (by simp)).hasFDerivAt).comp q hasFDerivAt_snd
  have hl : ∀ β' ∈ 𝒰, q.swap ∈ logDom β' x₀ U R → HasFDerivAt (fun q : E2 × E2 ↦ logC β' x₀ q.swap)
      ((fderiv ℝ (logC β' x₀) q.swap).comp ((ContinuousLinearMap.snd ℝ E2 E2).prod
        (.fst ℝ E2 E2))) q := fun β' hβ' hq' ↦ by
    have L' := H.logChart_single hβ' H.radius_pos le_rfl
    have h13 : DifferentiableAt ℝ (logC β' x₀) q.swap :=
      (contDiffAt_logC β' x₀ (L'.target hq'.1) hq'.2.1 (hq'.2.2.trans_le (L'.le_injRad ()))
        ).differentiableAt (by simp)
    exact h13.hasFDerivAt.comp q (hasFDerivAt_snd.prodMk hasFDerivAt_fst)
  have hsw : ‖(ContinuousLinearMap.snd ℝ E2 E2).prod (.fst ℝ E2 E2)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      rw [one_mul]
      exact max_le (norm_snd_le w) (norm_fst_le w)
  have key := h (fun q : E2 × E2 ↦ (chartG β x₀ q.2, logC β x₀ q.swap))
    (fun q : E2 × E2 ↦ (chartG β₀ x₀ q.2, logC β₀ x₀ q.swap)) q
    ((hG β).prodMk (hl β hβ hq)).differentiableAt
    ((hG β₀).prodMk (hl β₀ hβ₀ hq₀)).differentiableAt
    ⟨hell β₀ hβ₀ _ (H.subset hqU), Metric.ball_subset_closedBall (L₀.logC_mem (i := ()) hq₀)⟩ ?_ ?_ ?_
  · have e : ∀ β' : Metric S, normalCoordChart β' x₀ =
        fun q : E2 × E2 ↦ frameMap (chartG β' x₀ q.2) (logC β' x₀ q.swap) := fun β' ↦ by
      funext q'
      exact normalCoordChart_eq β' x₀ q'
    rw [e β, e β₀]
    exact key
  · rw [((hG β₀).prodMk (hl β₀ hβ₀ hq₀)).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _
      ((norm_nonneg _).trans ((hB _ (H.subset hqU)).trans (le_max_left B M))) fun w ↦ ?_
    refine max_le ?_ ?_
    · refine (ContinuousLinearMap.le_opNorm (fderiv ℝ (chartG β₀ x₀) q.2) w.2).trans ?_
      exact mul_le_mul ((hB _ (H.subset hqU)).trans (le_max_left _ _)) (norm_snd_le w)
        (norm_nonneg _) ((norm_nonneg _).trans ((hB _ (H.subset hqU)).trans (le_max_left B M)))
    · have h1 : ‖fderiv ℝ (logC β₀ x₀) q.swap‖ ≤ M := by
        have h2 := (H.exists_inverse_fderiv hβ₀ hq₀ hC0
          (hC _ hq₀.1 _ (L₀.logC_mem (i := ()) hq₀)).1).1
        have h13 : DifferentiableAt ℝ (logC β₀ x₀) q.swap :=
          (contDiffAt_logC β₀ x₀ (L₀.target hq₀.1) hq₀.2.1 (hq₀.2.2.trans_le (L₀.le_injRad ()))
            ).differentiableAt (by simp)
        have h3 : fderiv ℝ (logC β₀ x₀) q.swap = (ContinuousLinearMap.snd ℝ E2 E2).comp
            (fderiv ℝ (fun q ↦ (q.1, logC β₀ x₀ q)) q.swap) :=
          ((ContinuousLinearMap.snd ℝ E2 E2).hasFDerivAt.comp q.swap
            (differentiableAt_fst.prodMk h13).hasFDerivAt).fderiv
        rw [h3]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left
          (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ E2 E2)).trans h2)
      refine (ContinuousLinearMap.le_opNorm (fderiv ℝ (logC β₀ x₀) q.swap) (w.2, w.1)).trans ?_
      refine mul_le_mul (h1.trans (le_max_right _ _)) (max_le (norm_snd_le w) (norm_fst_le w))
        (norm_nonneg _) ((norm_nonneg _).trans (h1.trans (le_max_right B M)))
  · exact max_le ((le_max_left _ _).trans (hjet q.2 (H.subset hqU)).1) (hlog q.swap hq hq₀).1
  · rw [((hG β).prodMk (hl β hβ hq)).fderiv, ((hG β₀).prodMk (hl β₀ hβ₀ hq₀)).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun w ↦ ?_
    refine max_le ?_ ?_
    · have h2 : ‖fderiv ℝ (chartG β x₀) q.2 - fderiv ℝ (chartG β₀ x₀) q.2‖ ≤ δ :=
        (le_max_right _ _).trans (hjet q.2 (H.subset hqU)).1
      refine (ContinuousLinearMap.le_opNorm (fderiv ℝ (chartG β x₀) q.2 -
        fderiv ℝ (chartG β₀ x₀) q.2) w.2).trans ?_
      exact mul_le_mul h2 (norm_snd_le w) (norm_nonneg _) hδ.le
    · refine (ContinuousLinearMap.le_opNorm (fderiv ℝ (logC β x₀) q.swap -
        fderiv ℝ (logC β₀ x₀) q.swap) (w.2, w.1)).trans ?_
      exact mul_le_mul (hlog q.swap hq hq₀).2 (max_le (norm_snd_le w) (norm_fst_le w))
        (norm_nonneg _) hδ.le

end UniformChart

end HearSurface
