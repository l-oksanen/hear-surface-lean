module

public import Solution.HearSurface.LocalTests.BandExtension

/-!
# Patches for the frequency exclusions

A smooth partition of unity on small patches with the local Fourier representation of Lemma 25
(`HearSurface.exists_band_patches`), the sum over the patches of the first multiplier
(`HearSurface.formML_sum`), and the approximation of a tuple of momenta by a tuple with sum zero
(`HearSurface.exists_closed_tuple_near`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **A tuple of momenta with a small sum is near a tuple with sum zero.** The lengths of the momenta
are near compact sets. -/
theorem exists_closed_tuple_near {n : ℕ} {Is : Fin n → Set ℝ} (hIs : ∀ i, IsCompact (Is i))
    (hne : ∀ i, (Is i).Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ θ : Fin n → E2, (∀ i, ‖θ i‖ ∈ enlarge (Is i) η) → ‖∑ i, θ i‖ ≤ η →
      ∃ θ' : Fin n → E2, (∀ i, ‖θ' i‖ ∈ Is i) ∧ ∑ i, θ' i = 0 ∧ ∀ i, ‖θ i - θ' i‖ ≤ r := by
  set Z : Set (Fin n → E2) := {θ | (∀ i, ‖θ i‖ ∈ Is i) ∧ ∑ i, θ i = 0}
  set A : ℕ → Set (Fin n → E2) := fun k ↦
    {θ | (∀ i, Metric.infDist ‖θ i‖ (Is i) ≤ 1 / (k + 1)) ∧ ‖∑ i, θ i‖ ≤ 1 / (k + 1)}
  have hAc : ∀ k, IsClosed (A k) := fun k ↦ by
    change IsClosed ({θ : Fin n → E2 | ∀ i, Metric.infDist ‖θ i‖ (Is i) ≤ 1 / (k + 1)} ∩
      {θ | ‖∑ i, θ i‖ ≤ 1 / (k + 1)})
    refine IsClosed.inter ?_ (isClosed_le (f := fun θ : Fin n → E2 ↦ ‖∑ i, θ i‖)
      (continuous_finsetSum _ fun i _ ↦ continuous_apply i).norm continuous_const)
    have : {θ : Fin n → E2 | ∀ i, Metric.infDist ‖θ i‖ (Is i) ≤ 1 / (k + 1)} =
        ⋂ i, {θ | Metric.infDist ‖θ i‖ (Is i) ≤ 1 / (k + 1)} := by ext; simp
    change IsClosed {θ : Fin n → E2 | ∀ i, Metric.infDist ‖θ i‖ (Is i) ≤ 1 / (k + 1)}
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le
      ((Metric.continuous_infDist_pt _).comp (continuous_apply i).norm) continuous_const
  choose M hM using fun i ↦ (hIs i).isBounded.subset_closedBall 0
  have hAb : ∀ k, A k ⊆ Metric.closedBall 0 (∑ i, (|M i| + 1)) := fun k θ hθ ↦ by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ by positivity)]
    intro i
    obtain ⟨p, hp, hd⟩ := (hIs i).exists_infDist_eq_dist (hne i) ‖θ i‖
    have h1 := hθ.1 i
    rw [hd, Real.dist_eq] at h1
    have h2 := hM i hp
    rw [Metric.mem_closedBall, dist_zero_right] at h2
    have h3 : (1 : ℝ) / (k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
    have h4 : ‖θ i‖ ≤ |M i| + 1 := by
      have := (abs_le.1 (h1.trans h3)).2
      have := (le_abs_self p).trans (h2.trans (le_abs_self (M i)))
      linarith
    exact h4.trans (Finset.single_le_sum (f := fun i ↦ |M i| + 1) (fun i _ ↦ by positivity)
      (Finset.mem_univ i))
  have hAk : ∀ k, IsCompact (A k) := fun k ↦
    (isCompact_closedBall _ _).of_isClosed_subset (hAc k) (hAb k)
  have hanti : ∀ k l, k ≤ l → A l ⊆ A k := fun k l hkl θ hθ ↦ by
    have h1 : (1 : ℝ) / (l + 1) ≤ 1 / (k + 1) := by gcongr
    exact ⟨fun i ↦ (hθ.1 i).trans h1, hθ.2.trans h1⟩
  have hlim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hZ : ⋂ k, A k ⊆ Metric.thickening r Z := fun θ hθ ↦ by
    rw [mem_iInter] at hθ
    refine Metric.self_subset_thickening hr Z ⟨fun i ↦ ?_, ?_⟩
    · have h1 : Metric.infDist ‖θ i‖ (Is i) ≤ 0 := ge_of_tendsto' hlim fun k ↦ (hθ k).1 i
      exact ((hIs i).isClosed.mem_iff_infDist_zero (hne i)).2 (le_antisymm h1 Metric.infDist_nonneg)
    · exact norm_le_zero_iff.1 (ge_of_tendsto' hlim fun k ↦ (hθ k).2)
  obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact (V := A)
    (directed_of_isDirected_le fun k l hkl ↦ hanti k l hkl) hAk
    (U := Metric.thickening r Z) (mem_nhdsSet_iff_forall.2 fun θ hθ ↦
      Metric.isOpen_thickening.mem_nhds (hZ hθ))
  refine ⟨1 / (k + 1), by positivity, fun θ h1 h2 ↦ ?_⟩
  obtain ⟨θ', hθ', hd⟩ := Metric.mem_thickening_iff.1 (hk ⟨fun i ↦ (h1 i).2.le, h2⟩)
  refine ⟨θ', hθ'.1, hθ'.2, fun i ↦ ?_⟩
  rw [dist_eq_norm] at hd
  exact (norm_le_pi_norm (θ - θ') i).trans hd.le

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The integral of the absolute value is the `L¹` norm. -/
theorem integral_norm_eq_lpNorm (g : Metric X) {w : X → ℂ}
    (hw : AEStronglyMeasurable (fun x : WithMetric g ↦ w x.ofWithMetric) (vol g)) :
    ∫ x : WithMetric g, ‖w x.ofWithMetric‖ ∂(vol g) = lpNorm g 1 w := by
  rw [lpNorm, eLpNorm_one_eq_lintegral_eNorm, integral_norm_eq_lintegral_eNorm hw]
  exact hw

/-- The Cauchy–Schwarz inequality for the `L¹` norm. -/
theorem lpNorm_one_le_two (g : Metric X) {v : X → ℂ} (hv : Continuous v) :
    lpNorm g 1 v ≤ √(area g) * lpNorm g 2 v := by
  have hv2 := memLp_continuous g hv
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := vol g)
    (by norm_num) hv2.aestronglyMeasurable
  have hfin : vol g univ ≠ ⊤ := measure_ne_top _ _
  have e : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [e] at h
  rw [lpNorm, lpNorm]
  calc (eLpNorm (fun x : WithMetric g ↦ v x.ofWithMetric) 1 (vol g)).toReal
      ≤ (eLpNorm (fun x : WithMetric g ↦ v x.ofWithMetric) 2 (vol g) *
          vol g univ ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hv2.eLpNorm_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)) h
    _ = _ := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, mul_comm]
        rfl

/-- **The cyclic sum is additive in the first multiplier.** -/
theorem formML_sum {b : ℝ} {G γ : ℝ → ℂ} (hw : HeatWeight b G γ) (g : Metric X) {h : ℝ} (hh : 0 < h)
    (m : ℕ) {T : Type*} (S : Finset T) {w : T → X → ℂ}
    (hwb : ∀ a, MemLp (fun x : WithMetric g ↦ w a x.ofWithMetric) ∞ (vol g)) (v : Fin m → C(X, ℂ)) :
    formML hw g hh m (fun x ↦ ∑ a ∈ S, w a x) v = ∑ a ∈ S, formML hw g hh m (w a) v := by
  classical
  have h1 : mulOp g (fun x ↦ ∑ a ∈ S, w a x) = ∑ a ∈ S, mulOp g (w a) := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    have hs : MemLp (fun x : WithMetric g ↦ ∑ a ∈ S, w a x.ofWithMetric) ∞ (vol g) :=
      memLp_finsetSum S fun a _ ↦ hwb a
    rw [_root_.sum_apply]
    have h2 : ∀ᵐ x ∂(vol g), ∀ a ∈ S, (mulOp g (w a) u : WithMetric g → ℂ) x =
        w a x.ofWithMetric * u x := by
      rw [eventually_all_finset]
      exact fun a _ ↦ mulOp_ae_eq g (hwb a) u
    filter_upwards [mulOp_ae_eq g (v := fun x ↦ ∑ a ∈ S, w a x) hs u, h2,
      Lp.coeFn_finsetSum S fun a ↦ mulOp g (w a) u] with x h3 h4 h5
    rw [h3, h5, Finset.sum_apply, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun a ha ↦ h4 a ha).symm
  simp only [formML_apply, ← Finset.mul_sum]
  congr 1
  have h2 := congrArg (fun T : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m ↦ L2C g →L[ℂ] L2C g) ℂ ↦
    T fun j ↦ mulOp g (v j)) (map_sum (cyclicML hw g hh
      (Nat.succ_le_succ (Nat.zero_le m))).curryLeft (fun a ↦ mulOp g (w a)) S)
  rw [h1]
  refine Eq.trans h2 ?_
  simp only [_root_.sum_apply]
  rfl

/-- The data of a patch: a smooth cutoff `ψ` in a chart with the local Fourier representation of
Lemma 25 for the frequency sets, and a smooth function `ρ` with support in the compact set `Kw` on
which `ψ = 1`. -/
structure BandPatch {ι : Type} (β : ι → Metric X) (h : ι → ℝ) {n : ℕ} (Is : Fin n → Set ℝ) (ε : ℝ)
    (x₀ : X) (U : Set E2) (ψ : E2 → ℝ) (Kw : Set E2) (ρ : X → ℝ) : Prop where
  subset_target : U ⊆ (extChartAt (𝓡 2) x₀).target
  contDiff : ContDiff ℝ ∞ ψ
  mem_Icc : ∀ y, ψ y ∈ Icc (0 : ℝ) 1
  hasCompactSupport : HasCompactSupport ψ
  tsupport_subset : tsupport ψ ⊆ U
  isCompact : IsCompact Kw
  nonempty : Kw.Nonempty
  subset : Kw ⊆ U
  eventuallyEq : ∀ y ∈ Kw, ψ =ᶠ[𝓝 y] fun _ ↦ 1
  rep : ∀ j, HasLocalFourier β h (Is j) ε x₀ U ψ
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ
  rho_mem : ∀ x, ρ x ∈ Icc (0 : ℝ) 1
  mem_chartSet : ∀ x, ρ x ≠ 0 → x ∈ chartSet x₀ Kw

/-- **A partition of unity on small patches.** -/
theorem exists_band_patches {ι : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ}
    (hσ : σ = 0 ∨ σ = 2 / 5) (hβ : IsBackground σ β h) {n : ℕ} {Is : Fin n → Set ℝ}
    (hIs : ∀ j, IsCompact (Is j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset X) (U Kw : T → Set E2) (ψ : T → E2 → ℝ) (ρ : T → X → ℝ),
      (∀ a : T, BandPatch β h Is ε (a : X) (U a) (ψ a) (Kw a) (ρ a)) ∧ ∀ x, ∑ a, ρ a x = 1 := by
  classical
  -- a patch about every point
  have hpatch : ∀ x₀ : X, ∃ s > 0, Metric.ball (extChartAt (𝓡 2) x₀ x₀) s ⊆
      (extChartAt (𝓡 2) x₀).target ∧ ∀ j, ∀ ψ : E2 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Metric.ball (extChartAt (𝓡 2) x₀ x₀) s →
        HasLocalFourier β h (Is j) ε x₀ (Metric.ball (extChartAt (𝓡 2) x₀ x₀) s) ψ := by
    intro x₀
    obtain ⟨s₀, hs₀, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds (mem_extChartAt_target x₀))
    choose r hr hrep using fun j ↦ lemma25_local_fourier hσ hβ (Is j) (hIs j)
      (ε := ε) hε x₀ (isCompact_closedBall _ s₀) hsub
    obtain ⟨s, hs, hle⟩ : ∃ s > 0, ∀ j, s ≤ r j := by
      rcases isEmpty_or_nonempty (Fin n) with hk | hk
      · exact ⟨1, one_pos, fun j ↦ (IsEmpty.false j).elim⟩
      · obtain ⟨j₁, hj₁⟩ := Finite.exists_min r
        exact ⟨r j₁, hr j₁, hj₁⟩
    have h1 : Metric.ball (extChartAt (𝓡 2) x₀ x₀) (min s s₀) ⊆
        Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) s₀ :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans Metric.ball_subset_closedBall
    exact ⟨min s s₀, lt_min hs hs₀, h1.trans hsub, fun j ψ hψ hψc hψU ↦
      hrep j _ _ Metric.isOpen_ball
        (Metric.ball_subset_ball ((min_le_left _ _).trans (hle j))) h1 ψ hψ hψc hψU⟩
  choose s hs hst hloc using hpatch
  have hcut : ∀ x₀ : X, ∃ ψ : E2 → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, ψ y ∈ Icc (0 : ℝ) 1) ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.ball (extChartAt (𝓡 2) x₀ x₀) (s x₀) ∧
        ∀ z ∈ Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) (s x₀ / 2), ψ =ᶠ[𝓝 z] fun _ ↦ 1 := fun x₀ ↦ by
    obtain ⟨ψ, h1, h0, h2, h3, h4⟩ :=
      (isCompact_closedBall (extChartAt (𝓡 2) x₀ x₀) (s x₀ / 2)).exists_contDiff_cutoff_eventuallyEq_one
        Metric.isOpen_ball (Metric.closedBall_subset_ball (half_lt_self (hs x₀)))
    exact ⟨ψ, h1, fun y ↦ h0 (mem_range_self y), h3, h4, h2⟩
  choose ψ hψ hψ01 hψc hψU hψ1 using hcut
  set W : X → Set X := fun x₀ ↦ (extChartAt (𝓡 2) x₀).source ∩
    extChartAt (𝓡 2) x₀ ⁻¹' Metric.ball (extChartAt (𝓡 2) x₀ x₀) (s x₀ / 2)
  have hWo : ∀ x₀, IsOpen (W x₀) := fun x₀ ↦ isOpen_extChartAt_preimage' x₀ Metric.isOpen_ball
  have hWm : ∀ x₀, x₀ ∈ W x₀ := fun x₀ ↦
    ⟨mem_extChartAt_source x₀, Metric.mem_ball_self (half_pos (hs x₀))⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover W hWo
    fun x _ ↦ mem_iUnion.2 ⟨x, hWm x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) (s := (univ : Set X))
    isClosed_univ (fun a : T ↦ W a) (fun a ↦ hWo a) (by simpa [iUnion_subtype] using hT)
  refine ⟨T, fun a ↦ Metric.ball (extChartAt (𝓡 2) (a : X) a) (s a),
    fun a ↦ Metric.closedBall (extChartAt (𝓡 2) (a : X) a) (s a / 2), fun a ↦ ψ a, fun a ↦ f a,
    fun a ↦ ⟨hst a, hψ a, hψ01 a, hψc a, hψU a, isCompact_closedBall _ _,
      ⟨_, Metric.mem_closedBall_self (half_pos (hs a)).le⟩,
      Metric.closedBall_subset_ball (half_lt_self (hs a)), hψ1 a,
      fun j ↦ hloc a j (ψ a) (hψ a) (hψc a) (hψU a), (f a).contMDiff,
      fun x ↦ ⟨f.nonneg a x, f.le_one a x⟩, fun x hx ↦ ?_⟩, fun x ↦ ?_⟩
  · have h1 : x ∈ W a := hf a (subset_tsupport _ hx)
    exact ⟨h1.1, Metric.ball_subset_closedBall h1.2⟩
  · have h2 := f.sum_eq_one (mem_univ x)
    rwa [finsum_eq_sum_of_fintype] at h2

section Patch

variable {ι : Type} {β : ι → Metric X} {h : ι → ℝ} {n : ℕ} {Is : Fin n → Set ℝ} {ε : ℝ}
  {x₀ : X} {U : Set E2} {ψ : E2 → ℝ} {Kw : Set E2} {ρ : X → ℝ}

/-- The function `ρ` of a patch in the chart. -/
theorem BandPatch.amplitude (hP : BandPatch β h Is ε x₀ U ψ Kw ρ) :
    ∃ a₀ : E2 → ℂ, ContDiff ℝ ∞ a₀ ∧ (∀ y, y ∉ Kw → a₀ y = 0) ∧ (∀ y, ‖a₀ y‖ ≤ 1) ∧
      ∀ x ∈ chartSet x₀ Kw, a₀ (extChartAt (𝓡 2) x₀ x) = ρ x := by
  have hψt := hP.tsupport_subset.trans hP.subset_target
  have hρC : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x ↦ (ρ x : ℂ) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hP.contMDiff
  refine ⟨localize x₀ ψ fun x ↦ (ρ x : ℂ), contDiff_localize hP.contDiff hψt hρC,
    fun y hy ↦ ?_, fun y ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [localize]
    by_cases h0 : ψ y = 0
    · rw [h0]; simp
    · have hyt := hψt (subset_tsupport _ h0)
      have h1 : ρ ((extChartAt (𝓡 2) x₀).symm y) = 0 := by
        by_contra h1
        have h2 := (hP.mem_chartSet _ h1).2
        rw [(extChartAt (𝓡 2) x₀).right_inv hyt] at h2
        exact hy h2
      simp only [inChart, h1, Complex.ofReal_zero, mul_zero]
  · simp only [localize, inChart]
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (hP.mem_Icc y).1 (hP.rho_mem _).1)]
    exact (mul_le_of_le_one_left (hP.rho_mem _).1 (hP.mem_Icc y).2).trans (hP.rho_mem _).2
  · simp only [localize, inChart]
    rw [(hP.eventuallyEq _ hx.2).self_of_nhds, (extChartAt (𝓡 2) x₀).left_inv hx.1]
    simp

/-- The momenta of a patch are bounded. -/
theorem BandPatch.exists_theta_le {σ : ℝ} (hσ : 0 ≤ σ) (hβ : IsBackground σ β h)
    (hP : BandPatch β h Is ε x₀ U ψ Kw ρ) (hIs : ∀ j, IsCompact (Is j))
    (hne : ∀ j, (Is j).Nonempty) : ∃ Θ, 0 ≤ Θ ∧ ∀ i j θ,
      (∀ z ∈ U, covNorm (β i) x₀ z θ ∈ enlarge (Is j) ε) → ‖θ‖ ≤ Θ := by
  obtain ⟨c, hc, _, _, hcb⟩ := exists_covNorm_bounds hσ hβ hP.isCompact
    (hP.subset.trans hP.subset_target)
  choose M hM using fun i ↦ (hIs i).isBounded.subset_closedBall 0
  refine ⟨(∑ j, (|M j| + |ε|)) / c, div_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity) hc.le,
    fun i j θ hθ ↦ ?_⟩
  obtain ⟨z, hz⟩ := hP.nonempty
  have h1 := hθ z (hP.subset hz)
  obtain ⟨p, hp, hd⟩ := (hIs j).exists_infDist_eq_dist (hne j) (covNorm (β i) x₀ z θ)
  have h2 := h1.2
  rw [hd, Real.dist_eq] at h2
  have h3 := hM j hp
  rw [Metric.mem_closedBall, dist_zero_right] at h3
  have h4 := (abs_lt.1 h2).2
  have h5 := (le_abs_self p).trans (h3.trans (le_abs_self (M j)))
  have h6 : |M j| + |ε| ≤ ∑ j, (|M j| + |ε|) :=
    Finset.single_le_sum (f := fun j ↦ |M j| + |ε|) (fun j _ ↦ by positivity) (Finset.mem_univ j)
  rw [le_div_iff₀' hc]
  have h7 := (hcb i z hz θ).1
  linarith [le_abs_self ε]

end Patch

end HearSurface
