module

public import Solution.HearSurface.Kernels.CoordBounds
public import Solution.HearSurface.Kernels.WaveDecay

/-!
# The length of a covector in a chart

The length `|θ|_z = covNorm g x₀ z θ` of a covector is the square root of
`∑ b^{ij}(z) θ_i θ_j` (`covNorm_sq`). In suitable linear coordinates of the covectors it is the
Euclidean length (`exists_covFrame`). Along a family of metrics with the bounds (16) it is
comparable to `‖θ‖` (`exists_covNorm_bounds`) and is Lipschitz in the point
(`exists_abs_covNorm_sub_le`), uniformly on compact subsets of the chart target.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The chart metric is positive definite on the chart target. -/
theorem exists_chartG_ge (g : Metric X) (x₀ : X) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ chartG g x₀ z v v := by
  obtain ⟨c, hc, h⟩ := exists_pos_mul_sq_le_chartMetric g x₀ (isCompact_singleton (x := z))
    (singleton_subset_iff.2 hz)
  exact ⟨c, hc, fun v ↦ h z rfl v⟩

/-- The vector `v` dual to `θ`: `G(z) v = ⟪θ, ·⟫`. -/
def covDual (g : Metric X) (x₀ : X) (z θ : E2) : E2 :=
  (chartG g x₀ z).inverse (innerSL ℝ θ)

theorem chartG_covDual (g : Metric X) (x₀ : X) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (θ w : E2) : chartG g x₀ z (covDual g x₀ z θ) w = ⟪θ, w⟫_ℝ := by
  obtain ⟨e, he⟩ := isInvertible_chartG g x₀ hz
  rw [covDual, ← he, ContinuousLinearMap.inverse_equiv]
  change (e (e.symm (innerSL ℝ θ))) w = _
  rw [e.apply_symm_apply]
  rfl

theorem covSq_eq_inner (g : Metric X) (x₀ : X) (z θ : E2) :
    covSq g x₀ θ z = ⟪θ, covDual g x₀ z θ⟫_ℝ := by
  have h1 : innerSL ℝ θ = ∑ j, θ j • (EuclideanSpace.proj j : E2 →L[ℝ] ℝ) := by
    ext v
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [covDual, h1, map_sum]
  simp only [covSq, lapCoeff2, map_smul, PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring

/-- **The length of a covector**: `|θ|_z² = ∑ b^{ij}(z) θ_i θ_j`. -/
theorem covNorm_sq (g : Metric X) (x₀ : X) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (θ : E2) : covNorm g x₀ z θ ^ 2 = covSq g x₀ θ z ∧ 0 ≤ covNorm g x₀ z θ := by
  obtain ⟨c, hc, hell⟩ := exists_chartG_ge g x₀ hz
  set G := chartG g x₀ z
  set v := covDual g x₀ z θ
  have hG : ∀ w, G v w = ⟪θ, w⟫_ℝ := chartG_covDual g x₀ hz θ
  have hpos : ∀ w, 0 ≤ G w w := fun w ↦ (by positivity : 0 ≤ c * ‖w‖ ^ 2).trans (hell w)
  have hsq : covSq g x₀ θ z = G v v := by rw [covSq_eq_inner, hG]
  set q := G v v
  have hq : 0 ≤ q := hpos v
  -- the inequality of Cauchy and Schwarz
  have hCS : ∀ w, G v w ^ 2 ≤ q * G w w := fun w ↦ by
    have h1 : ∀ t : ℝ, 0 ≤ q * (t * t) + 2 * G v w * t + G w w := fun t ↦ by
      have h2 := hpos (t • v + w)
      have h3 : G w v = G v w := chartG_symm g x₀ hz w v
      have h4 : G (t • v + w) (t • v + w) = t * (t * G v v + G v w) + (t * G w v + G w w) := by
        rw [map_add G, map_smul G]
        change t * G v (t • v + w) + G w (t • v + w) = _
        rw [map_add (G v), map_smul (G v), map_add (G w), map_smul (G w)]
        rfl
      rw [h4, h3] at h2
      refine h2.trans (le_of_eq ?_)
      change t * (t * q + G v w) + (t * G v w + G w w) = _
      ring
    have := discrim_le_zero h1
    rw [discrim] at this
    nlinarith
  have hle : ∀ w, G w w ≤ 1 → |⟪θ, w⟫_ℝ| ≤ √q := fun w hw ↦ by
    rw [← hG]
    refine Real.abs_le_sqrt ((hCS w).trans ?_)
    nlinarith
  have hS : covNorm g x₀ z θ = √q := by
    refine le_antisymm (csSup_le ⟨0, 0, by simp, by simp⟩ ?_) ?_
    · rintro r ⟨w, hw, rfl⟩
      exact hle w hw
    · refine le_csSup ⟨√q, by rintro r ⟨w, hw, rfl⟩; exact hle w hw⟩ ?_
      rcases hq.eq_or_lt with h0 | h0
      · exact ⟨0, by simp, by rw [← h0]; simp⟩
      · have hs : 0 < √q := Real.sqrt_pos.2 h0
        refine ⟨(√q)⁻¹ • v, ?_, ?_⟩
        · change G ((√q)⁻¹ • v) ((√q)⁻¹ • v) ≤ 1
          rw [map_smul, map_smul]
          change (√q)⁻¹ * ((√q)⁻¹ * q) ≤ 1
          rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hq, inv_mul_cancel₀ h0.ne']
        · rw [real_inner_smul_right, ← hG]
          change √q = |(√q)⁻¹ * q|
          rw [abs_of_nonneg (by positivity)]
          rw [eq_inv_mul_iff_mul_eq₀ hs.ne', Real.mul_self_sqrt hq]
  rw [hS, hsq]
  exact ⟨Real.sq_sqrt hq, Real.sqrt_nonneg _⟩

theorem covNorm_nonneg (g : Metric X) (x₀ : X) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (θ : E2) : 0 ≤ covNorm g x₀ z θ :=
  (covNorm_sq g x₀ hz θ).2

/-- The square of the length is bounded below if the chart metric is bounded. -/
theorem covNorm_bounds_of {g : Metric X} {x₀ : X} {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) {c M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hell : ∀ v, c * ‖v‖ ^ 2 ≤ chartG g x₀ z v v)
    (hbd : ∀ v w, |chartG g x₀ z v w| ≤ M * ‖v‖ * ‖w‖) (θ : E2) :
    c / M ^ 2 * ‖θ‖ ^ 2 ≤ covNorm g x₀ z θ ^ 2 ∧ covNorm g x₀ z θ ^ 2 ≤ c⁻¹ * ‖θ‖ ^ 2 := by
  rw [(covNorm_sq g x₀ hz θ).1, covSq_eq_inner]
  set v := covDual g x₀ z θ
  have hG : ∀ w, chartG g x₀ z v w = ⟪θ, w⟫_ℝ := chartG_covDual g x₀ hz θ
  have h1 := hell v
  rw [hG] at h1
  have h2 : ⟪θ, v⟫_ℝ ≤ ‖θ‖ * ‖v‖ := real_inner_le_norm θ v
  have h3 : ‖θ‖ ≤ M * ‖v‖ := by
    have h4 := hbd v θ
    rw [hG, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h4
    rcases (norm_nonneg θ).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right h4 h0
  constructor
  · refine le_trans ?_ h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : ‖θ‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by gcongr
    calc c * ‖θ‖ ^ 2 ≤ c * (M * ‖v‖) ^ 2 := by gcongr
      _ = _ := by ring
  · have h5 : c * ‖v‖ ≤ ‖θ‖ := by
      rcases (norm_nonneg v).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]; exact norm_nonneg _
      · refine le_of_mul_le_mul_right ?_ h0
        calc c * ‖v‖ * ‖v‖ = c * ‖v‖ ^ 2 := by ring
          _ ≤ _ := h1.trans h2
    have h6 : ‖v‖ ≤ c⁻¹ * ‖θ‖ := by rwa [← div_eq_inv_mul, le_div_iff₀' hc]
    calc ⟪θ, v⟫_ℝ ≤ ‖θ‖ * (c⁻¹ * ‖θ‖) := h2.trans (by gcongr)
      _ = _ := by ring

/-- **Orthonormal coordinates of the covectors**: at every point of the chart target there is a
linear isomorphism `S` with `|θ|_z = ‖S θ‖`. -/
theorem exists_covFrame (g : Metric X) (x₀ : X) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    ∃ S : E2 ≃ₗ[ℝ] E2, ∀ θ, covNorm g x₀ z θ = ‖S θ‖ := by
  obtain ⟨c, hc, hell⟩ := exists_chartG_ge g x₀ hz
  set M := ‖chartG g x₀ z‖ + 1
  have hM : 0 < M := by positivity
  have hlow : ∀ θ, c / M ^ 2 * ‖θ‖ ^ 2 ≤ covSq g x₀ θ z := fun θ ↦ by
    rw [← (covNorm_sq g x₀ hz θ).1]
    refine (covNorm_bounds_of hz hc hM hell (fun v w ↦ ?_) θ).1
    refine ((chartG g x₀ z).le_opNorm₂ v w).trans ?_
    gcongr
    simp [M]
  set p := lapCoeff2 g x₀ 0 0 z
  set q := (lapCoeff2 g x₀ 0 1 z + lapCoeff2 g x₀ 1 0 z) / 2
  set r := lapCoeff2 g x₀ 1 1 z
  have hform : ∀ θ, covSq g x₀ θ z = p * θ 0 ^ 2 + 2 * q * (θ 0 * θ 1) + r * θ 1 ^ 2 := fun θ ↦ by
    simp only [covSq, Fin.sum_univ_two, p, q, r]; ring
  have hκ : 0 < c / M ^ 2 := by positivity
  have hn : ∀ θ : E2, ‖θ‖ ^ 2 = θ 0 ^ 2 + θ 1 ^ 2 := fun θ ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hp : 0 < p := by
    have := hlow (WithLp.toLp 2 ![1, 0])
    rw [hform, hn] at this
    simp at this
    linarith
  have hr : 0 < r - q ^ 2 / p := by
    have := hlow (WithLp.toLp 2 ![-q / p, 1])
    rw [hform, hn] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    have h1 : p * (-q / p) ^ 2 + 2 * q * (-q / p * 1) + r * 1 ^ 2 = r - q ^ 2 / p := by
      field_simp; ring
    rw [h1] at this
    refine lt_of_lt_of_le ?_ this
    have : 0 < (-q / p) ^ 2 + 1 ^ 2 := by positivity
    positivity
  set a := √p
  set b := √(r - q ^ 2 / p)
  have ha : 0 < a := Real.sqrt_pos.2 hp
  have hb : 0 < b := Real.sqrt_pos.2 hr
  have ha2 : a ^ 2 = p := Real.sq_sqrt hp.le
  have hb2 : b ^ 2 = r - q ^ 2 / p := Real.sq_sqrt hr.le
  let S₀ : E2 →ₗ[ℝ] E2 :=
    { toFun := fun θ ↦ WithLp.toLp 2 ![a * θ 0 + q / a * θ 1, b * θ 1]
      map_add' := fun θ θ' ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun t θ ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hS : ∀ θ, ‖S₀ θ‖ ^ 2 = covSq g x₀ θ z := fun θ ↦ by
    rw [hn, hform]
    change (a * θ 0 + q / a * θ 1) ^ 2 + (b * θ 1) ^ 2 = _
    have h1 : (q / a) ^ 2 = q ^ 2 / p := by rw [div_pow, ha2]
    calc _ = a ^ 2 * θ 0 ^ 2 + 2 * (a * (q / a)) * (θ 0 * θ 1) + ((q / a) ^ 2 + b ^ 2) * θ 1 ^ 2 := by
          ring
      _ = _ := by rw [ha2, h1, hb2, mul_div_cancel₀ _ ha.ne']; ring
  have hinj : Function.Injective S₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro θ hθ
    have h1 := hS θ
    rw [hθ, norm_zero] at h1
    have h2 := hlow θ
    rw [← h1] at h2
    have h3 : ‖θ‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖θ‖]
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _)))
  refine ⟨LinearEquiv.ofInjectiveEndo S₀ hinj, fun θ ↦ ?_⟩
  rw [← sq_eq_sq₀ (covNorm_nonneg g x₀ hz θ) (norm_nonneg _), (covNorm_sq g x₀ hz θ).1,
    LinearEquiv.coe_ofInjectiveEndo, hS]

/-! ### Uniform bounds along a family -/

section Family

variable {ι : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ} {x₀ : X} {K : Set E2}

/-- **The length of a covector is comparable to its Euclidean length**, uniformly along a family
with the bounds (16) and on compact subsets of the chart target. -/
theorem exists_covNorm_bounds (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ c > 0, ∃ C > 0, ∀ i, ∀ z ∈ K, ∀ θ,
      c * ‖θ‖ ≤ covNorm (β i) x₀ z θ ∧ covNorm (β i) x₀ z θ ≤ C * ‖θ‖ := by
  have hF := hβ.chartFamily (N := 0) hσ (by exact_mod_cast le_top) x₀ hK hKt
  obtain ⟨c, hc, hell⟩ := hF.elliptic
  obtain ⟨M, hM⟩ := hF.metric.exists_bound
  set M' := |M| + 1
  have hM' : 0 < M' := by positivity
  refine ⟨√(c / M' ^ 2), Real.sqrt_pos.2 (by positivity), √c⁻¹,
    Real.sqrt_pos.2 (by positivity), fun i z hz θ ↦ ?_⟩
  have h1 := covNorm_bounds_of (hKt hz) hc hM' (hell i z hz) (fun v w ↦ by
    refine ((chartG (β i) x₀ z).le_opNorm₂ v w).trans ?_
    gcongr
    exact (hM i z hz).trans ((le_abs_self M).trans (by simp [M']))) θ
  have h0 := covNorm_nonneg (β i) x₀ (hKt hz) θ
  constructor
  · refine le_of_sq_le_sq ?_ h0
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact h1.1
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact h1.2

/-- **The length of a covector is Lipschitz in the point**, uniformly along a family with the bounds
(16) and near compact subsets of the chart target. -/
theorem exists_abs_covNorm_sub_le (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ δ > 0, ∃ L, 0 ≤ L ∧ ∀ i, ∀ z ∈ K, ∀ z' ∈ K, ‖z - z'‖ < δ → ∀ θ,
      |covNorm (β i) x₀ z θ - covNorm (β i) x₀ z' θ| ≤ L * ‖z - z'‖ * ‖θ‖ := by
  obtain ⟨δ, hδ, hδt⟩ := hK.exists_cthickening_subset_open (isOpen_extChartAt_target x₀) hKt
  have hK' : IsCompact (Metric.cthickening δ K) := hK.cthickening
  obtain ⟨c, hc, C, hC, hb⟩ := exists_covNorm_bounds hσ hβ hK hKt
  have hF := hβ.chartFamily_one (by exact_mod_cast le_top) x₀ hK' hδt
  have hD : ∀ a b, ∃ B, ∀ i, ∀ z ∈ Metric.cthickening δ K,
      ‖fderiv ℝ (lapCoeff2 (β i) x₀ a b) z‖ ≤ B := fun a b ↦ by
    obtain ⟨B, hB⟩ := (hF.lapCoeff2_wBd a b).2 1 (by norm_num)
    refine ⟨B, fun i z hz ↦ ?_⟩
    have := hB i z hz
    rwa [norm_iteratedFDeriv_one, one_pow, mul_one] at this
  choose B hB using hD
  set B' := ∑ a, ∑ b, |B a b|
  have hB' : 0 ≤ B' := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨δ, hδ, B' / c, by positivity, fun i z hz z' hz' hzz θ ↦ ?_⟩
  have hseg : segment ℝ z' z ⊆ Metric.cthickening δ K := by
    intro y hy
    refine Metric.mem_cthickening_of_dist_le y z' δ K hz' ?_
    have := norm_sub_le_of_mem_segment hy
    rw [dist_eq_norm]
    exact this.trans hzz.le
  have hcoef : ∀ a b, |lapCoeff2 (β i) x₀ a b z - lapCoeff2 (β i) x₀ a b z'| ≤
      |B a b| * ‖z - z'‖ := fun a b ↦ by
    have hd : ∀ y ∈ segment ℝ z' z, DifferentiableAt ℝ (lapCoeff2 (β i) x₀ a b) y := fun y hy ↦
      ((contDiffOn_lapCoeff2 (β i) x₀ a b).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hδt (hseg hy)))).differentiableAt (by simp)
    exact (convex_segment z' z).norm_image_sub_le_of_norm_fderiv_le hd
      (fun y hy ↦ (hB a b i y (hseg hy)).trans (le_abs_self _)) (left_mem_segment ℝ z' z)
      (right_mem_segment ℝ z' z)
  have hsq : |covSq (β i) x₀ θ z - covSq (β i) x₀ θ z'| ≤ B' * ‖z - z'‖ * ‖θ‖ ^ 2 := by
    have h1 : covSq (β i) x₀ θ z - covSq (β i) x₀ θ z' = ∑ a, ∑ b,
        (lapCoeff2 (β i) x₀ a b z - lapCoeff2 (β i) x₀ a b z') * (θ a * θ b) := by
      simp only [covSq, ← Finset.sum_sub_distrib, sub_mul]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [abs_mul, abs_mul, sq]
    exact mul_le_mul (hcoef a b) (mul_le_mul (PiLp.norm_apply_le θ a) (PiLp.norm_apply_le θ b)
      (abs_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)
  rcases (norm_nonneg θ).eq_or_lt with h0 | h0
  · have : θ = 0 := norm_eq_zero.1 h0.symm
    have h1 := (hb i z hz θ)
    have h2 := (hb i z' hz' θ)
    rw [this, norm_zero, mul_zero, mul_zero] at h1 h2
    rw [this, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1]
    simp
  · have h1 := (hb i z hz θ).1
    have h2 := (hb i z' hz' θ).1
    rw [← (covNorm_sq (β i) x₀ (hKt hz) θ).1, ← (covNorm_sq (β i) x₀ (hKt hz') θ).1] at hsq
    set s := covNorm (β i) x₀ z θ
    set t := covNorm (β i) x₀ z' θ
    have h3 : s ^ 2 - t ^ 2 = (s - t) * (s + t) := by ring
    rw [h3, abs_mul] at hsq
    have h4 : c * ‖θ‖ ≤ |s + t| := le_trans (by nlinarith) (le_abs_self _)
    have h5 : |s - t| * (c * ‖θ‖) ≤ B' * ‖z - z'‖ * ‖θ‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans hsq
    have h6 : 0 < c * ‖θ‖ := by positivity
    rw [← le_div_iff₀ h6] at h5
    refine h5.trans (le_of_eq ?_)
    field_simp

end Family

end HearSurface
