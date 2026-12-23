module

public import Solution.HearSurface.Kernels.NormalDistortion
public import Solution.HearSurface.Kernels.EuclidDecay
public import Solution.HearSurface.Kernels.DensityLimit
public import Solution.HearSurface.Kernels.FilterKernel
public import Solution.HearSurface.Euclidean.Basic

/-!
# The parts of the rescaled kernel

This module holds the estimates behind item 2 of **Lemma 12**, the rescaled kernel (11):

* the leading transport coefficient is `1 + O(d²)` (`ScaleSeq.exists_abs_transportX_zero_sub_le`);
* the leading Euclidean profile changes little if its argument changes little
  (`exists_symF_sub_le`);
* a distance cutoff is `1 + O(d²)` (`IsCutoff.exists_bound`);
* the leading Euclidean profile is the kernel `k_B` (`eucKernel_eq_symF`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal NNReal FourierTransform

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The area density `Θ_y(Z)` is the Jacobian of the exponential map at `Z`. -/
theorem normalDensity_eq_normDet (g : Metric S) (y : WithMetric g) (Z : TangentSpace (𝓡 2) y) :
    normalDensity g y Z = LinearMap.normDet (U := TangentSpace (𝓡 2) y)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) y) (𝓡 2)
        (riemannianExp (𝓡 2) (WithMetric g) y) Z).toLinearMap := by
  let D : TangentSpace (𝓡 2) y →ₗ[ℝ] TangentSpace (𝓡 2)
      (riemannianExp (𝓡 2) (WithMetric g) y Z) :=
    (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) y) (𝓡 2)
      (riemannianExp (𝓡 2) (WithMetric g) y) Z).toLinearMap
  have hsq := D.normDet_sq_eq_det_gram (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) y))
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
  have h0 : 0 ≤ D.normDet := LinearMap.normDet_nonneg _
  change normalDensity g y Z = D.normDet
  rw [← Real.sqrt_sq h0, hsq, normalDensity]
  refine congrArg (fun A ↦ √(Matrix.det A)) ?_
  ext i j
  exact riemannianExpPullbackMetric_apply _ _ _ _

/-- `|t^{-1/2} - 1| ≤ 2 |t - 1|` for `t ≥ 1/2`. -/
theorem abs_rpow_neg_half_sub_one_le {t : ℝ} (ht : 1 / 2 ≤ t) :
    |t ^ (-(1 / 2 : ℝ)) - 1| ≤ 2 * |t - 1| := by
  have ht0 : 0 < t := by linarith
  set s := √t
  have hs : 0 < s := Real.sqrt_pos.2 ht0
  have hst : t = s ^ 2 := (Real.sq_sqrt ht0.le).symm
  rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
  change |s⁻¹ - 1| ≤ 2 * |t - 1|
  have h1 : s⁻¹ - 1 = (1 - t) * (s * (1 + s))⁻¹ := by rw [hst]; field_simp; ring
  rw [h1, abs_mul, abs_sub_comm 1 t, mul_comm]
  gcongr
  rw [abs_of_pos (by positivity), inv_le_comm₀ (by positivity) two_pos]
  nlinarith

/-- **The leading transport coefficient is `1 + O(d²)`**: `|U₀(x, y) - 1| ≤ C d(x, y)²` for
`d(x, y) < r`, uniformly along a sequence of metrics that converges in `C^∞`. -/
theorem ScaleSeq.exists_abs_transportX_zero_sub_le (σ : ScaleSeq S) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x y : S, gdist (σ.η n) x y < r →
      gdist (σ.η n) x y < injRad (σ.η n) →
      |transportX (σ.η n) 0 x y - 1| ≤ C * gdist (σ.η n) x y ^ 2 := by
  obtain ⟨r₂, hr₂, C₀, h₂⟩ := exists_abs_normDet_sub_one_le_of_tendsto σ.tendsto_η
  set κ := max C₀ 1
  have hκ1 : 1 ≤ κ := le_max_right _ _
  have hκ : 0 < κ := by linarith
  refine ⟨min r₂ (1 / (2 * κ)), by positivity, 2 * κ, by positivity, ?_⟩
  filter_upwards [h₂] with n hn x y hd hinj
  generalize σ.η n = g at hn hd hinj ⊢
  set d := gdist g x y
  have hd0 : 0 ≤ d := gdist_nonneg _ _ _
  have hZ := norm_normalLog_eq g hinj
  have h1 := hn y (normalLog g (toW g y) (toW g x)) (by
    rw [hZ]; exact hd.trans_le (min_le_left _ _))
  rw [← normalDensity_eq_normDet, hZ] at h1
  have h2 : |normalDensity g (toW g y) (normalLog g (toW g y) (toW g x)) - 1| ≤ κ * d ^ 2 :=
    h1.trans (by gcongr; exact le_max_left _ _)
  have hd2 : d ≤ 1 / (2 * κ) := hd.le.trans (min_le_right _ _)
  have h3 : κ * d ^ 2 ≤ 1 / 2 := by
    calc κ * d ^ 2 ≤ κ * (1 / (2 * κ)) ^ 2 := by gcongr
      _ = 1 / (4 * κ) := by field_simp; ring
      _ ≤ 1 / 2 := by gcongr; linarith
  have h4 := (abs_le.1 (h2.trans h3)).1
  have h5 := abs_rpow_neg_half_sub_one_le (t := normalDensity g (toW g y)
    (normalLog g (toW g y) (toW g x))) (by linarith)
  calc |transportX g 0 x y - 1| ≤ _ := h5
    _ ≤ 2 * (κ * d ^ 2) := by gcongr
    _ = _ := by ring

/-- A distance cutoff is bounded and is `1 + O(d²)`. -/
theorem IsCutoff.exists_bound {r₀ : ℝ} {ψ : ℝ → ℝ} (hψ : IsCutoff r₀ ψ) :
    ∃ C, 0 ≤ C ∧ ∀ d, 0 ≤ d → |ψ d| ≤ C ∧ |ψ d - 1| ≤ C * d ^ 2 := by
  obtain ⟨h1, h2, r, -, h3⟩ := hψ
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r)).exists_bound_of_continuousOn
    h1.continuous.continuousOn
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h2
  have hb : ∀ d, 0 ≤ d → |ψ d| ≤ |M| := fun d hd ↦ by
    rcases le_total d r with h | h
    · exact (hM d ⟨hd, h⟩).trans (le_abs_self M)
    · rw [h3 d h, abs_zero]; exact abs_nonneg _
  refine ⟨|M| + (|M| + 1) / ε ^ 2, by positivity, fun d hd ↦ ⟨(hb d hd).trans ?_, ?_⟩⟩
  · have : 0 ≤ (|M| + 1) / ε ^ 2 := by positivity
    linarith
  · by_cases hdε : d < ε
    · rw [h4 (by simpa [Real.dist_eq, abs_of_nonneg hd] using hdε), sub_self, abs_zero]
      positivity
    · have h5 : 1 ≤ d ^ 2 / ε ^ 2 := by
        rw [one_le_div (by positivity)]
        exact pow_le_pow_left₀ hε.le (not_lt.1 hdε) 2
      calc |ψ d - 1| ≤ |ψ d| + |(1 : ℝ)| := abs_sub _ _
        _ ≤ (|M| + 1) * 1 := by rw [abs_one, mul_one]; linarith [hb d hd]
        _ ≤ (|M| + 1) * (d ^ 2 / ε ^ 2) := by gcongr
        _ = (|M| + 1) / ε ^ 2 * d ^ 2 := by ring
        _ ≤ _ := by gcongr; linarith [abs_nonneg M]

/-- The profiles `F_j` depend only on the length of the argument. -/
theorem symF_eq_of_norm_eq (Ξ : ℝ → ℂ) (j : ℕ) {Y Y' : E2} (h : ‖Y‖ = ‖Y'‖) :
    symF Ξ j Y = symF Ξ j Y' := by
  have h1 := euclidK_eq_of_norm_eq 1 Ξ j h
  rw [euclidK_eq_symF, euclidK_eq_symF, inv_one, one_smul, one_smul] at h1
  refine mul_left_cancel₀ ?_ h1
  refine mul_ne_zero ?_ (pow_ne_zero _ (by simp))
  exact_mod_cast (by positivity : ((2 * Real.pi * 1) ^ 2)⁻¹ ≠ 0)

/-- **The leading profile at two lengths**: if `s` is within `‖Y‖ / 2` of `‖Y‖`, then the values
of `F₀` at lengths `s` and `‖Y‖` differ by at most `C |s - ‖Y‖| (1 + ‖Y‖)^{-k}`. -/
theorem exists_symF_sub_le {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (Y : E2) (s : ℝ), |s - ‖Y‖| ≤ ‖Y‖ / 2 →
      ‖symF Ξ 0 (EuclideanSpace.single 0 s) - symF Ξ 0 Y‖ ≤
        C * |s - ‖Y‖| * ((1 + ‖Y‖) ^ k)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := exists_symF_decay R 0 1 k
  have hC1 := hC Ξ hΞ (cNorm (0 + k) Ξ)
    fun i hi lam hlam ↦ hΞ.norm_iteratedDeriv_le_cNorm hi hlam
  have hB := cNorm_nonneg (0 + k) Ξ
  refine ⟨C * cNorm (0 + k) Ξ * 2 ^ k, by positivity, fun Y s hs ↦ ?_⟩
  have hY := norm_nonneg Y
  have hs0 : 0 ≤ s := by linarith [(abs_le.1 hs).1]
  rcases hY.eq_or_lt with h0 | hY0
  · have hY' : Y = 0 := norm_eq_zero.1 h0.symm
    have : s = 0 := by
      rw [← h0] at hs; simpa using hs
    subst hY' this
    rw [symF_eq_of_norm_eq Ξ 0 (Y := EuclideanSpace.single 0 (0 : ℝ)) (Y' := 0) (by simp)]
    simp
  set Y' := (s / ‖Y‖) • Y
  have hY' : ‖Y'‖ = s := by
    simp only [Y', norm_smul, Real.norm_eq_abs, abs_div, abs_norm, abs_of_nonneg hs0]
    field_simp
  rw [symF_eq_of_norm_eq Ξ 0 (Y := EuclideanSpace.single 0 s) (Y' := Y') (by
    rw [hY']; simp [abs_of_nonneg hs0])]
  have hsub : ‖Y' - Y‖ = |s - ‖Y‖| := by
    have : Y' - Y = (s / ‖Y‖ - 1) • Y := by simp only [Y', sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, ← abs_norm Y, ← abs_mul, abs_norm]
    congr 1
    field_simp
  have hdiff : Differentiable ℝ (symF Ξ 0) := (contDiff_symF hΞ 0).differentiable (by simp)
  have hbd : ∀ W ∈ Metric.closedBall Y (‖Y‖ / 2),
      ‖fderiv ℝ (symF Ξ 0) W‖ ≤ C * cNorm (0 + k) Ξ * 2 ^ k * ((1 + ‖Y‖) ^ k)⁻¹ := by
    intro W hW
    have h1 : ‖Y‖ / 2 ≤ ‖W‖ := by
      have h2 := norm_sub_norm_le Y W
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hW
      linarith
    rw [← norm_iteratedFDeriv_one]
    refine (hC1 W).trans ?_
    rw [mul_assoc (C * _)]
    gcongr
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
    gcongr
    linarith
  have := (convex_closedBall Y (‖Y‖ / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun W _ ↦ hdiff W) hbd (Metric.mem_closedBall_self (by positivity))
    (y := Y') (by rw [Metric.mem_closedBall, dist_eq_norm, hsub]; exact hs)
  rw [hsub] at this
  exact this.trans (le_of_eq (by ring))

/-- **The leading profile is the kernel `k_B`**: `k_B(Y) = (2π)^{-2} F₀(Y)` for `B(p) = Ξ(p²)`. -/
theorem eucKernel_eq_symF {B Ξ : ℝ → ℂ} (h : ∀ p, 0 ≤ p → Ξ (p ^ 2) = B p) (Y : E2) :
    eucKernel B Y = (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * symF Ξ 0 Y := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [eucKernel, symF, Real.fourierInv_eq']
  have h1 := Measure.integral_comp_smul (volume : Measure E2)
    (fun ξ : E2 ↦ Complex.exp (Complex.I * ⟪Y, ξ⟫_ℝ) * iteratedDeriv 0 Ξ (‖ξ‖ ^ 2)) (2 * Real.pi)
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), Complex.real_smul] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [iteratedDeriv_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hpi,
    h _ (by positivity : 0 ≤ 2 * Real.pi * ‖ξ‖), smul_eq_mul, real_inner_smul_right]
  congr 2
  rw [real_inner_comm]
  push_cast
  ring

/-- **The rescaled kernel at two points.** This is the combination of the estimates for item 2 of
**Lemma 12** at one scale `h`, one metric and one pair of points. Here `Kh` is the kernel, `D` the
area density, `d` the distance, `a = |Z|`, `b = |Z + hY|`, `y = |Y|`, `ψ` the value of the cutoff,
`U j` the transport coefficients, `F j` the profiles at length `d / h`, `F₀` the leading profile at
`Y`, and `Rem` the remainder. -/
theorem norm_rescaled_sub_le {J k : ℕ} {h D d a b y ψ Λ C₁ C₂ C₃ C₄ C₅ C₆ M : ℝ} {U : ℕ → ℝ}
    {F : ℕ → ℂ} {F₀ Kh Rem : ℂ} (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hb0 : 0 ≤ b) (hba : b ≤ a + h * y) (hhy : h * y ≤ M) (hΛ : 0 ≤ Λ) (hd0 : 0 ≤ d)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆)
    (hK : Kh = ψ * ∑ j ∈ Finset.range (J + 1),
      (U j : ℂ) * ((Λ * (h ^ 2)⁻¹ : ℝ) * (-(h : ℂ) ^ 2) ^ j * F j) + Rem)
    (hRem : ‖Rem‖ ≤ C₁ * h ^ k) (hD : |D| ≤ 2) (hD1 : |D - 1| ≤ C₂ * b ^ 2)
    (hψ : |ψ| ≤ C₃) (hψ1 : |ψ - 1| ≤ C₃ * d ^ 2) (hdy : |d - h * y| ≤ C₄ * (a + b) ^ 2 * (h * y))
    (hd2 : d ≤ 2 * (h * y)) (hd1 : h * y ≤ 2 * d) (hU0 : |U 0 - 1| ≤ C₂ * d ^ 2)
    (hU : ∀ j ≤ J, |ψ * U j| ≤ C₅) (hF : ∀ j ≤ J, ‖F j‖ ≤ C₆ * ((1 + d / h) ^ (k + 2))⁻¹)
    (hF0 : ‖F 0 - F₀‖ ≤ C₆ * |d / h - y| * ((1 + y) ^ (k + 3))⁻¹) :
    ‖(h : ℂ) ^ 2 * Kh * D - Λ * F₀‖ ≤
      (2 * C₁ * (1 + M) ^ k + 2 * C₅ * Λ * J * C₆ * 2 ^ (k + 2) +
        (8 * C₂ * C₅ + 4 * C₂ * C₃ + 4 * C₃) * Λ * C₆ * 2 ^ (k + 2) + 8 * C₄ * C₆ * Λ) *
        (a ^ 2 + h ^ 2) * ((1 + y) ^ k)⁻¹ := by
  set w := 1 + y
  have hw : 0 < w := by positivity
  have hM : 0 ≤ M := le_trans (by positivity) hhy
  have hw1 : 1 ≤ w := by simp only [w]; linarith
  have hyw : y ≤ w := by simp only [w]; linarith
  set δ := a ^ 2 + h ^ 2
  have hδ0 : 0 ≤ δ := by positivity
  have hhδ : h ^ 2 ≤ δ := by simp only [δ]; nlinarith
  have hhw : (h * y) ^ 2 ≤ δ * w ^ 2 := by
    rw [mul_pow]; exact mul_le_mul hhδ (pow_le_pow_left₀ hy hyw 2) (by positivity) hδ0
  have hδw : δ ≤ δ * w ^ 2 := le_mul_of_one_le_right hδ0 (one_le_pow₀ hw1)
  have haw : a ^ 2 ≤ δ - h ^ 2 := by simp only [δ]; linarith
  have habw : (a + b) ^ 2 ≤ 8 * (δ * w ^ 2) := by
    have h1 : a + b ≤ 2 * a + h * y := by linarith
    have h2 : a ^ 2 * 1 + h ^ 2 * y ^ 2 ≤ δ * w ^ 2 := by
      have e1 : a ^ 2 * 1 ≤ a ^ 2 * w ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hw1) (sq_nonneg a)
      have e2 : h ^ 2 * y ^ 2 ≤ h ^ 2 * w ^ 2 := by gcongr
      simp only [δ]; linarith
    calc (a + b) ^ 2 ≤ (2 * a + h * y) ^ 2 := by gcongr
      _ ≤ 8 * (a ^ 2 * 1 + h ^ 2 * y ^ 2) := by nlinarith [sq_nonneg (2 * a - h * y)]
      _ ≤ _ := by gcongr
  have hbw : b ^ 2 ≤ 8 * (δ * w ^ 2) := le_trans (by gcongr; linarith) habw
  have hdw : d ^ 2 ≤ 4 * (δ * w ^ 2) := by
    calc d ^ 2 ≤ (2 * (h * y)) ^ 2 := by gcongr
      _ = 4 * (h * y) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hFw : ∀ j ≤ J, ‖F j‖ ≤ C₆ * 2 ^ (k + 2) * (w ^ (k + 2))⁻¹ := fun j hj ↦ by
    refine (hF j hj).trans ?_
    rw [mul_assoc]
    gcongr
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
    gcongr
    have : y ≤ 2 * (d / h) := by
      rw [← mul_div_assoc, le_div_iff₀ hh]; linarith
    have h0 : 0 ≤ d / h := by positivity
    simp only [w]; linarith
  have hwk : (w ^ (k + 2))⁻¹ ≤ (w ^ k)⁻¹ := by
    gcongr
    · omega
  have hwk2 : w ^ 2 * (w ^ (k + 2))⁻¹ = (w ^ k)⁻¹ := by rw [pow_add]; field_simp
  have hwk3 : w ^ 3 * (w ^ (k + 3))⁻¹ = (w ^ k)⁻¹ := by rw [pow_add]; field_simp
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  -- the four parts of the difference
  set T : ℂ := ∑ j ∈ Finset.range J,
    ((ψ * U (j + 1) : ℝ) : ℂ) * ((Λ : ℂ) * (-(h : ℂ) ^ 2) ^ (j + 1) * F (j + 1))
  have hsplit : (h : ℂ) ^ 2 * Kh * D - Λ * F₀ = (h : ℂ) ^ 2 * Rem * D + D * T +
      ((D * (ψ * U 0) - 1 : ℝ) : ℂ) * (Λ * F 0) + Λ * (F 0 - F₀) := by
    have h1 : (h : ℂ) ^ 2 * (ψ * ∑ j ∈ Finset.range (J + 1),
        (U j : ℂ) * ((Λ * (h ^ 2)⁻¹ : ℝ) * (-(h : ℂ) ^ 2) ^ j * F j)) =
        T + (ψ * U 0 : ℝ) * (Λ * F 0) := by
      rw [Finset.sum_range_succ', mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        field_simp
      · push_cast
        field_simp
    rw [hK, mul_add, h1]
    push_cast
    ring
  have t1 : ‖(h : ℂ) ^ 2 * Rem * D‖ ≤ 2 * C₁ * (1 + M) ^ k * δ * (w ^ k)⁻¹ := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hh]
    have h1 : h ^ k ≤ (1 + M) ^ k * (w ^ k)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← mul_pow]
      gcongr
      simp only [w]; linarith
    calc h ^ 2 * ‖Rem‖ * |D| ≤ δ * (C₁ * ((1 + M) ^ k * (w ^ k)⁻¹)) * 2 := by
          gcongr
          exact hRem.trans (by gcongr)
      _ = _ := by ring
  have t2 : ‖(D : ℂ) * T‖ ≤ 2 * C₅ * Λ * J * C₆ * 2 ^ (k + 2) * δ * (w ^ k)⁻¹ := by
    have h1 : ‖T‖ ≤ ∑ j ∈ Finset.range J,
        C₅ * (Λ * δ * (C₆ * 2 ^ (k + 2) * (w ^ k)⁻¹)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj' : j + 1 ≤ J := by have := Finset.mem_range.1 hj; omega
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hΛ, norm_pow, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hh]
      have h2 : (h ^ 2) ^ (j + 1) ≤ δ := by
        rw [pow_succ]
        calc (h ^ 2) ^ j * h ^ 2 ≤ 1 * h ^ 2 := by
              gcongr; exact pow_le_one₀ (by positivity) (pow_le_one₀ hh.le hh1)
          _ ≤ δ := by linarith
      gcongr
      · exact hU _ hj'
      · exact (hFw _ hj').trans (by gcongr)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |D| * ‖T‖ ≤ 2 * (J * (C₅ * (Λ * δ * (C₆ * 2 ^ (k + 2) * (w ^ k)⁻¹)))) := by gcongr
      _ = _ := by ring
  have t3 : ‖((D * (ψ * U 0) - 1 : ℝ) : ℂ) * (Λ * F 0)‖ ≤
      (8 * C₂ * C₅ + 4 * C₂ * C₃ + 4 * C₃) * Λ * C₆ * 2 ^ (k + 2) * δ * (w ^ k)⁻¹ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hΛ]
    have h1 : |D * (ψ * U 0) - 1| ≤ (8 * C₂ * C₅ + 4 * C₂ * C₃ + 4 * C₃) * (δ * w ^ 2) := by
      have h2 : D * (ψ * U 0) - 1 = (D - 1) * (ψ * U 0) + ψ * (U 0 - 1) + (ψ - 1) := by ring
      rw [h2]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul ψ (U 0 - 1)]
      have e1 : |D - 1| * |ψ * U 0| ≤ C₂ * (8 * (δ * w ^ 2)) * C₅ :=
        mul_le_mul (hD1.trans (by gcongr)) (hU 0 (Nat.zero_le _)) (abs_nonneg _) (by positivity)
      have e2 : |ψ| * |U 0 - 1| ≤ C₃ * (C₂ * (4 * (δ * w ^ 2))) :=
        mul_le_mul hψ (hU0.trans (by gcongr)) (abs_nonneg _) hC₃
      have e3 : |ψ - 1| ≤ C₃ * (4 * (δ * w ^ 2)) := hψ1.trans (by gcongr)
      linarith
    calc _ ≤ (8 * C₂ * C₅ + 4 * C₂ * C₃ + 4 * C₃) * (δ * w ^ 2) *
          (Λ * (C₆ * 2 ^ (k + 2) * (w ^ (k + 2))⁻¹)) := by
            gcongr
            exact hFw 0 (Nat.zero_le _)
      _ = (8 * C₂ * C₅ + 4 * C₂ * C₃ + 4 * C₃) * Λ * C₆ * 2 ^ (k + 2) * δ *
          (w ^ 2 * (w ^ (k + 2))⁻¹) := by ring
      _ = _ := by rw [hwk2]
  have t4 : ‖(Λ : ℂ) * (F 0 - F₀)‖ ≤ 8 * C₄ * C₆ * Λ * δ * (w ^ k)⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ]
    have h1 : |d / h - y| ≤ C₄ * (8 * (δ * w ^ 2)) * w := by
      have h2 : d / h - y = (d - h * y) / h := by field_simp
      rw [h2, abs_div, abs_of_pos hh, div_le_iff₀ hh]
      calc |d - h * y| ≤ C₄ * (a + b) ^ 2 * (h * y) := hdy
        _ ≤ C₄ * (8 * (δ * w ^ 2)) * (h * w) := by gcongr
        _ = _ := by ring
    calc Λ * ‖F 0 - F₀‖ ≤ Λ * (C₆ * (C₄ * (8 * (δ * w ^ 2)) * w) * (w ^ (k + 3))⁻¹) := by
          gcongr
          exact hF0.trans (by gcongr)
      _ = 8 * C₄ * C₆ * Λ * δ * (w ^ 3 * (w ^ (k + 3))⁻¹) := by ring
      _ = _ := by rw [hwk3]
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add₃_le).trans
    (add_le_add (add_le_add t1 t2) t3)) t4).trans (le_of_eq (by ring)))

end HearSurface
