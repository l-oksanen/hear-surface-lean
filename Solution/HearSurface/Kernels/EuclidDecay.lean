module

public import Solution.HearSurface.Kernels.Defs
public import Solution.HearSurface.Kernels.WeightedBounds
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# The decay of the Euclidean integrals (18)

The Fourier transform of a smooth function supported in a fixed ball decays, with its derivatives,
faster than every power, with constants that depend only on the ball and on finitely many bounds of
the derivatives (`exists_fourier_decay`). So the Euclidean integrals `K_j^f` of (18), for
`f ∈ C_c^∞([0, ∞))`, are `h^{2j - 2}` times functions of `Z / h` that decay faster than every power
(`euclidK_eq_symF`, `exists_symF_decay`). They depend only on the length of `Z`
(`euclidK_eq_of_norm_eq`).
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set Filter Topology
open scoped ContDiff FourierTransform InnerProductSpace Nat

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **Decay of the Fourier transform of a function supported in a ball**, with constants that depend
only on the radius of the ball and on bounds of finitely many derivatives. -/
theorem exists_fourier_decay (ρ : ℝ) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : E2 → ℂ, ContDiff ℝ ∞ g → (∀ ξ, ρ < ‖ξ‖ → g ξ = 0) → ∀ B : ℝ,
      (∀ i ≤ n, ∀ ξ, ‖iteratedFDeriv ℝ i g ξ‖ ≤ B) → ∀ w : E2,
        ‖iteratedFDeriv ℝ k (𝓕 g) w‖ ≤ C * B * ((1 + ‖w‖) ^ n)⁻¹ := by
  set V : ℝ := (volume (Metric.closedBall (0 : E2) ρ)).toReal
  set S : ℕ → ℝ := fun n' ↦ (2 * Real.pi) ^ k * (2 * k + 2) ^ n' *
    ∑ _p ∈ Finset.range (k + 1) ×ˢ Finset.range (n' + 1), (1 + |ρ|) ^ k * V
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hS : ∀ n', 0 ≤ S n' := fun n' ↦ by positivity
  refine ⟨2 ^ n * (S 0 + S n), by have := hS 0; have := hS n; positivity,
    fun g hg hg0 B hB w ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hzero : ∀ i, ∀ ξ, ξ ∉ Metric.closedBall (0 : E2) ρ → iteratedFDeriv ℝ i g ξ = 0 := by
    intro i ξ hξ
    have hξ' : ρ < ‖ξ‖ := by simpa using hξ
    have hev : g =ᶠ[𝓝 ξ] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ'] with y hy
      exact hg0 y hy
    rw [(hev.iteratedFDeriv ℝ i).self_of_nhds]
    simp
  have hcont : ∀ i j : ℕ, Continuous fun ξ : E2 ↦ ‖ξ‖ ^ i * ‖iteratedFDeriv ℝ j g ξ‖ := fun i j ↦
    (continuous_norm.pow i).mul (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  have hint : ∀ i j : ℕ, Integrable fun ξ : E2 ↦ ‖ξ‖ ^ i * ‖iteratedFDeriv ℝ j g ξ‖ := fun i j ↦
    (hcont i j).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : E2) ρ) fun ξ hξ ↦ by
        rw [hzero j ξ hξ, norm_zero, mul_zero])
  have hle : ∀ i ≤ k, ∀ j ≤ n, ∫ ξ : E2, ‖ξ‖ ^ i * ‖iteratedFDeriv ℝ j g ξ‖ ≤
      (1 + |ρ|) ^ k * V * B := by
    intro i hi j hj
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : E2) ρ)
      fun ξ hξ ↦ by rw [hzero j ξ hξ, norm_zero, mul_zero]]
    have h1 : ∀ ξ ∈ Metric.closedBall (0 : E2) ρ,
        ‖‖ξ‖ ^ i * ‖iteratedFDeriv ℝ j g ξ‖‖ ≤ (1 + |ρ|) ^ k * B := by
      intro ξ hξ
      have h2 : ‖ξ‖ ≤ 1 + |ρ| := by
        have : ‖ξ‖ ≤ ρ := by simpa using hξ
        linarith [le_abs_self ρ]
      rw [Real.norm_of_nonneg (by positivity)]
      have h3 : ‖ξ‖ ^ i ≤ (1 + |ρ|) ^ k := (pow_le_pow_left₀ (norm_nonneg _) h2 i).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg ρ]) hi)
      exact mul_le_mul h3 (hB j hj ξ) (norm_nonneg _) (by positivity)
    have h4 := norm_setIntegral_le_of_norm_le_const
      (μ := volume) (isCompact_closedBall (0 : E2) ρ).measure_lt_top h1
    refine (le_abs_self _).trans (h4.trans (le_of_eq ?_))
    simp only [V, Measure.real]
    ring
  have hmain : ∀ n' ≤ n, ‖w‖ ^ n' * ‖iteratedFDeriv ℝ k (𝓕 g) w‖ ≤ S n' * B := by
    intro n' hn'
    refine (Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) hg
      (fun i j _ _ ↦ hint i j) le_top le_top w).trans ?_
    rw [mul_assoc (_ * _) _ B, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_) (by positivity)
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact hle _ (by omega) _ (by omega)
  have h0 := hmain 0 (Nat.zero_le _)
  have hn := hmain n le_rfl
  rw [pow_zero, one_mul] at h0
  have hpow : (1 + ‖w‖) ^ n ≤ 2 ^ n * (1 + ‖w‖ ^ n) := by
    rcases le_total ‖w‖ 1 with h | h
    · calc (1 + ‖w‖) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by
          linarith [pow_nonneg (norm_nonneg w) n])
    · calc (1 + ‖w‖) ^ n ≤ (2 * ‖w‖) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = 2 ^ n * ‖w‖ ^ n := mul_pow _ _ _
        _ ≤ _ := by gcongr; linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖iteratedFDeriv ℝ k (𝓕 g) w‖ * (1 + ‖w‖) ^ n
      ≤ ‖iteratedFDeriv ℝ k (𝓕 g) w‖ * (2 ^ n * (1 + ‖w‖ ^ n)) := by gcongr
    _ = 2 ^ n * (‖iteratedFDeriv ℝ k (𝓕 g) w‖ + ‖w‖ ^ n * ‖iteratedFDeriv ℝ k (𝓕 g) w‖) := by ring
    _ ≤ 2 ^ n * (S 0 * B + S n * B) := by gcongr
    _ = _ := by ring

/-! ### The integrals `K_j` -/

/-- The Euclidean integral `F_j(Y) = ∫ e^{i Y·ξ} Ξ^{(j)}(|ξ|²) dξ`. -/
def symF (Ξ : ℝ → ℂ) (j : ℕ) (Y : E2) : ℂ :=
  ∫ ξ : E2, Complex.exp (Complex.I * ⟪Y, ξ⟫_ℝ) * iteratedDeriv j Ξ (‖ξ‖ ^ 2)

/-- **Scaling of (18)**: `K_j^Ξ(Z) = (2πh)^{-2} (-h²)^j F_j(Z / h)`. -/
theorem euclidK_eq_symF (h : ℝ) (Ξ : ℝ → ℂ) (j : ℕ) (Z : E2) :
    euclidK h Ξ j Z = (((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) * (-(h : ℂ) ^ 2) ^ j *
      symF Ξ j (h⁻¹ • Z) := by
  rw [euclidK, symF, mul_assoc (Complex.ofReal _)]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [real_inner_smul_left]
  have : Complex.I * ((h⁻¹ * ⟪Z, ξ⟫_ℝ : ℝ) : ℂ) = Complex.I * ⟪Z, ξ⟫_ℝ / h := by
    push_cast; ring
  rw [this]
  ring

/-- `F_j` is a rescaled Fourier transform. -/
theorem symF_eq_fourier (Ξ : ℝ → ℂ) (j : ℕ) :
    symF Ξ j = fun Y ↦ 𝓕 (fun ξ : E2 ↦ iteratedDeriv j Ξ (‖ξ‖ ^ 2)) ((-(2 * Real.pi)⁻¹) • Y) := by
  funext Y
  rw [symF, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [real_inner_smul_right, smul_eq_mul]
  congr 2
  rw [real_inner_comm]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- The integrals `K_j` depend only on the length of `Z`. -/
theorem euclidK_eq_of_norm_eq (h : ℝ) (Ξ : ℝ → ℂ) (j : ℕ) {Z Z' : E2} (hZ : ‖Z‖ = ‖Z'‖) :
    euclidK h Ξ j Z = euclidK h Ξ j Z' := by
  set T : E2 ≃ₗᵢ[ℝ] E2 := (ℝ ∙ (Z - Z'))ᗮ.reflection
  have hT : T Z = Z' := Submodule.reflection_sub hZ
  simp only [euclidK]
  congr 1
  rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
    (fun ξ ↦ Complex.exp (Complex.I * ⟪Z', ξ⟫_ℝ / h) * (-(h : ℂ) ^ 2) ^ j *
      iteratedDeriv j Ξ (‖ξ‖ ^ 2))]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [LinearIsometryEquiv.norm_map]
  have h1 : ⟪Z', T ξ⟫_ℝ = ⟪Z, ξ⟫_ℝ := by rw [← hT, T.inner_map_map]
  rw [h1]

theorem euclidKr_eq_euclidK (h : ℝ) (Ξ : ℝ → ℂ) (j : ℕ) (Z : E2) :
    euclidKr h Ξ j ‖Z‖ = euclidK h Ξ j Z :=
  euclidK_eq_of_norm_eq h Ξ j (by simp)

/-- The function `ξ ↦ Ξ^{(j)}(|ξ|²)` is smooth. -/
theorem contDiff_iteratedDeriv_normSq {Ξ : ℝ → ℂ} (hΞ : ContDiff ℝ ∞ Ξ) (j : ℕ) :
    ContDiff ℝ ∞ fun ξ : E2 ↦ iteratedDeriv j Ξ (‖ξ‖ ^ 2) := by
  have hg : ContDiff ℝ ∞ (iteratedDeriv j Ξ) := by
    rw [iteratedDeriv_eq_iterate]; exact hΞ.iterate_deriv _
  exact hg.comp (contDiff_norm_sq ℝ)

theorem iteratedDeriv_normSq_eq_zero {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (j : ℕ) {ξ : E2}
    (hξ : √(max R 0) < ‖ξ‖) : iteratedDeriv j Ξ (‖ξ‖ ^ 2) = 0 := by
  refine iteratedDeriv_eq_zero_of_gt hΞ.2 j ((le_max_left R 0).trans_lt ?_)
  exact (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hξ)).1 hξ

/-- **Decay of the integrals `F_j`.** For `Ξ ∈ C_c^∞([0, ∞))` supported in `[0, R]`, all derivatives
of `F_j` decay faster than every power, with constants proportional to a `C^b` norm of `Ξ`. -/
theorem exists_symF_decay (R : ℝ) (j k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ξ : ℝ → ℂ, IsTestFnBelow R Ξ → ∀ B : ℝ,
      (∀ i ≤ j + n, ∀ lam, 0 ≤ lam → ‖iteratedDeriv i Ξ lam‖ ≤ B) → ∀ Y : E2,
        ‖iteratedFDeriv ℝ k (symF Ξ j) Y‖ ≤ C * B * ((1 + ‖Y‖) ^ n)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := exists_fourier_decay √(max R 0) k n
  choose D hD using fun m ↦ exists_norm_iteratedFDeriv_iteratedDeriv_normSq_le R j m
  set D₀ : ℝ := ∑ m ∈ Finset.range (n + 1), |D m|
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨C * D₀ * (2 * Real.pi) ^ n, by positivity, fun Ξ hΞ B hB Y ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0 le_rfl)
  have hs := contDiff_iteratedDeriv_normSq hΞ.1 j
  have hder : ∀ i ≤ n, ∀ ξ : E2,
      ‖iteratedFDeriv ℝ i (fun ξ : E2 ↦ iteratedDeriv j Ξ (‖ξ‖ ^ 2)) ξ‖ ≤ D₀ * B := by
    intro i hi ξ
    have hF : ContDiff ℝ ∞ fun τ : ℝ × E2 ↦ iteratedDeriv j Ξ (‖τ.2‖ ^ 2) := hs.comp contDiff_snd
    have he : (fun ξ : E2 ↦ iteratedDeriv j Ξ (‖ξ‖ ^ 2)) =
        (fun τ : ℝ × E2 ↦ iteratedDeriv j Ξ (‖τ.2‖ ^ 2)) ∘ ContinuousLinearMap.inr ℝ ℝ E2 := rfl
    rw [he, (ContinuousLinearMap.inr ℝ ℝ E2).iteratedFDeriv_comp_right hF ξ
      (i := i) (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h1 : ∏ _i : Fin i, ‖ContinuousLinearMap.inr ℝ ℝ E2‖ ≤ 1 := by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _)
    refine (mul_le_of_le_one_right (norm_nonneg _) h1).trans
      ((hD i Ξ hΞ.1 hΞ.2 B (fun l hl ↦ hB l (by omega)) _).trans ?_)
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) hB0
    exact Finset.single_le_sum (f := fun m ↦ |D m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  set c : ℝ := -(2 * Real.pi)⁻¹
  have hc : |c| = (2 * Real.pi)⁻¹ := by simp only [c]; rw [abs_neg, abs_of_pos (by positivity)]
  have hc1 : |c| ≤ 1 := by rw [hc]; exact inv_le_one_of_one_le₀ hpi
  have hc0 : 0 < |c| := by rw [hc]; positivity
  rw [symF_eq_fourier]
  refine (norm_iteratedFDeriv_comp_smul_le _ (abs_pos.1 hc0) k Y).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hc1)).trans ?_
  refine (hC _ hs (fun ξ hξ ↦ iteratedDeriv_normSq_eq_zero hΞ j hξ) (D₀ * B) hder _).trans ?_
  have h2 : ((1 + ‖c • Y‖) ^ n)⁻¹ ≤ (2 * Real.pi) ^ n * ((1 + ‖Y‖) ^ n)⁻¹ := by
    have h3 : |c| * (1 + ‖Y‖) ≤ 1 + ‖c • Y‖ := by
      rw [norm_smul, Real.norm_eq_abs]; nlinarith
    calc ((1 + ‖c • Y‖) ^ n)⁻¹ ≤ ((|c| * (1 + ‖Y‖)) ^ n)⁻¹ := by gcongr
      _ = _ := by rw [mul_pow, mul_inv, hc, inv_pow, inv_inv]
  calc C * (D₀ * B) * ((1 + ‖c • Y‖) ^ n)⁻¹
      ≤ C * (D₀ * B) * ((2 * Real.pi) ^ n * ((1 + ‖Y‖) ^ n)⁻¹) := by gcongr
    _ = _ := by ring

/-- The integrals `F_j` are smooth. -/
theorem contDiff_symF {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (j : ℕ) :
    ContDiff ℝ ∞ (symF Ξ j) := by
  rw [symF_eq_fourier]
  refine (Real.contDiff_fourier (N := ⊤) fun n _ ↦ ?_).comp (contDiff_const_smul _)
  have hs := contDiff_iteratedDeriv_normSq hΞ.1 j
  refine ((continuous_norm.pow n).mul hs.continuous.norm).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : E2) √(max R 0)) fun ξ hξ ↦ ?_)
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [iteratedDeriv_normSq_eq_zero hΞ j (by simpa using hξ), norm_zero, mul_zero]

end HearSurface
