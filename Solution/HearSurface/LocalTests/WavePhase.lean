module

public import Solution.HearSurface.LocalTests.WaveEval

/-!
# The phase of a cycle

The exponent of a cycle is a quadratic polynomial in the momentum. The minimum is the weighted
variance of the momenta of the cycle, and the determinant of an orthonormal frame is the inverse of
the density of the area (`HearSurface.exists_quadPhase`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The coordinate vectors of the plane. -/
local notation "e₀" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
local notation "e₁" => (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))

/-- **The determinant of an orthonormal frame of the covectors.** -/
theorem inv_abs_det_covFrame (g : Metric X) {x₀ : X} {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) x₀).target) {S : E2 ≃ₗ[ℝ] E2}
    (hS : ∀ θ, covNorm g x₀ y θ = ‖S θ‖) :
    |LinearMap.det (S : E2 →ₗ[ℝ] E2)|⁻¹ = chartDensity g x₀ y := by
  set G := chartG g x₀ y
  set B := covDual g x₀ y
  have hG : ∀ θ w, G (B θ) w = ⟪θ, w⟫_ℝ := fun θ w ↦ chartG_covDual g x₀ hy θ w
  have hsym : ∀ v w, G v w = G w v := chartG_symm g x₀ hy
  have hBs : ∀ θ θ', ⟪θ, B θ'⟫_ℝ = ⟪θ', B θ⟫_ℝ := fun θ θ' ↦ by rw [← hG, hsym, hG]
  have hBa : ∀ θ θ', B (θ + θ') = B θ + B θ' := fun θ θ' ↦ by
    simp only [B, covDual, map_add]
  have hq : ∀ θ, ⟪S θ, S θ⟫_ℝ = ⟪θ, B θ⟫_ℝ := fun θ ↦ by
    rw [real_inner_self_eq_norm_sq, ← hS, (covNorm_sq g x₀ hy θ).1, covSq_eq_inner]
  have hpol : ∀ θ θ', ⟪S θ, S θ'⟫_ℝ = ⟪θ, B θ'⟫_ℝ := fun θ θ' ↦ by
    have h := hq (θ + θ')
    rw [map_add, hBa, inner_add_left, inner_add_right, inner_add_right, inner_add_left,
      inner_add_right, inner_add_right, hq, hq, real_inner_comm (S θ) (S θ'), hBs θ' θ] at h
    linarith
  have hin : ∀ v w : E2, ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := fun v w ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  -- the determinant of the frame
  have hdet : LinearMap.det (S : E2 →ₗ[ℝ] E2) = S e₀ 0 * S e₁ 1 - S e₁ 0 * S e₀ 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have h00 := hpol e₀ e₀
  have h01 := hpol e₀ e₁
  have h11 := hpol e₁ e₁
  have hs := hBs e₀ e₁
  have hv : ∀ v : E2, v = v 0 • e₀ + v 1 • e₁ := fun v ↦ by
    ext k; fin_cases k <;> simp
  have hGv : ∀ v w, G v w = v 0 * G e₀ w + v 1 * G e₁ w := fun v w ↦ by
    conv_lhs => rw [hv v]
    rw [map_add, map_smul, map_smul]; rfl
  have g00 := hG e₀ e₀
  have g01 := hG e₀ e₁
  have g10 := hG e₁ e₀
  have g11 := hG e₁ e₁
  rw [hGv] at g00 g01 g10 g11
  have hs' := hsym e₁ e₀
  simp only [hin] at h00 h01 h11 hs g00 g01 g10 g11
  simp at h00 h01 h11 hs g00 g01 g10 g11
  have hd2 : LinearMap.det (S : E2 →ₗ[ℝ] E2) ^ 2 = B e₀ 0 * B e₁ 1 - B e₁ 0 * B e₀ 1 := by
    rw [hdet, ← h00, ← h11, ← hs, ← h01]; ring
  have hmul : LinearMap.det (S : E2 →ₗ[ℝ] E2) ^ 2 * detForm G = 1 := by
    have h1 : (B e₀ 0 * G e₀ e₀ + B e₀ 1 * G e₁ e₀) * (B e₁ 0 * G e₀ e₁ + B e₁ 1 * G e₁ e₁) -
        (B e₀ 0 * G e₀ e₁ + B e₀ 1 * G e₁ e₁) * (B e₁ 0 * G e₀ e₀ + B e₁ 1 * G e₁ e₀) = 1 := by
      rw [g00, g01, g10, g11]; ring
    rw [hd2, detForm]
    linear_combination h1 + (B e₀ 0 * B e₁ 1 - B e₁ 0 * B e₀ 1) * G e₀ e₁ * hs'
  have hdf : detForm G = (|LinearMap.det (S : E2 →ₗ[ℝ] E2)|⁻¹) ^ 2 := by
    rw [inv_pow, sq_abs]
    exact eq_inv_of_mul_eq_one_right hmul
  rw [chartDensity]
  change _ = √(detForm G)
  rw [hdf, Real.sqrt_sq (by positivity)]

/-- The weighted variance of the momenta of a cycle, for the metric at the point `y`. -/
def cycleVar (g : Metric X) (x₀ : X) (m : ℕ) (s : ℕ → ℝ) (θ : ℕ → E2) (y : E2) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), s j * covSq g x₀ (cycleEta θ j) y -
    covSq g x₀ (∑ j ∈ Finset.range (m + 1), s j • cycleEta θ j) y

/-- The expansion of a weighted sum of squares around the barycenter. -/
theorem sum_mul_norm_sub_sq {J : Type*} (I : Finset J) {s : J → ℝ} (hs : ∑ j ∈ I, s j = 1)
    (p : J → E2) (w : E2) : ∑ j ∈ I, s j * ‖w - p j‖ ^ 2 =
      (∑ j ∈ I, s j * ‖p j‖ ^ 2 - ‖∑ j ∈ I, s j • p j‖ ^ 2) + ‖w - ∑ j ∈ I, s j • p j‖ ^ 2 := by
  have h1 : ∀ j ∈ I, s j * ‖w - p j‖ ^ 2 =
      s j * ‖w‖ ^ 2 - 2 * (s j * ⟪w, p j⟫_ℝ) + s j * ‖p j‖ ^ 2 := fun j _ ↦ by
    rw [norm_sub_sq_real]; ring
  have h2 : ∑ j ∈ I, s j * ⟪w, p j⟫_ℝ = ⟪w, ∑ j ∈ I, s j • p j⟫_ℝ := by
    rw [inner_sum]; simp [real_inner_smul_right]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h2, ← Finset.sum_mul, hs, norm_sub_sq_real]
  ring

theorem norm_cycleEta_le {θ : ℕ → E2} {Θ : ℝ} (hθ : ∀ j, ‖θ j‖ ≤ Θ) {m j : ℕ} (hj : j ≤ m) :
    ‖cycleEta θ j‖ ≤ m * Θ := by
  have hΘ : 0 ≤ Θ := (norm_nonneg _).trans (hθ 0)
  refine (norm_sum_le_of_le _ fun l _ ↦ hθ l).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr

variable {ι : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ} {x₀ : X} {K : Set E2}

/-- **The phase of a cycle is a quadratic polynomial** with uniform bounds. -/
theorem exists_quadPhase (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (m : ℕ) (Θ : ℝ) :
    ∃ c > 0, ∃ V, ∀ i, ∀ y ∈ K, ∀ {s : ℕ → ℝ}, (∀ j, 0 ≤ s j) →
      ∑ j ∈ Finset.range (m + 1), s j = 1 → ∀ {θ : ℕ → E2}, (∀ j, ‖θ j‖ ≤ Θ) → ∀ {e : ℕ}, e ≤ m →
      QuadPhase c V (chartDensity (β i) x₀ y) (cycleVar (β i) x₀ m s θ y)
        fun ξ ↦ cyclePhi (β i) x₀ m s θ e ξ y := by
  obtain ⟨c, hc, C, hC, hcov⟩ := exists_covNorm_bounds hσ hβ hK hKt
  refine ⟨c, hc, C * (m * Θ + m * Θ), fun i y hy {s} hs hs1 {θ} hθ {e} he ↦ ?_⟩
  obtain ⟨S, hS⟩ := exists_covFrame (β i) x₀ (hKt hy)
  have hSq : ∀ θ, covSq (β i) x₀ θ y = ‖S θ‖ ^ 2 := fun θ ↦ by
    rw [← (covNorm_sq (β i) x₀ (hKt hy) θ).1, hS]
  set I := Finset.range (m + 1)
  set b := ∑ j ∈ I, s j • cycleEta θ j
  have hSb : S b = ∑ j ∈ I, s j • S (cycleEta θ j) := by simp only [b, map_sum, map_smul]
  have hexp := fun w ↦ sum_mul_norm_sub_sq I hs1 (fun j ↦ S (cycleEta θ j)) w
  have hvar : cycleVar (β i) x₀ m s θ y =
      ∑ j ∈ I, s j * ‖S (cycleEta θ j)‖ ^ 2 - ‖∑ j ∈ I, s j • S (cycleEta θ j)‖ ^ 2 := by
    simp only [cycleVar, hSq]; rw [← hSb]
  refine ⟨S, S (cycleEta θ e - b), fun ξ ↦ ?_, ?_, fun ξ ↦ ?_, ?_, ?_⟩
  · have h1 := hexp (S (ξ + cycleEta θ e))
    rw [← hvar, ← hSb, ← map_sub] at h1
    rw [← map_add, ← add_sub_assoc, ← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hSq, map_sub]
  · have h1 := hexp (∑ j ∈ I, s j • S (cycleEta θ j))
    rw [← hvar, sub_self, norm_zero] at h1
    have h2 : 0 ≤ ∑ j ∈ I, s j * ‖∑ j ∈ I, s j • S (cycleEta θ j) - S (cycleEta θ j)‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j) (sq_nonneg _)
    linarith
  · rw [← hS]; exact (hcov i y hy ξ).1
  · rw [← hS]
    refine (hcov i y hy _).2.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (norm_cycleEta_le hθ he) ?_)) hC.le)
    calc ‖b‖ ≤ ∑ j ∈ I, s j * (m * Θ) := norm_sum_le_of_le _ fun j hj ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hs j)]
          exact mul_le_mul_of_nonneg_left (norm_cycleEta_le hθ
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) (hs j)
      _ = _ := by rw [← Finset.sum_mul, hs1, one_mul]
  · exact inv_abs_det_covFrame (β i) (hKt hy) hS

end HearSurface
