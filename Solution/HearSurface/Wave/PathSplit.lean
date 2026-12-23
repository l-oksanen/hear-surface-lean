module

public import Solution.HearSurface.Wave.PathBound

/-!
# Factors that are nearly superpositions of plane waves

`norm_integral_prod_mul_le`: the integral of a product of functions of the vertices against an
amplitude is estimated by the integrals with plane waves at the varied vertices, if the functions of
the varied vertices are close to superpositions of plane waves.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- A superposition of plane waves. -/
def pathWaveSum (h : ℝ) (A : E2 → ℂ) (z : E2) : ℂ :=
  ∫ θ, Complex.exp (Complex.I * ⟪z, θ⟫_ℝ / h) * A θ

theorem norm_exp_I_div (x h : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ) / h)‖ = 1 := by
  have : Complex.I * (x : ℂ) / h = ((x / h : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem continuous_pathWaveSum (h : ℝ) {A : E2 → ℂ} (hA : Integrable A) : Continuous (pathWaveSum h A) := by
  refine continuous_of_dominated (bound := fun θ ↦ ‖A θ‖) (fun z ↦ ?_) (fun z ↦ ?_) hA.norm ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hA.aestronglyMeasurable
  · exact Eventually.of_forall fun θ ↦ by rw [norm_mul, norm_exp_I_div, one_mul]
  · exact Eventually.of_forall fun θ ↦ by fun_prop

theorem norm_waveSum_le (h : ℝ) (A : E2 → ℂ) (z : E2) : ‖pathWaveSum h A z‖ ≤ ∫ θ, ‖A θ‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  simp only [norm_mul, norm_exp_I_div, one_mul]

/-- **Factors that are nearly superpositions of plane waves.** -/
theorem norm_integral_prod_mul_le {n : ℕ} (J : Finset (Fin n)) {K : Set E2} {M V : ℝ}
    (hK : IsCompact K)
    (hV : ∀ F : Fin n → E2 → ℂ, (∀ j ∈ Jᶜ, Integrable (F j)) →
      ∫ y in pathBox n K M, ‖∏ j ∈ Jᶜ, F j (y.1 j)‖ ≤ V * ∏ j ∈ Jᶜ, ∫ z, ‖F j z‖)
    {F A : Fin n → E2 → ℂ} (hF : ∀ j, Integrable (F j)) (hA : ∀ j ∈ J, Integrable (A j))
    {g : PathVar n → ℂ} (hg : Continuous g) (hgs : tsupport g ⊆ pathBox n K M) {Cg h B δ : ℝ}
    (hCg : ∀ y, ‖g y‖ ≤ Cg) (hδ : 0 ≤ δ) {a : Fin n → ℝ} (ha1 : ∀ j ∈ J, ∀ z, ‖F j z‖ ≤ a j)
    (ha2 : ∀ j ∈ J, ∀ z, ‖pathWaveSum h (A j) z‖ ≤ a j)
    (ha3 : ∀ j ∈ J, ∀ z, ‖F j z - pathWaveSum h (A j) z‖ ≤ δ * a j)
    (hB : ∀ θ : Fin n → E2, (∀ j ∈ J, A j (θ j) ≠ 0) → (∀ j ∉ J, θ j = 0) →
      ‖∫ y : PathVar n, (∏ j ∈ Jᶜ, F j (y.1 j)) * (g y *
        Complex.exp (Complex.I * ((∑ j ∈ J, ⟪y.1 j, θ j⟫_ℝ : ℝ) : ℂ) / h))‖ ≤ B) :
    ‖∫ y : PathVar n, (∏ j, F j (y.1 j)) * g y‖ ≤
      B * (∏ j ∈ J, ∫ θ, ‖A j θ‖) +
        n * δ * (∏ j ∈ J, a j) * Cg * (V * ∏ j ∈ Jᶜ, ∫ z, ‖F j z‖) := by
  classical
  have hbox := isCompact_pathBox n hK M
  have hgc : HasCompactSupport g := hbox.of_isClosed_subset (isClosed_tsupport g) hgs
  have hloc : LocallyIntegrable (fun y : PathVar n ↦ ∏ j ∈ Jᶜ, F j (y.1 j)) :=
    locallyIntegrable_prod_fst (Y := (Fin n → E2) × (Fin n → E2)) (ν := volume)
      Jᶜ (μ := volume) fun j _ ↦ hF j
  have hFi : ∀ j ∈ J, AEStronglyMeasurable (fun y : PathVar n ↦ F j (y.1 j)) := fun j _ ↦ by
    have h1 := (locallyIntegrable_prod_fst (Y := (Fin n → E2) × (Fin n → E2)) (ν := volume)
      {j} (μ := volume) fun j _ ↦ hF j).aestronglyMeasurable
    simp only [Finset.prod_singleton] at h1
    exact h1
  set m : PathVar n → ℂ := fun y ↦ ∏ j ∈ Jᶜ, F j (y.1 j)
  set pF : PathVar n → ℂ := fun y ↦ ∏ j ∈ J, F j (y.1 j)
  set pf : PathVar n → ℂ := fun y ↦ ∏ j ∈ J, pathWaveSum h (A j) (y.1 j)
  have hmg : Integrable (fun y ↦ m y * g y) := integrable_mul_of_tsupport hgc hloc hg subset_rfl
  have hpf : Continuous pf := continuous_finsetProd _ fun j hj ↦
    (continuous_pathWaveSum h (hA j hj)).comp (by fun_prop)
  have hpFm : AEStronglyMeasurable pF := Finset.aestronglyMeasurable_fun_prod _ hFi
  have ha0 : ∀ j ∈ J, 0 ≤ a j := fun j hj ↦ (norm_nonneg _).trans (ha1 j hj 0)
  have hpfb : ∀ y, ‖pf y‖ ≤ ∏ j ∈ J, a j := fun y ↦ by
    rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ha2 j hj _
  have hdif : ∀ y, ‖pF y - pf y‖ ≤ n * δ * ∏ j ∈ J, a j := fun y ↦ by
    refine (norm_path_prod_sub_prod_le J (fun j hj ↦ ha1 j hj _) (fun j hj ↦ ha2 j hj _)
      fun j hj ↦ ha3 j hj _).trans ?_
    have h1 : (J.card : ℝ) ≤ n := by
      have := Finset.card_le_univ J
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h2 : 0 ≤ ∏ j ∈ J, a j := Finset.prod_nonneg ha0
    gcongr
  have hi1 : Integrable (fun y ↦ m y * g y * pf y) :=
    hmg.mul_bdd (c := ∏ j ∈ J, a j) hpf.aestronglyMeasurable (Eventually.of_forall hpfb)
  have hi2 : Integrable (fun y ↦ m y * g y * (pF y - pf y)) :=
    hmg.mul_bdd (c := n * δ * ∏ j ∈ J, a j) (hpFm.sub hpf.aestronglyMeasurable)
      (Eventually.of_forall hdif)
  have e : ∫ y : PathVar n, (∏ j, F j (y.1 j)) * g y =
      (∫ y, m y * g y * pf y) + ∫ y, m y * g y * (pF y - pf y) := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [m, pF]
    rw [← Finset.prod_mul_prod_compl J]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h1 := norm_integral_mul_prod_integral_le (μ := (volume : Measure (PathVar n)))
      (pr := fun (j : J) (y : PathVar n) ↦ y.1 j) (fun j ↦ by fun_prop) (A := fun j : J ↦ A j)
      (fun j ↦ hA j j.2) hmg (h := h) (B := B) fun θ hθ ↦ ?_
    · have h2 : ∀ y : PathVar n, m y * g y * pf y = m y * g y * ∏ j : J,
          (∫ θ, Complex.exp (Complex.I * ⟪y.1 j, θ⟫_ℝ / h) * A j θ) := fun y ↦ by
        congr 1
        exact (Finset.prod_coe_sort J fun j ↦ pathWaveSum h (A j) (y.1 j)).symm
      simp only [h2]
      refine h1.trans_eq ?_
      rw [Finset.prod_coe_sort J fun j ↦ ∫ θ, ‖A j θ‖]
    · set θ' : Fin n → E2 := fun j ↦ if hj : j ∈ J then θ ⟨j, hj⟩ else 0
      have h2 := hB θ' (fun j hj ↦ by simp only [θ', hj, dite_true]; exact hθ ⟨j, hj⟩)
        fun j hj ↦ by simp [θ', hj]
      refine le_of_eq_of_le (congrArg _ (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))) h2
      simp only [m]
      rw [mul_assoc]
      congr 5
      rw [← Finset.sum_coe_sort J]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by simp [θ']
  · have hms : ∀ y ∉ pathBox n K M, m y * g y * (pF y - pf y) = 0 := fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hgs h), mul_zero, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hms]
    have hmi : IntegrableOn m (pathBox n K M) := hloc.integrableOn_isCompact hbox
    have hC0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
    have hP0 : 0 ≤ ∏ j ∈ J, a j := Finset.prod_nonneg ha0
    refine (norm_integral_le_of_norm_le (hmi.norm.const_mul (Cg * (n * δ * ∏ j ∈ J, a j)))
      (Eventually.of_forall fun y ↦ ?_)).trans ?_
    · rw [norm_mul, norm_mul]
      calc ‖m y‖ * ‖g y‖ * ‖pF y - pf y‖ ≤ ‖m y‖ * Cg * (n * δ * ∏ j ∈ J, a j) := by
            gcongr
            · exact hCg y
            · exact hdif y
        _ = _ := by ring
    · rw [integral_const_mul]
      calc _ ≤ Cg * (n * δ * ∏ j ∈ J, a j) * (V * ∏ j ∈ Jᶜ, ∫ z, ‖F j z‖) :=
            mul_le_mul_of_nonneg_left (hV F fun j _ ↦ hF j) (by positivity)
        _ = _ := by ring

end HearSurface
