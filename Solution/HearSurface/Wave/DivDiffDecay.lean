module

public import Solution.HearSurface.LocalTests.Cyclic
public import Solution.HearSurface.Kernels.HeatRep

/-!
# The decay of the divided differences

The divided difference `G[x₁, …, x_k]` of a function with an integral representation by exponentials
decays in the nodes: it is at most a constant times `∏_j min(1, 2/x_j)`, the product over all nodes
but one (`norm_divDiff_le_prod_erase`). If `G` vanishes beyond `1`, the divided difference vanishes
unless one node is at most `1`, and the product over all nodes bounds it (`exists_norm_divDiff_Gk_le`).
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff

/-- The weight `min(1, 2/x)` of a node `x ≥ 0`, written as `2 / max(x, 2)`. -/
def nodeWeight (x : ℝ) : ℝ := 2 / max x 2

theorem nodeWeight_pos (x : ℝ) : 0 < nodeWeight x :=
  div_pos two_pos (two_pos.trans_le (le_max_right _ _))

theorem nodeWeight_le_one (x : ℝ) : nodeWeight x ≤ 1 :=
  div_le_one_of_le₀ (le_max_right _ _) (zero_le_two.trans (le_max_right _ _))

theorem nodeWeight_eq_one {x : ℝ} (hx : x ≤ 2) : nodeWeight x = 1 := by
  rw [nodeWeight, max_eq_right hx, div_self two_ne_zero]

/-- `∫₀¹ e^{-sx/2} ds ≤ min(1, 2/x)` for `x ≥ 0`. -/
theorem integral_exp_neg_half_le {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in Icc (0 : ℝ) 1, Real.exp (-(s * x / 2)) ≤ nodeWeight x := by
  rcases le_total x 2 with h2x | h2x
  · rw [nodeWeight_eq_one h2x]
    calc ∫ s in Icc (0 : ℝ) 1, Real.exp (-(s * x / 2)) ≤ ∫ s in Icc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
            (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc fun s hs ↦ ?_
          have : 0 ≤ s * x := mul_nonneg hs.1 hx
          exact Real.exp_le_one_iff.2 (by linarith)
      _ = 1 := by simp
  · have hx0 : 0 < x := by linarith
    rw [nodeWeight, max_eq_left h2x, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ -(2 / x) * Real.exp (-(s * x / 2)))
        (Real.exp (-(s * x / 2))) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s * x / 2)) (-(1 * x / 2)) s :=
        (((hasDerivAt_id s).mul_const x).div_const 2).neg
      convert (h1.exp.const_mul (-(2 / x))) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have := Real.exp_pos (-(1 * x / 2))
    have h2 : 0 < 2 / x := by positivity
    simp only [zero_mul, zero_div, neg_zero, Real.exp_zero]
    nlinarith

/-- `∫_{Σ_{k-1}} e^{-∑ s_j x_j / 2} ds ≤ ∏_{j < k - 1} min(1, 2/x_j)` for nonnegative nodes. -/
theorem setIntegral_simplex_exp_le (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∫ s in simplexChart n, Real.exp (-((∑ j, simplexPoint (k := n + 1) s j * x j) / 2)) ≤
      ∏ j : Fin n, nodeWeight (x j.castSucc) := by
  have hsub : simplexChart n ⊆ univ.pi fun _ ↦ Icc (0 : ℝ) 1 := fun s hs l _ ↦
    mem_Icc_of_mem_simplexChart hs l
  have hc1 : Continuous fun s : Fin n → ℝ ↦
      Real.exp (-((∑ j, simplexPoint (k := n + 1) s j * x j) / 2)) :=
    Real.continuous_exp.comp (((continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp (continuous_simplexPoint (k := n + 1))).mul
        continuous_const).div_const _).neg)
  have hc2 : Continuous fun s : Fin n → ℝ ↦ ∏ j, Real.exp (-(s j * x j.castSucc / 2)) := by
    fun_prop
  have hcomp : IsCompact (univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hint2 := hc2.continuousOn.integrableOn_compact (μ := volume) hcomp
  calc ∫ s in simplexChart n, Real.exp (-((∑ j, simplexPoint (k := n + 1) s j * x j) / 2))
      ≤ ∫ s in simplexChart n, ∏ j, Real.exp (-(s j * x j.castSucc / 2)) := by
        refine setIntegral_mono_on ((hc1.continuousOn.integrableOn_compact hcomp).mono_set hsub)
          (hint2.mono_set hsub) (measurableSet_simplexChart n) fun s hs ↦ ?_
        rw [← Real.exp_sum]
        refine Real.exp_le_exp.2 ?_
        rw [Fin.sum_univ_castSucc]
        simp only [simplexPoint_castSucc, simplexPoint_last]
        have h1 : 0 ≤ (1 - ∑ l, s l) * x (Fin.last n) :=
          mul_nonneg (sub_nonneg.2 hs.2) (hx _)
        rw [Finset.sum_neg_distrib, ← Finset.sum_div]
        linarith
    _ ≤ ∫ s in univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1, ∏ j, Real.exp (-(s j * x j.castSucc / 2)) :=
        setIntegral_mono_set hint2 (Eventually.of_forall fun s ↦
          Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le) (Eventually.of_forall hsub)
    _ = ∏ j : Fin n, ∫ s in Icc (0 : ℝ) 1, Real.exp (-(s * x j.castSucc / 2)) := by
        rw [volume_pi, Measure.restrict_pi_pi]
        exact integral_fintype_prod_eq_prod (𝕜 := ℝ)
          (fun (j : Fin n) (s : ℝ) ↦ Real.exp (-(s * x j.castSucc / 2)))
    _ ≤ _ := Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun s ↦ (Real.exp_pos _).le)
        fun j _ ↦ integral_exp_neg_half_le (hx _)

/-- **The decay of the divided differences**, the product over all nodes but one. -/
theorem norm_divDiff_le_prod_erase {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) {w : ℝ → ℂ}
    (hwm : AEStronglyMeasurable w) {n : ℕ} (hw : Integrable fun ξ ↦ (1 + |ξ|) ^ n * ‖w ξ‖)
    (hGw : ∀ lam, 0 ≤ lam →
      G lam = ∫ ξ, w ξ * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam)))
    (b : Fin (n + 1)) : ∀ (x : Fin (n + 1) → ℝ), (∀ j, 0 ≤ x j) →
    ‖divDiff G x‖ ≤ (∫ ξ, (1 + |ξ|) ^ n * ‖w ξ‖) *
      ∏ j ∈ Finset.univ.erase b, nodeWeight (x j) := by
  induction b using Fin.reverseInduction with
  | last =>
    intro x hx
    have hprod : ∏ j ∈ Finset.univ.erase (Fin.last n), nodeWeight (x j) =
        ∏ j : Fin n, nodeWeight (x j.castSucc) := by
      have h1 := Finset.mul_prod_erase Finset.univ (fun j ↦ nodeWeight (x j))
        (Finset.mem_univ (Fin.last n))
      rw [Fin.prod_univ_castSucc, mul_comm] at h1
      exact mul_right_cancel₀ (nodeWeight_pos _).ne' h1
    rw [(divDiff_eq_integral_weight hG hwm hw hGw x hx).2, hprod, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hw.mul_const _) (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, mul_comm ((1 + |ξ|) ^ n), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold divDiff simplexIntegral
    simp only [iteratedDeriv_cexp_neg_mul, add_tsub_cancel_right]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul, norm_pow, norm_neg, norm_cexp_neg_half_sub_I_mul]
    rw [integral_const_mul]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_one_half_sub_I_mul_le ξ) n)
      (setIntegral_simplex_exp_le n x hx) (integral_nonneg fun s ↦ (Real.exp_pos _).le)
      (by positivity)
  | cast b ih =>
    intro x hx
    have h1 := ih (x ∘ (finRotate (n + 1)).symm) fun j ↦ hx _
    have h2 : divDiff G (x ∘ (finRotate (n + 1)).symm) = divDiff G x := by
      rw [← divDiff_comp_finRotate G (x ∘ (finRotate (n + 1)).symm)]
      congr 1
      funext j
      simp
    rw [h2] at h1
    refine h1.trans_eq ?_
    congr 1
    refine (Finset.prod_equiv (finRotate (n + 1)) (fun j ↦ ?_) fun j _ ↦ by simp).symm
    have h3 : finRotate (n + 1) b.castSucc = b.succ := finRotate_of_lt b.isLt
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    rw [← h3, (finRotate (n + 1)).injective.eq_iff]

/-- **The decay of the divided differences of `G_k`** for a test that vanishes on `[1, ∞)`: the
divided difference vanishes if all nodes exceed `1`, and it is at most a constant times
`∏_j min(1, 2/x_j)`. -/
theorem exists_norm_divDiff_Gk_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C, 0 ≤ C ∧ ∀ F : ℝ → ℂ, IsTestFnBelow 1 F → ∀ x : Fin k → ℝ, (∀ j, 0 ≤ x j) →
      ((∀ j, 1 < x j) → divDiff (Gk F k) x = 0) ∧
      ‖divDiff (Gk F k) x‖ ≤ C * cNorm (k + 2) F * ∏ j, nodeWeight (x j) := by
  obtain ⟨C, hC⟩ := lemma26_weight_Gk hk 1
  refine ⟨|C|, abs_nonneg _, fun F hF x hx ↦ ?_⟩
  have hz : (∀ j, 1 < x j) → divDiff (Gk F k) x = 0 := by
    intro h1
    unfold divDiff simplexIntegral
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have h2 : 1 < ∑ j, simplexPoint s j * x j := by
      have hs1 := sum_simplexPoint_eq_one hk s
      have hs0 := simplexPoint_nonneg_of_mem hs
      rw [← hs1]
      refine Finset.sum_lt_sum (fun j _ ↦ le_mul_of_one_le_right (hs0 j) (h1 j).le) ?_
      obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < simplexPoint s j := by
        by_contra! hcon
        have := Finset.sum_nonpos hcon
        linarith
      exact ⟨j, Finset.mem_univ j, lt_mul_of_one_lt_right hj (h1 j)⟩
    have hev : Gk F k =ᶠ[𝓝 (∑ j, simplexPoint s j * x j)] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds h2] with u hu
      have : F =ᶠ[𝓝 u] fun _ ↦ 0 :=
        Filter.mem_of_superset (Ioi_mem_nhds hu) fun v hv ↦ hF.2 v (le_of_lt hv)
      rw [Gk, this.deriv_eq, deriv_const, mul_zero]
    exact (hev.iteratedDeriv_eq (k - 1)).trans (by simp)
  refine ⟨hz, ?_⟩
  by_cases hall : ∀ j, 1 < x j
  · rw [hz hall, norm_zero]
    have := cNorm_nonneg (k + 2) F
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ (nodeWeight_pos _).le)
  push Not at hall
  obtain ⟨b, hb⟩ := hall
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨w, hwm, hwi, hrep, hle⟩ := hC F hF
  refine (norm_divDiff_le_prod_erase (smooth_Gk hF.1 _) hwm hwi hrep b x hx).trans ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ nodeWeight (x j)) (Finset.mem_univ b),
    nodeWeight_eq_one (by linarith : x b ≤ 2), one_mul]
  refine mul_le_mul_of_nonneg_right (hle.trans ?_)
    (Finset.prod_nonneg fun j _ ↦ (nodeWeight_pos _).le)
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (cNorm_nonneg _ F)

end HearSurface
