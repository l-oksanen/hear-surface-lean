module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Orders of integration for the integrals of closed paths

* `integral_prod_three`: the order of integration of a triple integral.
* `norm_integral_mul_prod_integral_le`: a bound of an integral with factors that are superpositions
  of plane waves.
* `norm_path_prod_sub_prod_le`: the change of a product under a change of its factors.
* `locallyIntegrable_prod_fst`: products of rough factors in separate variables.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

/-- **The order of integration of a triple integral.** -/
theorem integral_prod_three {X Y V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace V] {μ : Measure X} {ν : Measure Y} {ρ : Measure V} [SFinite μ] [SFinite ν]
    [SFinite ρ] {f : X × Y × V → ℂ} (hf : Integrable f (μ.prod (ν.prod ρ))) :
    ∫ p, f p ∂(μ.prod (ν.prod ρ)) = ∫ v, ∫ x, ∫ y, f (x, y, v) ∂ν ∂μ ∂ρ := by
  have hp := measurePreserving_prodAssoc μ ν ρ
  have h1 : Integrable (fun q : (X × Y) × V ↦ f (q.1.1, q.1.2, q.2)) ((μ.prod ν).prod ρ) :=
    (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  rw [← hp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  change ∫ q : (X × Y) × V, f (q.1.1, q.1.2, q.2) ∂((μ.prod ν).prod ρ) = _
  rw [integral_prod_symm _ h1]
  refine integral_congr_ae ?_
  filter_upwards [h1.prod_left_ae] with v hv
  exact integral_prod (fun p : X × Y ↦ f (p.1, p.2, v)) hv

/-- The change of a product of `n` factors with bounds `a_j` and differences at most `δ a_j`. -/
theorem norm_path_prod_sub_prod_le {ι : Type*} (s : Finset ι) {f g : ι → ℂ} {a : ι → ℝ} {δ : ℝ}
    (hf : ∀ j ∈ s, ‖f j‖ ≤ a j) (hg : ∀ j ∈ s, ‖g j‖ ≤ a j) (hδ : ∀ j ∈ s, ‖f j - g j‖ ≤ δ * a j) :
    ‖∏ j ∈ s, f j - ∏ j ∈ s, g j‖ ≤ s.card * δ * ∏ j ∈ s, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have ih' := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)) fun j hj ↦ hδ j (Finset.mem_insert_of_mem hj)
    have hmem := Finset.mem_insert_self i s
    have ha : ∀ j ∈ insert i s, 0 ≤ a j := fun j hj ↦ (norm_nonneg _).trans (hf j hj)
    have hP : ‖∏ j ∈ s, f j‖ ≤ ∏ j ∈ s, a j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi]
    have e : f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
        (f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (hδ i hmem) hP (norm_nonneg _) ((norm_nonneg _).trans (hδ i hmem))
    have h2 := mul_le_mul (hg i hmem) ih' (norm_nonneg _) (ha i hmem)
    push_cast
    nlinarith [h1, h2]

/-- Products of integrable factors in separate variables, times a function of further variables,
are locally integrable. -/
theorem locallyIntegrable_prod_fst {ι X Y : Type*} [Fintype ι] [TopologicalSpace X]
    [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure X} [SigmaFinite μ]
    {ν : Measure Y} [IsLocallyFiniteMeasure ν] [SFinite ν] (s : Finset ι) {F : ι → X → ℂ}
    [LocallyCompactSpace Y] [IsFiniteMeasureOnCompacts ν]
    (hF : ∀ j ∈ s, Integrable (F j) μ) [IsLocallyFiniteMeasure μ] :
    LocallyIntegrable (fun y : (ι → X) × Y ↦ ∏ j ∈ s, F j (y.1 j))
      ((Measure.pi fun _ ↦ μ).prod ν) := by
  classical
  intro y
  -- a neighborhood on which the measure of the remaining variables is finite
  have hO : ∀ j, ∃ O ∈ 𝓝 (y.1 j), μ O < ⊤ := fun j ↦ by
    obtain ⟨O, hO, h⟩ := μ.finiteAt_nhds (y.1 j)
    exact ⟨O, hO, h⟩
  choose O hO hOf using hO
  obtain ⟨V, hV, hVf⟩ := ν.finiteAt_nhds y.2
  refine ⟨(Set.pi univ O) ×ˢ V, prod_mem_nhds (set_pi_mem_nhds finite_univ fun j _ ↦ hO j) hV, ?_⟩
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_pi_pi]
  have : ∀ j, IsFiniteMeasure (μ.restrict (O j)) := fun j ↦ ⟨by simpa using hOf j⟩
  have : IsFiniteMeasure (ν.restrict V) := ⟨by simpa using hVf⟩
  have h1 : Integrable (fun x : ι → X ↦ ∏ j, (if j ∈ s then F j (x j) else 1))
      (Measure.pi fun j ↦ μ.restrict (O j)) := by
    refine Integrable.fintype_prod (f := fun j x ↦ if j ∈ s then F j x else 1) fun j ↦ ?_
    by_cases hj : j ∈ s
    · simp only [hj, ite_true]; exact (hF j hj).restrict
    · simp only [hj, ite_false]; exact integrable_const _
  have h2 : Integrable (fun x : ι → X ↦ ∏ j ∈ s, F j (x j)) (Measure.pi fun j ↦ μ.restrict (O j)) := by
    refine h1.congr (Eventually.of_forall fun x ↦ ?_)
    simp [Finset.prod_ite_mem]
  exact h2.comp_fst (ν.restrict V)

section Superposition

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- **Superpositions of plane waves.** Let the factors `f_j` be integrals of plane waves in the
variables `π_j(y)`, with the densities `A_j`. If the integrals of `g` against the products of the
plane waves are at most `B` for all momenta in the supports of the densities, then the integral of
`g ∏ f_j` is at most `B ∏ ‖A_j‖₁`. -/
theorem norm_integral_mul_prod_integral_le {E ι : Type*} [Fintype ι] [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ]
    {pr : ι → E → W}
    (hpr : ∀ j, Continuous (pr j)) {A : ι → W → ℂ} (hA : ∀ j, Integrable (A j)) {g : E → ℂ}
    (hg : Integrable g μ) {h B : ℝ}
    (hB : ∀ θ : ι → W, (∀ j, A j (θ j) ≠ 0) →
      ‖∫ y, g y * Complex.exp (Complex.I * ((∑ j, ⟪pr j y, θ j⟫_ℝ : ℝ) : ℂ) / h) ∂μ‖ ≤ B) :
    ‖∫ y, g y * ∏ j, (∫ θ, Complex.exp (Complex.I * ⟪pr j y, θ⟫_ℝ / h) * A j θ) ∂μ‖ ≤
      B * ∏ j, ∫ θ, ‖A j θ‖ := by
  have hAp : Integrable (fun θ : ι → W ↦ ∏ j, A j (θ j)) := Integrable.fintype_prod hA
  have hn : ∀ (x : ℝ), ‖Complex.exp (Complex.I * (x : ℂ) / h)‖ = 1 := fun x ↦ by
    have : Complex.I * (x : ℂ) / h = ((x / h : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hint : Integrable (fun q : E × (ι → W) ↦ g q.1 * (∏ j, A j (q.2 j)) *
      Complex.exp (Complex.I * ((∑ j, ⟪pr j q.1, q.2 j⟫_ℝ : ℝ) : ℂ) / h)) (μ.prod volume) := by
    refine (hg.mul_prod hAp).mul_bdd (c := 1) ?_ (Eventually.of_forall fun q ↦ (hn _).le)
    have : Continuous fun q : E × (ι → W) ↦ ∑ j, ⟪pr j q.1, q.2 j⟫_ℝ :=
      continuous_finsetSum _ fun j _ ↦ ((hpr j).comp continuous_fst).inner
        ((continuous_apply j).comp continuous_snd)
    exact (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp this)).div_const _)).aestronglyMeasurable
  have h1 : ∀ y, g y * ∏ j, ∫ θ, Complex.exp (Complex.I * ⟪pr j y, θ⟫_ℝ / h) * A j θ =
      ∫ θ : ι → W, g y * (∏ j, A j (θ j)) *
        Complex.exp (Complex.I * ((∑ j, ⟪pr j y, θ j⟫_ℝ : ℝ) : ℂ) / h) := fun y ↦ by
    rw [← integral_fintype_prod_volume_eq_prod, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    simp only
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, mul_assoc, mul_comm (∏ j, A j (θ j))]
    congr 3
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
  simp only [h1]
  rw [integral_integral_swap hint]
  have h2 : ∀ θ : ι → W, ‖∫ y, g y * (∏ j, A j (θ j)) *
      Complex.exp (Complex.I * ((∑ j, ⟪pr j y, θ j⟫_ℝ : ℝ) : ℂ) / h) ∂μ‖ ≤
        B * ∏ j, ‖A j (θ j)‖ := fun θ ↦ by
    have e : ∀ y, g y * (∏ j, A j (θ j)) *
        Complex.exp (Complex.I * ((∑ j, ⟪pr j y, θ j⟫_ℝ : ℝ) : ℂ) / h) = (∏ j, A j (θ j)) *
          (g y * Complex.exp (Complex.I * ((∑ j, ⟪pr j y, θ j⟫_ℝ : ℝ) : ℂ) / h)) := fun y ↦ by ring
    simp only [e]
    rw [integral_const_mul, norm_mul, norm_prod, mul_comm]
    by_cases h0 : ∀ j, A j (θ j) ≠ 0
    · exact mul_le_mul_of_nonneg_right (hB θ h0) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    · push Not at h0
      obtain ⟨j, hj⟩ := h0
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, norm_zero]), mul_zero, mul_zero]
  refine (norm_integral_le_of_norm_le ?_ (Eventually.of_forall h2)).trans_eq ?_
  · exact (Integrable.fintype_prod fun j ↦ (hA j).norm).const_mul B
  · rw [integral_const_mul, integral_fintype_prod_volume_eq_prod fun j θ ↦ ‖A j θ‖]

end Superposition

end HearSurface
