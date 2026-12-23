module

public import Solution.HearSurface.Comparison9.DropLow
public import Solution.HearSurface.CubicProducts
public import Solution.HearSurface.Bridges

/-!
# The cubic coefficient of the test for `[1.03, 1.07]` near the labels (proof of Lemma 47)

* `cubicMult_eq_zero_near_labels`: the cubic multiplier of the test vanishes for triangles with
  sides in `[0.99, 1.01]`.
* `exists_cubic_near_labels`: the cubic coefficient of a field near the labels is small.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The squared circumradius of a triangle with sides in `[0.99, 1.01]` exceeds `1.07²/4`, so the
cubic multiplier of a test for `[1.03, 1.07]` vanishes there. -/
theorem cubicMult_eq_zero_near_labels {χ : ℝ → ℝ} (hχ : IsTestFor 1.03 1.07 χ) {q : Fin 3 → ℝ}
    (hq : ∀ j, q j ∈ Icc (0.99 : ℝ) 1.01) :
    (IsAcute (q 0) (q 1) (q 2) ∧ ∀ j, q j < threshold χ) ∧
      cubicMult χ (q 0) (q 1) (q 2) = 0 := by
  have hloc : IsLocalTest ((1.03 : ℝ) ^ 2 / 4) ((1.07 : ℝ) ^ 2 / 4) χ :=
    ⟨hχ.1, hχ.2.2.2.2.trans Ioo_subset_Icc_self⟩
  have hthr : 1.03 < threshold χ := hχ.lt_threshold (by norm_num)
  have hac := isAcute_of_mem hq
  have hlt : ∀ j, q j < threshold χ := fun j ↦ by linarith [(hq j).2]
  refine ⟨⟨hac, hlt⟩, ?_⟩
  have hU : (0.32 : ℝ) ≤ circumSq (q 0) (q 1) (q 2) := (circumSq_mem_of_mem hq).1
  have hz : χ (circumSq (q 0) (q 1) (q 2)) = 0 := hloc.eq_zero_of_lt (by norm_num at hU ⊢; linarith)
  rw [(lemma31_cubic_multiplier hloc hχ.2.1 hac (hlt 0) (hlt 1) (hlt 2)).2,
    cubicCircumSq_eq_circumSq, hz]
  simp

/-- **The cubic coefficient near the labels** (proof of Lemma 47): for a test for `[1.03, 1.07]`
and a sum of a field with frequencies in `[0.993, 1.007]` and of a field of norm at most `D`, the
cubic coefficient is `O(h²) + O(D)` after the factor `h`, by Proposition 32. -/
theorem exists_cubic_near_labels {χ : ℝ → ℝ} (hχ : IsTestFor 1.03 1.07 χ) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric S} {h : ι → ℝ}, HasBounds16 0 n β h →
      ∃ (h₀ : ℝ) (C : ℝ), 0 < h₀ ∧ 0 ≤ C ∧ ∀ i, h i < h₀ → ∀ (w₁ w₂ : L2 (β i)) (K D : ℝ),
        HasFreqIn (β i) (h i) (Icc 0.993 1.007) w₁ → HasFreqIn (β i) (h i) (Icc 0 1.015) w₂ →
        ‖w₁‖ ≤ K → ‖w₂‖ ≤ D → D ≤ K →
        h i * ‖traceForm (β i) (h i) (primitiveF χ) 3 (fun _ ↦ ofL2 (β i) (w₂ + w₁))‖ ≤
          C * (h i ^ 2 * K ^ 3 + K ^ 2 * D) := by
  have hloc : IsLocalTest ((1.03 : ℝ) ^ 2 / 4) ((1.07 : ℝ) ^ 2 / 4) χ :=
    ⟨hχ.1, hχ.2.2.2.2.trans Ioo_subset_Icc_self⟩
  have hF := isTestFn_primitiveF hloc
  have henl : ∀ q : Fin 3 → ℝ, (∀ j, q j ∈ enlarge (Icc (0.993 : ℝ) 1.007) 0.003) →
      ∀ j, q j ∈ Icc (0.99 : ℝ) 1.01 := fun q hq j ↦ by
    obtain ⟨p, hp, hd⟩ := (Metric.infDist_lt_iff ⟨1, by norm_num⟩).1 (hq j).2
    rw [Real.dist_eq, abs_lt] at hd
    constructor <;> linarith [hp.1, hp.2]
  obtain ⟨n1, H1⟩ := prop32_product_finite (S := S) hloc hχ.2.1
    (fun _ ↦ Icc (0.993 : ℝ) 1.007) (fun _ ↦ isCompact_Icc)
    (fun _ p hp ↦ le_trans (by norm_num) hp.1) (ε := 0.003) (by norm_num)
    (fun q hq ↦ (cubicMult_eq_zero_near_labels hχ (henl q hq)).1) (fun _ _ ↦ 0)
    (fun _ ↦ contDiffOn_const) (fun q hq ↦ by
      rw [(cubicMult_eq_zero_near_labels hχ (henl q hq)).2]; simp)
  obtain ⟨n2, H2⟩ := prop32_bound_finite (S := S) hloc hχ.2.1
    (fun _ ↦ Icc (0 : ℝ) 1.015) (fun _ ↦ isCompact_Icc) (fun _ p hp ↦ hp.1)
  refine ⟨max n1 n2, fun {ι} {β} {h} hb ↦ ?_⟩
  obtain ⟨h₀, C1, hh₀, hC1⟩ := H1 (hb.mono (by exact_mod_cast le_max_left _ _))
  obtain ⟨C2, hC2⟩ := H2 (hb.mono (by exact_mod_cast le_max_right _ _))
  refine ⟨h₀, |C1| + 2 ^ 3 * |C2|, hh₀, by positivity, fun i hi w₁ w₂ K D hw₁ hw₂ hK hD hDK ↦ ?_⟩
  obtain ⟨hh0, hh1⟩ := hb.1 i
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  obtain ⟨v₁, a1, a2, a3, -, a5⟩ := exists_isBandFn_of_hasFreqIn (β i) hh0 isCompact_Icc w₁ hw₁
  obtain ⟨v₂, b1, b2, b3, -, b5⟩ := exists_isBandFn_of_hasFreqIn (β i) hh0 isCompact_Icc w₂ hw₂
  set f : Fin 2 → S → ℂ := ![v₂, v₁] with hf
  have hfb : ∀ o, EssBdd (β i) (f o) := fun o ↦ by
    fin_cases o
    · exact b3
    · exact a3
  have hfr : ∀ o, IsBandFn (β i) (h i) (Icc 0 1.015) (f o) := fun o ↦ by
    fin_cases o
    · exact b1
    · exact a1.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  have hf2 : ∀ o, lpNorm (β i) 2 (f o) ≤ K := fun o ↦ by
    fin_cases o
    · exact b5.le.trans (hD.trans hDK)
    · exact a5.le.trans hK
  have hprod : ∀ α : Fin 3 → Fin 2, (∃ p, α p ≠ 1) →
      ∏ j, lpNorm (β i) 2 (f (α j)) ≤ K ^ 2 * D := fun α ⟨p, hp⟩ ↦ by
    have hp0 : α p = 0 := by
      rcases Fin.exists_fin_two.1 ⟨α p, rfl⟩ with h | h
      · exact h
      · exact absurd h hp
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), hp0, mul_comm]
    have h1 : lpNorm (β i) 2 (f 0) ≤ D := b5.le.trans hD
    refine mul_le_mul ?_ h1 (lpNorm_nonneg _ _ _) (by positivity)
    calc ∏ j ∈ Finset.univ.erase p, lpNorm (β i) 2 (f (α j))
        ≤ ∏ _j ∈ (Finset.univ : Finset (Fin 3)).erase p, K :=
          Finset.prod_le_prod₀ (fun _ _ ↦ lpNorm_nonneg _ _ _) fun j _ ↦ hf2 _
      _ = K ^ 2 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have key := traceForm_sub_part_le hh0 (isTestFn_primitiveF hloc) (k := 3) (by norm_num) hfb 1
    (B := |C2| * (K ^ 2 * D) * (h i)⁻¹) (by positivity) fun α hα ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ hh0, mul_comm]
      refine (hC2 i (fun j ↦ f (α j)) fun j ↦ hfr _).trans ?_
      exact mul_le_mul (le_abs_self _) (hprod α hα)
        (Finset.prod_nonneg fun _ _ ↦ lpNorm_nonneg _ _ _) (abs_nonneg _)
  have main : h i * ‖traceForm (β i) (h i) (primitiveF χ) 3 (fun _ ↦ f 1)‖ ≤
      |C1| * (h i ^ 2 * K ^ 3) := by
    have k := hC1 i hi (fun _ ↦ v₁) fun _ ↦ a1
    have e0 : filterOpC (β i) (h i) ((Icc (0.993 : ℝ) 1.007).indicator fun _ ↦ (0 : ℂ)) = 0 := by
      rw [indicator_zero]
      have h1 := filterOpC_zero (β i) (h i)
      exact h1
    have e1 : ∫ x : WithMetric (β i), ∏ _j : Fin 3, (filterOpC (β i) (h i)
        ((Icc (0.993 : ℝ) 1.007).indicator fun _ ↦ (0 : ℂ)) (toL2C (β i) v₁) :
          WithMetric (β i) → ℂ) x ∂(vol (β i)) = 0 := by
      have e2 : (0 : L2C (β i) →L[ℂ] L2C (β i)) (toL2C (β i) v₁) = 0 := rfl
      rw [e0, e2]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℂ 2 (vol (β i))] with x hx
      simp only [Fin.prod_univ_three]
      rw [hx]; simp
    rw [e1, mul_zero, sub_zero, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hh0.le] at k
    refine k.trans ?_
    rw [Fin.prod_univ_three, a5]
    calc C1 * h i ^ 2 * (‖w₁‖ * ‖w₁‖ * ‖w₁‖) ≤ |C1| * h i ^ 2 * (K * K * K) := by
          have := le_abs_self C1
          gcongr
      _ = _ := by ring
  have e1 : traceForm (β i) (h i) (primitiveF χ) 3 (fun _ ↦ ofL2 (β i) (w₂ + w₁)) =
      traceForm (β i) (h i) (primitiveF χ) 3 (fun _ z ↦ f 0 z + f 1 z) :=
    traceForm_congr_ae _ _ _ fun _ ↦ by
      filter_upwards [ofL2_ae_eq (β i) (w₂ + w₁), Lp.coeFn_add w₂ w₁, a2, b2] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply]
      simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h3, h4]
      push_cast
      ring
  rw [e1]
  set T := traceForm (β i) (h i) (primitiveF χ) 3 (fun _ z ↦ f 0 z + f 1 z)
  set T1 := traceForm (β i) (h i) (primitiveF χ) 3 (fun _ ↦ f 1)
  have hT : ‖T‖ ≤ ‖T - T1‖ + ‖T1‖ := by simpa using norm_add_le (T - T1) T1
  have k3 : h i * ‖T - T1‖ ≤ 2 ^ 3 * |C2| * (K ^ 2 * D) := by
    calc h i * ‖T - T1‖ ≤ h i * (2 ^ 3 * (|C2| * (K ^ 2 * D) * (h i)⁻¹)) :=
          mul_le_mul_of_nonneg_left key hh0.le
      _ = _ := by field_simp
  have p1 : 0 ≤ |C1| * (K ^ 2 * D) := by positivity
  have p2 : 0 ≤ 2 ^ 3 * |C2| * (h i ^ 2 * K ^ 3) := by positivity
  calc h i * ‖T‖ ≤ h i * ‖T - T1‖ + h i * ‖T1‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hT hh0.le
    _ ≤ (|C1| + 2 ^ 3 * |C2|) * (h i ^ 2 * K ^ 3 + K ^ 2 * D) := by linarith

end HearSurface
