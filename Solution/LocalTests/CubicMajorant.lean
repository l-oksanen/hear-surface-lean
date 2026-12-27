module

public import Mathlib

/-!
# Majorants for the cubic form

Measure theoretic lemmas for the proof of Proposition 32:
* `norm_prod_sub_prod_le`: the difference of two products whose factors have common bounds;
* `lintegral_triple_le`: the integral of a product of three kernels along a triangle, if one of
  the kernels is bounded and the rows of all kernels have bounded integrals;
* `norm_integral_sub_le_of_chart`: the comparison of an integral with an integral in a chart.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set
open scoped ENNReal

/-- The difference of two products whose factors are bounded by `M i` and differ by at most
`ε M i`. -/
theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → ℂ} {M : ι → ℝ} {ε : ℝ}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M i) (hb : ∀ i ∈ s, ‖b i‖ ≤ M i)
    (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ ε * M i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ s.card * ε * ∏ i ∈ s, M i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
      fun j hj ↦ hab j (Finset.mem_insert_of_mem hj)
    have hi' := Finset.mem_insert_self i s
    have hM : ∀ j ∈ s, 0 ≤ M j := fun j hj ↦
      (norm_nonneg _).trans (ha j (Finset.mem_insert_of_mem hj))
    have h2 : ‖∏ j ∈ s, b j‖ ≤ ∏ j ∈ s, M j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
        hb j (Finset.mem_insert_of_mem hj)
    have hMi : 0 ≤ M i := (norm_nonneg _).trans (ha i hi')
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi]
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
    rw [e]
    calc _ ≤ ‖a i‖ * ‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ + ‖a i - b i‖ * ‖∏ j ∈ s, b j‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ M i * (s.card * ε * ∏ j ∈ s, M j) + ε * M i * ∏ j ∈ s, M j :=
          add_le_add (mul_le_mul (ha i hi') h1 (norm_nonneg _) hMi)
            (mul_le_mul (hab i hi') h2 (norm_nonneg _) ((norm_nonneg _).trans (hab i hi')))
      _ = _ := by push_cast; ring

/-- The integral along a triangle with a fixed vertex. -/
theorem lintegral_pair_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {Q : Fin 3 → Y → Y → ℝ≥0∞} (hQ : ∀ j, Measurable fun p : Y × Y ↦ Q j p.1 p.2) {A B : ℝ≥0∞}
    (hrow : ∀ j x, ∫⁻ y, Q j x y ∂μ ≤ A) (hcol : ∀ j y, ∫⁻ x, Q j x y ∂μ ≤ A)
    {l : Fin 3} (hB : ∀ x y, Q l x y ≤ B) (x : Y) :
    ∫⁻ q : Y × Y, Q 0 x q.1 * Q 1 q.1 q.2 * Q 2 q.2 x ∂(μ.prod μ) ≤ B * A ^ 2 := by
  have m0 : ∀ {Z : Type _} [MeasurableSpace Z] (j : Fin 3) {f g : Z → Y}, Measurable f →
      Measurable g → Measurable fun z ↦ Q j (f z) (g z) := fun j _ _ hf hg ↦
    (hQ j).comp (hf.prodMk hg)
  have r (j : Fin 3) (x : Y) : Measurable fun y ↦ Q j x y := m0 j measurable_const measurable_id
  have c (j : Fin 3) (x : Y) : Measurable fun y ↦ Q j y x := m0 j measurable_id measurable_const
  have k0 : Measurable fun q : Y × Y ↦ Q 1 q.1 q.2 * Q 2 q.2 x :=
    (hQ 1).mul (m0 2 measurable_snd measurable_const)
  have k1 : Measurable fun q : Y × Y ↦ Q 0 x q.1 * Q 2 q.2 x :=
    (m0 0 measurable_const measurable_fst).mul (m0 2 measurable_snd measurable_const)
  have k2 : Measurable fun q : Y × Y ↦ Q 0 x q.1 * Q 1 q.1 q.2 :=
    (m0 0 measurable_const measurable_fst).mul (hQ 1)
  fin_cases l
  · calc ∫⁻ q : Y × Y, Q 0 x q.1 * Q 1 q.1 q.2 * Q 2 q.2 x ∂(μ.prod μ)
        ≤ ∫⁻ q : Y × Y, B * (Q 1 q.1 q.2 * Q 2 q.2 x) ∂(μ.prod μ) :=
          lintegral_mono fun q ↦ by rw [mul_assoc]; exact mul_le_mul_left (hB _ _) _
      _ = B * ∫⁻ y, ∫⁻ y', Q 1 y' y * Q 2 y x ∂μ ∂μ := by
          rw [lintegral_const_mul _ k0, lintegral_prod_symm' _ k0]
      _ ≤ B * ∫⁻ y, A * Q 2 y x ∂μ := by
          gcongr with y
          rw [lintegral_mul_const _ (c 1 y)]
          gcongr
          exact hcol 1 y
      _ ≤ B * A ^ 2 := by
          rw [lintegral_const_mul _ (c 2 x), sq]
          gcongr
          exact hcol 2 x
  · calc ∫⁻ q : Y × Y, Q 0 x q.1 * Q 1 q.1 q.2 * Q 2 q.2 x ∂(μ.prod μ)
        ≤ ∫⁻ q : Y × Y, B * (Q 0 x q.1 * Q 2 q.2 x) ∂(μ.prod μ) :=
          lintegral_mono fun q ↦ by
            rw [show Q 0 x q.1 * Q 1 q.1 q.2 * Q 2 q.2 x =
              Q 1 q.1 q.2 * (Q 0 x q.1 * Q 2 q.2 x) by ring]
            exact mul_le_mul_left (hB _ _) _
      _ = B * ((∫⁻ y, Q 0 x y ∂μ) * ∫⁻ y, Q 2 y x ∂μ) := by
          rw [lintegral_const_mul _ k1, lintegral_prod_mul (r 0 x).aemeasurable (c 2 x).aemeasurable]
      _ ≤ B * A ^ 2 := by
          rw [sq]
          gcongr
          · exact hrow 0 x
          · exact hcol 2 x
  · calc ∫⁻ q : Y × Y, Q 0 x q.1 * Q 1 q.1 q.2 * Q 2 q.2 x ∂(μ.prod μ)
        ≤ ∫⁻ q : Y × Y, B * (Q 0 x q.1 * Q 1 q.1 q.2) ∂(μ.prod μ) :=
          lintegral_mono fun q ↦ by rw [mul_comm]; exact mul_le_mul_left (hB _ _) _
      _ = B * ∫⁻ y, ∫⁻ y', Q 0 x y * Q 1 y y' ∂μ ∂μ := by
          rw [lintegral_const_mul _ k2, lintegral_prod _ k2.aemeasurable]
      _ ≤ B * ∫⁻ y, Q 0 x y * A ∂μ := by
          gcongr with y
          rw [lintegral_const_mul _ (r 1 y)]
          gcongr
          exact hrow 1 y
      _ ≤ B * A ^ 2 := by
          rw [lintegral_mul_const _ (r 0 x), sq]
          gcongr
          exact hrow 0 x

/-- **The integral along a triangle.** Let the rows and the columns of three kernels have
integrals at most `A`, and let one of the kernels be at most `B`. Then the integral of
`w(x₀) Q₀(x₀, x₁) Q₁(x₁, x₂) Q₂(x₂, x₀)` is at most `B A² ∫ w`. -/
theorem lintegral_triple_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {Q : Fin 3 → Y → Y → ℝ≥0∞} (hQ : ∀ j, Measurable fun p : Y × Y ↦ Q j p.1 p.2) {A B : ℝ≥0∞}
    (hrow : ∀ j x, ∫⁻ y, Q j x y ∂μ ≤ A) (hcol : ∀ j y, ∫⁻ x, Q j x y ∂μ ≤ A)
    {l : Fin 3} (hB : ∀ x y, Q l x y ≤ B) {w : Y → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ p : Y × Y × Y, w p.1 * (Q 0 p.1 p.2.1 * Q 1 p.2.1 p.2.2 * Q 2 p.2.2 p.1)
      ∂(μ.prod (μ.prod μ)) ≤ B * A ^ 2 * ∫⁻ x, w x ∂μ := by
  have m0 : ∀ {Z : Type _} [MeasurableSpace Z] (j : Fin 3) {f g : Z → Y}, Measurable f →
      Measurable g → Measurable fun z ↦ Q j (f z) (g z) := fun j _ _ hf hg ↦
    (hQ j).comp (hf.prodMk hg)
  have hm : Measurable fun p : Y × Y × Y ↦
      w p.1 * (Q 0 p.1 p.2.1 * Q 1 p.2.1 p.2.2 * Q 2 p.2.2 p.1) :=
    (hw.comp measurable_fst).mul (((m0 0 measurable_fst (by fun_prop)).mul
      (m0 1 (by fun_prop) (by fun_prop))).mul (m0 2 (by fun_prop) measurable_fst))
  rw [lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul _ hw]
  refine lintegral_mono fun x ↦ ?_
  have hm1 : Measurable fun q : Y × Y ↦ Q 0 x q.1 * Q 1 q.1 q.2 * Q 2 q.2 x :=
    ((m0 0 measurable_const measurable_fst).mul (hQ 1)).mul (m0 2 measurable_snd measurable_const)
  simp only
  rw [lintegral_const_mul _ hm1, mul_comm]
  exact mul_le_mul_left (lintegral_pair_le hQ hrow hcol hB x) (w x)

/-- The norm of an integral with a majorant. -/
theorem norm_integral_le_of_enorm_le {A : Type*} [MeasurableSpace A] {κ : Measure A} {G : A → ℂ}
    {n : A → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (hG : ∀ᵐ a ∂κ, ‖G a‖ₑ ≤ n a)
    (hn : ∫⁻ a, n a ∂κ ≤ ENNReal.ofReal c) : ‖∫ a, G a ∂κ‖ ≤ c := by
  rw [← ENNReal.ofReal_le_ofReal_iff hc, ofReal_norm]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae hG).trans hn)

/-- **Comparison in a chart.** Let `Φ` push the measure `D ν` on `S` to `μ` on `T`. Let `F` and
`F'` have the majorants `m` and `m'`, let `F ∘ Φ · D` differ from `F'` by at most `ε m'` on `S`,
and let the integrals of `m` outside `T` and of `m'` outside `S` be at most `ε M`. Then the
integrals of `F` and `F'` differ by at most `3 ε M`. -/
theorem norm_integral_sub_le_of_chart {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {Φ : B → A} (hΦ : Measurable Φ) {S : Set B}
    (hS : MeasurableSet S) {T : Set A} (hT : MeasurableSet T) {D : B → ℝ} (hD : Measurable D)
    (hD0 : ∀ b ∈ S, 0 ≤ D b)
    (hmap : Measure.map Φ ((ν.restrict S).withDensity fun b ↦ ENNReal.ofReal (D b)) = μ.restrict T)
    {F : A → ℂ} {F' : B → ℂ} (hF : Integrable F μ) (hF' : AEStronglyMeasurable F' ν)
    {m : A → ℝ≥0∞} {m' : B → ℝ≥0∞} (hm : ∀ a, ‖F a‖ₑ ≤ m a) (hm' : ∀ b, ‖F' b‖ₑ ≤ m' b)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hdiff : ∀ b ∈ S, ‖F (Φ b) * D b - F' b‖ₑ ≤ ENNReal.ofReal ε * m' b)
    (h1 : ∫⁻ a in Tᶜ, m a ∂μ ≤ ENNReal.ofReal (ε * M))
    (h2 : ∫⁻ b in Sᶜ, m' b ∂ν ≤ ENNReal.ofReal (ε * M))
    (h3 : ∫⁻ b, m' b ∂ν ≤ ENNReal.ofReal M) :
    ‖∫ a, F a ∂μ - ∫ b, F' b ∂ν‖ ≤ 3 * ε * M := by
  have hF'i : Integrable F' ν := ⟨hF', ((lintegral_mono hm').trans h3).trans_lt ENNReal.ofReal_lt_top⟩
  have hεM : 0 ≤ ε * M := mul_nonneg hε hM
  have e1 : ∫ a in T, F a ∂μ = ∫ b in S, F (Φ b) * D b ∂ν := by
    rw [← hmap, integral_map hΦ.aemeasurable (by rw [hmap]; exact hF.aestronglyMeasurable.restrict),
      integral_withDensity_eq_integral_toReal_smul (hD.ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun hS fun b hb ↦ ?_
    simp only [ENNReal.toReal_ofReal (hD0 b hb), Complex.real_smul]
    ring
  have hi : Integrable (fun b ↦ F (Φ b) * D b) (ν.restrict S) := by
    have h4 : Integrable F (Measure.map Φ
        ((ν.restrict S).withDensity fun b ↦ ENNReal.ofReal (D b))) := by
      rw [hmap]; exact hF.restrict
    have h5 := (integrable_map_measure h4.aestronglyMeasurable hΦ.aemeasurable).1 h4
    rw [integrable_withDensity_iff_integrable_smul' hD.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h5
    refine h5.congr ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun b hb ↦ ?_))
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (hD0 b hb), Complex.real_smul]
    ring
  rw [← integral_add_compl hT hF, ← integral_add_compl hS hF'i, e1]
  have n1 := norm_integral_le_of_enorm_le (κ := μ.restrict Tᶜ) (G := F) hεM (Filter.Eventually.of_forall hm) h1
  have n2 := norm_integral_le_of_enorm_le (κ := ν.restrict Sᶜ) (G := F') hεM (Filter.Eventually.of_forall hm') h2
  have n3 : ‖∫ b in S, (F (Φ b) * D b - F' b) ∂ν‖ ≤ ε * M := by
    refine norm_integral_le_of_enorm_le (n := fun b ↦ ENNReal.ofReal ε * m' b) hεM
      ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall hdiff)) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hε]
    gcongr
    exact (setLIntegral_le_lintegral _ _).trans h3
  rw [integral_sub hi hF'i.restrict] at n3
  set a := ∫ b in S, F (Φ b) * D b ∂ν
  set b := ∫ a in Tᶜ, F a ∂μ
  set c := ∫ b in S, F' b ∂ν
  set d := ∫ b in Sᶜ, F' b ∂ν
  calc ‖a + b - (c + d)‖ = ‖(a - c) + b - d‖ := by congr 1; ring
    _ ≤ ‖a - c‖ + ‖b‖ + ‖d‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by linarith

end HearSurface
