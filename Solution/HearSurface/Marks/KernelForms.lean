module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Trilinear forms with kernels of bounded slices

Bounds of the trilinear form `∫ K(x) ∏_j v_j(x_j)` on `α³` with a nonnegative kernel `K` from
bounds of its slices, the functions of one variable with the other two fixed:

* `lintegral_kernel_le_l2_l1_l1`: if the slices in the first variable have `L²` norm at most `A`,
  the form is at most `A ‖v₀‖₂ ‖v₁‖₁ ‖v₂‖₁`;
* `lintegral_kernel_le_l2_l2_l1`: if the slices in the first and in the second variable have
  `L¹` norm at most `A`, the form is at most `A ‖v₀‖₂ ‖v₁‖₂ ‖v₂‖₁` (Schur test).
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Filter Set
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- **Fubini's theorem** for products of functions of the coordinates, for nonnegative
functions. -/
theorem lintegral_fin_prod_eq_prod {n : ℕ} (f : Fin n → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ ↦ μ) = ∏ i, ∫⁻ x, f i x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    calc _ = ∫⁻ z : α × (Fin n → α), f 0 z.1 * ∏ i, f i.succ (z.2 i)
          ∂μ.prod (Measure.pi fun _ ↦ μ) := by
          refine lintegral_congr fun z ↦ ?_
          rw [Fin.prod_univ_succ]
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      _ = _ := by
          rw [lintegral_prod_mul (f := f 0) (g := fun x' : Fin n → α ↦ ∏ i, f i.succ (x' i))
            (hf 0).aemeasurable
            (Finset.measurable_prod _ fun i _ ↦ (hf _).comp (measurable_pi_apply i)).aemeasurable,
            ih (fun i ↦ f i.succ) (fun i ↦ hf _), Fin.prod_univ_succ]

/-- The integral over `α³` as the iterated integral over the first variable and then over the
other two. -/
theorem lintegral_pi_three (F : (Fin 3 → α) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂(Measure.pi fun _ ↦ μ) = ∫⁻ z, ∫⁻ p : α × α, F ![z, p.1, p.2] ∂μ.prod μ ∂μ := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ μ) 0).symm
  have h2 := (measurePreserving_finTwoArrow μ).symm
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
    lintegral_prod (fun q ↦ F ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0).symm q))
      (hF.comp (MeasurableEquiv.measurable _)).aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  rw [← h2.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun p ↦ congrArg F ?_
  funext i
  fin_cases i <;> rfl

omit [MeasurableSpace α] in
theorem update_vec_zero (z z' a b : α) : Function.update ![z', a, b] 0 z = ![z, a, b] := by
  funext i
  fin_cases i <;> rfl

omit [MeasurableSpace α] in
theorem update_vec_one (z a a' b : α) : Function.update ![z, a', b] 1 a = ![z, a, b] := by
  funext i
  fin_cases i <;> rfl

omit [MeasurableSpace α] in
theorem update_vec_two (z a b b' : α) : Function.update ![z, a, b'] 2 b = ![z, a, b] := by
  funext i
  fin_cases i <;> rfl

theorem measurable_vec_three : Measurable fun q : α × α × α ↦ (![q.1, q.2.1, q.2.2] : Fin 3 → α) :=
  measurable_pi_iff.2 fun i ↦ by
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd.fst
    · exact measurable_snd.snd

theorem measurable_vec_three' (z : α) : Measurable fun p : α × α ↦ (![z, p.1, p.2] : Fin 3 → α) :=
  measurable_vec_three.comp (measurable_const.prodMk measurable_id)

theorem measurable_vec_three'' : Measurable fun q : α × α × α ↦ (![q.2.1, q.2.2, q.1] : Fin 3 → α)
    := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  fin_cases i
  · exact measurable_snd.fst
  · exact measurable_snd.snd
  · exact measurable_fst

/-- The Cauchy–Schwarz inequality with the `1/2`-powers of integrals. -/
theorem lintegral_mul_le_sqrt {β : Type*} [MeasurableSpace β] (ν : Measure β) {f g : β → ℝ≥0∞}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    ∫⁻ a, f a * g a ∂ν ≤ (∫⁻ a, f a ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
      (∫⁻ a, g a ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf hg
  simpa using this

/-- The core of `lintegral_kernel_le_l2_l1_l1`, with the first variable in `L²`. -/
theorem lintegral_kernel_le_l2_l1_l1_zero (k : (Fin 3 → α) → ℝ≥0∞) (hk : Measurable k)
    (f₀ f₁ f₂ : α → ℝ≥0∞) (h₀ : Measurable f₀) (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (A : ℝ≥0∞) (hA : ∀ a b, (∫⁻ z, k ![z, a, b] ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ A) :
    ∫⁻ x, k x * (f₀ (x 0) * f₁ (x 1) * f₂ (x 2)) ∂(Measure.pi fun _ ↦ μ) ≤
      A * (∫⁻ z, f₀ z ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, f₁ a ∂μ) * ∫⁻ b, f₂ b ∂μ := by
  set N := (∫⁻ z, f₀ z ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
  have hG : Measurable fun q : α × α × α ↦
      k ![q.1, q.2.1, q.2.2] * (f₀ q.1 * f₁ q.2.1 * f₂ q.2.2) :=
    (hk.comp measurable_vec_three).mul
      (((h₀.comp measurable_fst).mul (h₁.comp measurable_snd.fst)).mul
        (h₂.comp measurable_snd.snd))
  rw [lintegral_pi_three (fun x ↦ k x * (f₀ (x 0) * f₁ (x 1) * f₂ (x 2))) (hk.mul (((h₀.comp (measurable_pi_apply 0)).mul
    (h₁.comp (measurable_pi_apply 1))).mul (h₂.comp (measurable_pi_apply 2))))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [lintegral_lintegral_swap (f := fun z (p : α × α) ↦
    k ![z, p.1, p.2] * (f₀ z * f₁ p.1 * f₂ p.2)) hG.aemeasurable]
  calc ∫⁻ p, ∫⁻ z, k ![z, p.1, p.2] * (f₀ z * f₁ p.1 * f₂ p.2) ∂μ ∂μ.prod μ
      = ∫⁻ p, (∫⁻ z, k ![z, p.1, p.2] * f₀ z ∂μ) * (f₁ p.1 * f₂ p.2) ∂μ.prod μ := by
        refine lintegral_congr fun p ↦ ?_
        rw [← lintegral_mul_const (f := fun z ↦ k ![z, p.1, p.2] * f₀ z) _
          ((hk.comp (measurable_vec_three.comp (measurable_id.prodMk measurable_const))).mul h₀)]
        exact lintegral_congr fun z ↦ by ring
    _ ≤ ∫⁻ p, A * N * (f₁ p.1 * f₂ p.2) ∂μ.prod μ := by
        refine lintegral_mono fun p ↦ mul_le_mul_left ?_ _
        refine (lintegral_mul_le_sqrt μ ((hk.comp (measurable_vec_three.comp
          (measurable_id.prodMk measurable_const))).aemeasurable) h₀.aemeasurable).trans ?_
        exact mul_le_mul_left (hA p.1 p.2) _
    _ = A * N * (∫⁻ a, f₁ a ∂μ) * ∫⁻ b, f₂ b ∂μ := by
        rw [lintegral_const_mul (A * N) (f := fun p : α × α ↦ f₁ p.1 * f₂ p.2)
            ((h₁.comp measurable_fst).mul (h₂.comp measurable_snd)),
          lintegral_prod_mul h₁.aemeasurable h₂.aemeasurable]
        ring

theorem sqrt_mul_sqrt_le (A X Y X' Y' : ℝ≥0∞) (hX : X' ≤ A * X) (hY : Y' ≤ A * Y) :
    X' ^ (1 / 2 : ℝ) * Y' ^ (1 / 2 : ℝ) ≤ A * (X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) := by
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  calc X' ^ (1 / 2 : ℝ) * Y' ^ (1 / 2 : ℝ)
      ≤ (A * X) ^ (1 / 2 : ℝ) * (A * Y) ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hX h12) (ENNReal.rpow_le_rpow hY h12)
    _ = (A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ)) * (X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h12, ENNReal.mul_rpow_of_nonneg _ _ h12]
        ring
    _ = A * (X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ h12 h12]
        norm_num

/-- **Schur test**: a nonnegative kernel on `α × α` whose slices in each variable have integrals
at most `A` defines a bilinear form bounded by `A ‖f‖₂ ‖g‖₂`. -/
theorem lintegral_schur_sym {κ : α × α → ℝ≥0∞} (hκ : Measurable κ) {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (A : ℝ≥0∞) (hA1 : ∀ b, ∫⁻ a, κ (a, b) ∂μ ≤ A)
    (hA2 : ∀ a, ∫⁻ b, κ (a, b) ∂μ ≤ A) :
    ∫⁻ p, κ p * (f p.1 * g p.2) ∂μ.prod μ ≤
      A * ((∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ b, g b ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) := by
  set ν := (μ.prod μ).withDensity κ
  have hf1 : Measurable fun p : α × α ↦ f p.1 := hf.comp measurable_fst
  have hg2 : Measurable fun p : α × α ↦ g p.2 := hg.comp measurable_snd
  have e : ∀ {F : α × α → ℝ≥0∞}, Measurable F → ∫⁻ p, F p ∂ν = ∫⁻ p, κ p * F p ∂μ.prod μ :=
    fun hF ↦ lintegral_withDensity_eq_lintegral_mul _ hκ hF
  rw [← e (F := fun p ↦ f p.1 * g p.2) (hf1.mul hg2)]
  refine (lintegral_mul_le_sqrt ν hf1.aemeasurable hg2.aemeasurable).trans ?_
  refine sqrt_mul_sqrt_le A _ _ _ _ ?_ ?_
  · rw [e (F := fun p ↦ f p.1 ^ (2 : ℝ)) (hf1.pow_const _), lintegral_prod (fun p ↦ κ p * f p.1 ^ (2 : ℝ)) (hκ.mul (hf1.pow_const _)).aemeasurable,
      ← lintegral_const_mul _ (hf.pow_const _)]
    refine lintegral_mono fun a ↦ ?_
    dsimp only
    rw [lintegral_mul_const (f := fun b ↦ κ (a, b)) _
      (hκ.comp (measurable_const.prodMk measurable_id))]
    exact mul_le_mul_left (hA2 a) _
  · rw [e (F := fun p ↦ g p.2 ^ (2 : ℝ)) (hg2.pow_const _), lintegral_prod_symm (fun p ↦ κ p * g p.2 ^ (2 : ℝ)) (hκ.mul (hg2.pow_const _)).aemeasurable,
      ← lintegral_const_mul _ (hg.pow_const _)]
    refine lintegral_mono fun b ↦ ?_
    dsimp only
    rw [lintegral_mul_const (f := fun a ↦ κ (a, b)) _
      (hκ.comp (measurable_id.prodMk measurable_const))]
    exact mul_le_mul_left (hA1 b) _

/-- The core of `lintegral_kernel_le_l2_l2_l1`, with the first variable in `L¹`. -/
theorem lintegral_kernel_le_l1_l2_l2_zero (k : (Fin 3 → α) → ℝ≥0∞) (hk : Measurable k)
    (f₀ f₁ f₂ : α → ℝ≥0∞) (h₀ : Measurable f₀) (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (A : ℝ≥0∞) (hA1 : ∀ z b, ∫⁻ a, k ![z, a, b] ∂μ ≤ A) (hA2 : ∀ z a, ∫⁻ b, k ![z, a, b] ∂μ ≤ A) :
    ∫⁻ x, k x * (f₀ (x 0) * f₁ (x 1) * f₂ (x 2)) ∂(Measure.pi fun _ ↦ μ) ≤
      A * (∫⁻ z, f₀ z ∂μ) * (∫⁻ a, f₁ a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ b, f₂ b ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [lintegral_pi_three (fun x ↦ k x * (f₀ (x 0) * f₁ (x 1) * f₂ (x 2))) (hk.mul
    (((h₀.comp (measurable_pi_apply 0)).mul (h₁.comp (measurable_pi_apply 1))).mul
      (h₂.comp (measurable_pi_apply 2))))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set N := (∫⁻ a, f₁ a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ b, f₂ b ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
  calc ∫⁻ z, ∫⁻ p, k ![z, p.1, p.2] * (f₀ z * f₁ p.1 * f₂ p.2) ∂μ.prod μ ∂μ
      = ∫⁻ z, f₀ z * ∫⁻ p, k ![z, p.1, p.2] * (f₁ p.1 * f₂ p.2) ∂μ.prod μ ∂μ := by
        refine lintegral_congr fun z ↦ ?_
        rw [← lintegral_const_mul (f := fun p : α × α ↦ k ![z, p.1, p.2] * (f₁ p.1 * f₂ p.2))
          _ ((hk.comp (measurable_vec_three' z)).mul
            ((h₁.comp measurable_fst).mul (h₂.comp measurable_snd)))]
        exact lintegral_congr fun p ↦ by ring
    _ ≤ ∫⁻ z, f₀ z * (A * N) ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        gcongr
        exact lintegral_schur_sym (hk.comp (measurable_vec_three' z)) h₁ h₂ A (hA1 z) (hA2 z)
    _ = A * (∫⁻ z, f₀ z ∂μ) * N := by
        rw [lintegral_mul_const _ h₀]
        ring
    _ = _ := by simp only [N, mul_assoc]

/-- The integral over `α³` in the variables `y_i = x_{i + s}`. -/
theorem lintegral_pi_shift (s : Fin 3) (k : (Fin 3 → α) → ℝ≥0∞) (f : Fin 3 → α → ℝ≥0∞) :
    ∫⁻ x, k x * ∏ j, f j (x j) ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ y, k (y ∘ Equiv.subRight s) * (f s (y 0) * f (s + 1) (y 1) * f (s + 2) (y 2))
        ∂(Measure.pi fun _ ↦ μ) := by
  set τ : Equiv.Perm (Fin 3) := Equiv.subRight s
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ α) τ.symm
  have he : ∀ y, e y = y ∘ τ := fun y ↦ funext fun j ↦ by
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 ↦ α) τ.symm y (τ j)
    simpa using this
  have hmp : MeasurePreserving e (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ μ) τ.symm
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
  refine lintegral_congr fun y ↦ ?_
  rw [he]
  congr 1
  have h := Equiv.prod_comp τ (fun i ↦ f (τ.symm i) (y i))
  simp only [Equiv.symm_apply_apply] at h
  simp only [Function.comp_apply, h, Fin.prod_univ_three, τ, Equiv.subRight_symm_apply,
    add_comm _ s, add_zero]

omit [MeasurableSpace α] in
/-- The slices of `y ↦ k (y ∘ τ)` are slices of `k`. -/
theorem update_comp_perm (k : (Fin 3 → α) → ℝ≥0∞) (τ : Equiv.Perm (Fin 3)) (w : Fin 3 → α)
    (i : Fin 3) (y : α) : k (Function.update w i y ∘ τ) = k (Function.update (w ∘ τ) (τ.symm i) y)
    := by
  rw [Function.update_comp_equiv]

/-- **A trilinear form with a kernel of bounded `L²` slices**: if the slices of a nonnegative
kernel `k` on `α³` in every variable have `L²` norm at most `A`, then
`∫ k(x) ∏_j f_j(x_j) ≤ A ‖f_{j₀}‖₂ ‖f_{j₀+1}‖₁ ‖f_{j₀+2}‖₁`. -/
theorem lintegral_kernel_le_l2_l1_l1 (k : (Fin 3 → α) → ℝ≥0∞) (hk : Measurable k)
    (f : Fin 3 → α → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) (A : ℝ≥0∞)
    (hA : ∀ x j, (∫⁻ y, k (Function.update x j y) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ A)
    (j₀ : Fin 3) :
    ∫⁻ x, k x * ∏ j, f j (x j) ∂(Measure.pi fun _ ↦ μ) ≤
      A * (∫⁻ y, f j₀ y ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ y, f (j₀ + 1) y ∂μ) *
        ∫⁻ y, f (j₀ + 2) y ∂μ := by
  rw [lintegral_pi_shift j₀]
  refine lintegral_kernel_le_l2_l1_l1_zero (fun y ↦ k (y ∘ Equiv.subRight j₀))
    (hk.comp (measurable_pi_iff.2 fun j ↦ measurable_pi_apply _)) _ _ _ (hf _) (hf _) (hf _) A
    fun a b ↦ ?_
  have h := hA (![a, a, b] ∘ Equiv.subRight j₀) ((Equiv.subRight j₀).symm 0)
  simp only [← update_comp_perm, update_vec_zero] at h
  exact h

/-- **A trilinear form with a kernel of bounded `L¹` slices** (Schur test): if the slices of a
nonnegative kernel `k` on `α³` in every variable have integrals at most `A`, then
`∫ k(x) ∏_j f_j(x_j) ≤ A ‖f_{j₀}‖₂ ‖f_{j₀+1}‖₂ ‖f_{j₀+2}‖₁`. -/
theorem lintegral_kernel_le_l2_l2_l1 (k : (Fin 3 → α) → ℝ≥0∞) (hk : Measurable k)
    (f : Fin 3 → α → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) (A : ℝ≥0∞)
    (hA : ∀ x j, ∫⁻ y, k (Function.update x j y) ∂μ ≤ A) (j₀ : Fin 3) :
    ∫⁻ x, k x * ∏ j, f j (x j) ∂(Measure.pi fun _ ↦ μ) ≤
      A * (∫⁻ y, f j₀ y ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ y, f (j₀ + 1) y ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * ∫⁻ y, f (j₀ + 2) y ∂μ := by
  rw [lintegral_pi_shift (j₀ + 2)]
  have e1 : j₀ + 2 + 1 = j₀ := by
    rw [add_assoc]
    exact add_eq_left.2 (by decide)
  have e2 : j₀ + 2 + 2 = j₀ + 1 := by
    rw [add_assoc]
    exact congrArg (j₀ + ·) (by decide)
  rw [e1, e2]
  refine (lintegral_kernel_le_l1_l2_l2_zero (fun y ↦ k (y ∘ Equiv.subRight (j₀ + 2)))
    (hk.comp (measurable_pi_iff.2 fun j ↦ measurable_pi_apply _)) _ _ _ (hf _) (hf _) (hf _) A
    (fun z b ↦ ?_) (fun z a ↦ ?_)).trans_eq (by ring)
  · have h := hA (![z, z, b] ∘ Equiv.subRight (j₀ + 2)) ((Equiv.subRight (j₀ + 2)).symm 1)
    simp only [← update_comp_perm, update_vec_one] at h
    exact h
  · have h := hA (![z, a, a] ∘ Equiv.subRight (j₀ + 2)) ((Equiv.subRight (j₀ + 2)).symm 2)
    simp only [← update_comp_perm, update_vec_two] at h
    exact h

end HearSurface
