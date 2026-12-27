module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Schur test

* `lintegral_schur`: for a kernel `k ≥ 0` on `α × β` whose rows have integrals at most `A` and
  whose columns have integrals at most `B`, `∫∫ k(x, y) f(x) g(y) ≤ √(AB) ‖f‖₂ ‖g‖₂`.
* `norm_integral_schur_le`: the bound `|∫∫ K(x, y) u(x) v(y)| ≤ √(AB) ‖u‖₂ ‖v‖₂`.
* `lintegral_decay_le`: if the level sets `a ≤ d ≤ a + w` of a function `d` on a set `E` have
  measure at most `C w`, then `∫_E (1 + |2d - T|/h)^{-2} ≤ 2 C h`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- `(a^{1/2})^2 = a` in `ℝ≥0∞`. -/
theorem ennreal_rpow_half_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
  rw [← ENNReal.rpow_mul]
  norm_num

/-- A weighted `L²` bound on a product: if the rows of `k` have integrals at most `A`, then
`∫∫ k(x, y) f(x)² ≤ A ∫ f²`. -/
theorem lintegral_prod_mul_sq_le [SFinite ν] {k : α × β → ℝ≥0∞} (hk : Measurable k)
    {f : α → ℝ≥0∞} (hf : Measurable f) {A : ℝ≥0∞} (hA : ∀ x, ∫⁻ y, k (x, y) ∂ν ≤ A) :
    ∫⁻ p, k p * f p.1 ^ (2 : ℝ) ∂(μ.prod ν) ≤ A * ∫⁻ x, f x ^ (2 : ℝ) ∂μ := by
  have hf' : Measurable (fun p : α × β ↦ f p.1 ^ (2 : ℝ)) :=
    (hf.pow_const _).comp measurable_fst
  rw [lintegral_prod (fun p ↦ k p * f p.1 ^ (2 : ℝ)) (hk.mul hf').aemeasurable, ← lintegral_const_mul _ (hf.pow_const _)]
  refine lintegral_mono fun x ↦ ?_
  simp_rw [mul_comm (k _)]
  rw [lintegral_const_mul _ (show Measurable fun y ↦ k (x, y) from hk.comp measurable_prodMk_left),
    mul_comm A]
  exact mul_le_mul_right (hA x) _

/-- A weighted `L²` bound on a product: if the columns of `k` have integrals at most `B`, then
`∫∫ k(x, y) g(y)² ≤ B ∫ g²`. -/
theorem lintegral_prod_mul_sq_le' [SFinite μ] [SFinite ν] {k : α × β → ℝ≥0∞}
    (hk : Measurable k) {g : β → ℝ≥0∞} (hg : Measurable g) {B : ℝ≥0∞}
    (hB : ∀ y, ∫⁻ x, k (x, y) ∂μ ≤ B) :
    ∫⁻ p, k p * g p.2 ^ (2 : ℝ) ∂(μ.prod ν) ≤ B * ∫⁻ y, g y ^ (2 : ℝ) ∂ν := by
  have hg' : Measurable (fun p : α × β ↦ g p.2 ^ (2 : ℝ)) :=
    (hg.pow_const _).comp measurable_snd
  rw [lintegral_prod_symm (fun p ↦ k p * g p.2 ^ (2 : ℝ)) (hk.mul hg').aemeasurable, ← lintegral_const_mul _ (hg.pow_const _)]
  refine lintegral_mono fun y ↦ ?_
  simp_rw [mul_comm (k _)]
  rw [lintegral_const_mul _ (show Measurable fun x ↦ k (x, y) from hk.comp measurable_prodMk_right),
    mul_comm B]
  exact mul_le_mul_right (hB y) _

/-- **The Schur test** in `ℝ≥0∞`. If the rows of the kernel `k ≥ 0` have integrals at most `A`
and its columns have integrals at most `B`, then
`∫∫ k(x, y) f(x) g(y) ≤ A^{1/2} B^{1/2} ‖f‖₂ ‖g‖₂`. -/
theorem lintegral_schur [SFinite μ] [SFinite ν] {k : α × β → ℝ≥0∞} (hk : Measurable k)
    {f : α → ℝ≥0∞} (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) {A B : ℝ≥0∞}
    (hA : ∀ x, ∫⁻ y, k (x, y) ∂ν ≤ A) (hB : ∀ y, ∫⁻ x, k (x, y) ∂μ ≤ B) :
    ∫⁻ p, k p * f p.1 * g p.2 ∂(μ.prod ν) ≤
      A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * (∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ y, g y ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
  set F : α × β → ℝ≥0∞ := fun p ↦ k p ^ (1 / 2 : ℝ) * f p.1
  set G : α × β → ℝ≥0∞ := fun p ↦ k p ^ (1 / 2 : ℝ) * g p.2
  have hF : Measurable F := (hk.pow_const _).mul (hf.comp measurable_fst)
  have hG : Measurable G := (hk.pow_const _).mul (hg.comp measurable_snd)
  have hFG : ∀ p, k p * f p.1 * g p.2 = (F * G) p := fun p ↦ by
    simp only [F, G, Pi.mul_apply]
    have : k p = k p ^ (1 / 2 : ℝ) * k p ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    nth_rewrite 1 [this]
    ring
  have hF2 : ∀ p, F p ^ (2 : ℝ) = k p * f p.1 ^ (2 : ℝ) := fun p ↦ by
    simp only [F]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ennreal_rpow_half_sq]
  have hG2 : ∀ p, G p ^ (2 : ℝ) = k p * g p.2 ^ (2 : ℝ) := fun p ↦ by
    simp only [G]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ennreal_rpow_half_sq]
  simp_rw [hFG]
  refine (lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hF.aemeasurable
    hG.aemeasurable).trans ?_
  simp_rw [hF2, hG2]
  calc (∫⁻ p, k p * f p.1 ^ (2 : ℝ) ∂(μ.prod ν)) ^ (1 / 2 : ℝ) *
        (∫⁻ p, k p * g p.2 ^ (2 : ℝ) ∂(μ.prod ν)) ^ (1 / 2 : ℝ)
      ≤ (A * ∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (B * ∫⁻ y, g y ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
        gcongr
        · exact lintegral_prod_mul_sq_le hk hf hA
        · exact lintegral_prod_mul_sq_le' hk hg hB
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        ring

/-- **The Schur test.** If the rows of the kernel `K` have integrals at most `A ≥ 0` and its
columns have integrals at most `B ≥ 0`, then for `u ∈ L²(μ)` and `v ∈ L²(ν)`,
`|∫∫ K(x, y) u(x) v(y)| ≤ √(AB) ‖u‖₂ ‖v‖₂`. -/
theorem norm_integral_schur_le [SFinite μ] [SFinite ν] {K : α × β → ℂ} (hK : Measurable K)
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : ∀ x, ∫⁻ y, ‖K (x, y)‖ₑ ∂ν ≤ ENNReal.ofReal A)
    (hB : ∀ y, ∫⁻ x, ‖K (x, y)‖ₑ ∂μ ≤ ENNReal.ofReal B) {u : α → ℂ} {v : β → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 ν) :
    ‖∫ p, K p * u p.1 * v p.2 ∂(μ.prod ν)‖ ≤
      Real.sqrt A * Real.sqrt B * (eLpNorm u 2 μ).toReal * (eLpNorm v 2 ν).toReal := by
  -- measurable representatives
  set u' := hu.aestronglyMeasurable.mk u
  set v' := hv.aestronglyMeasurable.mk v
  have hu' : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv' : Measurable v' := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hue : u =ᵐ[μ] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hve : v =ᵐ[ν] v' := hv.aestronglyMeasurable.ae_eq_mk
  have hint : ∫ p, K p * u p.1 * v p.2 ∂(μ.prod ν) = ∫ p, K p * u' p.1 * v' p.2 ∂(μ.prod ν) := by
    refine integral_congr_ae ?_
    have h1 : (fun p : α × β ↦ u p.1) =ᵐ[μ.prod ν] fun p ↦ u' p.1 :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp hue
    have h2 : (fun p : α × β ↦ v p.2) =ᵐ[μ.prod ν] fun p ↦ v' p.2 :=
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hve
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2]
  have hnu : eLpNorm u 2 μ = eLpNorm u' 2 μ := eLpNorm_congr_ae hue
  have hnv : eLpNorm v 2 ν = eLpNorm v' 2 ν := eLpNorm_congr_ae hve
  rw [hint, hnu, hnv]
  have hu2 : eLpNorm u' 2 μ = (∫⁻ x, ‖u' x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hu'.aestronglyMeasurable]
    norm_num
  have hv2 : eLpNorm v' 2 ν = (∫⁻ y, ‖v' y‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hv'.aestronglyMeasurable]
    norm_num
  have hS := lintegral_schur (μ := μ) (ν := ν) hK.eNorm hu'.eNorm hv'.eNorm hA hB
  rw [← hu2, ← hv2] at hS
  have hfin_u : eLpNorm u' 2 μ ≠ ⊤ := hnu ▸ hu.eLpNorm_lt_top.ne
  have hfin_v : eLpNorm v' 2 ν ≠ ⊤ := hnv ▸ hv.eLpNorm_lt_top.ne
  have hAr : ENNReal.ofReal A ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt A) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hA0 (by norm_num), Real.sqrt_eq_rpow]
  have hBr : ENNReal.ofReal B ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt B) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hB0 (by norm_num), Real.sqrt_eq_rpow]
  rw [hAr, hBr] at hS
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have hR : ENNReal.ofReal (Real.sqrt A) * ENNReal.ofReal (Real.sqrt B) * eLpNorm u' 2 μ *
      eLpNorm v' 2 ν ≠ ⊤ := by
    simp [ENNReal.mul_eq_top, hfin_u, hfin_v]
  have : ∫⁻ p, ENNReal.ofReal ‖K p * u' p.1 * v' p.2‖ ∂(μ.prod ν) =
      ∫⁻ p, ‖K p‖ₑ * ‖u' p.1‖ₑ * ‖v' p.2‖ₑ ∂(μ.prod ν) := by
    refine lintegral_congr fun p ↦ ?_
    rw [ofReal_norm, eNorm_mul, eNorm_mul]
  rw [this]
  calc (∫⁻ p, ‖K p‖ₑ * ‖u' p.1‖ₑ * ‖v' p.2‖ₑ ∂(μ.prod ν)).toReal
      ≤ (ENNReal.ofReal (Real.sqrt A) * ENNReal.ofReal (Real.sqrt B) * eLpNorm u' 2 μ *
          eLpNorm v' 2 ν).toReal := ENNReal.toReal_mono hR hS
    _ = _ := by
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- `∑_{n ≥ 0} (n + 1)^{-2} = π²/6 ≤ 2`. -/
theorem tsum_inv_succ_sq_le_two : ∑' n : ℕ, ((n : ℝ) + 1)⁻¹ ^ 2 ≤ 2 := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Nat.cast_add, Nat.cast_one] at h
  have e : (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
    funext n; rw [inv_pow, one_div]
  rw [e, h.tsum_eq]
  have := Real.pi_lt_d2
  have := Real.pi_pos
  nlinarith

/-- **Integrals of the decay `(1 + |2d - T|/h)^{-2}` over thin level sets.** If the sets
`{x ∈ E : a ≤ d(x) ≤ a + w}` have measure at most `C w` for all `a` and `w > 0`, then
`∫_E (1 + |2d - T|/h)^{-2} ≤ 2 C h`: the set where `n h ≤ |2d - T| < (n + 1) h` lies in two
level sets of width `h/2`, and `∑_n (1 + n)^{-2} ≤ 2`. -/
theorem lintegral_decay_le {γ : Type*} [MeasurableSpace γ] {μ : Measure γ} {d : γ → ℝ}
    (hd : Measurable d) {E : Set γ} (hE : MeasurableSet E) {C T h : ℝ} (hh : 0 < h)
    (hC : 0 ≤ C)
    (hann : ∀ a w, 0 < w → μ (E ∩ d ⁻¹' Set.Icc a (a + w)) ≤ ENNReal.ofReal (C * w)) :
    ∫⁻ x in E, ENNReal.ofReal ((1 + |2 * d x - T| / h)⁻¹ ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * C * h) := by
  set c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹ ^ 2 with hc
  set A : ℕ → Set γ := fun n ↦ E ∩ {x | n * h ≤ |2 * d x - T| ∧ |2 * d x - T| < (n + 1) * h}
    with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ by
    have hm : Measurable fun x ↦ |2 * d x - T| :=
      continuous_abs.measurable.comp ((hd.const_mul 2).sub_const T)
    exact hE.inter ((measurableSet_le measurable_const hm).inter
      (measurableSet_lt hm measurable_const))
  have hAμ : ∀ n, μ (A n) ≤ ENNReal.ofReal (C * h) := by
    intro n
    have hsub : A n ⊆ (E ∩ d ⁻¹' Set.Icc ((T + n * h) / 2) ((T + n * h) / 2 + h / 2)) ∪
        (E ∩ d ⁻¹' Set.Icc ((T - (n + 1) * h) / 2) ((T - (n + 1) * h) / 2 + h / 2)) := by
      rintro x ⟨hxE, h1, h2⟩
      rcases le_or_gt 0 (2 * d x - T) with hs | hs
      · rw [abs_of_nonneg hs] at h1 h2
        left
        exact ⟨hxE, by constructor <;> linarith⟩
      · rw [abs_of_neg hs] at h1 h2
        right
        exact ⟨hxE, by constructor <;> linarith⟩
    calc μ (A n) ≤ ENNReal.ofReal (C * (h / 2)) + ENNReal.ofReal (C * (h / 2)) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add (hann _ _ (by positivity)) (hann _ _ (by positivity))))
      _ = ENNReal.ofReal (C * h) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  have hpt : ∀ x ∈ E, ENNReal.ofReal ((1 + |2 * d x - T| / h)⁻¹ ^ 2) ≤
      ∑' n, (A n).indicator (fun _ ↦ ENNReal.ofReal (c n)) x := by
    intro x hx
    set s := |2 * d x - T| / h with hs
    have hs0 : 0 ≤ s := div_nonneg (abs_nonneg _) hh.le
    set n := ⌊s⌋₊
    have hn1 : (n : ℝ) ≤ s := Nat.floor_le hs0
    have hn2 : s < n + 1 := Nat.lt_floor_add_one s
    have hxA : x ∈ A n := by
      refine ⟨hx, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right hn1 hh.le
        rwa [hs, div_mul_cancel₀ _ hh.ne'] at this
      · have := mul_lt_mul_of_pos_right hn2 hh
        rwa [hs, div_mul_cancel₀ _ hh.ne'] at this
    refine le_trans ?_ (ENNReal.le_tsum (f := fun n ↦ (A n).indicator (fun _ ↦ ENNReal.ofReal (c n)) x) n)
    rw [Set.indicator_of_mem hxA]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hc]
    have : (n : ℝ) + 1 ≤ 1 + s := by linarith
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) this) 2
  calc ∫⁻ x in E, ENNReal.ofReal ((1 + |2 * d x - T| / h)⁻¹ ^ 2) ∂μ
      ≤ ∫⁻ x in E, ∑' n, (A n).indicator (fun _ ↦ ENNReal.ofReal (c n)) x ∂μ :=
        setLIntegral_mono' hE hpt
    _ ≤ ∫⁻ x, ∑' n, (A n).indicator (fun _ ↦ ENNReal.ofReal (c n)) x ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = ∑' n, ENNReal.ofReal (c n) * μ (A n) := by
        rw [lintegral_tsum fun n ↦ (measurable_const.indicator (hAm n)).aemeasurable]
        exact tsum_congr fun n ↦ lintegral_indicator_const (hAm n) _
    _ ≤ ∑' n, ENNReal.ofReal (c n) * ENNReal.ofReal (C * h) :=
        ENNReal.tsum_le_tsum fun n ↦ mul_le_mul_right (hAμ n) _
    _ = ENNReal.ofReal (∑' n, c n) * ENNReal.ofReal (C * h) := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)]
        have : Summable c := by
          have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
          refine this.summable.congr fun n ↦ ?_
          simp [hc, inv_pow]
        exact this
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (C * h) :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal tsum_inv_succ_sq_le_two) _
    _ = ENNReal.ofReal (2 * C * h) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        ring_nf

end HearSurface
