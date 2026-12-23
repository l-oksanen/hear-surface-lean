module

public import Solution.HearSurface.LocalTests.Cyclic
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Divided differences as contour integrals

For an entire function `g` and nodes `x_j` inside the circle `|ζ| = R`,
`∮ g(ζ) ∏_j (ζ - x_j)⁻¹ dζ = 2πi g[x₁, …, x_k]` with the divided difference (23)
(`circleIntegral_prod_inv_eq_divDiff`). This is the identity of Step 2 of the proof of Lemma 26.
It holds at coincident nodes too, because it follows from Feynman's formula
`∏_j (ζ - x_j)⁻¹ = (k-1)! ∫_Σ (ζ - ∑ s_j x_j)^{-k} ds` (`prod_inv_eq_simplexIntegral`) and
Cauchy's formula for derivatives.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff Pointwise

/-! ### The simplex as a cone -/

theorem isCompact_simplexChart (n : ℕ) : IsCompact (simplexChart n) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_simplexChart _)
    ((Metric.isBounded_Icc (0 : Fin n → ℝ) 1).subset fun _ ht ↦
      ⟨fun l ↦ ht.1 l, fun l ↦ (mem_Icc_of_mem_simplexChart ht l).2⟩)

theorem cons_mem_simplexChart_iff {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s : Fin n → ℝ) :
    (Fin.cons r s : Fin (n + 1) → ℝ) ∈ simplexChart (n + 1) ↔ s ∈ (1 - r) • simplexChart n := by
  have hr : 0 < 1 - r := by linarith
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [simplexChart, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [inv_mul_le_iff₀ hr]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨fun l ↦ mul_nonneg (inv_nonneg.2 hr.le) (h1 l), by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨hr0, fun l ↦ by simpa [hr] using h1 l⟩, by linarith⟩

/-- **The simplex is a cone** over the simplex of one dimension less. -/
theorem setIntegral_simplexChart_succ {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℂ}
    (hf : ContinuousOn f (simplexChart (n + 1))) :
    ∫ s in simplexChart (n + 1), f s =
      ∫ r in Ioo (0 : ℝ) 1, ((1 - r) ^ n : ℝ) •
        ∫ s in simplexChart n, f (Fin.cons r ((1 - r) • s)) := by
  have hint : IntegrableOn f (simplexChart (n + 1)) := hf.integrableOn_compact (isCompact_simplexChart _)
  have hm := measurableSet_simplexChart (n + 1)
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have he : ∀ p : ℝ × (Fin n → ℝ), e p = Fin.cons p.1 p.2 := fun p ↦ by
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hmp : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  rw [← integral_indicator hm, ← hmp.integral_comp e.measurableEmbedding]
  have hint' : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ (simplexChart (n + 1)).indicator f (e p))
      (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).2 ((integrable_indicator_iff hm).2 hint)
  rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
    integral_prod _ hint', ← integral_indicator measurableSet_Ioo]
  have hne : ∀ᵐ r : ℝ, r ≠ 0 ∧ r ≠ 1 :=
    (Measure.ae_ne volume (0 : ℝ)).and (Measure.ae_ne volume (1 : ℝ))
  refine integral_congr_ae ?_
  filter_upwards [hne] with r hr
  by_cases hr' : r ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hr']
    have h1r : 0 < 1 - r := by linarith [hr'.2]
    have hset : ∀ s : Fin n → ℝ, (simplexChart (n + 1)).indicator f (e (r, s)) =
        ((1 - r) • simplexChart n).indicator (fun s ↦ f (Fin.cons r s)) s := by
      intro s
      rw [he]
      by_cases hs : s ∈ (1 - r) • simplexChart n
      · rw [indicator_of_mem hs, indicator_of_mem ((cons_mem_simplexChart_iff hr'.1.le hr'.2 s).2 hs)]
      · rw [indicator_of_notMem hs, indicator_of_notMem fun h ↦
          hs ((cons_mem_simplexChart_iff hr'.1.le hr'.2 s).1 h)]
    simp only [hset]
    rw [integral_indicator ((measurableSet_simplexChart n).const_smul₀ _),
      Measure.setIntegral_comp_smul_of_pos volume (fun s ↦ f (Fin.cons r s)) _ h1r, smul_smul,
      Module.finrank_fin_fun, mul_inv_cancel₀ (by positivity), one_smul]
  · rw [indicator_of_notMem hr']
    have hzero : ∀ s : Fin n → ℝ, (simplexChart (n + 1)).indicator f (e (r, s)) = 0 := by
      intro s
      refine indicator_of_notMem (fun h ↦ hr' ?_) _
      rw [he] at h
      have := mem_Icc_of_mem_simplexChart h 0
      rw [Fin.cons_zero] at this
      exact ⟨lt_of_le_of_ne this.1 (Ne.symm hr.1), lt_of_le_of_ne this.2 hr.2⟩
    simp only [hzero, integral_zero]

/-- The barycentric coordinates in the cone. -/
theorem sum_simplexPoint_cons {n : ℕ} (r : ℝ) (s : Fin n → ℝ) (x : Fin (n + 2) → ℝ) :
    ∑ j, simplexPoint (k := n + 2) (Fin.cons r ((1 - r) • s) : Fin (n + 1) → ℝ) j * x j =
      r * x 0 + (1 - r) * ∑ j, simplexPoint (k := n + 1) s j * x j.succ := by
  have h0 : simplexPoint (k := n + 2) (Fin.cons r ((1 - r) • s) : Fin (n + 1) → ℝ) 0 = r := by
    rw [← Fin.castSucc_zero, simplexPoint_castSucc, Fin.cons_zero]
  have h1 : ∀ j : Fin (n + 1), simplexPoint (k := n + 2) (Fin.cons r ((1 - r) • s) :
      Fin (n + 1) → ℝ) j.succ = (1 - r) * simplexPoint (k := n + 1) s j := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, simplexPoint_last, simplexPoint_last, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    | cast j =>
      rw [Fin.succ_castSucc, simplexPoint_castSucc, simplexPoint_castSucc, Fin.cons_succ]
      simp
  rw [Fin.sum_univ_succ, h0, Finset.mul_sum]
  simp only [h1, mul_assoc]

/-! ### Feynman's formula -/

/-- Barycenters of the nodes stay in the interval of the nodes. -/
theorem abs_sum_simplexPoint_mul_le {n : ℕ} {s : Fin n → ℝ} (hs : s ∈ simplexChart n)
    {x : Fin (n + 1) → ℝ} {ρ : ℝ} (hx : ∀ j, |x j| ≤ ρ) :
    |∑ j, simplexPoint (k := n + 1) s j * x j| ≤ ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |simplexPoint (k := n + 1) s j * x j|
      ≤ ∑ j, simplexPoint (k := n + 1) s j * ρ := Finset.sum_le_sum fun j _ ↦ by
        have h0 := simplexPoint_nonneg_of_mem (k := n + 1) hs j
        rw [abs_mul, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left (hx j) h0
    _ = ρ := by rw [← Finset.sum_mul, sum_simplexPoint', one_mul]

theorem sub_ofReal_ne_zero {ζ : ℂ} {y ρ : ℝ} (hy : |y| ≤ ρ) (hζ : ρ < ‖ζ‖) : ζ - y ≠ 0 := by
  intro h
  rw [sub_eq_zero.1 h, Complex.norm_real, Real.norm_eq_abs] at hζ
  linarith

/-- `∫₀¹ (1-r)^n (r a + (1-r) b)^{-(n+2)} dr = a⁻¹ b^{-(n+1)} / (n+1)`. -/
theorem integral_feynman_two {a b : ℂ} (n : ℕ)
    (hne : ∀ r ∈ Icc (0 : ℝ) 1, (r : ℂ) * a + (1 - r) * b ≠ 0) :
    ∫ r in Ioo (0 : ℝ) 1, ((1 - r) ^ n : ℝ) • (((r : ℂ) * a + (1 - r) * b) ^ (n + 2))⁻¹ =
      (n + 1 : ℂ)⁻¹ * (a⁻¹ * (b ^ (n + 1))⁻¹) := by
  have ha : a ≠ 0 := by simpa using hne 1 (by simp)
  have hb : b ≠ 0 := by simpa using hne 0 (by simp)
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  set D : ℝ → ℂ := fun r ↦ (r : ℂ) * a + (1 - r) * b
  set F : ℝ → ℂ := fun r ↦ -((n + 1 : ℂ)⁻¹ * a⁻¹) * ((1 - r) / D r) ^ (n + 1)
  have hD : ∀ r, HasDerivAt D (a - b) r := fun r ↦ by
    have h1 := (hasDerivAt_id r).ofReal_comp
    exact ((h1.mul_const a).add ((h1.const_sub 1).mul_const b)).congr_deriv (by simp; ring)
  have hF : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt F
      (((1 - r) ^ n : ℝ) • ((D r) ^ (n + 2))⁻¹) r := by
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    have h0 := hne r hr
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 - (r : ℂ))) (-1) r := by
      simpa using (hasDerivAt_id r).ofReal_comp.const_sub 1
    refine (((h1.div (hD r) h0).pow (n + 1)).const_mul (-((n + 1 : ℂ)⁻¹ * a⁻¹))).congr_deriv ?_
    have h0' : D r ≠ 0 := h0
    rw [Complex.real_smul]
    push_cast
    simp only [Pi.div_apply]
    have e : -1 * D r - (1 - (r : ℂ)) * (a - b) = -a := by simp only [D]; ring
    rw [e, div_pow]
    field_simp
    ring
  have hc : ContinuousOn (fun r : ℝ ↦ ((1 - r) ^ n : ℝ) • ((D r) ^ (n + 2))⁻¹) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hDc : Continuous D := by simp only [D]; fun_prop
    exact (by fun_prop : Continuous fun r : ℝ ↦ (1 - r) ^ n).continuousOn.smul
      ((hDc.pow _).continuousOn.inv₀ fun r hr ↦ pow_ne_zero _ (hne r hr))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
  simp [F, D]
  ring

/-- **Feynman's formula**: `∏_j (ζ - x_j)⁻¹ = n! ∫_{Σ_n} (ζ - ∑ s_j x_j)^{-(n+1)} ds` for `n + 1`
real nodes of absolute value less than `|ζ|`. -/
theorem prod_inv_eq_simplexIntegral (n : ℕ) (x : Fin (n + 1) → ℝ) {ρ : ℝ} (hx : ∀ j, |x j| ≤ ρ)
    {ζ : ℂ} (hζ : ρ < ‖ζ‖) :
    ∏ j, (ζ - x j)⁻¹ = (n.factorial : ℂ) * ∫ s in simplexChart n,
      ((ζ - (∑ j, simplexPoint (k := n + 1) s j * x j : ℝ)) ^ (n + 1))⁻¹ := by
  induction n with
  | zero =>
    have hset : simplexChart 0 = univ := by ext s; simp [simplexChart]
    have hsp : ∀ s : Fin 0 → ℝ, simplexPoint (k := 1) s 0 = 1 := fun s ↦ by
      simpa using sum_simplexPoint' (n := 0) s
    rw [hset, Measure.restrict_univ, volume_pi, Measure.pi_of_empty _ 0, integral_dirac]
    simp [hsp]
  | succ n ih =>
    have hcp : ∀ m, Continuous fun s : Fin m → ℝ ↦ simplexPoint (k := m + 1) s := fun m ↦
      continuous_simplexPoint (k := m + 1)
    rw [Fin.prod_univ_succ, ih (fun j ↦ x j.succ) fun j ↦ hx _]
    have hcont : ContinuousOn (fun s : Fin (n + 1) → ℝ ↦
        ((ζ - (∑ j, simplexPoint (k := n + 2) s j * x j : ℝ)) ^ (n + 2))⁻¹)
        (simplexChart (n + 1)) := by
      refine ContinuousOn.inv₀ (Continuous.continuousOn ?_) fun s hs ↦
        pow_ne_zero _ (sub_ofReal_ne_zero (abs_sum_simplexPoint_mul_le hs hx) hζ)
      have := hcp (n + 1)
      fun_prop
    rw [setIntegral_simplexChart_succ hcont]
    simp only [sum_simplexPoint_cons]
    set y : (Fin n → ℝ) → ℝ := fun s ↦ ∑ j, simplexPoint (k := n + 1) s j * x j.succ
    have hyc : Continuous y := by have := hcp n; simp only [y]; fun_prop
    have hyρ : ∀ s ∈ simplexChart n, |y s| ≤ ρ := fun s hs ↦
      abs_sum_simplexPoint_mul_le hs fun j ↦ hx _
    have hρ : 0 ≤ ρ := (abs_nonneg _).trans (hx 0)
    -- the integrand as a function of both variables
    set Φ : ℝ → (Fin n → ℝ) → ℂ := fun r s ↦
      ((1 - r) ^ n : ℝ) • ((ζ - (r * x 0 + (1 - r) * y s : ℝ)) ^ (n + 2))⁻¹
    have hΦne : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ simplexChart n,
        ζ - (r * x 0 + (1 - r) * y s : ℝ) ≠ 0 := by
      intro r hr s hs
      refine sub_ofReal_ne_zero (ρ := ρ) ?_ hζ
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.2 hr.2)]
      have h1 := mul_le_mul_of_nonneg_left (hx 0) hr.1
      have h2 := mul_le_mul_of_nonneg_left (hyρ s hs) (sub_nonneg.2 hr.2)
      linarith
    have hΦi : Integrable (Function.uncurry Φ)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (simplexChart n))) := by
      rw [Measure.prod_restrict]
      refine IntegrableOn.mono_set (t := Icc (0 : ℝ) 1 ×ˢ simplexChart n) ?_
        (prod_mono Ioo_subset_Icc_self subset_rfl)
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_simplexChart n)) ?_
      have c1 : Continuous fun p : ℝ × (Fin n → ℝ) ↦ ((1 - p.1) ^ n : ℝ) := by fun_prop
      have c2 : Continuous fun p : ℝ × (Fin n → ℝ) ↦
          (ζ - (p.1 * x 0 + (1 - p.1) * y p.2 : ℝ)) ^ (n + 2) := by fun_prop
      refine c1.continuousOn.smul (c2.continuousOn.inv₀ ?_)
      rintro ⟨r, s⟩ ⟨hr, hs⟩
      exact pow_ne_zero _ (hΦne r hr s hs)
    have hswap := integral_integral_swap hΦi
    have e1 : ∀ r : ℝ, ((1 - r) ^ n : ℝ) • ∫ s in simplexChart n,
        ((ζ - (r * x 0 + (1 - r) * y s : ℝ)) ^ (n + 2))⁻¹ = ∫ s in simplexChart n, Φ r s :=
      fun r ↦ (integral_smul _ _).symm
    have e2 : ∀ s ∈ simplexChart n, ∫ r in Ioo (0 : ℝ) 1, Φ r s =
        (n + 1 : ℂ)⁻¹ * ((ζ - x 0)⁻¹ * ((ζ - y s) ^ (n + 1))⁻¹) := by
      intro s hs
      have e3 : ∀ r : ℝ, ζ - (r * x 0 + (1 - r) * y s : ℝ) =
          (r : ℂ) * (ζ - x 0) + (1 - r) * (ζ - y s) := fun r ↦ by push_cast; ring
      simp only [Φ, e3]
      exact integral_feynman_two n fun r hr ↦ by rw [← e3]; exact hΦne r hr s hs
    rw [show (∫ r in Ioo (0 : ℝ) 1, ((1 - r) ^ n : ℝ) • ∫ s in simplexChart n,
        ((ζ - (r * x 0 + (1 - r) * y s : ℝ)) ^ (n + 1 + 1))⁻¹) =
        ∫ r in Ioo (0 : ℝ) 1, ∫ s in simplexChart n, Φ r s from
        integral_congr_ae (Eventually.of_forall e1), hswap,
      setIntegral_congr_fun (measurableSet_simplexChart n) e2, integral_const_mul, integral_const_mul,
      Nat.factorial_succ]
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [Complex.ofReal_sum, y]
    push_cast
    field_simp

/-! ### The contour integral -/

/-- The derivatives of an entire function along the real line. -/
theorem iteratedDeriv_comp_ofReal {g : ℂ → ℂ} (hg : Differentiable ℂ g) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ g x) = fun x : ℝ ↦ iteratedDeriv n g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    have hd : Differentiable ℂ (iteratedDeriv n g) :=
      hg.contDiff.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top n) |>.trans_le le_top)
    exact (hd x).hasDerivAt.comp_ofReal.deriv

/-- **Divided differences are contour integrals.** For an entire function `g` and nodes inside
the circle, `∮ g(ζ) ∏_j (ζ - x_j)⁻¹ dζ = 2πi g[x₁, …, x_k]`. -/
theorem circleIntegral_prod_inv_eq_divDiff {g : ℂ → ℂ} (hg : Differentiable ℂ g) {k : ℕ}
    (hk : 1 ≤ k) (x : Fin k → ℝ) {R : ℝ} (hx : ∀ j, |x j| < R) :
    (∮ ζ in C(0, R), g ζ * ∏ j, (ζ - x j)⁻¹) =
      2 * Real.pi * Complex.I * divDiff (fun y : ℝ ↦ g y) x := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ρ, hρ, hρR⟩ : ∃ ρ, (∀ j, |x j| ≤ ρ) ∧ ρ < R := by
    refine ⟨Finset.univ.sup' Finset.univ_nonempty fun j ↦ |x j|,
      fun j ↦ Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ j), ?_⟩
    exact (Finset.sup'_lt_iff _).2 fun j _ ↦ hx j
  have hR : 0 < R := (abs_nonneg _).trans_lt (hx 0)
  set y : (Fin n → ℝ) → ℝ := fun s ↦ ∑ j, simplexPoint (k := n + 1) s j * x j
  have hyc : Continuous y := by
    have := continuous_simplexPoint (k := n + 1)
    simp only [y]; fun_prop
  have hyρ : ∀ s ∈ simplexChart n, |y s| ≤ ρ := fun s hs ↦ abs_sum_simplexPoint_mul_le hs hρ
  have hcirc : ∀ θ, ‖circleMap 0 R θ‖ = R := fun θ ↦ by simp [abs_of_pos hR]
  simp only [circleIntegral]
  set Ψ : ℝ → (Fin n → ℝ) → ℂ := fun θ s ↦ deriv (circleMap 0 R) θ •
    (g (circleMap 0 R θ) * ((circleMap 0 R θ - y s) ^ (n + 1))⁻¹)
  have e1 : ∀ θ : ℝ, deriv (circleMap 0 R) θ •
      (g (circleMap 0 R θ) * ∏ j, (circleMap 0 R θ - x j)⁻¹) =
        (n.factorial : ℂ) * ∫ s in simplexChart n, Ψ θ s := by
    intro θ
    rw [prod_inv_eq_simplexIntegral n x hρ (by rw [hcirc]; exact hρR)]
    simp only [Ψ, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul]
    ring
  simp only [e1]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hΨi : Integrable (Function.uncurry Ψ)
      ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (simplexChart n))) := by
    rw [Measure.prod_restrict]
    refine IntegrableOn.mono_set (t := Icc (0 : ℝ) (2 * Real.pi) ×ˢ simplexChart n) ?_
      (prod_mono Ioc_subset_Icc_self subset_rfl)
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_simplexChart n)) ?_
    have hgc := hg.continuous
    have hcm : Continuous (circleMap 0 R) := continuous_circleMap 0 R
    have hdc : Continuous (deriv (circleMap 0 R)) := by
      rw [show deriv (circleMap 0 R) = fun θ ↦ circleMap 0 R θ * Complex.I from
        funext fun θ ↦ by simp [deriv_circleMap]]
      fun_prop
    have c1 : Continuous fun p : ℝ × (Fin n → ℝ) ↦ (circleMap 0 R p.1 - y p.2) ^ (n + 1) := by
      fun_prop
    refine (hdc.comp continuous_fst).continuousOn.smul
      ((hgc.comp (hcm.comp continuous_fst)).continuousOn.mul (c1.continuousOn.inv₀ ?_))
    rintro ⟨θ, s⟩ ⟨-, hs⟩
    exact pow_ne_zero _ (sub_ofReal_ne_zero (hyρ s hs) (by rw [hcirc]; exact hρR))
  rw [integral_integral_swap hΨi]
  have e2 : ∀ s ∈ simplexChart n, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), Ψ θ s =
      (2 * Real.pi * Complex.I / n.factorial) * iteratedDeriv n g (y s) := by
    intro s hs
    have hc := (hg.differentiableOn (s := Metric.closedBall 0 R)).circleIntegral_one_div_sub_pow_smul
      n (w := (y s : ℂ)) (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact (hyρ s hs).trans_lt hρR)
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    rw [smul_eq_mul] at hc
    rw [← hc, circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Ψ, smul_eq_mul, one_div]
    ring
  rw [setIntegral_congr_fun (measurableSet_simplexChart n) e2, integral_const_mul]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [divDiff, simplexIntegral, iteratedDeriv_comp_ofReal hg]
  show _ = 2 * Real.pi * Complex.I * ∫ s in simplexChart n, iteratedDeriv n g (y s)
  field_simp

end HearSurface
