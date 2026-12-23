module

public import Solution.HearSurface.Comparison9.LogTame

/-!
# The derivatives of the weight of Lemma 45

* `IsLabelFilter.logTame`: the derivatives of a filter `B` with the endpoint form of §3.1 are at
  most `C ℓ^C (B + h)`.
* `logTame_weight`: the derivatives of the weight `K_h = ψ² / (B² + h²)` are at most
  `C ℓ^C (1 + K_h)`.
* `logTame_sqrt_weight`: the derivatives of `S_h = √(1 + K_h)` are at most `C ℓ^C S_h`.
* `exists_smooth_sqrt`: a smooth function that is the square root above a given point.
-/

@[expose] public noncomputable section

namespace HearSurface

open Filter Set Topology
open scoped ContDiff

/-- The derivatives of `e^{-c/u} φ(u)` for `u > 0` are `e^{-c/u} u^{-2a}` times a smooth
function. -/
theorem exists_iteratedDeriv_exp_form {c δ : ℝ} {φ f : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ∀ u ∈ Ioo 0 δ, f u = Real.exp (-c / u) * φ u) (a : ℕ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ u ∈ Ioo 0 δ,
      iteratedDeriv a f u = Real.exp (-c / u) * ((u ^ (2 * a))⁻¹ * ψ u) := by
  induction a with
  | zero => exact ⟨φ, hφ, fun u hu ↦ by simpa using hf u hu⟩
  | succ a ih =>
    obtain ⟨ψ, hψ, H⟩ := ih
    refine ⟨fun u ↦ c * ψ u - 2 * a * u * ψ u + u ^ 2 * deriv ψ u, ?_, fun u hu ↦ ?_⟩
    · have := (contDiff_infty_iff_deriv.1 hψ).2
      fun_prop
    · have hu0 : u ≠ 0 := hu.1.ne'
      have hev : iteratedDeriv a f =ᶠ[𝓝 u]
          fun u ↦ Real.exp (-c / u) * ((u ^ (2 * a))⁻¹ * ψ u) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx using H x hx
      have d1 : HasDerivAt (fun u : ℝ ↦ -c / u) (c / u ^ 2) u := by
        have := (hasDerivAt_inv hu0).const_mul (-c)
        refine this.congr_deriv ?_
        field_simp
      have d2 : HasDerivAt (fun u : ℝ ↦ (u ^ (2 * a))⁻¹) (-(2 * a) * (u ^ (2 * a))⁻¹ / u) u := by
        have := (hasDerivAt_pow (2 * a) u).inv (pow_ne_zero _ hu0)
        refine this.congr_deriv ?_
        rcases a with - | a
        · simp
        · have : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
          rw [this]
          push_cast
          field_simp
          ring
      have d3 := (hψ.differentiable (by simp) u).hasDerivAt
      rw [iteratedDeriv_succ, hev.deriv_eq]
      refine (d1.exp.mul (d2.mul d3)).deriv.trans ?_
      simp only [Pi.mul_apply]
      have e : u ^ (2 * (a + 1)) = u ^ (2 * a) * u ^ 2 := by ring
      rw [e]
      field_simp
      ring

/-- `e^{-c/u} u^{-2a} ≤ C ℓ^{2a} (e^{-c/u} + h)`. -/
theorem exists_exp_mul_inv_pow_le {c : ℝ} (hc : 0 < c) (a : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ h ∈ scales, ∀ u > 0, Real.exp (-c / u) * (u ^ (2 * a))⁻¹ ≤
      C * logInv h ^ (2 * a) * (Real.exp (-c / u) + h) := by
  refine ⟨(2 / c) ^ (2 * a) * (2 * a).factorial, by positivity, fun h hh u hu ↦ ?_⟩
  have hl := one_le_logInv hh
  have hl0 : 0 < logInv h := one_pos.trans_le hl
  have hh0 := hh.1
  have hfac : (1 : ℝ) ≤ (2 * a).factorial := by
    exact_mod_cast Nat.factorial_pos (2 * a)
  have hE := Real.exp_pos (-c / u)
  have hlp : (1 : ℝ) ≤ logInv h ^ (2 * a) := one_le_pow₀ hl
  by_cases hcu : c / u ≤ 2 * logInv h
  · have h1 : u⁻¹ ≤ 2 / c * logInv h := by
      rw [div_le_iff₀ hu] at hcu
      rw [inv_le_iff_one_le_mul₀ hu, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div hc]
      linarith
    have h2 : (u ^ (2 * a))⁻¹ ≤ (2 / c) ^ (2 * a) * logInv h ^ (2 * a) := by
      rw [← inv_pow, ← mul_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 hu.le) h1 _
    calc Real.exp (-c / u) * (u ^ (2 * a))⁻¹
        ≤ (Real.exp (-c / u) + h) * ((2 / c) ^ (2 * a) * logInv h ^ (2 * a) *
          (2 * a).factorial) := by
          refine mul_le_mul (by linarith) (h2.trans (le_mul_of_one_le_right (by positivity) hfac))
            (by positivity) (by positivity)
      _ = _ := by ring
  · push Not at hcu
    set y := c / (2 * u) with hy
    have hy0 : 0 ≤ y := by positivity
    have hyy : -c / u = -y + -y := by rw [hy]; field_simp; ring
    have h1 : Real.exp (-y) ≤ h := by
      have h2 : Real.exp (-logInv h) = h := by
        rw [logInv, one_div, Real.log_inv, neg_neg, Real.exp_log hh0]
      rw [← h2]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have : c / u = 2 * y := by rw [hy]; field_simp
      linarith
    have h3 : Real.exp (-y) * (u ^ (2 * a))⁻¹ ≤ (2 / c) ^ (2 * a) * (2 * a).factorial := by
      have h4 := Real.pow_div_factorial_le_exp y hy0 (2 * a)
      have h5 : (u ^ (2 * a))⁻¹ = (2 / c) ^ (2 * a) * y ^ (2 * a) := by
        rw [← mul_pow, ← inv_pow]
        congr 1
        rw [hy]; field_simp
      rw [div_le_iff₀ (by positivity)] at h4
      rw [h5, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      calc (2 / c) ^ (2 * a) * y ^ (2 * a)
          ≤ (2 / c) ^ (2 * a) * (Real.exp y * (2 * a).factorial) := by gcongr
        _ = _ := by ring
    rw [hyy, Real.exp_add]
    have hEy := Real.exp_pos (-y)
    calc Real.exp (-y) * Real.exp (-y) * (u ^ (2 * a))⁻¹
        = Real.exp (-y) * (Real.exp (-y) * (u ^ (2 * a))⁻¹) := by ring
      _ ≤ h * ((2 / c) ^ (2 * a) * (2 * a).factorial) :=
          mul_le_mul h1 h3 (by positivity) hh0.le
      _ ≤ (Real.exp (-y) * Real.exp (-y) + h) *
          ((2 / c) ^ (2 * a) * (2 * a).factorial * logInv h ^ (2 * a)) := by
          refine mul_le_mul (by nlinarith) (le_mul_of_one_le_right (by positivity) hlp)
            (by positivity) (by positivity)
      _ = _ := by ring

/-- The derivatives of a filter near an endpoint. -/
theorem HasEndpointForm.exists_bound {A : ℝ → ℝ} {e σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hA : ContDiff ℝ ∞ A) (hf : HasEndpointForm A e σ) (a : ℕ) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ scales, ∀ u ∈ Ioc 0 δ,
      |iteratedDeriv a A (e + σ * u)| ≤ C * logInv h ^ (2 * a) * (A (e + σ * u) + h) := by
  obtain ⟨c, hc, φ, hφ, δ, hδ, hpos, hform⟩ := hf
  obtain ⟨ψ, hψ, H⟩ := exists_iteratedDeriv_exp_form (f := fun u ↦ A (e + σ * u)) hφ hform a
  obtain ⟨C, hC, HC⟩ := exists_exp_mul_inv_pow_le hc a
  have hcomp : IsCompact (Icc 0 (δ / 2)) := isCompact_Icc
  obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn ⟨0, le_rfl, by positivity⟩
    hφ.continuous.continuousOn
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hm : 0 < φ u₀ := hpos _ ⟨hu₀.1, hu₀.2.trans_lt (half_lt_self hδ)⟩
  refine ⟨δ / 2, half_pos hδ, |M| * C * ((φ u₀)⁻¹ + 1), by positivity, fun h hh u hu ↦ ?_⟩
  have hu' : u ∈ Ioo 0 δ := ⟨hu.1, hu.2.trans_lt (half_lt_self hδ)⟩
  have hl := one_le_logInv hh
  have hl0 : 0 < logInv h := one_pos.trans_le hl
  have hh0 := hh.1
  have hder : |iteratedDeriv a A (e + σ * u)| = |iteratedDeriv a (fun u ↦ A (e + σ * u)) u| := by
    have h1 := congrFun (iteratedDeriv_comp_const_mul (n := a) (f := fun y ↦ A (e + y))
      ((hA.comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast le_top)) σ) u
    rw [h1, iteratedDeriv_comp_const_add, abs_mul, abs_pow]
    have : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [this, one_pow, one_mul]
  have hE := Real.exp_pos (-c / u)
  have hφm : φ u₀ ≤ φ u := hmin ⟨hu.1.le, hu.2⟩
  have hAf := hform u hu'
  have hEA : Real.exp (-c / u) ≤ (φ u₀)⁻¹ * A (e + σ * u) := by
    rw [hAf, inv_mul_eq_div, le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left hφm hE.le
  have hA0 : 0 ≤ A (e + σ * u) := by rw [hAf]; exact mul_nonneg hE.le (hm.le.trans hφm)
  have hψM : |ψ u| ≤ |M| := (hM u ⟨hu.1.le, hu.2⟩).trans (le_abs_self _)
  have hup : 0 ≤ (u ^ (2 * a))⁻¹ := by have := hu.1; positivity
  rw [hder, H u hu', abs_mul, abs_mul, abs_of_pos hE, abs_of_nonneg hup]
  calc Real.exp (-c / u) * ((u ^ (2 * a))⁻¹ * |ψ u|)
      = |ψ u| * (Real.exp (-c / u) * (u ^ (2 * a))⁻¹) := by ring
    _ ≤ |M| * (C * logInv h ^ (2 * a) * (Real.exp (-c / u) + h)) :=
        mul_le_mul hψM (HC h hh u hu.1) (by positivity) (abs_nonneg _)
    _ ≤ |M| * (C * logInv h ^ (2 * a) * (((φ u₀)⁻¹ + 1) * (A (e + σ * u) + h))) := by
        have : Real.exp (-c / u) + h ≤ ((φ u₀)⁻¹ + 1) * (A (e + σ * u) + h) := by
          have h1 : 0 ≤ (φ u₀)⁻¹ * h := by positivity
          nlinarith
        gcongr
    _ = _ := by ring

/-- **The endpoint condition** (proof of Lemma 45): the derivatives of a filter `B` of §3.1 are at
most `C ℓ^C (B + h)`. -/
theorem IsLabelFilter.logTame {lo hi : ℝ} {A : ℝ → ℝ} (hA : IsLabelFilter lo hi A) (n : ℕ) :
    LogTame univ n (fun _ ↦ A) (fun h x ↦ A x + h) := by
  intro a _
  obtain ⟨δ₁, hδ₁, C₁, hC₁, H₁⟩ := hA.lower.exists_bound (Or.inl rfl) hA.smooth a
  obtain ⟨δ₂, hδ₂, C₂, hC₂, H₂⟩ := hA.upper.exists_bound (Or.inr rfl) hA.smooth a
  have hcont : Continuous (iteratedDeriv a A) :=
    hA.smooth.continuous_iteratedDeriv a (by exact_mod_cast le_top)
  -- outside the interior the derivatives vanish
  have hz : ∀ x, x ∉ Icc lo hi → iteratedDeriv a A x = 0 := fun x hx ↦ by
    have hev : A =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      by_contra hc
      exact hy (hA.support_subset hc)
    rw [hev.iteratedDeriv_eq]
    simp [iteratedDeriv_const]
  have hzlo : ∀ x ≤ lo, iteratedDeriv a A x = 0 := by
    have : closure (Iio lo) ⊆ {x | iteratedDeriv a A x = 0} :=
      closure_minimal (fun x hx ↦ hz x fun h ↦ not_le.2 hx h.1)
        (isClosed_eq hcont continuous_const)
    rw [closure_Iio] at this
    exact this
  have hzhi : ∀ x, hi ≤ x → iteratedDeriv a A x = 0 := by
    have : closure (Ioi hi) ⊆ {x | iteratedDeriv a A x = 0} :=
      closure_minimal (fun x hx ↦ hz x fun h ↦ not_le.2 hx h.2)
        (isClosed_eq hcont continuous_const)
    rw [closure_Ioi] at this
    exact this
  -- in the middle the filter is bounded below
  obtain ⟨C₃, hC₃, H₃⟩ : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ x ∈ Icc (lo + δ₁) (hi - δ₂),
      |iteratedDeriv a A x| ≤ C₃ * A x := by
    by_cases hne : (Icc (lo + δ₁) (hi - δ₂)).Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hA.smooth.continuous.continuousOn
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := lo + δ₁) (b := hi - δ₂)).exists_bound_of_continuousOn
        hcont.continuousOn
      have hm : 0 < A x₀ := hA.pos _ ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
      refine ⟨|M| / A x₀, by positivity, fun x hx ↦ ((hM x hx).trans (le_abs_self _)).trans ?_⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (hmin hx) (abs_nonneg _)
    · exact ⟨0, le_rfl, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  refine ⟨C₁ + C₂ + C₃, 2 * a, by positivity, fun h hh x _ ↦ ?_⟩
  have hl := one_le_logInv hh
  have hlp : (1 : ℝ) ≤ logInv h ^ (2 * a) := one_le_pow₀ hl
  have hh0 := hh.1
  have hw : 0 ≤ logInv h ^ (2 * a) * (A x + h) :=
    mul_nonneg (zero_le_one.trans hlp) (add_nonneg (hA.nonneg x) hh0.le)
  have fin : ∀ C ≤ C₁ + C₂ + C₃, |iteratedDeriv a A x| ≤ C * (logInv h ^ (2 * a) * (A x + h)) →
      |iteratedDeriv a A x| ≤ (C₁ + C₂ + C₃) * logInv h ^ (2 * a) * (A x + h) := fun C hC h1 ↦ by
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_right hC hw)
  by_cases h1 : x ≤ lo
  · exact fin 0 (by positivity) (by rw [hzlo x h1]; simp)
  by_cases h2 : hi ≤ x
  · exact fin 0 (by positivity) (by rw [hzhi x h2]; simp)
  push Not at h1 h2
  by_cases h3 : x ≤ lo + δ₁
  · have := H₁ h hh (x - lo) ⟨by linarith, by linarith⟩
    rw [show lo + 1 * (x - lo) = x by ring, mul_assoc] at this
    exact fin C₁ (by linarith) this
  by_cases h4 : hi - δ₂ ≤ x
  · have := H₂ h hh (hi - x) ⟨by linarith, by linarith⟩
    rw [show hi + -1 * (hi - x) = x by ring, mul_assoc] at this
    exact fin C₂ (by linarith) this
  push Not at h3 h4
  refine fin C₃ (by linarith) ((H₃ x ⟨h3.le, h4.le⟩).trans (mul_le_mul_of_nonneg_left ?_ hC₃))
  have := hA.nonneg x
  nlinarith

section Weight

variable {B ψ : ℝ → ℝ}

theorem contDiff_weight (sB : ContDiff ℝ ∞ B) (sψ : ContDiff ℝ ∞ ψ) {h : ℝ} (hh : h ∈ scales) :
    ContDiff ℝ ∞ fun p ↦ ψ p ^ 2 / (B p ^ 2 + h ^ 2) :=
  (sψ.pow 2).div ((sB.pow 2).add contDiff_const) fun x ↦ by have := hh.1; positivity

/-- **The derivatives of the weight** `K_h = ψ² / (B² + h²)` are at most `C ℓ^C (1 + K_h)`
(proof of Lemma 45). -/
theorem logTame_weight (sB : ContDiff ℝ ∞ B) (sψ : ContDiff ℝ ∞ ψ) (hB0 : ∀ p, 0 ≤ B p)
    (hψ0 : ∀ p, 0 ≤ ψ p) {n : ℕ} (hB : LogTame univ n (fun _ ↦ B) (fun h x ↦ B x + h))
    (hψ : LogTame univ n (fun _ ↦ ψ) (fun h x ↦ ψ x + h)) :
    LogTame univ n (fun h p ↦ ψ p ^ 2 / (B p ^ 2 + h ^ 2))
      (fun h p ↦ 1 + ψ p ^ 2 / (B p ^ 2 + h ^ 2)) := by
  have hpos : ∀ h ∈ scales, ∀ x, 0 < B x ^ 2 + h ^ 2 := fun h hh x ↦ by
    have := hh.1; positivity
  have hE : LogTame univ n (fun h x ↦ B x ^ 2 + h ^ 2) (fun h x ↦ B x ^ 2 + h ^ 2) := by
    refine LogTame.add (F := fun _ x ↦ B x ^ 2) (F' := fun h _ ↦ h ^ 2) ?_ ?_
      (fun _ _ ↦ sB.pow 2) (fun _ _ ↦ contDiff_const) (fun h hh x _ ↦ (hpos h hh x).le)
    · refine ((hB.mul hB (fun _ _ ↦ sB) (fun _ _ ↦ sB)).congr fun _ _ x ↦ (sq (B x)).symm).weight
        zero_le_two fun h hh x _ ↦ ?_
      nlinarith [sq_nonneg (B x - h)]
    · refine LogTame.scale_const fun h hh x _ ↦ ?_
      rw [abs_of_nonneg (sq_nonneg h)]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hI := LogTame.inv (D := univ) (F := fun h x ↦ B x ^ 2 + h ^ 2)
    (fun h _ ↦ (sB.pow 2).add contDiff_const) hpos
    (fun h hh ↦ ((sB.pow 2).add contDiff_const).inv fun x ↦ (hpos h hh x).ne') hE
  have hψ2 := hψ.mul hψ (fun _ _ ↦ sψ) (fun _ _ ↦ sψ)
  refine ((hψ2.mul hI (fun _ _ ↦ sψ.mul sψ) (fun h hh ↦
    ((sB.pow 2).add contDiff_const).inv fun x ↦ (hpos h hh x).ne')).congr
      fun h _ x ↦ by rw [← sq, div_eq_mul_inv]).weight zero_le_two fun h hh x _ ↦ ?_
  have hp := hpos h hh x
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  have e : 2 * (1 + ψ x ^ 2 / (B x ^ 2 + h ^ 2)) * (B x ^ 2 + h ^ 2) =
      2 * (B x ^ 2 + h ^ 2) + 2 * ψ x ^ 2 := by field_simp
  rw [e]
  nlinarith [sq_nonneg (ψ x - h), sq_nonneg (B x)]

/-- **The derivatives of** `S_h = √(1 + K_h)` are at most `C ℓ^C S_h` (proof of Lemma 45). -/
theorem logTame_sqrt_weight (sB : ContDiff ℝ ∞ B) (sψ : ContDiff ℝ ∞ ψ) (hB0 : ∀ p, 0 ≤ B p)
    (hψ0 : ∀ p, 0 ≤ ψ p) {n : ℕ} (hB : LogTame univ n (fun _ ↦ B) (fun h x ↦ B x + h))
    (hψ : LogTame univ n (fun _ ↦ ψ) (fun h x ↦ ψ x + h)) :
    LogTame univ n (fun h p ↦ √(1 + ψ p ^ 2 / (B p ^ 2 + h ^ 2)))
      (fun h p ↦ √(1 + ψ p ^ 2 / (B p ^ 2 + h ^ 2))) := by
  have hK0 : ∀ h x, 0 ≤ ψ x ^ 2 / (B x ^ 2 + h ^ 2) := fun h x ↦ by positivity
  have hpos : ∀ h ∈ scales, ∀ x, 0 < 1 + ψ x ^ 2 / (B x ^ 2 + h ^ 2) := fun h _ x ↦ by
    linarith [hK0 h x]
  have s : ∀ h ∈ scales, ContDiff ℝ ∞ fun x ↦ 1 + ψ x ^ 2 / (B x ^ 2 + h ^ 2) := fun h hh ↦
    contDiff_const.add (contDiff_weight sB sψ hh)
  refine LogTame.sqrt (F := fun h x ↦ 1 + ψ x ^ 2 / (B x ^ 2 + h ^ 2)) s hpos
    (fun h hh ↦ (s h hh).inv fun x ↦ (hpos h hh x).ne')
    (fun h hh ↦ (s h hh).sqrt fun x ↦ (hpos h hh x).ne') ?_
  refine LogTame.add (F := fun _ _ ↦ 1) (F' := fun h x ↦ ψ x ^ 2 / (B x ^ 2 + h ^ 2)) ?_
    (logTame_weight sB sψ hB0 hψ0 hB hψ) (fun _ _ ↦ contDiff_const)
    (fun h hh ↦ contDiff_weight sB sψ hh) (fun h hh x _ ↦ (hpos h hh x).le)
  refine LogTame.scale_const (c := fun _ ↦ 1) fun h _ x _ ↦ ?_
  rw [abs_one]
  linarith [hK0 h x]

end Weight

/-- A smooth function that is the square root on `[c², ∞)` and at most `c` below `c²`. -/
theorem exists_smooth_sqrt {c : ℝ} (hc : 0 < c) : ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧
    (∀ x, c ^ 2 ≤ x → r x = √x) ∧ ∀ x ≤ c ^ 2, r x ≤ c := by
  have hc2 : 0 < c ^ 2 / 2 := by positivity
  set t : ℝ → ℝ := fun x ↦ Real.smoothTransition ((x - c ^ 2 / 2) / (c ^ 2 / 2)) with ht
  have st : ContDiff ℝ ∞ t := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  set s : ℝ → ℝ := fun x ↦ t x * x + (1 - t x) * c ^ 2 with hs
  have ss : ContDiff ℝ ∞ s := (st.mul contDiff_id).add ((contDiff_const.sub st).mul contDiff_const)
  have t0 : ∀ x, 0 ≤ t x := fun x ↦ Real.smoothTransition.nonneg _
  have t1 : ∀ x, t x ≤ 1 := fun x ↦ Real.smoothTransition.le_one _
  have hpos : ∀ x, 0 < s x := fun x ↦ by
    by_cases hx : x ≤ c ^ 2 / 2
    · have : t x = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hc2.le)
      simp only [hs, this]
      nlinarith
    · push Not at hx
      have h1 : 0 ≤ t x * (x - c ^ 2 / 2) := mul_nonneg (t0 x) (by linarith)
      have h2 : 0 ≤ (1 - t x) * (c ^ 2 / 2) := mul_nonneg (by linarith [t1 x]) hc2.le
      simp only [hs]
      nlinarith
  refine ⟨fun x ↦ √(s x), ss.sqrt fun x ↦ (hpos x).ne', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have : t x = 1 := Real.smoothTransition.one_of_one_le (by
      rw [one_le_div hc2]; linarith)
    simp only [hs, this]
    congr 1; ring
  · have : s x ≤ c ^ 2 := by
      have := mul_nonneg (t0 x) (sub_nonneg.2 hx)
      simp only [hs]; nlinarith
    calc √(s x) ≤ √(c ^ 2) := Real.sqrt_le_sqrt this
      _ = c := Real.sqrt_sq hc.le

end HearSurface
