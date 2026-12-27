module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The symbol of the propagator amplitudes

For the propagator multiplier `f(λ) = Ξ(λ) e^{-itλ/h}`, the term of index `j` of the kernel
expansion (18) has, after the oscillatory factor `e^{i(Z·ξ - t|ξ|²)/h}` is factored out, the
amplitude `ψ(d) U_j (-h²)^j ∑_l (j choose l) Ξ^{(j-l)}(|ξ|²) (-it/h)^l`. This module bounds the
derivatives in `(t, ξ)` of the factor that depends on `(t, ξ)`, the **symbol**: for `Ξ` vanishing
on `[R, ∞)`, `|t| ≤ T` and `0 < h ≤ 1`, its derivatives of order `m` are `O(h^j)` times a bound of
the derivatives of `Ξ` of order at most `j + m` on `[0, ∞)`.

## Main results

* `HearSurface.propSymbol`: the symbol.
* `HearSurface.exists_norm_iteratedFDeriv_propSymbol_le`: the bound of its derivatives.
-/

@[expose] public noncomputable section

namespace HearSurface

open Set Filter Topology
open scoped ContDiff Nat

/-- The model plane `ℝ²`. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **The symbol of the propagator amplitude of index `j`**:
`(t, ξ) ↦ (-h²)^j ∑_{l ≤ j} (j choose l) Ξ^{(j-l)}(|ξ|²) (-it/h)^l`. -/
def propSymbol (h : ℝ) (Ξ : ℝ → ℂ) (j : ℕ) (τ : ℝ × E2) : ℂ :=
  (-(h : ℂ) ^ 2) ^ j * ∑ l ∈ Finset.range (j + 1), (j.choose l : ℂ) *
    iteratedDeriv (j - l) Ξ (‖τ.2‖ ^ 2) * (-(Complex.I * τ.1 / h)) ^ l

/-- The coefficient of the term of index `l` of the symbol. -/
def symbolCoeff (h : ℝ) (j l : ℕ) : ℂ :=
  (-(h : ℂ) ^ 2) ^ j * (j.choose l : ℂ) * (-(Complex.I / h)) ^ l

/-- The symbol as a sum of products of a function of `ξ` and a power of `t`. -/
theorem propSymbol_eq (h : ℝ) (Ξ : ℝ → ℂ) (j : ℕ) :
    propSymbol h Ξ j = fun τ ↦ ∑ l ∈ Finset.range (j + 1), symbolCoeff h j l *
      (iteratedDeriv (j - l) Ξ (‖τ.2‖ ^ 2) * ((τ.1 : ℂ)) ^ l) := by
  funext τ
  simp only [propSymbol, symbolCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show -(Complex.I * τ.1 / h) = -(Complex.I / h) * τ.1 by ring, mul_pow]
  ring

/-- `|c_l| ≤ (j choose l) h^j` for `0 < h ≤ 1` and `l ≤ j`. -/
theorem norm_symbolCoeff_le {h : ℝ} (hh : 0 < h ∧ h ≤ 1) {j l : ℕ} (hl : l ≤ j) :
    ‖symbolCoeff h j l‖ ≤ j.choose l * h ^ j := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.1.ne'
  rw [symbolCoeff, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_neg, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hh.1.le, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg hh.1.le, Complex.norm_natCast]
  have h1 : (h ^ 2) ^ j * (1 / h) ^ l = h ^ (2 * j - l) := by
    rw [← pow_mul, one_div, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hh.1.ne'),
      ← pow_add]
    congr 1; omega
  have h2 : h ^ (2 * j - l) ≤ h ^ j := pow_le_pow_of_le_one hh.1.le hh.2 (by omega)
  calc (h ^ 2) ^ j * (j.choose l : ℝ) * (1 / h) ^ l = j.choose l * h ^ (2 * j - l) := by
        rw [← h1]; ring
    _ ≤ j.choose l * h ^ j := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- The derivatives of a function of `t` alone, read on `ℝ × ℝ²`, are bounded for `|t| ≤ T`. -/
theorem exists_norm_iteratedFDeriv_comp_fst_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (T : ℝ)
    (k : ℕ) : ∃ C, ∀ τ : ℝ × E2, |τ.1| ≤ T →
      ‖iteratedFDeriv ℝ k (fun τ : ℝ × E2 ↦ f τ.1) τ‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    ((hf.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn)
  refine ⟨C, fun τ hτ ↦ ?_⟩
  have hfst := (ContinuousLinearMap.fst ℝ ℝ E2).iteratedFDeriv_comp_right hf τ
    (i := k) (by exact_mod_cast le_top)
  have heq : (fun τ : ℝ × E2 ↦ f τ.1) = f ∘ ContinuousLinearMap.fst ℝ ℝ E2 := rfl
  rw [heq, hfst]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _i : Fin k, ‖ContinuousLinearMap.fst ℝ ℝ E2‖ ≤ 1 :=
    by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)
  have h2 := hC τ.1 ⟨by linarith [neg_abs_le τ.1], le_trans (le_abs_self _) hτ⟩
  calc _ ≤ ‖iteratedFDeriv ℝ k f τ.1‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact h2

/-- The derivatives of `τ ↦ |τ.2|²` are bounded for `|τ.2| ≤ ρ`. -/
theorem exists_norm_iteratedFDeriv_normSq_snd_le (ρ : ℝ) (k : ℕ) :
    ∃ C, ∀ τ : ℝ × E2, ‖τ.2‖ ≤ ρ →
      ‖iteratedFDeriv ℝ k (fun τ : ℝ × E2 ↦ ‖τ.2‖ ^ 2) τ‖ ≤ C := by
  have hf : ContDiff ℝ ∞ fun ξ : E2 ↦ ‖ξ‖ ^ 2 := contDiff_norm_sq ℝ
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E2) ρ).exists_bound_of_continuousOn
    ((hf.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn)
  refine ⟨C, fun τ hτ ↦ ?_⟩
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ E2).iteratedFDeriv_comp_right hf τ
    (i := k) (by exact_mod_cast le_top)
  have heq : (fun τ : ℝ × E2 ↦ ‖τ.2‖ ^ 2) =
      (fun ξ : E2 ↦ ‖ξ‖ ^ 2) ∘ ContinuousLinearMap.snd ℝ ℝ E2 := rfl
  rw [heq, hsnd]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _i : Fin k, ‖ContinuousLinearMap.snd ℝ ℝ E2‖ ≤ 1 :=
    by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)
  have h2 := hC τ.2 (by simpa using hτ)
  calc _ ≤ ‖iteratedFDeriv ℝ k (fun ξ : E2 ↦ ‖ξ‖ ^ 2) τ.2‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact h2

/-- The derivatives of a smooth function vanishing on `[R, ∞)` vanish on `(R, ∞)`. -/
theorem iteratedDeriv_eq_zero_of_gt {Ξ : ℝ → ℂ} {R : ℝ} (hΞ : ∀ lam, R ≤ lam → Ξ lam = 0)
    (k : ℕ) {lam : ℝ} (hlam : R < lam) : iteratedDeriv k Ξ lam = 0 := by
  have hev : Ξ =ᶠ[𝓝 lam] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds hlam] with x hx using hΞ x (le_of_lt hx)
  rw [iteratedDeriv_eq_iteratedFDeriv, (hev.iteratedFDeriv ℝ k).self_of_nhds]
  simp

/-- `iteratedDeriv i (iteratedDeriv k f) = iteratedDeriv (i + k) f`. -/
theorem iteratedDeriv_iteratedDeriv' (f : ℝ → ℂ) (i k : ℕ) :
    iteratedDeriv i (iteratedDeriv k f) = iteratedDeriv (i + k) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- **The derivatives of `Ξ^{(k)}(|ξ|²)`.** If `Ξ` is smooth, vanishes on `[R, ∞)` and its
derivatives of order at most `k + m` are bounded by `B` on `[0, ∞)`, then the derivatives of
order `m` of `τ ↦ Ξ^{(k)}(|τ.2|²)` are bounded by `C B`, with `C` depending only on `R` and
`m`. -/
theorem exists_norm_iteratedFDeriv_iteratedDeriv_normSq_le (R : ℝ) (k m : ℕ) :
    ∃ C, ∀ Ξ : ℝ → ℂ, ContDiff ℝ ∞ Ξ → (∀ lam, R ≤ lam → Ξ lam = 0) → ∀ B : ℝ,
      (∀ i ≤ k + m, ∀ lam, 0 ≤ lam → ‖iteratedDeriv i Ξ lam‖ ≤ B) → ∀ τ : ℝ × E2,
        ‖iteratedFDeriv ℝ m (fun τ : ℝ × E2 ↦ iteratedDeriv k Ξ (‖τ.2‖ ^ 2)) τ‖ ≤ C * B := by
  set ρ := Real.sqrt (max R 0)
  have hD : ∀ i, ∃ D, ∀ τ : ℝ × E2, ‖τ.2‖ ≤ ρ →
      ‖iteratedFDeriv ℝ i (fun τ : ℝ × E2 ↦ ‖τ.2‖ ^ 2) τ‖ ≤ D :=
    fun i ↦ exists_norm_iteratedFDeriv_normSq_snd_le ρ i
  choose D hD using hD
  set D₀ : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), |D i|
  have hD₀ : 1 ≤ D₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨m ! * D₀ ^ m, fun Ξ hΞ hΞ0 B hB τ ↦ ?_⟩
  have hg : ContDiff ℝ ∞ (iteratedDeriv k Ξ) := by
    rw [iteratedDeriv_eq_iterate]; exact hΞ.iterate_deriv k
  have hf : ContDiff ℝ ∞ fun τ : ℝ × E2 ↦ ‖τ.2‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_snd
  by_cases hτ : ‖τ.2‖ ^ 2 ≤ R
  · have hτρ : ‖τ.2‖ ≤ ρ := by
      rw [← Real.sqrt_sq (norm_nonneg τ.2)]
      exact Real.sqrt_le_sqrt (hτ.trans (le_max_left _ _))
    have hcomp := norm_iteratedFDeriv_comp_le hg hf (n := m) (by exact_mod_cast le_top) τ
      (C := B) (D := D₀) (fun i hi ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_iteratedDeriv']
        exact hB (i + k) (by omega) _ (sq_nonneg _))
      (fun i hi1 him ↦ by
        refine (hD i τ hτρ).trans ((le_abs_self _).trans ?_)
        have h1 : |D i| ≤ ∑ i ∈ Finset.range (m + 1), |D i| :=
          Finset.single_le_sum (f := fun i ↦ |D i|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_range.2 (by omega))
        calc |D i| ≤ D₀ := by linarith
          _ = D₀ ^ 1 := (pow_one _).symm
          _ ≤ D₀ ^ i := pow_le_pow_right₀ hD₀ hi1)
    calc _ = ‖iteratedFDeriv ℝ m (iteratedDeriv k Ξ ∘ fun τ : ℝ × E2 ↦ ‖τ.2‖ ^ 2) τ‖ := rfl
      _ ≤ m ! * B * D₀ ^ m := hcomp
      _ = _ := by ring
  · push Not at hτ
    have hopen : IsOpen {τ : ℝ × E2 | R < ‖τ.2‖ ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    have hev : (fun τ : ℝ × E2 ↦ iteratedDeriv k Ξ (‖τ.2‖ ^ 2)) =ᶠ[𝓝 τ] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hτ] with τ' hτ'
      exact iteratedDeriv_eq_zero_of_gt hΞ0 k hτ'
    rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_fun_zero]
    simp only [norm_zero]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by omega) 0 le_rfl)
    positivity

/-- **The bound of the symbol.** For `R`, `T`, `j` and `m` there is `C` such that for `0 < h ≤ 1`,
every smooth `Ξ` vanishing on `[R, ∞)` whose derivatives of order at most `j + m` are bounded by
`B` on `[0, ∞)`, and `|t| ≤ T`, the derivatives of order `m` of the symbol at `(t, ξ)` are bounded
by `C h^j B`. -/
theorem exists_norm_iteratedFDeriv_propSymbol_le (R T : ℝ) (j m : ℕ) :
    ∃ C, ∀ h : ℝ, 0 < h ∧ h ≤ 1 → ∀ Ξ : ℝ → ℂ, ContDiff ℝ ∞ Ξ →
      (∀ lam, R ≤ lam → Ξ lam = 0) → ∀ B : ℝ,
      (∀ i ≤ j + m, ∀ lam, 0 ≤ lam → ‖iteratedDeriv i Ξ lam‖ ≤ B) → ∀ τ : ℝ × E2,
        |τ.1| ≤ T → ‖iteratedFDeriv ℝ m (propSymbol h Ξ j) τ‖ ≤ C * h ^ j * B := by
  -- bounds of the factors
  have hA : ∀ l k, ∃ C, ∀ Ξ : ℝ → ℂ, ContDiff ℝ ∞ Ξ → (∀ lam, R ≤ lam → Ξ lam = 0) →
      ∀ B : ℝ, (∀ i ≤ (j - l) + k, ∀ lam, 0 ≤ lam → ‖iteratedDeriv i Ξ lam‖ ≤ B) →
      ∀ τ : ℝ × E2,
        ‖iteratedFDeriv ℝ k (fun τ : ℝ × E2 ↦ iteratedDeriv (j - l) Ξ (‖τ.2‖ ^ 2)) τ‖ ≤ C * B :=
    fun l k ↦ exists_norm_iteratedFDeriv_iteratedDeriv_normSq_le R (j - l) k
  choose CA hCA using hA
  have hP : ∀ l k, ∃ C, ∀ τ : ℝ × E2, |τ.1| ≤ T →
      ‖iteratedFDeriv ℝ k (fun τ : ℝ × E2 ↦ ((τ.1 : ℂ)) ^ l) τ‖ ≤ C :=
    fun l k ↦ exists_norm_iteratedFDeriv_comp_fst_le (f := fun t : ℝ ↦ (t : ℂ) ^ l)
      (Complex.ofRealCLM.contDiff.pow l) T k
  choose CP hCP using hP
  set C : ℝ := ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) *
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (|CA l k| * |CP l (m - k)|)
  refine ⟨C, fun h hh Ξ hΞ hΞ0 B hB τ hτ ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by omega) 0 le_rfl)
  have hAs : ∀ l, ContDiff ℝ ∞ fun τ : ℝ × E2 ↦ iteratedDeriv (j - l) Ξ (‖τ.2‖ ^ 2) := by
    intro l
    have hg : ContDiff ℝ ∞ (iteratedDeriv (j - l) Ξ) := by
      rw [iteratedDeriv_eq_iterate]; exact hΞ.iterate_deriv _
    exact hg.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hPs : ∀ l, ContDiff ℝ ∞ fun τ : ℝ × E2 ↦ ((τ.1 : ℂ)) ^ l := fun l ↦
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).pow l
  rw [propSymbol_eq, iteratedFDeriv_fun_sum_apply (f := fun (l : ℕ) (τ : ℝ × E2) ↦ symbolCoeff h j l *
      (iteratedDeriv (j - l) Ξ (‖τ.2‖ ^ 2) * ((τ.1 : ℂ)) ^ l))
    (fun l _ ↦ ((contDiff_const.mul ((hAs l).mul (hPs l))).of_le
      (by exact_mod_cast le_top)).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  simp only [C, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hlj : l ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  have hsmul : iteratedFDeriv ℝ m (fun τ : ℝ × E2 ↦ symbolCoeff h j l *
      (iteratedDeriv (j - l) Ξ (‖τ.2‖ ^ 2) * ((τ.1 : ℂ)) ^ l)) τ =
      symbolCoeff h j l • iteratedFDeriv ℝ m (fun τ : ℝ × E2 ↦
        iteratedDeriv (j - l) Ξ (‖τ.2‖ ^ 2) * ((τ.1 : ℂ)) ^ l) τ := by
    have hfun : (fun τ : ℝ × E2 ↦ symbolCoeff h j l *
        (iteratedDeriv (j - l) Ξ (‖τ.2‖ ^ 2) * ((τ.1 : ℂ)) ^ l)) = fun τ : ℝ × E2 ↦
        symbolCoeff h j l • (iteratedDeriv (j - l) Ξ (‖τ.2‖ ^ 2) * ((τ.1 : ℂ)) ^ l) := rfl
    rw [hfun, iteratedFDeriv_const_smul_apply' (((hAs l).mul (hPs l)).of_le
      (by exact_mod_cast le_top)).contDiffAt]
  rw [hsmul, norm_smul]
  have hmul := norm_iteratedFDeriv_mul_le (hAs l) (hPs l) τ (n := m) (by exact_mod_cast le_top)
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * ‖iteratedFDeriv ℝ k (fun τ : ℝ × E2 ↦
          iteratedDeriv (j - l) Ξ (‖τ.2‖ ^ 2)) τ‖ *
        ‖iteratedFDeriv ℝ (m - k) (fun τ : ℝ × E2 ↦ ((τ.1 : ℂ)) ^ l) τ‖ ≤
      (m.choose k : ℝ) * (|CA l k| * |CP l (m - k)|) * B := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 := hCA l k Ξ hΞ hΞ0 B (fun i hi lam hlam ↦ hB i (by omega) lam hlam) τ
    have h2 := hCP l (m - k) τ hτ
    have h1' : ‖iteratedFDeriv ℝ k (fun τ : ℝ × E2 ↦ iteratedDeriv (j - l) Ξ (‖τ.2‖ ^ 2)) τ‖ ≤
        |CA l k| * B := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hB0)
    have h2' := h2.trans (le_abs_self (CP l (m - k)))
    calc (m.choose k : ℝ) * _ * _ ≤ (m.choose k : ℝ) * (|CA l k| * B) * |CP l (m - k)| := by
          gcongr
      _ = _ := by ring
  have hsum := hmul.trans (Finset.sum_le_sum hterm)
  rw [← Finset.sum_mul] at hsum
  have hc := norm_symbolCoeff_le hh hlj
  have hS : 0 ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (|CA l k| * |CP l (m - k)|) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  calc ‖symbolCoeff h j l‖ * _ ≤ (j.choose l * h ^ j) *
        ((∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (|CA l k| * |CP l (m - k)|)) * B) :=
        mul_le_mul hc hsum (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh.1.le _))
    _ = _ := by ring

end HearSurface
