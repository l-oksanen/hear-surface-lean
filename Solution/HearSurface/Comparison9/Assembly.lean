module

public import Solution.HearSurface.HeatInvariants.ConformalVariation
public import Solution.HearSurface.Comparison9.Families

/-!
# Tools for the assembly of Lemma 41

* `isRealBand_filterFn`: a filtered field is a real band function.
* `taylor_error_le`: the errors of the expansion on one surface are at most
  `τ² h h^{M/8} (E + τ)` for `M ≥ 300`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A filtered field, with a filter that vanishes for frequencies outside `[0, A]`, is a real band
function. -/
theorem isRealBand_filterFn (g : Metric S) {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ} {A : ℝ}
    (hB : ∀ p, 0 ≤ p → A < p → B p = 0) (hBb : ∃ C, ∀ p, |B p| ≤ C) (u : L2 g) :
    IsRealBand g h A (fun x ↦ (filterFn g h B u x : ℂ)) ∧
      (fun x : WithMetric g ↦ filterFn g h B u x.ofWithMetric) =ᵐ[vol g]
        (filterOp g h B u : WithMetric g → ℝ) := by
  classical
  set B' : ℝ → ℝ := (Icc 0 A).indicator B with hB'
  have hBB : ∀ p, 0 ≤ p → B p = B' p := fun p hp ↦ by
    by_cases hpA : p ∈ Icc 0 A
    · rw [hB', indicator_of_mem hpA]
    · rw [hB', indicator_of_notMem hpA]
      refine hB p hp ?_
      by_contra hc
      exact hpA ⟨hp, not_lt.1 hc⟩
  have hs : Function.support B' ⊆ Icc 0 A := support_indicator_subset
  have hB'b : ∃ C, ∀ p, |B' p| ≤ C := by
    obtain ⟨C, hC⟩ := hBb
    refine ⟨|C|, fun p ↦ ?_⟩
    by_cases hpA : p ∈ Icc 0 A
    · rw [hB', indicator_of_mem hpA]; exact (hC p).trans (le_abs_self _)
    · rw [hB', indicator_of_notMem hpA, abs_zero]; exact abs_nonneg _
  have hfn : filterFn g h B u = filterFn g h B' u := by
    funext x
    simp only [filterFn]
    exact tsum_congr fun k ↦ by rw [hBB _ (mul_nonneg hh.le (Real.sqrt_nonneg _))]
  have hop : filterOp g h B = filterOp g h B' := filterOp_congr g hh.le hBB
  have hae := filterFn_ae_eq g hh ((Metric.isBounded_Icc 0 A).subset hs) u
  rw [hfn, hop]
  refine ⟨⟨isBandFn_filterFn g h (fun p _ hp ↦ indicator_of_notMem hp _) hh.le u,
    filterOp g h B' u, ?_, ?_⟩, hae.symm⟩
  · obtain ⟨C, hC⟩ := hB'b
    exact filterOp_indicator_filterOp g h hs hC u
  · filter_upwards [hae] with x hx
    rw [hx]

/-- The powers of `h` in the errors of Lemma 41, for `M ≥ 300`. -/
theorem taylor_powers {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {M : ℕ} (hM : 300 ≤ M) :
    h ^ M * (h ^ 2)⁻¹ ≤ h ^ ((2 / 5 : ℝ) * (M - 2)) ∧
    h ^ ((2 / 5 : ℝ) * (M - 2)) ≤ h ∧
    h ^ (4 * M) ≤ (h ^ M) ^ 2 * (h * (h ^ ((M : ℝ) / 8) * h ^ M)) ∧
    (h ^ 10)⁻¹ * h ^ ((2 / 5 : ℝ) * (M - 2)) ≤ h * h ^ ((M : ℝ) / 8) ∧
    (h ^ 10)⁻¹ * (h ^ M * (h ^ 2)⁻¹ * h ^ ((2 / 5 : ℝ) * (M - 2))) ≤
      h * (h ^ ((M : ℝ) / 8) * h ^ M) ∧
    (h ^ 10)⁻¹ * (h ^ ((2 / 5 : ℝ) * (M - 2))) ^ 8 ≤
      (h ^ M) ^ 2 * (h * (h ^ ((M : ℝ) / 8) * h ^ M)) := by
  have hMr : (300 : ℝ) ≤ M := by exact_mod_cast hM
  have hle : ∀ {a b : ℝ}, b ≤ a → h ^ a ≤ h ^ b := fun hab ↦
    Real.rpow_le_rpow_of_exponent_ge hh hh1 hab
  have e1 : h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
  have eM : h ^ M = h ^ (M : ℝ) := (Real.rpow_natCast h M).symm
  have e2 : (h ^ 2)⁻¹ = h ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hh.le, Real.rpow_natCast]
  have e10 : (h ^ 10)⁻¹ = h ^ (-10 : ℝ) := by
    rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hh.le, Real.rpow_natCast]
  have e4 : h ^ (4 * M) = h ^ (4 * (M : ℝ)) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  have eMM : (h ^ M) ^ 2 = h ^ (2 * (M : ℝ)) := by
    rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rw [mul_comm]
  have e8 : (h ^ ((2 / 5 : ℝ) * (M - 2))) ^ 8 = h ^ ((2 / 5 : ℝ) * (M - 2) * 8) := by
    rw [Real.rpow_mul hh.le _ 8, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have em : ∀ a b : ℝ, h ^ a * h ^ b = h ^ (a + b) := fun a b ↦ (Real.rpow_add hh a b).symm
  have em1 : ∀ a : ℝ, h * h ^ a = h ^ (1 + a) := fun a ↦ by
    rw [Real.rpow_add hh, Real.rpow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eM, e2, em]; exact hle (by linarith)
  · conv_rhs => rw [e1]
    exact hle (by linarith)
  · rw [e4, eMM, eM, em, em1, em]; exact hle (by linarith)
  · rw [e10, em, em1]; exact hle (by linarith)
  · rw [e10, e2, eM, em, em, em, em, em1]; exact hle (by linarith)
  · rw [e10, e8, eMM, eM, em, em, em1, em]; exact hle (by linarith)

/-- **The errors of the expansion on one surface** with `ρ = C_ρ h^{2(M-2)/5}`, `τ = h^M` and
`M ≥ 300` are at most `K τ² h h^{M/8} (E + τ)`. -/
theorem taylor_error_le {C Cρ : ℝ} (hC : 0 ≤ C) (hCρ : 0 ≤ Cρ) {h : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) {M : ℕ} (hM : 300 ≤ M) {E : ℝ} (hE : 0 ≤ E) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ Cρ * h ^ ((2 / 5 : ℝ) * (M - 2))) :
    C * (h ^ (4 * M) + (h ^ 10)⁻¹ * ((h ^ M) ^ 2 * E * ρ +
      (h ^ M) ^ 2 * (h ^ M * (h ^ 2)⁻¹) * (ρ + h ^ M * (h ^ 2)⁻¹) +
      (ρ + h ^ M * (h ^ 2)⁻¹) ^ 8)) ≤
    C * (3 * (1 + Cρ) ^ 8) * ((h ^ M) ^ 2 * (h * (h ^ ((M : ℝ) / 8) * (E + h ^ M)))) := by
  obtain ⟨a1, -, a3, a4, a5, a6⟩ := taylor_powers hh hh1 hM
  set r := h ^ ((2 / 5 : ℝ) * (M - 2))
  set t := h ^ M * (h ^ 2)⁻¹
  set τ := h ^ M
  set q := h ^ ((M : ℝ) / 8)
  set d := (h ^ 10)⁻¹
  have hr0 : 0 ≤ r := Real.rpow_nonneg hh.le _
  have hq0 : 0 ≤ q := Real.rpow_nonneg hh.le _
  have hτ0 : 0 ≤ τ := by positivity
  have ht0 : 0 ≤ t := by positivity
  have hd0 : 0 ≤ d := by positivity
  have hsum : ρ + t ≤ (1 + Cρ) * r := by linarith
  set K := (1 + Cρ) ^ 8 with hK
  have h1K : 1 + Cρ ≤ K := le_self_pow₀ (by linarith) (by norm_num)
  have hK0 : 0 ≤ K := by positivity
  have hK1 : 1 ≤ K := by linarith
  have b1 : d * (τ ^ 2 * E * ρ) ≤ K * (τ ^ 2 * (h * (q * E))) := by
    calc d * (τ ^ 2 * E * ρ) ≤ d * (τ ^ 2 * E * (Cρ * r)) := by gcongr
      _ = Cρ * (τ ^ 2 * E * (d * r)) := by ring
      _ ≤ K * (τ ^ 2 * E * (h * q)) := by
          gcongr
          linarith
      _ = _ := by ring
  have b2 : d * (τ ^ 2 * t * (ρ + t)) ≤ K * (τ ^ 2 * (h * (q * τ))) := by
    calc d * (τ ^ 2 * t * (ρ + t)) ≤ d * (τ ^ 2 * t * ((1 + Cρ) * r)) := by gcongr
      _ = (1 + Cρ) * (τ ^ 2 * (d * (t * r))) := by ring
      _ ≤ K * (τ ^ 2 * (h * (q * τ))) := by gcongr
  have b3 : d * (ρ + t) ^ 8 ≤ K * (τ ^ 2 * (h * (q * τ))) := by
    calc d * (ρ + t) ^ 8 ≤ d * ((1 + Cρ) * r) ^ 8 := by gcongr
      _ = K * (d * r ^ 8) := by rw [mul_pow, hK]; ring
      _ ≤ _ := by gcongr
  have b0 : h ^ (4 * M) ≤ K * (τ ^ 2 * (h * (q * τ))) :=
    a3.trans (le_mul_of_one_le_left (by positivity) hK1)
  have hp : 0 ≤ K * (τ ^ 2 * (h * (q * E))) := by positivity
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [mul_add d, mul_add d]
  have e : 3 * K * (τ ^ 2 * (h * (q * (E + τ)))) =
      3 * (K * (τ ^ 2 * (h * (q * E)))) + 3 * (K * (τ ^ 2 * (h * (q * τ)))) := by ring
  rw [e]
  linarith

/-- The zero function is a real band function. -/
theorem isRealBand_zero (η : Metric S) (h κ : ℝ) :
    IsRealBand η h κ fun _ ↦ ((0 : ℝ) : ℂ) := by
  refine ⟨⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun x ↦ by simp⟩, 0, ?_, ?_⟩
  · unfold HasFreqIn
    rw [map_zero]
  · filter_upwards [Lp.coeFn_zero ℝ 2 (vol η)] with x hx
    rw [hx]
    rfl

/-- The difference of two expansions of the same number. -/
theorem taylor_combine {m BY CY BX CX : ℂ} {τ q h E KY KX K : ℝ} (hτ : 0 < τ) (hq : 0 ≤ q)
    (hh : 0 ≤ h) (hE : 0 ≤ E) (hKY : 0 ≤ KY) (hKX : 0 ≤ KX) (hK0 : 0 ≤ K) (hK : KY + KX ≤ K)
    (h1 : ‖m - (τ : ℂ) ^ 2 * (BY + τ * CY)‖ ≤ KY * (τ ^ 2 * (h * (q * (E + τ)))))
    (h2 : ‖m - (τ : ℂ) ^ 2 * (BX + τ * CX)‖ ≤ KX * (τ ^ 2 * (h * (q * (0 + τ))))) :
    ‖(BY - BX) + (τ : ℂ) * (CY - CX)‖ ≤ K * (h * (q * (E + τ))) := by
  have e : (τ : ℂ) ^ 2 * ((BY - BX) + (τ : ℂ) * (CY - CX)) =
      (m - (τ : ℂ) ^ 2 * (BX + τ * CX)) - (m - (τ : ℂ) ^ 2 * (BY + τ * CY)) := by ring
  have hn : τ ^ 2 * ‖(BY - BX) + (τ : ℂ) * (CY - CX)‖ ≤ τ ^ 2 * (K * (h * (q * (E + τ)))) := by
    have e2 : τ ^ 2 = ‖(τ : ℂ) ^ 2‖ := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    rw [e2, ← norm_mul, e, ← e2]
    refine (norm_sub_le _ _).trans ((add_le_add h2 h1).trans ?_)
    have h3 : KX * (τ ^ 2 * (h * (q * (0 + τ)))) ≤ KX * (τ ^ 2 * (h * (q * (E + τ)))) := by
      gcongr
    calc _ ≤ KX * (τ ^ 2 * (h * (q * (E + τ)))) + KY * (τ ^ 2 * (h * (q * (E + τ)))) := by
          linarith
      _ = (KY + KX) * (τ ^ 2 * (h * (q * (E + τ)))) := by ring
      _ ≤ K * (τ ^ 2 * (h * (q * (E + τ)))) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left hn (by positivity)

end HearSurface
