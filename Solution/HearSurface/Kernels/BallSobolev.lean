module

public import TauCeti.Analysis.Sobolev.Wkp.ContinuousRepresentative.StarConvex
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# The Sobolev embedding `H² ⊆ C⁰` on small discs

`exists_abs_le_ball_sobolev`: for a function `f` that is smooth on a neighbourhood of the closed
disc of radius `s` about `z ∈ ℝ²`,

`|f z| ≤ K (s⁻¹ ‖f‖ + ‖Df‖ + s ‖D²f‖)`,

with the `L²` norms on the disc and an absolute constant `K`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal ContDiff

/-- The model plane `ℝ²`. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The derivatives of a function that is smooth on an open set `T` are in `L²` of a ball whose
closure is contained in `T`. -/
theorem memLp_iteratedFDeriv_ball {f : E2 → ℝ} {T : Set E2} (hT : IsOpen T)
    (hf : ContDiffOn ℝ ∞ f T) {z : E2} {s : ℝ} (hs : closedBall z s ⊆ T) (j : ℕ) :
    MemLp (iteratedFDeriv ℝ j f) 2 (volume.restrict (ball z s)) := by
  have hc : ContinuousOn (iteratedFDeriv ℝ j f) T := by
    have := hf.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
      hT.uniqueDiffOn
    exact this.congr (iteratedFDerivWithin_of_isOpen j hT).symm
  obtain ⟨C, hC⟩ := (isCompact_closedBall z s).exists_bound_of_continuousOn (hc.mono hs)
  have : IsFiniteMeasure (volume.restrict (ball z s)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine MemLp.of_bound ((hc.mono (ball_subset_closedBall.trans hs)).aestronglyMeasurable
    measurableSet_ball) C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (ball_subset_closedBall hx)

/-- **The Sobolev embedding `H² ⊆ C⁰` on small discs of the plane**, with the constants of the
scaling. -/
theorem exists_abs_le_ball_sobolev :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : E2 → ℝ) (T : Set E2), IsOpen T → ContDiffOn ℝ ∞ f T →
      ∀ (z : E2) (s : ℝ), 0 < s → closedBall z s ⊆ T →
        |f z| ≤ K * (s⁻¹ * √(∫ y in ball z s, ‖iteratedFDeriv ℝ 0 f y‖ ^ 2) +
          √(∫ y in ball z s, ‖iteratedFDeriv ℝ 1 f y‖ ^ 2) +
          s * √(∫ y in ball z s, ‖iteratedFDeriv ℝ 2 f y‖ ^ 2)) := by
  set K₀ : ℝ := 4 ^ Fintype.card (Fin 2) / volume.real (ball (0 : E2) 1) *
      (volume.real (ball (0 : E2) 1) ^ (1 - 1 / (2 : ℝ≥0∞).toReal) *
          (2 : ℝ) ^ ((Fintype.card (Fin 2) : ℝ) / (2 : ℝ≥0∞).toReal) +
        (2 : ℝ) ^ Fintype.card (Fin 2) *
          rieszDiamConst (volume : Measure E2) (1 + 1 : ℕ) (2 : ℝ≥0∞) ∞ /
            Fintype.card (Fin 2)) with hK₀
  refine ⟨2 * |K₀|, by positivity, fun f T hT hf z s hs hsT ↦ ?_⟩
  let B : Opens E2 := ⟨ball z s, isOpen_ball⟩
  have hBT : (B : Set E2) ⊆ T := ball_subset_closedBall.trans hsT
  have hfB : ContDiffOn ℝ (1 + 1 : ℕ) f B := (hf.mono hBT).of_le (by simp)
  obtain ⟨v, hv⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := B) (p := 2)
    (1 + 1) hfB fun i _ ↦ memLp_iteratedFDeriv_ball hT hf hsT i
  have hcard : (Fintype.card (Fin 2) : ℝ≥0∞) < (1 + 1 : ℕ) * 2 := by
    simp only [Fintype.card_fin]
    norm_num
  have hdiam : diam (B : Set E2) = 2 * s := Metric.diam_ball_eq z hs.le
  have hbound := Wkp.abs_le_sum_seminorm_of_contDiffOn (μ := volume) (Ω := B) (x₀ := z) (ρ := s)
    (γ := 2) (p := 2) isBounded_ball hs (fun y hy ↦ (convex_ball z s).starConvex hy)
    hdiam.le (m := 1) (Or.inl hcard) v hfB hv (mem_ball_self hs)
  rw [← hK₀, hdiam] at hbound
  have hsem : ∀ (j : ℕ) (hj : j ≤ 1 + 1), Wkp.seminorm (1 + 1) j hj v =
      √(∫ y in ball z s, ‖iteratedFDeriv ℝ j f y‖ ^ 2) := by
    intro j hj
    have h := Wkp.seminorm_rpow_eq_integral_norm_iteratedFDeriv_rpow_of_contDiffOn
      (p := 2) (by norm_num) hj v (hfB.of_le (by exact_mod_cast hj)) hv
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← Real.sqrt_sq (apply_nonneg (Wkp.seminorm (1 + 1) j hj) v), h]
    rfl
  simp only [hsem] at hbound
  set N : ℕ → ℝ := fun j ↦ √(∫ y in ball z s, ‖iteratedFDeriv ℝ j f y‖ ^ 2) with hN
  have hN0 : ∀ j, 0 ≤ N j := fun j ↦ Real.sqrt_nonneg _
  have hsum : ∑ j : Fin (1 + 2), (2 * s) ^ ((j : ℝ) - Fintype.card (Fin 2) / (2 : ℝ≥0∞).toReal) *
      N j = (2 * s)⁻¹ * N 0 + N 1 + 2 * s * N 2 := by
    rw [show (∑ j : Fin (1 + 2), (2 * s) ^ ((j : ℝ) - Fintype.card (Fin 2) / (2 : ℝ≥0∞).toReal) *
      N j) = ∑ j : Fin 3, (2 * s) ^ ((j : ℝ) - Fintype.card (Fin 2) / (2 : ℝ≥0∞).toReal) *
      N j from rfl, Fin.sum_univ_three]
    have e0 : (((0 : Fin 3) : ℕ) : ℝ) - Fintype.card (Fin 2) / (2 : ℝ≥0∞).toReal = -1 := by
      norm_num
    have e1 : (((1 : Fin 3) : ℕ) : ℝ) - Fintype.card (Fin 2) / (2 : ℝ≥0∞).toReal = 0 := by
      norm_num
    have e2 : (((2 : Fin 3) : ℕ) : ℝ) - Fintype.card (Fin 2) / (2 : ℝ≥0∞).toReal = 1 := by
      norm_num
    rw [e0, e1, e2, Real.rpow_neg_one, Real.rpow_zero, Real.rpow_one, one_mul]
    rfl
  change |f z| ≤ K₀ * ∑ j : Fin (1 + 2),
    (2 * s) ^ ((j : ℝ) - Fintype.card (Fin 2) / (2 : ℝ≥0∞).toReal) * N j at hbound
  rw [hsum] at hbound
  change |f z| ≤ 2 * |K₀| * (s⁻¹ * N 0 + N 1 + s * N 2)
  have hs' : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  have hle : (2 * s)⁻¹ * N 0 + N 1 + 2 * s * N 2 ≤ 2 * (s⁻¹ * N 0 + N 1 + s * N 2) := by
    rw [mul_inv]
    nlinarith [mul_nonneg hs' (hN0 0), hN0 1, mul_nonneg hs.le (hN0 2)]
  have hnn : 0 ≤ (2 * s)⁻¹ * N 0 + N 1 + 2 * s * N 2 := by
    have := hN0 0; have := hN0 1; have := hN0 2; positivity
  calc |f z| ≤ K₀ * ((2 * s)⁻¹ * N 0 + N 1 + 2 * s * N 2) := hbound
    _ ≤ |K₀| * ((2 * s)⁻¹ * N 0 + N 1 + 2 * s * N 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hnn
    _ ≤ |K₀| * (2 * (s⁻¹ * N 0 + N 1 + s * N 2)) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = _ := by ring

end HearSurface
