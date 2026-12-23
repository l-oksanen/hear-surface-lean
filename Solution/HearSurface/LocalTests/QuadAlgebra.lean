module

public import Solution.HearSurface.Kernels.Gaussian
public import Mathlib.Analysis.Complex.Basic

/-!
# Step 2 of the proof of Lemma 33: the bracket of the approximate kernels

The approximate kernels of `4πh² z e^{-zsP}(x, y) e^{-z(1-s)P}(x, y)`, of `e^{-zqP}`,
`q = s(1 - s)`, and of the curvature term have the common factor of the Euclidean heat kernel of
`e^{-zqP}`. This module bounds the other factor `quadBracket`: it is
`O((1 + |z|)^N (d⁴ + h² d² + h⁴))` (`norm_quadBracket_le`).
-/

@[expose] public noncomputable section

namespace HearSurface

/-- The polynomial `∑_{j ≤ J} U_j (z t h²)^j` of the approximate heat kernel. -/
def heatPoly (U : ℕ → ℝ) (J : ℕ) (z : ℂ) (h t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (J + 1), (U j : ℂ) * (z * (t * h ^ 2)) ^ j

/-- The polynomial `∑_{j ≤ J} U_j (z q h²)^j (h² z (1 - q + q j) + d²/4)` of the curvature term. -/
def heatPolyE (U : ℕ → ℝ) (J : ℕ) (z : ℂ) (h q d : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (J + 1), (U j : ℂ) * (z * (q * h ^ 2)) ^ j *
    (h ^ 2 * z * (1 - q + q * j) + d ^ 2 / 4)

/-- The factor of the Euclidean heat kernel of `e^{-zqP}` in the error of the quadratic
kernel. -/
def quadBracket (U : ℕ → ℝ) (J : ℕ) (z : ℂ) (h s d p k : ℝ) : ℂ :=
  p * heatPoly U J z h s * heatPoly U J z h (1 - s) - heatPoly U J z h (s * (1 - s)) -
    k / 6 * heatPolyE U J z h (s * (1 - s)) d

section

variable {U : ℕ → ℝ} {J : ℕ} {C : ℝ} {z : ℂ} {h : ℝ}

theorem norm_mul_pow_le (hh : 0 < h) (h1 : h ≤ 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ J) : ‖(z * (t * h ^ 2)) ^ j‖ ≤ (1 + ‖z‖) ^ J * (h ^ 2) ^ i := by
  have hz := norm_nonneg z
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le h1
  have e : ‖z * (t * h ^ 2 : ℂ)‖ = ‖z‖ * (t * h ^ 2) := by
    rw [norm_mul, show (t * h ^ 2 : ℂ) = ((t * h ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_pow, e]
  have h3 : ‖z‖ * (t * h ^ 2) ≤ (1 + ‖z‖) * h ^ 2 := by
    have : t * h ^ 2 ≤ 1 * h ^ 2 := by gcongr
    nlinarith [sq_nonneg h]
  calc (‖z‖ * (t * h ^ 2)) ^ j ≤ ((1 + ‖z‖) * h ^ 2) ^ j := by gcongr
    _ = (1 + ‖z‖) ^ j * (h ^ 2) ^ j := mul_pow _ _ _
    _ ≤ (1 + ‖z‖) ^ J * (h ^ 2) ^ i := by
      have h4 := pow_le_pow_of_le_one (by positivity) hh2 hij
      have h5 : (1 + ‖z‖) ^ j ≤ (1 + ‖z‖) ^ J := pow_le_pow_right₀ (by linarith) hj
      gcongr

theorem norm_heatPoly_le (hU : ∀ j ≤ J, |U j| ≤ C) (hh : 0 < h) (h1 : h ≤ 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖heatPoly U J z h t‖ ≤ (J + 1) * (C * (1 + ‖z‖) ^ J) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hU 0 (Nat.zero_le _))
  refine (norm_sum_le_of_le (f := fun j ↦ (U j : ℂ) * (z * (t * h ^ 2)) ^ j)
    (n := fun _ ↦ C * (1 + ‖z‖) ^ J) _ fun j hj ↦ ?_).trans_eq (by simp)
  have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have := norm_mul_pow_le (z := z) hh h1 ht0 ht1 (Nat.zero_le j) hj'
  rw [pow_zero, mul_one] at this
  exact mul_le_mul (hU j hj') this (norm_nonneg _) hC

theorem norm_heatPoly_sub_le (hJ : 1 ≤ J) (hU : ∀ j ≤ J, |U j| ≤ C) (hh : 0 < h) (h1 : h ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖heatPoly U J z h t - (U 0 + U 1 * (z * (t * h ^ 2)))‖ ≤
      (J + 1) * (C * ((1 + ‖z‖) ^ J * h ^ 4)) := by
  obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := ⟨J - 1, by omega⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hU 0 (Nat.zero_le _))
  have e : heatPoly U (m + 1) z h t - (U 0 + U 1 * (z * (t * h ^ 2))) =
      ∑ j ∈ Finset.range m, (U (j + 2) : ℂ) * (z * (t * h ^ 2)) ^ (j + 2) := by
    rw [heatPoly, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, zero_add, pow_one, mul_one]
    ring
  rw [e]
  refine (norm_sum_le_of_le (n := fun _ ↦ C * ((1 + ‖z‖) ^ (m + 1) * h ^ 4)) _
    fun j hj ↦ ?_).trans ?_
  · have hj' : j + 2 ≤ m + 1 := by have := Finset.mem_range.1 hj; omega
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := norm_mul_pow_le (z := z) hh h1 ht0 ht1 (show 2 ≤ j + 2 by omega) hj'
    rw [← pow_mul] at this
    exact mul_le_mul (hU _ hj') this (norm_nonneg _) hC
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (0 : ℝ) ≤ C * ((1 + ‖z‖) ^ (m + 1) * h ^ 4) := by positivity
    push_cast
    nlinarith

theorem norm_heatPolyE_factor_le (hh : 0 < h) {q d : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {j : ℕ} (hj : j ≤ J) :
    ‖(h ^ 2 * z * (1 - q + q * j) + d ^ 2 / 4 : ℂ)‖ ≤
      h ^ 2 * (1 + ‖z‖) * (J + 1) + d ^ 2 := by
  have e : (h ^ 2 * z * (1 - q + q * j) : ℂ) = ((h ^ 2 * (1 - q + q * j) : ℝ) : ℂ) * z := by
    push_cast; ring
  have e2 : (d ^ 2 / 4 : ℂ) = ((d ^ 2 / 4 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : 0 ≤ 1 - q := by linarith
  have h3 : q * j ≤ 1 * J := by gcongr
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h4 : 1 - q + q * j ≤ J + 1 := by linarith
    calc h ^ 2 * (1 - q + q * j) * ‖z‖ ≤ h ^ 2 * (J + 1) * (1 + ‖z‖) := by gcongr; linarith
      _ = _ := by ring
  · rw [e2, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [sq_nonneg d]

theorem norm_heatPolyE_le (hU : ∀ j ≤ J, |U j| ≤ C) (hh : 0 < h) (h1 : h ≤ 1) {q d : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ‖heatPolyE U J z h q d‖ ≤
      (J + 1) * (C * (1 + ‖z‖) ^ J * (h ^ 2 * (1 + ‖z‖) * (J + 1) + d ^ 2)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hU 0 (Nat.zero_le _))
  refine (norm_sum_le_of_le (n := fun _ ↦ C * (1 + ‖z‖) ^ J *
    (h ^ 2 * (1 + ‖z‖) * (J + 1) + d ^ 2)) _ fun j hj ↦ ?_).trans_eq (by simp)
  have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have := norm_mul_pow_le (z := z) hh h1 hq0 hq1 (Nat.zero_le j) hj'
  rw [pow_zero, mul_one] at this
  exact mul_le_mul (mul_le_mul (hU j hj') this (norm_nonneg _) hC)
    (norm_heatPolyE_factor_le hh hq0 hq1 hj') (norm_nonneg _) (by positivity)

theorem norm_heatPolyE_sub_le (hU : ∀ j ≤ J, |U j| ≤ C) (hh : 0 < h) (h1 : h ≤ 1)
    {q d : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ‖heatPolyE U J z h q d - U 0 * (h ^ 2 * z * (1 - q) + d ^ 2 / 4)‖ ≤
      (J + 1) * (C * ((1 + ‖z‖) ^ J * h ^ 2) * (h ^ 2 * (1 + ‖z‖) * (J + 1) + d ^ 2)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hU 0 (Nat.zero_le _))
  have e : heatPolyE U J z h q d - U 0 * (h ^ 2 * z * (1 - q) + d ^ 2 / 4) =
      ∑ j ∈ Finset.range J, (U (j + 1) : ℂ) * (z * (q * h ^ 2)) ^ (j + 1) *
        (h ^ 2 * z * (1 - q + q * (j + 1 : ℕ)) + d ^ 2 / 4) := by
    rw [heatPolyE, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, add_zero]
    ring
  rw [e]
  refine (norm_sum_le_of_le (n := fun _ ↦ C * ((1 + ‖z‖) ^ J * h ^ 2) *
    (h ^ 2 * (1 + ‖z‖) * (J + 1) + d ^ 2)) _ fun j hj ↦ ?_).trans ?_
  · have hj' : j + 1 ≤ J := by have := Finset.mem_range.1 hj; omega
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := norm_mul_pow_le (z := z) hh h1 hq0 hq1 (show 1 ≤ j + 1 by omega) hj'
    rw [pow_one] at this
    exact mul_le_mul (mul_le_mul (hU _ hj') this (norm_nonneg _) hC)
      (norm_heatPolyE_factor_le hh hq0 hq1 hj') (norm_nonneg _) (by positivity)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    gcongr
    linarith

/-- The exact part of the bracket. -/
theorem norm_quadExact_le {u₀ u₁ A B q d k : ℝ} (hC1 : 1 ≤ C) (hU0 : |u₀| ≤ C) (hU1 : |u₁| ≤ C)
    (hd2 : d ^ 2 ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hk : |k| ≤ 2 * C) (h0 : |A| ≤ C * d ^ 4)
    (h11 : |B| ≤ C * d ^ 2) :
    ‖(u₀ * A + z * h ^ 2 * (B * (u₀ - q) + k / 6 * q * (k / 24 * d ^ 2 + A)) +
      u₁ ^ 2 * z ^ 2 * q * h ^ 4 : ℂ)‖ ≤
      C ^ 2 * d ^ 4 + (1 + ‖z‖) * h ^ 2 * (4 * C ^ 2 * d ^ 2) +
        C ^ 2 * (1 + ‖z‖) ^ 2 * h ^ 4 := by
  have hC : 0 ≤ C := by linarith
  have hzw : ‖z‖ ≤ 1 + ‖z‖ := by linarith
  have hw0 : 0 ≤ 1 + ‖z‖ := by positivity
  set w := 1 + ‖z‖ with hw
  have hAC : |A| ≤ C * d ^ 2 := by
    refine h0.trans (mul_le_mul_of_nonneg_left ?_ hC)
    nlinarith [sq_nonneg d]
  have m1 : ‖(u₀ * A : ℂ)‖ ≤ C ^ 2 * d ^ 4 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |u₀| * |A| ≤ C * (C * d ^ 4) := mul_le_mul hU0 h0 (abs_nonneg _) hC
      _ = _ := by ring
  have m2 : ‖(z * h ^ 2 * (B * (u₀ - q) + k / 6 * q * (k / 24 * d ^ 2 + A)) : ℂ)‖ ≤
      w * h ^ 2 * (4 * C ^ 2 * d ^ 2) := by
    rw [show (z * h ^ 2 * (B * (u₀ - q) + k / 6 * q * (k / 24 * d ^ 2 + A)) : ℂ) =
      z * ((h ^ 2 * (B * (u₀ - q) + k / 6 * q * (k / 24 * d ^ 2 + A)) : ℝ) : ℂ) by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ h ^ 2)]
    have i1 : |B * (u₀ - q)| ≤ C * d ^ 2 * (2 * C) := by
      rw [abs_mul]
      refine mul_le_mul h11 ?_ (abs_nonneg _) (by positivity)
      have := abs_sub (u₀) q
      rw [abs_of_nonneg hq0] at this
      linarith
    have i2 : |k / 6 * q * (k / 24 * d ^ 2 + A)| ≤ C * (2 * C * d ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq0]
      have i3 : |k / 6| * q ≤ C * 1 := by
        refine mul_le_mul ?_ hq1 hq0 hC
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_iff₀ (by norm_num)]; linarith
      have i4 : |k / 24 * d ^ 2 + A| ≤ 2 * C * d ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg d), abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 24)]
        have : |k| / 24 ≤ C := by rw [div_le_iff₀ (by norm_num)]; linarith
        nlinarith [sq_nonneg d]
      calc _ ≤ (C * 1) * (2 * C * d ^ 2) := mul_le_mul i3 i4 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have i5 : |B * (u₀ - q) + k / 6 * q * (k / 24 * d ^ 2 + A)| ≤ 4 * C ^ 2 * d ^ 2 :=
      (abs_add_le _ _).trans ((add_le_add i1 i2).trans_eq (by ring))
    calc ‖z‖ * (h ^ 2 * |B * (u₀ - q) + k / 6 * q * (k / 24 * d ^ 2 + A)|)
        ≤ w * (h ^ 2 * (4 * C ^ 2 * d ^ 2)) := by gcongr
      _ = _ := by ring
  have m3 : ‖(u₁ ^ 2 * z ^ 2 * q * h ^ 4 : ℂ)‖ ≤ C ^ 2 * w ^ 2 * h ^ 4 := by
    rw [show (u₁ ^ 2 * z ^ 2 * q * h ^ 4 : ℂ) = ((u₁ ^ 2 * q * h ^ 4 : ℝ) : ℂ) * z ^ 2 by
      push_cast; ring, norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg (by positivity)]
    have : u₁ ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; gcongr
    calc u₁ ^ 2 * q * h ^ 4 * ‖z‖ ^ 2 ≤ C ^ 2 * 1 * h ^ 4 * w ^ 2 := by gcongr
      _ = _ := by ring
  exact (norm_add₃_le).trans (add_le_add_three m1 m2 m3)

set_option maxHeartbeats 800000 in
/-- The bracket at the points at which the cutoff is one. -/
theorem norm_quadBracket_le_of_one (hJ : 1 ≤ J) (hC1 : 1 ≤ C) (hU : ∀ j ≤ J, |U j| ≤ C)
    (hh : 0 < h) (h1 : h ≤ 1) {s d k : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hd1 : |d| ≤ 1)
    (hk : |k| ≤ 2 * C) (h0 : |U 0 - 1 - k / 24 * d ^ 2| ≤ C * d ^ 4)
    (h11 : |U 1 - k / 6| ≤ C * d ^ 2) :
    ‖quadBracket U J z h s d 1 k‖ ≤
      12 * (C ^ 2 * (J + 1) ^ 2 * (1 + ‖z‖) ^ (2 * J + 2)) * (d ^ 4 + h ^ 2 * d ^ 2 + h ^ 4) := by
  have hC : 0 ≤ C := by linarith
  set w := 1 + ‖z‖ with hw
  have hw1 : 1 ≤ w := by have := norm_nonneg z; linarith
  have hzw : ‖z‖ ≤ w := by linarith
  have hd2 : d ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hd1
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le h1
  have hs' : 0 ≤ 1 - s := by linarith
  have hs'' : 1 - s ≤ 1 := by linarith
  set q := s * (1 - s) with hq
  have hq0 : 0 ≤ q := mul_nonneg hs0 hs'
  have hq1 : q ≤ 1 := (mul_le_mul hs1 hs'' hs' zero_le_one).trans_eq (one_mul 1)
  set n : ℝ := (J : ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by have : (0 : ℝ) ≤ J := Nat.cast_nonneg J; linarith
  set A := U 0 - 1 - k / 24 * d ^ 2 with hA
  set B := U 1 - k / 6 with hB
  set r₁ := heatPoly U J z h s - (U 0 + U 1 * (z * (s * h ^ 2)))
  set r₂ := heatPoly U J z h (1 - s) - (U 0 + U 1 * (z * ((1 - s : ℝ) * h ^ 2)))
  set r₃ := heatPoly U J z h q - (U 0 + U 1 * (z * (q * h ^ 2)))
  set r₄ := heatPolyE U J z h q d - U 0 * (h ^ 2 * z * (1 - q) + d ^ 2 / 4)
  have b1 : ‖r₁‖ ≤ n * (C * (w ^ J * h ^ 4)) := norm_heatPoly_sub_le hJ hU hh h1 hs0 hs1
  have b2 : ‖r₂‖ ≤ n * (C * (w ^ J * h ^ 4)) := norm_heatPoly_sub_le hJ hU hh h1 hs' hs''
  have b3 : ‖r₃‖ ≤ n * (C * (w ^ J * h ^ 4)) := norm_heatPoly_sub_le hJ hU hh h1 hq0 hq1
  have b4 : ‖r₄‖ ≤ n * (C * (w ^ J * h ^ 2) * (h ^ 2 * w * n + d ^ 2)) :=
    norm_heatPolyE_sub_le hU hh h1 hq0 hq1
  have b5 : ‖heatPoly U J z h (1 - s)‖ ≤ n * (C * w ^ J) := norm_heatPoly_le hU hh h1 hs' hs''
  have hU0 := hU 0 (Nat.zero_le _)
  have hU1 := hU 1 hJ
  have b6 : ‖(U 0 + U 1 * (z * (s * h ^ 2)) : ℂ)‖ ≤ C * w := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have := norm_mul_pow_le (z := z) (J := 1) hh h1 hs0 hs1 (Nat.zero_le 1) le_rfl
    have h5 : ‖z * (s * h ^ 2 : ℂ)‖ ≤ ‖z‖ := by
      rw [norm_mul, show (s * h ^ 2 : ℂ) = ((s * h ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_mul hs1 hh2 (sq_nonneg h) zero_le_one).trans_eq (one_mul 1))
    have h6 : |U 1| * ‖z * (s * h ^ 2 : ℂ)‖ ≤ C * ‖z‖ :=
      mul_le_mul hU1 h5 (norm_nonneg _) hC
    rw [hw]; linarith
  -- the exact part
  set m : ℂ := U 0 * A + z * h ^ 2 * (B * (U 0 - q) + k / 6 * q * (k / 24 * d ^ 2 + A)) +
    U 1 ^ 2 * z ^ 2 * q * h ^ 4
  have key : quadBracket U J z h s d 1 k = m + r₁ * heatPoly U J z h (1 - s) +
      (U 0 + U 1 * (z * (s * h ^ 2))) * r₂ - r₃ - k / 6 * r₄ := by
    have e1 : heatPoly U J z h s = r₁ + (U 0 + U 1 * (z * (s * h ^ 2))) := by simp only [r₁]; ring
    have e2 : heatPoly U J z h (1 - s) = r₂ + (U 0 + U 1 * (z * ((1 - s : ℝ) * h ^ 2))) := by
      simp only [r₂]; ring
    have e3 : heatPoly U J z h q = r₃ + (U 0 + U 1 * (z * (q * h ^ 2))) := by simp only [r₃]; ring
    have e4 : heatPolyE U J z h q d = r₄ + U 0 * (h ^ 2 * z * (1 - q) + d ^ 2 / 4) := by
      simp only [r₄]; ring
    rw [quadBracket, ← hq, e1, e2, e3, e4]
    simp only [m, hA, hB, hq]
    push_cast
    ring
  have hkr : ‖(k / 6 : ℂ)‖ ≤ C := by
    rw [show (k / 6 : ℂ) = ((k / 6 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hm : ‖m‖ ≤ C ^ 2 * d ^ 4 + w * h ^ 2 * (4 * C ^ 2 * d ^ 2) + C ^ 2 * w ^ 2 * h ^ 4 :=
    norm_quadExact_le hC1 hU0 hU1 hd2 hq0 hq1 hk h0 h11
  clear_value m r₁ r₂ r₃ r₄ A B q
  -- the sum of the terms
  set X := d ^ 4 + h ^ 2 * d ^ 2 + h ^ 4
  set P := C ^ 2 * n ^ 2 * w ^ (2 * J + 2)
  have hX : 0 ≤ X := by positivity
  have hd4X : d ^ 4 ≤ X := by simp only [X]; nlinarith [mul_nonneg (sq_nonneg h) (sq_nonneg d), pow_nonneg hh.le 4]
  have hhdX : h ^ 2 * d ^ 2 ≤ X := by simp only [X]; nlinarith [pow_nonneg hh.le 4, sq_nonneg (d ^ 2)]
  have hh4X : h ^ 4 ≤ X := by simp only [X]; nlinarith [mul_nonneg (sq_nonneg h) (sq_nonneg d), sq_nonneg (d ^ 2)]
  have hCC : C ≤ C ^ 2 := by nlinarith
  have hnn : n ≤ n ^ 2 := by nlinarith
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have hwp : ∀ i ≤ 2 * J + 2, w ^ i ≤ w ^ (2 * J + 2) := fun i hi ↦ pow_le_pow_right₀ hw1 hi
  have hW1 : 1 ≤ w ^ (2 * J + 2) := one_le_pow₀ hw1
  have t1 : ‖r₁ * heatPoly U J z h (1 - s)‖ ≤ P * X := by
    rw [norm_mul]
    calc ‖r₁‖ * ‖heatPoly U J z h (1 - s)‖
        ≤ n * (C * (w ^ J * h ^ 4)) * (n * (C * w ^ J)) :=
          mul_le_mul b1 b5 (norm_nonneg _) (by positivity)
      _ = C ^ 2 * n ^ 2 * w ^ (2 * J) * h ^ 4 := by ring
      _ ≤ P * X := by simp only [P]; gcongr <;> first | exact hw1 | omega
  have t2 : ‖(U 0 + U 1 * (z * (s * h ^ 2)) : ℂ) * r₂‖ ≤ P * X := by
    rw [norm_mul]
    calc _ ≤ C * w * (n * (C * (w ^ J * h ^ 4))) :=
          mul_le_mul b6 b2 (norm_nonneg _) (by positivity)
      _ = C ^ 2 * n * w ^ (J + 1) * h ^ 4 := by ring
      _ ≤ P * X := by simp only [P]; gcongr <;> first | exact hw1 | omega
  have t3 : ‖r₃‖ ≤ P * X := b3.trans (by
    calc n * (C * (w ^ J * h ^ 4)) = C * n * w ^ J * h ^ 4 := by ring
      _ ≤ P * X := by simp only [P]; gcongr <;> first | exact hw1 | omega)
  have t4 : ‖(k / 6 : ℂ) * r₄‖ ≤ 2 * (P * X) := by
    rw [norm_mul]
    calc _ ≤ C * (n * (C * (w ^ J * h ^ 2) * (h ^ 2 * w * n + d ^ 2))) :=
          mul_le_mul hkr b4 (norm_nonneg _) hC
      _ = C ^ 2 * n ^ 2 * w ^ (J + 1) * h ^ 4 + C ^ 2 * n * w ^ J * (h ^ 2 * d ^ 2) := by ring
      _ ≤ P * X + P * X := by
          simp only [P]
          gcongr <;> first | exact hw1 | omega
      _ = _ := by ring
  have t5 : ‖m‖ ≤ 6 * (P * X) := hm.trans (by
    have j1 : C ^ 2 * d ^ 4 ≤ P * X := by
      calc C ^ 2 * d ^ 4 = C ^ 2 * 1 * 1 * d ^ 4 := by ring
        _ ≤ P * X := by simp only [P]; gcongr
    have j2 : w * h ^ 2 * (C ^ 2 * d ^ 2) ≤ P * X := by
      calc w * h ^ 2 * (C ^ 2 * d ^ 2) = C ^ 2 * 1 * w ^ 1 * (h ^ 2 * d ^ 2) := by ring
        _ ≤ P * X := by simp only [P]; gcongr <;> first | exact hw1 | omega
    have j3 : C ^ 2 * w ^ 2 * h ^ 4 ≤ P * X := by
      calc C ^ 2 * w ^ 2 * h ^ 4 = C ^ 2 * 1 * w ^ 2 * h ^ 4 := by ring
        _ ≤ P * X := by simp only [P]; gcongr <;> first | exact hw1 | omega
    calc _ = C ^ 2 * d ^ 4 + 4 * (w * h ^ 2 * (C ^ 2 * d ^ 2)) + C ^ 2 * w ^ 2 * h ^ 4 := by ring
      _ ≤ P * X + 4 * (P * X) + P * X := by gcongr
      _ = _ := by ring)
  rw [key]
  have := norm_sub_le (m + r₁ * heatPoly U J z h (1 - s) +
    (U 0 + U 1 * (z * (s * h ^ 2))) * r₂ - r₃) (k / 6 * r₄)
  have h' := norm_sub_le (m + r₁ * heatPoly U J z h (1 - s) +
    (U 0 + U 1 * (z * (s * h ^ 2))) * r₂) r₃
  have h'' := norm_add₃_le (a := m) (b := r₁ * heatPoly U J z h (1 - s))
    (c := (U 0 + U 1 * (z * (s * h ^ 2))) * r₂)
  have hPX : 0 ≤ P * X := by positivity
  calc _ ≤ 11 * (P * X) := by linarith
    _ ≤ 12 * P * X := by linarith

/-- **The bracket of the approximate kernels** is
`O((1 + |z|)^{2J+2} (d⁴ + h² d² + h⁴))`. At the points at which the cutoff `p` is not one the
distance `d` is at least `r₁`. -/
theorem norm_quadBracket_le (hJ : 1 ≤ J) (hC1 : 1 ≤ C) (hU : ∀ j ≤ J, |U j| ≤ C)
    (hh : 0 < h) (h1 : h ≤ 1) {s d p k r₁ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hd1 : |d| ≤ 1)
    (hk : |k| ≤ 2 * C) (h0 : |U 0 - 1 - k / 24 * d ^ 2| ≤ C * d ^ 4)
    (h11 : |U 1 - k / 6| ≤ C * d ^ 2) (hr : 0 < r₁) (hp : |p| ≤ C) (hpr : p = 1 ∨ r₁ ≤ d) :
    ‖quadBracket U J z h s d p k‖ ≤
      (12 + 4 * C / r₁ ^ 4) * (C ^ 2 * (J + 1) ^ 2 * (1 + ‖z‖) ^ (2 * J + 2)) *
        (d ^ 4 + h ^ 2 * d ^ 2 + h ^ 4) := by
  have hC : 0 ≤ C := by linarith
  have hw1 : 1 ≤ 1 + ‖z‖ := by have := norm_nonneg z; linarith
  rcases hpr with rfl | hrd
  · refine (norm_quadBracket_le_of_one hJ hC1 hU hh h1 hs0 hs1 hd1 hk h0 h11).trans ?_
    gcongr
    have : 0 ≤ 4 * C / r₁ ^ 4 := by positivity
    linarith
  set w := 1 + ‖z‖ with hw
  have hd2 : d ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hd1
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le h1
  have hs' : 0 ≤ 1 - s := by linarith
  have hs'' : 1 - s ≤ 1 := by linarith
  have hq0 : 0 ≤ s * (1 - s) := mul_nonneg hs0 hs'
  have hq1 : s * (1 - s) ≤ 1 := (mul_le_mul hs1 hs'' hs' zero_le_one).trans_eq (one_mul 1)
  set n : ℝ := (J : ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by have : (0 : ℝ) ≤ J := Nat.cast_nonneg J; linarith
  have b1 := norm_heatPoly_le (z := z) hU hh h1 hs0 hs1
  have b2 := norm_heatPoly_le (z := z) hU hh h1 hs' hs''
  have b3 := norm_heatPoly_le (z := z) hU hh h1 hq0 hq1
  have b4 := norm_heatPolyE_le (z := z) (d := d) hU hh h1 hq0 hq1
  rw [← hw, ← hn] at b1 b2 b3 b4
  set P := C ^ 2 * n ^ 2 * w ^ (2 * J + 2)
  have hP : 0 ≤ P := by positivity
  have hCC : C ≤ C ^ 2 := by nlinarith
  have hnn : n ≤ n ^ 2 := by nlinarith
  have hkr : ‖(k / 6 : ℂ)‖ ≤ C / 2 := by
    rw [show (k / 6 : ℂ) = ((k / 6 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    rw [div_le_iff₀ (by norm_num)]; linarith
  have t1 : ‖(p : ℂ) * heatPoly U J z h s * heatPoly U J z h (1 - s)‖ ≤ C * P := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ C * (n * (C * w ^ J)) * (n * (C * w ^ J)) :=
          mul_le_mul (mul_le_mul hp b1 (norm_nonneg _) hC) b2 (norm_nonneg _) (by positivity)
      _ = C * (C ^ 2 * n ^ 2 * w ^ (2 * J)) := by ring
      _ ≤ C * P := by simp only [P]; gcongr <;> first | exact hw1 | omega
  have t2 : ‖heatPoly U J z h (s * (1 - s))‖ ≤ P := b3.trans (by
    calc n * (C * w ^ J) = C * n * w ^ J := by ring
      _ ≤ P := by simp only [P]; gcongr <;> first | exact hw1 | omega)
  have t3 : ‖(k / 6 : ℂ) * heatPolyE U J z h (s * (1 - s)) d‖ ≤ 2 * P := by
    rw [norm_mul]
    have e : h ^ 2 * w * n + d ^ 2 ≤ 2 * (w * n) := by
      have : 1 ≤ w * n := by nlinarith
      have : h ^ 2 * (w * n) ≤ 1 * (w * n) := by gcongr
      linarith
    calc _ ≤ C / 2 * (n * (C * w ^ J * (2 * (w * n)))) := by
          refine mul_le_mul hkr (b4.trans ?_) (norm_nonneg _) (by positivity)
          gcongr
      _ = C ^ 2 * n ^ 2 * w ^ (J + 1) := by ring
      _ ≤ P := by simp only [P]; gcongr <;> first | exact hw1 | omega
      _ ≤ 2 * P := by linarith
  have ht : ‖quadBracket U J z h s d p k‖ ≤ 4 * C * P := by
    rw [quadBracket]
    have i1 := norm_sub_le ((p : ℂ) * heatPoly U J z h s * heatPoly U J z h (1 - s) -
      heatPoly U J z h (s * (1 - s))) (k / 6 * heatPolyE U J z h (s * (1 - s)) d)
    have i2 := norm_sub_le ((p : ℂ) * heatPoly U J z h s * heatPoly U J z h (1 - s))
      (heatPoly U J z h (s * (1 - s)))
    nlinarith
  refine ht.trans ?_
  have hd4 : 1 ≤ d ^ 4 / r₁ ^ 4 := by
    rw [le_div_iff₀ (by positivity), one_mul]; gcongr
  calc 4 * C * P ≤ 4 * C * P * (d ^ 4 / r₁ ^ 4) := le_mul_of_one_le_right (by positivity) hd4
    _ = 4 * C / r₁ ^ 4 * P * d ^ 4 := by ring
    _ ≤ (12 + 4 * C / r₁ ^ 4) * P * (d ^ 4 + h ^ 2 * d ^ 2 + h ^ 4) := by
        have : 0 ≤ h ^ 2 * d ^ 2 + h ^ 4 := by positivity
        gcongr
        · linarith
        · linarith

end

end HearSurface
