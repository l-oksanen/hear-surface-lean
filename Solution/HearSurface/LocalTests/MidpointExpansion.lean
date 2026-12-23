module

public import Solution.HearSurface.LocalTests.Taylor
public import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Expansion at the midpoint of a segment

Let `u₀`, `u₁`, `δ` be functions of a pair of points of a normed space with bounded derivatives.
Suppose that `P(z, w) = u₀(z, w) - 1 - (u₁(z, z) + u₁(w, w)) δ(z, w) / 8` is `o(|z - w|²)` as
`z → w` along every line. Then `P(z, w) + P(w, z) = O(|z - w|⁴)` with a constant that depends
only on the bounds of the derivatives (`abs_expP_add_swap_le`). The proof expands `P` along the
line through the midpoint of the segment.
-/

@[expose] public noncomputable section

namespace HearSurface

open Filter Set Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative bounds of a function along a line with a direction of norm at most one. -/
theorem JetBound.line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℕ} {u : F → ℝ}
    {q v : F} {t A : ℝ} (h : JetBound a u (q + t • v) A 1) (hv : ‖v‖ ≤ 1) :
    JetBound a (fun s : ℝ ↦ u (q + s • v)) t A 1 := by
  have hl : ContDiffAt ℝ a (fun s : ℝ ↦ q + s • v) t :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  refine ⟨h.1.comp t hl, fun k hk ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    ContDiffAt.iteratedDeriv_comp_add_smul (h.1.of_le (by exact_mod_cast hk))]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h.2 k hk)
  rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hv

/-- The defect `u₀(z, w) - 1 - (u₁(z, z) + u₁(w, w)) δ(z, w) / 8`. -/
def expP (u₀ u₁ δ : E × E → ℝ) (z w : E) : ℝ :=
  u₀ (z, w) - 1 - (u₁ (z, z) + u₁ (w, w)) / 8 * δ (z, w)

/-- The derivative bounds of `expP` along a line. -/
theorem jetBound_expP_line {u₀ u₁ δ : E × E → ℝ} {C : ℝ} {z w e f : E} {t : ℝ} (he : ‖e‖ ≤ 1)
    (hf : ‖f‖ ≤ 1)
    (h : JetBound 4 u₀ (z + t • e, w + t • f) C 1 ∧ JetBound 4 δ (z + t • e, w + t • f) C 1)
    (hz : JetBound 4 u₁ (z + t • e, z + t • e) C 1)
    (hw : JetBound 4 u₁ (w + t • f, w + t • f) C 1) :
    JetBound 4 (fun s : ℝ ↦ expP u₀ u₁ δ (z + s • e) (w + s • f)) t (C + 1 + 64 * C ^ 2) 1 := by
  have hn : ∀ {a b : E}, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖(a, b)‖ ≤ 1 := fun ha hb ↦ by
    rw [Prod.norm_mk]; exact max_le ha hb
  have h1 : JetBound 4 (fun s : ℝ ↦ u₀ (z + s • e, w + s • f)) t C 1 :=
    JetBound.line (q := (z, w)) (v := (e, f)) h.1 (hn he hf)
  have h2 : JetBound 4 (fun s : ℝ ↦ δ (z + s • e, w + s • f)) t C 1 :=
    JetBound.line (q := (z, w)) (v := (e, f)) h.2 (hn he hf)
  have h3 : JetBound 4 (fun s : ℝ ↦ u₁ (z + s • e, z + s • e)) t C 1 :=
    JetBound.line (q := (z, z)) (v := (e, e)) hz (hn he he)
  have h4 : JetBound 4 (fun s : ℝ ↦ u₁ (w + s • f, w + s • f)) t C 1 :=
    JetBound.line (q := (w, w)) (v := (f, f)) hw (hn hf hf)
  have h5 := (h1.add (JetBound.const (-1 : ℝ) zero_le_one)).add
    (((JetBound.const (-(1 / 8) : ℝ) zero_le_one).mul zero_le_one (h3.add h4)).mul zero_le_one h2)
  have h6 := h5.mono le_rfl (A' := C + 1 + 64 * C ^ 2) (by
    simp only [norm_neg, norm_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    linarith) zero_le_one le_rfl
  refine h6.congr (Eventually.of_forall fun s ↦ ?_)
  simp only [expP]
  ring

/-- **The expansion at the midpoint.** The derivatives of order at most four of `u₀`, `u₁`, `δ`
are bounded by `C` at the pairs of points of the segment `[w, z]`. On the lines through the
points `y` of the segment `P(y + s e, y)` is `o(s²)`, and `P(y, y) = 0`. Then
`|P(z, w) + P(w, z)| ≤ (C + 1 + 64 C²) |z - w|⁴`. -/
theorem abs_expP_add_swap_le {u₀ u₁ δ : E × E → ℝ} {C : ℝ} {z w : E}
    (h : ∀ x ∈ segment ℝ z w, ∀ y ∈ segment ℝ z w,
      JetBound 4 u₀ (x, y) C 1 ∧ JetBound 4 u₁ (x, y) C 1 ∧ JetBound 4 δ (x, y) C 1)
    (hd : ∀ y ∈ segment ℝ z w, expP u₀ u₁ δ y y = 0)
    (ho : ∀ y ∈ segment ℝ z w, ∀ e : E, ∀ t > (0 : ℝ),
      (∀ s ∈ Icc (0 : ℝ) t, y + s • e ∈ segment ℝ z w) →
      (fun s : ℝ ↦ expP u₀ u₁ δ (y + s • e) y) =o[𝓝[>] 0] fun s ↦ s ^ 2) :
    |expP u₀ u₁ δ z w + expP u₀ u₁ δ w z| ≤ (C + 1 + 64 * C ^ 2) * ‖z - w‖ ^ 4 := by
  have hC : 0 ≤ C := (h z (left_mem_segment ℝ z w) z (left_mem_segment ℝ z w)).1.nonneg
  set A := C + 1 + 64 * C ^ 2
  have hA : 0 ≤ A := by positivity
  rcases eq_or_ne z w with rfl | hne
  · have h2 := hd z (left_mem_segment ℝ z z)
    simp [h2]
  have hr : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set r := ‖z - w‖
  set τ := r / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  set m : E := (1 / 2 : ℝ) • (z + w)
  set e : E := r⁻¹ • (z - w)
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; exact inv_mul_cancel₀ hr.ne'
  have hre : r • e = z - w := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hseg : ∀ t ∈ Icc (-τ) τ, m + t • e ∈ segment ℝ z w := by
    intro t ht
    refine ⟨1 / 2 + t / r, 1 / 2 - t / r, ?_, ?_, by ring, ?_⟩
    · have : -(1 / 2) ≤ t / r := by rw [le_div_iff₀ hr]; linarith [ht.1]
      linarith
    · have : t / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith [ht.2]
      linarith
    · have h1 : t • e = (t / r) • (z - w) := by
        rw [div_eq_mul_inv]; exact smul_smul _ _ _
      rw [h1]; simp only [m]; module
  have hneg : ∀ t ∈ Icc (-τ) τ, -t ∈ Icc (-τ) τ := fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set p : ℝ → ℝ := fun t ↦ expP u₀ u₁ δ (m + t • e) (m + t • -e)
  have hm' : ∀ t : ℝ, m + t • -e = m + (-t) • e := fun t ↦ by module
  have hp : ∀ t ∈ Icc (-τ) τ, JetBound 4 p t A 1 := fun t ht ↦ by
    have h1 := hseg t ht
    have h2 := hseg (-t) (hneg t ht)
    refine jetBound_expP_line he.le (by rw [norm_neg, he]) ?_ (h _ h1 _ h1).2.1 ?_
    · rw [hm']; exact ⟨(h _ h1 _ h2).1, (h _ h1 _ h2).2.2⟩
    · rw [hm']; exact (h _ h2 _ h2).2.1
  -- the cubic bound of `P` on the segment
  have hcub : ∀ (e' : E), ‖e'‖ = 1 → ∀ y ∈ segment ℝ z w, ∀ t : ℝ, 0 ≤ t →
      (∀ s ∈ Icc (0 : ℝ) t, y + s • e' ∈ segment ℝ z w) →
        |expP u₀ u₁ δ (y + t • e') y| ≤ A * t ^ 3 := by
    intro e' he' y hy t ht hs
    rcases ht.eq_or_lt with rfl | htpos
    · rw [zero_smul, add_zero, hd y hy]; simp
    have hj : ∀ s ∈ Icc (0 : ℝ) t, JetBound 4 (fun s : ℝ ↦ expP u₀ u₁ δ (y + s • e') y) s A 1 := by
      intro s hs'
      have h1 := hs s hs'
      have := jetBound_expP_line (z := y) (w := y) (e := e') (f := 0) (t := s) (C := C)
        (u₀ := u₀) (u₁ := u₁) (δ := δ) he'.le (by simp)
        (by rw [smul_zero, add_zero]; exact ⟨(h _ h1 _ hy).1, (h _ h1 _ hy).2.2⟩)
        (h _ h1 _ h1).2.1 (by rw [smul_zero, add_zero]; exact (h _ hy _ hy).2.1)
      simpa only [smul_zero, add_zero] using this
    have h0 := iteratedDeriv_eq_zero_of_isLittleO
      (((hj 0 (left_mem_Icc.2 ht)).1).of_le (by norm_num)) (ho y hy e' t htpos hs)
    exact abs_le_mul_pow_of_iteratedDeriv (n := 3) (f := fun s : ℝ ↦ expP u₀ u₁ δ (y + s • e') y)
      ht hA (fun s hs' ↦ ((hj s hs').1).of_le (by norm_num)) h0 fun s hs' ↦ by
        have := (hj s hs').2 3 (by norm_num)
        rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, one_pow, mul_one, Real.norm_eq_abs] at this
  have hp3 : ∀ t ∈ Icc (-τ) τ, |p t| ≤ A * 8 * |t| ^ 3 := by
    intro t ht
    have hy := hseg (-t) (hneg t ht)
    rcases le_total 0 t with h0 | h0
    · have h1 := hcub e he _ hy (2 * t) (by linarith) fun s hs ↦ by
        have := hseg (-t + s) ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.2]⟩
        rwa [add_smul, ← add_assoc] at this
      have e1 : m + (-t) • e + (2 * t) • e = m + t • e := by module
      rw [e1] at h1
      simp only [p]
      rw [hm', abs_of_nonneg h0]
      exact h1.trans_eq (by ring)
    · have h1 := hcub (-e) (by rw [norm_neg, he]) _ hy (2 * -t) (by linarith) fun s hs ↦ by
        have := hseg (-t - s) ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.1]⟩
        have e2 : m + (-t) • e + s • -e = m + (-t - s) • e := by module
        rwa [e2]
      have e1 : m + (-t) • e + (2 * -t) • -e = m + t • e := by module
      rw [e1] at h1
      simp only [p]
      rw [hm', abs_of_nonpos h0]
      exact h1.trans_eq (by ring)
  have hpo : p =o[𝓝 0] fun t ↦ t ^ 2 := by
    have h1 : p =O[𝓝 0] fun t : ℝ ↦ t ^ 3 := by
      refine Asymptotics.IsBigO.of_bound (A * 8) ?_
      filter_upwards [Icc_mem_nhds (by linarith : -τ < 0) hτ0] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      exact hp3 t ht
    exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_pow (by norm_num))
  have hfin := abs_add_neg_le_of_isLittleO hτ0.le hA (fun t ht ↦ (hp t ht).1) hpo fun t ht ↦ by
    have := (hp t ht).2 4 le_rfl
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, one_pow, mul_one, Real.norm_eq_abs] at this
  have hz : m + τ • e = z := by
    have : τ • e = (1 / 2 : ℝ) • (z - w) := by
      refine (smul_smul _ _ _).trans ?_
      congr 1; rw [hτ]; field_simp
    rw [this]; simp only [m]; module
  have hw : m + (-τ) • e = w := by
    have : (-τ) • e = (-(1 / 2) : ℝ) • (z - w) := by
      refine (smul_smul _ _ _).trans ?_
      congr 1; rw [hτ]; field_simp
    rw [this]; simp only [m]; module
  have hpz : p τ = expP u₀ u₁ δ z w := by simp only [p]; rw [hm', hz, hw]
  have hpw : p (-τ) = expP u₀ u₁ δ w z := by simp only [p]; rw [hm', neg_neg, hz, hw]
  rw [hpz, hpw] at hfin
  refine hfin.trans ?_
  rw [hτ, div_pow]
  have : 0 ≤ A * r ^ 4 := by positivity
  linarith

/-- The version of order two: `u₁(z, w) + u₁(w, z) = u₁(z, z) + u₁(w, w) + O(|z - w|²)`. -/
theorem abs_add_swap_sub_diag_le {u₁ : E × E → ℝ} {C : ℝ} {z w : E}
    (h : ∀ x ∈ segment ℝ z w, ∀ y ∈ segment ℝ z w, JetBound 2 u₁ (x, y) C 1) :
    |(u₁ (z, w) + u₁ (w, z)) - (u₁ (z, z) + u₁ (w, w))| ≤ 5 * C * ‖z - w‖ ^ 2 := by
  have hC : 0 ≤ C := (h z (left_mem_segment ℝ z w) z (left_mem_segment ℝ z w)).nonneg
  rcases eq_or_ne z w with rfl | hne
  · simp
  have hr : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set r := ‖z - w‖
  set τ := r / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  set m : E := (1 / 2 : ℝ) • (z + w)
  set e : E := r⁻¹ • (z - w)
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; exact inv_mul_cancel₀ hr.ne'
  have hre : r • e = z - w := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hseg : ∀ t ∈ Icc (-τ) τ, m + t • e ∈ segment ℝ z w := by
    intro t ht
    refine ⟨1 / 2 + t / r, 1 / 2 - t / r, ?_, ?_, by ring, ?_⟩
    · have : -(1 / 2) ≤ t / r := by rw [le_div_iff₀ hr]; linarith [ht.1]
      linarith
    · have : t / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith [ht.2]
      linarith
    · have h1 : t • e = (t / r) • (z - w) := by
        rw [div_eq_mul_inv]; exact smul_smul _ _ _
      rw [h1]; simp only [m]; module
  have hneg : ∀ t ∈ Icc (-τ) τ, -t ∈ Icc (-τ) τ := fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hm' : ∀ t : ℝ, m + t • -e = m + (-t) • e := fun t ↦ by module
  have hn : ∀ {a b : E}, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖(a, b)‖ ≤ 1 := fun ha hb ↦ by
    rw [Prod.norm_mk]; exact max_le ha hb
  have he' : ‖-e‖ ≤ 1 := by rw [norm_neg, he]
  set p : ℝ → ℝ := fun t ↦ u₁ (m + t • e, m + t • -e) +
    -(1 / 2) * (u₁ (m + t • e, m + t • e) + u₁ (m + t • -e, m + t • -e))
  have hp : ∀ t ∈ Icc (-τ) τ, JetBound 2 p t (5 * C) 1 := fun t ht ↦ by
    have h1 := hseg t ht
    have h2 := hseg (-t) (hneg t ht)
    rw [← hm'] at h2
    have h3 : JetBound 2 (fun s : ℝ ↦ u₁ (m + s • e, m + s • -e)) t C 1 :=
      JetBound.line (q := (m, m)) (v := (e, -e)) (h _ h1 _ h2) (hn he.le he')
    have h4 : JetBound 2 (fun s : ℝ ↦ u₁ (m + s • e, m + s • e)) t C 1 :=
      JetBound.line (q := (m, m)) (v := (e, e)) (h _ h1 _ h1) (hn he.le he.le)
    have h5 : JetBound 2 (fun s : ℝ ↦ u₁ (m + s • -e, m + s • -e)) t C 1 :=
      JetBound.line (q := (m, m)) (v := (-e, -e)) (h _ h2 _ h2) (hn he' he')
    refine (h3.add ((JetBound.const (-(1 / 2) : ℝ) zero_le_one).mul zero_le_one
      (h4.add h5))).mono le_rfl ?_ zero_le_one le_rfl
    rw [norm_neg, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hp0 : p 0 = 0 := by simp only [p, zero_smul, add_zero]; ring
  have hfin := abs_add_neg_le_of_zero hτ0.le (by positivity : 0 ≤ 5 * C) (fun t ht ↦ (hp t ht).1)
    hp0 fun t ht ↦ by
      have := (hp t ht).2 2 le_rfl
      rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, one_pow, mul_one, Real.norm_eq_abs] at this
  have hz : m + τ • e = z := by
    have : τ • e = (1 / 2 : ℝ) • (z - w) := by
      refine (smul_smul _ _ _).trans ?_
      congr 1; rw [hτ]; field_simp
    rw [this]; simp only [m]; module
  have hw : m + (-τ) • e = w := by
    have : (-τ) • e = (-(1 / 2) : ℝ) • (z - w) := by
      refine (smul_smul _ _ _).trans ?_
      congr 1; rw [hτ]; field_simp
    rw [this]; simp only [m]; module
  have hpz : p τ + p (-τ) = (u₁ (z, w) + u₁ (w, z)) - (u₁ (z, z) + u₁ (w, w)) := by
    simp only [p]; rw [hm', hm', neg_neg, hz, hw]; ring
  rw [hpz] at hfin
  refine hfin.trans ?_
  rw [hτ, div_pow]
  have : 0 ≤ C * r ^ 2 := by positivity
  linarith

end HearSurface
