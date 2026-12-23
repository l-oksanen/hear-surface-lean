module

public import Solution.HearSurface.Wave.EdgeIter

/-!
# Comparison of iterated integrals over the times

* `contDiffOn_timeIter`: the iterated integrals are smooth in the parameters.
* `wBd_timeIter`, `wBd_timeIter_sub`: weighted derivative bounds of an iterated integral, and of the
  difference of two iterated integrals.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff

theorem timeIter_eq_zero {k : ℕ} {W : Fin k → ℝ → ℂ} : ∀ {A : ℝ → ℂ}, (∀ s, 0 ≤ s → A s = 0) →
    timeIter W A = 0 := by
  induction k with
  | zero => intro A hA; exact hA 0 le_rfl
  | succ k ih =>
    intro A hA
    rw [timeIter]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [ih fun s hs ↦ hA _ (add_nonneg (le_of_lt ht) hs), mul_zero]

/-- The outer integral is an integral over a bounded interval. -/
theorem timeIter_succ_eq {k : ℕ} (W : Fin (k + 1) → ℝ → ℂ) {A : ℝ → ℂ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hA : ∀ s, τ < s → A s = 0) : timeIter W A =
      ∫ t in (0 : ℝ)..τ, W 0 t * timeIter (fun j ↦ W j.succ) fun s ↦ A (t + s) := by
  rw [timeIter, intervalIntegral.integral_of_le hτ]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 τ) (t := Ioi 0)
    measurableSet_Ioi Ioc_subset_Ioi_self fun t ht ↦ ?_)
  have ht1 : τ < t := by
    by_contra h
    exact ht.2 ⟨ht.1, not_lt.1 h⟩
  rw [timeIter_eq_zero fun s hs ↦ hA _ (by linarith), mul_zero]

/-- **The iterated integrals are smooth in the parameters.** -/
theorem contDiffOn_timeIter (n : ℕ) : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P},
    IsOpen D → ∀ {W : Fin n → P → ℝ → ℂ},
    (∀ j, ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ W j q.1 q.2) (D ×ˢ univ)) → ∀ {A : P → ℝ → ℂ},
    ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ A q.1 q.2) (D ×ˢ univ) → ∀ {τ : ℝ}, 0 ≤ τ →
    (∀ p ∈ D, ∀ s, τ < s → A p s = 0) →
    ContDiffOn ℝ ∞ (fun p ↦ timeIter (fun j ↦ W j p) (A p)) D := by
  induction n with
  | zero =>
    intro P _ _ D hD W hW A hA τ hτ h0
    exact hA.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun p hp ↦ ⟨hp, mem_univ _⟩
  | succ n ih =>
    intro P _ _ D hD W hW A hA τ hτ h0
    have h1 := ih (P := P × ℝ) (D := D ×ˢ Ioo (-1) (τ + 1)) (hD.prod isOpen_Ioo)
      (W := fun j q t ↦ W j.succ q.1 t) (fun j ↦ (hW j.succ).comp
        ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
          fun q hq ↦ ⟨hq.1.1, mem_univ _⟩)
      (A := fun q s ↦ A q.1 (q.2 + s)) (hA.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).add contDiff_snd)).contDiffOn
          fun q hq ↦ ⟨hq.1.1, mem_univ _⟩)
      (τ := τ + 1) (by linarith) fun q hq s hs ↦ h0 _ hq.1 _ (by linarith [hq.2.1])
    have h2 : ContDiffOn ℝ ∞ (fun p ↦ ∫ t in (0 : ℝ)..τ, W 0 p t *
        timeIter (fun j : Fin n ↦ W j.succ p) fun s ↦ A p (t + s)) D := by
      refine ContDiffOn.parametric_intervalIntegral (μ := volume) hD
        (f := fun p t ↦ W 0 p t * timeIter (fun j : Fin n ↦ W j.succ p) fun s ↦ A p (t + s)) ?_
      rw [uIcc_of_le hτ]
      refine ((hW 0).mono (prod_mono subset_rfl (subset_univ _))).mul (h1.mono (prod_mono subset_rfl
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    exact h2.congr fun p hp ↦ timeIter_succ_eq _ hτ (h0 p hp)

section Bounds

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The shift of the function of the sum of the times. -/
theorem wBd_shift {κ : Type} {lam : κ → ℝ} (hl : ∀ k, 1 ≤ lam k) {N : ℕ} {D : κ → Set P}
    (hD : ∀ k, IsOpen (D k)) {A : κ → P → ℝ → ℂ} (hA0 : ∀ k, ∀ p ∈ D k, ∀ s, 1 < s → A k p s = 0)
    (hA : WBd (fun q : κ × Icc (0 : ℝ) 1 ↦ lam q.1) N 0 (fun q ↦ D q.1) fun q p ↦ A q.1 p q.2) :
    WBd (fun q : (κ × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1 ↦ lam q.1.1) N 0 (fun q ↦ D q.1.1)
      fun q p ↦ A q.1.1 p (q.1.2 + q.2) := by
  have hz : ∀ q : (κ × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1, 1 < (q.1.2 : ℝ) + q.2 → ∀ p ∈ D q.1.1,
      (fun p ↦ A q.1.1 p (q.1.2 + q.2)) =ᶠ[𝓝 p] fun _ ↦ 0 := fun q hq p hp ↦ by
    filter_upwards [(hD q.1.1).mem_nhds hp] with p' hp' using hA0 _ p' hp' _ hq
  have hm : ∀ q : (κ × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1, ¬ 1 < (q.1.2 : ℝ) + q.2 →
      (q.1.2 : ℝ) + q.2 ∈ Icc (0 : ℝ) 1 := fun q hq ↦ ⟨add_nonneg q.1.2.2.1 q.2.2.1, not_lt.1 hq⟩
  refine ⟨fun q p hp ↦ ?_, fun a ha ↦ ?_⟩
  · by_cases hq : 1 < (q.1.2 : ℝ) + q.2
    · exact contDiffAt_const.congr_of_eventuallyEq (hz q hq p hp)
    · exact hA.1 (q.1.1, ⟨_, hm q hq⟩) p hp
  · obtain ⟨C, hC⟩ := hA.2 a ha
    refine ⟨|C|, fun q p hp ↦ ?_⟩
    have hl0 : 0 ≤ lam q.1.1 ^ (a + 0) := pow_nonneg (zero_le_one.trans (hl _)) _
    by_cases hq : 1 < (q.1.2 : ℝ) + q.2
    · rw [((hz q hq p hp).iteratedFDeriv ℝ a).self_of_nhds]
      simpa using mul_nonneg (abs_nonneg C) hl0
    · exact (hC (q.1.1, ⟨_, hm q hq⟩) p hp).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) hl0)

/-- The hypotheses on the functions of the times. -/
structure TimeBd {κ : Type} (lam : κ → ℝ) (N m : ℕ) (D : κ → Set P) (W : κ → P → ℝ → ℂ) : Prop where
  smooth : ∀ k, ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ W k q.1 q.2) (D k ×ˢ univ)
  bound : WBd (fun q : κ × Icc (0 : ℝ) 1 ↦ lam q.1) N m (fun q ↦ D q.1) fun q p ↦ W q.1 p q.2

theorem TimeBd.lift {κ : Type} {lam : κ → ℝ} {N m : ℕ} {D : κ → Set P} {W : κ → P → ℝ → ℂ}
    (h : TimeBd lam N m D W) : TimeBd (fun q : κ × Icc (0 : ℝ) 1 ↦ lam q.1) N m (fun q ↦ D q.1)
      fun q ↦ W q.1 :=
  ⟨fun q ↦ h.smooth q.1, h.bound.comp_index fun q : (κ × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1 ↦ (q.1.1, q.2)⟩

theorem TimeBd.shift {κ : Type} {lam : κ → ℝ} (hl : ∀ k, 1 ≤ lam k) {N : ℕ} {D : κ → Set P}
    (hD : ∀ k, IsOpen (D k)) {A : κ → P → ℝ → ℂ} (hA0 : ∀ k, ∀ p ∈ D k, ∀ s, 1 < s → A k p s = 0)
    (h : TimeBd lam N 0 D A) : TimeBd (fun q : κ × Icc (0 : ℝ) 1 ↦ lam q.1) N 0 (fun q ↦ D q.1)
      fun q p s ↦ A q.1 p (q.2 + s) :=
  ⟨fun q ↦ (h.smooth q.1).comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn
    fun _ hx ↦ ⟨hx.1, mem_univ _⟩, wBd_shift hl hD hA0 h.bound⟩

/-- The joint smoothness of the integrand of the outer integral. -/
theorem contDiffOn_timeIter_shift {n : ℕ} {D : Set P} (hD : IsOpen D) {W : Fin n → P → ℝ → ℂ}
    (hW : ∀ j, ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ W j q.1 q.2) (D ×ˢ univ)) {A : P → ℝ → ℂ}
    (hA : ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ A q.1 q.2) (D ×ˢ univ))
    (h0 : ∀ p ∈ D, ∀ s, 1 < s → A p s = 0) :
    ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ timeIter (fun j ↦ W j q.1) fun s ↦ A q.1 (q.2 + s))
      (D ×ˢ Ioi (-1)) :=
  contDiffOn_timeIter n (P := P × ℝ) (D := D ×ˢ Ioi (-1)) (hD.prod isOpen_Ioi) (W := fun j q t ↦ W j q.1 t) (fun j ↦ (hW j).comp
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun q hq ↦ ⟨hq.1.1, mem_univ _⟩)
    (A := fun q s ↦ A q.1 (q.2 + s)) (hA.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).add contDiff_snd)).contDiffOn
        fun q hq ↦ ⟨hq.1.1, mem_univ _⟩) (τ := 2) (by norm_num) fun q hq s hs ↦ h0 _ hq.1 _ (by
          have := hq.2; simp only [mem_Ioi] at this; linarith)

/-- **Bounds of an iterated integral.** -/
theorem wBd_timeIter {N m : ℕ} (n : ℕ) : ∀ {κ : Type} {lam : κ → ℝ}, (∀ k, 1 ≤ lam k) →
    ∀ {D : κ → Set P}, (∀ k, IsOpen (D k)) → ∀ {W : Fin n → κ → P → ℝ → ℂ},
    (∀ j, TimeBd lam N m D (W j)) → ∀ {A : κ → P → ℝ → ℂ}, TimeBd lam N 0 D A →
    (∀ k, ∀ p ∈ D k, ∀ s, 1 < s → A k p s = 0) →
    WBd lam N (n * m) D fun k p ↦ timeIter (fun j ↦ W j k p) (A k p) := by
  induction n with
  | zero =>
    intro κ lam hl D hD W hW A hA h0
    have h1 := hA.bound.comp_index fun k : κ ↦ (k, (⟨0, by simp⟩ : Icc (0 : ℝ) 1))
    rw [zero_mul]
    exact h1
  | succ n ih =>
    intro κ lam hl D hD W hW A hA h0
    have h1 := ih (κ := κ × Icc (0 : ℝ) 1) (lam := fun q ↦ lam q.1) (fun q ↦ hl _) (D := fun q ↦ D q.1)
      (fun q ↦ hD _) (W := fun j q ↦ W j.succ q.1) (fun j ↦ (hW j.succ).lift) (hA.shift hl hD h0)
      fun q p hp s hs ↦ h0 _ p hp _ (by linarith [q.2.2.1])
    have h2 := (hW 0).bound.mulC (fun q ↦ hl _) h1
    have h3 := WBd.integral hD (lam := lam) (f := fun k t p ↦ W 0 k p t *
      timeIter (fun j : Fin n ↦ W j.succ k p) fun s ↦ A k p (t + s)) (fun k t ht p hp ↦ by
        refine ContDiffAt.mul ?_ ?_
        · exact ((hW 0).smooth k).contDiffAt (((hD k).prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
        · exact (contDiffOn_timeIter_shift (hD k) (fun j : Fin n ↦ (hW j.succ).smooth k) (hA.smooth k)
            (h0 k)).contDiffAt (((hD k).prod isOpen_Ioi).mem_nhds ⟨hp, by
              have := ht.1; simp only [mem_Ioi]; linarith⟩)) h2
    rw [show (n + 1) * m = m + n * m by ring]
    refine h3.congr fun k p hp ↦ ?_
    filter_upwards [(hD k).mem_nhds hp] with p' hp'
    exact timeIter_succ_eq _ zero_le_one (h0 k p' hp')

/-- **Bounds of the difference of two iterated integrals.** The factors `g k` are the inverses of
the sizes of the differences of the functions of the times. -/
theorem wBd_timeIter_sub {N m : ℕ} (n : ℕ) : ∀ {κ : Type} {lam : κ → ℝ}, (∀ k, 1 ≤ lam k) →
    ∀ {D : κ → Set P}, (∀ k, IsOpen (D k)) → ∀ {W W' : Fin n → κ → P → ℝ → ℂ},
    (∀ j, TimeBd lam N m D (W j)) → (∀ j, TimeBd lam N m D (W' j)) → ∀ {g : κ → ℝ},
    (∀ j, WBd (fun q : κ × Icc (0 : ℝ) 1 ↦ lam q.1) N m (fun q ↦ D q.1)
      fun q p ↦ (g q.1 : ℂ) * (W j q.1 p q.2 - W' j q.1 p q.2)) →
    ∀ {A : κ → P → ℝ → ℂ}, TimeBd lam N 0 D A →
    (∀ k, ∀ p ∈ D k, ∀ s, 1 < s → A k p s = 0) →
    WBd lam N (n * m) D fun k p ↦ (g k : ℂ) *
      (timeIter (fun j ↦ W j k p) (A k p) - timeIter (fun j ↦ W' j k p) (A k p)) := by
  induction n with
  | zero =>
    intro κ lam hl D hD W W' hW hW' g hg A hA h0
    simpa [timeIter] using WBd.zero (lam := lam) (N := N) (m := 0) (D := D) (F := ℂ)
  | succ n ih =>
    intro κ lam hl D hD W W' hW hW' g hg A hA h0
    have h0' : ∀ q : κ × Icc (0 : ℝ) 1, ∀ p ∈ D q.1, ∀ s, 1 < s → A q.1 p (q.2 + s) = 0 :=
      fun q p hp s hs ↦ h0 _ p hp _ (by linarith [q.2.2.1])
    have h1 := ih (κ := κ × Icc (0 : ℝ) 1) (lam := fun q ↦ lam q.1) (fun q ↦ hl _) (D := fun q ↦ D q.1)
      (fun q ↦ hD _) (W := fun j q ↦ W j.succ q.1) (W' := fun j q ↦ W' j.succ q.1)
      (fun j ↦ (hW j.succ).lift) (fun j ↦ (hW' j.succ).lift) (g := fun q ↦ g q.1)
      (fun j ↦ (hg j.succ).comp_index fun q : (κ × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1 ↦ (q.1.1, q.2))
      (hA.shift hl hD h0) h0'
    have h1' := wBd_timeIter n (κ := κ × Icc (0 : ℝ) 1) (lam := fun q ↦ lam q.1) (fun q ↦ hl _)
      (D := fun q ↦ D q.1) (fun q ↦ hD _) (W := fun j q ↦ W' j.succ q.1) (fun j ↦ (hW' j.succ).lift)
      (hA.shift hl hD h0) h0'
    have h2 := ((hW 0).bound.mulC (fun q ↦ hl _) h1).add (fun q ↦ hl _)
      ((hg 0).mulC (fun q ↦ hl _) h1')
    have hsm : ∀ {W : Fin (n + 1) → κ → P → ℝ → ℂ}, (∀ j, TimeBd lam N m D (W j)) → ∀ k,
        ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ W 0 k q.1 q.2 *
          timeIter (fun j : Fin n ↦ W j.succ k q.1) fun s ↦ A k q.1 (q.2 + s)) (D k ×ˢ Ioi (-1)) :=
      fun {W} hW k ↦ (((hW 0).smooth k).mono (prod_mono subset_rfl (subset_univ _))).mul
        (contDiffOn_timeIter_shift (hD k) (fun j : Fin n ↦ (hW j.succ).smooth k) (hA.smooth k) (h0 k))
    set f : κ → ℝ → P → ℂ := fun k t p ↦ (g k : ℂ) * (W 0 k p t *
        timeIter (fun j : Fin n ↦ W j.succ k p) (fun s ↦ A k p (t + s)) -
      W' 0 k p t * timeIter (fun j : Fin n ↦ W' j.succ k p) (fun s ↦ A k p (t + s))) with hf
    have h3 := WBd.integral hD (lam := lam) (N := N) (m := m + n * m) (f := f) (fun k t ht p hp ↦ by
      have h4 := (contDiffOn_const (c := (g k : ℂ))).mul ((hsm hW k).sub (hsm hW' k))
      exact h4.contDiffAt (((hD k).prod isOpen_Ioi).mem_nhds ⟨hp, by
              have := ht.1; simp only [mem_Ioi]; linarith⟩)) (by
        refine h2.congr fun q p _ ↦ Eventually.of_forall fun p ↦ ?_
        simp only [hf]
        ring)
    rw [show (n + 1) * m = m + n * m by ring]
    refine h3.congr fun k p hp ↦ ?_
    filter_upwards [(hD k).mem_nhds hp] with p' hp'
    have hii : ∀ {W : Fin (n + 1) → κ → P → ℝ → ℂ}, (∀ j, TimeBd lam N m D (W j)) →
        IntervalIntegrable (fun t ↦ W 0 k p' t * timeIter (fun j : Fin n ↦ W j.succ k p')
          fun s ↦ A k p' (t + s)) volume 0 1 := fun {W} hW ↦ by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact (hsm hW k).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hp', by have := ht.1; simp only [mem_Ioi, id]; linarith⟩
    rw [timeIter_succ_eq _ zero_le_one (h0 k p' hp'), timeIter_succ_eq _ zero_le_one (h0 k p' hp'),
      ← intervalIntegral.integral_sub (hii hW) (hii hW'), ← intervalIntegral.integral_const_mul]

end Bounds

end HearSurface
