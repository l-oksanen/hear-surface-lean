module

public import Solution.HearSurface.Comparison9.DropLow

/-!
# Replacing `W` by `w` in the cubic coefficients (proof of Lemma 47)

* `MeasFamily.cubic_low`: a part of small frequencies changes the cubic coefficient of a field of
  frequencies at most `A` by a rapid error.
* `MeasFamily.cubic_replace`: the cubic coefficients of `W` and of `ψ(Q) 1_{[p₀/2, B]}(Q) W`
  differ by a rapid error and by `C h^{-12} ‖1_{[B,∞)}(Q) W‖`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A family of measurements with the cutoff frequency `A` is a family with every smaller cutoff
frequency. -/
theorem MeasFamily.mono {ι : Type} {β : ι → Metric S} {h s : ι → ℝ} {F : ι → ℝ → ℂ}
    {meas : ι → Metric S → ℂ} {A A' ε : ℝ} (hM : MeasFamily β h s F meas A ε) (hA : A' ≤ A) :
    MeasFamily β h s F meas A' ε where
  test := hM.test
  seminorm := hM.seminorm
  expand := hM.expand
  exclude m hm L := by
    obtain ⟨C, hC⟩ := hM.exclude m hm L
    exact ⟨C, fun i w v₁ v hw hv₁ hv ↦ hC i w v₁ v hw (hv₁.mono hA) hv⟩

/-- **Dropping small frequencies in the cubic coefficient** (item 1 of Corollary 30): the error
is rapid. -/
theorem MeasFamily.cubic_low {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric S}
    {h s : ι → ℝ} {F : ι → ℝ → ℂ} {meas : ι → Metric S → ℂ} {A ε : ℝ}
    (hM : MeasFamily β h s F meas A ε) (hb : IsBackground σ β h)
    (hs : ∀ i, 0 < s i ∧ s i ≤ h i) (Cw : ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (l w : L2 (β i)), HasFreqIn (β i) (h i) (Icc 0 (min ε A)) l →
      HasFreqIn (β i) (h i) (Icc 0 A) w → ‖l‖ ≤ Cw → ‖w‖ ≤ Cw →
      ‖traceForm (β i) (s i) (F i) 3 (fun _ ↦ ofL2 (β i) (l + w)) -
          traceForm (β i) (s i) (F i) 3 (fun _ ↦ ofL2 (β i) w)‖ ≤ C * h i ^ L := by
  obtain ⟨R, hR⟩ := hM.test
  obtain ⟨Cx, hCx⟩ := hM.exclude 1 (by norm_num) (L + 1)
  obtain ⟨nB, hB⟩ := lemma24_sup_le (X := S) hσ A
  obtain ⟨CB, hCB⟩ := hB β h (hb.mono le_top)
  refine ⟨2 ^ 3 * (|Cx| * (|CB| * |Cw|) * |Cw| * |Cw|), by positivity,
    fun i l w hl hw hln hwn ↦ ?_⟩
  obtain ⟨hh0, hh1⟩ := hb.1 i
  have hl' : HasFreqIn (β i) (h i) (Icc 0 A) l :=
    hasFreqIn_of_subset hl (Icc_subset_Icc le_rfl (min_le_right _ _))
  have hlε : HasFreqIn (β i) (h i) (Icc 0 ε) l :=
    hasFreqIn_of_subset hl (Icc_subset_Icc le_rfl (min_le_left _ _))
  obtain ⟨vl, a1, a2, a3, -, a5⟩ := exists_isBandFn_of_hasFreqIn (β i) hh0 isCompact_Icc l hl
  obtain ⟨vw, b1, b2, b3, -, b5⟩ := exists_isBandFn_of_hasFreqIn (β i) hh0 isCompact_Icc w hw
  have hvlA : IsRealBand (β i) (h i) A vl :=
    ⟨a1.mono (Icc_subset_Icc le_rfl (min_le_right _ _)), l, hl', a2⟩
  have hvlε : IsRealBand (β i) (h i) ε vl :=
    ⟨a1.mono (Icc_subset_Icc le_rfl (min_le_left _ _)), l, hlε, a2⟩
  have hvw : IsRealBand (β i) (h i) A vw := ⟨b1, w, hw, b2⟩
  set f : Fin 2 → S → ℂ := ![vl, vw] with hf
  have hfb : ∀ o, EssBdd (β i) (f o) := fun o ↦ by
    fin_cases o
    · exact a3
    · exact b3
  have hfr : ∀ o, IsRealBand (β i) (h i) A (f o) := fun o ↦ by
    fin_cases o
    · exact hvlA
    · exact hvw
  have hf2 : ∀ o, lpNorm (β i) 2 (f o) ≤ |Cw| := fun o ↦ by
    fin_cases o
    · exact a5.le.trans (hln.trans (le_abs_self _))
    · exact b5.le.trans (hwn.trans (le_abs_self _))
  have hfsup : ∀ o, lpNorm (β i) ∞ (f o) ≤ |CB| * |Cw| * (h i)⁻¹ := fun o ↦ by
    refine lpNorm_top_le (hfb o).aestronglyMeasurable (by positivity) fun x ↦ ?_
    calc ‖f o x‖ ≤ CB * (h i)⁻¹ * lpNorm (β i) 2 (f o) := hCB i _ (hfr o).1 x
      _ ≤ |CB| * (h i)⁻¹ * |Cw| := by
          have := lpNorm_nonneg (β i) 2 (f o)
          have := le_abs_self CB
          have := hf2 o
          gcongr
      _ = _ := by ring
  have key := traceForm_sub_part_le (hs i).1 (hR i) (k := 1 + 2) (by norm_num) hfb 1
    (B := |Cx| * (|CB| * |Cw|) * |Cw| * |Cw| * h i ^ L) (by positivity) fun α ⟨p, hp⟩ ↦ by
      have hp0 : α p = 0 := by
        rcases Fin.exists_fin_two.1 ⟨α p, rfl⟩ with h | h
        · exact h
        · exact absurd h hp
      set τ := Equiv.swap p 2 with hτ
      have e : (fun j ↦ f (α j)) ∘ τ =
          Fin.cons (f (α (τ 0))) (Fin.cons (f (α (τ 1))) fun _ : Fin 1 ↦ vl) := by
        funext j
        fin_cases j
        · rfl
        · rfl
        · change f (α (τ 2)) = vl
          rw [hτ, Equiv.swap_apply_right, hp0]
          rfl
      rw [← traceForm_perm (β i) (s i) (F i) (1 + 2) (fun j ↦ f (α j)) τ, e]
      refine (hCx i _ _ _ (hfb _) (hfr _) fun _ ↦ hvlε).trans ?_
      simp only [Fin.prod_univ_one]
      calc Cx * h i ^ (L + 1) * lpNorm (β i) ∞ (f (α (τ 0))) * lpNorm (β i) 2 (f (α (τ 1))) *
            lpNorm (β i) 2 vl
          ≤ |Cx| * h i ^ (L + 1) * (|CB| * |Cw| * (h i)⁻¹) * |Cw| * |Cw| := by
            have := lpNorm_nonneg (β i) 2 vl
            have := lpNorm_nonneg (β i) 2 (f (α (τ 1)))
            have := lpNorm_nonneg (β i) ∞ (f (α (τ 0)))
            have := le_abs_self Cx
            have := hfsup (α (τ 0))
            have := hf2 (α (τ 1))
            have : lpNorm (β i) 2 vl ≤ |Cw| := hf2 0
            gcongr
        _ = _ := by rw [pow_succ]; field_simp
  have e1 : traceForm (β i) (s i) (F i) 3 (fun _ ↦ ofL2 (β i) (l + w)) =
      traceForm (β i) (s i) (F i) (1 + 2) (fun _ z ↦ f 0 z + f 1 z) :=
    traceForm_congr_ae _ _ _ fun _ ↦ by
      filter_upwards [ofL2_ae_eq (β i) (l + w), Lp.coeFn_add l w, a2, b2] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply]
      simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h3, h4]
      push_cast
      ring
  have e2 : traceForm (β i) (s i) (F i) 3 (fun _ ↦ ofL2 (β i) w) =
      traceForm (β i) (s i) (F i) (1 + 2) (fun _ ↦ f 1) := traceForm_congr_ae _ _ _ fun _ ↦ by
    filter_upwards [ofL2_ae_eq (β i) w, b2] with x e1 e2
    rw [e1, hf]
    exact e2.symm
  rw [e1, e2]
  exact key.trans (le_of_eq (by ring))

/-- **The replacement of `W` by `w = ψ(Q) 1_{[p₀/2, B]}(Q) W` in the cubic coefficient** (§9.2). -/
theorem MeasFamily.cubic_replace {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type}
    {β : ι → Metric S} {h s : ι → ℝ} {F : ι → ℝ → ℂ} {meas : ι → Metric S → ℂ} {A B ε : ℝ}
    (hM : MeasFamily β h s F meas A ε) (hb : IsBackground σ β h)
    (hs : ∀ i, 0 < s i ∧ s i ≤ h i) (hBA : B ≤ A) {p₀ : ℝ} (hp₀ : 0 < p₀) (hpε : 2 * p₀ ≤ ε)
    (hpB : 2 * p₀ ≤ B) {ψ : ℝ → ℝ} (hψ0 : ∀ p, 0 ≤ ψ p) (hψ1 : ∀ p, ψ p ≤ 1)
    (hψs : ∀ p < p₀, ψ p = 0) (hψe : ∀ p ∈ Icc (2 * p₀) B, ψ p = 1) (Cw : ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (W : L2 (β i)), ‖W‖ ≤ Cw → EssBdd (β i) (ofL2 (β i) W) →
      lpNorm (β i) ∞ (ofL2 (β i) W) ≤ Cw * (h i ^ 2)⁻¹ →
      ‖traceForm (β i) (s i) (F i) 3 (fun _ ↦ ofL2 (β i) W) -
          traceForm (β i) (s i) (F i) 3 (fun _ ↦ ofL2 (β i)
            (filterOp (β i) (h i) ψ
              (filterOp (β i) (h i) ((Icc (p₀ / 2) B).indicator fun _ ↦ 1) W)))‖ ≤
        C * ((h i ^ 12)⁻¹ * ‖filterOp (β i) (h i) ((Ici B).indicator fun _ ↦ 1) W‖ +
          h i ^ L) := by
  obtain ⟨C1, hC10, hC1⟩ := (hM.mono hBA).cubic_drop hσ hb hs Cw
  obtain ⟨C2, hC20, hC2⟩ := (hM.mono hBA).cubic_low hσ hb hs Cw L
  refine ⟨C1 + C2, by positivity, fun i W hWn hWb hWinf ↦ ?_⟩
  obtain ⟨hh0, hh1⟩ := hb.1 i
  have k1 := hC1 i W hWn hWb hWinf
  have hI : ∀ I : Set ℝ, ∀ p, |I.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun I p ↦ by
    by_cases hp : p ∈ I <;> simp [hp]
  have hψa : ∀ p, |ψ p| ≤ 1 := fun p ↦ abs_le.2 ⟨by linarith [hψ0 p], hψ1 p⟩
  have hlB : ∀ p, |(Icc 0 B).indicator (fun p ↦ 1 - ψ p) p| ≤ 1 := fun p ↦ by
    by_cases hp : p ∈ Icc 0 B
    · rw [indicator_of_mem hp, abs_le]; constructor <;> linarith [hψ0 p, hψ1 p]
    · rw [indicator_of_notMem hp, abs_zero]; exact zero_le_one
  set w := filterOp (β i) (h i) ψ
    (filterOp (β i) (h i) ((Icc (p₀ / 2) B).indicator fun _ ↦ 1) W) with hw
  have hwB : ∀ p, |ψ p * (Icc (p₀ / 2) B).indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun p ↦ by
    rw [abs_mul]
    exact (mul_le_mul (hψa p) (hI _ p) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hw' : w = filterOp (β i) (h i)
      (fun p ↦ ψ p * (Icc (p₀ / 2) B).indicator (fun _ ↦ (1 : ℝ)) p) W :=
    filterOp_filterOp_comp _ _ ⟨1, hI _⟩ ⟨1, hψa⟩ W
  set l := filterOp (β i) (h i) ((Icc 0 B).indicator fun p ↦ 1 - ψ p) W with hl
  have hsum : l + w = filterOp (β i) (h i) ((Icc 0 B).indicator fun _ ↦ 1) W := by
    rw [hw', hl]
    refine filterOp_add_eq (β i) hh0.le ⟨1, hlB⟩ ⟨1, hwB⟩ ⟨1, hI _⟩ (fun p hp ↦ ?_) W
    by_cases hpB' : p ≤ B
    · rw [indicator_of_mem (show p ∈ Icc 0 B from ⟨hp, hpB'⟩),
        indicator_of_mem (show p ∈ Icc 0 B from ⟨hp, hpB'⟩)]
      by_cases h2 : p₀ / 2 ≤ p
      · rw [indicator_of_mem (show p ∈ Icc (p₀ / 2) B from ⟨h2, hpB'⟩)]; ring
      · rw [hψs p (by push Not at h2; linarith)]; ring
    · have n1 : p ∉ Icc 0 B := fun h' ↦ hpB' h'.2
      have n2 : p ∉ Icc (p₀ / 2) B := fun h' ↦ hpB' h'.2
      rw [indicator_of_notMem n1, indicator_of_notMem n2, indicator_of_notMem n1]; ring
  have hlf : HasFreqIn (β i) (h i) (Icc 0 (min ε B)) l :=
    filterOp_indicator_filterOp _ _ (by
      intro p hp
      have hp' : p ∈ Icc 0 B := by
        by_contra hc; exact hp (indicator_of_notMem hc _)
      refine ⟨hp'.1, le_min ?_ hp'.2⟩
      by_contra hc
      push Not at hc
      apply hp
      rw [indicator_of_mem hp', hψe p ⟨by linarith, hp'.2⟩, sub_self]) hlB _
  have hwf : HasFreqIn (β i) (h i) (Icc 0 B) w := by
    rw [hw']
    exact filterOp_indicator_filterOp _ _ (by
      intro p hp
      have hp' : p ∈ Icc (p₀ / 2) B := by
        by_contra hc
        exact hp (show ψ p * (Icc (p₀ / 2) B).indicator (fun _ ↦ (1 : ℝ)) p = 0 by
          rw [indicator_of_notMem hc, mul_zero])
      exact ⟨by linarith [hp'.1], hp'.2⟩) hwB _
  have k2 := hC2 i l w hlf hwf
    ((norm_filterOp_le_of_bound (β i) (h i) zero_le_one hlB W).trans (by linarith))
    (by rw [hw']; exact (norm_filterOp_le_of_bound (β i) (h i) zero_le_one hwB W).trans
          (by linarith))
  rw [hsum] at k2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add k1 k2).trans ?_)
  have p1 : 0 ≤ C2 * ((h i ^ 12)⁻¹ *
    ‖filterOp (β i) (h i) ((Ici B).indicator fun _ ↦ 1) W‖) := by positivity
  have p2 : 0 ≤ C1 * h i ^ L := by positivity
  rw [mul_assoc]
  linarith

end HearSurface
