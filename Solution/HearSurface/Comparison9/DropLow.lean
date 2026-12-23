module

public import Solution.HearSurface.Comparison9.Quadratic

/-!
# Restricting the arguments of the coefficients (proof of Lemma 42)

* `MeasFamily.quad_drop`: the frequencies below `A` contribute a rapid error to the quadratic
  coefficient.
* `MeasFamily.cubic_drop`: the frequencies above `A` contribute at most
  `C h^{-12} ‖1_{[A,∞)}(Q) W‖` to the cubic coefficient.
* `exists_cubic_rapid`: the cubic coefficient of a field of frequencies at most `A` is rapid at
  the scales `s ≤ h/2`, if `A` is below the threshold of the test.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **Keeping one part of the arguments.** If every mixed term of the expansion in two parts is at
most `B`, then the coefficient changes by at most `2^k B` if all arguments are replaced by the
part `o`. -/
theorem traceForm_sub_part_le {g : Metric S} {s : ℝ} (hs : 0 < s) {F : ℝ → ℂ} {R : ℝ}
    (hF : IsTestFnBelow R F) {k : ℕ} (hk : 1 ≤ k) {f : Fin 2 → S → ℂ} (hf : ∀ o, EssBdd g (f o))
    (o : Fin 2) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ α : Fin k → Fin 2, (∃ p, α p ≠ o) → ‖traceForm g s F k (fun j ↦ f (α j))‖ ≤ B) :
    ‖traceForm g s F k (fun _ z ↦ f 0 z + f 1 z) - traceForm g s F k (fun _ ↦ f o)‖ ≤
      2 ^ k * B := by
  classical
  have hexp : traceForm g s F k (fun _ z ↦ f 0 z + f 1 z) =
      ∑ α : Fin k → Fin 2, traceForm g s F k (fun j ↦ f (α j)) := by
    rw [← traceForm_sum hF g hs hk (fun _ o ↦ f o) (fun _ o ↦ hf o)]
    congr 1
    funext _ z
    simp only [Fin.sum_univ_two]
  have hc : (Finset.univ : Finset (Fin k → Fin 2)).card = 2 ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hexp, ← Finset.add_sum_erase _ _ (Finset.mem_univ fun _ ↦ o), add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ α ∈ Finset.univ.erase fun _ ↦ o, ‖traceForm g s F k (fun j ↦ f (α j))‖
      ≤ ∑ _α ∈ (Finset.univ : Finset (Fin k → Fin 2)).erase fun _ ↦ o, B := by
        refine Finset.sum_le_sum fun α hα ↦ hB α ?_
        by_contra hcon
        push Not at hcon
        exact (Finset.mem_erase.1 hα).1 (funext hcon)
    _ ≤ ∑ _α ∈ (Finset.univ : Finset (Fin k → Fin 2)), B :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ hB0
    _ = 2 ^ k * B := by rw [Finset.sum_const, hc, nsmul_eq_mul]; push_cast; ring

/-- An essentially bounded field minus a bounded function is bounded by the sum. -/
theorem essBdd_ofL2_of_ae {g : Metric S} {W : L2 g} {f : S → ℂ} (hf : EssBdd g f)
    (h : (fun x : WithMetric g ↦ ofL2 g W x.ofWithMetric) =ᵐ[vol g] fun x ↦ f x.ofWithMetric) :
    EssBdd g (ofL2 g W) := hf.ae_eq h.symm

/-- **Dropping the frequencies below `A` in the quadratic coefficient** (item 1 of
Corollary 30): the error is rapid. -/
theorem MeasFamily.quad_drop {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric S}
    {h s : ι → ℝ} {F : ι → ℝ → ℂ} {meas : ι → Metric S → ℂ} {A ε : ℝ}
    (hM : MeasFamily β h s F meas A ε) (hb : IsBackground σ β h)
    (hs : ∀ i, 0 < s i ∧ s i ≤ h i) (Cw : ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (W : L2 (β i)), ‖W‖ ≤ Cw → EssBdd (β i) (ofL2 (β i) W) →
      lpNorm (β i) ∞ (ofL2 (β i) W) ≤ Cw * (h i ^ 2)⁻¹ →
      EssBdd (β i) (ofL2 (β i)
        (filterOp (β i) (h i) ((Ici A).indicator fun _ ↦ 1) W)) ∧
      ‖traceForm (β i) (s i) (F i) 2 (fun _ ↦ ofL2 (β i) W) -
          traceForm (β i) (s i) (F i) 2 (fun _ ↦ ofL2 (β i)
            (filterOp (β i) (h i) ((Ici A).indicator fun _ ↦ 1) W))‖ ≤ C * h i ^ L := by
  obtain ⟨R, hR⟩ := hM.test
  obtain ⟨Cx, hCx⟩ := hM.exclude 0 (by norm_num) (L + 2)
  obtain ⟨nB, hB⟩ := lemma24_sup_le (X := S) hσ A
  obtain ⟨CB, hCB⟩ := hB β h (hb.mono le_top)
  set C₁ : ℝ := |Cw| + |CB| * |Cw| with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨2 ^ 2 * (|Cx| * C₁ * |Cw|), by positivity, fun i W hWn hWb hWinf ↦ ?_⟩
  obtain ⟨hh0, hh1⟩ := hb.1 i
  have hh2 : 0 ≤ (h i ^ 2)⁻¹ := by positivity
  have hh21 : (h i)⁻¹ ≤ (h i ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_of_le_one hh0.le hh1 two_ne_zero)
  have hCw : ‖W‖ ≤ |Cw| := hWn.trans (le_abs_self _)
  obtain ⟨vlo, hvlob, hvloinf, hvlo2, -, hae⟩ := exists_split_at (β i) hh0 (A := A) W
  have hvlosup : lpNorm (β i) ∞ vlo ≤ |CB| * |Cw| * (h i ^ 2)⁻¹ := by
    refine lpNorm_top_le hvloinf.aestronglyMeasurable (by positivity) fun x ↦ ?_
    calc ‖vlo x‖ ≤ CB * (h i)⁻¹ * lpNorm (β i) 2 vlo := hCB i vlo hvlob.1 x
      _ ≤ |CB| * (h i ^ 2)⁻¹ * |Cw| := by
          have := lpNorm_nonneg (β i) 2 vlo
          have := le_abs_self CB
          have := hvlo2.trans hCw
          gcongr
      _ = _ := by ring
  have hWinf' : lpNorm (β i) ∞ (ofL2 (β i) W) ≤ |Cw| * (h i ^ 2)⁻¹ :=
    hWinf.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hh2)
  have hdiff : EssBdd (β i) fun x ↦ ofL2 (β i) W x - vlo x := hWb.sub hvloinf
  refine ⟨essBdd_ofL2_of_ae hdiff hae, ?_⟩
  set f : Fin 2 → S → ℂ := ![vlo, fun x ↦ ofL2 (β i) W x - vlo x] with hf
  have hfb : ∀ o, EssBdd (β i) (f o) := fun o ↦ by
    fin_cases o
    · exact hvloinf
    · exact hdiff
  have hfsup : ∀ o, lpNorm (β i) ∞ (f o) ≤ C₁ * (h i ^ 2)⁻¹ := fun o ↦ by
    have p1 : 0 ≤ |Cw| * (h i ^ 2)⁻¹ := by positivity
    fin_cases o
    · refine hvlosup.trans ?_
      rw [hC₁]; linarith
    · refine (lpNorm_top_sub_le hWb hvloinf).trans ?_
      rw [hC₁]; linarith
  have key := traceForm_sub_part_le (hs i).1 (hR i) (k := 2) (by norm_num) hfb 1
    (B := |Cx| * C₁ * |Cw| * h i ^ L) (by positivity) fun α ⟨p, hp⟩ ↦ by
      have hp0 : α p = 0 := by
        rcases Fin.exists_fin_two.1 ⟨α p, rfl⟩ with h | h
        · exact h
        · exact absurd h hp
      obtain ⟨q, hq⟩ : ∃ q : Fin 2, q ≠ p := by
        fin_cases p
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
      obtain ⟨τ, h0, h1⟩ := exists_perm_zero_one (m := 0) hq
      have e : (fun j ↦ f (α j)) ∘ τ = Fin.cons (f (α q)) (Fin.cons vlo fun j : Fin 0 ↦ j.elim0) := by
        funext j
        refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ j.elim0) j) j
        · simp [h0]
        · change f (α (τ 1)) = vlo
          rw [h1, hp0]
          rfl
      rw [← traceForm_perm (β i) (s i) (F i) 2 (fun j ↦ f (α j)) τ, e]
      refine (hCx i (f (α q)) vlo (fun j ↦ j.elim0) (hfb _) hvlob fun j ↦ j.elim0).trans ?_
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      calc Cx * h i ^ (L + 2) * lpNorm (β i) ∞ (f (α q)) * lpNorm (β i) 2 vlo
          ≤ |Cx| * h i ^ (L + 2) * (C₁ * (h i ^ 2)⁻¹) * |Cw| := by
            have := lpNorm_nonneg (β i) 2 vlo
            have := lpNorm_nonneg (β i) ∞ (f (α q))
            have := le_abs_self Cx
            have := hfsup (α q)
            have := hvlo2.trans hCw
            gcongr
        _ = |Cx| * C₁ * |Cw| * h i ^ L := by rw [pow_add]; field_simp
  have e1 : traceForm (β i) (s i) (F i) 2 (fun _ ↦ ofL2 (β i) W) =
      traceForm (β i) (s i) (F i) 2 (fun _ z ↦ f 0 z + f 1 z) := by
    congr 1
    funext _ z
    simp [hf]
  have e2 : traceForm (β i) (s i) (F i) 2 (fun _ ↦ ofL2 (β i)
      (filterOp (β i) (h i) ((Ici A).indicator fun _ ↦ 1) W)) =
      traceForm (β i) (s i) (F i) 2 (fun _ ↦ f 1) := traceForm_congr_ae _ _ _ fun _ ↦ hae
  rw [e1, e2]
  exact key.trans (le_of_eq (by ring))

/-- The quadratic coefficient of a field of frequencies at most `A` is rapid (item 1 of
Corollary 30). -/
theorem MeasFamily.quad_rapid {σ : ℝ} {ι : Type} {β : ι → Metric S}
    {h s : ι → ℝ} {F : ι → ℝ → ℂ} {meas : ι → Metric S → ℂ} {A ε : ℝ}
    (hM : MeasFamily β h s F meas A ε) (hb : IsBackground σ β h) (Cw : ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (W : L2 (β i)), HasFreqIn (β i) (h i) (Icc 0 A) W → ‖W‖ ≤ Cw →
      EssBdd (β i) (ofL2 (β i) W) → lpNorm (β i) ∞ (ofL2 (β i) W) ≤ Cw * (h i ^ 2)⁻¹ →
      ‖traceForm (β i) (s i) (F i) 2 (fun _ ↦ ofL2 (β i) W)‖ ≤ C * h i ^ L := by
  obtain ⟨Cx, hCx⟩ := hM.exclude 0 (by norm_num) (L + 2)
  refine ⟨|Cx| * |Cw| * |Cw|, by positivity, fun i W hWf hWn hWb hWinf ↦ ?_⟩
  obtain ⟨hh0, hh1⟩ := hb.1 i
  obtain ⟨v, h1, h2, h3, -, h5⟩ := exists_isBandFn_of_hasFreqIn (β i) hh0 isCompact_Icc W hWf
  have e : traceForm (β i) (s i) (F i) 2 (fun _ ↦ ofL2 (β i) W) =
      traceForm (β i) (s i) (F i) (0 + 2)
        (Fin.cons (ofL2 (β i) W) (Fin.cons v fun j : Fin 0 ↦ j.elim0)) :=
    traceForm_congr_ae _ _ _ fun j ↦ by
      refine Fin.cases EventuallyEq.rfl (fun j ↦ Fin.cases ?_ (fun j ↦ j.elim0) j) j
      filter_upwards [ofL2_ae_eq (β i) W, h2] with x e1 e2
      rw [e1]
      exact e2.symm
  rw [e]
  refine (hCx i _ v (fun j ↦ j.elim0) hWb ⟨h1, W, hWf, h2⟩ fun j ↦ j.elim0).trans ?_
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [h5]
  calc Cx * h i ^ (L + 2) * lpNorm (β i) ∞ (ofL2 (β i) W) * ‖W‖
      ≤ |Cx| * h i ^ (L + 2) * (|Cw| * (h i ^ 2)⁻¹) * |Cw| := by
        have := lpNorm_nonneg (β i) ∞ (ofL2 (β i) W)
        have := le_abs_self Cx
        have := hWinf.trans (mul_le_mul_of_nonneg_right (le_abs_self Cw)
          (by positivity : 0 ≤ (h i ^ 2)⁻¹))
        have := hWn.trans (le_abs_self Cw)
        gcongr
    _ = _ := by rw [pow_add]; field_simp

/-- **Dropping the frequencies above `A` in the cubic coefficient** ((25)). -/
theorem MeasFamily.cubic_drop {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric S}
    {h s : ι → ℝ} {F : ι → ℝ → ℂ} {meas : ι → Metric S → ℂ} {A ε : ℝ}
    (hM : MeasFamily β h s F meas A ε) (hb : IsBackground σ β h)
    (hs : ∀ i, 0 < s i ∧ s i ≤ h i) (Cw : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (W : L2 (β i)), ‖W‖ ≤ Cw → EssBdd (β i) (ofL2 (β i) W) →
      lpNorm (β i) ∞ (ofL2 (β i) W) ≤ Cw * (h i ^ 2)⁻¹ →
      ‖traceForm (β i) (s i) (F i) 3 (fun _ ↦ ofL2 (β i) W) -
          traceForm (β i) (s i) (F i) 3 (fun _ ↦ ofL2 (β i)
            (filterOp (β i) (h i) ((Icc 0 A).indicator fun _ ↦ 1) W))‖ ≤
        C * (h i ^ 12)⁻¹ * ‖filterOp (β i) (h i) ((Ici A).indicator fun _ ↦ 1) W‖ := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hbs : IsBackground σ β s := hb.scale_le hσ0 hs
  obtain ⟨R, hR⟩ := hM.test
  obtain ⟨CF, hCF⟩ := hM.seminorm
  obtain ⟨C27, hC27⟩ := lemma27_trace_bound_test (X := S) hσ hbs R 1
  obtain ⟨nB, hB⟩ := lemma24_sup_le (X := S) hσ A
  obtain ⟨CB, hCB⟩ := hB β h (hb.mono le_top)
  set C₁ : ℝ := |Cw| + |CB| * |Cw| with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨2 ^ 3 * (|C27| * |CF| * |Cw| * C₁), by positivity, fun i W hWn hWb hWinf ↦ ?_⟩
  obtain ⟨hh0, hh1⟩ := hb.1 i
  have hh2 : 0 ≤ (h i ^ 2)⁻¹ := by positivity
  have hh21 : (h i)⁻¹ ≤ (h i ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_of_le_one hh0.le hh1 two_ne_zero)
  have hCw : ‖W‖ ≤ |Cw| := hWn.trans (le_abs_self _)
  have hI : ∀ I : Set ℝ, ∀ p, |I.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun I p ↦ by
    by_cases hp : p ∈ I <;> simp [hp]
  set lo := filterOp (β i) (h i) ((Icc 0 A).indicator fun _ ↦ 1) W with hlo
  set up := filterOp (β i) (h i) ((Ioi A).indicator fun _ ↦ 1) W with hup
  have hsplit : lo + up = W := by
    have h1 : filterOp (β i) (h i) (fun _ ↦ (1 : ℝ)) W = W := by
      apply (eigenbasis (β i)).basis.repr.injective
      ext k
      rw [repr_filterOp (β i) (h i) ⟨1, fun _ ↦ by simp⟩, one_mul]
    refine (filterOp_add_eq (β i) hh0.le ⟨1, hI _⟩ ⟨1, hI _⟩ ⟨1, fun _ ↦ by simp⟩
      (fun p hp ↦ ?_) W).trans h1
    by_cases hpA : p ≤ A
    · have n1 : p ∉ Ioi A := not_lt.2 hpA
      have n2 : p ∈ Icc 0 A := ⟨hp, hpA⟩
      rw [indicator_of_notMem n1, indicator_of_mem n2, add_zero]
    · push Not at hpA
      have n1 : p ∈ Ioi A := hpA
      have n2 : p ∉ Icc 0 A := fun h' ↦ absurd h'.2 (not_le.2 hpA)
      rw [indicator_of_mem n1, indicator_of_notMem n2, zero_add]
  have hupn : ‖up‖ ≤ ‖filterOp (β i) (h i) ((Ici A).indicator fun _ ↦ 1) W‖ := by
    refine norm_filterOp_le_norm_filterOp _ _ ⟨1, hI _⟩ ⟨1, hI _⟩ (fun p ↦ ?_) W
    by_cases hp : p ∈ Ioi A
    · have : p ∈ Ici A := le_of_lt hp
      rw [indicator_of_mem hp, indicator_of_mem this]
    · rw [indicator_of_notMem hp, abs_zero]; exact abs_nonneg _
  have hlof : HasFreqIn (β i) (h i) (Icc 0 A) lo :=
    filterOp_indicator_filterOp _ _ (by
      intro p hp
      by_contra hc; exact hp (indicator_of_notMem hc _)) (hI _) _
  obtain ⟨vlo, h1, h2, hvloinf, -, h5⟩ :=
    exists_isBandFn_of_hasFreqIn (β i) hh0 isCompact_Icc lo hlof
  have hlon : ‖lo‖ ≤ |Cw| :=
    (norm_filterOp_le_of_bound (β i) (h i) zero_le_one (hI _) W).trans (by linarith)
  have hupn' : ‖up‖ ≤ |Cw| :=
    (norm_filterOp_le_of_bound (β i) (h i) zero_le_one (hI _) W).trans (by linarith)
  have hvlosup : lpNorm (β i) ∞ vlo ≤ |CB| * |Cw| * (h i ^ 2)⁻¹ := by
    refine lpNorm_top_le hvloinf.aestronglyMeasurable (by positivity) fun x ↦ ?_
    calc ‖vlo x‖ ≤ CB * (h i)⁻¹ * lpNorm (β i) 2 vlo := hCB i vlo h1 x
      _ ≤ |CB| * (h i ^ 2)⁻¹ * |Cw| := by
          rw [h5]
          have := le_abs_self CB
          gcongr
      _ = _ := by ring
  have hWinf' : lpNorm (β i) ∞ (ofL2 (β i) W) ≤ |Cw| * (h i ^ 2)⁻¹ :=
    hWinf.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hh2)
  have hdiff : EssBdd (β i) fun x ↦ ofL2 (β i) W x - vlo x := hWb.sub hvloinf
  have haeup : (fun x : WithMetric (β i) ↦ ofL2 (β i) up x.ofWithMetric) =ᵐ[vol (β i)]
      fun x ↦ ofL2 (β i) W x.ofWithMetric - vlo x.ofWithMetric := by
    have hup' : up = W - lo := by rw [← hsplit]; abel
    filter_upwards [ofL2_ae_eq (β i) W, ofL2_ae_eq (β i) up, h2, Lp.coeFn_sub W lo]
      with x e1 e2 e3 e4
    rw [e1, e2, e3, hup', e4, Pi.sub_apply]
    push_cast
    ring
  have hdiff2 : lpNorm (β i) 2 (fun x ↦ ofL2 (β i) W x - vlo x) = ‖up‖ := by
    rw [← lpNorm_two_ofL2 (β i) up]
    exact (lpNorm_congr_ae haeup).symm
  set f : Fin 2 → S → ℂ := ![vlo, fun x ↦ ofL2 (β i) W x - vlo x] with hf
  have hfb : ∀ o, EssBdd (β i) (f o) := fun o ↦ by
    fin_cases o
    · exact hvloinf
    · exact hdiff
  have hfsup : ∀ o, lpNorm (β i) ∞ (f o) ≤ C₁ * (h i ^ 2)⁻¹ := fun o ↦ by
    have p1 : 0 ≤ |Cw| * (h i ^ 2)⁻¹ := by positivity
    fin_cases o
    · refine hvlosup.trans ?_
      rw [hC₁]; linarith
    · refine (lpNorm_top_sub_le hWb hvloinf).trans ?_
      rw [hC₁]; linarith
  have hf2 : ∀ o, lpNorm (β i) 2 (f o) ≤ |Cw| := fun o ↦ by
    fin_cases o
    · exact h5.le.trans hlon
    · exact hdiff2.le.trans hupn'
  set T := ‖filterOp (β i) (h i) ((Ici A).indicator fun _ ↦ 1) W‖
  have hT0 : 0 ≤ T := norm_nonneg _
  have hcF : cNorm 5 (F i) ≤ |CF| * (h i ^ 10)⁻¹ :=
    (hCF i 5 (by norm_num)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have key := traceForm_sub_part_le (hs i).1 (hR i) (k := 1 + 2) (by norm_num) hfb 0
    (B := |C27| * |CF| * |Cw| * C₁ * (h i ^ 12)⁻¹ * T) (by positivity) fun α ⟨p, hp⟩ ↦ by
      have hp1 : α p = 1 := by
        rcases Fin.exists_fin_two.1 ⟨α p, rfl⟩ with h | h
        · exact absurd h hp
        · exact h
      obtain ⟨q, hq⟩ : ∃ q : Fin (1 + 2), p ≠ q := by
        by_cases h : p = 0
        · exact ⟨1, by rw [h]; decide⟩
        · exact ⟨0, h⟩
      obtain ⟨τ, -, -, hle⟩ := norm_traceForm_perm_le
        (fun v hv ↦ hC27 (F i) (hR i) i v hv) (fun j ↦ hfb (α j)) hq
      refine hle.trans ?_
      have e : lpNorm (β i) 2 (f (α p)) = ‖up‖ := by rw [hp1]; exact hdiff2
      rw [e]
      simp only [Fin.prod_univ_one]
      calc C27 * cNorm (1 + 4) (F i) * ‖up‖ * lpNorm (β i) 2 (f (α q)) *
            lpNorm (β i) ∞ (f (α (τ (Fin.succ (Fin.succ 0)))))
          ≤ |C27| * (|CF| * (h i ^ 10)⁻¹) * T * |Cw| * (C₁ * (h i ^ 2)⁻¹) := by
            have := lpNorm_nonneg (β i) 2 (f (α q))
            have := lpNorm_nonneg (β i) ∞ (f (α (τ (Fin.succ (Fin.succ 0)))))
            have := le_abs_self C27
            have := cNorm_nonneg (1 + 4) (F i)
            have := hfsup (α (τ (Fin.succ (Fin.succ 0))))
            have := hf2 (α q)
            gcongr
        _ = |C27| * |CF| * |Cw| * C₁ * (h i ^ 12)⁻¹ * T := by
            rw [show (12 : ℕ) = 10 + 2 from rfl, pow_add, mul_inv]; ring
  have e1 : traceForm (β i) (s i) (F i) 3 (fun _ ↦ ofL2 (β i) W) =
      traceForm (β i) (s i) (F i) (1 + 2) (fun _ z ↦ f 0 z + f 1 z) := by
    congr 1
    funext _ z
    simp [hf]
  have e2 : traceForm (β i) (s i) (F i) 3 (fun _ ↦ ofL2 (β i) lo) =
      traceForm (β i) (s i) (F i) (1 + 2) (fun _ ↦ f 0) := traceForm_congr_ae _ _ _ fun _ ↦ by
    filter_upwards [ofL2_ae_eq (β i) lo, h2] with x e1 e2
    rw [e1, hf]
    exact e2.symm
  rw [e1, e2]
  exact key.trans (le_of_eq (by ring))

/-- **The cubic coefficients at the smaller scales** (item 3 of Corollary 30): at the scales
`s ≤ h/2`, the frequencies at most `A` become at most `A/2`, and `(A/2)²/3` is below `q_*²/4` for
`A < q_*`. -/
theorem exists_cubic_rapid {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {a₀ b₀ : ℝ} (ha₀ : 0 < a₀)
    {χ : ℝ → ℝ} (hχ : IsLocalTest a₀ b₀ χ) (hχ0 : χ ≠ 0) {A : ℝ} (hA0 : 0 < A)
    (hA : A < threshold χ) (L : ℕ) {ι : Type} {β : ι → Metric S} {h s : ι → ℝ}
    (hb : IsBackground σ β h) (hs : ∀ i, 0 < s i ∧ 2 * s i ≤ h i) (Cw : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (w : L2 (β i)), HasFreqIn (β i) (h i) (Icc 0 A) w → ‖w‖ ≤ Cw →
      ‖traceForm (β i) (s i) (primitiveF χ) 3 (fun _ ↦ ofL2 (β i) w)‖ ≤ C * h i ^ L := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hs' : ∀ i, 0 < s i ∧ s i ≤ h i := fun i ↦ ⟨(hs i).1, by linarith [(hs i).1, (hs i).2]⟩
  obtain ⟨n, H⟩ := cor30_three (X := S) hσ (A / 2) (δ := A ^ 2 / 6) (by positivity) a₀ b₀ ha₀ L
  obtain ⟨C, hC⟩ := H β s (hb.scale_le hσ0 hs')
  have hcn : 0 ≤ cNormR n χ := cNorm_nonneg _ _
  refine ⟨|C| * cNormR n χ * |Cw| ^ 3, by positivity, fun i w hw hwn ↦ ?_⟩
  obtain ⟨hh0, hh1⟩ := hb.1 i
  obtain ⟨v, h1, h2, h3, -, h5⟩ := exists_isBandFn_of_hasFreqIn (β i) hh0 isCompact_Icc w hw
  have hs0 := (hs i).1
  have hv : IsBandFn (β i) (s i) (Icc 0 (A / 2)) v := by
    refine (h1.scale_mul hs0.le (r := h i / s i) (by positivity)
      (div_mul_cancel₀ _ hs0.ne')).mono (Icc_subset_Icc le_rfl ?_)
    refine div_le_div_of_nonneg_left hA0.le two_pos ?_
    rw [le_div_iff₀ hs0]
    exact (hs i).2
  have key := hC i χ hχ hχ0 (by nlinarith) (fun _ ↦ v) fun _ ↦ hv
  have e : traceForm (β i) (s i) (primitiveF χ) 3 (fun _ ↦ ofL2 (β i) w) =
      localForm (β i) (s i) χ 3 (fun _ ↦ v) := traceForm_congr_ae _ _ _ fun _ ↦ by
    filter_upwards [ofL2_ae_eq (β i) w, h2] with x e1 e2
    rw [e1, e2]
  rw [e]
  refine key.trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h5]
  calc C * s i ^ L * cNormR n χ * ‖w‖ ^ 3 ≤ |C| * h i ^ L * cNormR n χ * |Cw| ^ 3 := by
        have := le_abs_self C
        have := (hs' i).2
        have := hwn.trans (le_abs_self Cw)
        gcongr
    _ = _ := by ring

/-- **The sum over the scales in the proof of Lemma 42**, as an inequality between real numbers.
Here `q ν` is the leading term at the scale `2^{-ν} h`, `c ν` the difference of the cubic
coefficients, `D` the cubic difference at the scale `h`, `E` the energy above `A`, `EB` the energy
above `B` and `ER` the energy above `2^{n+1} B`. -/
theorem lemma42_sum {M n : ℕ} (hM : 300 ≤ M) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hn : (2 : ℝ) ^ n ≤ 1 / h) {E EB ER D μ C₀ C₁ C₂ C₃ C₄ : ℝ} {q c : ℕ → ℝ} (hE : 0 ≤ E)
    (hμ : 0 < μ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hq : ∀ ν ≤ n, q ν / 2 ≤ -(h ^ M * c ν) + h ^ ((M : ℝ) / 8) * (E + h ^ M) +
      C₀ * (h / 2 ^ ν) ^ 2 * E + C₁ * h ^ (3 * M))
    (hc : ∀ ν ≤ n, 1 ≤ ν → -c ν ≤ C₂ * (h ^ 12)⁻¹ * √E + C₃ * h ^ M)
    (hc0 : -c 0 ≤ h⁻¹ * D + C₂ * (h ^ 12)⁻¹ * √E)
    (hsum : μ * (EB - ER) ≤ ∑ ν ∈ Finset.range (n + 1), q ν)
    (hER : ER ≤ C₄ * h ^ (2 * M))
    (hsmall : h * (C₂ ^ 2 + C₃ + 1 + C₁ + μ / 2 * |C₄|) ≤ 1) :
    μ / 2 * EB ≤ (2 * C₀ + 2) * h ^ 2 * E + h ^ M * h⁻¹ * D + h ^ M * h ^ 2 := by
  set τ := h ^ M with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := pow_le_one₀ hh.le hh1
  have hpow : ∀ {a b : ℕ}, a ≤ b → h ^ b ≤ h ^ a := fun hab ↦ pow_le_pow_of_le_one hh.le hh1 hab
  have hM8 : h ^ ((M : ℝ) / 8) ≤ h ^ 4 := by
    rw [← Real.rpow_natCast h 4]
    refine Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_
    have : (300 : ℝ) ≤ M := by exact_mod_cast hM
    push_cast
    linarith
  have hsq : √E ^ 2 = E := Real.sq_sqrt hE
  have hr0 : 0 ≤ √E := Real.sqrt_nonneg _
  set e := C₂ * (h ^ 12)⁻¹ * √E with he
  have he0 : 0 ≤ e := by positivity
  set ε := τ * e + τ * (C₃ * τ) + h ^ 4 * (E + τ) + C₁ * h ^ (3 * M) with hε
  have hε0 : 0 ≤ ε := by positivity
  -- each scale
  have hν : ∀ ν ∈ Finset.range (n + 1), q ν / 2 ≤
      C₀ * h ^ 2 * E * (1 / 4) ^ ν + (if ν = 0 then τ * h⁻¹ * D else 0) + ε := fun ν hν ↦ by
    have hνn : ν ≤ n := by have := Finset.mem_range.1 hν; omega
    have h1 := hq ν hνn
    have h2 : C₀ * (h / 2 ^ ν) ^ 2 * E = C₀ * h ^ 2 * E * (1 / 4) ^ ν := by
      have : ((2 : ℝ) ^ ν) ^ 2 = 4 ^ ν := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, this, one_div, inv_pow]
      ring
    have h3 : h ^ ((M : ℝ) / 8) * (E + τ) ≤ h ^ 4 * (E + τ) :=
      mul_le_mul_of_nonneg_right hM8 (by positivity)
    rw [h2] at h1
    by_cases h0 : ν = 0
    · subst h0
      have h4 := mul_le_mul_of_nonneg_left hc0 hτ0.le
      have h5 : 0 ≤ τ * (C₃ * τ) := by positivity
      rw [ite_eq_left rfl, hε]
      have h6 : τ * h⁻¹ * D = τ * (h⁻¹ * D) := by ring
      rw [h6]
      linarith
    · have h4 := mul_le_mul_of_nonneg_left (hc ν hνn (by omega)) hτ0.le
      rw [ite_eq_right h0, hε]
      linarith
  have hS := Finset.sum_le_sum hν
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Finset.sum_ite_eq' , ite_eq_left (by simp),
    ← Finset.sum_div] at hS
  have hgeo : ∑ ν ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ ν ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ (1 / 4) ^ (n + 1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  have hgeo' : C₀ * h ^ 2 * E * ∑ ν ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ ν ≤
      C₀ * h ^ 2 * E * 2 := mul_le_mul_of_nonneg_left hgeo (by positivity)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≤ h⁻¹ := by
    have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast h1
    rw [one_div] at hn
    exact h2.trans hn
  have hεn : ((n + 1 : ℕ) : ℝ) * ε ≤ h⁻¹ * ε := mul_le_mul_of_nonneg_right hn1 hε0
  -- the errors
  have p1 : h⁻¹ * (τ * e) ≤ h ^ 2 * E + C₂ ^ 2 * (τ * h ^ 3) := by
    have a1 : 2 * ((h * √E) * (h⁻¹ * h⁻¹ * (τ * (C₂ * (h ^ 12)⁻¹)))) ≤
        (h * √E) ^ 2 + (h⁻¹ * h⁻¹ * (τ * (C₂ * (h ^ 12)⁻¹))) ^ 2 := by
      have := two_mul_le_add_sq (h * √E) (h⁻¹ * h⁻¹ * (τ * (C₂ * (h ^ 12)⁻¹)))
      linarith
    have a2 : (h * √E) * (h⁻¹ * h⁻¹ * (τ * (C₂ * (h ^ 12)⁻¹))) = h⁻¹ * (τ * e) := by
      rw [he]; field_simp
    have a3 : (h * √E) ^ 2 = h ^ 2 * E := by rw [mul_pow, hsq]
    have a4 : (h⁻¹ * h⁻¹ * (τ * (C₂ * (h ^ 12)⁻¹))) ^ 2 = C₂ ^ 2 * (τ * (τ * (h ^ 28)⁻¹)) := by
      field_simp
    have a5 : τ * (h ^ 28)⁻¹ ≤ h ^ 3 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add]
      exact hpow (by omega)
    have a6 : C₂ ^ 2 * (τ * (τ * (h ^ 28)⁻¹)) ≤ C₂ ^ 2 * (τ * h ^ 3) := by gcongr
    have a7 : 0 ≤ h⁻¹ * (τ * e) := by positivity
    rw [a2, a3, a4] at a1
    linarith
  have p2 : h⁻¹ * (τ * (C₃ * τ)) ≤ C₃ * (τ * h ^ 3) := by
    have a1 : h⁻¹ * τ ≤ h ^ 3 := by
      rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hh, ← pow_succ]
      exact hpow (by omega)
    calc h⁻¹ * (τ * (C₃ * τ)) = C₃ * (τ * (h⁻¹ * τ)) := by ring
      _ ≤ _ := by gcongr
  have p3 : h⁻¹ * (h ^ 4 * (E + τ)) ≤ h ^ 2 * E + τ * h ^ 3 := by
    have a1 : h⁻¹ * (h ^ 4 * (E + τ)) = h ^ 3 * E + τ * h ^ 3 := by field_simp
    have a2 : h ^ 3 * E ≤ h ^ 2 * E := mul_le_mul_of_nonneg_right (hpow (by norm_num)) hE
    linarith
  have p4 : h⁻¹ * (C₁ * h ^ (3 * M)) ≤ C₁ * (τ * h ^ 3) := by
    have a1 : h⁻¹ * h ^ (3 * M) ≤ τ * h ^ 3 := by
      rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hh, hτ, ← pow_add, ← pow_succ]
      exact hpow (by omega)
    calc h⁻¹ * (C₁ * h ^ (3 * M)) = C₁ * (h⁻¹ * h ^ (3 * M)) := by ring
      _ ≤ _ := by gcongr
  have p5 : μ / 2 * ER ≤ μ / 2 * |C₄| * (τ * h ^ 3) := by
    have a1 : h ^ (2 * M) ≤ τ * h ^ 3 := by
      rw [hτ, ← pow_add]
      exact hpow (by omega)
    have a2 : ER ≤ |C₄| * (τ * h ^ 3) := hER.trans (mul_le_mul (le_abs_self _) a1
      (by positivity) (abs_nonneg _))
    calc μ / 2 * ER ≤ μ / 2 * (|C₄| * (τ * h ^ 3)) := by gcongr
      _ = _ := by ring
  have p6 : h⁻¹ * ε = h⁻¹ * (τ * e) + h⁻¹ * (τ * (C₃ * τ)) + h⁻¹ * (h ^ 4 * (E + τ)) +
      h⁻¹ * (C₁ * h ^ (3 * M)) := by rw [hε]; ring
  have p7 : C₂ ^ 2 * (τ * h ^ 3) + C₃ * (τ * h ^ 3) + τ * h ^ 3 + C₁ * (τ * h ^ 3) +
      μ / 2 * |C₄| * (τ * h ^ 3) ≤ τ * h ^ 2 := by
    calc _ = h * (C₂ ^ 2 + C₃ + 1 + C₁ + μ / 2 * |C₄|) * (τ * h ^ 2) := by ring
      _ ≤ 1 * (τ * h ^ 2) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := one_mul _
  have p8 : μ / 2 * EB - μ / 2 * ER ≤ (∑ ν ∈ Finset.range (n + 1), q ν) / 2 := by
    linarith
  have p9 : (2 * C₀ + 2) * h ^ 2 * E = C₀ * h ^ 2 * E * 2 + 2 * (h ^ 2 * E) := by ring
  rw [p9]
  linarith

end HearSurface
