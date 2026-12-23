module

public import Solution.HearSurface.Comparison9.Taylor

/-!
# The measurement families of Lemma 41

`exists_measFamily_local`: the local tests form a family of measurements, by Lemmas 26 and 28 and
Corollary 30. `measFamily_wave`: the wave tests form a family of measurements, by Lemma 26 and
item 1 of Proposition 35.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

theorem inv_pow_le_inv_pow {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    (h ^ m)⁻¹ ≤ (h ^ n)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_of_le_one hh.le hh1 hmn)

/-- The sum of the first eight terms splits off the term of degree one. -/
theorem sum_Ico_one_eight (f : ℕ → ℂ) :
    ∑ k ∈ Finset.Ico 1 8, f k = f 1 + ∑ k ∈ Finset.Ico 2 8, f k := by
  rw [Finset.sum_eq_sum_Ico_succ_bot (by norm_num)]

/-- **The local tests form a family of measurements** (Lemmas 26 and 28 and item 1 of
Corollary 30). The bound `ε` of the small frequencies depends only on the margin `δ`. -/
theorem exists_measFamily_local {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (a₀ b₀ : ℝ), 0 < a₀ → ∀ {ι : Type} {β : ι → Metric S} {h s : ι → ℝ}
      {χ : ι → ℝ → ℝ} {A : ℝ}, IsBackground σ β h → (∀ i, 0 < s i ∧ s i ≤ h i) →
      (∀ i, IsLocalTest a₀ b₀ (χ i)) → (∀ i, χ i ≠ 0) → 0 < A →
      (∀ i, A + δ ≤ threshold (χ i)) →
      (∀ k : ℕ, ∃ C : ℝ, ∀ i, cNormR k (χ i) ≤ C * (h i ^ 3)⁻¹) →
      MeasFamily β h s (fun i ↦ primitiveF (χ i)) (fun i η ↦ localL (s i) (χ i) η) A ε := by
  have h30 := fun m : ℕ ↦ cor30_one (X := S) hσ m hδ
  choose ε hε H30 using h30
  have hne : (Finset.range 6).Nonempty := ⟨0, by simp⟩
  refine ⟨(Finset.range 6).inf' hne ε, (Finset.lt_inf'_iff _).2 fun m _ ↦ hε m,
    fun a₀ b₀ ha₀ {ι} {β} {h} {s} {χ} {A} hb hs hχ hχ0 hA hthr hsem ↦ ?_⟩
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hbs : IsBackground σ β s := hb.scale_le hσ0 hs
  obtain ⟨Var, hVar⟩ := hb.exists_area_le
  have hsL : ∀ i, ∀ L : ℕ, s i ^ (L + 3) * (h i ^ 3)⁻¹ ≤ h i ^ L := fun i L ↦ by
    have hh := (hb.1 i).1
    calc s i ^ (L + 3) * (h i ^ 3)⁻¹ ≤ h i ^ (L + 3) * (h i ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hs i).1.le (hs i).2 _) (by positivity)
      _ = h i ^ L := by rw [pow_add]; field_simp
  have hsem' : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, cNormR k (χ i) ≤ C * (h i ^ 3)⁻¹ := fun k ↦ by
    obtain ⟨C, hC⟩ := hsem k
    exact ⟨|C|, abs_nonneg _, fun i ↦ (hC i).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by have := (hb.1 i).1; positivity))⟩
  have hF : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, cNorm k (primitiveF (χ i)) ≤ C * (h i ^ 10)⁻¹ :=
      fun k ↦ by
    obtain ⟨C, hC0, hC⟩ := hsem' k
    refine ⟨(|b₀| + 1) * C, by positivity, fun i ↦ (cNorm_primitiveF_le (hχ i) k).trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hC i).trans (mul_le_mul_of_nonneg_left ?_ hC0))
      (by positivity)
    exact inv_pow_le_inv_pow (hb.1 i).1 (hb.1 i).2 (by norm_num)
  refine ⟨⟨b₀, fun i ↦ isTestFn_primitiveF (hχ i)⟩, ?_, fun L ↦ ?_, fun m hm L ↦ ?_⟩
  · choose C hC0 hC using hF
    refine ⟨∑ k ∈ Finset.range 10, C k, fun i k hk ↦ (hC k i).trans ?_⟩
    have := (hb.1 i).1
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ ↦ hC0 k)
      (Finset.mem_range.2 (by omega))) (by positivity)
  · obtain ⟨n1, h1⟩ := lemma28_value (X := S) hσ a₀ b₀ ha₀ (L + 3)
    obtain ⟨n2, h2⟩ := lemma28_first (X := S) hσ a₀ b₀ ha₀ (L + 3)
    obtain ⟨C1, hC1⟩ := h1 β s hbs
    obtain ⟨C2, hC2⟩ := h2 β s hbs
    obtain ⟨C3, hC3⟩ := lemma26_remainder_test hbs.order_zero b₀ (k := 8) (by norm_num)
    obtain ⟨D1, hD10, hD1⟩ := hsem' n1
    obtain ⟨D2, hD20, hD2⟩ := hsem' n2
    obtain ⟨D3, hD30, hD3⟩ := hF 10
    refine ⟨|C1| * D1 + |C2| * D2 * |Var| + |C3| * D3, fun i v hv hv1 ↦ ?_⟩
    have hh := (hb.1 i).1
    have hs0 := (hs i).1
    have hpos : ∀ x, 0 < 1 + v x := fun x ↦ by have := (abs_le.1 (hv1 x)).1; linarith
    have hrem := lemma28_remainder (hχ i) (β i) hs0 hv hpos (k := 8) (by norm_num)
    have e1 : ‖localL (s i) (χ i) (β i)‖ ≤ |C1| * D1 * h i ^ L := by
      refine (hC1 i (χ i) (hχ i)).trans ?_
      calc C1 * s i ^ (L + 3) * cNormR n1 (χ i)
          ≤ |C1| * s i ^ (L + 3) * (D1 * (h i ^ 3)⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (hD1 i)
              (cNorm_nonneg _ _) (by positivity)
        _ = |C1| * D1 * (s i ^ (L + 3) * (h i ^ 3)⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsL i L) (by positivity)
    have hvb : EssBdd (β i) fun x ↦ (v x : ℂ) := memLp_top_of_continuous (β i)
      (Complex.continuous_ofReal.comp hv.continuous)
    have hv1' : lpNorm (β i) 1 (fun x ↦ (v x : ℂ)) ≤ |Var| := by
      refine (lpNorm_one_le_of_bound (β i) zero_le_one hvb.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)).trans ?_
      · rw [Complex.norm_real]; exact (hv1 _).trans (by norm_num)
      · rw [mul_one]; exact (hVar i).trans (le_abs_self _)
    have e2 : ‖localCoeff (s i) (χ i) (β i) 1 v‖ ≤ |C2| * D2 * |Var| * h i ^ L := by
      refine (hC2 i (χ i) (hχ i) v hv).trans ?_
      calc C2 * s i ^ (L + 3) * cNormR n2 (χ i) * lpNorm (β i) 1 (fun x ↦ (v x : ℂ))
          ≤ |C2| * s i ^ (L + 3) * (D2 * (h i ^ 3)⁻¹) * |Var| :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
              (hD2 i) (cNorm_nonneg _ _) (by positivity)) hv1' (lpNorm_nonneg _ _ _)
              (by positivity)
        _ = |C2| * D2 * |Var| * (s i ^ (L + 3) * (h i ^ 3)⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsL i L) (by positivity)
    have e3 := hC3 _ (isTestFn_primitiveF (hχ i)) i v hv hv1
    rw [← hrem, sum_Ico_one_eight] at e3
    have e4 : ∑ k ∈ Finset.Ico 2 8, localCoeff (s i) (χ i) (β i) k v =
        ∑ k ∈ Finset.Ico 2 8, traceForm (β i) (s i) (primitiveF (χ i)) k
          (fun _ x ↦ (v x : ℂ)) := Finset.sum_congr rfl fun k hk ↦ by
      have hk2 := (Finset.mem_Ico.1 hk).1
      rw [lemma28_coeff (hχ i) (β i) hs0 hv hk2, lemma26_taylor_traceForm
        (Or.inl ⟨b₀, isTestFn_primitiveF (hχ i)⟩) (β i) hs0 hv (by omega)]
    rw [e4] at e3
    have hsup0 : 0 ≤ supNorm v ^ 8 := pow_nonneg (supNorm_nonneg v) 8
    have e5 : C3 * cNorm (8 + 2) (primitiveF (χ i)) * supNorm v ^ 8 ≤
        |C3| * D3 * ((h i ^ 10)⁻¹ * supNorm v ^ 8) := by
      calc _ ≤ |C3| * (D3 * (h i ^ 10)⁻¹) * supNorm v ^ 8 :=
            mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) (hD3 i) (cNorm_nonneg _ _)
              (abs_nonneg _)) hsup0
        _ = _ := by ring
    set Tl := ∑ k ∈ Finset.Ico 2 8, traceForm (β i) (s i) (primitiveF (χ i)) k
          (fun _ x ↦ (v x : ℂ))
    have e6 : localL (s i) (χ i) (conformal (β i) fun x ↦ 1 + v x) - Tl =
        (localL (s i) (χ i) (conformal (β i) fun x ↦ 1 + v x) - localL (s i) (χ i) (β i) -
          (localCoeff (s i) (χ i) (β i) 1 v + Tl)) + localL (s i) (χ i) (β i) +
          localCoeff (s i) (χ i) (β i) 1 v := by ring
    change ‖localL (s i) (χ i) (conformal (β i) fun x ↦ 1 + v x) - Tl‖ ≤ _
    rw [e6]
    refine (norm_add₃_le).trans ?_
    have p1 : 0 ≤ h i ^ L := by positivity
    have p2 : 0 ≤ (h i ^ 10)⁻¹ * supNorm v ^ 8 := by positivity
    have q1 : 0 ≤ (|C1| * D1 + |C2| * D2 * |Var|) * ((h i ^ 10)⁻¹ * supNorm v ^ 8) := by
      positivity
    have q2 : 0 ≤ |C3| * D3 * h i ^ L := by positivity
    calc _ ≤ |C3| * D3 * ((h i ^ 10)⁻¹ * supNorm v ^ 8) + |C1| * D1 * h i ^ L +
          |C2| * D2 * |Var| * h i ^ L := add_le_add_three (e3.trans e5) e1 e2
      _ ≤ _ := by linarith
  · obtain ⟨nb, Hb⟩ := H30 m a₀ b₀ ha₀ (L + 3)
    obtain ⟨C, hC⟩ := Hb β s hbs A
    obtain ⟨D, hD0, hD⟩ := hsem' nb
    refine ⟨|C| * D * |Var|, fun i w v₁ v hw hv₁ hv ↦ ?_⟩
    have hh := (hb.1 i).1
    have hs0 := (hs i).1
    have hsh := (hs i).2
    have hεm : (Finset.range 6).inf' hne ε ≤ ε m :=
      Finset.inf'_le _ (Finset.mem_range.2 (by omega))
    have key := hC i (χ i) (hχ i) (hχ0 i) A hA le_rfl (hthr i) w hw v₁
      (hv₁.1.scale_le hs0.le hsh) v fun j ↦ ((hv j).mono hεm).1.scale_le hs0.le hsh
    have hw1 : lpNorm (β i) 1 w ≤ |Var| * lpNorm (β i) ∞ w := by
      refine (lpNorm_one_le_of_bound (β i) (lpNorm_nonneg _ _ _) hw.aestronglyMeasurable
        (ae_norm_le_lpNorm_top hw)).trans ?_
      exact mul_le_mul_of_nonneg_right ((hVar i).trans (le_abs_self _)) (lpNorm_nonneg _ _ _)
    have p1 := lpNorm_nonneg (β i) ∞ w
    have p2 := lpNorm_nonneg (β i) 2 v₁
    have p3 : 0 ≤ ∏ j, lpNorm (β i) 2 (v j) := Finset.prod_nonneg fun _ _ ↦ lpNorm_nonneg _ _ _
    have p4 := lpNorm_nonneg (β i) 1 w
    have p5 : 0 ≤ cNormR nb (χ i) := cNorm_nonneg _ _
    refine key.trans ?_
    calc C * s i ^ (L + 3) * cNormR nb (χ i) * lpNorm (β i) 1 w * lpNorm (β i) 2 v₁ *
          ∏ j, lpNorm (β i) 2 (v j)
        ≤ |C| * s i ^ (L + 3) * (D * (h i ^ 3)⁻¹) * (|Var| * lpNorm (β i) ∞ w) *
          lpNorm (β i) 2 v₁ * ∏ j, lpNorm (β i) 2 (v j) := by
          have := le_abs_self C
          have := hD i
          gcongr
      _ = |C| * D * |Var| * (s i ^ (L + 3) * (h i ^ 3)⁻¹) * lpNorm (β i) ∞ w *
          lpNorm (β i) 2 v₁ * ∏ j, lpNorm (β i) 2 (v j) := by ring
      _ ≤ _ := by
          have := hsL i L
          gcongr

/-- **The wave tests form a family of measurements** (Lemma 26 and item 1 of
Proposition 35). -/
theorem measFamily_wave {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {t : WaveTest} {𝒰 : Set (Metric S)}
    {ε : ℝ} {B : Metric S → WaveAmplitude S} (hW : IsWaveMeasurement t 𝒰 ε B) {ι : Type}
    {β : ι → Metric S} {h : ι → ℝ} (h𝒰 : ∀ i, β i ∈ 𝒰) (hb : IsBackground σ β h) :
    MeasFamily β h h (fun i ↦ waveFn t (h i)) (fun i η ↦ waveMeas t (h i) η) 1.07 ε := by
  have hF : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, k ≤ 10 →
      cNorm k (waveFn t (h i)) ≤ C * (h i ^ 10)⁻¹ := fun k ↦ by
    obtain ⟨C, hC⟩ := cNorm_waveFn_le t k
    refine ⟨|C|, abs_nonneg _, fun i hk ↦ (hC (h i) (hb.1 i)).trans ?_⟩
    have hh := (hb.1 i).1
    have e : h i ^ ((1 / 2 : ℝ) - k) ≤ (h i ^ 10)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hh.le]
      refine Real.rpow_le_rpow_of_exponent_ge hh (hb.1 i).2 ?_
      have : (k : ℝ) ≤ 10 := by exact_mod_cast hk
      push_cast
      linarith
    exact mul_le_mul (le_abs_self _) e (Real.rpow_nonneg hh.le _) (abs_nonneg _)
  refine ⟨⟨_, fun i ↦ waveFn_isTest t (h i)⟩, ?_, fun L ↦ ?_, fun m hm L ↦ ?_⟩
  · choose C hC0 hC using hF
    refine ⟨∑ k ∈ Finset.range 10, C k, fun i k hk ↦ (hC k i (by omega)).trans ?_⟩
    have := (hb.1 i).1
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ ↦ hC0 k)
      (Finset.mem_range.2 (by omega))) (by positivity)
  · obtain ⟨C1, hC1⟩ := hW.trace σ hσ β h h𝒰 hb L
    obtain ⟨C2, hC2⟩ := hW.exclusion σ hσ β h h𝒰 hb 0 (by norm_num) L
    obtain ⟨C3, hC3⟩ := lemma26_remainder_test hb.order_zero (waveRplus ^ 2) (k := 8)
      (by norm_num)
    obtain ⟨D3, hD30, hD3⟩ := hF 10
    refine ⟨|C1| + |C2| + |C3| * D3, fun i v hv hv1 ↦ ?_⟩
    have hh := (hb.1 i).1
    have p1 : 0 ≤ h i ^ L := by positivity
    have e1 : ‖waveMeas t (h i) (β i)‖ ≤ |C1| * h i ^ L := by
      have := hC1 i
      rw [abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) p1)
    have hvb : EssBdd (β i) fun x ↦ (v x : ℂ) := memLp_top_of_continuous (β i)
      (Complex.continuous_ofReal.comp hv.continuous)
    have hv1' : lpNorm (β i) ∞ (fun x ↦ (v x : ℂ)) ≤ 1 :=
      lpNorm_top_le hvb.aestronglyMeasurable zero_le_one fun x ↦ by
        rw [Complex.norm_real]; exact (hv1 _).trans (by norm_num)
    have e2 : ‖traceForm (β i) (h i) (waveFn t (h i)) 1 (fun _ x ↦ (v x : ℂ))‖ ≤
        |C2| * h i ^ L := by
      have := hC2 i (fun x ↦ (v x : ℂ)) (fun j ↦ j.elim0) hvb (fun j ↦ j.elim0)
        (fun j ↦ j.elim0)
      have ec : (Fin.cons (fun x ↦ (v x : ℂ)) fun j : Fin 0 ↦ ofL2 (β i) (j.elim0) :
          Fin (0 + 1) → S → ℂ) = fun _ x ↦ (v x : ℂ) := by
        funext j
        have : j = 0 := Fin.ext (by have := j.2; omega)
        subst this
        rfl
      rw [ec] at this
      refine this.trans ?_
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      calc C2 * h i ^ L * lpNorm (β i) ∞ (fun x ↦ (v x : ℂ)) ≤ |C2| * h i ^ L * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) p1) hv1'
              (lpNorm_nonneg _ _ _) (by positivity)
        _ = _ := mul_one _
    have e3 := hC3 _ (waveFn_isTest t (h i)) i v hv hv1
    have e4 : ∑ k ∈ Finset.Ico 1 8, taylorCoeff (h i) (waveFn t (h i)) (β i) k v =
        ∑ k ∈ Finset.Ico 1 8, traceForm (β i) (h i) (waveFn t (h i)) k
          (fun _ x ↦ (v x : ℂ)) := Finset.sum_congr rfl fun k hk ↦
      lemma26_taylor_traceForm (Or.inl ⟨_, waveFn_isTest t (h i)⟩) (β i) hh hv
        (Finset.mem_Ico.1 hk).1
    rw [e4, sum_Ico_one_eight] at e3
    have hsup0 : 0 ≤ supNorm v ^ 8 := pow_nonneg (supNorm_nonneg v) 8
    have e5 : C3 * cNorm (8 + 2) (waveFn t (h i)) * supNorm v ^ 8 ≤
        |C3| * D3 * ((h i ^ 10)⁻¹ * supNorm v ^ 8) := by
      calc _ ≤ |C3| * (D3 * (h i ^ 10)⁻¹) * supNorm v ^ 8 :=
            mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) (hD3 i le_rfl)
              (cNorm_nonneg _ _) (abs_nonneg _)) hsup0
        _ = _ := by ring
    set Tl := ∑ k ∈ Finset.Ico 2 8, traceForm (β i) (h i) (waveFn t (h i)) k
          (fun _ x ↦ (v x : ℂ))
    set T1 := traceForm (β i) (h i) (waveFn t (h i)) 1 (fun _ x ↦ (v x : ℂ))
    have e6 : waveMeas t (h i) (conformal (β i) fun x ↦ 1 + v x) - Tl =
        (waveMeas t (h i) (conformal (β i) fun x ↦ 1 + v x) - waveMeas t (h i) (β i) -
          (T1 + Tl)) + waveMeas t (h i) (β i) + T1 := by ring
    change ‖waveMeas t (h i) (conformal (β i) fun x ↦ 1 + v x) - Tl‖ ≤ _
    rw [e6]
    refine (norm_add₃_le).trans ?_
    have p2 : 0 ≤ (h i ^ 10)⁻¹ * supNorm v ^ 8 := by positivity
    have q1 : 0 ≤ (|C1| + |C2|) * ((h i ^ 10)⁻¹ * supNorm v ^ 8) := by positivity
    have q2 : 0 ≤ |C3| * D3 * h i ^ L := by positivity
    calc _ ≤ |C3| * D3 * ((h i ^ 10)⁻¹ * supNorm v ^ 8) + |C1| * h i ^ L + |C2| * h i ^ L :=
          add_le_add_three (e3.trans e5) e1 e2
      _ ≤ _ := by linarith
  · obtain ⟨C, hC⟩ := hW.exclusion σ hσ β h h𝒰 hb (m + 1) (by omega) L
    refine ⟨C, fun i w v₁ v hw hv₁ hv ↦ ?_⟩
    obtain ⟨-, w₁, hw₁, hae₁⟩ := hv₁
    choose w' hw' hae' using fun j ↦ (hv j).2
    have key := hC i w (Fin.cons w₁ w') hw
      (fun j hj ↦ by
        have : j = 0 := Fin.ext hj
        subst this
        exact hw₁)
      (fun j hj ↦ by
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 fun h : j = 0 ↦ hj (by rw [h]; rfl)
        exact hw' j')
    have hae : ∀ {v : S → ℂ} {w : L2 (β i)},
        ((fun x : WithMetric (β i) ↦ v x.ofWithMetric) =ᵐ[vol (β i)]
          fun x ↦ ((w x : ℝ) : ℂ)) →
        (fun x : WithMetric (β i) ↦ v x.ofWithMetric) =ᵐ[vol (β i)]
          fun x ↦ ofL2 (β i) w x.ofWithMetric := fun {v w} h ↦ by
      filter_upwards [h, ofL2_ae_eq (β i) w] with x h1 h2
      rw [h1, h2]
    have hn : ∀ {v : S → ℂ} {w : L2 (β i)},
        ((fun x : WithMetric (β i) ↦ v x.ofWithMetric) =ᵐ[vol (β i)]
          fun x ↦ ((w x : ℝ) : ℂ)) → lpNorm (β i) 2 v = ‖w‖ := fun h ↦ by
      rw [lpNorm_congr_ae (hae h), lpNorm_two_ofL2]
    have e : traceForm (β i) (h i) (waveFn t (h i)) (m + 2) (Fin.cons w (Fin.cons v₁ v)) =
        traceForm (β i) (h i) (waveFn t (h i)) (m + 1 + 1)
          (Fin.cons w fun j ↦ ofL2 (β i) ((Fin.cons w₁ w' : Fin (m + 1) → L2 (β i)) j)) :=
      traceForm_congr_ae _ _ _ fun j ↦ by
        refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j
        · exact EventuallyEq.rfl
        · exact hae hae₁
        · exact hae (hae' j)
    rw [e]
    refine key.trans (le_of_eq ?_)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hn hae₁, Finset.prod_congr rfl fun j _ ↦ hn (hae' j)]
    ring

end HearSurface
