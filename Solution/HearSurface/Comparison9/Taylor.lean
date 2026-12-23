module

public import Solution.HearSurface.Comparison9.Basics

/-!
# The Taylor expansion of a measurement on one surface (Lemma 41)

`MeasFamily β h s F meas A ε` collects what the proof of Lemma 41 uses of a measurement `meas`
with test functions `F` at the scales `s ≤ h` and the backgrounds `β`: the seminorms of the
tests, the expansion through degree seven and the frequency exclusions. The local tests
(`measFamily_local`) and the wave tests (`measFamily_wave`) give such families.

`MeasFamily.expansion` is the expansion on one surface: for `γ = (1 + u_< + τW) β`,
`meas γ = τ² (𝒯^{[2]}(W) + τ 𝒯^{[3]}(W))` up to the errors of the proof of Lemma 41.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A band function of frequencies at most `A` that represents a real element of `L²`. -/
def IsRealBand (g : Metric S) (h A : ℝ) (v : S → ℂ) : Prop :=
  IsBandFn g h (Icc 0 A) v ∧ ∃ w : L2 g, HasFreqIn g h (Icc 0 A) w ∧
    (fun x : WithMetric g ↦ v x.ofWithMetric) =ᵐ[vol g] fun x ↦ ((w x : ℝ) : ℂ)

theorem IsRealBand.mono {g : Metric S} {h A A' : ℝ} {v : S → ℂ} (hv : IsRealBand g h A v)
    (hA : A ≤ A') : IsRealBand g h A' v := by
  obtain ⟨h1, w, h2, h3⟩ := hv
  exact ⟨h1.mono (Icc_subset_Icc le_rfl hA), w,
    hasFreqIn_of_subset h2 (Icc_subset_Icc le_rfl hA), h3⟩

theorem IsRealBand.const_mul {g : Metric S} {h A : ℝ} {v : S → ℂ} (hv : IsRealBand g h A v)
    (c : ℝ) : IsRealBand g h A fun x ↦ (c : ℂ) * v x := by
  obtain ⟨h1, w, h2, h3⟩ := hv
  refine ⟨h1.const_mul _, c • w, ?_, ?_⟩
  · unfold HasFreqIn at h2 ⊢
    rw [map_smul, h2]
  · filter_upwards [h3, Lp.coeFn_smul c w] with x e1 e2
    rw [e1, e2, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl

/-- **A family of measurements** as in §9.2: at the background `β i` and the original scale `h i`
the measurement `meas i` has the test function `F i` at the scale `s i`. Frequencies refer to the
scale `h i`; `A` is the cutoff frequency and `ε` the bound of the exclusions. -/
structure MeasFamily {ι : Type} (β : ι → Metric S) (h s : ι → ℝ) (F : ι → ℝ → ℂ)
    (meas : ι → Metric S → ℂ) (A ε : ℝ) : Prop where
  test : ∃ R, ∀ i, IsTestFnBelow R (F i)
  seminorm : ∃ C : ℝ, ∀ i, ∀ k ≤ 9, cNorm k (F i) ≤ C * (h i ^ 10)⁻¹
  expand : ∀ L : ℕ, ∃ C : ℝ, ∀ i, ∀ v : S → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v →
    (∀ x, |v x| ≤ 1 / 2) →
    ‖meas i (conformal (β i) fun x ↦ 1 + v x) -
        ∑ k ∈ Finset.Ico 2 8, traceForm (β i) (s i) (F i) k (fun _ x ↦ (v x : ℂ))‖ ≤
      C * (h i ^ L + (h i ^ 10)⁻¹ * supNorm v ^ 8)
  exclude : ∀ m ≤ 5, ∀ L : ℕ, ∃ C : ℝ, ∀ i, ∀ w v₁ : S → ℂ, ∀ v : Fin m → S → ℂ,
    EssBdd (β i) w → IsRealBand (β i) (h i) A v₁ →
    (∀ j, IsRealBand (β i) (h i) ε (v j)) →
    ‖traceForm (β i) (s i) (F i) (m + 2) (Fin.cons w (Fin.cons v₁ v))‖ ≤
      C * h i ^ L * lpNorm (β i) ∞ w * lpNorm (β i) 2 v₁ * ∏ j, lpNorm (β i) 2 (v j)

/-- The two parts of a field at the frequency `A`, as functions: a band function of frequencies
at most `A` and the rest. -/
theorem exists_split_at (g : Metric S) {h : ℝ} (hh : 0 < h) {A : ℝ} (W : L2 g) :
    ∃ vlo : S → ℂ, IsRealBand g h A vlo ∧ EssBdd g vlo ∧ lpNorm g 2 vlo ≤ ‖W‖ ∧
      lpNorm g 2 (fun x ↦ ofL2 g W x - vlo x) =
        ‖filterOp g h ((Ici A).indicator fun _ ↦ 1) W‖ ∧
      (fun x : WithMetric g ↦ ofL2 g (filterOp g h ((Ici A).indicator fun _ ↦ 1) W)
        x.ofWithMetric) =ᵐ[vol g] fun x ↦ ofL2 g W x.ofWithMetric - vlo x.ofWithMetric := by
  have hI : ∀ I : Set ℝ, ∀ p, |I.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun I p ↦ by
    by_cases hp : p ∈ I <;> simp [hp]
  set lo := filterOp g h ((Ico 0 A).indicator fun _ ↦ 1) W with hlo
  set up := filterOp g h ((Ici A).indicator fun _ ↦ 1) W with hup
  have hsplit : up + lo = W := by
    have h1 : filterOp g h (fun _ ↦ (1 : ℝ)) W = W := by
      apply (eigenbasis g).basis.repr.injective
      ext k
      rw [repr_filterOp g h ⟨1, fun _ ↦ by simp⟩, one_mul]
    refine (filterOp_add_eq g hh.le ⟨1, hI _⟩ ⟨1, hI _⟩ ⟨1, fun _ ↦ by simp⟩
      (fun p hp ↦ ?_) W).trans h1
    by_cases hpA : p < A
    · have n1 : p ∉ Ici A := not_le.2 hpA
      have n2 : p ∈ Ico 0 A := ⟨hp, hpA⟩
      rw [indicator_of_notMem n1, indicator_of_mem n2, zero_add]
    · push Not at hpA
      have n1 : p ∈ Ici A := hpA
      have n2 : p ∉ Ico 0 A := fun h' ↦ absurd h'.2 (not_lt.2 hpA)
      rw [indicator_of_mem n1, indicator_of_notMem n2, add_zero]
  have hlof : HasFreqIn g h (Icc 0 A) lo :=
    hasFreqIn_filterOp_of_support _ _ (fun p hp ↦ by
      have hp' : p ∈ Ico 0 A := by
        by_contra hc; exact hp (Set.indicator_of_notMem hc _)
      exact Ico_subset_Icc_self hp') ⟨1, hI _⟩ _
  obtain ⟨vlo, h1, h2, h3, -, h5⟩ := exists_isBandFn_of_hasFreqIn g hh isCompact_Icc lo hlof
  have hae : (fun x : WithMetric g ↦ ofL2 g up x.ofWithMetric) =ᵐ[vol g]
      fun x ↦ ofL2 g W x.ofWithMetric - vlo x.ofWithMetric := by
    have hup' : up = W - lo := by rw [← hsplit]; abel
    filter_upwards [ofL2_ae_eq g W, ofL2_ae_eq g up, h2, Lp.coeFn_sub W lo] with x e1 e2 e3 e4
    rw [e1, e2, e3, hup', e4, Pi.sub_apply]
    push_cast
    ring
  refine ⟨vlo, ⟨h1, lo, hlof, h2⟩, h3, ?_, ?_, hae⟩
  · rw [h5]
    exact (norm_filterOp_le_of_bound g h zero_le_one (hI _) W).trans (by linarith)
  · rw [← lpNorm_two_ofL2 g up]
    exact (lpNorm_congr_ae hae).symm

/-- The supremum norm is at most a pointwise bound. -/
theorem supNorm_le {v : S → ℝ} {B : ℝ} (hv : ∀ x, |v x| ≤ B) : supNorm v ≤ B := by
  exact ciSup_le hv

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] in
theorem supNorm_nonneg (v : S → ℝ) : 0 ≤ supNorm v :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

set_option maxHeartbeats 800000 in
/-- **The expansion on one surface** (proof of Lemma 41). Let `v = low + τ W` almost everywhere,
where `low` has frequencies at most `κ ≤ min A ε` and `|low| ≤ ρ`, `‖W‖₂ ≤ C_W` and
`‖W‖_∞ ≤ C_W h⁻²`. If `ρ` and `τ h⁻²` are small, then
`meas((1 + v) β) = τ² (𝒯^{[2]}(W) + τ 𝒯^{[3]}(W))` up to
`C (h^L + h^{-10} (τ² E(A) ρ + τ² (τ h⁻²) (ρ + τ h⁻²) + (ρ + τ h⁻²)⁸))`. -/
theorem MeasFamily.expansion {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric S}
    {h s : ι → ℝ} {F : ι → ℝ → ℂ} {meas : ι → Metric S → ℂ} {A ε : ℝ}
    (hM : MeasFamily β h s F meas A ε) (hb : IsBackground σ β h)
    (hs : ∀ i, 0 < s i ∧ s i ≤ h i) {κ : ℝ} (hκA : κ ≤ A) (hκε : κ ≤ ε) (Cw : ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (τ ρ : ℝ) (W : L2 (β i)) (low v : S → ℝ), 0 ≤ τ → τ ≤ 1 →
      0 ≤ ρ → ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v →
      IsRealBand (β i) (h i) κ (fun x ↦ (low x : ℂ)) → (∀ x, |low x| ≤ ρ) → ‖W‖ ≤ Cw →
      EssBdd (β i) (ofL2 (β i) W) → lpNorm (β i) ∞ (ofL2 (β i) W) ≤ Cw * (h i ^ 2)⁻¹ →
      (∀ᵐ x ∂(vol (β i)), v x.ofWithMetric = low x.ofWithMetric + τ * W x) →
      C * (τ * (h i ^ 2)⁻¹) + ρ ≤ 1 / 2 →
      ‖meas i (conformal (β i) fun x ↦ 1 + v x) -
          (τ : ℂ) ^ 2 * (traceForm (β i) (s i) (F i) 2 (fun _ ↦ ofL2 (β i) W) +
            τ * traceForm (β i) (s i) (F i) 3 (fun _ ↦ ofL2 (β i) W))‖ ≤
        C * (h i ^ L + (h i ^ 10)⁻¹ *
          (τ ^ 2 * ‖filterOp (β i) (h i) ((Ici A).indicator fun _ ↦ 1) W‖ ^ 2 * ρ +
            τ ^ 2 * (τ * (h i ^ 2)⁻¹) * (ρ + τ * (h i ^ 2)⁻¹) +
            (ρ + τ * (h i ^ 2)⁻¹) ^ 8)) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hbs : IsBackground σ β s := hb.scale_le hσ0 hs
  obtain ⟨R, hR⟩ := hM.test
  obtain ⟨CF, hCF⟩ := hM.seminorm
  obtain ⟨Ce, hCe⟩ := hM.expand L
  have h27 := fun m : ℕ ↦ lemma27_trace_bound_test (X := S) hσ hbs R m
  choose C27 hC27 using h27
  have hexc := fun m : ℕ ↦ show ∃ C : ℝ, m ≤ 5 → ∀ i, ∀ w v₁ : S → ℂ, ∀ v : Fin m → S → ℂ,
      EssBdd (β i) w → IsRealBand (β i) (h i) A v₁ →
      (∀ j, IsRealBand (β i) (h i) ε (v j)) →
      ‖traceForm (β i) (s i) (F i) (m + 2) (Fin.cons w (Fin.cons v₁ v))‖ ≤
        C * h i ^ L * lpNorm (β i) ∞ w * lpNorm (β i) 2 v₁ * ∏ j, lpNorm (β i) 2 (v j) from by
    by_cases hm : m ≤ 5
    · obtain ⟨C, hC⟩ := hM.exclude m hm L
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose Cx hCx using hexc
  obtain ⟨nB, hB⟩ := lemma24_sup_le (X := S) hσ A
  obtain ⟨CB, hCB⟩ := hB β h (hb.mono le_top)
  obtain ⟨Var, hVar⟩ := hb.exists_area_le
  set N : ℝ := √|Var| + |Cw| + 1 with hN
  have hN1 : 1 ≤ N := by have := Real.sqrt_nonneg |Var|; have := abs_nonneg Cw; linarith
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  set C₁ : ℝ := |Cw| + |CB| * |Cw| with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set D : ℕ → ℝ := fun m ↦ 3 ^ (m + 2) * (|Cx m| * N ^ (m + 1) +
    |C27 m| * |CF| * (1 + |Cw| ^ 2 * (C₁ * (1 + C₁)))) with hD
  have hD0 : ∀ m, 0 ≤ D m := fun m ↦ by positivity
  set C : ℝ := |Ce| * (1 + |Cw|) ^ 8 + ∑ m ∈ Finset.range 6, D m + C₁ with hC
  have hsumD0 : 0 ≤ ∑ m ∈ Finset.range 6, D m := Finset.sum_nonneg fun m _ ↦ hD0 m
  have hCC₁ : C₁ ≤ C := by have : 0 ≤ |Ce| * (1 + |Cw|) ^ 8 := by positivity
                           linarith
  refine ⟨C, hC₁0.trans hCC₁, fun i τ ρ W low v hτ0 hτ1 hρ0 hv hlowb hlowρ hWn hWb hWinf hvae
    hsmall ↦ ?_⟩
  obtain ⟨hh0, hh1⟩ := hb.1 i
  have hs0 := (hs i).1
  set E : ℝ := ‖filterOp (β i) (h i) ((Ici A).indicator fun _ ↦ 1) W‖ ^ 2
  set t : ℝ := τ * (h i ^ 2)⁻¹ with ht
  have ht0 : 0 ≤ t := by positivity
  have hE0 : 0 ≤ E := sq_nonneg _
  set Q : ℝ := τ ^ 2 * E * ρ + τ ^ 2 * t * (ρ + t) + (ρ + t) ^ 8 with hQ
  have hh10 : 0 ≤ (h i ^ 10)⁻¹ := by positivity
  have hhL : 0 ≤ h i ^ L := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  set P : ℝ := h i ^ L + (h i ^ 10)⁻¹ * Q with hP
  have hP0 : 0 ≤ P := by positivity
  have hCw : ‖W‖ ≤ |Cw| := hWn.trans (le_abs_self _)
  have hC₁t : C₁ * t ≤ 1 / 2 := by
    have : C₁ * t ≤ C * t := mul_le_mul_of_nonneg_right hCC₁ ht0
    linarith
  have hρ1 : ρ ≤ 1 := by
    have : 0 ≤ C * t := mul_nonneg (hC₁0.trans hCC₁) ht0
    linarith
  -- the pieces
  obtain ⟨vlo, hvlob, hvloinf, hvlo2, hvhi2, -⟩ := exists_split_at (β i) hh0 (A := A) W
  set lowC : S → ℂ := fun x ↦ (low x : ℂ) with hlowC
  set a : S → ℂ := fun x ↦ (τ : ℂ) * vlo x with ha
  set b : S → ℂ := fun x ↦ (τ : ℂ) * (ofL2 (β i) W x - vlo x) with hbdef
  have hlowc : Continuous lowC := hlowb.1.continuous hh0 (R := κ) fun p hp ↦ (mem_Icc.1 hp).2
  have hlowinf : EssBdd (β i) lowC := memLp_top_of_continuous (β i) hlowc
  have hdiff : EssBdd (β i) fun x ↦ ofL2 (β i) W x - vlo x := hWb.sub hvloinf
  have hainf : EssBdd (β i) a := hvloinf.const_mul _
  have hbinf : EssBdd (β i) b := hdiff.const_mul _
  have hnτ : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0]
  have hlow2 : lpNorm (β i) 2 lowC ≤ N := by
    refine (lpNorm_two_le_of_bound (β i) zero_le_one hlowinf.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)).trans ?_
    · change ‖(low _ : ℂ)‖ ≤ 1
      rw [Complex.norm_real]; exact (hlowρ _).trans hρ1
    · have h1 : √(area (β i)) ≤ √|Var| := Real.sqrt_le_sqrt ((hVar i).trans (le_abs_self _))
      have := abs_nonneg Cw
      linarith
  have hlowsup : lpNorm (β i) ∞ lowC ≤ ρ := lpNorm_top_le hlowinf.aestronglyMeasurable hρ0 fun x ↦ by
    change ‖(low x : ℂ)‖ ≤ ρ
    rw [Complex.norm_real]; exact hlowρ x
  have hh21 : (h i)⁻¹ ≤ (h i ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_of_le_one hh0.le hh1 two_ne_zero)
  have hh2 : 0 ≤ (h i ^ 2)⁻¹ := by positivity
  have hvlosup : lpNorm (β i) ∞ vlo ≤ |CB| * |Cw| * (h i ^ 2)⁻¹ := by
    refine lpNorm_top_le hvloinf.aestronglyMeasurable (by positivity) fun x ↦ ?_
    calc ‖vlo x‖ ≤ CB * (h i)⁻¹ * lpNorm (β i) 2 vlo := hCB i vlo hvlob.1 x
      _ ≤ |CB| * (h i ^ 2)⁻¹ * |Cw| := by
          gcongr
          · exact lpNorm_nonneg _ _ _
          · exact le_abs_self _
          · exact hvlo2.trans hCw
      _ = _ := by ring
  have hWinf' : lpNorm (β i) ∞ (ofL2 (β i) W) ≤ |Cw| * (h i ^ 2)⁻¹ :=
    hWinf.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hh2)
  have hasup : lpNorm (β i) ∞ a ≤ C₁ * t := by
    rw [ha, lpNorm_const_mul, hnτ]
    calc τ * lpNorm (β i) ∞ vlo ≤ τ * (|CB| * |Cw| * (h i ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hvlosup hτ0
      _ = |CB| * |Cw| * t := by rw [ht]; ring
      _ ≤ C₁ * t := mul_le_mul_of_nonneg_right (by rw [hC₁]; linarith [abs_nonneg Cw]) ht0
  have hbsup : lpNorm (β i) ∞ b ≤ C₁ * t := by
    rw [hbdef, lpNorm_const_mul, hnτ]
    calc τ * lpNorm (β i) ∞ (fun x ↦ ofL2 (β i) W x - vlo x)
        ≤ τ * (|Cw| * (h i ^ 2)⁻¹ + |CB| * |Cw| * (h i ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left ((lpNorm_top_sub_le hWb hvloinf).trans
            (add_le_add hWinf' hvlosup)) hτ0
      _ = C₁ * t := by rw [ht, hC₁]; ring
  have ha2 : lpNorm (β i) 2 a ≤ |Cw| * τ := by
    rw [ha, lpNorm_const_mul, hnτ, mul_comm]
    exact mul_le_mul_of_nonneg_right (hvlo2.trans hCw) hτ0
  have hb2' : lpNorm (β i) 2 b = τ * ‖filterOp (β i) (h i) ((Ici A).indicator fun _ ↦ 1) W‖ := by
    rw [hbdef, lpNorm_const_mul, hnτ, hvhi2]
  have hI1 : ∀ p, |(Ici A).indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun p ↦ by
    by_cases hp : p ∈ Ici A <;> simp [hp]
  have hb2 : lpNorm (β i) 2 b ≤ |Cw| * τ := by
    rw [hb2', mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hτ0
    exact ((norm_filterOp_le_of_bound (β i) (h i) zero_le_one hI1 W).trans (by linarith)).trans hCw
  have hbe : lpNorm (β i) 2 b ^ 2 ≤ τ ^ 2 * E := by rw [hb2', mul_pow]
  -- the bound of the perturbation
  have hvsup : ∀ x, |v x| ≤ ρ + |Cw| * t := by
    refine abs_le_of_ae_abs_le (β i) hv.continuous ?_
    filter_upwards [hvae, ae_norm_le_lpNorm_top hWb, ofL2_ae_eq (β i) W] with x h1 h2 h3
    rw [h3, Complex.norm_real] at h2
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add (hlowρ _) ?_)
    rw [abs_mul, abs_of_nonneg hτ0]
    calc τ * |W x| ≤ τ * (|Cw| * (h i ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (h2.trans hWinf') hτ0
      _ = |Cw| * t := by rw [ht]; ring
  have hCwC : |Cw| * t ≤ C * t := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hCC₁) ht0
    rw [hC₁]; have : 0 ≤ |CB| * |Cw| := by positivity
    linarith
  have hexpand := hCe i v hv fun x ↦ (hvsup x).trans (by linarith)
  have hsup8 : supNorm v ^ 8 ≤ (1 + |Cw|) ^ 8 * (ρ + t) ^ 8 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (supNorm_nonneg v) ((supNorm_le hvsup).trans ?_) 8
    have h1 := mul_nonneg (abs_nonneg Cw) hρ0
    have h2 : (1 + |Cw|) * (ρ + t) = ρ + |Cw| * t + (t + |Cw| * ρ) := by ring
    rw [h2]
    linarith
  have hexp' : ‖meas i (conformal (β i) fun x ↦ 1 + v x) -
      ∑ k ∈ Finset.Ico 2 8, traceForm (β i) (s i) (F i) k (fun _ x ↦ (v x : ℂ))‖ ≤
      |Ce| * (1 + |Cw|) ^ 8 * P := by
    refine hexpand.trans ?_
    have h1 : (1 : ℝ) ≤ (1 + |Cw|) ^ 8 := one_le_pow₀ (by linarith [abs_nonneg Cw])
    have h2 : (ρ + t) ^ 8 ≤ Q := by
      have : 0 ≤ τ ^ 2 * E * ρ + τ ^ 2 * t * (ρ + t) := by positivity
      linarith
    have h3 : 0 ≤ h i ^ L + (h i ^ 10)⁻¹ * supNorm v ^ 8 := by
      have := supNorm_nonneg v; positivity
    calc Ce * (h i ^ L + (h i ^ 10)⁻¹ * supNorm v ^ 8)
        ≤ |Ce| * (h i ^ L + (h i ^ 10)⁻¹ * supNorm v ^ 8) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h3
      _ ≤ |Ce| * ((1 + |Cw|) ^ 8 * h i ^ L + (h i ^ 10)⁻¹ * ((1 + |Cw|) ^ 8 * Q)) := by
          gcongr
          · exact le_mul_of_one_le_left hhL h1
          · exact hsup8.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by rw [hP]; ring
  -- the coefficients of each degree
  have hvsum : (fun x : WithMetric (β i) ↦ (v x.ofWithMetric : ℂ)) =ᵐ[vol (β i)]
      fun x ↦ lowC x.ofWithMetric + (a x.ofWithMetric + b x.ofWithMetric) := by
    filter_upwards [hvae, ofL2_ae_eq (β i) W] with x h1 h2
    simp only [hlowC, ha, hbdef]
    rw [h1, h2]
    push_cast
    ring
  have hab : (fun x ↦ a x + b x) = fun x ↦ (τ : ℂ) * ofL2 (β i) W x := by
    funext x; simp only [ha, hbdef]; ring
  have hterm : ∀ m ≤ 5, ‖traceForm (β i) (s i) (F i) (m + 2) (fun _ x ↦ (v x : ℂ)) -
      (if m ≤ 1 then (τ : ℂ) ^ (m + 2) * traceForm (β i) (s i) (F i) (m + 2) (fun _ ↦ ofL2 (β i) W)
        else 0)‖ ≤ D m * P := by
    intro m hm
    have hcF : cNorm (m + 4) (F i) ≤ |CF| * (h i ^ 10)⁻¹ :=
      (hCF i (m + 4) (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hh10)
    set K : ℝ := |C27 m| * (|CF| * (h i ^ 10)⁻¹) with hK
    have hK0 : 0 ≤ K := by positivity
    set η : ℝ := |Cx m| * N ^ (m + 1) * h i ^ L with hη
    have hη0 : 0 ≤ η := by positivity
    have key := traceForm_split_le (g := β i) hs0 (hR i) (m := m) hlowinf hainf hbinf (K := K)
      (η := η) (ρ := ρ) (x := |Cw| * τ) (y := C₁ * t) (e := τ ^ 2 * E) hK0 hη0 (by positivity)
      (by linarith) hρ1 (fun u hu ↦ by
        refine (hC27 m (F i) (hR i) i u hu).trans ?_
        have hp : 0 ≤ ∏ j : Fin m, lpNorm (β i) ∞ (u j.succ.succ) :=
          Finset.prod_nonneg fun _ _ ↦ lpNorm_nonneg _ _ _
        have h0 := lpNorm_nonneg (β i) 2 (u 0)
        have h1 := lpNorm_nonneg (β i) 2 (u 1)
        have hc0 := cNorm_nonneg (m + 4) (F i)
        have : C27 m * cNorm (m + 4) (F i) ≤ K := by
          rw [hK]
          exact mul_le_mul (le_abs_self _) hcF hc0 (abs_nonneg _)
        gcongr) (fun j j' hj' ↦ by
        have hfinf : ∀ o : Fin 3, EssBdd (β i) (![lowC, a, b] o) ∧
            lpNorm (β i) ∞ (![lowC, a, b] o) ≤ 1 := fun o ↦ by
          fin_cases o
          · exact ⟨hlowinf, hlowsup.trans hρ1⟩
          · exact ⟨hainf, hasup.trans (by linarith)⟩
          · exact ⟨hbinf, hbsup.trans (by linarith)⟩
        have hfb : IsRealBand (β i) (h i) A (![lowC, a, b] j') ∧
            lpNorm (β i) 2 (![lowC, a, b] j') ≤ N := by
          fin_cases j'
          · exact ⟨hlowb.mono hκA, hlow2⟩
          · refine ⟨hvlob.const_mul _, ha2.trans ?_⟩
            have h1 : |Cw| * τ ≤ |Cw| := mul_le_of_le_one_right (abs_nonneg _) hτ1
            have := Real.sqrt_nonneg |Var|
            linarith
          · exact absurd rfl hj'
        refine (hCx m hm i _ _ (fun _ ↦ lowC) (hfinf j).1 hfb.1
          (fun _ ↦ hlowb.mono hκε)).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc Cx m * h i ^ L * lpNorm (β i) ∞ (![lowC, a, b] j) * lpNorm (β i) 2 (![lowC, a, b] j') *
              lpNorm (β i) 2 lowC ^ m ≤ |Cx m| * h i ^ L * 1 * N * N ^ m := by
              have e0 := lpNorm_nonneg (β i) ∞ (![lowC, a, b] j)
              have e1 := lpNorm_nonneg (β i) 2 (![lowC, a, b] j')
              have e2 := lpNorm_nonneg (β i) 2 lowC
              have e3 := (hfinf j).2
              have e4 := hfb.2
              gcongr
              exact le_abs_self _
          _ = η := by rw [hη, pow_succ]; ring) hlowsup hasup hbsup ha2 hb2 hbe
    have hbound : (3 : ℝ) ^ (m + 2) * (η + K * (τ ^ 2 * E * ρ +
        (|Cw| * τ) ^ 2 * (C₁ * t * (ρ + C₁ * t)))) ≤ D m * P := by
      have e1 : (|Cw| * τ) ^ 2 * (C₁ * t * (ρ + C₁ * t)) ≤
          |Cw| ^ 2 * (C₁ * (1 + C₁)) * (τ ^ 2 * t * (ρ + t)) := by
        have : ρ + C₁ * t ≤ (1 + C₁) * (ρ + t) := by
          have h1 := mul_nonneg hC₁0 hρ0
          have h2 : (1 + C₁) * (ρ + t) = ρ + C₁ * t + (t + C₁ * ρ) := by ring
          rw [h2]
          linarith only [h1, ht0]
        calc (|Cw| * τ) ^ 2 * (C₁ * t * (ρ + C₁ * t))
            ≤ (|Cw| * τ) ^ 2 * (C₁ * t * ((1 + C₁) * (ρ + t))) := by gcongr
          _ = _ := by ring
      have hc0 : 0 ≤ |Cw| ^ 2 * (C₁ * (1 + C₁)) := by positivity
      have q1 : τ ^ 2 * E * ρ ≤ Q := by
        have : 0 ≤ τ ^ 2 * t * (ρ + t) + (ρ + t) ^ 8 := by positivity
        linarith
      have q2 : τ ^ 2 * t * (ρ + t) ≤ Q := by
        have h1 : 0 ≤ τ ^ 2 * E * ρ := by positivity
        have h2 : 0 ≤ (ρ + t) ^ 8 := by positivity
        linarith
      have e2 : τ ^ 2 * E * ρ + (|Cw| * τ) ^ 2 * (C₁ * t * (ρ + C₁ * t)) ≤
          (1 + |Cw| ^ 2 * (C₁ * (1 + C₁))) * Q := by
        have := mul_le_mul_of_nonneg_left q2 hc0
        linarith
      have p1 : h i ^ L ≤ P := by have := mul_nonneg hh10 hQ0; linarith
      have p2 : (h i ^ 10)⁻¹ * Q ≤ P := by linarith
      have e3 : η ≤ |Cx m| * N ^ (m + 1) * P := mul_le_mul_of_nonneg_left p1 (by positivity)
      have e4 : K * (τ ^ 2 * E * ρ + (|Cw| * τ) ^ 2 * (C₁ * t * (ρ + C₁ * t))) ≤
          |C27 m| * |CF| * (1 + |Cw| ^ 2 * (C₁ * (1 + C₁))) * P := by
        calc _ ≤ K * ((1 + |Cw| ^ 2 * (C₁ * (1 + C₁))) * Q) := mul_le_mul_of_nonneg_left e2 hK0
          _ = |C27 m| * |CF| * (1 + |Cw| ^ 2 * (C₁ * (1 + C₁))) * ((h i ^ 10)⁻¹ * Q) := by
              rw [hK]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left p2 (by positivity)
      calc _ ≤ (3 : ℝ) ^ (m + 2) * (|Cx m| * N ^ (m + 1) * P +
            |C27 m| * |CF| * (1 + |Cw| ^ 2 * (C₁ * (1 + C₁))) * P) := by gcongr
        _ = D m * P := by rw [hD]; ring
    have hTv : traceForm (β i) (s i) (F i) (m + 2) (fun _ x ↦ (v x : ℂ)) =
        traceForm (β i) (s i) (F i) (m + 2) (fun _ z ↦ lowC z + (a z + b z)) :=
      traceForm_congr_ae _ _ _ fun _ ↦ hvsum
    rw [hTv]
    by_cases hm1 : m ≤ 1
    · rw [ite_eq_left hm1, ← traceForm_smul (hR i) (β i) hs0 (by omega) hWb, ← hab]
      exact (key.1 hm1).trans hbound
    · rw [ite_eq_right hm1, sub_zero]
      exact (key.2 (by omega)).trans hbound
  -- the sum over the degrees
  have hIco : ∀ f : ℕ → ℂ, ∑ k ∈ Finset.Ico 2 8, f k = ∑ m ∈ Finset.range 6, f (m + 2) := by
    intro f
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]
  have hmain : ∑ m ∈ Finset.range 6, (if m ≤ 1 then (τ : ℂ) ^ (m + 2) *
      traceForm (β i) (s i) (F i) (m + 2) (fun _ ↦ ofL2 (β i) W) else 0) =
      (τ : ℂ) ^ 2 * (traceForm (β i) (s i) (F i) 2 (fun _ ↦ ofL2 (β i) W) +
        τ * traceForm (β i) (s i) (F i) 3 (fun _ ↦ ofL2 (β i) W)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  rw [← hmain]
  have hfin : ‖∑ k ∈ Finset.Ico 2 8, traceForm (β i) (s i) (F i) k (fun _ x ↦ (v x : ℂ)) -
      ∑ m ∈ Finset.range 6, (if m ≤ 1 then (τ : ℂ) ^ (m + 2) *
        traceForm (β i) (s i) (F i) (m + 2) (fun _ ↦ ofL2 (β i) W) else 0)‖ ≤
      (∑ m ∈ Finset.range 6, D m) * P := by
    rw [hIco fun k ↦ traceForm (β i) (s i) (F i) k (fun _ x ↦ (v x : ℂ)), ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ hterm m ?_)
    have := Finset.mem_range.1 hm
    omega
  calc _ ≤ |Ce| * (1 + |Cw|) ^ 8 * P + (∑ m ∈ Finset.range 6, D m) * P := by
        refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add hexp' hfin))
        congr 1
        ring
    _ ≤ C * P := by
        have h1 := mul_nonneg hC₁0 hP0
        rw [hC, add_mul, add_mul]
        exact le_add_of_nonneg_right h1

end HearSurface
