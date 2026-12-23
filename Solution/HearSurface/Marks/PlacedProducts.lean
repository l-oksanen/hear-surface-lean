module

public import Solution.HearSurface.CubicEstimates
public import Solution.HearSurface.PlaceLimits
public import Solution.HearSurface.Marks.Products
public import Solution.HearSurface.Marks.FrameChange
public import Solution.HearSurface.Marks.PositiveProduct

/-!
# Limits of products of fields with strong profiles at common centers

If three fields have strong profiles `W_j` at common centers in common frames and are bounded by
`C h⁻¹`, then `h ∫ f₁ f₂ f₃ → ∫ W₁ W₂ W₃` (`tendsto_integral_mul_mul_of_nrm2`). The case of
one field and its cube is `tendsto_integral_cube_of_nrm2`; the trilinear case follows by
polarization, since the placement `T_h` is linear. For filtered fields this gives the limits
of the products at a point (`tendsto_integral_mul_mul_filterOp`), used in the proof of Lemma 20.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **Polarization of a trilinear integral**:
`24 ∫ F G H = ∫ (F + G + H)³ - ∫ (F + G - H)³ - ∫ (F - G + H)³ + ∫ (F - G - H)³`. -/
theorem integral_mul_mul_eq_polar {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (F G H : α → ℝ) (hint : ∀ s t : ℝ, |s| = 1 → |t| = 1 →
      Integrable (fun y ↦ (F y + s * G y + t * H y) ^ 3) μ) :
    ∫ y, F y * G y * H y ∂μ =
      ((∫ y, (F y + 1 * G y + 1 * H y) ^ 3 ∂μ) - (∫ y, (F y + 1 * G y + -1 * H y) ^ 3 ∂μ) -
        (∫ y, (F y + -1 * G y + 1 * H y) ^ 3 ∂μ) + (∫ y, (F y + -1 * G y + -1 * H y) ^ 3 ∂μ))
        / 24 := by
  have h1 := hint 1 1 (by simp) (by simp)
  have h2 := hint 1 (-1) (by simp) (by simp)
  have h3 := hint (-1) 1 (by simp) (by simp)
  have h4 := hint (-1) (-1) (by simp) (by simp)
  calc ∫ y, F y * G y * H y ∂μ = ∫ y, (((F y + 1 * G y + 1 * H y) ^ 3 -
        (F y + 1 * G y + -1 * H y) ^ 3) - (F y + -1 * G y + 1 * H y) ^ 3 +
        (F y + -1 * G y + -1 * H y) ^ 3) / 24 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    _ = _ := by
        rw [integral_div, integral_add ((h1.sub h2).sub h3 : Integrable (fun y ↦ _ - _ - _) μ) h4,
          integral_sub (h1.sub h2 : Integrable (fun y ↦ _ - _) μ) h3, integral_sub h1 h2]

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The placement `T_h` is linear. -/
theorem placeFn_lin (η : Metric S) (x : S) (E : Frame η x) (c : Cutoff) (h : ℝ)
    (U V W : E2 → ℝ) (s t : ℝ) (y : WithMetric η) :
    placeFn η x E c h (fun X ↦ U X + s * V X + t * W X) y =
      placeFn η x E c h U y + s * placeFn η x E c h V y + t * placeFn η x E c h W y := by
  unfold placeFn
  split_ifs <;> ring

variable {σ : ScaleSeq S} {c : Cutoff}

/-- **The cube of a field with a bounded strong profile**: if `h |f_n| ≤ K_f`, `W` is bounded
and square integrable and `‖f_n - T_h W‖₂ → 0`, then `h ∫ f_n³ → ∫ W³`. -/
theorem tendsto_integral_cube_of_nrm2 (hc : c.IsAdapted σ) (x : ℕ → S)
    (E : ∀ n, Frame (σ.η n) (x n)) {W : E2 → ℝ} (hW : MemLp W 2 volume) {K : ℝ}
    (hWK : ∀ X, |W X| ≤ K) (f : ∀ n, WithMetric (σ.η n) → ℝ)
    (hf : ∀ᶠ n in atTop, MemLp (f n) 2 (vol (σ.η n))) {Kf : ℝ}
    (hfb : ∀ᶠ n in atTop, ∀ᵐ y ∂(vol (σ.η n)), σ.h n * |f n y| ≤ Kf)
    (hconv : Tendsto (fun n ↦ nrm2 (vol (σ.η n))
      (f n - placeFn (σ.η n) (x n) (E n) c (σ.h n) W)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ σ.h n * ∫ y, f n y ^ 3 ∂(vol (σ.η n))) atTop (𝓝 (∫ X, W X ^ 3)) := by
  obtain ⟨r, C, hcr, hC, hNR, hN⟩ := hc.exists
  have hcube := tendsto_integral_placeFn_cube hc x E hW hWK
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hWK 0)
  set Kf' := max Kf 0 with hKf'
  have hKf0 : 0 ≤ Kf' := le_max_right _ _
  set P : ∀ n, WithMetric (σ.η n) → ℝ := fun n ↦ placeFn (σ.η n) (x n) (E n) c (σ.h n) W
    with hPdef
  have hPn : ∀ᶠ n in atTop, MemLp (P n) 2 (vol (σ.η n)) ∧ nrm2 (vol (σ.η n)) (P n) =
      ‖place (σ.η n) (x n) (E n) c (σ.h n) (hW.toLp W)‖ := by
    filter_upwards [hN] with n hn
    exact ⟨(hn (x n) (E n)).memLp_placeFn' hcr (σ.h_pos n) hW,
      nrm2_eq_norm _ (((hn (x n) (E n)).coeFn_place hcr (σ.h_pos n) _).trans
        ((hn (x n) (E n)).placeFn_congr_ae hcr (σ.h_pos n) hW.coeFn_toLp))⟩
  set B := ‖hW.toLp W‖ + 1
  have hB0 : 0 ≤ B := by positivity
  have hPb : ∀ᶠ n in atTop, nrm2 (vol (σ.η n)) (P n) ≤ B := by
    filter_upwards [hPn, (tendsto_order.1 (tendsto_norm_place hc x E (hW.toLp W))).2 B
      (by simp [B])] with n h1 h2
    rw [h1.2]; exact h2.le
  set D := Kf' * (1 + B) + (Kf' + K) * B
  have hdiff : Tendsto (fun n ↦ σ.h n * ∫ y, f n y ^ 3 ∂(vol (σ.η n)) -
      σ.h n * ∫ y, P n y ^ 3 ∂(vol (σ.η n))) atTop (𝓝 0) := by
    have h0 := hconv.mul_const D
    rw [zero_mul] at h0
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hf, hfb, hPn, hPb, (tendsto_order.1 hconv).2 1 one_pos] with n hfn hfbn hPn
      hPbn h1
    have hh := σ.h_pos n
    have hfb' : ∀ᵐ y ∂(vol (σ.η n)), σ.h n * |f n y| ≤ Kf' :=
      hfbn.mono fun y hy ↦ hy.trans (le_max_left _ _)
    have hPb' : ∀ᵐ y ∂(vol (σ.η n)), σ.h n * |P n y| ≤ K :=
      Eventually.of_forall fun y ↦ abs_placeFn_le hh hWK y
    have hd := abs_integral_cube_sub_le hfn hPn.1 hh hKf0 hK0 hfb' hPb'
    have hnf : nrm2 (vol (σ.η n)) (f n) ≤ 1 + B := by
      have := nrm2_add_le (hfn.sub hPn.1) hPn.1
      rw [sub_add_cancel] at this
      linarith
    rw [Real.norm_eq_abs]
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ (nrm2_nonneg _))
    have e1 : Kf' * nrm2 (vol (σ.η n)) (f n) ≤ Kf' * (1 + B) :=
      mul_le_mul_of_nonneg_left hnf hKf0
    have e2 : (Kf' + K) * nrm2 (vol (σ.η n)) (P n) ≤ (Kf' + K) * B :=
      mul_le_mul_of_nonneg_left hPbn (by positivity)
    linarith
  have := hdiff.add hcube
  rw [zero_add] at this
  refine this.congr fun n ↦ ?_
  simp only [P]
  ring

/-- **The product of three fields with bounded strong profiles at common centers**: if
`h |f_{j,n}| ≤ K_f`, the `W_j` are bounded and square integrable and `‖f_{j,n} - T_h W_j‖₂ → 0`,
then `h ∫ f_{1,n} f_{2,n} f_{3,n} → ∫ W₁ W₂ W₃`. -/
theorem tendsto_integral_mul_mul_of_nrm2 (hc : c.IsAdapted σ) (x : ℕ → S)
    (E : ∀ n, Frame (σ.η n) (x n)) {W : Fin 3 → E2 → ℝ} (hW : ∀ j, MemLp (W j) 2 volume)
    {K : ℝ} (hWK : ∀ j X, |W j X| ≤ K) (f : Fin 3 → ∀ n, WithMetric (σ.η n) → ℝ)
    (hf : ∀ j, ∀ᶠ n in atTop, MemLp (f j n) 2 (vol (σ.η n))) {Kf : ℝ}
    (hfb : ∀ j, ∀ᶠ n in atTop, ∀ᵐ y ∂(vol (σ.η n)), σ.h n * |f j n y| ≤ Kf)
    (hconv : ∀ j, Tendsto (fun n ↦ nrm2 (vol (σ.η n))
      (f j n - placeFn (σ.η n) (x n) (E n) c (σ.h n) (W j))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ σ.h n * ∫ y, f 0 n y * f 1 n y * f 2 n y ∂(vol (σ.η n))) atTop
      (𝓝 (∫ X, W 0 X * W 1 X * W 2 X)) := by
  obtain ⟨r, C, hcr, hC, hNR, hN⟩ := hc.exists
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hWK 0 0)
  -- the combinations
  set g : ℝ → ℝ → ∀ n, WithMetric (σ.η n) → ℝ := fun s t n y ↦
    f 0 n y + s * f 1 n y + t * f 2 n y with hgdef
  set V : ℝ → ℝ → E2 → ℝ := fun s t X ↦ W 0 X + s * W 1 X + t * W 2 X with hVdef
  have hVm : ∀ s t, MemLp (V s t) 2 volume := fun s t ↦
    ((hW 0).add ((hW 1).const_mul s)).add ((hW 2).const_mul t)
  have hVb : ∀ s t, |s| = 1 → |t| = 1 → ∀ X, |V s t X| ≤ 3 * K := fun s t hs ht X ↦ by
    simp only [V]
    have := abs_add_three (W 0 X) (s * W 1 X) (t * W 2 X)
    rw [abs_mul, abs_mul, hs, ht, one_mul, one_mul] at this
    linarith [hWK 0 X, hWK 1 X, hWK 2 X]
  have hgm : ∀ s t, ∀ᶠ n in atTop, MemLp (g s t n) 2 (vol (σ.η n)) := fun s t ↦ by
    filter_upwards [hf 0, hf 1, hf 2] with n h0 h1 h2
    exact (h0.add (h1.const_mul s)).add (h2.const_mul t)
  have hgb : ∀ s t, |s| = 1 → |t| = 1 → ∀ᶠ n in atTop, ∀ᵐ y ∂(vol (σ.η n)),
      σ.h n * |g s t n y| ≤ 3 * Kf := fun s t hs ht ↦ by
    filter_upwards [hfb 0, hfb 1, hfb 2] with n h0 h1 h2
    filter_upwards [h0, h1, h2] with y e0 e1 e2
    have hh := σ.h_pos n
    simp only [g]
    have := abs_add_three (f 0 n y) (s * f 1 n y) (t * f 2 n y)
    rw [abs_mul, abs_mul, hs, ht, one_mul, one_mul] at this
    nlinarith
  have hgc : ∀ s t, |s| = 1 → |t| = 1 → Tendsto (fun n ↦ nrm2 (vol (σ.η n))
      (g s t n - placeFn (σ.η n) (x n) (E n) c (σ.h n) (V s t))) atTop (𝓝 0) := by
    intro s t hs ht
    have hlim := ((hconv 0).add ((hconv 1).const_mul |s|)).add ((hconv 2).const_mul |t|)
    simp only [mul_zero, add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun n ↦ nrm2_nonneg _) ?_ hlim
    filter_upwards [hf 0, hf 1, hf 2, hN] with n h0 h1 h2 hn
    have hP : ∀ j, MemLp (placeFn (σ.η n) (x n) (E n) c (σ.h n) (W j)) 2 (vol (σ.η n)) :=
      fun j ↦ (hn (x n) (E n)).memLp_placeFn' hcr (σ.h_pos n) (hW j)
    set P := fun j ↦ placeFn (σ.η n) (x n) (E n) c (σ.h n) (W j)
    have heq : g s t n - placeFn (σ.η n) (x n) (E n) c (σ.h n) (V s t) =
        ((f 0 n - P 0) + fun y ↦ s * (f 1 n - P 1) y) + fun y ↦ t * (f 2 n - P 2) y := by
      funext y
      simp only [g, V, P, Pi.sub_apply, Pi.add_apply, placeFn_lin]
      ring
    rw [heq]
    have m0 := h0.sub (hP 0)
    have m1 := h1.sub (hP 1)
    have m2 := h2.sub (hP 2)
    refine (nrm2_add_le (m0.add (m1.const_mul s)) (m2.const_mul t)).trans ?_
    refine (add_le_add (nrm2_add_le m0 (m1.const_mul s)) le_rfl).trans ?_
    rw [nrm2_const_mul, nrm2_const_mul]
  have hcube : ∀ s t, |s| = 1 → |t| = 1 → Tendsto (fun n ↦ σ.h n *
      ∫ y, g s t n y ^ 3 ∂(vol (σ.η n))) atTop (𝓝 (∫ X, V s t X ^ 3)) := fun s t hs ht ↦
    tendsto_integral_cube_of_nrm2 hc x E (hVm s t) (hVb s t hs ht) (g s t) (hgm s t)
      (hgb s t hs ht) (hgc s t hs ht)
  -- polarization on `ℝ²`
  have hWpol : ∫ X, W 0 X * W 1 X * W 2 X = ((∫ X, V 1 1 X ^ 3) - (∫ X, V 1 (-1) X ^ 3) -
      (∫ X, V (-1) 1 X ^ 3) + (∫ X, V (-1) (-1) X ^ 3)) / 24 := by
    refine integral_mul_mul_eq_polar _ _ _ fun s t hs ht ↦ ?_
    have := integrable_mul_mul_of_bound one_pos (hVm s t).aestronglyMeasurable
      (Eventually.of_forall fun X ↦ by rw [one_mul]; exact hVb s t hs ht X) (hVm s t) (hVm s t)
    exact this.congr (Eventually.of_forall fun X ↦ by simp only [V]; ring)
  rw [hWpol]
  have hlim := ((((hcube 1 1 (by simp) (by simp)).sub (hcube 1 (-1) (by simp) (by simp))).sub
    (hcube (-1) 1 (by simp) (by simp))).add (hcube (-1) (-1) (by simp) (by simp))).div_const 24
  refine hlim.congr' ?_
  have hev : ∀ᶠ n in atTop, ∀ s t, |s| = 1 → |t| = 1 →
      Integrable (fun y ↦ (f 0 n y + s * f 1 n y + t * f 2 n y) ^ 3) (vol (σ.η n)) := by
    filter_upwards [hgm 1 1, hgm 1 (-1), hgm (-1) 1, hgm (-1) (-1),
      hgb 1 1 (by simp) (by simp), hgb 1 (-1) (by simp) (by simp),
      hgb (-1) 1 (by simp) (by simp), hgb (-1) (-1) (by simp) (by simp)]
      with n m1 m2 m3 m4 b1 b2 b3 b4 s t hs ht
    have key : ∀ s' t', MemLp (g s' t' n) 2 (vol (σ.η n)) →
        (∀ᵐ y ∂(vol (σ.η n)), σ.h n * |g s' t' n y| ≤ 3 * Kf) →
        Integrable (fun y ↦ (f 0 n y + s' * f 1 n y + t' * f 2 n y) ^ 3) (vol (σ.η n)) :=
      fun s' t' hm hb ↦ (integrable_mul_mul_of_bound (σ.h_pos n) hm.aestronglyMeasurable hb hm
        hm).congr (Eventually.of_forall fun y ↦ by simp only [g]; ring)
    rcases (abs_eq (zero_le_one' ℝ)).1 hs with rfl | rfl <;>
      rcases (abs_eq (zero_le_one' ℝ)).1 ht with rfl | rfl
    · exact key _ _ m1 b1
    · exact key _ _ m2 b2
    · exact key _ _ m3 b3
    · exact key _ _ m4 b4
  filter_upwards [hev] with n hn
  rw [integral_mul_mul_eq_polar _ _ _ hn]
  simp only [g]
  ring

/-- **Limits of products of filtered fields at a point**: if `v_j` have strong profiles `U_j`
at common centers in common frames, then
`h ∫ ∏_j b_j(Q) v_j → ∫ ∏_j b_j(|D|) U_j` (items 3 and 4 of Lemma 12). -/
theorem tendsto_integral_mul_mul_filterOp (hc : c.IsAdapted σ) (x : ℕ → S)
    (E : ∀ n, Frame (σ.η n) (x n)) (b : Fin 3 → ℝ → ℝ) (hb : ∀ j, IsTestFn (b j))
    (v : Fin 3 → ∀ n, L2 (σ.η n)) (U : Fin 3 → L2E)
    (hv : ∀ j, IsStrongProfile σ c x E (v j) (U j)) :
    Tendsto (fun n ↦ σ.h n * ∫ y,
      (filterOp (σ.η n) (σ.h n) (b 0) (v 0 n) : WithMetric (σ.η n) → ℝ) y *
      (filterOp (σ.η n) (σ.h n) (b 1) (v 1 n) : WithMetric (σ.η n) → ℝ) y *
      (filterOp (σ.η n) (σ.h n) (b 2) (v 2 n) : WithMetric (σ.η n) → ℝ) y ∂(vol (σ.η n)))
      atTop (𝓝 (∫ X, eucMult (b 0) (U 0) X * eucMult (b 1) (U 1) X * eucMult (b 2) (U 2) X)) := by
  obtain ⟨r, C, hcr, hC, hNR, hN⟩ := hc.exists
  set K := ∑ j, supConst (hb j) * ‖U j‖
  have hWK : ∀ j X, |eucMult (b j) (U j) X| ≤ K := fun j X ↦
    (abs_eucMult_le (hb j) (U j) X).trans (Finset.single_le_sum
      (f := fun j ↦ supConst (hb j) * ‖U j‖)
      (fun j _ ↦ mul_nonneg (supConst_nonneg _) (norm_nonneg _)) (Finset.mem_univ j))
  choose Cs hCs0 hCs using fun j ↦ exists_filterFn_bound σ (hb j)
  set Kf := ∑ j, Cs j * (‖U j‖ + 2)
  refine tendsto_integral_mul_mul_of_nrm2 hc x E (W := fun j ↦ eucMult (b j) (U j))
    (fun j ↦ memLp_eucMult (hb j) (U j)) hWK
    (fun j n ↦ filterOp (σ.η n) (σ.h n) (b j) (v j n))
    (fun j ↦ Eventually.of_forall fun n ↦ Lp.memLp _) (Kf := Kf) (fun j ↦ ?_) (fun j ↦ ?_)
  · filter_upwards [hCs j, (hv j).eventually_norm_le hc] with n hn hvn
    filter_upwards [filterOp_ae_bound (σ.η n) (σ.h_pos n) (hb j) (v j n) (hn (v j n))]
      with y hy
    calc _ ≤ Cs j * ‖v j n‖ := hy
      _ ≤ Cs j * (‖U j‖ + 2) := mul_le_mul_of_nonneg_left hvn (hCs0 j)
      _ ≤ Kf := Finset.single_le_sum (f := fun j ↦ Cs j * (‖U j‖ + 2))
          (fun j _ ↦ mul_nonneg (hCs0 j) (by positivity)) (Finset.mem_univ j)
  · have hpr := lemma12_strong_profile σ (hb j) hc x E (v j) (U j) (hv j)
      (memLp_eucMult (hb j) (U j))
    refine hpr.congr' ?_
    filter_upwards [hN] with n hn
    symm
    refine nrm2_eq_norm _ ?_
    filter_upwards [Lp.coeFn_sub (filterOp (σ.η n) (σ.h n) (b j) (v j n))
      (place (σ.η n) (x n) (E n) c (σ.h n) (memLp_eucMult (hb j) (U j)).toLp),
      (hn (x n) (E n)).coeFn_place hcr (σ.h_pos n) (memLp_eucMult (hb j) (U j)).toLp,
      (hn (x n) (E n)).placeFn_congr_ae hcr (σ.h_pos n)
        (memLp_eucMult (hb j) (U j)).coeFn_toLp] with y h1 h2 h3
    rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3]

/-- A field at vanishing distance from a field with a strong profile has the same profile. -/
theorem IsStrongProfile.of_tendsto_sub {x : ℕ → S} {E : ∀ n, Frame (σ.η n) (x n)}
    {u v : ∀ n, L2 (σ.η n)} {U : L2E} (hv : IsStrongProfile σ c x E v U)
    (huv : Tendsto (fun n ↦ ‖u n - v n‖) atTop (𝓝 0)) : IsStrongProfile σ c x E u U := by
  have h2 := huv.add hv
  rw [zero_add] at h2
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) h2
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- A normalized placed profile of norm one has the profile itself as strong profile. -/
theorem isStrongProfile_normalized_place (hc : c.IsAdapted σ) (x : ℕ → S)
    (E : ∀ n, Frame (σ.η n) (x n)) (U : L2E) (hU : ‖U‖ = 1) :
    IsStrongProfile σ c x E (fun n ↦ ‖place (σ.η n) (x n) (E n) c (σ.h n) U‖⁻¹ •
      place (σ.η n) (x n) (E n) c (σ.h n) U) U := by
  set p := fun n ↦ place (σ.η n) (x n) (E n) c (σ.h n) U
  have h1 : Tendsto (fun n ↦ |‖p n‖ - 1|) atTop (𝓝 0) := by
    have := ((tendsto_norm_place hc x E U).sub_const 1).abs
    simpa [hU] using this
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) h1
  rcases eq_or_ne (p n) 0 with h | h
  · change ‖‖p n‖⁻¹ • p n - p n‖ ≤ _
    simp [h]
  · change ‖‖p n‖⁻¹ • p n - p n‖ ≤ _
    have hn : 0 < ‖p n‖ := norm_pos_iff.2 h
    rw [show ‖p n‖⁻¹ • p n - p n = (‖p n‖⁻¹ - 1) • p n by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs]
    calc |‖p n‖⁻¹ - 1| * ‖p n‖ = |(‖p n‖⁻¹ - 1) * ‖p n‖| := by rw [abs_mul, abs_of_pos hn]
      _ = |‖p n‖ - 1| := by rw [sub_mul, inv_mul_cancel₀ hn.ne', one_mul, abs_sub_comm]
      _ ≤ _ := le_rfl

/-- **A change of frame rotates the profile**: if `E'_n = E_n ∘ R` for an orthogonal map `R`,
then `T_h U` placed in the frames `E'_n` has the strong profile `U ∘ R⁻¹` in the frames `E_n`.
In the coordinates of `E_n` the two placements differ only by the cutoff, `ζ(R⁻¹ Z)` against
`ζ(Z)`, which agree on `B(0, r/2)`; so the difference has norm at most
`C ‖U‖_{L²(ℝ² ∖ B(0, r/(2h)))} → 0`. -/
theorem isStrongProfile_place_frame (hc : c.IsAdapted σ) (x : ℕ → S)
    (E E' : ∀ n, Frame (σ.η n) (x n)) (R : E2 ≃ₗᵢ[ℝ] E2) (hR : ∀ n Z, E' n Z = E n (R Z))
    (U : L2E) :
    IsStrongProfile σ c x E (fun n ↦ place (σ.η n) (x n) (E' n) c (σ.h n) U)
      (Lp.compMeasurePreserving R.symm R.symm.measurePreserving U) :=
  isStrongProfile_place_frame' hc x E E' R hR U

/-- The kernel of a radial multiplier is radial. -/
theorem eucKernel_comp (B : ℝ → ℂ) (R : E2 ≃ₗᵢ[ℝ] E2) (Y : E2) :
    eucKernel B (R Y) = eucKernel B Y := by
  unfold eucKernel
  rw [← Real.fourierInv_comp_linearIsometry]
  have : ((fun ξ : E2 ↦ B (2 * Real.pi * ‖ξ‖)) ∘ R) = fun ξ ↦ B (2 * Real.pi * ‖ξ‖) := by
    funext ξ
    simp [Function.comp_apply, LinearIsometryEquiv.norm_map]
  rw [this]

/-- **Radial multipliers commute with orthogonal maps**: `B(|D|)(U ∘ R) = (B(|D|) U) ∘ R`. -/
theorem eucMult_comp (B : ℝ → ℝ) (R : E2 ≃ₗᵢ[ℝ] E2) (U : E2 → ℝ) (X : E2) :
    eucMult B (U ∘ R) X = eucMult B U (R X) := by
  unfold eucMult
  conv_rhs => rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
  simp only [Function.comp_apply]
  rw [← map_sub, eucKernel_comp]

/-- **The limits of the products of the trials at one point are positive** (proof of Lemma 20):
for filters `a_k` of labels in `(.995, 1.005)` and profiles `U_k` whose Fourier transforms are
real, nonnegative, and positive in the interiors of the annuli of the labels,
`∫ (a₁(|D|) U₁) ((a₂(|D|) U₂) ∘ R)² > 0` for every orthogonal map `R`. By Plancherel the integral
is `c ∫∫ f̂(ξ) ĝ(ζ) ĝ(ξ - ζ) dξ dζ` with `f̂ = a₁ Û₁ ≥ 0` and `ĝ = (a₂ Û₂) ∘ R ≥ 0`, and the
integrand is positive on the nonempty open set where `|ξ|, |ζ|, |ξ - ζ|` lie in the interiors
of the annuli, since such lengths satisfy the strict triangle inequalities. -/
theorem integral_eucMult_mul_sq_comp_pos {lo₁ hi₁ lo₂ hi₂ : ℝ} {a₁ a₂ : ℝ → ℝ}
    (ha₁ : IsBump lo₁ hi₁ a₁) (ha₂ : IsBump lo₂ hi₂ a₂) (hlo₁ : (0.995 : ℝ) < lo₁)
    (hhi₁ : hi₁ < 1.005) (hlh₁ : lo₁ < hi₁) (hlo₂ : (0.995 : ℝ) < lo₂) (hhi₂ : hi₂ < 1.005)
    (hlh₂ : lo₂ < hi₂) {U₁ U₂ : L2E}
    (hU₁ : ∀ ξ, (fourierP (fun X ↦ (U₁ X : ℂ)) ξ).im = 0 ∧
      0 ≤ (fourierP (fun X ↦ (U₁ X : ℂ)) ξ).re)
    (hU₁pos : ∀ ξ : E2, ‖ξ‖ ∈ Ioo lo₁ hi₁ → 0 < (fourierP (fun X ↦ (U₁ X : ℂ)) ξ).re)
    (hU₂ : ∀ ξ, (fourierP (fun X ↦ (U₂ X : ℂ)) ξ).im = 0 ∧
      0 ≤ (fourierP (fun X ↦ (U₂ X : ℂ)) ξ).re)
    (hU₂pos : ∀ ξ : E2, ‖ξ‖ ∈ Ioo lo₂ hi₂ → 0 < (fourierP (fun X ↦ (U₂ X : ℂ)) ξ).re)
    (R : E2 ≃ₗᵢ[ℝ] E2) :
    0 < ∫ X, eucMult a₁ U₁ X * eucMult a₂ U₂ (R X) * eucMult a₂ U₂ (R X) :=
  integral_eucMult_mul_sq_comp_pos_aux ha₁ ha₂ hlo₁ hhi₁ hlh₁ hlo₂ hlh₂ hU₁ hU₁pos hU₂ hU₂pos R

/-- **The products of the trials at one point are positive in the limit** (proof of Lemma 20):
for normalized placements `u_{j,h} = T_h U_j/‖T_h U_j‖` of profiles of norm one at one point
`x` in frames `E₁, E₂`, with filters and profiles as in `integral_eucMult_mul_sq_comp_pos`,
`h ∫ (a₁(Q) u_{1,h}) (a₂(Q) u_{2,h})² dA_g` is bounded below by some `δ > 0` for small `h`. -/
theorem exists_pos_le_placed_product {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsClosedSurface X] (g : Metric X)
    (hs : ℕ → ℝ) (hpos : ∀ n, 0 < hs n) (h0 : Tendsto hs atTop (𝓝 0)) {cX : Cutoff}
    (hcX : cX.IsAdapted ⟨hs, fun _ ↦ g, g, hpos, h0, tendsto_const_nhds⟩) {x : X}
    (E₁ E₂ : Frame g x)
    {lo₁ hi₁ lo₂ hi₂ : ℝ} {a₁ a₂ : ℝ → ℝ} (ha₁ : IsBump lo₁ hi₁ a₁) (ha₂ : IsBump lo₂ hi₂ a₂)
    (ht₁ : IsTestFn a₁) (ht₂ : IsTestFn a₂) (hlo₁ : (0.995 : ℝ) < lo₁)
    (hhi₁ : hi₁ < 1.005) (hlh₁ : lo₁ < hi₁) (hlo₂ : (0.995 : ℝ) < lo₂) (hhi₂ : hi₂ < 1.005)
    (hlh₂ : lo₂ < hi₂) {U₁ U₂ : L2E} (hn₁ : ‖U₁‖ = 1) (hn₂ : ‖U₂‖ = 1)
    (hU₁ : ∀ ξ, (fourierP (fun X ↦ (U₁ X : ℂ)) ξ).im = 0 ∧
      0 ≤ (fourierP (fun X ↦ (U₁ X : ℂ)) ξ).re)
    (hU₁pos : ∀ ξ : E2, ‖ξ‖ ∈ Ioo lo₁ hi₁ → 0 < (fourierP (fun X ↦ (U₁ X : ℂ)) ξ).re)
    (hU₂ : ∀ ξ, (fourierP (fun X ↦ (U₂ X : ℂ)) ξ).im = 0 ∧
      0 ≤ (fourierP (fun X ↦ (U₂ X : ℂ)) ξ).re)
    (hU₂pos : ∀ ξ : E2, ‖ξ‖ ∈ Ioo lo₂ hi₂ → 0 < (fourierP (fun X ↦ (U₂ X : ℂ)) ξ).re) :
    ∃ δ > 0, ∀ᶠ n in atTop, δ ≤ hs n * ∫ y,
      (filterOp g (hs n) a₁ (‖place g x E₁ cX (hs n) U₁‖⁻¹ • place g x E₁ cX (hs n) U₁) :
        WithMetric g → ℝ) y *
      (filterOp g (hs n) a₂ (‖place g x E₂ cX (hs n) U₂‖⁻¹ • place g x E₂ cX (hs n) U₂) :
        WithMetric g → ℝ) y *
      (filterOp g (hs n) a₂ (‖place g x E₂ cX (hs n) U₂‖⁻¹ • place g x E₂ cX (hs n) U₂) :
        WithMetric g → ℝ) y ∂(vol g) := by
  set σ : ScaleSeq X := ⟨hs, fun _ ↦ g, g, hpos, h0, tendsto_const_nhds⟩
  set R : E2 ≃ₗᵢ[ℝ] E2 := E₂.trans E₁.symm with hRdef
  have hR : ∀ Z, E₂ Z = E₁ (R Z) := fun Z ↦ by simp [R]
  set U₂' := Lp.compMeasurePreserving R.symm R.symm.measurePreserving U₂
  set v : Fin 3 → ∀ n, L2 (σ.η n) := ![
    fun n ↦ ‖place g x E₁ cX (hs n) U₁‖⁻¹ • place g x E₁ cX (hs n) U₁,
    fun n ↦ ‖place g x E₂ cX (hs n) U₂‖⁻¹ • place g x E₂ cX (hs n) U₂,
    fun n ↦ ‖place g x E₂ cX (hs n) U₂‖⁻¹ • place g x E₂ cX (hs n) U₂]
  have hp₁ : IsStrongProfile σ cX (fun _ ↦ x) (fun _ ↦ E₁) (v 0) U₁ :=
    isStrongProfile_normalized_place hcX (fun _ ↦ x) (fun _ ↦ E₁) U₁ hn₁
  have hp₂ : IsStrongProfile σ cX (fun _ ↦ x) (fun _ ↦ E₁) (v 1) U₂' :=
    (isStrongProfile_place_frame hcX (fun _ ↦ x) (fun _ ↦ E₁) (fun _ ↦ E₂) R
      (fun _ Z ↦ hR Z) U₂).of_tendsto_sub
      (isStrongProfile_normalized_place hcX (fun _ ↦ x) (fun _ ↦ E₂) U₂ hn₂)
  have hlim := tendsto_integral_mul_mul_filterOp hcX (fun _ ↦ x) (fun _ ↦ E₁) ![a₁, a₂, a₂]
    (fun j ↦ by fin_cases j <;> assumption) v ![U₁, U₂', U₂']
    (fun j ↦ by fin_cases j <;> assumption)
  have hV : eucMult a₂ U₂' = fun X ↦ eucMult a₂ U₂ (R.symm X) := by
    funext X
    rw [eucMult_congr_ae (Lp.coeFn_compMeasurePreserving U₂ R.symm.measurePreserving),
      eucMult_comp]
  set L := ∫ X, eucMult a₁ U₁ X * eucMult a₂ U₂ (R.symm X) * eucMult a₂ U₂ (R.symm X)
  have hL : 0 < L := integral_eucMult_mul_sq_comp_pos ha₁ ha₂ hlo₁ hhi₁ hlh₁ hlo₂ hhi₂ hlh₂
    hU₁ hU₁pos hU₂ hU₂pos R.symm
  refine ⟨L / 2, half_pos hL, ?_⟩
  have hlim' : Tendsto (fun n ↦ hs n * ∫ y,
      (filterOp g (hs n) a₁ (v 0 n) : WithMetric g → ℝ) y *
      (filterOp g (hs n) a₂ (v 1 n) : WithMetric g → ℝ) y *
      (filterOp g (hs n) a₂ (v 2 n) : WithMetric g → ℝ) y ∂(vol g)) atTop (𝓝 L) := by
    simpa [hV, L] using hlim
  exact ((tendsto_order.1 hlim').1 _ (half_lt_self hL)).mono fun n hn ↦ hn.le

end HearSurface
