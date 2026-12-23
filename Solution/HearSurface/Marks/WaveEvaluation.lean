module

public import Solution.HearSurface.Marks.PerimeterLimit
public import Solution.HearSurface.Marks.WaveForm
public import Solution.HearSurface.Marks.KernelForms
public import Solution.HearSurface.Rescaling

/-!
# Evaluation of the wave form on localized functions (proof of Lemma 22, item 2)

* `pi_withDensity_ofReal`: a product of measures with densities has the product density.
* `IsNormalChart.map_smul_density`: `X ↦ Φ(hX)` pushes `h² D(hX) dX` to the area.
* `waveFormFn_eq_rescaled`: the wave form in the coordinates `x_j = Φ_j(h Z_j)`.
* `tendsto_integral_kernel_prod_sub`: a limit of trilinear forms with bounded kernels.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### Products of measures and of functions -/

/-- **A product of measures with densities** has the product density. -/
theorem pi_withDensity_ofReal (w : Fin 3 → E2 → ℝ) (hw : ∀ j, Measurable (w j)) :
    Measure.pi (fun j ↦ (volume : Measure E2).withDensity fun X ↦ ENNReal.ofReal (w j X)) =
      (Measure.pi fun _ : Fin 3 ↦ (volume : Measure E2)).withDensity
        fun Z ↦ ∏ j, ENNReal.ofReal (w j (Z j)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : (univ.pi s).indicator (fun Z : Fin 3 → E2 ↦ ∏ j, ENNReal.ofReal (w j (Z j))) =
      fun Z ↦ ∏ j, (s j).indicator (fun X ↦ ENNReal.ofReal (w j X)) (Z j) := by
    funext Z
    by_cases hZ : Z ∈ univ.pi s
    · rw [indicator_of_mem hZ]
      exact Finset.prod_congr rfl fun j _ ↦ (indicator_of_mem (hZ j (mem_univ j)) fun X ↦ ENNReal.ofReal (w j X)).symm
    · rw [indicator_of_notMem hZ]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hZ
      obtain ⟨j, hj⟩ := hZ
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)).symm
  rw [h1, lintegral_fin_prod_eq_prod (μ := volume)
    (fun j ↦ (s j).indicator fun X ↦ ENNReal.ofReal (w j X))
    fun j ↦ (hw j).ennreal_ofReal.indicator (hs j)]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [lintegral_indicator (hs j), withDensity_apply _ (hs j)]

/-- The integral of the difference of two products of three functions. -/
theorem integral_abs_prod_sub_le {g W : Fin 3 → E2 → ℝ} (hg : ∀ j, Integrable (g j))
    (hW : ∀ j, Integrable (W j)) :
    ∫ Z : Fin 3 → E2, |∏ j, g j (Z j) - ∏ j, W j (Z j)| ∂(Measure.pi fun _ ↦ volume) ≤
      (∫ X, |g 0 X - W 0 X|) * (∫ X, |g 1 X|) * (∫ X, |g 2 X|) +
      (∫ X, |W 0 X|) * (∫ X, |g 1 X - W 1 X|) * (∫ X, |g 2 X|) +
      (∫ X, |W 0 X|) * (∫ X, |W 1 X|) * (∫ X, |g 2 X - W 2 X|) := by
  have hp : ∀ F : Fin 3 → E2 → ℝ, (∀ j, Integrable (F j)) →
      Integrable (fun Z : Fin 3 → E2 ↦ ∏ j, |F j (Z j)|) (Measure.pi fun _ ↦ volume) ∧
      ∫ Z : Fin 3 → E2, ∏ j, |F j (Z j)| ∂(Measure.pi fun _ ↦ volume) =
        (∫ X, |F 0 X|) * (∫ X, |F 1 X|) * ∫ X, |F 2 X| := fun F hF ↦ by
    refine ⟨Integrable.fintype_prod (f := fun j X ↦ |F j X|) fun j ↦ (hF j).abs, ?_⟩
    rw [integral_fintype_prod_eq_prod (fun j X ↦ |F j X|), Fin.prod_univ_three]
  obtain ⟨i0, e0⟩ := hp ![fun X ↦ g 0 X - W 0 X, g 1, g 2] (fun j ↦ by
    fin_cases j; exacts [(hg 0).sub (hW 0), hg 1, hg 2])
  obtain ⟨i1, e1⟩ := hp ![W 0, fun X ↦ g 1 X - W 1 X, g 2] (fun j ↦ by
    fin_cases j; exacts [hW 0, (hg 1).sub (hW 1), hg 2])
  obtain ⟨i2, e2⟩ := hp ![W 0, W 1, fun X ↦ g 2 X - W 2 X] (fun j ↦ by
    fin_cases j; exacts [hW 0, hW 1, (hg 2).sub (hW 2)])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
  rw [← e0, ← e1, ← e2, ← integral_add i0 i1, ← integral_add (by exact i0.add i1) i2]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    ((i0.add i1).add i2) (Eventually.of_forall fun Z ↦ ?_)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ← abs_mul]
  calc _ = |(g 0 (Z 0) - W 0 (Z 0)) * g 1 (Z 1) * g 2 (Z 2) +
        W 0 (Z 0) * (g 1 (Z 1) - W 1 (Z 1)) * g 2 (Z 2) +
        W 0 (Z 0) * W 1 (Z 1) * (g 2 (Z 2) - W 2 (Z 2))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

/-- **A limit of trilinear forms.** If the kernels `k_n`, `k'_n` are bounded uniformly,
`k_n - k'_n → 0` pointwise, and `g_{j,n} → W_j` in `L¹(ℝ²)`, then
`∫ k_n ∏ g_{j,n} - ∫ k'_n ∏ W_j → 0`. -/
theorem tendsto_integral_kernel_prod_sub {k k' : ℕ → (Fin 3 → E2) → ℂ} {M : ℝ}
    (hkm : ∀ n, AEStronglyMeasurable (k n) (Measure.pi fun _ ↦ volume))
    (hkm' : ∀ n, AEStronglyMeasurable (k' n) (Measure.pi fun _ ↦ volume))
    (hkM : ∀ᶠ n in atTop, ∀ Z, ‖k n Z‖ ≤ M) (hkM' : ∀ᶠ n in atTop, ∀ Z, ‖k' n Z‖ ≤ M)
    (hlim : ∀ Z, Tendsto (fun n ↦ k n Z - k' n Z) atTop (𝓝 0))
    {g : ℕ → Fin 3 → E2 → ℝ} {W : Fin 3 → E2 → ℝ} (hg : ∀ᶠ n in atTop, ∀ j, Integrable (g n j))
    (hW : ∀ j, Integrable (W j))
    (hgW : ∀ j, Tendsto (fun n ↦ ∫ X, |g n j X - W j X|) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ Z : Fin 3 → E2, k n Z * ∏ j, (g n j (Z j) : ℂ) ∂(Measure.pi fun _ ↦ volume) -
      ∫ Z : Fin 3 → E2, k' n Z * ∏ j, (W j (Z j) : ℂ) ∂(Measure.pi fun _ ↦ volume)) atTop (𝓝 0) := by
  set μ : Measure (Fin 3 → E2) := Measure.pi fun _ ↦ volume
  have hWp : Integrable (fun Z : Fin 3 → E2 ↦ ∏ j, (W j (Z j) : ℂ)) μ :=
    Integrable.fintype_prod (f := fun j X ↦ (W j X : ℂ)) fun j ↦ (hW j).ofReal
  -- the second part: dominated convergence
  have h2 : Tendsto (fun n ↦ ∫ Z, (k n Z - k' n Z) * ∏ j, (W j (Z j) : ℂ) ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := μ)
      (F := fun n Z ↦ (k n Z - k' n Z) * ∏ j, (W j (Z j) : ℂ)) (f := fun _ ↦ 0)
      (fun Z ↦ (M + M) * ‖∏ j, (W j (Z j) : ℂ)‖)
      (Eventually.of_forall fun n ↦ ((hkm n).sub (hkm' n)).mul hWp.1)
      (by
        filter_upwards [hkM, hkM'] with n h1 h2
        refine Eventually.of_forall fun Z ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (h1 Z) (h2 Z)))
          (norm_nonneg _))
      (hWp.norm.const_mul _)
      (Eventually.of_forall fun Z ↦ by simpa using (hlim Z).mul_const (∏ j, (W j (Z j) : ℂ)))
    simpa using this
  -- the first part: `L¹` convergence of the products
  have habs : ∀ j, Tendsto (fun n ↦ ∫ X, |g n j X|) atTop (𝓝 (∫ X, |W j X|)) := by
    intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (hgW j)
    filter_upwards [hg] with n hn
    rw [← integral_sub (hn j).abs (hW j).abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono ((hn j).abs.sub (hW j).abs).norm ((hn j).sub (hW j)).abs
      fun X ↦ abs_abs_sub_abs_le_abs_sub _ _
  have h1 : Tendsto (fun n ↦ ∫ Z, k n Z * (∏ j, (g n j (Z j) : ℂ) - ∏ j, (W j (Z j) : ℂ)) ∂μ)
      atTop (𝓝 0) := by
    have hb : Tendsto (fun n ↦ M * ((∫ X, |g n 0 X - W 0 X|) * (∫ X, |g n 1 X|) * (∫ X, |g n 2 X|) +
        (∫ X, |W 0 X|) * (∫ X, |g n 1 X - W 1 X|) * (∫ X, |g n 2 X|) +
        (∫ X, |W 0 X|) * (∫ X, |W 1 X|) * (∫ X, |g n 2 X - W 2 X|))) atTop (𝓝 0) := by
      have := ((((hgW 0).mul (habs 1)).mul (habs 2)).add
        (((tendsto_const_nhds (x := ∫ X, |W 0 X|)).mul (hgW 1)).mul (habs 2))).add
        ((tendsto_const_nhds (x := (∫ X, |W 0 X|) * (∫ X, |W 1 X|))).mul (hgW 2)) |>.const_mul M
      simpa using this
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hkM, hg] with n hn hgn
    have hM : 0 ≤ M := (norm_nonneg _).trans (hn 0)
    have hr : ∀ Z : Fin 3 → E2, (∏ j, (g n j (Z j) : ℂ) - ∏ j, (W j (Z j) : ℂ)) =
        ((∏ j, g n j (Z j) - ∏ j, W j (Z j) : ℝ) : ℂ) := fun Z ↦ by push_cast; rfl
    have hint : Integrable (fun Z : Fin 3 → E2 ↦ |∏ j, g n j (Z j) - ∏ j, W j (Z j)|) μ :=
      ((Integrable.fintype_prod (f := fun j X ↦ g n j X) hgn).sub
        (Integrable.fintype_prod (f := fun j X ↦ W j X) hW)).abs
    calc _ ≤ ∫ Z, M * |∏ j, g n j (Z j) - ∏ j, W j (Z j)| ∂μ := by
          refine norm_integral_le_of_norm_le (hint.const_mul M) (Eventually.of_forall fun Z ↦ ?_)
          rw [norm_mul, hr, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hn Z) (abs_nonneg _)
      _ = M * ∫ Z, |∏ j, g n j (Z j) - ∏ j, W j (Z j)| ∂μ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (integral_abs_prod_sub_le hgn hW) hM
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hkM, hkM', hg] with n hn hn' hgn
  have hgp : Integrable (fun Z : Fin 3 → E2 ↦ ∏ j, (g n j (Z j) : ℂ)) μ :=
    Integrable.fintype_prod (f := fun j X ↦ (g n j X : ℂ)) fun j ↦ (hgn j).ofReal
  have i1 := hgp.bdd_mul (c := M) (hkm n) (Eventually.of_forall hn)
  have i2 := hWp.bdd_mul (c := M) (hkm n) (Eventually.of_forall hn)
  have i3 := hWp.bdd_mul (c := M) (hkm' n) (Eventually.of_forall hn')
  simp only [mul_sub, sub_mul]
  rw [integral_sub i1 i2, integral_sub i2 i3]
  ring

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### The change of variables -/

/-- The density `D(Z)` on the ball `B(0, r)`, extended by zero. -/
def ballDensity (η : Metric S) (x : S) (E : Frame η x) (r : ℝ) : E2 → ℝ :=
  (Metric.ball (0 : E2) r).indicator (areaDensity η x E)

theorem measurable_ballDensity (η : Metric S) (x : S) (E : Frame η x) (r : ℝ) :
    Measurable (ballDensity η x E r) :=
  (measurable_areaDensity η x E).indicator measurableSet_ball

theorem ballDensity_nonneg (η : Metric S) (x : S) (E : Frame η x) (r : ℝ) (Z : E2) :
    0 ≤ ballDensity η x E r Z :=
  indicator_nonneg (fun Z _ ↦ areaDensity_nonneg η x E Z) Z

/-- `X ↦ Φ(hX)` pushes `h² D(hX) dX` on `{h X ∈ B(0, r)}` to the area on the image. -/
theorem IsNormalChart.map_smul_density {η : Metric S} {x : S} {E : Frame η x} {r C : ℝ}
    (hN : IsNormalChart η x E r C) {h : ℝ} (hh : 0 < h) :
    Measure.map (fun X ↦ normalCoordW η x E (h • X)) ((volume : Measure E2).withDensity
        fun X ↦ ENNReal.ofReal (h ^ 2 * ballDensity η x E r (h • X))) =
      (vol η).restrict (normalCoordW η x E '' Metric.ball 0 r) := by
  have hT : Measurable fun X : E2 ↦ normalCoordW η x E (h • X) :=
    ((continuous_normalCoordW η x E).comp (continuous_const_smul h)).measurable
  have hd : Measurable fun X : E2 ↦ ENNReal.ofReal (h ^ 2 * ballDensity η x E r (h • X)) :=
    (((measurable_ballDensity η x E r).comp (measurable_const_smul h)).const_mul _).ennreal_ofReal
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA), Measure.restrict_apply hA,
    ← lintegral_indicator_one (hA.inter hN.measurableSet_image),
    hN.lintegral_eq_rescaled hh _ (fun y hy ↦ indicator_of_notMem (fun h' : y ∈ A ∩ _ ↦ hy h'.2) _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator (hT hA)]
  refine lintegral_congr fun X ↦ ?_
  by_cases hX : h • X ∈ Metric.ball (0 : E2) r
  · have hm : normalCoordW η x E (h • X) ∈ normalCoordW η x E '' Metric.ball 0 r := ⟨_, hX, rfl⟩
    rw [indicator_of_mem hX]
    by_cases hXA : normalCoordW η x E (h • X) ∈ A
    · rw [indicator_of_mem (show X ∈ (fun X ↦ normalCoordW η x E (h • X)) ⁻¹' A from hXA),
        indicator_of_mem (show normalCoordW η x E (h • X) ∈
          A ∩ normalCoordW η x E '' Metric.ball 0 r from ⟨hXA, hm⟩), ballDensity, indicator_of_mem hX,
        ENNReal.ofReal_mul (by positivity)]
      simp
    · rw [indicator_of_notMem (show X ∉ (fun X ↦ normalCoordW η x E (h • X)) ⁻¹' A from hXA),
        indicator_of_notMem (fun h' : normalCoordW η x E (h • X) ∈
          A ∩ normalCoordW η x E '' Metric.ball 0 r ↦ hXA h'.1)]
      simp
  · rw [indicator_of_notMem hX]
    simp [ballDensity, indicator_of_notMem hX]

/-- **The wave form in rescaled normal coordinates**: for functions `f_j` vanishing outside the
charts, `𝒲(f) = ∫ K(Φ(hZ)) ∏_j h² D_j(hZ_j) f_j(Φ_j(hZ_j)) dZ`. -/
theorem waveFormFn_eq_rescaled (t : WaveTest) (η : Metric S) (B : WaveAmplitude S) {h : ℝ}
    (hh : 0 < h) (h0 : Continuous B.B0) (h1 : Continuous (B.Bh h)) {x : Fin 3 → S}
    {E : ∀ j, Frame η (x j)} {r C : ℝ} (hN : ∀ j, IsNormalChart η (x j) (E j) r C)
    {f : Fin 3 → WithMetric η → ℝ} (hf : ∀ j, MemLp (f j) 2 (vol η))
    (hf0 : ∀ j, ∀ y ∉ normalCoordW η (x j) (E j) '' Metric.ball 0 r, f j y = 0) :
    waveFormFn t η B h f = ∫ Z : Fin 3 → E2,
      waveKernel t η B h (fun j ↦ normalCoord η (x j) (E j) (h • Z j)) *
        ∏ j, ((h ^ 2 * ballDensity η (x j) (E j) r (h • Z j) *
          f j (normalCoordW η (x j) (E j) (h • Z j)) : ℝ) : ℂ) ∂(Measure.pi fun _ ↦ volume) := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  set I : Fin 3 → Set (WithMetric η) := fun j ↦ normalCoordW η (x j) (E j) '' Metric.ball 0 r
  set w : Fin 3 → E2 → ℝ := fun j X ↦ h ^ 2 * ballDensity η (x j) (E j) r (h • X)
  have hw : ∀ j, Measurable (w j) := fun j ↦
    ((measurable_ballDensity η _ _ r).comp (measurable_const_smul h)).const_mul _
  have hw0 : ∀ j X, 0 ≤ w j X := fun j X ↦
    mul_nonneg (by positivity) (ballDensity_nonneg _ _ _ _ _)
  set T : Fin 3 → E2 → WithMetric η := fun j X ↦ normalCoordW η (x j) (E j) (h • X)
  have hT : ∀ j, Measurable (T j) := fun j ↦
    ((continuous_normalCoordW η _ _).comp (continuous_const_smul h)).measurable
  have hmap : ∀ j, Measure.map (T j) ((volume : Measure E2).withDensity
      fun X ↦ ENNReal.ofReal (w j X)) = (vol η).restrict (I j) := fun j ↦ (hN j).map_smul_density hh
  have hσ : ∀ j, SigmaFinite (Measure.map (T j) ((volume : Measure E2).withDensity
      fun X ↦ ENNReal.ofReal (w j X))) := fun j ↦ by rw [hmap]; infer_instance
  have hpi : (Measure.pi fun _ : Fin 3 ↦ vol η).restrict (univ.pi I) =
      Measure.map (fun Z j ↦ T j (Z j)) ((Measure.pi fun _ : Fin 3 ↦ (volume : Measure E2)).withDensity
        fun Z ↦ ∏ j, ENNReal.ofReal (w j (Z j))) := by
    rw [Measure.restrict_pi_pi, ← pi_withDensity_ofReal w hw,
      Measure.pi_map_pi fun j ↦ (hT j).aemeasurable]
    congr 1
    funext j
    exact (hmap j).symm
  have hint := integrable_waveFormFn_integrand t η B h h0 h1 hf
  have hTm : Measurable fun (Z : Fin 3 → E2) j ↦ T j (Z j) :=
    measurable_pi_iff.2 fun j ↦ (hT j).comp (measurable_pi_apply j)
  rw [waveFormFn, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := univ.pi I)
    (fun y hy ↦ by
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hy
      obtain ⟨j, hj⟩ := hy
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hf0 j _ hj]; simp), mul_zero])]
  have hint' := hint.integrableOn (s := univ.pi I)
  rw [IntegrableOn, hpi] at hint'
  rw [hpi, integral_map hTm.aemeasurable hint'.1]
  refine (integral_withDensity_eq_integral_toReal_smul
      (f := fun Z : Fin 3 → E2 ↦ ∏ j, ENNReal.ofReal (w j (Z j)))
      (Finset.measurable_prod _ fun j _ ↦ ((hw j).comp (measurable_pi_apply j)).ennreal_ofReal)
      (Eventually.of_forall fun Z ↦ ENNReal.prod_lt_top fun j _ ↦ ENNReal.ofReal_lt_top) _).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun Z ↦ ?_)
  simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (hw0 _ _), T, w, normalCoord,
    Complex.real_smul]
  push_cast
  rw [Finset.prod_mul_distrib (g := fun j ↦ (f j (normalCoordW η (x j) (E j) (h • Z j)) : ℂ))]
  ring

/-! ### The rescaled functions -/

/-- The rescaling of a square integrable function is integrable. -/
theorem IsNormalChart.integrable_rescaleFn {η : Metric S} {x : S} {E : Frame η x} {r C : ℝ}
    (hN : IsNormalChart η x E r C) {c : Cutoff} (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h)
    {f : WithMetric η → ℝ} (hf : MemLp f 2 (vol η)) :
    Integrable (rescaleFn η x E c h f) := by
  have h1 : MemLp (rescaleFn η x E c h f) 2 volume :=
    (hN.memLp_rescaleFn hcr hh (hf.toLp f)).ae_eq (hN.rescaleFn_congr_ae hcr hh hf.coeFn_toLp)
  rw [rescaleFn_eq_indicator η x E c hcr h f, integrable_indicator_iff (measurableSet_scaledBall r h)]
  have hfin : volume (scaledBall r h) ≠ ⊤ := by
    have h2 : scaledBall r h ⊆ Metric.closedBall 0 (r / h) := fun X hX ↦ by
      have h3 : ‖h • X‖ < r := mem_ball_zero_iff.1 hX
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at h3
      rw [mem_closedBall_zero_iff, le_div_iff₀ hh, mul_comm]
      exact h3.le
    exact ((measure_mono h2).trans_lt measure_closedBall_lt_top).ne
  have : IsFiniteMeasure (volume.restrict (scaledBall r h)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  exact (h1.restrict _).integrable one_le_two

/-- **The rescaled functions with the area density** converge in `L¹(ℝ²)`: if the rescalings of
`f_n` converge to `W` in `L¹(ℝ²)`, then so do their products with the densities `D_n(h_n X)`. -/
theorem tendsto_integral_ballDensity_mul_rescaleFn (σ : ScaleSeq S) {r C : ℝ} (hr : 0 < r)
    (hN : IsNormalRadius σ r C) {c : Cutoff} (hcr : c.r ≤ r) (p : ℕ → S)
    (E : ∀ n, Frame (σ.η n) (p n)) {f : ∀ n, WithMetric (σ.η n) → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (vol (σ.η n))) {W : E2 → ℝ} (hW : Integrable W)
    (hfW : Tendsto (fun n ↦ ∫ X, |rescaleFn (σ.η n) (p n) (E n) c (σ.h n) (f n) X - W X|) atTop
      (𝓝 0)) :
    (∀ᶠ n in atTop, Integrable fun X ↦ ballDensity (σ.η n) (p n) (E n) r (σ.h n • X) *
      rescaleFn (σ.η n) (p n) (E n) c (σ.h n) (f n) X) ∧
    Tendsto (fun n ↦ ∫ X, |ballDensity (σ.η n) (p n) (E n) r (σ.h n • X) *
      rescaleFn (σ.η n) (p n) (E n) c (σ.h n) (f n) X - W X|) atTop (𝓝 0) := by
  set D : ℕ → E2 → ℝ := fun n X ↦ ballDensity (σ.η n) (p n) (E n) r (σ.h n • X)
  set ρ : ℕ → E2 → ℝ := fun n ↦ rescaleFn (σ.η n) (p n) (E n) c (σ.h n) (f n)
  have hDm : ∀ n, Measurable (D n) := fun n ↦
    (measurable_ballDensity _ _ _ r).comp (measurable_const_smul (σ.h n))
  have hC : ∀ᶠ n in atTop, 0 ≤ C ∧ ∀ X, ‖D n X‖ ≤ C := by
    filter_upwards [hN.eventually] with n hn
    have hCp := ((hn (p n) (E n)).C_pos hr).le
    refine ⟨hCp, fun X ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (ballDensity_nonneg _ _ _ _ _)]
    simp only [ballDensity]
    by_cases hX : σ.h n • X ∈ Metric.ball (0 : E2) r
    · rw [indicator_of_mem hX]
      exact ((hn (p n) (E n)).2.2 _ hX).2.1
    · rw [indicator_of_notMem hX]; exact hCp
  have hρ : ∀ᶠ n in atTop, Integrable (ρ n) := by
    filter_upwards [hN.eventually] with n hn
    exact (hn (p n) (E n)).integrable_rescaleFn hcr (σ.h_pos n) (hf n)
  have hint : ∀ᶠ n in atTop, Integrable fun X ↦ D n X * ρ n X := by
    filter_upwards [hC, hρ] with n h1 h2
    exact h2.bdd_mul (hDm n).aestronglyMeasurable (Eventually.of_forall h1.2)
  refine ⟨hint, ?_⟩
  have h2 : Tendsto (fun n ↦ ∫ X, |(D n X - 1) * W X|) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := volume)
      (F := fun n X ↦ |(D n X - 1) * W X|) (f := fun _ ↦ 0) (fun X ↦ (C + 1) * |W X|)
      (Eventually.of_forall fun n ↦
        (((hDm n).sub_const 1).aestronglyMeasurable.mul hW.1).norm)
      (by
        filter_upwards [hC] with n h1
        refine Eventually.of_forall fun X ↦ ?_
        rw [Real.norm_eq_abs, abs_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine (abs_sub _ _).trans (add_le_add (h1.2 X) ?_)
        rw [abs_one])
      (hW.abs.const_mul _)
      (Eventually.of_forall fun X ↦ by
        have h3 : Tendsto (fun n ↦ D n X) atTop (𝓝 1) := by
          refine (hN.tendsto_areaDensity hr p E X).congr' ?_
          filter_upwards [(σ.tendsto_smul X).eventually (Metric.ball_mem_nhds 0 hr)] with n hn
          exact (indicator_of_mem hn _).symm
        simpa using ((h3.sub_const 1).mul_const (W X)).abs)
    simpa using this
  have h3 := (hfW.const_mul C).add h2
  rw [mul_zero, zero_add] at h3
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_ h3
  filter_upwards [hC, hρ, hint] with n h4 h5 h6
  have i2 : Integrable fun X ↦ |(D n X - 1) * W X| :=
    (hW.bdd_mul (c := C + 1) ((hDm n).sub_const 1).aestronglyMeasurable
      (Eventually.of_forall fun X ↦ (norm_sub_le _ _).trans (add_le_add (h4.2 X) (by simp)))).abs
  have i1 : Integrable fun X ↦ C * |ρ n X - W X| := ((h5.sub hW).abs).const_mul C
  change _ ≤ (C * ∫ X, |ρ n X - W X|) + ∫ X, |(D n X - 1) * W X|
  rw [← integral_const_mul, ← integral_add i1 i2]
  refine integral_mono (h6.sub hW).abs (i1.add i2) fun X ↦ ?_
  have h7 : D n X * ρ n X - W X = D n X * (ρ n X - W X) + (D n X - 1) * W X := by ring
  change |D n X * ρ n X - W X| ≤ C * |ρ n X - W X| + |(D n X - 1) * W X|
  rw [h7]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h4.2 X) (abs_nonneg _)

/-! ### The amplitudes -/

omit [IsClosedSurface S] in
/-- **Uniform chart bounds of order zero** give a uniform bound on every compact set. -/
theorem UnifChartBound.exists_bound {ι : Type*} {F : ι → ℝ × (Fin 3 → S) → ℂ} {P : ι → Prop}
    (hF : UnifChartBound F P) {Q : Set (ℝ × (Fin 3 → S))} (hQ : IsCompact Q) :
    ∃ C, ∀ i, P i → ∀ q ∈ Q, ‖F i q‖ ≤ C := by
  refine hQ.induction_on (p := fun Q ↦ ∃ C, ∀ i, P i → ∀ q ∈ Q, ‖F i q‖ ≤ C) ⟨0, by simp⟩
    (fun s t hst ⟨C, hC⟩ ↦ ⟨C, fun i hi q hq ↦ hC i hi q (hst hq)⟩)
    (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ ↦ ⟨max C C', fun i hi q hq ↦ hq.elim
      (fun h ↦ (hC i hi q h).trans (le_max_left _ _))
      fun h ↦ (hC' i hi q h).trans (le_max_right _ _)⟩) fun p _ ↦ ?_
  obtain ⟨K, hK, hKt, hKc⟩ := local_compact_nhds
    ((isOpen_extChartAt_target (I := ampModel) p).mem_nhds (mem_extChartAt_target p))
  obtain ⟨C, hC⟩ := hF 0 p K hKc hKt
  refine ⟨(extChartAt ampModel p).source ∩ extChartAt ampModel p ⁻¹' K,
    mem_nhdsWithin_of_mem_nhds (inter_mem (extChartAt_source_mem_nhds p)
      ((continuousAt_extChartAt p).preimage_mem_nhds hK)), C, fun i hi q hq ↦ ?_⟩
  have := hC i hi _ hq.2
  rwa [norm_iteratedFDeriv_zero, Function.comp_apply, (extChartAt ampModel p).left_inv hq.1] at this

/-- A phase `e^{i r x / y}` with real `r, x, y` has modulus one. -/
theorem norm_exp_I_mul (r x y : ℝ) : ‖Complex.exp (Complex.I * r * x / y)‖ = 1 := by
  rw [show Complex.I * r * x / y = ((r * x / y : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem continuous_exp_I_mul (x y : ℝ) :
    Continuous fun r : ℝ ↦ Complex.exp (Complex.I * r * x / y) := by fun_prop

/-- **The evaluation of the wave form** (proof of Lemma 22, item 2), with the covectors
`d_j𝒫(p) ∘ E_j` represented by vectors `ξ_j`. -/
theorem tendsto_waveFormFn_sub (σ : ScaleSeq S) (t : WaveTest) {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) {c : Cutoff} (hc : c.IsAdapted σ) {p : Fin 3 → ℕ → S} {pl : Fin 3 → S}
    (hp : ∀ j, Tendsto (p j) atTop (𝓝 (pl j)))
    (E : ∀ j n, Frame (σ.η n) (p j n)) (El : ∀ j, Frame σ.η₀ (pl j))
    (hE : ∀ j (v : E2), Tendsto (fun n ↦ (⟨p j n, E j n v⟩ : TangentBundle (𝓡 2) S)) atTop
      (𝓝 ⟨pl j, El j v⟩)) (hpl : IsShortNondeg σ.η₀ pl)
    {f : Fin 3 → ∀ n, WithMetric (σ.η n) → ℝ} (hf : ∀ j n, MemLp (f j n) 2 (vol (σ.η n)))
    (hf0 : ∀ j n y, y ∉ gball (σ.η n) (p j n) √(σ.h n) → f j n y = 0)
    {W : Fin 3 → E2 → ℝ} (hW : ∀ j, Integrable (W j))
    (hfW : ∀ j, Tendsto (fun n ↦ ∫ X, |rescaleFn (σ.η n) (p j n) (E j n) c (σ.h n) (f j n) X -
      W j X|) atTop (𝓝 0))
    {ξ : Fin 3 → E2} (hξ : ∀ j X, ⟪ξ j, X⟫_ℝ = perimDiff σ.η₀ pl j (El j X)) :
    Tendsto (fun n ↦ waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) (fun j ↦ f j n) - ∫ r in waveR,
      Complex.exp (Complex.I * r * (perim (σ.η n) (fun j ↦ p j n) - t.T) / σ.h n) *
        t.weight r * (B σ.η₀).B0 (r, pl) *
        ∏ j, fourierP (fun X ↦ (W j X : ℂ)) (-r • ξ j))
      atTop (𝓝 0) := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨r₀, C₀, hcr, hNr⟩ := hc
  have hr₀ : 0 < r₀ := c.r_pos.trans hcr
  -- the points and the phases
  set q : ℕ → (Fin 3 → E2) → Fin 3 → S := fun n Z j ↦
    normalCoord (σ.η n) (p j n) (E j n) (σ.h n • Z j)
  set P : ℕ → ℝ := fun n ↦ perim (σ.η n) (fun j ↦ p j n)
  set e : ℕ → ℝ → ℂ := fun n r ↦ Complex.exp (Complex.I * r * (P n - t.T : ℝ) / (σ.h n : ℝ))
  have he1 : ∀ n r, ‖e n r‖ = 1 := fun n r ↦ norm_exp_I_mul _ _ _
  set s : (Fin 3 → E2) → ℝ := fun Z ↦ ∑ j, ⟪ξ j, Z j⟫_ℝ
  have hs : ∀ Z, Tendsto (fun n ↦ (perim (σ.η n) (q n Z) - P n) / σ.h n) atTop (𝓝 (s Z)) := by
    intro Z
    simp only [s, hξ]
    exact tendsto_perim_sub_div σ.tendsto_η σ.h_pos σ.tendsto_h hp E El hE hpl Z
  have hqc : ∀ n, Continuous (q n) := fun n ↦ continuous_pi fun j ↦
    (continuous_normalCoord _ _ _).comp ((continuous_apply j).const_smul (σ.h n))
  -- the bounds of the amplitudes
  obtain ⟨n₀, h₀', hh₀', -, -, hBh, -, hB0⟩ := hB.uniform σ.η₀ h₀ σ.η hσ σ.tendsto_η
  have hRc : IsCompact (closure waveR) := isCompact_Icc.closure_of_subset Ioo_subset_Icc_self
  have hQ : IsCompact (closure waveR ×ˢ (univ : Set (Fin 3 → S))) := hRc.prod isCompact_univ
  obtain ⟨M₁, hM₁⟩ := hBh.exists_bound hQ
  obtain ⟨M₀, hM₀⟩ := hQ.exists_bound_of_continuousOn (hB.continuous h₀ 0).1.continuousOn
  obtain ⟨Mω, hMω⟩ := hRc.exists_bound_of_continuousOn t.smooth.continuous.continuousOn
  have hh : ∀ᶠ n in atTop, σ.h n < min h₀' 1 := (tendsto_order.1 σ.tendsto_h).2 _ (by positivity)
  have hpQ : ∀ r ∈ waveR, ∀ x : Fin 3 → S, (r, x) ∈ closure waveR ×ˢ (univ : Set (Fin 3 → S)) :=
    fun r hr x ↦ ⟨subset_closure hr, mem_univ _⟩
  -- the amplitude of the kernel
  set b : ℕ → ℝ → (Fin 3 → S) → ℂ := fun n r x ↦
    t.weight r * (B (σ.η n)).B0 (r, x) + σ.h n * (B (σ.η n)).Bh (σ.h n) (r, x)
  set A := |Mω| * (|M₀| + 1) + |M₁|
  have hA : 0 ≤ A := by positivity
  have hbA : ∀ᶠ n in atTop, ∀ r ∈ waveR, ∀ x, ‖b n r x‖ ≤ A := by
    filter_upwards [hh, eventually_ge_atTop n₀,
      Metric.tendstoUniformlyOn_iff.1 hB0 1 one_pos] with n h1 h2 h3 r hr x
    have h4 : ‖(B (σ.η n)).B0 (r, x)‖ ≤ |M₀| + 1 := by
      have h5 := h3 _ (hpQ r hr x)
      rw [dist_comm, dist_eq_norm] at h5
      have h6 := norm_le_norm_add_norm_sub' ((B (σ.η n)).B0 (r, x)) ((B σ.η₀).B0 (r, x))
      linarith [hM₀ _ (hpQ r hr x), le_abs_self M₀]
    have h5 : ‖(B (σ.η n)).Bh (σ.h n) (r, x)‖ ≤ |M₁| :=
      (hM₁ (n, σ.h n) ⟨h2, σ.h_pos n, h1.trans_le (min_le_left _ _)⟩ _ (hpQ r hr x)).trans
        (le_abs_self _)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul ((hMω r (subset_closure hr)).trans (le_abs_self _)) h4 (norm_nonneg _)
        (abs_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (σ.h_pos n)]
      calc _ ≤ 1 * |M₁| := mul_le_mul (h1.le.trans (min_le_right _ _)) h5 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  set b₀ : ℝ → ℂ := fun r ↦ t.weight r * (B σ.η₀).B0 (r, pl)
  have hb₀c : Continuous b₀ := (Complex.continuous_ofReal.comp t.smooth.continuous).mul
    ((hB.continuous h₀ 0).1.comp (continuous_id.prodMk continuous_const))
  have hb₀A : ∀ r ∈ waveR, ‖b₀ r‖ ≤ A := fun r hr ↦ by
    have h1 : ‖b₀ r‖ ≤ |Mω| * (|M₀| + 1) := by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul ((hMω r (subset_closure hr)).trans (le_abs_self _))
        ((hM₀ _ (hpQ r hr pl)).trans ((le_abs_self _).trans (by linarith))) (norm_nonneg _)
        (abs_nonneg _)
    exact h1.trans (by simp only [A]; linarith [abs_nonneg M₁])
  have hbc : ∀ n x, Continuous fun r ↦ b n r x := fun n x ↦ by
    obtain ⟨h1, h2⟩ := hB.continuous (hσ n) (σ.h n)
    exact ((Complex.continuous_ofReal.comp t.smooth.continuous).mul
      (h1.comp (continuous_id.prodMk continuous_const))).add
      (continuous_const.mul (h2.comp (continuous_id.prodMk continuous_const)))
  have hblim : ∀ Z, ∀ r ∈ waveR, Tendsto (fun n ↦ b n r (q n Z)) atTop (𝓝 (b₀ r)) := by
    intro Z r hr
    have hqZ : Tendsto (fun n ↦ q n Z) atTop (𝓝 pl) := tendsto_pi_nhds.2 fun j ↦
      tendsto_normalCoord_smul σ.tendsto_η σ.h_pos σ.tendsto_h (hp j) (E j) (Z j)
    have h1 : Tendsto (fun n ↦ (B (σ.η n)).B0 (r, q n Z)) atTop (𝓝 ((B σ.η₀).B0 (r, pl))) := by
      have h2 : Tendsto (fun n ↦ (B σ.η₀).B0 (r, q n Z)) atTop (𝓝 ((B σ.η₀).B0 (r, pl))) :=
        ((hB.continuous h₀ 0).1.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hqZ)
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hB0 (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.1 h2 (ε / 2) (half_pos hε)] with n h3 h4
      have h5 := h3 _ (hpQ r hr (q n Z))
      rw [dist_comm] at h5
      linarith [dist_triangle ((B (σ.η n)).B0 (r, q n Z)) ((B σ.η₀).B0 (r, q n Z))
        ((B σ.η₀).B0 (r, pl))]
    have h2 : Tendsto (fun n ↦ (σ.h n : ℂ) * (B (σ.η n)).Bh (σ.h n) (r, q n Z)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n ↦ σ.h n * |M₁|) ?_
        (by simpa using σ.tendsto_h.mul_const |M₁|)
      filter_upwards [hh, eventually_ge_atTop n₀] with n h3 h4
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (σ.h_pos n)]
      exact mul_le_mul_of_nonneg_left ((hM₁ (n, σ.h n) ⟨h4, σ.h_pos n,
        h3.trans_le (min_le_left _ _)⟩ _ (hpQ r hr _)).trans (le_abs_self _)) (σ.h_pos n).le
    simpa [b, b₀] using (h1.const_mul (t.weight r : ℂ)).add h2
  -- the kernels
  set k : ℕ → (Fin 3 → E2) → ℂ := fun n Z ↦
    (σ.h n : ℂ) ^ 3 * waveKernel t (σ.η n) (B (σ.η n)) (σ.h n) (q n Z)
  set k' : ℕ → (Fin 3 → E2) → ℂ := fun n Z ↦
    ∫ r in waveR, e n r * b₀ r * Complex.exp (Complex.I * r * (s Z : ℝ) / (1 : ℝ))
  have hk : ∀ n Z, k n Z = ∫ r in waveR, e n r *
      (Complex.exp (Complex.I * r * ((perim (σ.η n) (q n Z) - P n) / σ.h n : ℝ) / (1 : ℝ)) *
        b n r (q n Z)) := by
    intro n Z
    have hne : (σ.h n : ℂ) ≠ 0 := by exact_mod_cast (σ.h_pos n).ne'
    simp only [k, waveKernel]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hne), one_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only [e, b]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  have hfinR : volume waveR ≠ ⊤ := by rw [waveR, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  set M := A * volume.real waveR
  have hkM : ∀ᶠ n in atTop, ∀ Z, ‖k n Z‖ ≤ M := by
    filter_upwards [hbA] with n hn Z
    rw [hk]
    refine norm_setIntegral_le_of_norm_le_const hfinR.lt_top fun r hr ↦ ?_
    rw [norm_mul, he1, one_mul, norm_mul, norm_exp_I_mul, one_mul]
    exact hn r hr _
  have hkM' : ∀ᶠ n in atTop, ∀ Z, ‖k' n Z‖ ≤ M := Eventually.of_forall fun n Z ↦ by
    refine norm_setIntegral_le_of_norm_le_const hfinR.lt_top fun r hr ↦ ?_
    rw [norm_mul, norm_mul, he1, one_mul, norm_exp_I_mul, mul_one]
    exact hb₀A r hr
  have hec : ∀ n, Continuous (e n) := fun n ↦ continuous_exp_I_mul _ _
  have hsc : Continuous s := continuous_finsetSum _ fun j _ ↦
    (continuous_const.inner (continuous_apply j))
  have hkc : ∀ n, Continuous (k n) := fun n ↦ by
    obtain ⟨h1, h2⟩ := hB.continuous (hσ n) (σ.h n)
    exact continuous_const.mul ((continuous_waveKernel t _ _ _ h1 h2).comp (hqc n))
  have hkc' : ∀ n, Continuous (k' n) := fun n ↦ by
    simp only [k', show waveR = Ioo (1 / √3 - 0.0025) (1 / √3 + 0.0025) from rfl,
      ← integral_Icc_eq_integral_Ioo]
    refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
    refine Continuous.mul (((hec n).comp continuous_snd).mul (hb₀c.comp continuous_snd)) ?_
    have : Continuous fun x : (Fin 3 → E2) × ℝ ↦ s x.1 := hsc.comp continuous_fst
    fun_prop
  have hlim : ∀ Z, Tendsto (fun n ↦ k n Z - k' n Z) atTop (𝓝 0) := by
    intro Z
    set F : ℕ → ℝ → ℂ := fun n r ↦ e n r *
      (Complex.exp (Complex.I * r * ((perim (σ.η n) (q n Z) - P n) / σ.h n : ℝ) / (1 : ℝ)) *
        b n r (q n Z)) - e n r * b₀ r * Complex.exp (Complex.I * r * (s Z : ℝ) / (1 : ℝ))
    have hF : ∀ᶠ n in atTop, k n Z - k' n Z = ∫ r in waveR, F n r := by
      refine Eventually.of_forall fun n ↦ ?_
      rw [hk, ← integral_sub]
      · exact (((hec n).mul ((continuous_exp_I_mul _ _).mul (hbc n _))).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      · exact ((((hec n).mul hb₀c).mul (continuous_exp_I_mul _ _)).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
    refine Tendsto.congr' (hF.mono fun n hn ↦ hn.symm) ?_
    have := tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (μ := volume.restrict waveR) (F := F) (f := fun _ ↦ 0) (fun _ ↦ A + A)
      (Eventually.of_forall fun n ↦ (((hec n).mul ((continuous_exp_I_mul _ _).mul (hbc n _))).sub
        (((hec n).mul hb₀c).mul (continuous_exp_I_mul _ _))).aestronglyMeasurable)
      (by
        filter_upwards [hbA] with n hn
        refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr ↦ ?_)
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, he1, one_mul, norm_mul, norm_exp_I_mul, one_mul]
          exact hn r hr _
        · rw [norm_mul, norm_mul, he1, one_mul, norm_exp_I_mul, mul_one]
          exact hb₀A r hr)
      (integrableOn_const hfinR)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr ↦ by
        have h1 : Tendsto (fun n ↦ Complex.exp (Complex.I * r *
            ((perim (σ.η n) (q n Z) - P n) / σ.h n : ℝ) / (1 : ℝ)) * b n r (q n Z) -
            b₀ r * Complex.exp (Complex.I * r * (s Z : ℝ) / (1 : ℝ))) atTop (𝓝 0) := by
          have hcE : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * r * (x : ℝ) / (1 : ℝ)) := by
            fun_prop
          have h2 := ((hcE.tendsto _).comp (hs Z)).mul (hblim Z r hr)
          have h3 := h2.sub_const (b₀ r * Complex.exp (Complex.I * r * (s Z : ℝ) / (1 : ℝ)))
          rwa [mul_comm (Complex.exp _) (b₀ r), sub_self] at h3
        rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
        refine h1.congr fun n ↦ ?_
        simp only [F]
        rw [mul_assoc (e n r) (b₀ r), ← mul_sub, norm_mul (e n r), he1, one_mul]))
    simpa using this
  -- the functions
  set g : ℕ → Fin 3 → E2 → ℝ := fun n j X ↦ ballDensity (σ.η n) (p j n) (E j n) r₀ (σ.h n • X) *
    rescaleFn (σ.η n) (p j n) (E j n) c (σ.h n) (f j n) X
  have hg := fun j ↦ tendsto_integral_ballDensity_mul_rescaleFn σ hr₀ hNr hcr.le (p j) (E j)
    (hf j) (hW j) (hfW j)
  have hmain := tendsto_integral_kernel_prod_sub (fun n ↦ (hkc n).aestronglyMeasurable)
    (fun n ↦ (hkc' n).aestronglyMeasurable) hkM hkM' hlim (g := g)
    (eventually_all.2 fun j ↦ (hg j).1) hW fun j ↦ (hg j).2
  refine hmain.congr' ?_
  have hsq : Tendsto (fun n ↦ √(σ.h n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp σ.tendsto_h
    rwa [Real.sqrt_zero] at this
  filter_upwards [hNr.eventually, (tendsto_order.1 hsq).2 _ (half_pos c.r_pos)] with n hn hn2
  have hsr : √(σ.h n) < r₀ := by linarith [c.r_pos]
  congr 1
  · -- the change of variables
    obtain ⟨h1, h2⟩ := hB.continuous (hσ n) (σ.h n)
    have hsupp : ∀ j, ∀ y ∉ normalCoordW (σ.η n) (p j n) (E j n) '' Metric.ball 0 r₀,
        f j n y = 0 := fun j y hy ↦ hf0 j n y fun hy' ↦ hy (by
      rw [(hn (p j n) (E j n)).image_ball le_rfl]
      exact gball_mono _ _ hsr.le hy')
    rw [waveFormFn_eq_rescaled t (σ.η n) (B (σ.η n)) (σ.h_pos n) h1 h2
      (fun j ↦ hn (p j n) (E j n)) (fun j ↦ hf j n) hsupp]
    refine integral_congr_ae (Eventually.of_forall fun Z ↦ ?_)
    have h3 : ∀ j, σ.h n ^ 2 * ballDensity (σ.η n) (p j n) (E j n) r₀ (σ.h n • Z j) *
        f j n (normalCoordW (σ.η n) (p j n) (E j n) (σ.h n • Z j)) = σ.h n * g n j (Z j) := by
      intro j
      simp only [g, rescaleFn]
      by_cases hX : σ.h n • Z j ∈ Metric.ball (0 : E2) r₀
      · by_cases hX2 : ‖σ.h n • Z j‖ < √(σ.h n)
        · rw [c.eq_one _ (mem_ball_zero_iff.2 (hX2.trans hn2))]
          ring
        · rw [hf0 j n _ fun h' ↦ hX2 (by
            rw [← (hn (p j n) (E j n)).gdist_normalCoord hX]; exact h')]
          ring
      · rw [ballDensity, indicator_of_notMem hX]
        ring
    simp only [h3, k]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · -- the Fourier transforms
    have hFW : ∀ r : ℝ, ∏ j, fourierP (fun X ↦ (W j X : ℂ)) (-r • ξ j) =
        ∫ Z : Fin 3 → E2, Complex.exp (Complex.I * r * (s Z : ℝ) / (1 : ℝ)) *
          ∏ j, (W j (Z j) : ℂ) ∂(Measure.pi fun _ ↦ volume) := by
      intro r
      have h1 : ∀ j, fourierP (fun X ↦ (W j X : ℂ)) (-r • ξ j) =
          ∫ X, Complex.exp (Complex.I * r * (⟪ξ j, X⟫_ℝ : ℝ)) * (W j X : ℂ) := fun j ↦ by
        rw [fourierP, Real.fourier_eq']
        refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
        simp only [smul_eq_mul, inner_smul_right, real_inner_comm X (ξ j)]
        congr 2
        push_cast
        have := Real.pi_ne_zero
        field_simp
      simp only [h1]
      rw [← integral_fintype_prod_eq_prod
        (fun j X ↦ Complex.exp (Complex.I * r * (⟪ξ j, X⟫_ℝ : ℝ)) * (W j X : ℂ))]
      refine integral_congr_ae (Eventually.of_forall fun Z ↦ ?_)
      simp only [Finset.prod_mul_distrib]
      rw [← Complex.exp_sum, ← Finset.mul_sum]
      simp only [s, Complex.ofReal_sum, Complex.ofReal_one, div_one]
    simp only [hFW, k', ← integral_mul_const, ← integral_const_mul]
    rw [integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      refine integral_congr_ae (Eventually.of_forall fun Z ↦ ?_)
      simp only [e, b₀, P]
      push_cast
      ring
    · have hWp : Integrable (fun Z : Fin 3 → E2 ↦ ∏ j, (W j (Z j) : ℂ))
          (Measure.pi fun _ ↦ volume) :=
        Integrable.fintype_prod (f := fun j X ↦ (W j X : ℂ)) fun j ↦ (hW j).ofReal
      have hone : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict waveR) :=
        integrableOn_const hfinR
      have h1 := hWp.mul_prod hone
      refine (h1.bdd_mul (c := A) (f := fun x : (Fin 3 → E2) × ℝ ↦ e n x.2 * b₀ x.2 *
        Complex.exp (Complex.I * x.2 * (s x.1 : ℝ) / (1 : ℝ))) ?_ ?_).congr
        (Eventually.of_forall fun x ↦ by simp [Function.uncurry])
      · refine Continuous.aestronglyMeasurable ?_
        refine Continuous.mul (((hec n).comp continuous_snd).mul (hb₀c.comp continuous_snd)) ?_
        have : Continuous fun x : (Fin 3 → E2) × ℝ ↦ s x.1 := hsc.comp continuous_fst
        fun_prop
      · have h2 : ∀ᵐ x ∂((Measure.pi fun _ : Fin 3 ↦ (volume : Measure E2)).prod
            (volume.restrict waveR)), x.2 ∈ waveR :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
        filter_upwards [h2] with x hx
        rw [norm_mul, norm_mul, he1, one_mul, norm_exp_I_mul, mul_one]
        exact hb₀A _ hx

end HearSurface
