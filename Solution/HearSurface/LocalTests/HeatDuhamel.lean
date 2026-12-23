module

public import Solution.HearSurface.Kernels.EigenSeries
public import Solution.HearSurface.Kernels.Duhamel
public import Solution.HearSurface.LocalTests.HeatChain
public import Solution.HearSurface.LocalTests.TraceBound

/-!
# The error of an approximate solution of the heat equation

If `∂_τ W = -z P W + R` on `[0, s]`, then `W(s) - e^{-zsP} W(0)` is at most the supremum of `R` times
a bound of the rows of the heat kernels (`norm_sub_heatU_le`). The equation is needed only for the
coefficients on the eigenfunctions.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- Bounds of the eigenfunctions with a convergent weighted sum. -/
def EigSummable (g : Metric X) : Prop :=
  ∃ (m : ℕ) (M : ℕ → ℝ), (∀ k x, |eigenfunction g k x| ≤ M k) ∧
    Summable fun k ↦ (1 + eigenvalue g k)⁻¹ ^ m * M k

theorem IsBackground.eigSummable {ι : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ}
    (hβ : IsBackground σ β h) (i : ι) : EigSummable (β i) := by
  obtain ⟨m, n, hn⟩ := exists_tsum_eigenfunction_bound (X := X) (σ := σ)
  obtain ⟨C, M, hM⟩ := hn β h (hβ.mono (by exact_mod_cast le_top))
  exact ⟨m, M i, (hM i).1, (hM i).2.1⟩

/-- The series of the coefficients of a smooth function converges. -/
theorem EigSummable.summable_smooth {g : Metric X} {m : ℕ} {M : ℕ → ℝ}
    (hM : ∀ k x, |eigenfunction g k x| ≤ M k)
    (hs : Summable fun k ↦ (1 + eigenvalue g k)⁻¹ ^ m * M k) {f : X → ℂ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : WithMetric g ↦ f x.ofWithMetric) :
    Summable fun k ↦ ‖eigCoeff g f k‖ * M k := by
  have hM0 : ∀ i, 0 ≤ M i := fun i ↦ (abs_nonneg _).trans (hM i (Classical.arbitrary _))
  obtain ⟨C, hC0, hC⟩ := exists_abs_eigenfn_le g
  set F := (oneAddLapC g)^[m + 1] fun x : WithMetric g ↦ f x.ofWithMetric
  have hF : Continuous F := (contMDiff_oneAddLapC_iterate g hf (m + 1)).continuous
  have hFi : Integrable F (vol g) := integrable_of_continuous g hF
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (hM0 k)) (fun k ↦ ?_)
    (hs.mul_left (C * ∫ x, ‖F x‖ ∂(vol g)))
  have h1 : 0 < 1 + eigenvalue g k := by linarith [eigenvalue_nonneg g k]
  have h2 := integral_oneAddLapC_iterate_mul_eigenfunction g hf (m + 1) k
  have h3 : ‖∫ x, F x * (eigenfunction g k x : ℂ) ∂(vol g)‖ ≤
      (C * (1 + eigenvalue g k)) * ∫ x, ‖F x‖ ∂(vol g) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hFi.norm.const_mul _) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, mul_comm, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hC (eigenbasis g) k x) (norm_nonneg _)
  have h4 : ‖eigCoeff g f k‖ ≤ C * (∫ x, ‖F x‖ ∂(vol g)) * (1 + eigenvalue g k)⁻¹ ^ m := by
    rw [h2, norm_mul, norm_pow] at h3
    have h5 : ‖(1 + eigenvalue g k : ℂ)‖ = 1 + eigenvalue g k := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg h1.le]
    rw [h5, pow_succ] at h3
    change (1 + eigenvalue g k) ^ m * (1 + eigenvalue g k) * ‖eigCoeff g f k‖ ≤ _ at h3
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ h1
    linarith
  calc _ ≤ C * (∫ x, ‖F x‖ ∂(vol g)) * (1 + eigenvalue g k)⁻¹ ^ m * M k :=
        mul_le_mul_of_nonneg_right h4 (hM0 k)
    _ = _ := by ring

/-- **The heat semigroup is continuous at the time zero** on smooth functions. -/
theorem tendsto_heatU_zero {g : Metric X} (hg : EigSummable g) {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z.re = 1 / 2) {f : X → ℂ} (hfc : Continuous f)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : WithMetric g ↦ f x.ofWithMetric) (x : X) :
    Tendsto (fun s ↦ heatU g h z s f x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨m, M, hM, hs⟩ := hg
  have hsum := EigSummable.summable_smooth hM hs hf
  have h1 := hasSum_eigCoeff g hfc hM hsum x
  rw [← h1.tsum_eq]
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∑' k, heatFn z s (h ^ 2 * eigenvalue g k) * eigCoeff g f k *
      (eigenfunction g k (toW g x) : ℂ) = heatU g h z s f x := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hasSum_heatU g hh hz hs hfc x).tsum_eq
  refine Tendsto.congr' h2 ?_
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ ‖eigCoeff g f k‖ * M k) hsum
    (fun k ↦ ?_) ?_
  · have h3 : Continuous fun s : ℝ ↦ heatFn z s (h ^ 2 * eigenvalue g k) := by
      unfold heatFn; fun_prop
    have h4 : heatFn z 0 (h ^ 2 * eigenvalue g k) = 1 := by simp [heatFn]
    have h5 := ((h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul_const
      (eigCoeff g f k) |>.mul_const (eigenfunction g k (toW g x) : ℂ)
    rwa [h4, one_mul] at h5
  · filter_upwards [self_mem_nhdsWithin] with s hs k
    have hs' : (0 : ℝ) < s := hs
    rw [norm_mul, norm_mul, Complex.norm_real]
    have h3 : ‖heatFn z s (h ^ 2 * eigenvalue g k)‖ ≤ 1 :=
      norm_heatFn_le_one (by rw [hz]; norm_num) hs'.le
        (mul_nonneg (sq_nonneg h) (eigenvalue_nonneg g k))
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) h3) (hM k _) (norm_nonneg _)
      (norm_nonneg _)

/-- **Duhamel's bound.** If the coefficients of `W` solve `∂_τ W = -z P W + R` on `[0, s]` with
`|R| ≤ A`, then `|W(s) - e^{-zsP} W(0)| ≤ A Rw`, for a bound `Rw` of the rows of the heat
kernels. -/
theorem norm_sub_heatU_le {g : Metric X} (hg : EigSummable g) {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z.re = 1 / 2) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {W R : ℝ → X → ℂ}
    (hW : Continuous fun p : ℝ × X ↦ W p.1 p.2) (hR : Continuous fun p : ℝ × X ↦ R p.1 p.2)
    (hWs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : WithMetric g ↦ W s x.ofWithMetric)
    (hd : ∀ k, ∀ τ ∈ Icc 0 s, HasDerivAt (fun τ ↦ eigCoeff g (W τ) k)
      (eigCoeff g (R τ) k - z * (h ^ 2 * eigenvalue g k : ℝ) * eigCoeff g (W τ) k) τ)
    {A Rw : ℝ} (hA0 : 0 ≤ A) (hA : ∀ τ ∈ Icc 0 s, ∀ x, ‖R τ x‖ ≤ A)
    (hRw : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : X,
      ∫ y : WithMetric g, ‖kerP g h (heatFn z t) x y.ofWithMetric‖ ∂(vol g) ≤ Rw) (x : X) :
    ‖W s x - heatU g h z s (W 0) x‖ ≤ A * Rw := by
  have : CompactSpace X := inferInstance
  have hWc : ∀ τ, Continuous (W τ) := fun τ ↦ hW.comp (continuous_const.prodMk continuous_id)
  have hRc : ∀ τ, Continuous (R τ) := fun τ ↦ hR.comp (continuous_const.prodMk continuous_id)
  have hRw0 : 0 ≤ Rw := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hRw 1 ⟨one_pos, le_rfl⟩ x)
  have hs0 := hs.1
  -- the bound at the time `s - ε`
  have key : ∀ ε ∈ Ioo 0 s, ‖heatU g h z ε (W (s - ε)) x - heatU g h z s (W 0) x‖ ≤ A * Rw := by
    intro ε hε
    set u := s - ε with hu
    have hu0 : 0 < u := by have := hε.2; linarith
    have hus : u ≤ s := by have := hε.1; linarith
    set F : ℕ → ℝ → ℂ := fun k τ ↦ heatFn z (s - τ) (h ^ 2 * eigenvalue g k) *
      eigCoeff g (R τ) k * (eigenfunction g k (toW g x) : ℂ)
    have hRcoef : ∀ k, Continuous fun τ ↦ eigCoeff g (R τ) k := fun k ↦ by
      have h1 : Continuous fun q : ℝ × WithMetric g ↦
          R q.1 q.2.ofWithMetric * (eigenfunction g k q.2 : ℂ) :=
        (hR.comp (f := fun q : ℝ × WithMetric g ↦ (q.1, q.2.ofWithMetric))
          (continuous_fst.prodMk (WithMetric.continuous_ofWithMetric.comp continuous_snd))).mul
          (((continuous_eigenfunctionC g k).withMetric g).comp continuous_snd)
      have h2 := continuous_parametric_integral_of_continuous (μ := vol g)
        (f := fun (τ : ℝ) (y : WithMetric g) ↦
          R τ y.ofWithMetric * (eigenfunction g k y : ℂ)) h1 isCompact_univ
      exact h2.congr fun τ ↦ by simp only [Measure.restrict_univ, eigCoeff]
    have hheatc : ∀ k, Continuous fun τ : ℝ ↦ heatFn z (s - τ) (h ^ 2 * eigenvalue g k) := fun k ↦ by
      unfold heatFn; fun_prop
    have hFc : ∀ k, Continuous (F k) := fun k ↦ ((hheatc k).mul (hRcoef k)).mul continuous_const
    -- the coefficients of the difference
    have hcoef : ∀ k, heatFn z ε (h ^ 2 * eigenvalue g k) * eigCoeff g (W u) k *
        (eigenfunction g k (toW g x) : ℂ) - heatFn z s (h ^ 2 * eigenvalue g k) *
          eigCoeff g (W 0) k * (eigenfunction g k (toW g x) : ℂ) = ∫ τ in Icc 0 u, F k τ := by
      intro k
      set a : ℂ := z * (h ^ 2 * eigenvalue g k : ℝ)
      have hη := eq_exp_mul_add_integral_of_hasDerivAt (η := fun τ ↦ eigCoeff g (W τ) k)
        (ε := fun τ ↦ eigCoeff g (R τ) k) (a := a) (η₀ := eigCoeff g (W 0) k) hu0
        (fun v hv ↦ hd k v ⟨hv.1.le, hv.2.trans hus⟩)
        (((hd k 0 ⟨le_rfl, hs0.le⟩).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
        ((hRcoef k).intervalIntegrable _ _)
      have e : ∀ t : ℝ, heatFn z t (h ^ 2 * eigenvalue g k) = Complex.exp (-(a * t)) := fun t ↦ by
        simp only [heatFn, a]; congr 1; push_cast; ring
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu0.le]
      rw [hη]
      simp only [F, e]
      rw [mul_add, add_mul, ← mul_assoc, ← Complex.exp_add,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
      have e1 : -(a * ε) + -(a * u) = -(a * s) := by rw [hu]; push_cast; ring
      rw [e1, add_sub_cancel_left]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [← mul_assoc, ← Complex.exp_add]
      congr 3
      rw [hu]; push_cast; ring
    have h1 := (hasSum_heatU g hh hz hε.1 (hWc u) x).sub (hasSum_heatU g hh hz hs0 (hWc 0) x)
    simp only [hcoef] at h1
    -- the series of the integrands
    obtain ⟨C, hC0, hC⟩ := exists_abs_eigenfn_le g
    set b : ℕ → ℝ := fun k ↦ (A * (vol g).real univ) *
      (C ^ 2 * ‖heatFn z ε (h ^ 2 * eigenvalue g k) * ((1 + eigenvalue g k : ℝ) : ℂ) ^ 2‖)
    have hbs : Summable b :=
      (summable_kernel_bound g (fastDecay_heat (h := h) hz hε.1 hh) C).mul_left _
    have hFb : ∀ k, ∀ τ ∈ Icc 0 u, ‖F k τ‖ ≤ b k := by
      intro k τ hτ
      have hl := eigenvalue_nonneg g k
      have h2 : ‖eigCoeff g (R τ) k‖ ≤ A * (C * (1 + eigenvalue g k)) * (vol g).real univ := by
        refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun y ↦ ?_)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hA τ ⟨hτ.1, hτ.2.trans hus⟩ _) (hC (eigenbasis g) k y) (norm_nonneg _) hA0
      have h3 : ‖heatFn z (s - τ) (h ^ 2 * eigenvalue g k)‖ ≤
          ‖heatFn z ε (h ^ 2 * eigenvalue g k)‖ := by
        have e : s - τ = ε + (u - τ) := by rw [hu]; ring
        rw [e, heatFn_add, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_heatFn_le_one (by rw [hz]; norm_num)
          (by linarith [hτ.2]) (mul_nonneg (sq_nonneg h) hl))
      simp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real]
      calc _ ≤ ‖heatFn z ε (h ^ 2 * eigenvalue g k)‖ *
            (A * (C * (1 + eigenvalue g k)) * (vol g).real univ) * (C * (1 + eigenvalue g k)) :=
            mul_le_mul (mul_le_mul h3 h2 (norm_nonneg _) (norm_nonneg _)) (hC (eigenbasis g) k _)
              (abs_nonneg _) (by positivity)
        _ = b k := by
            simp only [b]
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; ring
    have hvol : volume.real (Icc 0 u) = u := by simp [Real.volume_real_Icc_of_le hu0.le]
    have hFi : ∀ k, Integrable (F k) (volume.restrict (Icc 0 u)) := fun k ↦
      (hFc k).continuousOn.integrableOn_compact isCompact_Icc
    have hsn : Summable fun k ↦ ∫ τ in Icc 0 u, ‖F k τ‖ := by
      refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (hbs.mul_right u)
      calc _ ≤ ∫ τ in Icc 0 u, b k := by
            refine integral_mono_ae (hFi k).norm (integrable_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using hFb k τ hτ
        _ = _ := by rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
    have h2 := hasSum_integral_of_summable_integral_norm hFi hsn
    rw [h1.unique h2]
    have h3 : ∀ τ ∈ Icc 0 u, ‖∑' k, F k τ‖ ≤ A * Rw := by
      intro τ hτ
      have hpos : 0 < s - τ := by have := hτ.2; have := hε.1; linarith
      rw [(hasSum_heatU g hh hz hpos (hRc τ) x).tsum_eq]
      exact norm_heatU_le g hh hz hpos x hA0 (hRw _ ⟨hpos, by linarith [hτ.1, hs.2]⟩ x)
        (hA τ ⟨hτ.1, hτ.2.trans hus⟩)
    refine (norm_setIntegral_le_of_norm_le_const (by simp) h3).trans ?_
    rw [hvol]
    exact mul_le_of_le_one_right (mul_nonneg hA0 hRw0) (hus.trans hs.2)
  -- the limit `ε → 0`
  have hlim : Tendsto (fun ε ↦ heatU g h z ε (W (s - ε)) x) (𝓝[>] 0) (𝓝 (W s x)) := by
    have h1 := tendsto_heatU_zero hg hh hz (hWc s) hWs x
    have h2 : Tendsto (fun ε ↦ heatU g h z ε (W (s - ε)) x - heatU g h z ε (W s) x) (𝓝[>] 0)
        (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      set δ' := δ / (2 * (Rw + 1))
      have hδ' : 0 < δ' := by positivity
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set X), dist (W (s - ε) y) (W s y) < δ' := by
        have hc : Continuous fun p : ℝ × X ↦ dist (W (s - p.1) p.2) (W s p.2) :=
          (hW.comp (f := fun p : ℝ × X ↦ (s - p.1, p.2)) (by fun_prop)).dist
            ((hWc s).comp continuous_snd)
        refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ ↦ ?_
        exact (hc.tendsto (0, y)).eventually_lt_const (by simpa using hδ')
      filter_upwards [nhdsWithin_le_nhds h3, Ioo_mem_nhdsGT one_pos] with ε hε hε1
      have e : heatU g h z ε (W (s - ε)) x - heatU g h z ε (W s) x =
          heatU g h z ε (fun y ↦ W (s - ε) y - W s y) x := by
        simp only [heatU]
        rw [← integral_sub]
        · exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)
        · exact ((continuous_kerP_right g hh hz hε1.1 x).mul (hWc _)).integrable_vol g
        · exact ((continuous_kerP_right g hh hz hε1.1 x).mul (hWc _)).integrable_vol g
      rw [dist_zero_right, e]
      have h5 := norm_heatU_le g hh hz hε1.1 x hδ'.le (hRw _ ⟨hε1.1, hε1.2.le⟩ x)
        (f := fun y ↦ W (s - ε) y - W s y) fun y ↦ by
          have := hε y (mem_univ y)
          rw [dist_eq_norm] at this
          exact this.le
      refine h5.trans_lt ?_
      have h6 : δ' * Rw ≤ δ / 2 := by
        simp only [δ']
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      linarith
    have := h2.add h1
    simpa using this
  refine le_of_tendsto ((hlim.sub_const _).norm) ?_
  filter_upwards [Ioo_mem_nhdsGT hs0] with ε hε using key ε hε

end HearSurface
