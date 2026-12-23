module

public import Solution.HearSurface.Comparison
public import Solution.HearSurface.Wave.PerimShell
public import Solution.HearSurface.Wave.Oscillatory
public import Solution.HearSurface.Wave.Schur
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Uniform bounds of the wave kernel

* `HearSurface.exists_norm_iteratedDeriv_le_of_unifChartBound`: uniform bounds in charts bound the
  derivatives in the variable `r` uniformly in the triangle.
* `HearSurface.exists_norm_waveKernel_le`: `|K| ≤ C h⁻³ (1 + |𝒫 - T|/h)⁻²`, by integration by parts.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function Module MeasureTheory
open scoped Manifold ContDiff TauCeti.MetricCInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The derivatives of a slice `s ↦ g (s, χ)` are bounded by the derivatives of `g`. -/
theorem norm_iteratedDeriv_slice_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ × E → F} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {r : ℝ} {χ : E} (hr : (r, χ) ∈ U) (k : ℕ) :
    ‖iteratedDeriv k (fun s ↦ g (s, χ)) r‖ ≤ ‖iteratedFDeriv ℝ k g (r, χ)‖ := by
  set f : ℝ × E → F := fun q ↦ g (q + (0, χ)) with hf
  set V : Set (ℝ × E) := (fun q ↦ q + (0, χ)) ⁻¹' U with hV
  have hVo : IsOpen V := hU.preimage (by fun_prop)
  have hfs : ContDiffOn ℝ ∞ f V := hg.comp (by fun_prop) fun q hq ↦ hq
  set ℓ : ℝ →L[ℝ] ℝ × E := ContinuousLinearMap.inl ℝ ℝ E
  have hWo : IsOpen (ℓ ⁻¹' V) := hVo.preimage ℓ.continuous
  have hrV : ℓ r ∈ V := by simpa [hV, ℓ] using hr
  have h1 := ℓ.iteratedFDerivWithin_comp_right (i := k) hfs hVo.uniqueDiffOn hWo.uniqueDiffOn hrV
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hWo hrV, iteratedFDerivWithin_of_isOpen k hVo hrV] at h1
  have h2 : iteratedFDeriv ℝ k f (ℓ r) = iteratedFDeriv ℝ k g (r, χ) := by
    rw [hf, iteratedFDeriv_comp_add_right]
    simp [ℓ]
  have h3 : (fun s ↦ g (s, χ)) = f ∘ ℓ := by funext s; simp [hf, ℓ]
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h3, h1, h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ ℝ E)

/-- **Uniform bounds in charts bound the derivatives in `r`.** -/
theorem exists_norm_iteratedDeriv_le_of_unifChartBound {ι : Type*}
    {F : ι → ℝ × (Fin 3 → S) → ℂ} {P : ι → Prop} (hF : UnifChartBound F P)
    (hs : ∀ i, P i → ContMDiff ampModel 𝓘(ℝ, ℂ) ∞ (F i)) (k : ℕ) {I : Set ℝ} (hI : IsCompact I) :
    ∃ M, ∀ i, P i → ∀ r ∈ I, ∀ x, ‖iteratedDeriv k (fun s ↦ F i (s, x)) r‖ ≤ M := by
  have hloc : ∀ p : ℝ × (Fin 3 → S), ∃ V ∈ 𝓝 p, ∃ M, ∀ i, P i → ∀ q ∈ V,
      ‖iteratedDeriv k (fun s ↦ F i (s, q.2)) q.1‖ ≤ M := by
    intro p
    set φ := extChartAt ampModel p
    obtain ⟨ρ, hρ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (extChartAt_target_mem_nhds (I := ampModel) p)
    obtain ⟨M, hM⟩ := hF k p _ (isCompact_closedBall _ ρ) hb
    refine ⟨φ.source ∩ φ ⁻¹' Metric.closedBall (φ p) ρ,
      inter_mem (extChartAt_source_mem_nhds (I := ampModel) p)
        ((continuousAt_extChartAt (I := ampModel) p).preimage_mem_nhds
          (Metric.closedBall_mem_nhds _ hρ)), M, fun i hi q hq ↦ ?_⟩
    have hφ : ∀ s, φ (s, q.2) = (s, (φ q).2) := fun s ↦ rfl
    have h1 : (fun s ↦ F i (s, q.2)) =ᶠ[𝓝 q.1]
        fun s ↦ (F i ∘ φ.symm) (s, (φ q).2) := by
      have h2 : ∀ᶠ s in 𝓝 q.1, (s, q.2) ∈ φ.source :=
        (Continuous.tendsto (by fun_prop : Continuous fun s : ℝ ↦ (s, q.2)) q.1).eventually
          ((isOpen_extChartAt_source (I := ampModel) p).mem_nhds hq.1)
      filter_upwards [h2] with s hs
      rw [← hφ, comp_apply, φ.left_inv hs]
    have h3 : iteratedDeriv k (fun s ↦ F i (s, q.2)) q.1 =
        iteratedDeriv k (fun s ↦ (F i ∘ φ.symm) (s, (φ q).2)) q.1 :=
      h1.iteratedDeriv_eq k
    rw [h3]
    have hgs : ContDiffOn ℝ ∞ (F i ∘ φ.symm) φ.target :=
      ((hs i hi).comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := ampModel) p)).contDiffOn
    exact (norm_iteratedDeriv_slice_le (isOpen_extChartAt_target (I := ampModel) p) hgs
      (r := q.1) (χ := (φ q).2) (φ.map_source hq.1) k).trans (hM i hi _ hq.2)
  choose V hV M hM using hloc
  obtain ⟨t, -, ht⟩ := (hI.prod (isCompact_univ (X := Fin 3 → S))).elim_nhds_subcover V
    fun p _ ↦ hV p
  obtain ⟨B, hB⟩ := (t.image M).bddAbove
  refine ⟨B, fun i hi r hr x ↦ ?_⟩
  obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 (ht (mk_mem_prod hr (mem_univ x)))
  exact (hM p i hi _ hq).trans (hB (Finset.mem_coe.2 (Finset.mem_image_of_mem M hp)))

/-- **The pointwise bound of the wave kernel.** Let the smooth amplitudes `B i` have uniform bounds in
charts at the scales `h ∈ (0, h₀)`, and let the `r`-supports of `B_h` lie in the support of `ω`. Then
`|K(x)| ≤ C h⁻³ (1 + |𝒫(x) - T|/h)⁻²`, with one constant for all `i` and `h`. -/
theorem exists_norm_waveKernel_le (t : WaveTest) {ι : Type*} (η : ι → Metric S)
    (B : ι → WaveAmplitude S) {P : ι → Prop} {h₀ : ℝ}
    (hs0 : ∀ i, P i → ContMDiff ampModel 𝓘(ℝ, ℂ) ∞ (B i).B0)
    (hs1 : ∀ i, P i → ∀ h, ContMDiff ampModel 𝓘(ℝ, ℂ) ∞ ((B i).Bh h))
    (hr : ∀ i, P i → ∀ h r x, r ∉ tsupport t.weight → (B i).Bh h (r, x) = 0)
    (hb0 : UnifChartBound (fun i ↦ (B i).B0) P)
    (hb1 : UnifChartBound (fun q : ι × ℝ ↦ (B q.1).Bh q.2) (fun q ↦ P q.1 ∧ q.2 ∈ Ioo 0 h₀)) :
    ∃ C, 0 ≤ C ∧ ∀ i, P i → ∀ h ∈ Ioo 0 h₀, ∀ x,
      ‖waveKernel t (η i) (B i) h x‖ ≤ C * (h ^ 3)⁻¹ * (1 + |perim (η i) x - t.T| / h)⁻¹ ^ 2 := by
  set I : Set ℝ := Icc (1 / √3 - 0.0025) (1 / √3 + 0.0025) with hI
  choose M0 hM0 using fun k ↦ exists_norm_iteratedDeriv_le_of_unifChartBound hb0 hs0 k
    (I := I) isCompact_Icc
  choose M1 hM1 using fun k ↦ exists_norm_iteratedDeriv_le_of_unifChartBound hb1
    (fun q hq ↦ hs1 q.1 hq.1 q.2) k (I := I) isCompact_Icc
  have hws : ContDiff ℝ ∞ fun r ↦ (t.weight r : ℂ) := Complex.ofRealCLM.contDiff.comp t.smooth
  choose W hW using fun k ↦ (isCompact_Icc (a := (1 / √3 - 0.0025 : ℝ))
    (b := 1 / √3 + 0.0025)).exists_bound_of_continuousOn
      ((contDiff_infty.1 hws k).continuous_iteratedDeriv k le_rfl).continuousOn
  set M := ∑ k ∈ Finset.range 3, (|M0 k| + |M1 k| + |W k|) with hM
  have hle : ∀ k < 3, M0 k ≤ M ∧ M1 k ≤ M ∧ W k ≤ M := by
    intro k hk
    have h1 := Finset.single_le_sum (f := fun k ↦ |M0 k| + |M1 k| + |W k|)
      (fun k _ ↦ by positivity) (Finset.mem_range.2 hk)
    have h2 := le_abs_self (M0 k)
    have h3 := le_abs_self (M1 k)
    have h4 := le_abs_self (W k)
    have := abs_nonneg (M0 k)
    have := abs_nonneg (M1 k)
    have := abs_nonneg (W k)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hM' : 0 ≤ M := by positivity
  set N := 4 * (M * M) + |h₀| * M with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨4 * 0.005 * N, by positivity, fun i hi h hh x ↦ ?_⟩
  set f : ℝ → ℂ := fun r ↦ (B i).B0 (r, x)
  set g : ℝ → ℂ := fun r ↦ (B i).Bh h (r, x)
  have hx : ContMDiff 𝓘(ℝ) ampModel ∞ (fun r : ℝ ↦ (r, x)) := contMDiff_id.prodMk contMDiff_const
  have hf : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 ((hs0 i hi).comp hx)
  have hg : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 ((hs1 i hi h).comp hx)
  set u : ℝ → ℂ := fun r ↦ (t.weight r : ℂ)
  set A : ℝ → ℂ := fun r ↦ u r * f r + h * g r with hA
  have hAs : ContDiff ℝ ∞ A := (hws.mul hf).add (contDiff_const.mul hg)
  have hout : ∀ r ∉ waveR, A =ᶠ[𝓝 r] fun _ ↦ 0 := by
    intro r hrn
    have h1 : r ∉ tsupport t.weight := fun h ↦ hrn (t.tsupport_subset h)
    filter_upwards [(isClosed_tsupport t.weight).isOpen_compl.mem_nhds h1] with s hs
    have h2 : t.weight s = 0 := image_eq_zero_of_notMem_tsupport hs
    simp [hA, u, g, h2, hr i hi h s x hs]
  have hd : ∀ m, m = 0 ∨ m = 2 → ∀ r, ‖iteratedDeriv m A r‖ ≤ N := by
    intro m hm r
    by_cases hrI : r ∈ waveR
    swap
    · rw [(hout r hrI).iteratedDeriv_eq m]
      rcases hm with rfl | rfl <;> simp [hN0]
    have hrI' : r ∈ I := Ioo_subset_Icc_self hrI
    have hm3 : m < 3 := by omega
    have e1 : iteratedDeriv m A r =
        iteratedDeriv m (fun r ↦ u r * f r) r + iteratedDeriv m (fun r ↦ (h : ℂ) * g r) r :=
      iteratedDeriv_fun_add ((contDiff_infty.1 (hws.mul hf) m).contDiffAt)
        ((contDiff_infty.1 (contDiff_const.mul hg) m).contDiffAt)
    have e2 : ‖iteratedDeriv m (fun r ↦ u r * f r) r‖ ≤ 4 * (M * M) := by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (norm_iteratedFDeriv_mul_le (N := ∞) hws hf r (by exact_mod_cast le_top)).trans ?_
      calc _ ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (M * M) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk3 : k < 3 := by have := Finset.mem_range.1 hk; omega
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            exact mul_le_mul ((hW k r hrI').trans (hle k hk3).2.2)
              ((hM0 (m - k) i hi r hrI' x).trans (hle (m - k) (by omega)).1) (norm_nonneg _) hM'
        _ = 2 ^ m * (M * M) := by
            rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose m
        _ ≤ 4 * (M * M) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rcases hm with rfl | rfl <;> norm_num
    have e3 : ‖iteratedDeriv m (fun r ↦ (h : ℂ) * g r) r‖ ≤ |h₀| * M := by
      rw [iteratedDeriv_const_mul_field, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.1.le]
      exact mul_le_mul (hh.2.le.trans (le_abs_self _))
        ((hM1 m (i, h) ⟨hi, hh⟩ r hrI' x).trans (hle m hm3).2.1) (norm_nonneg _) (abs_nonneg _)
    rw [e1]
    exact (norm_add_le _ _).trans (add_le_add e2 e3)
  have hmain := norm_integral_exp_mul_le (contDiff_infty.1 hAs 2) (M := N)
    (by linarith : (1 / √3 - 0.0025 : ℝ) ≤ 1 / √3 + 0.0025)
    (fun r hr ↦ (hout r fun h ↦ hr (Ioo_subset_Icc_self h)).self_of_nhds)
    (fun r ↦ hd 0 (.inl rfl) r) (hd 2 (.inr rfl)) ((perim (η i) x - t.T) / h)
  have hker : waveKernel t (η i) (B i) h x =
      ((h : ℂ) ^ 3)⁻¹ * ∫ r, oscExp ((perim (η i) x - t.T) / h) r * A r := by
    have hfun : ∀ r : ℝ, Complex.exp (Complex.I * r * (perim (η i) x - t.T) / h) *
        (t.weight r * (B i).B0 (r, x) + h * (B i).Bh h (r, x)) =
        oscExp ((perim (η i) x - t.T) / h) r * A r := fun r ↦ by
      simp only [oscExp, hA, u, f, g]
      congr 2
      push_cast; ring
    rw [waveKernel]
    simp only [hfun]
    congr 1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
      rw [(hout r hr).self_of_nhds, mul_zero]
  rw [hker, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.1.le]
  refine (mul_le_mul_of_nonneg_left hmain (by have := hh.1; positivity)).trans_eq ?_
  rw [abs_div, abs_of_pos hh.1]
  ring

end HearSurface
