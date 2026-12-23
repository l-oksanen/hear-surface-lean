module

public import Solution.HearSurface.Kernels.EuclidDecay
public import Solution.HearSurface.Wave.UniformExpansion

/-!
# The approximate propagator of one edge

* `approxKernel_propFn_eq`: the approximate kernel (18) of the propagator is an integral over the
  momentum `ξ`, with the phase `Z · ξ - t |ξ|²` and the amplitudes of the propagator.
* `WaveAtlas.wBd_propSpatial`: the bounds of the spatial factors of the amplitudes in the charts of
  the atlas.
* `wBd_propSymbol`: the bounds of the symbols.
* `WaveAtlas.exists_norm_propKernel_le`: the propagator and the approximate kernel are bounded by a
  power of `h⁻¹`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### The integral over the momentum -/

/-- The derivatives of the propagator multiplier. -/
theorem iteratedDeriv_propFn {Ξ : ℝ → ℂ} (hΞ : ContDiff ℝ ∞ Ξ) (h t : ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (propFn Ξ h t) x = Complex.exp (-(Complex.I * t * x / h)) *
      ∑ l ∈ Finset.range (j + 1), (j.choose l : ℂ) * iteratedDeriv (j - l) Ξ x *
        (-(Complex.I * t / h)) ^ l := by
  have he : ContDiff ℝ ∞ fun lam : ℝ ↦ Complex.exp (-(Complex.I * t * lam / h)) :=
    (((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _).neg).cexp
  have hd : ∀ l : ℕ, iteratedDeriv l (fun lam : ℝ ↦ Complex.exp (-(Complex.I * t * lam / h))) =
      fun lam : ℝ ↦ (-(Complex.I * t / h)) ^ l * Complex.exp (-(Complex.I * t * lam / h)) := by
    intro l
    induction l with
    | zero => funext lam; simp
    | succ l ih =>
      rw [iteratedDeriv_succ, ih]
      funext lam
      have h1 : HasDerivAt (fun lam : ℝ ↦ -(Complex.I * t * (lam : ℂ) / h))
          (-(Complex.I * t * 1 / h)) lam :=
        (((Complex.ofRealCLM.hasDerivAt (x := lam)).const_mul (Complex.I * t)).div_const _).neg
      rw [(h1.cexp.const_mul _).deriv]
      ring
  have hm : propFn Ξ h t = fun x : ℝ ↦ Complex.exp (-(Complex.I * t * x / h)) * Ξ x := by
    funext y; rw [propFn, mul_comm]
  rw [hm, iteratedDeriv_fun_mul ((he.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hΞ.of_le (by exact_mod_cast le_top)).contDiffAt), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hd]
  ring

/-- **The approximate propagator as an integral over the momentum.** -/
theorem approxKernel_propFn_eq (g : Metric S) {h : ℝ} {Ξ : ℝ → ℂ} (hΞ : ContDiff ℝ ∞ Ξ) (ψ : ℝ → ℝ)
    (J : ℕ) (t : ℝ) (x y : S) (Z : E2) (hZ : ψ (gdist g x y) ≠ 0 → ‖Z‖ = gdist g x y) :
    approxKernel g h (propFn Ξ h t) ψ J x y = (((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) *
      ∑ l ∈ Finset.range (J + 1), ∫ ξ : E2,
        Complex.exp (Complex.I * ((⟪Z, ξ⟫_ℝ - t * ‖ξ‖ ^ 2 : ℝ) : ℂ) / h) *
          (propSpatial g ψ l x y * propSymbol h Ξ l (t, ξ)) := by
  rw [approxKernel, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h0 : ψ (gdist g x y) = 0
  · simp [h0, propSpatial]
  rw [← hZ h0, euclidKr_eq_euclidK, euclidK, hZ h0]
  have h1 : ∀ ξ : E2, Complex.exp (Complex.I * ((⟪Z, ξ⟫_ℝ - t * ‖ξ‖ ^ 2 : ℝ) : ℂ) / h) *
      (propSpatial g ψ l x y * propSymbol h Ξ l (t, ξ)) = propSpatial g ψ l x y *
        (Complex.exp (Complex.I * ⟪Z, ξ⟫_ℝ / h) * (-(h : ℂ) ^ 2) ^ l *
          iteratedDeriv l (propFn Ξ h t) (‖ξ‖ ^ 2)) := fun ξ ↦ by
    rw [iteratedDeriv_propFn hΞ, propSymbol]
    have : Complex.exp (Complex.I * ((⟪Z, ξ⟫_ℝ - t * ‖ξ‖ ^ 2 : ℝ) : ℂ) / h) =
        Complex.exp (Complex.I * ⟪Z, ξ⟫_ℝ / h) *
          Complex.exp (-(Complex.I * t * ((‖ξ‖ ^ 2 : ℝ) : ℂ) / h)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]
    push_cast
    ring
  simp only [h1]
  rw [integral_const_mul, propSpatial]
  ring

/-! ### Bounds of the amplitudes -/

/-- The bounds of the symbols, on the set `|t| ≤ T`. The symbol of index `j` is `O(h^j)`. -/
theorem wBd_propSymbol {ι : Type*} {h : ι → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (hh : ∀ i, 0 < h i ∧ h i ≤ 1)
    {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (T : ℝ) (j N : ℕ) :
    WBd (fun i ↦ h i ^ (-σ)) N 0 (fun _ : ι ↦ {τ : ℝ × E2 | |τ.1| ≤ T})
      fun i τ ↦ ((h i ^ j)⁻¹ : ℝ) • propSymbol (h i) Ξ j τ := by
  have hs : ∀ i, ContDiff ℝ ∞ (propSymbol (h i) Ξ j) := fun i ↦ by
    rw [propSymbol_eq]
    refine ContDiff.sum fun l _ ↦ contDiff_const.mul (ContDiff.mul ?_ ?_)
    · have hg : ContDiff ℝ ∞ (iteratedDeriv (j - l) Ξ) := by
        rw [iteratedDeriv_eq_iterate]; exact hΞ.1.iterate_deriv _
      exact hg.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)
    · exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).pow l
  refine ⟨fun i τ _ ↦ ((hs i).const_smul ((h i ^ j)⁻¹ : ℝ)).contDiffAt, fun a _ ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_propSymbol_le R T j a
  refine ⟨|C| * cNorm (j + a) Ξ, fun i τ hτ ↦ ?_⟩
  have hh0 := (hh i).1
  have hl : 1 ≤ h i ^ (-σ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh0 (hh i).2 (by linarith)
  have h1 := hC (h i) (hh i) Ξ hΞ.1 hΞ.2 (cNorm (j + a) Ξ)
    (fun k hk lam hlam ↦ hΞ.norm_iteratedDeriv_le_cNorm hk hlam) τ hτ
  rw [iteratedFDeriv_const_smul_apply' ((hs i).of_le (by exact_mod_cast le_top)).contDiffAt,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have h2 := cNorm_nonneg (j + a) Ξ
  calc (h i ^ j)⁻¹ * ‖iteratedFDeriv ℝ a (propSymbol (h i) Ξ j) τ‖
      ≤ (h i ^ j)⁻¹ * (|C| * h i ^ j * cNorm (j + a) Ξ) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        gcongr; exact le_abs_self C
    _ = |C| * cNorm (j + a) Ξ * 1 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hl) (by positivity)

namespace WaveAtlas

variable {β₀ : Metric S} (A : WaveAtlas β₀)

/-- **The bounds of the spatial factors** `ψ(d) U_j` in the charts of the atlas. -/
theorem wBd_propSpatial {ι : Type} {β : ι → Metric S} (hβ : ∀ i, β i ∈ A.𝒰) {σ : ℝ}
    (hσ : σ = 0 ∨ σ = 2 / 5) {h : ι → ℝ} (hb : IsBackground σ β h) {ψ : ℝ → ℝ}
    (hψ : IsCutoff A.r₀ ψ) (x₀ y₀ : S) {K : Set (E2 × E2)} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target) (j N : ℕ) :
    WBd (fun i ↦ h i ^ (-σ)) N (2 * j) (fun _ : ι ↦ K)
      fun i ↦ inCharts₂ x₀ y₀ (propSpatial (β i) ψ j) := by
  obtain ⟨hr₀, hinj, H⟩ := A.isJetRadius hβ hσ hb
  set r₀ := A.r₀
  obtain ⟨hψs, hψ1, r, hr, hψ0⟩ := hψ
  set φ : ℝ → ℝ := fun t ↦ ψ (Real.sqrt t)
  have hφ : ContDiff ℝ ∞ φ := contDiff_comp_sqrt hψs hψ1
  have hmain : ∀ a : ℕ, (∀ i, ∀ q ∈ K, ContDiffAt ℝ a
      (inCharts₂ x₀ y₀ (propSpatial (β i) ψ j)) q) ∧ ∃ C : ℝ, ∀ i, ∀ q ∈ K,
        ‖iteratedFDeriv ℝ a (inCharts₂ x₀ y₀ (propSpatial (β i) ψ j)) q‖ ≤
          C * (h i ^ (-σ)) ^ (a + 2 * j) := by
    intro a
    obtain ⟨C, hC⟩ := H j a le_top x₀ y₀ K hK hKt
    have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    obtain ⟨A', hA0, hA⟩ : ∃ A' ≥ (0 : ℝ), ∀ k ≤ a, ∀ t ∈ Icc (0 : ℝ) (r₀ ^ 2),
        ‖iteratedFDeriv ℝ k φ t‖ ≤ A' := by
      obtain ⟨A', h0, hA⟩ := (hφ.of_le hle).contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
        isOpen_univ (isCompact_Icc (a := (0 : ℝ)) (b := r₀ ^ 2)) (subset_univ _)
      exact ⟨A', h0, hA⟩
    set C' : ℝ := max C 1
    have hC'0 : 0 ≤ C' := zero_le_one.trans (le_max_right _ _)
    have key : ∀ i, ∀ q ∈ K,
        inCharts₂ x₀ y₀ (propSpatial (β i) ψ j) =ᶠ[𝓝 q] (fun _ ↦ 0) ∨
        JetBound a (inCharts₂ x₀ y₀ (propSpatial (β i) ψ j)) q
          (2 ^ a * (a.factorial * A' * C' ^ a * (C * h i ^ (-(2 * σ * j))))) (h i ^ (-σ)) := by
      intro i q hq
      have hl0 : 0 ≤ h i ^ (-σ) := Real.rpow_nonneg (hb.1 i).1.le _
      rcases lt_or_ge (inCharts₂ x₀ y₀ (gdist (β i)) q) r₀ with hd | hd
      · right
        obtain ⟨h1, h2⟩ := hC i q hq hd
        have h3 : JetBound a (inCharts₂ x₀ y₀ fun x y ↦ gdist (β i) x y ^ 2) q C' (h i ^ (-σ)) :=
          h2.mono le_rfl (le_max_left _ _) hl0 le_rfl
        have h4 := (JetBound.comp (f := inCharts₂ x₀ y₀ fun x y ↦ gdist (β i) x y ^ 2) (φ := φ)
          (hφ.of_le hle).contDiffAt (fun k hk ↦ hA k hk _
          ⟨sq_nonneg _, pow_le_pow_left₀ (gdist_nonneg _ _ _) hd.le 2⟩) h3 hl0
          (le_max_right _ _)).absorb (le_max_right _ _) hl0
        have h5 := h4.mul hl0 (h1 j le_rfl)
        have h6 := h5.clm_comp_of_le (T := Complex.ofRealCLM) Complex.ofRealCLM_norm.le
        refine h6.congr (Eventually.of_forall fun q' ↦ ?_)
        simp only [inCharts₂, propSpatial, φ, Complex.ofRealCLM_apply, Complex.ofReal_mul]
        rw [Real.sqrt_sq (gdist_nonneg _ _ _)]
      · left
        have hc : ContinuousAt (inCharts₂ x₀ y₀ (gdist (β i))) q :=
          (continuous_gdist (β i)).continuousAt.comp
            (((continuousAt_extChartAt_symm'' (hKt hq).1).comp continuousAt_fst).prodMk
              ((continuousAt_extChartAt_symm'' (hKt hq).2).comp continuousAt_snd))
        filter_upwards [hc.eventually (lt_mem_nhds (hr.trans_le hd))] with q' hq'
        have h9 : ψ (gdist (β i) ((extChartAt (𝓡 2) x₀).symm q'.1)
            ((extChartAt (𝓡 2) y₀).symm q'.2)) = 0 := hψ0 _ (le_of_lt hq')
        simp only [inCharts₂, propSpatial, h9, Complex.ofReal_zero, zero_mul]
    refine ⟨fun i q hq ↦ ?_, 2 ^ a * (a.factorial * A' * C' ^ a * |C|), fun i q hq ↦ ?_⟩
    · rcases key i q hq with h0 | h0
      · exact contDiffAt_const.congr_of_eventuallyEq h0
      · exact h0.1
    · have hh := (hb.1 i).1
      have hl0 : 0 ≤ h i ^ (-σ) := Real.rpow_nonneg hh.le _
      rcases key i q hq with h0 | h0
      · rw [(h0.iteratedFDeriv ℝ a).self_of_nhds]
        have : iteratedFDeriv ℝ a (fun _ : E2 × E2 ↦ (0 : ℂ)) q = 0 := by simp
        rw [this, norm_zero]
        positivity
      · refine (h0.2 a le_rfl).trans ?_
        rw [rpow_weight hh]
        have h7 := Real.rpow_nonneg hh.le (-(2 * σ * j))
        calc _ ≤ 2 ^ a * (a.factorial * A' * C' ^ a * (|C| * h i ^ (-(2 * σ * j)))) *
                (h i ^ (-σ)) ^ a := by
              gcongr; exact le_abs_self C
          _ = _ := by ring
  exact ⟨fun i q hq ↦ contDiffAt_infty.2 fun a ↦ (hmain a).1 i q hq, fun a _ ↦ (hmain a).2⟩

/-! ### Crude bounds -/

/-- **Crude bounds.** For `|t| ≤ t₀`, the approximate kernel is `O(h^{-P})`. -/
theorem exists_norm_approxKernel_le {ι : Type} {β : ι → Metric S} (hβ : ∀ i, β i ∈ A.𝒰) {σ : ℝ}
    (hσ : σ = 0 ∨ σ = 2 / 5) {h : ι → ℝ} (hb : IsBackground σ β h) {ψ : ℝ → ℝ}
    (hψ : IsCutoff A.r₀ ψ) {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (J : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i t, |t| ≤ 1 → ∀ x y,
      ‖approxKernel (β i) (h i) (propFn Ξ (h i) t) ψ J x y‖ ≤ C * (h i ^ 4)⁻¹ := by
  obtain ⟨X⟩ := exists_chartPieces (X := S)
  -- the spatial factors are bounded
  have hsp : ∀ l, ∃ C ≥ (0 : ℝ), ∀ i x y, ‖propSpatial (β i) ψ l x y‖ ≤ C * (h i ^ (-σ)) ^ (2 * l) := by
    intro l
    have h1 := fun pq : X.ι × X.ι ↦ (A.wBd_propSpatial hβ hσ hb hψ (X.pt pq.1) (X.pt pq.2)
      ((X.isCompact_K pq.1).prod (X.isCompact_K pq.2))
      (prod_mono (X.K_subset pq.1) (X.K_subset pq.2)) l 0).2 0 le_rfl
    choose C hC using h1
    refine ⟨∑ pq, |C pq|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun i x y ↦ ?_⟩
    obtain ⟨p, hxp, hxK⟩ := X.covers x
    obtain ⟨q, hyq, hyK⟩ := X.covers y
    have h2 := hC (p, q) i (extChartAt (𝓡 2) (X.pt p) x, extChartAt (𝓡 2) (X.pt q) y)
      ⟨interior_subset hxK, interior_subset hyK⟩
    rw [norm_iteratedFDeriv_zero, zero_add] at h2
    simp only [inCharts₂, PartialEquiv.left_inv _ hxp, PartialEquiv.left_inv _ hyq] at h2
    have hh := (hb.1 i).1
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun pq ↦ |C pq|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (p, q)))
  choose C hC0 hC using hsp
  choose D hD0 hD using exists_crude_euclidKr_propFn R
  refine ⟨∑ l ∈ Finset.range (J + 1), C l * (D l * cNorm (l + 2) Ξ),
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hC0 l) (mul_nonneg (hD0 l) (cNorm_nonneg _ _)),
    fun i t ht x y ↦ ?_⟩
  have hh := hb.1 i
  have hh0 := hh.1
  rw [approxKernel, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [← mul_assoc, norm_mul]
  have h1 := hC l i x y
  rw [propSpatial] at h1
  have h2 := hD l Ξ hΞ (cNorm (l + 2) Ξ) (fun k hk x hx ↦ hΞ.norm_iteratedDeriv_le_cNorm hk hx)
    (h i) t (gdist (β i) x y) hh ht
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by have := hC0 l; positivity)).trans ?_
  have h3 : (h i ^ (-σ)) ^ (2 * l) * h i ^ l ≤ 1 := by
    have e : (h i ^ (-σ)) ^ (2 * l) * h i ^ l = h i ^ ((1 - 2 * σ) * l) := by
      rw [← Real.rpow_mul_natCast hh0.le, ← Real.rpow_natCast (h i) l, ← Real.rpow_add hh0]
      congr 1; push_cast; ring
    rw [e]
    refine Real.rpow_le_one hh0.le hh.2 (mul_nonneg ?_ (Nat.cast_nonneg l))
    rcases hσ with rfl | rfl <;> norm_num
  have h4 := cNorm_nonneg (l + 2) Ξ
  have h5 := hC0 l
  have h6 := hD0 l
  calc _ = C l * (D l * cNorm (l + 2) Ξ) * (h i ^ 4)⁻¹ * ((h i ^ (-σ)) ^ (2 * l) * h i ^ l) := by ring
    _ ≤ C l * (D l * cNorm (l + 2) Ξ) * (h i ^ 4)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := mul_one _

end WaveAtlas

end HearSurface
