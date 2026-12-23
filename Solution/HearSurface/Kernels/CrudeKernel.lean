module

public import Solution.HearSurface.Kernels.EigenJets

/-!
# Derivatives of the kernels of functions of the Laplacian

The kernel `∑_i F(λ_i) e_i(x) e_i(y)` of `F(Δ)` is smooth for `F` of fast decay
(`contDiffOn_kernel`). Along a family of metrics with the bounds (16) its `C^N` norm is at most
`C ρ^q W` if `|F(λ)| ≤ W (1 + λ)^{-q}`, for `ρ ≥ h^{-σ}` and an exponent `q` that depends on `N` only
(`exists_ckBound₂_kernel`).

* `contDiffOn_tsum_of_isCompact`: a series of smooth functions whose derivatives are summable
  uniformly on compact sets can be differentiated term by term.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Series

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- Composition with a linear map of norm at most one keeps the bounds of the derivatives. -/
theorem JetBound.comp_clm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {a : ℕ}
    {f : E → F} {x : E'} {A L : ℝ} (T : E' →L[ℝ] E) (hT : ‖T‖ ≤ 1) (h : JetBound a f (T x) A L) :
    JetBound a (fun y ↦ f (T y)) x A L := by
  refine ⟨h.1.comp x T.contDiff.contDiffAt, fun k hk ↦ ?_⟩
  obtain ⟨s, -, hso, hxs, hfs⟩ := exists_isOpen_contDiffOn h.1 univ_mem
  have hpre : IsOpen (T ⁻¹' s) := hso.preimage T.continuous
  have h3 := T.iteratedFDerivWithin_comp_right hfs hso.uniqueDiffOn hpre.uniqueDiffOn hxs (i := k)
    (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k hpre hxs, iteratedFDerivWithin_of_isOpen k hso hxs] at h3
  change ‖iteratedFDeriv ℝ k (f ∘ T) x‖ ≤ _
  rw [h3]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h.2 k hk)
  simpa using pow_le_one₀ (norm_nonneg T) hT (n := k)

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- The norm of the derivatives of a scalar multiple, at a point where both factors are smooth. -/
theorem norm_iteratedFDeriv_smul_le_of_contDiffAt' {f : E → ℝ} {g : E → F} {n : ℕ} {x : E}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y • g y) x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨s, -, hs, hxs, hfs⟩ := exists_isOpen_contDiffOn hf univ_mem
  obtain ⟨t, -, ht, hxt, hgt⟩ := exists_isOpen_contDiffOn hg univ_mem
  have ho := hs.inter ht
  have hx : x ∈ s ∩ t := ⟨hxs, hxt⟩
  have h := norm_iteratedFDerivWithin_smul_le (hfs.mono inter_subset_left)
    (hgt.mono inter_subset_right) ho.uniqueDiffOn hx (n := n) le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ ho hx] using h

/-- **Term by term differentiation.** A series of smooth functions on an open set `U`, whose
derivatives of every order have summable bounds on every compact subset, is smooth on `U` and is
differentiated term by term. -/
theorem contDiffOn_tsum_of_isCompact {f : ℕ → E → F} {U : Set E} (hU : IsOpen U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hv : ∀ (k : ℕ) (K : Set E), IsCompact K → K ⊆ U →
      ∃ v : ℕ → ℝ, Summable v ∧ ∀ i, ∀ z ∈ K, ‖iteratedFDeriv ℝ k (f i) z‖ ≤ v i) :
    ContDiffOn ℝ ∞ (fun z ↦ ∑' i, f i z) U ∧
      ∀ (k : ℕ), ∀ z ∈ U, iteratedFDeriv ℝ k (fun z ↦ ∑' i, f i z) z =
        ∑' i, iteratedFDeriv ℝ k (f i) z := by
  have key : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun z ↦ ∑' i, f i z) z ∧
      ∀ k : ℕ, iteratedFDeriv ℝ k (fun z ↦ ∑' i, f i z) z = ∑' i, iteratedFDeriv ℝ k (f i) z := by
    intro z hz
    obtain ⟨χ, hχ, hχc, hχt, hχ1⟩ := exists_cutoff_one_nhds isCompact_singleton hU
      (singleton_subset_iff.2 hz)
    have hχ1 := hχ1 z rfl
    set K := tsupport χ
    have hK : IsCompact K := hχc
    set g : ℕ → E → F := fun i w ↦ χ w • f i w with hg
    have hg0 : ∀ i, ∀ w ∉ K, g i =ᶠ[𝓝 w] fun _ ↦ 0 := fun i w hw ↦ by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hw] with y hy
      simp [hg, image_eq_zero_of_notMem_tsupport hy]
    have hfA : ∀ i, ∀ w ∈ U, ContDiffAt ℝ ∞ (f i) w := fun i w hw ↦
      (hf i).contDiffAt (hU.mem_nhds hw)
    have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i ↦ contDiff_iff_contDiffAt.2 fun w ↦ by
      by_cases hw : w ∈ K
      · exact hχ.contDiffAt.smul (hfA i w (hχt hw))
      · exact contDiffAt_const.congr_of_eventuallyEq (hg0 i w hw)
    choose v hvs hvb using fun k ↦ hv k K hK hχt
    have hB : ∀ k : ℕ, ∃ B, ∀ w ∈ K, ‖iteratedFDeriv ℝ k χ w‖ ≤ B := fun k ↦
      hK.exists_bound_of_continuousOn
        ((hχ.continuous_iteratedFDeriv (m := k) (natCast_le_infty k)).continuousOn)
    choose B hB using hB
    set V : ℕ → ℕ → ℝ := fun k i ↦
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * |B j| * v (k - j) i with hV
    have hVs : ∀ k : ℕ, Summable (V k) := fun k ↦
      summable_sum fun j _ ↦ (hvs (k - j)).mul_left _
    have hv0 : ∀ k i, z ∈ K → 0 ≤ v k i := fun k i hz ↦ (norm_nonneg _).trans (hvb k i z hz)
    have hzK : z ∈ K := subset_tsupport χ (by simp [hχ1.self_of_nhds])
    have hVb : ∀ (k i : ℕ) (w : E), ‖iteratedFDeriv ℝ k (g i) w‖ ≤ V k i := fun k i w ↦ by
      by_cases hw : w ∈ K
      · have h := norm_iteratedFDeriv_smul_le_of_contDiffAt'
          ((hχ.contDiffAt (x := w)).of_le (natCast_le_infty k))
          ((hfA i w (hχt hw)).of_le (natCast_le_infty k))
        refine h.trans (Finset.sum_le_sum fun j _ ↦ ?_)
        gcongr
        · exact (hB j w hw).trans (le_abs_self _)
        · exact hvb _ i w hw
      · rw [((hg0 i w hw).iteratedFDeriv ℝ k).self_of_nhds]
        have : ‖iteratedFDeriv ℝ k (fun _ : E ↦ (0 : F)) w‖ = 0 := by
          have := (JetBound.const (a := k) (x := w) (0 : F) zero_le_one).2 k le_rfl
          rw [norm_zero, zero_mul] at this
          exact le_antisymm this (norm_nonneg _)
        rw [this]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hv0 _ i hzK)
    have hcd : ContDiff ℝ ∞ fun w ↦ ∑' i, g i w :=
      contDiff_tsum (N := ⊤) hgs (fun k _ ↦ hVs k) fun k i w _ ↦ hVb k i w
    have hev : (fun w ↦ ∑' i, f i w) =ᶠ[𝓝 z] fun w ↦ ∑' i, g i w := by
      filter_upwards [hχ1] with w hw
      simp [hg, hw]
    refine ⟨hcd.contDiffAt.congr_of_eventuallyEq hev, fun k ↦ ?_⟩
    rw [(hev.iteratedFDeriv ℝ k).self_of_nhds,
      iteratedFDeriv_tsum_apply (N := ⊤) hgs (fun k _ ↦ hVs k) (fun k i w _ ↦ hVb k i w) le_top]
    refine tsum_congr fun i ↦ ?_
    have hevi : g i =ᶠ[𝓝 z] f i := by
      filter_upwards [hχ1] with w hw
      simp [hg, hw]
    exact (hevi.iteratedFDeriv ℝ k).self_of_nhds
  exact ⟨fun z hz ↦ (key z hz).1.contDiffWithinAt, fun k z hz ↦ (key z hz).2 k⟩

end Series

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X] {κ : Type} {β : κ → Metric X} {h : κ → ℝ} {σ : ℝ}

/-- **Uniform bounds of the derivatives of all eigenfunctions** in a chart: with `ρ_k ≥ h_k^{-σ}`,
`|D^m e_i| ≤ C (ρ_k (1 + λ_i))^c` on compact sets, for the eigenfunctions `e_i` of `β k`. -/
theorem HasBounds16.exists_norm_iteratedFDeriv_eigenfunction_le (hσ : 0 ≤ σ) {n : ℕ∞}
    (hb : HasBounds16 σ n β h) {ρ : κ → ℝ} (hρ1 : ∀ k, 1 ≤ ρ k) (hρ : ∀ k, h k ^ (-σ) ≤ ρ k) {m : ℕ}
    (hn : ((m + 4 : ℕ) : ℕ∞) ≤ n) (x₀ : X) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k i, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (inChartW (β k) x₀ (eigenfunction (β k) i)) z‖ ≤
        C * (ρ k * (1 + eigenvalue (β k) i)) ^ eigExp (m + 2) := by
  have hl : ∀ k i, 0 ≤ eigenvalue (β k) i := fun k i ↦ eigenvalue_nonneg (β k) i
  have h1 : ∀ k i, 1 ≤ 1 + eigenvalue (β k) i := fun k i ↦ le_add_of_nonneg_right (hl k i)
  obtain ⟨C, hC0, hC⟩ := (hb.comp (Prod.fst : κ × ℕ → κ)).exists_norm_iteratedFDeriv_eigen_le
    (ρ := fun p ↦ ρ p.1 * (1 + eigenvalue (β p.1) p.2)) hσ
    (fun p ↦ one_le_mul_of_one_le_of_one_le (hρ1 _) (h1 _ _))
    (fun p ↦ (hρ p.1).trans (le_mul_of_one_le_right (zero_le_one.trans (hρ1 _)) (h1 _ _)))
    hn (fun p ↦ (eigenbasis (β p.1)).eigenfn p.2) (fun p ↦ eigenvalue (β p.1) p.2)
    (fun p ↦ by
      rw [abs_of_nonneg (hl _ _)]
      exact (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left (zero_le_one.trans (h1 _ _)) (hρ1 _)))
    (fun p x ↦ by
      have h2 := congrArg (fun f : C^∞⟮𝓡 2, WithMetric (β p.1); ℝ⟯ ↦ f x)
        ((eigenbasis (β p.1)).laplace_fn p.2)
      simp only [smoothLaplaceBeltrami_apply] at h2
      exact h2)
    (fun p ↦ by
      rw [← norm_toLp_ofSmooth_sq, (eigenbasis (β p.1)).toLp_fn,
        (eigenbasis (β p.1)).basis.orthonormal.1 p.2, one_pow]) x₀ hK hKt
  exact ⟨C, hC0, fun k i z hz ↦ hC (k, i) z hz⟩

/-- The kernel of `F(Δ)`, read on `X` in the charts at `x₀` and `y₀`, as a series. -/
theorem inCharts₂_kernel (g : Metric X) (F : ℝ → ℂ) (x₀ y₀ : X) :
    inCharts₂ x₀ y₀ (fun x y ↦ kernel g F (toW g x) (toW g y)) = fun q : E2 × E2 ↦
      ∑' i, F (eigenvalue g i) * ((inChartW g x₀ (eigenfunction g i) q.1 : ℝ) : ℂ) *
        ((inChartW g y₀ (eigenfunction g i) q.2 : ℝ) : ℂ) := rfl

/-- The exponent in the bound of the derivatives of order at most `N` of a kernel. -/
def kerExp (N : ℕ) : ℕ := 2 * eigExp (N + 2) + 2

theorem eigExp_mono : Monotone eigExp := monotone_nat_of_le_succ eigExp_mono_succ

/-- The derivatives of the terms of the series of a kernel. -/
theorem HasBounds16.exists_norm_iteratedFDeriv_term_le (hσ : 0 ≤ σ) {n : ℕ∞}
    (hb : HasBounds16 σ n β h) {ρ : κ → ℝ} (hρ1 : ∀ k, 1 ≤ ρ k) (hρ : ∀ k, h k ^ (-σ) ≤ ρ k) {N : ℕ}
    (hn : ((N + 4 : ℕ) : ℕ∞) ≤ n) (x₀ y₀ : X) {K : Set (E2 × E2)} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k i (a : ℂ), ∀ q ∈ K, ∀ m ≤ N,
      ‖iteratedFDeriv ℝ m (fun q : E2 × E2 ↦
        a * ((inChartW (β k) x₀ (eigenfunction (β k) i) q.1 : ℝ) : ℂ) *
          ((inChartW (β k) y₀ (eigenfunction (β k) i) q.2 : ℝ) : ℂ)) q‖ ≤
        C * ‖a‖ * (ρ k * (1 + eigenvalue (β k) i)) ^ (2 * eigExp (N + 2)) := by
  have h1 : ∀ k i, 1 ≤ ρ k * (1 + eigenvalue (β k) i) := fun k i ↦
    one_le_mul_of_one_le_of_one_le (hρ1 _) (le_add_of_nonneg_right (eigenvalue_nonneg (β k) i))
  have hJ : ∀ (x₀ : X) (S : Set E2), IsCompact S → S ⊆ (extChartAt (𝓡 2) x₀).target →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k i, ∀ z ∈ S, JetBound N (inChartW (β k) x₀ (eigenfunction (β k) i)) z
        (C * (ρ k * (1 + eigenvalue (β k) i)) ^ eigExp (N + 2)) 1 := by
    intro x₀ S hS hSt
    have : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (m ≤ N → ∀ k i, ∀ z ∈ S,
        ‖iteratedFDeriv ℝ m (inChartW (β k) x₀ (eigenfunction (β k) i)) z‖ ≤
          C * (ρ k * (1 + eigenvalue (β k) i)) ^ eigExp (N + 2)) := fun m ↦ by
      by_cases hm : m ≤ N
      · obtain ⟨C, hC0, hC⟩ := hb.exists_norm_iteratedFDeriv_eigenfunction_le hσ hρ1 hρ (m := m)
          ((by exact_mod_cast (by omega : m + 4 ≤ N + 4) :
            ((m + 4 : ℕ) : ℕ∞) ≤ (N + 4 : ℕ)).trans hn) x₀ hS hSt
        exact ⟨C, hC0, fun _ k i z hz ↦ (hC k i z hz).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (h1 k i) (eigExp_mono (by omega))) hC0)⟩
      · exact ⟨0, le_rfl, fun h ↦ absurd h hm⟩
    choose C hC0 hC using this
    refine ⟨∑ m ∈ Finset.range (N + 1), C m, Finset.sum_nonneg fun m _ ↦ hC0 m, fun k i z hz ↦
      ⟨(contDiffAt_inChartW ((eigenbasis (β k)).eigenfn i).contMDiff (hSt hz)).of_le
        (natCast_le_infty N), fun m hm ↦ ?_⟩⟩
    rw [one_pow, mul_one]
    refine (hC m hm k i z hz).trans (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (zero_le_one.trans (h1 k i)) _))
    exact Finset.single_le_sum (f := C) (fun m _ ↦ hC0 m) (Finset.mem_range.2 (by omega))
  obtain ⟨C₁, hC₁, H₁⟩ := hJ x₀ _ (hK.image continuous_fst) (by
    rintro _ ⟨q, hq, rfl⟩; exact (hKt hq).1)
  obtain ⟨C₂, hC₂, H₂⟩ := hJ y₀ _ (hK.image continuous_snd) (by
    rintro _ ⟨q, hq, rfl⟩; exact (hKt hq).2)
  refine ⟨2 ^ N * (2 ^ N * C₁ * C₂), by positivity, fun k i a q hq m hm ↦ ?_⟩
  have hq1 : q.1 ∈ Prod.fst '' K := ⟨q, hq, rfl⟩
  have hq2 : q.2 ∈ Prod.snd '' K := ⟨q, hq, rfl⟩
  have hof : ‖(Complex.ofRealCLM : ℝ →L[ℝ] ℂ)‖ ≤ 1 := Complex.ofRealCLM_norm.le
  have j1 : JetBound N (fun q : E2 × E2 ↦
      ((inChartW (β k) x₀ (eigenfunction (β k) i) q.1 : ℝ) : ℂ)) q _ 1 :=
    ((H₁ k i q.1 hq1).comp_clm (ContinuousLinearMap.fst ℝ E2 E2)
      (ContinuousLinearMap.norm_fst_le ℝ E2 E2)).clm_comp_of_le hof
  have j2 : JetBound N (fun q : E2 × E2 ↦
      ((inChartW (β k) y₀ (eigenfunction (β k) i) q.2 : ℝ) : ℂ)) q _ 1 :=
    ((H₂ k i q.2 hq2).comp_clm (ContinuousLinearMap.snd ℝ E2 E2)
      (ContinuousLinearMap.norm_snd_le ℝ E2 E2)).clm_comp_of_le hof
  have j3 := ((JetBound.const (a := N) (x := q) a zero_le_one).mul zero_le_one j1).mul zero_le_one j2
  refine (j3.2 m hm).trans (le_of_eq ?_)
  rw [one_pow, two_mul, pow_add]
  ring

/-- **The kernel of `F(Δ)` is smooth** for `F` of fast decay. -/
theorem contDiffOn_kernel (g : Metric X) {F : ℝ → ℂ} (hF : FastDecay F) (x₀ y₀ : X) :
    ContDiffOn ℝ ∞ (inCharts₂ x₀ y₀ fun x y ↦ kernel g F (toW g x) (toW g y))
        ((extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target) ∧
      ∀ (m : ℕ), ∀ q ∈ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target,
        iteratedFDeriv ℝ m (inCharts₂ x₀ y₀ fun x y ↦ kernel g F (toW g x) (toW g y)) q =
          ∑' i, iteratedFDeriv ℝ m (fun q : E2 × E2 ↦
            F (eigenvalue g i) * ((inChartW g x₀ (eigenfunction g i) q.1 : ℝ) : ℂ) *
              ((inChartW g y₀ (eigenfunction g i) q.2 : ℝ) : ℂ)) q := by
  rw [inCharts₂_kernel]
  refine contDiffOn_tsum_of_isCompact
    ((isOpen_extChartAt_target x₀).prod (isOpen_extChartAt_target y₀)) (fun i q hq ↦ ?_)
    fun m K hK hKt ↦ ?_
  · have e1 := contDiffAt_inChartW ((eigenbasis g).eigenfn i).contMDiff hq.1
    have e2 := contDiffAt_inChartW ((eigenbasis g).eigenfn i).contMDiff hq.2
    exact ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q
      (e1.comp q contDiffAt_fst))).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q
      (e2.comp q contDiffAt_snd))).contDiffWithinAt
  · have hb : HasBounds16 0 ⊤ (fun _ : Unit ↦ g) fun _ ↦ 1 :=
      hasBounds16_const g le_rfl _ (fun _ ↦ ⟨one_pos, le_rfl⟩) _
    obtain ⟨C, hC0, hC⟩ := hb.exists_norm_iteratedFDeriv_term_le (ρ := fun _ ↦ 1) (N := m) le_rfl
      (fun _ ↦ le_rfl) (fun _ ↦ by simp) le_top x₀ y₀ hK hKt
    refine ⟨_, (summable_norm_of_fastDecay g (hF.mul_one_add_pow (2 * eigExp (m + 2)))).mul_left C,
      fun i q hq ↦ (hC () i _ q hq m le_rfl).trans (le_of_eq ?_)⟩
    have h1 : 0 ≤ 1 + eigenvalue g i := by linarith [eigenvalue_nonneg g i]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1, one_mul, mul_assoc]

/-- **`C^N` bounds of kernels.** There are exponents that depend on `N` only such that along a family
with the bounds (16) the following holds. If `|F_k(λ)| ≤ W_k (1 + λ)^{-q}` for `λ ≥ 0`, then the kernel
of `F_k(Δ)` has `C^N` norm `O(ρ_k^q W_k)`, for `ρ_k ≥ h_k^{-σ}`. -/
theorem exists_ckBound₂_kernel (hσ : 0 ≤ σ) (N : ℕ) :
    ∃ n : ℕ, ∀ {κ : Type} (β : κ → Metric X) (h : κ → ℝ), HasBounds16 σ n β h →
      ∀ (ρ : κ → ℝ), (∀ k, 1 ≤ ρ k) → (∀ k, h k ^ (-σ) ≤ ρ k) →
      ∀ (F : κ → ℝ → ℂ) (W : κ → ℝ), (∀ k, FastDecay (F k)) →
        (∀ k lam, 0 ≤ lam → ‖F k lam‖ * (1 + lam) ^ kerExp N ≤ W k) →
        CkBound₂ N (fun k x y ↦ kernel (β k) (F k) (toW (β k) x) (toW (β k) y))
          (fun k ↦ ρ k ^ kerExp N * W k) := by
  obtain ⟨n₁, hW⟩ := exists_le_eigenvalue_family (X := X) (σ := σ)
  refine ⟨max n₁ (N + 4), fun {κ} β h hb ρ hρ1 hρ F W hF hFW x₀ y₀ K hK hKt ↦ ?_⟩
  obtain ⟨c, hc, hW⟩ := hW β h (hb.mono (by exact_mod_cast le_max_left _ _))
  obtain ⟨C, hC0, hC⟩ := (hb.mono (m := ((N + 4 : ℕ) : ℕ∞))
    (by exact_mod_cast le_max_right _ _)).exists_norm_iteratedFDeriv_term_le hσ hρ1 hρ le_rfl
    x₀ y₀ hK hKt
  have hs : Summable fun i : ℕ ↦ (c * ((i : ℝ) + 1))⁻¹ ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
    refine (this.mul_left (c⁻¹ ^ 2)).congr fun i ↦ ?_
    push_cast
    rw [mul_inv, mul_pow, inv_pow ((i : ℝ) + 1), one_div]
  refine ⟨C * ∑' i : ℕ, (c * ((i : ℝ) + 1))⁻¹ ^ 2, fun k q hq m hm ↦ ?_⟩
  rw [(contDiffOn_kernel (β k) (hF k) x₀ y₀).2 m q (hKt hq)]
  have hρ0 : 0 ≤ ρ k := zero_le_one.trans (hρ1 k)
  have hW0 : 0 ≤ W k := by simpa using (norm_nonneg _).trans (by simpa using hFW k 0 le_rfl)
  refine (tsum_of_norm_bounded ((hs.hasSum).mul_left (C * (ρ k ^ kerExp N * W k))) fun i ↦ ?_).trans
    (le_of_eq (by ring))
  refine (hC k i _ q hq m hm).trans ?_
  set l := eigenvalue (β k) i with hl
  have hl0 : 0 ≤ l := eigenvalue_nonneg (β k) i
  have hwi := hW k i
  have h1 := hFW k l hl0
  have hci : 0 < c * ((i : ℝ) + 1) := by positivity
  have h2 : (c * ((i : ℝ) + 1)) ^ 2 ≤ (1 + l) ^ 2 := pow_le_pow_left₀ hci.le hwi 2
  have h3 : ρ k ^ (2 * eigExp (N + 2)) ≤ ρ k ^ kerExp N :=
    pow_le_pow_right₀ (hρ1 k) (by simp [kerExp])
  have h4 : ‖F k l‖ * (1 + l) ^ (2 * eigExp (N + 2)) ≤ W k * (c * ((i : ℝ) + 1))⁻¹ ^ 2 := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ ≤ ‖F k l‖ * (1 + l) ^ (2 * eigExp (N + 2)) * (1 + l) ^ 2 := by gcongr
      _ = ‖F k l‖ * (1 + l) ^ kerExp N := by rw [kerExp, pow_add]; ring
      _ ≤ _ := h1
  calc C * ‖F k l‖ * (ρ k * (1 + l)) ^ (2 * eigExp (N + 2))
      = C * ρ k ^ (2 * eigExp (N + 2)) * (‖F k l‖ * (1 + l) ^ (2 * eigExp (N + 2))) := by
        rw [mul_pow]; ring
    _ ≤ C * ρ k ^ kerExp N * (W k * (c * ((i : ℝ) + 1))⁻¹ ^ 2) := by gcongr
    _ = _ := by ring

end HearSurface
