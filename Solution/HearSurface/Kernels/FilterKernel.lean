module

public import Solution.HearSurface.Kernels.Remainder
public import Solution.HearSurface.Kernels.NormalJets
public import Solution.HearSurface.KernelOps
public import Solution.HearSurface.LocalTests.Diagonal

/-!
# §6.4 Smooth filters and commutators (Lemma 24, items 1 and 2)

* `lemma24_kernel_bounds`: item 1, the decay of the kernel of `Ξ(P)` and of its derivatives.
* `lemma24_commutator`: item 2, the commutator with a Lipschitz function, by the Schur test.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal Nat

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### Smoothness in charts -/

/-- A smooth function on `X` is smooth in every chart. -/
theorem contDiffOn_inChart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ f) (x₀ : X) :
    ContDiffOn ℝ ∞ (inChart x₀ f) (extChartAt (𝓡 2) x₀).target :=
  contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))

/-- The eigenfunctions, as functions on `X`, are smooth. -/
theorem contMDiff_eigenfunction (g : Metric X) (i : ℕ) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x : X ↦ eigenfunction g i (toW g x) :=
  ((eigenbasis g).eigenfn i).contMDiff.comp WithMetric.contMDiff_toWithMetric

/-- The kernel of `Ξ(P)` is a finite sum of products of eigenfunctions. -/
theorem kerP_eq_sum (g : Metric X) {h : ℝ} (hh : 0 < h) {R : ℝ} {Ξ : ℝ → ℂ}
    (hΞ : ∀ lam, R ≤ lam → Ξ lam = 0) :
    ∃ S : Finset ℕ, (∀ i ∉ S, Ξ (h ^ 2 * eigenvalue g i) = 0) ∧ ∀ x y : X,
      kerP g h Ξ x y = ∑ i ∈ S, Ξ (h ^ 2 * eigenvalue g i) * eigenfunction g i (toW g x) *
        eigenfunction g i (toW g y) := by
  have hS : ∀ i ∉ (finite_setOf_eigenvalue_le g (R / h ^ 2)).toFinset,
      Ξ (h ^ 2 * eigenvalue g i) = 0 := fun i hi ↦ by
    refine hΞ _ ?_
    have h1 : ¬ eigenvalue g i ≤ R / h ^ 2 := fun h' ↦ hi (by simpa using h')
    rw [not_le, div_lt_iff₀ (pow_pos hh 2)] at h1
    linarith
  refine ⟨_, hS, fun x y ↦ ?_⟩
  rw [kerP, kernel, tsum_eq_sum fun i hi ↦ by rw [hS i hi, zero_mul, zero_mul]]

/-- The kernel of `Ξ(P)` is smooth in every pair of charts. -/
theorem contDiffOn_kerP (g : Metric X) {h : ℝ} (hh : 0 < h) {R : ℝ} {Ξ : ℝ → ℂ}
    (hΞ : ∀ lam, R ≤ lam → Ξ lam = 0) (x₀ y₀ : X) :
    ContDiffOn ℝ ∞ (inCharts₂ x₀ y₀ (kerP g h Ξ))
      ((extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target) := by
  obtain ⟨S, -, hS⟩ := kerP_eq_sum g hh hΞ
  have h1 : inCharts₂ x₀ y₀ (kerP g h Ξ) = fun q ↦ ∑ i ∈ S, Ξ (h ^ 2 * eigenvalue g i) *
      (inChart x₀ (fun x ↦ eigenfunction g i (toW g x)) q.1 : ℂ) *
      (inChart y₀ (fun x ↦ eigenfunction g i (toW g x)) q.2 : ℂ) := by
    funext q; exact hS _ _
  rw [h1]
  refine ContDiffOn.sum fun i _ ↦ (contDiffOn_const.mul ?_).mul ?_
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_inChart (contMDiff_eigenfunction g i) x₀).comp contDiff_fst.contDiffOn
        fun q hq ↦ hq.1)
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_inChart (contMDiff_eigenfunction g i) y₀).comp contDiff_snd.contDiffOn
        fun q hq ↦ hq.2)

/-- The distance is continuous in every pair of charts. -/
theorem continuousOn_inCharts₂_gdist (g : Metric X) (x₀ y₀ : X) :
    ContinuousOn (inCharts₂ x₀ y₀ (gdist g))
      ((extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target) :=
  (continuous_gdist g).comp_continuousOn
    ((continuousOn_extChartAt_symm x₀).prodMap (continuousOn_extChartAt_symm y₀))

/-- The distances of a family with the bounds (16) are uniformly bounded. -/
theorem HasBounds16.exists_gdist_le {σ : ℝ} {n : ℕ∞} {ι : Type*} {β : ι → Metric X}
    {h : ι → ℝ} (hb : HasBounds16 σ n β h) : ∃ D : ℝ, 0 ≤ D ∧ ∀ i x y, gdist (β i) x y ≤ D := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, le_rfl, fun i ↦ (IsEmpty.false i).elim⟩
  obtain ⟨M, hM0, hM⟩ := hb.exists_inner_le
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_gdist (β i₀)).continuousOn
  have hsM : 0 < √M := Real.sqrt_pos.2 hM0
  refine ⟨√M * |D|, by positivity, fun i x y ↦ ?_⟩
  refine (gdist_le_of_inner_le hsM (g := β i₀)
    (fun x v ↦ by rw [Real.sq_sqrt hM0.le]; exact hM i i₀ x v) _ _).trans ?_
  gcongr
  exact (le_abs_self _).trans ((hD (x, y) (mem_univ _)).trans (le_abs_self _))

/-! ### The approximate kernel -/

/-- The product of a factor with derivatives `O(L^m)` and a factor with derivatives `O(w L^m)`. -/
theorem norm_iteratedFDeriv_mul_le_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {x : E} {a : ℕ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    {A B L : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hfb : ∀ m ≤ a, ‖iteratedFDeriv ℝ m f x‖ ≤ A * L ^ m)
    (hgb : ∀ m ≤ a, ‖iteratedFDeriv ℝ m g x‖ ≤ B * L ^ m) :
    ∀ m ≤ a, ‖iteratedFDeriv ℝ m (fun y ↦ f y * g y) x‖ ≤ 2 ^ a * A * B * L ^ m := by
  intro m hm
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hgb 0 (Nat.zero_le _))
  have hle : ((m : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  refine (norm_iteratedFDeriv_bilinear_le_at (ContinuousLinearMap.mul ℝ ℂ) (hf.of_le hle)
    (hg.of_le hle)).trans ?_
  calc ‖ContinuousLinearMap.mul ℝ ℂ‖ * ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (m - i) g x‖
      ≤ 1 * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (A * B * L ^ m) := by
        refine mul_le_mul (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (Finset.sum_le_sum fun i hi ↦ ?_)
          (Finset.sum_nonneg fun _ _ ↦ by positivity) zero_le_one
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (m - i) g x‖
            ≤ (m.choose i : ℝ) * (A * L ^ i) * (B * L ^ (m - i)) := by
              gcongr
              · exact hfb i (hi'.trans hm)
              · exact hgb _ (by omega)
          _ = (m.choose i : ℝ) * (A * B * (L ^ i * L ^ (m - i))) := by ring
          _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hi']
    _ = 2 ^ m * (A * B * L ^ m) := by
        rw [one_mul, ← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose m
    _ ≤ 2 ^ a * (A * B * L ^ m) := by
        gcongr
        exact one_le_two
    _ = _ := by ring

/-- **The approximate kernel decays.** In every pair of charts, on a compact set of chart coordinates,
`|∂^m H_J(x, y)| ≤ C ‖Ξ‖_{C^b} h^{-2-m} (1 + d(x, y)/h)^{-k}` for `m ≤ a`. -/
theorem exists_approxKernel_decay {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (J a k : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ r₀ > 0, ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∀ (x₀ y₀ : X) (K : Set (E2 × E2)), IsCompact K →
        K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ Ξ : ℝ → ℂ, IsTestFnBelow R Ξ → ∀ q ∈ K,
          ContDiffAt ℝ ∞ (inCharts₂ x₀ y₀ (approxKernel (β i) (h i) Ξ ψ J)) q ∧
          ∀ m ≤ a, ‖iteratedFDeriv ℝ m (inCharts₂ x₀ y₀ (approxKernel (β i) (h i) Ξ ψ J)) q‖ ≤
            C * (cNorm (J + k) Ξ * ((1 + inCharts₂ x₀ y₀ (gdist (β i)) q / h i) ^ k)⁻¹) *
              ((h i) ^ 2)⁻¹ * (h i)⁻¹ ^ m := by
  obtain ⟨n, hn⟩ := exists_normalCoords₂ (X := X) hσ J a
  refine ⟨n, fun {ι} β h hb ↦ ?_⟩
  obtain ⟨r₀, hr₀, hr⟩ := hn β h hb
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨r₀, hr₀, fun ψ hψ x₀ y₀ K hK hKt ↦ ?_⟩
  obtain ⟨Z, hZd, hZW, hU⟩ := hr x₀ y₀ K hK hKt
  obtain ⟨hψs, hψ1, r, hrr, hψ0⟩ := hψ
  -- the scales
  have hh : ∀ i, 0 < h i := fun i ↦ (hb.1 i).1
  have hh1 : ∀ i, 1 ≤ (h i)⁻¹ := fun i ↦ (one_le_inv₀ (hh i)).2 (hb.1 i).2
  have hl : ∀ i, 1 ≤ h i ^ (-σ) := fun i ↦
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hh i) (hb.1 i).2 (by linarith)
  have hlh : ∀ i, h i ^ (-σ) ≤ (h i)⁻¹ := fun i ↦ by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge (hh i) (hb.1 i).2 (by linarith)
  -- the cutoff as a function of `Z`
  set ψ' : E2 → ℂ := fun Z ↦ ((ψ (Real.sqrt (‖Z‖ ^ 2)) : ℝ) : ℂ)
  have hψ's : ContDiff ℝ ∞ ψ' := Complex.ofRealCLM.contDiff.comp
    ((contDiff_comp_sqrt hψs hψ1).comp (contDiff_norm_sq ℝ))
  have hZn : ∀ k' : NearIdx β x₀ y₀ K r₀, ‖Z k' k'.1.2‖ = inCharts₂ x₀ y₀ (gdist (β k'.1.1)) k'.1.2 := fun k' ↦
    ((hZd k').self_of_nhds).symm
  have hψW : WBd (fun k' : NearIdx β x₀ y₀ K r₀ ↦ h k'.1.1 ^ (-σ)) a 0 (fun k' ↦ {k'.1.2}) fun k' ↦ ψ' ∘ Z k' :=
    WBd.fixed_comp (fun k' ↦ hl _) isOpen_univ hψ's.contDiffOn (isCompact_closedBall (0 : E2) r₀)
      (subset_univ _) (hZW.wBd fun k' ↦ hl _) fun k' q hq ↦ by
        rw [mem_singleton_iff] at hq; subst hq
        rw [mem_closedBall_zero_iff, hZn]
        exact k'.2.2.le
  obtain ⟨Cψ, hCψ1, hCψ⟩ := hψW.exists_const fun k' ↦ hl _
  obtain ⟨CZ, hCZ1, hCZ⟩ := hZW.exists_const fun k' ↦ hl _
  have hU' : ∀ j, ∃ C ≥ 1, j ≤ J → ∀ m ≤ a, ∀ k' : NearIdx β x₀ y₀ K r₀, ∀ x ∈ ({k'.1.2} : Set (E2 × E2)),
      ‖iteratedFDeriv ℝ m (inCharts₂ x₀ y₀ (transportX (β k'.1.1) j)) x‖ ≤
        C * (h k'.1.1 ^ (-σ)) ^ (m + 2 * j) := by
    intro j
    by_cases hj : j ≤ J
    · obtain ⟨C, hC1, hC⟩ := (hU j hj).exists_const fun k' ↦ hl _
      exact ⟨C, hC1, fun _ ↦ hC⟩
    · exact ⟨1, le_rfl, fun h' ↦ absurd h' hj⟩
  choose CU hCU1 hCU using hU'
  have hF' : ∀ j m, ∃ C, 0 ≤ C ∧ (j ≤ J → m ≤ a → ∀ Ξ : ℝ → ℂ, IsTestFnBelow R Ξ → ∀ Y : E2,
      ‖iteratedFDeriv ℝ m (symF Ξ j) Y‖ ≤ C * cNorm (J + k) Ξ * ((1 + ‖Y‖) ^ k)⁻¹) := by
    intro j m
    obtain ⟨C, hC0, hC⟩ := exists_symF_decay R j m k
    exact ⟨C, hC0, fun hj _ Ξ hΞ Y ↦ hC Ξ hΞ _ (fun i hi lam hlam ↦
      hΞ.norm_iteratedDeriv_le_cNorm (hi.trans (by omega)) hlam) Y⟩
  choose CF hCF0 hCF using hF'
  set CF' : ℕ → ℝ := fun j ↦ ∑ m ∈ Finset.range (a + 1), CF j m
  have hCF'0 : ∀ j, 0 ≤ CF' j := fun j ↦ Finset.sum_nonneg fun m _ ↦ hCF0 j m
  set T : ℕ → ℝ := fun j ↦ 2 ^ a * (2 ^ a * Cψ * CU j) * (a ! * CF' j * CZ ^ a)
  have hT0 : ∀ j, 0 ≤ T j := fun j ↦ by
    have := hCU1 j; have := hCF'0 j
    have : 0 ≤ CU j := by linarith
    have : 0 ≤ Cψ := by linarith
    have : 0 ≤ CZ := by linarith
    positivity
  refine ⟨∑ j ∈ Finset.range (J + 1), T j, Finset.sum_nonneg fun j _ ↦ hT0 j,
    fun i Ξ hΞ q hq ↦ ?_⟩
  have hd0 : 0 ≤ inCharts₂ x₀ y₀ (gdist (β i)) q := gdist_nonneg _ _ _
  have hcn := cNorm_nonneg (J + k) Ξ
  have hhi := hh i
  by_cases hqd : inCharts₂ x₀ y₀ (gdist (β i)) q < r₀
  swap
  · -- away from the diagonal the approximate kernel vanishes
    have hev : inCharts₂ x₀ y₀ (approxKernel (β i) (h i) Ξ ψ J) =ᶠ[𝓝 q] fun _ ↦ 0 := by
      have hc := (continuousOn_inCharts₂_gdist (β i) x₀ y₀).continuousAt
        (((isOpen_extChartAt_target x₀).prod (isOpen_extChartAt_target y₀)).mem_nhds (hKt hq))
      filter_upwards [hc (Ioi_mem_nhds (show r < inCharts₂ x₀ y₀ (gdist (β i)) q by linarith))]
        with q' hq'
      have h0 := hψ0 _ (le_of_lt hq')
      simp only [inCharts₂] at h0
      simp only [inCharts₂, approxKernel]
      rw [h0, Complex.ofReal_zero, zero_mul]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, fun m _ ↦ ?_⟩
    rw [(hev.iteratedFDeriv ℝ m).self_of_nhds]
    have : iteratedFDeriv ℝ m (fun _ : E2 × E2 ↦ (0 : ℂ)) q = 0 := by simp
    rw [this, norm_zero]
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (J + 1)) ↦ hT0 j
    positivity
  -- near the diagonal
  set k' : NearIdx β x₀ y₀ K r₀ := ⟨(i, q), hq, hqd⟩
  set lam := h i ^ (-σ)
  have hlam0 : 0 < lam := zero_lt_one.trans_le (hl i)
  set w := cNorm (J + k) Ξ * ((1 + inCharts₂ x₀ y₀ (gdist (β i)) q / h i) ^ k)⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  set c : ℕ → ℂ := fun j ↦ (((2 * Real.pi * h i) ^ 2)⁻¹ : ℝ) * (-(h i : ℂ) ^ 2) ^ j
  have hc : ∀ j, ‖c j‖ ≤ ((h i) ^ 2)⁻¹ * h i ^ (2 * j) := fun j ↦ by
    simp only [c]
    rw [norm_mul, norm_pow, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hhi.le, Real.norm_of_nonneg (by positivity), ← pow_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hhi.le ?_ 2)
    nlinarith [Real.pi_gt_three]
  have hev : inCharts₂ x₀ y₀ (approxKernel (β i) (h i) Ξ ψ J) =ᶠ[𝓝 q] fun q' ↦
      ∑ j ∈ Finset.range (J + 1), c j • ((ψ' (Z k' q') *
        ((inCharts₂ x₀ y₀ (transportX (β i) j) q' : ℝ) : ℂ)) * symF Ξ j ((h i)⁻¹ • Z k' q')) := by
    filter_upwards [hZd k'] with q' hq'
    have hq'' : gdist (β i) ((extChartAt (𝓡 2) x₀).symm q'.1) ((extChartAt (𝓡 2) y₀).symm q'.2) =
      ‖Z k' q'‖ := hq'
    simp only [inCharts₂, approxKernel]
    rw [hq'', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [euclidKr_eq_euclidK, euclidK_eq_symF]
    simp only [ψ', c, smul_eq_mul, Real.sqrt_sq (norm_nonneg _)]
    ring
  have hZs : ContDiffAt ℝ ∞ (Z k') q := hZW.1 k' q rfl
  -- the three factors
  have hA1 : ContDiffAt ℝ ∞ (fun q' ↦ ψ' (Z k' q')) q := hψW.1 k' q rfl
  have hA2 : ∀ j ≤ J, ContDiffAt ℝ ∞
      (fun q' ↦ ((inCharts₂ x₀ y₀ (transportX (β i) j) q' : ℝ) : ℂ)) q := fun j hj ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp q ((hU j hj).1 k' q rfl)
  have hA3 : ∀ j, ContDiffAt ℝ ∞ (fun q' ↦ symF Ξ j ((h i)⁻¹ • Z k' q')) q := fun j ↦
    (contDiff_symF hΞ j).contDiffAt.comp q (hZs.const_smul _)
  have hb1 : ∀ m ≤ a, ‖iteratedFDeriv ℝ m (fun q' ↦ ψ' (Z k' q')) q‖ ≤ Cψ * (h i)⁻¹ ^ m := by
    intro m hm
    refine (hCψ m hm k' q rfl).trans ?_
    rw [add_zero]
    gcongr
    exact hlh i
  have hb2 : ∀ j ≤ J, ∀ m ≤ a,
      ‖iteratedFDeriv ℝ m (fun q' ↦ ((inCharts₂ x₀ y₀ (transportX (β i) j) q' : ℝ) : ℂ)) q‖ ≤
        (CU j * lam ^ (2 * j)) * (h i)⁻¹ ^ m := by
    intro j hj m hm
    refine (norm_iteratedFDeriv_clm_comp_le Complex.ofRealCLM ((hU j hj).1 k' q rfl) m).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    refine (hCU j hj m hm k' q rfl).trans ?_
    rw [pow_add, mul_assoc, mul_comm (lam ^ (2 * j))]
    have := hCU1 j
    gcongr
    exact hlh i
  have hb3 : ∀ j ≤ J, ∀ m ≤ a, ‖iteratedFDeriv ℝ m (fun q' ↦ symF Ξ j ((h i)⁻¹ • Z k' q')) q‖ ≤
      (a ! * CF' j * CZ ^ a * w) * (h i)⁻¹ ^ m := by
    intro j hj m hm
    have hle : ((m : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
    have h1 := norm_iteratedFDeriv_comp_le_at (g := symF Ξ j) (f := fun q' ↦ (h i)⁻¹ • Z k' q')
      (x := q) (n := m) ((contDiff_symF hΞ j).contDiffAt.of_le hle)
      ((hZs.const_smul _).of_le hle) (C := CF' j * w) (D := CZ * (h i)⁻¹) (fun l hl' ↦ ?_)
      (fun l hl1 hl' ↦ ?_)
    · refine h1.trans ?_
      have hf : (m ! : ℝ) ≤ a ! := by exact_mod_cast Nat.factorial_le hm
      have hp : CZ ^ m ≤ CZ ^ a := pow_le_pow_right₀ hCZ1 hm
      have := hCF'0 j
      calc (m ! : ℝ) * (CF' j * w) * (CZ * (h i)⁻¹) ^ m
          = (m ! : ℝ) * (CF' j * w) * CZ ^ m * (h i)⁻¹ ^ m := by rw [mul_pow]; ring
        _ ≤ (a ! : ℝ) * (CF' j * w) * CZ ^ a * (h i)⁻¹ ^ m := by gcongr
        _ = _ := by ring
    · refine (hCF j l hj (hl'.trans hm) Ξ hΞ _).trans ?_
      have hY : ‖(h i)⁻¹ • Z k' q‖ = inCharts₂ x₀ y₀ (gdist (β i)) q / h i := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hhi.le), hZn k']
        exact inv_mul_eq_div _ _
      rw [hY, mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hw0
      exact Finset.single_le_sum (f := fun m ↦ CF j m) (fun m _ ↦ hCF0 j m)
        (Finset.mem_range.2 (by omega))
    · have he : (fun q' ↦ (h i)⁻¹ • Z k' q') = (h i)⁻¹ • Z k' := rfl
      rw [he, iteratedFDeriv_const_smul_apply (hZs.of_le (by exact_mod_cast le_top)), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hhi.le), mul_pow]
      calc (h i)⁻¹ * ‖iteratedFDeriv ℝ l (Z k') q‖ ≤ (h i)⁻¹ * (CZ * lam ^ (l - 1)) := by
            gcongr; exact hCZ l (hl'.trans hm) k' q rfl
        _ ≤ (h i)⁻¹ * (CZ * (h i)⁻¹ ^ (l - 1)) := by gcongr; exact hlh i
        _ = CZ * (h i)⁻¹ ^ l := by
            obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
            simp only [Nat.add_sub_cancel, pow_succ]; ring
        _ ≤ CZ ^ l * (h i)⁻¹ ^ l := by
            gcongr; exact le_self_pow₀ hCZ1 (by omega)
  have hterm : ∀ j ≤ J, ContDiffAt ℝ ∞ (fun q' ↦ (ψ' (Z k' q') *
      ((inCharts₂ x₀ y₀ (transportX (β i) j) q' : ℝ) : ℂ)) * symF Ξ j ((h i)⁻¹ • Z k' q')) q :=
    fun j hj ↦ (hA1.mul (hA2 j hj)).mul (hA3 j)
  refine ⟨(ContDiffAt.sum fun j hj ↦ (hterm j (Nat.lt_succ_iff.1
    (Finset.mem_range.1 hj))).const_smul (c j)).congr_of_eventuallyEq hev, fun m hm ↦ ?_⟩
  have hle : ((m : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  rw [(hev.iteratedFDeriv ℝ m).self_of_nhds,
    iteratedFDeriv_fun_sum_apply fun j hj ↦ ((hterm j (Nat.lt_succ_iff.1
      (Finset.mem_range.1 hj))).const_smul (c j)).of_le hle]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hCUj : 0 ≤ CU j := by linarith [hCU1 j]
  have hCψ0 : 0 ≤ Cψ := by linarith
  have h2 := norm_iteratedFDeriv_mul_le_pow (hA1.mul (hA2 j hj')) (hA3 j)
    (inv_nonneg.2 hhi.le) (by positivity)
    (norm_iteratedFDeriv_mul_le_pow hA1 (hA2 j hj') (inv_nonneg.2 hhi.le) hCψ0 hb1 (hb2 j hj'))
    (hb3 j hj') m hm
  have hls : lam ^ (2 * j) * h i ^ (2 * j) ≤ 1 := by
    rw [← mul_pow]
    refine pow_le_one₀ (by positivity) ?_
    calc lam * h i ≤ (h i)⁻¹ * h i := by gcongr; exact hlh i
      _ = 1 := inv_mul_cancel₀ hhi.ne'
  have h3 : ‖iteratedFDeriv ℝ m (fun q' ↦ c j • ((ψ' (Z k' q') *
      ((inCharts₂ x₀ y₀ (transportX (β i) j) q' : ℝ) : ℂ)) * symF Ξ j ((h i)⁻¹ • Z k' q'))) q‖ =
      ‖c j‖ * ‖iteratedFDeriv ℝ m (fun q' ↦ (ψ' (Z k' q') *
      ((inCharts₂ x₀ y₀ (transportX (β i) j) q' : ℝ) : ℂ)) * symF Ξ j ((h i)⁻¹ • Z k' q')) q‖ := by
    rw [iteratedFDeriv_const_smul_apply' ((hterm j hj').of_le hle), norm_smul]
  rw [h3]
  have hCF'j := hCF'0 j
  calc _ ≤ (((h i) ^ 2)⁻¹ * h i ^ (2 * j)) * (2 ^ a * (2 ^ a * Cψ * (CU j * lam ^ (2 * j))) *
        (a ! * CF' j * CZ ^ a * w) * (h i)⁻¹ ^ m) := by gcongr; exact hc j
    _ = (T j * w * ((h i) ^ 2)⁻¹ * (h i)⁻¹ ^ m) * (lam ^ (2 * j) * h i ^ (2 * j)) := by
        simp only [T]; ring
    _ ≤ _ := mul_le_of_le_one_right (by have := hT0 j; positivity) hls

/-! ### Lemma 24 -/

/-- **Lemma 24, item 1.** For `Ξ ∈ C_c^∞([0, ∞))` supported in `[0, R²]`, the kernel of
`Ξ(P)` satisfies, in fixed coordinates,
`|∂^a_{x,y} Ξ(P)(x, y)| ≤ C ‖Ξ‖_{C^b} h^{-2-a} (1 + d(x, y)/h)^{-k}`; `b` and the number of
bounds (16) needed depend only on `a, k`. -/
theorem lemma24_kernel_bounds {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (a k : ℕ) :
    ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∀ (x₀ y₀ : X) (K : Set (E2 × E2)), IsCompact K →
        K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target →
        ∃ C : ℝ, ∀ i, ∀ Ξ : ℝ → ℂ, IsTestFnBelow (R ^ 2) Ξ → ∀ q ∈ K, ∀ j ≤ a,
          ‖iteratedFDeriv ℝ j (inCharts₂ x₀ y₀ (kerP (β i) (h i) Ξ)) q‖ ≤
            C * cNorm b Ξ * h i ^ (-(2 + a : ℤ)) *
              (1 + gdist (β i) ((extChartAt (𝓡 2) x₀).symm q.1)
                ((extChartAt (𝓡 2) y₀).symm q.2) / h i) ^ (-(k : ℤ)) := by
  obtain ⟨J, hJ⟩ := lemma23_remainder_multiplier (X := X) hσ (R ^ 2) a k
  obtain ⟨b, n₁, h₁⟩ := hJ J le_rfl
  obtain ⟨n₂, h₂⟩ := exists_approxKernel_decay (X := X) hσ (R ^ 2) J a k
  refine ⟨max b (J + k), max n₁ n₂, fun {ι} β h hb x₀ y₀ K hK hKt ↦ ?_⟩
  obtain ⟨r₁, hr₁, H₁⟩ := h₁ β h (hb.mono (by exact_mod_cast le_max_left n₁ n₂))
  obtain ⟨r₂, hr₂, H₂⟩ := h₂ β h (hb.mono (by exact_mod_cast le_max_right n₁ n₂))
  obtain ⟨ψ, hψ⟩ := exists_isCutoff (lt_min hr₁ hr₂)
  obtain ⟨C₁, hC₁⟩ := H₁ ψ (hψ.mono (min_le_left _ _)) x₀ y₀ K hK hKt
  obtain ⟨C₂, hC₂0, hC₂⟩ := H₂ ψ (hψ.mono (min_le_right _ _)) x₀ y₀ K hK hKt
  obtain ⟨D, hD0, hD⟩ := hb.exists_gdist_le
  refine ⟨C₂ + |C₁| * (1 + D) ^ k, fun i Ξ hΞ q hq j hj ↦ ?_⟩
  have hhi := (hb.1 i).1
  have hhi1 := (hb.1 i).2
  have hinv : 1 ≤ (h i)⁻¹ := (one_le_inv₀ hhi).2 hhi1
  set d := gdist (β i) ((extChartAt (𝓡 2) x₀).symm q.1) ((extChartAt (𝓡 2) y₀).symm q.2)
  have hd0 : 0 ≤ d := gdist_nonneg _ _ _
  have hcmono : ∀ b' ≤ max b (J + k), cNorm b' Ξ ≤ cNorm (max b (J + k)) Ξ := by
    intro b' hb'
    refine Real.iSup_le (fun l ↦ Real.iSup_le (fun lam ↦ ?_) (cNorm_nonneg _ _)) (cNorm_nonneg _ _)
    exact hΞ.norm_iteratedDeriv_le_cNorm (by omega) lam.2
  set B := cNorm (max b (J + k)) Ξ
  have hB0 : 0 ≤ B := cNorm_nonneg _ _
  obtain ⟨hs, hbd⟩ := hC₂ i Ξ hΞ q hq
  have hker := (contDiffOn_kerP (β i) hhi hΞ.2 x₀ y₀).contDiffAt
    (((isOpen_extChartAt_target x₀).prod (isOpen_extChartAt_target y₀)).mem_nhds (hKt hq))
  set H := inCharts₂ x₀ y₀ (approxKernel (β i) (h i) Ξ ψ J)
  set Rm := inCharts₂ x₀ y₀ (remainderKernel (β i) (h i) Ξ ψ J)
  have hsum : inCharts₂ x₀ y₀ (kerP (β i) (h i) Ξ) = H + Rm := by
    funext q'; simp only [H, Rm, inCharts₂, remainderKernel, Pi.add_apply]; ring
  have hRs : ContDiffAt ℝ ∞ Rm q := by
    have : Rm = inCharts₂ x₀ y₀ (kerP (β i) (h i) Ξ) - H := by rw [hsum]; simp
    rw [this]; exact hker.sub hs
  have hle : ((j : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have hz1 : h i ^ (-(2 + a : ℤ)) = ((h i) ^ 2)⁻¹ * (h i)⁻¹ ^ a := by
    rw [show (-(2 + a : ℤ)) = -((2 + a : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      pow_add, mul_inv, inv_pow]
  have hz2 : (1 + d / h i) ^ (-(k : ℤ)) = ((1 + d / h i) ^ k)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hsum, iteratedFDeriv_add_apply (hs.of_le hle) (hRs.of_le hle), hz1, hz2]
  refine (norm_add_le _ _).trans ?_
  have hpj : (h i)⁻¹ ^ j ≤ (h i)⁻¹ ^ a := pow_le_pow_right₀ hinv hj
  set W := ((1 + d / h i) ^ k)⁻¹ with hW
  have hW0 : 0 ≤ W := by positivity
  have hX1 : 1 ≤ ((h i) ^ 2)⁻¹ * (h i)⁻¹ ^ a := by
    rw [← inv_pow]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hinv) (one_le_pow₀ hinv)
  have hterm1 : ‖iteratedFDeriv ℝ j H q‖ ≤ C₂ * B * (((h i) ^ 2)⁻¹ * (h i)⁻¹ ^ a) * W := by
    refine (hbd j hj).trans ?_
    calc C₂ * (cNorm (J + k) Ξ * W) * ((h i) ^ 2)⁻¹ * (h i)⁻¹ ^ j
        ≤ C₂ * (B * W) * ((h i) ^ 2)⁻¹ * (h i)⁻¹ ^ a := by
          gcongr
          exact hcmono _ (le_max_right _ _)
      _ = _ := by ring
  have hterm2 : ‖iteratedFDeriv ℝ j Rm q‖ ≤
      |C₁| * (1 + D) ^ k * B * (((h i) ^ 2)⁻¹ * (h i)⁻¹ ^ a) * W := by
    have h1 := hC₁ (i, ⟨Ξ, hΞ⟩) q hq j hj
    have h2 : h i ^ k ≤ (1 + D) ^ k * W := by
      rw [hW, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have : h i * (1 + d / h i) = h i + d := by field_simp
      rw [this]
      linarith [hD i ((extChartAt (𝓡 2) x₀).symm q.1) ((extChartAt (𝓡 2) y₀).symm q.2)]
    calc ‖iteratedFDeriv ℝ j Rm q‖ ≤ C₁ * (h i ^ k * cNorm b Ξ) := h1
      _ ≤ |C₁| * ((1 + D) ^ k * W * B) := by
          have := cNorm_nonneg b Ξ
          gcongr
          · exact le_abs_self _
          · exact hcmono _ (le_max_left _ _)
      _ = |C₁| * (1 + D) ^ k * B * 1 * W := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ _ := add_le_add hterm1 hterm2
    _ = _ := by ring

/-- **Integral of the decay weight**: if the balls of `η` have area at most `C_v r²`, then
`∫ (1 + d(x, y)/h)^{-4} dA(y) ≤ 9 C_v h²`, by a decomposition into dyadic balls. -/
theorem lintegral_decayWeight_le {η : Metric X} {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hv : ∀ (y : X) (r : ℝ), 0 < r →
      vol η {x : WithMetric η | gdist η x.ofWithMetric y < r} ≤ ENNReal.ofReal (Cv * r ^ 2))
    {h : ℝ} (hh : 0 < h) (x : X) :
    ∫⁻ y, ENNReal.ofReal (((1 + gdist η x y.ofWithMetric / h) ^ 4)⁻¹) ∂(vol η) ≤
      ENNReal.ofReal (9 * Cv * h ^ 2) := by
  set ball : ℝ → Set (WithMetric η) := fun r ↦ {y | gdist η x y.ofWithMetric < r}
  have hbm : ∀ r, MeasurableSet (ball r) := fun r ↦
    (isOpen_lt ((continuous_gdist_left (g := η) x).comp WithMetric.continuous_ofWithMetric)
      continuous_const).measurableSet
  have hball : ∀ r, 0 < r → vol η (ball r) ≤ ENNReal.ofReal (Cv * r ^ 2) := fun r hr ↦ by
    refine le_trans (le_of_eq ?_) (hv x r hr)
    congr 1
    ext y
    simp only [ball, mem_ofPred_eq, gdist_comm η x]
  set c : ℕ → ℝ := fun j ↦ ((2 ^ j : ℝ) ^ 4)⁻¹
  have hpt : ∀ y, ENNReal.ofReal (((1 + gdist η x y.ofWithMetric / h) ^ 4)⁻¹) ≤
      (ball h).indicator 1 y +
        ∑' j : ℕ, ENNReal.ofReal (c j) * (ball (2 ^ (j + 1) * h)).indicator 1 y := by
    intro y
    have ht : 0 ≤ gdist η x y.ofWithMetric / h := div_nonneg ENNReal.toReal_nonneg hh.le
    rcases lt_or_ge (gdist η x y.ofWithMetric / h) 1 with h1 | h1
    · have hy : y ∈ ball h := by
        simp only [ball, mem_ofPred_eq]; rwa [div_lt_one hh] at h1
      refine le_add_right ?_
      rw [indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
    · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near h1 one_lt_two
      have hy : y ∈ ball (2 ^ (j + 1) * h) := by
        simp only [ball, mem_ofPred_eq]; rwa [div_lt_iff₀ hh] at hj2
      refine le_add_left (le_trans ?_ (ENNReal.le_tsum j))
      rw [indicator_of_mem hy, Pi.one_apply, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h2.le (by linarith) 4)
  have hterm : ∀ j : ℕ, ENNReal.ofReal (c j) * vol η (ball (2 ^ (j + 1) * h)) ≤
      ENNReal.ofReal (4 * Cv * h ^ 2) * 2⁻¹ ^ j := by
    intro j
    have e : (2⁻¹ : ℝ≥0∞) ^ j = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    refine (mul_le_mul' le_rfl (hball _ (by positivity))).trans ?_
    rw [e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ha : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    have ha0 : (0 : ℝ) < 2 ^ j := by positivity
    have e2 : c j * (Cv * (2 ^ (j + 1) * h) ^ 2) = 4 * Cv * h ^ 2 * ((2 ^ j : ℝ) ^ 2)⁻¹ := by
      simp only [c]; rw [pow_succ]; field_simp; ring
    rw [e2]
    gcongr
    rw [inv_pow]
    exact inv_anti₀ ha0 (le_self_pow₀ ha two_ne_zero)
  calc ∫⁻ y, ENNReal.ofReal (((1 + gdist η x y.ofWithMetric / h) ^ 4)⁻¹) ∂(vol η)
      ≤ ∫⁻ y, ((ball h).indicator 1 y +
          ∑' j : ℕ, ENNReal.ofReal (c j) * (ball (2 ^ (j + 1) * h)).indicator 1 y) ∂(vol η) :=
        lintegral_mono hpt
    _ = vol η (ball h) + ∑' j : ℕ, ENNReal.ofReal (c j) * vol η (ball (2 ^ (j + 1) * h)) := by
        rw [lintegral_add_left (measurable_one.indicator (hbm h)), lintegral_indicator_one (hbm h),
          lintegral_tsum fun j ↦ ((measurable_one.indicator (hbm _)).const_mul _).aemeasurable]
        congr 1
        refine tsum_congr fun j ↦ ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (hbm _)),
          lintegral_indicator_one (hbm _)]
    _ ≤ ENNReal.ofReal (Cv * h ^ 2) + ∑' j : ℕ, ENNReal.ofReal (4 * Cv * h ^ 2) * 2⁻¹ ^ j :=
        add_le_add (hball h hh) (tsum_le_tsum hterm)
    _ = ENNReal.ofReal (9 * Cv * h ^ 2) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Lemma 24, item 1 on the whole surface**, with `a = 0`:
`|Ξ(P)(x, y)| ≤ C ‖Ξ‖_{C^b} h^{-2} (1 + d(x, y)/h)^{-k}` for all `x, y`. The surface is covered by
finitely many products of compact chart pieces. -/
theorem exists_norm_kerP_le_cNorm {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (k : ℕ) :
    ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ Ξ : ℝ → ℂ, IsTestFnBelow (R ^ 2) Ξ → ∀ x y : X,
        ‖kerP (β i) (h i) Ξ x y‖ ≤
          C * cNorm b Ξ * (((h i) ^ 2)⁻¹ * ((1 + gdist (β i) x y / h i) ^ k)⁻¹) := by
  obtain ⟨b, n, H⟩ := lemma24_kernel_bounds (X := X) hσ R 0 k
  refine ⟨b, n, fun β h hb ↦ ?_⟩
  obtain ⟨A⟩ := exists_chartPieces (X := X)
  choose C hC using fun pq : A.ι × A.ι ↦ H β h hb (A.pt pq.1) (A.pt pq.2) _
    ((A.isCompact_K _).prod (A.isCompact_K _)) (prod_mono (A.K_subset _) (A.K_subset _))
  refine ⟨∑ pq, |C pq|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun i Ξ hΞ x y ↦ ?_⟩
  have hb0 := cNorm_nonneg b Ξ
  obtain ⟨p, hxp, hxK⟩ := A.covers x
  obtain ⟨q, hyq, hyK⟩ := A.covers y
  have H1 := hC (p, q) i Ξ hΞ (extChartAt (𝓡 2) (A.pt p) x, extChartAt (𝓡 2) (A.pt q) y)
    ⟨interior_subset hxK, interior_subset hyK⟩ 0 le_rfl
  simp only [norm_iteratedFDeriv_zero, inCharts₂, PartialEquiv.left_inv _ hxp,
    PartialEquiv.left_inv _ hyq] at H1
  have hh := (hb.1 i).1
  have hd : 0 ≤ gdist (β i) x y := gdist_nonneg _ _ _
  rw [show (-(2 + ((0 : ℕ) : ℤ))) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_neg, zpow_natCast,
    zpow_natCast, mul_assoc] at H1
  refine H1.trans ?_
  gcongr
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun pq ↦ |C pq|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (p, q)))

/-- A closed surface has two different points. -/
theorem exists_ne_point : ∃ x y : X, x ≠ y := by
  set x₀ : X := Classical.arbitrary X
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds
    (I := 𝓡 2) x₀)
  set z := extChartAt (𝓡 2) x₀ x₀
  set v : E2 := EuclideanSpace.single 0 r
  have hv : ‖v‖ = r := by simp [v, abs_of_pos hr]
  refine ⟨(extChartAt (𝓡 2) x₀).symm (z + v), (extChartAt (𝓡 2) x₀).symm z, fun h ↦ ?_⟩
  have h1 : z + v = z := (extChartAt (𝓡 2) x₀).symm.injOn
    (hrt (by simp [hv])) (hrt (Metric.mem_closedBall_self hr.le)) h
  have : v = 0 := by simpa using h1
  rw [this, norm_zero] at hv
  exact hr.ne hv

attribute [local instance] secondCountable_withMetric in
/-- **Lemma 24, item 2, (21).** For a function `v` that is Lipschitz for `d_β`,
`‖[v, Ξ(P)]‖_{2 → 2} ≤ C h Lip_β(v) ‖Ξ‖_{C^b}`. -/
theorem lemma24_commutator {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) :
    ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ i, ∀ Ξ : ℝ → ℂ, IsTestFnBelow (R ^ 2) Ξ → ∀ (v : X → ℝ) (Lv : ℝ),
        (∀ x y, |v x - v y| ≤ Lv * gdist (β i) x y) →
        ‖mulOp (β i) (fun x ↦ (v x : ℂ)) * opP (β i) (h i) Ξ -
            opP (β i) (h i) Ξ * mulOp (β i) (fun x ↦ (v x : ℂ))‖ ≤
          C * h i * Lv * cNorm b Ξ := by
  obtain ⟨b, n, H⟩ := exists_norm_kerP_le_cNorm (X := X) hσ R 5
  refine ⟨b, n, fun β h hb ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := H β h hb
  obtain ⟨Cv, hCv0, hCv⟩ := hb.exists_vol_ball_le
  refine ⟨C * (9 * Cv), fun i Ξ hΞ v Lv hv ↦ ?_⟩
  set g := β i
  have hh : 0 < h i := (hb.1 i).1
  have hB0 := cNorm_nonneg b Ξ
  have hLv : 0 ≤ Lv := by
    obtain ⟨x, y, hxy⟩ := exists_ne_point (X := X)
    have h1 := (abs_nonneg _).trans (hv x y)
    have h2 : 0 < gdist g x y := (gdist_pos _).2 hxy
    by_contra h3
    exact absurd h1 (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 h3) h2))
  -- `v` is continuous and bounded
  have hvc : Continuous v := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun y ↦ hv y x) ?_)
    have h1 : Continuous fun y ↦ Lv * gdist g y x :=
      continuous_const.mul ((continuous_gdist g).comp (continuous_id.prodMk continuous_const))
    simpa using h1.tendsto x
  have hvW : Continuous fun x : WithMetric g ↦ (v x.ofWithMetric : ℂ) :=
    Complex.continuous_ofReal.comp (hvc.comp WithMetric.continuous_ofWithMetric)
  have hvL : MemLp (fun x : WithMetric g ↦ (v x.ofWithMetric : ℂ)) ∞ (vol g) :=
    ContinuousMap.memLp (μ := vol g) (p := ∞) ℂ ⟨_, hvW⟩
  -- the kernel
  set f : ℝ → ℂ := fun lam ↦ Ξ (h i ^ 2 * lam)
  have hf : FastDecay f := hΞ.fastDecay_comp hh
  have hKc := continuous_kernel g hf
  set A := C * cNorm b Ξ * Lv * (h i)⁻¹
  have hA0 : 0 ≤ A := by positivity
  set kk : WithMetric g → WithMetric g → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal A * ENNReal.ofReal (((1 + gdist g x.ofWithMetric y.ofWithMetric / h i) ^ 4)⁻¹)
  have hdc := continuous_gdist_withMetric g
  have hd0 : ∀ x y : X, 0 ≤ gdist g x y := gdist_nonneg g
  have hkkm : Measurable (Function.uncurry kk) := by
    refine measurable_const.mul (ENNReal.measurable_ofReal.comp ?_)
    refine Measurable.inv (Measurable.pow_const ?_ 4)
    exact (measurable_const.add (hdc.measurable.div_const _))
  set M := ENNReal.ofReal (C * (9 * Cv) * h i * Lv * cNorm b Ξ)
  have hrow : ∀ x, ∫⁻ y, kk x y ∂(vol g) ≤ M := by
    intro x
    simp only [kk]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (lintegral_decayWeight_le hCv0 (hCv i) hh x.ofWithMetric)).trans ?_
    rw [← ENNReal.ofReal_mul hA0]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [A]; field_simp
  have hcol : ∀ y, ∫⁻ x, kk x y ∂(vol g) ≤ M := by
    intro y
    refine le_trans (le_of_eq (lintegral_congr fun x ↦ ?_)) (hrow y)
    simp only [kk]; rw [gdist_comm]
  have hkk : ∀ x y : WithMetric g,
      ‖((v x.ofWithMetric : ℂ) - v y.ofWithMetric) * kernel g f x y‖ₑ ≤ kk x y := by
    intro x y
    simp only [kk]
    rw [← ENNReal.ofReal_mul hA0, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hv x.ofWithMetric y.ofWithMetric
    have h2 := hC i Ξ hΞ x.ofWithMetric y.ofWithMetric
    simp only [kerP, toW, WithMetric.toWithMetric_ofWithMetric] at h2
    set d := gdist g x.ofWithMetric y.ofWithMetric
    have hd : 0 ≤ d := hd0 _ _
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
    have h3 : d ≤ h i * (1 + d / h i) := by
      have : h i * (1 + d / h i) = h i + d := by field_simp
      linarith
    calc Lv * d * (C * cNorm b Ξ * (((h i) ^ 2)⁻¹ * ((1 + d / h i) ^ 5)⁻¹))
        ≤ Lv * (h i * (1 + d / h i)) *
          (C * cNorm b Ξ * (((h i) ^ 2)⁻¹ * ((1 + d / h i) ^ 5)⁻¹)) := by gcongr
      _ = _ := by
        have : 1 + d / h i ≠ 0 := by positivity
        simp only [A]; field_simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hu : Integrable (u : WithMetric g → ℂ) (vol g) := (Lp.memLp u).integrable one_le_two
  have hKint : ∀ (w : WithMetric g → ℂ), Integrable w (vol g) → ∀ x,
      Integrable (fun y ↦ kernel g f x y * w y) (vol g) := by
    intro w hw x
    have hc : Continuous fun y ↦ kernel g f x y := hKc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact hw.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall fun y ↦ hB y (mem_univ y))
  set w := mulOp g (fun x ↦ (v x : ℂ)) u
  have hw : Integrable (w : WithMetric g → ℂ) (vol g) := (Lp.memLp w).integrable one_le_two
  have hwe := mulOp_ae_eq g (v := fun x ↦ (v x : ℂ)) hvL u
  have hae : ((mulOp g (fun x ↦ (v x : ℂ)) * opP g (h i) Ξ -
      opP g (h i) Ξ * mulOp g (fun x ↦ (v x : ℂ))) u : WithMetric g → ℂ) =ᵐ[vol g] fun x ↦
        ∫ y, ((v x.ofWithMetric : ℂ) - v y.ofWithMetric) * kernel g f x y * u y ∂(vol g) := by
    have e1 := mulOp_ae_eq g (v := fun x ↦ (v x : ℂ)) hvL (opP g (h i) Ξ u)
    have e2 := funCalcC_ae_eq_integral_kernel g hf u
    have e3 := funCalcC_ae_eq_integral_kernel g hf w
    have e4 := Lp.coeFn_sub (mulOp g (fun x ↦ (v x : ℂ)) (opP g (h i) Ξ u)) (opP g (h i) Ξ w)
    filter_upwards [e1, e2, e3, e4] with x h1 h2 h3 h4
    have h4' : ((mulOp g (fun x ↦ (v x : ℂ)) * opP g (h i) Ξ -
      opP g (h i) Ξ * mulOp g (fun x ↦ (v x : ℂ))) u : WithMetric g → ℂ) x =
        (mulOp g (fun x ↦ (v x : ℂ)) (opP g (h i) Ξ u) : WithMetric g → ℂ) x -
          (opP g (h i) Ξ w : WithMetric g → ℂ) x := h4
    rw [h4', h1]
    simp only [opP] at h2 h3 ⊢
    rw [h2, h3, ← integral_const_mul, ← integral_sub ((hKint _ hu x).const_mul _) (hKint _ hw x)]
    refine integral_congr_ae ?_
    filter_upwards [hwe] with y hy
    rw [hy]; ring
  have hum : AEMeasurable (fun y ↦ ‖(u : WithMetric g → ℂ) y‖ₑ) (vol g) :=
    (Lp.aestronglyMeasurable u).enorm
  have hle : eLpNorm ((mulOp g (fun x ↦ (v x : ℂ)) * opP g (h i) Ξ -
      opP g (h i) Ξ * mulOp g (fun x ↦ (v x : ℂ))) u : WithMetric g → ℂ) 2 (vol g) ≤
        M * eLpNorm (u : WithMetric g → ℂ) 2 (vol g) := by
    calc _ ≤ eLpNorm (fun x ↦ ∫⁻ y, kk x y * hum.mk _ y ∂(vol g)) 2 (vol g) := by
          refine eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _) ?_
          filter_upwards [hae] with x hx
          rw [hx, enorm_eq_self (∫⁻ y, kk x y * hum.mk _ y ∂(vol g))]
          refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
          filter_upwards [hum.ae_eq_mk] with y hy
          rw [enorm_mul, ← hy]
          exact mul_le_mul' (hkk x y) le_rfl
      _ ≤ M * eLpNorm (hum.mk _) 2 (vol g) :=
          eLpNorm_kernel_le_schur hkkm hrow hcol hum.measurable_mk
      _ = M * eLpNorm (fun y ↦ ‖(u : WithMetric g → ℂ) y‖ₑ) 2 (vol g) := by
          rw [eLpNorm_congr_ae hum.ae_eq_mk]
      _ = _ := by rw [eLpNorm_eNorm]; exact Lp.aestronglyMeasurable u
  rw [Lp.norm_def, Lp.norm_def]
  have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h5
  exact h5

end HearSurface
