module

public import Solution.HearSurface.Kernels.Remainder
public import Solution.HearSurface.Kernels.Traces

/-!
# Smooth multipliers on the diagonal (§7.1)

This module proves the diagonal expansion used in the proof of Lemma 28: for a smooth
multiplier `H` of compact support in `[0, R]` whose derivatives vanish at `0`,
`4π h² H(P)(x, x) = ∫₀^∞ H + h² H(0) U₁(x, x) + O(h^L) ‖H‖_{C^b}` uniformly in `x`, under the
bounds (16). It also proves the spectral identities that link the kernel on the diagonal with
the scaled trace `𝒯_F` and with the cyclic sum of Lemma 26 for `k = 1`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### Spectral identities on the diagonal -/

section Spectral

/-- A continuous function that vanishes on `[T, ∞)` has fast decay. -/
theorem fastDecay_of_continuous_of_eq_zero {f : ℝ → ℂ} (hf : Continuous f) {T : ℝ}
    (hT : ∀ lam, T ≤ lam → f lam = 0) : FastDecay f := by
  intro N
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T 0)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max M 0 * (1 + max T 0) ^ N, fun lam hlam ↦ ?_⟩
  by_cases hl : lam ≤ max T 0
  · exact mul_le_mul ((hM lam ⟨hlam, hl⟩).trans (le_max_left _ _))
      (pow_le_pow_left₀ (by linarith) (by linarith) N) (by positivity) (le_max_right _ _)
  · rw [hT lam ((le_max_left T 0).trans (not_le.1 hl).le), norm_zero, zero_mul]
    have : 0 ≤ max T 0 := le_max_right _ _
    positivity

/-- The multiplier `λ ↦ F(h² λ)` of a test function of compact support has fast decay. -/
theorem IsTestFnBelow.fastDecay_comp {R : ℝ} {F : ℝ → ℂ} (hF : IsTestFnBelow R F) {h : ℝ}
    (hh : 0 < h) : FastDecay fun lam ↦ F (h ^ 2 * lam) := by
  refine fastDecay_of_continuous_of_eq_zero
    (hF.1.continuous.comp (continuous_const.mul continuous_id)) (T := R / h ^ 2) fun lam hlam ↦ ?_
  refine hF.2 _ ?_
  rw [div_le_iff₀ (by positivity)] at hlam
  linarith

/-- **The scaled trace is the integral of the kernel on the diagonal**:
`𝒯_F = 4π h² ∫ F(P)(x, x) dA` for `F` of fast decay. -/
theorem traceT_eq_integral_kerP (g : Metric X) {h : ℝ} {F : ℝ → ℂ}
    (hF : FastDecay fun lam ↦ F (h ^ 2 * lam)) :
    traceT h F g = 4 * Real.pi * h ^ 2 *
      ∫ x : WithMetric g, kerP g h F x.ofWithMetric x.ofWithMetric ∂(vol g) := by
  simp only [kerP, toW, WithMetric.toWithMetric_ofWithMetric, traceT]
  rw [← trace_funCalcC_eq_integral_kernel g hF, trace_funCalcC g (summable_norm_of_fastDecay g hF)]

/-- **The diagonal of a kernel against a weight**: for `F` of fast decay and continuous `v`,
`∑_i F(μ_i) ∫ v e_i² dA = ∫ v(x) F(P)(x, x) dA`. -/
theorem hasSum_integral_mul_kerP (g : Metric X) {h : ℝ} {F : ℝ → ℂ}
    (hF : FastDecay fun lam ↦ F (h ^ 2 * lam)) {v : X → ℂ} (hv : Continuous v) :
    HasSum (fun i ↦ F (h ^ 2 * eigenvalue g i) *
        ∫ x : WithMetric g, v x.ofWithMetric * (eigenfunction g i x : ℂ) *
          eigenfunction g i x ∂(vol g))
      (∫ x : WithMetric g, v x.ofWithMetric * kerP g h F x.ofWithMetric x.ofWithMetric
        ∂(vol g)) := by
  obtain ⟨C, -, hC⟩ := exists_abs_eigenfn_le g
  set E := eigenbasis g
  set f : ℝ → ℂ := fun lam ↦ F (h ^ 2 * lam) with hfdef
  have hv' : Continuous fun x : WithMetric g ↦ v x.ofWithMetric :=
    hv.comp WithMetric.continuous_ofWithMetric
  obtain ⟨M, hM⟩ := (isCompact_univ.image hv').isBounded.exists_norm_le
  have hM' : ∀ x : WithMetric g, ‖v x.ofWithMetric‖ ≤ M := fun x ↦ hM _ ⟨x, trivial, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' (Classical.arbitrary _))
  set T : ℕ → WithMetric g → ℂ := fun i (x : WithMetric g) ↦
    v x.ofWithMetric * (f (eigenvalue g i) * (eigenfunction g i x : ℂ) * eigenfunction g i x)
  have he (i : ℕ) : Continuous (eigenfunction g i) := (E.eigenfn i).contMDiff.continuous
  have hTi (i : ℕ) : Integrable (T i) (vol g) :=
    (hv'.mul ((continuous_const.mul (Complex.continuous_ofReal.comp (he i))).mul
      (Complex.continuous_ofReal.comp (he i)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hTs : Summable fun i ↦ ∫ x, ‖T i x‖ ∂vol g := by
    refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) (((summable_kernel_bound g hF C).mul_left M).mul_right ((vol g).real univ))
    calc ∫ x, ‖T i x‖ ∂vol g
        ≤ ∫ _ : WithMetric g,
            M * (C ^ 2 * ‖f (eigenvalue g i) * ((1 + eigenvalue g i : ℝ) : ℂ) ^ 2‖) ∂vol g :=
          integral_mono (hTi i).norm (integrable_const _) fun x ↦ by
            simp only [T]
            rw [norm_mul]
            exact mul_le_mul (hM' x) (norm_kernel_term_le E (hC E) f i x x) (norm_nonneg _) hM0
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hK (x : WithMetric g) :
      v x.ofWithMetric * kerP g h F x.ofWithMetric x.ofWithMetric = ∑' i, T i x := by
    simp only [kerP, toW, WithMetric.toWithMetric_ofWithMetric, kernel, T]
    rw [tsum_mul_left]
  simp_rw [hK]
  rw [← integral_tsum_of_summable_integral_norm hTi hTs]
  have hs : Summable fun i ↦ ∫ x, T i x ∂vol g :=
    Summable.of_norm_bounded hTs fun i ↦ norm_integral_le_integral_norm _
  convert hs.hasSum using 1
  funext i
  simp only [T]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

/-- The matrix coefficients of a multiplication operator in the eigenbasis:
`⟪e_i, M_v e_j⟫ = ∫ v e_i e_j dA`. -/
theorem inner_eigenvectorC_mulOp (g : Metric X) {v : X → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)) (i j : ℕ) :
    ⟪eigenvectorC g i, mulOp g v (eigenvectorC g j)⟫_ℂ =
      ∫ x : WithMetric g, v x.ofWithMetric * (eigenfunction g i x : ℂ) *
        eigenfunction g j x ∂(vol g) := by
  have hbe (k : ℕ) : (eigenvector g k : WithMetric g → ℝ) =ᵐ[vol g] eigenfunction g k := by
    rw [eigenvector, ← (eigenbasis g).toLp_fn k]
    exact SobolevH1.toLp_ofSmooth_ae_eq _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae_eq g hv (eigenvectorC g j), ofRealLp_ae_eq (eigenvector g i),
    ofRealLp_ae_eq (eigenvector g j), hbe i, hbe j] with x h1 h2 h3 h4 h5
  rw [h1]
  simp only [eigenvectorC]
  rw [h2, h3, h4, h5, RCLike.inner_apply, Complex.conj_ofReal]
  ring

/-- The divided difference with one node is the value. -/
theorem divDiff_one (G : ℝ → ℂ) (x : Fin 1 → ℝ) : divDiff G x = G (x 0) := by
  have hc : simplexChart (1 - 1) = univ := by
    ext s; simp [simplexChart]
  simp only [divDiff, simplexIntegral, hc, Measure.restrict_univ]
  simp [simplexPoint, MeasureTheory.volume_pi, Measure.real]

/-- A continuous function on the surface is essentially bounded. -/
theorem memLp_top_of_continuous (g : Metric X) {v : X → ℂ} (hv : Continuous v) :
    MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g) := by
  have hv' : Continuous fun x : WithMetric g ↦ v x.ofWithMetric :=
    hv.comp WithMetric.continuous_ofWithMetric
  obtain ⟨M, hM⟩ := (isCompact_univ.image hv').isBounded.exists_norm_le
  exact memLp_top_of_bound hv'.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ hM _ ⟨x, trivial, rfl⟩)

/-- **The cyclic sum of Lemma 26 for `k = 1`** is the integral of `v` against the kernel of
`G(P)` on the diagonal: `𝒞₁(G; M_v) = ∫ v(x) G(P)(x, x) dA`. -/
theorem cyclicSum_one (g : Metric X) {h : ℝ} {G : ℝ → ℂ}
    (hG : FastDecay fun lam ↦ G (h ^ 2 * lam)) {v : X → ℂ} (hv : Continuous v) :
    Tendsto (cyclicPartial g h G (fun _ : Fin 1 ↦ mulOp g v)) atTop
        (𝓝 (∫ x : WithMetric g, v x.ofWithMetric * kerP g h G x.ofWithMetric x.ofWithMetric
          ∂(vol g))) ∧
      cyclicSum g h G (fun _ : Fin 1 ↦ mulOp g v) =
        ∫ x : WithMetric g, v x.ofWithMetric * kerP g h G x.ofWithMetric x.ofWithMetric
          ∂(vol g) := by
  have hv1 := memLp_top_of_continuous g hv
  have hpart (N : ℕ) : cyclicPartial g h G (fun _ : Fin 1 ↦ mulOp g v) N =
      ∑ i ∈ Finset.range N, G (h ^ 2 * eigenvalue g i) *
        ∫ x : WithMetric g, v x.ofWithMetric * (eigenfunction g i x : ℂ) *
          eigenfunction g i x ∂(vol g) := by
    simp only [cyclicPartial, divDiff_one, Finset.univ_unique, Finset.prod_singleton,
      inner_eigenvectorC_mulOp g hv1]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ fun i ↦ ?_
    have : finRotate 1 0 = 0 := Subsingleton.elim _ _
    simp only [Equiv.funUnique]
    rw [show (default : Fin 1) = 0 from rfl, this]
    rfl
  have ht : Tendsto (cyclicPartial g h G (fun _ : Fin 1 ↦ mulOp g v)) atTop
      (𝓝 (∫ x : WithMetric g, v x.ofWithMetric * kerP g h G x.ofWithMetric x.ofWithMetric
        ∂(vol g))) := by
    rw [funext hpart]
    exact (hasSum_integral_mul_kerP g hG hv).tendsto_sum_nat
  exact ⟨ht, ht.limUnder_eq⟩

/-- The kernel of a multiplier of fast decay is continuous on the diagonal. -/
theorem continuous_kerP_diag (g : Metric X) {h : ℝ} {F : ℝ → ℂ}
    (hF : FastDecay fun lam ↦ F (h ^ 2 * lam)) :
    Continuous fun x : WithMetric g ↦ kerP g h F x.ofWithMetric x.ofWithMetric := by
  obtain ⟨C, -, hC⟩ := exists_abs_eigenfn_le g
  set E := eigenbasis g
  have he (i : ℕ) : Continuous (eigenfunction g i) := (E.eigenfn i).contMDiff.continuous
  simp only [kerP, toW, WithMetric.toWithMetric_ofWithMetric, kernel]
  exact continuous_tsum (fun i ↦ (continuous_const.mul (Complex.continuous_ofReal.comp (he i))).mul
    (Complex.continuous_ofReal.comp (he i))) (summable_kernel_bound g hF C)
    fun i x ↦ norm_kernel_term_le E (hC E) (fun lam ↦ F (h ^ 2 * lam)) i x x

/-- The kernel is linear in the multiplier: `(-F)(P) = -F(P)`. -/
theorem kerP_neg (g : Metric X) (h : ℝ) (F : ℝ → ℂ) (x y : X) :
    kerP g h (fun lam ↦ -F lam) x y = -kerP g h F x y := by
  simp only [kerP, kernel, neg_mul]
  exact tsum_neg

/-- The derivatives of `u ↦ u φ(u)`: `(u φ)^{(k+1)} = u φ^{(k+1)} + (k + 1) φ^{(k)}`. -/
theorem iteratedDeriv_succ_mul_id {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (k : ℕ) :
    iteratedDeriv (k + 1) (fun u : ℝ ↦ (u : ℂ) * φ u) =
      fun u : ℝ ↦ (u : ℂ) * iteratedDeriv (k + 1) φ u + (k + 1 : ℂ) * iteratedDeriv k φ u := by
  have hd : ∀ j : ℕ, Differentiable ℝ (iteratedDeriv j φ) := fun j ↦
    hφ.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)
  induction k with
  | zero =>
    rw [iteratedDeriv_one]
    funext u
    have := ((hasDerivAt_id (u : ℝ)).ofReal_comp).mul ((hd 0 u).hasDerivAt)
    rw [show (fun u : ℝ ↦ (u : ℂ) * φ u) = ((fun y : ℝ ↦ ((id y : ℝ) : ℂ)) * iteratedDeriv 0 φ)
      by funext y; simp, this.deriv]
    simp only [iteratedDeriv_zero, id, Complex.ofReal_one, Nat.cast_zero]
    rw [iteratedDeriv_one]
    ring
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have := (((hasDerivAt_id (u : ℝ)).ofReal_comp).mul ((hd (k + 1) u).hasDerivAt)).add
      (((hd k u).hasDerivAt).const_mul (k + 1 : ℂ))
    rw [show (fun u : ℝ ↦ (u : ℂ) * iteratedDeriv (k + 1) φ u + (k + 1 : ℂ) * iteratedDeriv k φ u) =
      ((fun y : ℝ ↦ ((id y : ℝ) : ℂ)) * iteratedDeriv (k + 1) φ +
        fun y ↦ (k + 1 : ℂ) * iteratedDeriv k φ y) from rfl, this.deriv,
      ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    simp only [id, Complex.ofReal_one]
    push_cast
    ring

end Spectral

/-! ### The Euclidean integrals at the origin -/

section Euclid

/-- A function vanishing on `[R, ∞)` has its integral over `(y, ∞)` on a bounded interval. -/
theorem integral_Ioi_eq_intervalIntegral_of_eq_zero {f : ℝ → ℂ} {R : ℝ}
    (hR : ∀ u, R ≤ u → f u = 0) {y B : ℝ} (hyB : y ≤ B) (hB : R ≤ B) :
    ∫ u in Ioi y, f u = ∫ u in y..B, f u := by
  rw [intervalIntegral.integral_of_le hyB]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun u hu ↦ ?_
  have : B < u := by
    by_contra h
    exact hu.2 ⟨hu.1, not_lt.1 h⟩
  exact hR u (hB.trans this.le)

/-- The derivative of `y ↦ ∫_y^∞ f` is `-f`, for continuous `f` vanishing on `[R, ∞)`. -/
theorem hasDerivAt_integral_Ioi {f : ℝ → ℂ} (hf : Continuous f) {R : ℝ}
    (hR : ∀ u, R ≤ u → f u = 0) (x : ℝ) :
    HasDerivAt (fun y ↦ ∫ u in Ioi y, f u) (-f x) x := by
  set B := max R x + 1
  have hxB : x < B := by simp only [B]; linarith [le_max_right R x]
  have hRB : R ≤ B := by simp only [B]; linarith [le_max_left R x]
  have hev : (fun y ↦ ∫ u in Ioi y, f u) =ᶠ[𝓝 x] fun y ↦ ∫ u in y..B, f u := by
    filter_upwards [eventually_lt_nhds hxB] with y hy
    exact integral_Ioi_eq_intervalIntegral_of_eq_zero hR hy.le hRB
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  exact intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-- **Polar integration** of `f(|ξ|²)` on `ℝ²` for `f` with a primitive `Φ` vanishing on
`[R, ∞)`: `∫_{ℝ²} f(|ξ|²) dξ = -π Φ(0)`. -/
theorem integral_norm_sq_eq {f Φ : ℝ → ℂ} (hΦ : ∀ u, HasDerivAt Φ (f u) u) (hf : Continuous f)
    {R : ℝ} (hΦR : ∀ u, R ≤ u → Φ u = 0) :
    ∫ ξ : E2, f (‖ξ‖ ^ 2) = -(Real.pi : ℂ) * Φ 0 := by
  have hfR : ∀ u, R < u → f u = 0 := by
    intro u hu
    have hev : Φ =ᶠ[𝓝 u] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hu] with y hy using hΦR y hy.le
    rw [← (hΦ u).deriv, hev.deriv_eq, deriv_const]
  have h := integral_fun_norm_addHaar (volume : Measure E2) (fun r ↦ f (r ^ 2))
  rw [h, finrank_euclideanSpace, Fintype.card_fin]
  have hball : (volume : Measure E2).real (Metric.ball 0 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp [Real.sq_sqrt Real.pi_pos.le, one_add_one_eq_two, Real.pi_pos.le]
  rw [hball]
  set M := |R| + 1
  have hM : ∀ r, M < |r| → R < r ^ 2 := by
    intro r hr
    have h1 : M ^ 2 < r ^ 2 := by
      rw [← sq_abs r]; exact pow_lt_pow_left₀ hr (by positivity) two_ne_zero
    have h2 : R < M ^ 2 := by
      have := le_abs_self R
      nlinarith [abs_nonneg R]
    linarith
  have hint : ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • f (r ^ 2) = -Φ 0 / 2 := by
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun r ↦ Φ (r ^ 2) / 2)
        (x ^ (2 - 1) • f (x ^ 2)) x := by
      intro x _
      have h1 := (hΦ (x ^ 2)).scomp x (hasDerivAt_pow 2 x)
      refine (h1.div_const 2).congr_deriv ?_
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    have hcs : HasCompactSupport (fun r : ℝ ↦ r ^ (2 - 1) • f (r ^ 2)) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) M) fun r hr ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hr
      simp [hfR _ (hM r hr)]
    have hfint : Integrable (fun r : ℝ ↦ r ^ (2 - 1) • f (r ^ 2)) :=
      (by fun_prop : Continuous fun r : ℝ ↦ r ^ (2 - 1) • f (r ^ 2)).integrable_of_hasCompactSupport
        hcs
    have htend : Tendsto (fun r : ℝ ↦ Φ (r ^ 2) / 2) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop M] with r hr
      have : M < |r| := hr.trans_le (le_abs_self r)
      simp [hΦR _ (hM r this).le]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hfint.integrableOn htend]
    simp only [zero_pow two_ne_zero, zero_sub]
    ring
  rw [hint]
  simp only [nsmul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- **The Euclidean integral (18) at the origin**: `4π h² K_j^f(0) = -(-h²)^j Φ(0)` for a
primitive `Φ` of `f^{(j)}` vanishing on `[R, ∞)`. -/
theorem four_pi_mul_euclidKr_zero {f Φ : ℝ → ℂ} {j : ℕ}
    (hΦ : ∀ u, HasDerivAt Φ (iteratedDeriv j f u) u) (hf : Continuous (iteratedDeriv j f))
    {R : ℝ} (hΦR : ∀ u, R ≤ u → Φ u = 0) {h : ℝ} (hh : h ≠ 0) :
    4 * Real.pi * h ^ 2 * euclidKr h f j 0 = -(-(h : ℂ) ^ 2) ^ j * Φ 0 := by
  have hz : (EuclideanSpace.single 0 (0 : ℝ) : E2) = 0 := by simp
  simp only [euclidKr, euclidK, hz, inner_zero_left, Complex.ofReal_zero, mul_zero, zero_div,
    Complex.exp_zero, one_mul]
  rw [integral_const_mul, integral_norm_sq_eq hΦ hf hΦR]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  push_cast
  field_simp
  ring

/-- `4π h² K_0^f(0) = ∫₀^∞ f` for a test function `f` of compact support in `[0, R]`. -/
theorem four_pi_mul_euclidKr_zero_zero {R : ℝ} {f : ℝ → ℂ} (hf : IsTestFnBelow R f) {h : ℝ}
    (hh : h ≠ 0) : 4 * Real.pi * h ^ 2 * euclidKr h f 0 0 = ∫ u in Ioi (0 : ℝ), f u := by
  have hc : Continuous f := hf.1.continuous
  have hΦ : ∀ u, HasDerivAt (fun y ↦ -∫ t in Ioi y, f t) (iteratedDeriv 0 f u) u := fun u ↦ by
    have := (hasDerivAt_integral_Ioi hc hf.2 u).neg
    rw [neg_neg] at this
    rw [iteratedDeriv_zero]
    exact this
  have hΦR : ∀ u, R ≤ u → (fun y ↦ -∫ t in Ioi y, f t) u = 0 := fun u hu ↦ by
    simp only [neg_eq_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hf.2 t (hu.trans (le_of_lt ht))
  rw [four_pi_mul_euclidKr_zero hΦ (by simpa using hc) hΦR hh]
  simp

/-- `4π h² K_j^f(0) = -(-h²)^j f^{(j-1)}(0)` for `j ≥ 1` and a test function `f` of compact
support in `[0, R]`. -/
theorem four_pi_mul_euclidKr_zero_succ {R : ℝ} {f : ℝ → ℂ} (hf : IsTestFnBelow R f) {h : ℝ}
    (hh : h ≠ 0) (j : ℕ) :
    4 * Real.pi * h ^ 2 * euclidKr h f (j + 1) 0 =
      -(-(h : ℂ) ^ 2) ^ (j + 1) * iteratedDeriv j f 0 := by
  have hΦ : ∀ u, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f u) u := fun u ↦ by
    rw [iteratedDeriv_succ]
    exact ((hf.1.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _))
      u).hasDerivAt
  have hΦR : ∀ u, R + 1 ≤ u → iteratedDeriv j f u = 0 := fun u hu ↦
    iteratedDeriv_eq_zero_of_gt hf.2 j (by linarith)
  exact four_pi_mul_euclidKr_zero hΦ (hf.1.continuous_iteratedDeriv _
    (by exact_mod_cast le_top)) hΦR hh

/-- **The approximate kernel (18) on the diagonal.** For a test function `f` of compact support
in `[0, R]` whose derivatives vanish at `0`, and `J ≥ 1`,
`4π h² H_J^f(x, x) = ∫₀^∞ f + h² f(0) U₁(x, x)`. -/
theorem approxKernel_diag {R : ℝ} {f : ℝ → ℂ} (hf : IsTestFnBelow R f)
    (hf0 : ∀ j, 1 ≤ j → iteratedDeriv j f 0 = 0) (g : Metric X) {h : ℝ} (hh : h ≠ 0)
    {ψ : ℝ → ℝ} (hψ : ψ 0 = 1) {J : ℕ} (hJ : 1 ≤ J) (x : X) :
    4 * Real.pi * h ^ 2 * approxKernel g h f ψ J x x =
      (∫ u in Ioi (0 : ℝ), f u) + h ^ 2 * f 0 * transportX g 1 x x := by
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
  simp only [approxKernel, gdist_self, hψ, Complex.ofReal_one, one_mul, Finset.mul_sum]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∀ i ∈ Finset.range n, 4 * Real.pi * h ^ 2 *
      ((transportX g (i + 1 + 1) x x : ℂ) * euclidKr h f (i + 1 + 1) 0) = 0 := by
    intro i _
    rw [mul_left_comm, four_pi_mul_euclidKr_zero_succ hf hh, hf0 _ (by omega)]
    ring
  have h0 : 4 * Real.pi * h ^ 2 * ((transportX g 0 x x : ℂ) * euclidKr h f 0 0) =
      (transportX g 0 x x : ℂ) * ∫ u in Ioi (0 : ℝ), f u := by
    rw [mul_left_comm, four_pi_mul_euclidKr_zero_zero hf hh]
  have h1 : 4 * Real.pi * h ^ 2 * ((transportX g (0 + 1) x x : ℂ) * euclidKr h f (0 + 1) 0) =
      (transportX g 1 x x : ℂ) * (-(-(h : ℂ) ^ 2) ^ (0 + 1) * iteratedDeriv 0 f 0) := by
    rw [mul_left_comm, four_pi_mul_euclidKr_zero_succ hf hh]
  rw [Finset.sum_eq_zero hrest, zero_add, h0, h1]
  simp only [transportX, transportCoeff_zero_diag, iteratedDeriv_zero]
  push_cast
  ring

end Euclid

/-! ### The uniform diagonal expansion -/

section Expansion

/-- **The diagonal expansion of smooth multipliers** (§7.1, proof of Lemma 28). For a test
function `f` of compact support in `[0, R]` whose derivatives vanish at `0` (for instance `f`
constant near `0`),
`4π h² f(P)(x, x) = ∫₀^∞ f + h² f(0) U₁(x, x) + O(h^L) ‖f‖_{C^b}` uniformly in `x`, under the
bounds (16) of a finite order `n`. This follows from items 2 and 4 of Lemma 23 and the
evaluation of the Euclidean integrals (18) at the origin (`approxKernel_diag`). -/
theorem diag_expansion {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (L : ℕ) :
    ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ i, ∀ f : ℝ → ℂ, IsTestFnBelow R f → (∀ j, 1 ≤ j → iteratedDeriv j f 0 = 0) →
        ∀ x : X, ‖4 * Real.pi * h i ^ 2 * kerP (β i) (h i) f x x -
          ((∫ u in Ioi (0 : ℝ), f u) + h i ^ 2 * f 0 * transportX (β i) 1 x x)‖ ≤
            C * h i ^ L * cNorm b f := by
  obtain ⟨J₀, hJ₀⟩ := lemma23_remainder_multiplier (X := X) hσ R 0 L
  obtain ⟨b, n, hbn⟩ := hJ₀ (max J₀ 1) (le_max_left _ _)
  refine ⟨b, n, fun {ι} β h hb ↦ ?_⟩
  have hh := hb.1
  obtain ⟨r₀, hr₀, hrem⟩ := hbn β h hb
  obtain ⟨ψ, hψ⟩ := exists_isCutoff hr₀
  have hψ0 : ψ 0 = 1 := hψ.2.1.self_of_nhds
  have hR := hrem ψ hψ
  obtain ⟨A⟩ := exists_chartPieces (X := X)
  have hK : ∀ p, ∃ C : ℝ, ∀ (k : ι × {Ξ : ℝ → ℂ // IsTestFnBelow R Ξ}),
      ∀ q ∈ A.K p ×ˢ A.K p, ∀ j ≤ 0,
        ‖iteratedFDeriv ℝ j (inCharts₂ (A.pt p) (A.pt p)
          (remainderKernel (β k.1) (h k.1) k.2.1 ψ (max J₀ 1))) q‖ ≤
          C * (h k.1 ^ L * cNorm b k.2.1) := fun p ↦
    hR (A.pt p) (A.pt p) _ ((A.isCompact_K p).prod (A.isCompact_K p))
      (prod_mono (A.K_subset p) (A.K_subset p))
  choose Cp hCp using hK
  refine ⟨4 * Real.pi * ∑ p, |Cp p|, fun i f hf hf0 x ↦ ?_⟩
  obtain ⟨p, hxs, hxK⟩ := A.covers x
  have hxK' : extChartAt (𝓡 2) (A.pt p) x ∈ A.K p := interior_subset hxK
  have h1 := hCp p (i, ⟨f, hf⟩) (extChartAt (𝓡 2) (A.pt p) x, extChartAt (𝓡 2) (A.pt p) x)
    ⟨hxK', hxK'⟩ 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at h1
  simp only [inCharts₂, (extChartAt (𝓡 2) (A.pt p)).left_inv hxs, remainderKernel] at h1
  have hdiag := approxKernel_diag hf hf0 (β i) (hh i).1.ne' hψ0 (le_max_right J₀ 1) x
  have heq : 4 * Real.pi * h i ^ 2 * kerP (β i) (h i) f x x -
      ((∫ u in Ioi (0 : ℝ), f u) + h i ^ 2 * f 0 * transportX (β i) 1 x x) =
      ((4 * Real.pi * h i ^ 2 : ℝ) : ℂ) * (kerP (β i) (h i) f x x -
        approxKernel (β i) (h i) f ψ (max J₀ 1) x x) := by
    rw [mul_sub, ← hdiag]
    push_cast
    ring
  have hcn := cNorm_nonneg b f
  have hhL : 0 ≤ h i ^ L := pow_nonneg (hh i).1.le L
  have hh2 : h i ^ 2 ≤ 1 := pow_le_one₀ (hh i).1.le (hh i).2
  have hCp_le : |Cp p| ≤ ∑ p, |Cp p| :=
    Finset.single_le_sum (f := fun p ↦ |Cp p|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := Real.pi_pos; positivity)]
  calc 4 * Real.pi * h i ^ 2 * ‖kerP (β i) (h i) f x x -
        approxKernel (β i) (h i) f ψ (max J₀ 1) x x‖
      ≤ 4 * Real.pi * 1 * (|Cp p| * (h i ^ L * cNorm b f)) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    _ ≤ 4 * Real.pi * 1 * ((∑ p, |Cp p|) * (h i ^ L * cNorm b f)) := by gcongr
    _ = 4 * Real.pi * (∑ p, |Cp p|) * h i ^ L * cNorm b f := by ring

end Expansion

end HearSurface
