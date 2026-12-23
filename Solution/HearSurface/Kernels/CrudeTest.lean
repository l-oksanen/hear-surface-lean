module

public import Solution.HearSurface.Kernels.Superpose

/-!
# Derivatives of the remainder for test functions

For test functions `f_k` with `h^l |f_k^{(l)}| ≤ A_k` the remainder of the expansion (18) has `C^N` norm
`O(h^{-c} A_k)`, with `c` independent of the number `J` of terms (`exists_ckBound₂_test`). This applies
to a fixed multiplier and to the propagator `Ξ(λ) e^{-itλ/h}`, whose derivatives of order `l` are
`O(h^{-l})`.

The Euclidean integrals are smooth functions of `t = |Z|²` (`exists_smooth_euclidKr`), as superpositions
of Gaussians.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The superposition of the `i`-th derivatives in `t` of the Gaussians of index `0` with weight `w`. -/
def lapG (w : ℝ → ℂ) (v : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  ∫ ξ, w ξ * ((-(4 * zL ξ * v)⁻¹) ^ i * heatGauss (zL ξ) v 0 t)

theorem norm_inv_four_zL_le (ξ : ℝ) {v : ℝ} (hv : 0 < v) : ‖-(4 * zL ξ * v)⁻¹‖ ≤ v⁻¹ := by
  rw [norm_neg, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hv.le]
  refine inv_anti₀ hv (le_mul_of_one_le_left hv.le ?_)
  linarith [half_le_norm_zL ξ]

theorem continuous_heatGauss_zL {v : ℝ} (hv : 0 < v) (i j : ℕ) (t : ℝ) :
    Continuous fun ξ ↦ (-(4 * zL ξ * v)⁻¹) ^ i * heatGauss (zL ξ) v j t := by
  have hcz := continuous_zL
  have h0 : ∀ ξ, 4 * (Real.pi : ℂ) * zL ξ * (v : ℂ) ≠ 0 := fun ξ ↦ by
    have := zL_ne_zero ξ; have := hv.ne'; have := Real.pi_ne_zero
    simp_all
  have h0' : ∀ ξ, 4 * zL ξ * (v : ℂ) ≠ 0 := fun ξ ↦ by
    have := zL_ne_zero ξ; have := hv.ne'
    simp_all
  simp only [heatGauss]
  fun_prop (disch := first | exact h0 | exact h0')

/-- The Gaussian of index `0` for every real `t`. -/
theorem norm_heatGauss_zero_le (ξ : ℝ) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    ‖heatGauss (zL ξ) v 0 t‖ ≤ v⁻¹ * Real.exp (|t| * v⁻¹) := by
  have h1 : heatGauss (zL ξ) v 0 t = (Real.pi : ℂ)⁻¹ * (4 * zL ξ * v)⁻¹ *
      Complex.exp ((t : ℂ) * -(4 * zL ξ * v)⁻¹) := by
    rw [heatGauss, pow_zero, one_mul, div_eq_mul_inv, neg_mul, mul_neg]
    congr 1
    rw [← mul_inv]; congr 1; ring
  have h2 := norm_inv_four_zL_le ξ hv
  rw [h1, norm_mul, norm_mul, ← norm_neg (4 * zL ξ * (v : ℂ))⁻¹, Complex.norm_exp, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have h3 : ((t : ℂ) * -(4 * zL ξ * v)⁻¹).re ≤ |t| * v⁻¹ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
  have h4 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  calc _ ≤ 1 * v⁻¹ * Real.exp (|t| * v⁻¹) := by gcongr
    _ = _ := by ring

theorem hasDerivAt_lapG {w : ℝ → ℂ} (hc : Continuous w) (hw : Integrable w) {v : ℝ} (hv : 0 < v)
    (i : ℕ) (t : ℝ) : HasDerivAt (lapG w v i) (lapG w v (i + 1) t) t := by
  have hb : ∀ (i : ℕ) (ξ s : ℝ), s ∈ Metric.ball t 1 →
      ‖w ξ * ((-(4 * zL ξ * v)⁻¹) ^ i * heatGauss (zL ξ) v 0 s)‖ ≤
        ‖w ξ‖ * (v⁻¹ ^ i * (v⁻¹ * Real.exp ((|t| + 1) * v⁻¹))) := fun i ξ s hs ↦ by
    rw [norm_mul, norm_mul, norm_pow]
    have h1 := norm_inv_four_zL_le ξ hv
    have h2 := norm_heatGauss_zero_le ξ hv s
    have h3 : |s| ≤ |t| + 1 := by
      have h4 : |s - t| < 1 := by simpa [Real.dist_eq] using hs
      have := abs_add_le t (s - t)
      rw [add_sub_cancel] at this
      linarith
    have h5 : v⁻¹ * Real.exp (|s| * v⁻¹) ≤ v⁻¹ * Real.exp ((|t| + 1) * v⁻¹) := by gcongr
    have := h2.trans h5
    gcongr
  have hm : ∀ i s, AEStronglyMeasurable
      (fun ξ ↦ w ξ * ((-(4 * zL ξ * v)⁻¹) ^ i * heatGauss (zL ξ) v 0 s)) volume := fun i s ↦
    (hc.mul (continuous_heatGauss_zL hv i 0 s)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s ↦ hm i s)
    ((hw.norm.mul_const _).mono' (hm i t) (Eventually.of_forall fun ξ ↦
      hb i ξ t (Metric.mem_ball_self one_pos)))
    (F' := fun s ξ ↦ w ξ * ((-(4 * zL ξ * v)⁻¹) ^ (i + 1) * heatGauss (zL ξ) v 0 s)) (hm (i + 1) t)
    (Eventually.of_forall fun ξ s hs ↦ hb (i + 1) ξ s hs) (hw.norm.mul_const _)
    (Eventually.of_forall fun ξ s _ ↦ ?_)).2
  have h1 : HasDerivAt (heatGauss (zL ξ) v 0) (-(4 * zL ξ * v)⁻¹ * heatGauss (zL ξ) v 0 s) s := by
    have h2 := ((contDiff_heatGauss (zL ξ) v 0).differentiable (by simp) s).hasDerivAt
    rwa [congrFun (deriv_heatGauss (zL ξ) v 0) s] at h2
  refine ((h1.const_mul _).const_mul (w ξ)).congr_deriv ?_
  rw [pow_succ]; ring

theorem iteratedDeriv_lapG {w : ℝ → ℂ} (hc : Continuous w) (hw : Integrable w) {v : ℝ} (hv : 0 < v)
    (i : ℕ) : iteratedDeriv i (lapG w v 0) = lapG w v i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t ↦ (hasDerivAt_lapG hc hw hv i t).deriv

theorem contDiff_lapG {w : ℝ → ℂ} (hc : Continuous w) (hw : Integrable w) {v : ℝ} (hv : 0 < v) :
    ContDiff ℝ ∞ (lapG w v 0) :=
  contDiff_of_differentiable_iteratedDeriv fun i _ ↦ by
    rw [iteratedDeriv_lapG hc hw hv]
    exact fun t ↦ (hasDerivAt_lapG hc hw hv i t).differentiableAt

theorem norm_lapG_le {w : ℝ → ℂ} (hw : Integrable w) {v : ℝ} (hv : 0 < v) (i : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : ‖lapG w v i t‖ ≤ v⁻¹ ^ i * v⁻¹ * ∫ ξ, ‖w ξ‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw.norm.const_mul _) (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, mul_comm]
  have h1 := norm_heatGauss_le_pow (half_le_norm_zL ξ) (by rw [zL_re]; norm_num) hv 0 ht
  rw [pow_zero, pow_zero, one_mul, one_mul] at h1
  have h2 := norm_inv_four_zL_le ξ hv
  gcongr

theorem IsTestFnBelow.iteratedDeriv {R : ℝ} {f : ℝ → ℂ} (hf : IsTestFnBelow R f) (j : ℕ) :
    IsTestFnBelow (|R| + 1) (iteratedDeriv j f) := by
  refine ⟨?_, fun x hx ↦ iteratedDeriv_eq_zero_of_gt hf.2 j (by linarith [le_abs_self R])⟩
  rw [iteratedDeriv_eq_iterate]
  exact hf.1.iterate_deriv j

/-- **The Euclidean integrals are smooth functions of `|Z|²`.** For a test function `f` they have
derivatives of order `i` of size `h^{2j - 2 - 2i} sup_{l ≤ j + 2} |f^{(l)}|`. -/
theorem exists_smooth_euclidKr (R : ℝ) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → ℂ, IsTestFnBelow R f → ∀ h : ℝ, 0 < h → ∃ G : ℕ → ℝ → ℂ,
      (∀ j, ContDiff ℝ ∞ (G j)) ∧ (∀ j r, euclidKr h f j r = G j (r ^ 2)) ∧
      ∀ j ≤ J, ∀ M : ℝ, (∀ l ≤ j + 2, ∀ x, 0 ≤ x → ‖_root_.iteratedDeriv l f x‖ ≤ M) →
        ∀ i t, 0 ≤ t → ‖iteratedFDeriv ℝ i (G j) t‖ ≤
          C * ((h ^ 2) ^ j * ((h ^ 2)⁻¹ ^ i * (h ^ 2)⁻¹) * M) := by
  obtain ⟨C, hC⟩ := exists_laplaceWeight (|R| + 1) 0
  refine ⟨|C|, abs_nonneg C, fun f hf h hh ↦ ?_⟩
  have hv : 0 < h ^ 2 := pow_pos hh 2
  have hM : ∀ j, ∃ M : ℝ, ∀ l ≤ j + 2, ∀ x, 0 ≤ x → ‖_root_.iteratedDeriv l f x‖ ≤ M := fun j ↦
    ⟨cNorm (j + 2) f, fun l hl x hx ↦ hf.norm_iteratedDeriv_le_cNorm hl hx⟩
  have hM' : ∀ j M, (∀ l ≤ j + 2, ∀ x, 0 ≤ x → ‖_root_.iteratedDeriv l f x‖ ≤ M) →
      ∀ l ≤ 0 + 2, ∀ x, 0 ≤ x → ‖_root_.iteratedDeriv l (_root_.iteratedDeriv j f) x‖ ≤ M :=
    fun j M h l hl x hx ↦ by
      rw [iteratedDeriv_iteratedDeriv']; exact h _ (by omega) x hx
  -- the optimal bound of the derivatives
  set S : ℕ → ℝ := fun j ↦ sInf {M | 0 ≤ M ∧ ∀ l ≤ j + 2, ∀ x, 0 ≤ x → ‖_root_.iteratedDeriv l f x‖ ≤ M}
    with hS
  have hne : ∀ j, {M | 0 ≤ M ∧ ∀ l ≤ j + 2, ∀ x, 0 ≤ x → ‖_root_.iteratedDeriv l f x‖ ≤ M}.Nonempty :=
    fun j ↦ by
      obtain ⟨M, hM⟩ := hM j
      exact ⟨M, (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0 le_rfl), hM⟩
  have hbb : ∀ j, BddBelow
      {M | 0 ≤ M ∧ ∀ l ≤ j + 2, ∀ x, 0 ≤ x → ‖_root_.iteratedDeriv l f x‖ ≤ M} := fun j ↦
    ⟨0, fun M hM ↦ hM.1⟩
  have hSb : ∀ j, ∀ l ≤ j + 2, ∀ x, 0 ≤ x → ‖_root_.iteratedDeriv l f x‖ ≤ S j := fun j l hl x hx ↦
    le_csInf (hne j) fun M hM ↦ hM.2 l hl x hx
  choose w hwc hwi hwr hwb using fun j ↦
    hC (_root_.iteratedDeriv j f) (hf.iteratedDeriv j).1 (hf.iteratedDeriv j).2 (S j) (hM' j _ (hSb j))
  have hwi' : ∀ j, Integrable (w j) := fun j ↦
    (integrable_norm_iff (hwc j).aestronglyMeasurable).1 (by simpa using hwi j)
  refine ⟨fun j t ↦ (-(h : ℂ) ^ 2) ^ j * lapG (w j) (h ^ 2) 0 t,
    fun j ↦ contDiff_const.mul (contDiff_lapG (hwc j) (hwi' j) hv), fun j r ↦ ?_,
    fun j hj M hMj i t ht ↦ ?_⟩
  · have hL : IsLaplaceWeight (_root_.iteratedDeriv j f) (w j) := ⟨hwc j, hwr j⟩
    have h1 := hL.euclidKr_eq_integral (j := 0) (by simpa using hwi j) hh r
    have h2 : euclidKr h f j r =
        (-(h : ℂ) ^ 2) ^ j * euclidKr h (_root_.iteratedDeriv j f) 0 r := by
      simp only [euclidKr, euclidK, pow_zero, mul_one, iteratedDeriv_zero]
      rw [mul_left_comm, ← integral_const_mul ((-(h : ℂ) ^ 2) ^ j)]
      congr 2
      funext ξ
      ring
    rw [h2, h1]
    simp only [lapG, pow_zero, one_mul]
  · have hSM : S j ≤ M :=
      csInf_le (hbb j) ⟨(norm_nonneg _).trans (hMj 0 (Nat.zero_le _) 0 le_rfl), hMj⟩
    have hS0 : 0 ≤ S j := (norm_nonneg _).trans (hSb j 0 (Nat.zero_le _) 0 le_rfl)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field,
      iteratedDeriv_lapG (hwc j) (hwi' j) hv, norm_mul, norm_pow, norm_neg, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hh.le]
    have h1 := norm_lapG_le (hwi' j) hv i ht
    have h2 : ∫ ξ, ‖w j ξ‖ ≤ C * S j := by simpa using hwb j
    have h3 : C * S j ≤ |C| * M := mul_le_mul (le_abs_self C) hSM hS0 (abs_nonneg C)
    have h4 : 0 ≤ (h ^ 2)⁻¹ ^ i * (h ^ 2)⁻¹ := by positivity
    calc _ ≤ (h ^ 2) ^ j * ((h ^ 2)⁻¹ ^ i * (h ^ 2)⁻¹ * (|C| * M)) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) h4)
      _ = _ := by ring

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The decay of a test function of `h² λ`. -/
theorem IsTestFnBelow.norm_scale_mul_le {R : ℝ} {f : ℝ → ℂ} (hf : IsTestFnBelow R f) {h : ℝ}
    (hh : 0 < h ∧ h ≤ 1) {M : ℝ} (hM : ∀ x, 0 ≤ x → ‖f x‖ ≤ M) (q : ℕ) {lam : ℝ} (hl : 0 ≤ lam) :
    ‖f (h ^ 2 * lam)‖ * (1 + lam) ^ q ≤ (1 + |R|) ^ q * (h⁻¹ ^ (2 * q) * M) := by
  have hv : 0 < h ^ 2 := pow_pos hh.1 2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  have hh0 := hh.1
  rcases le_or_gt R (h ^ 2 * lam) with h1 | h1
  · rw [hf.2 _ h1, norm_zero, zero_mul]; positivity
  · have h2 : 1 + lam ≤ (1 + |R|) * h⁻¹ ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hv]
      have : h ^ 2 ≤ 1 := pow_le_one₀ hh.1.le hh.2
      nlinarith [le_abs_self R]
    calc _ ≤ M * ((1 + |R|) * h⁻¹ ^ 2) ^ q := by
          gcongr
          exact hM _ (by positivity)
      _ = _ := by rw [mul_pow, ← pow_mul]; ring

theorem IsTestFnBelow.fastDecay_scale {R : ℝ} {f : ℝ → ℂ} (hf : IsTestFnBelow R f) {h : ℝ}
    (hh : 0 < h ∧ h ≤ 1) : FastDecay fun lam ↦ f (h ^ 2 * lam) := fun q ↦
  ⟨_, fun _ hl ↦ hf.norm_scale_mul_le hh (M := cNorm 0 f)
    (fun x hx ↦ by simpa using hf.norm_iteratedDeriv_le_cNorm (k := 0) le_rfl hx) q hl⟩

/-- The exponent of the loss of `N` derivatives for test functions. -/
def testLoss (N : ℕ) : ℕ := 3 * kerExp N + 4 * N + 4

/-- **The remainder for test functions is smooth in charts.** -/
theorem contDiffOn_remainderKernel_test (g : Metric X) {R : ℝ} {f : ℝ → ℂ} (hf : IsTestFnBelow R f)
    {h : ℝ} (hh : 0 < h ∧ h ≤ 1) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (x₀ y₀ : X) :
    ContDiffOn ℝ ∞ (inCharts₂ x₀ y₀ (remainderKernel g h f ψ J))
      ((extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target) := by
  obtain ⟨C, -, hC⟩ := exists_smooth_euclidKr R J
  obtain ⟨G, hG, hGe, -⟩ := hC f hf h hh.1
  have h1 := approxKernel_eq_transportSum g h f ψ J (G := G) fun j _ r _ ↦ hGe j r
  have h2 : inCharts₂ x₀ y₀ (remainderKernel g h f ψ J) = fun q ↦
      inCharts₂ x₀ y₀ (fun x y ↦ kernel g (fun lam ↦ f (h ^ 2 * lam)) (toW g x) (toW g y)) q -
        inCharts₂ x₀ y₀ (transportSum g ψ J G) q := by
    funext q
    simp only [inCharts₂, remainderKernel, h1]
    rfl
  rw [h2]
  exact (contDiffOn_kernel g (hf.fastDecay_scale hh) x₀ y₀).1.sub
    (contDiffOn_transportSum g hψ J (fun j _ ↦ hG j) x₀ y₀)

/-- **The derivatives of the remainder for test functions.** The loss of powers of `h` does not depend
on `J`. -/
theorem exists_ckBound₂_test {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (J N : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∀ r₀, IsJetRadius σ n β h r₀ → ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ →
        ∀ {μ : Type} (e : μ → ι) (f : μ → ℝ → ℂ) (A : μ → ℝ), (∀ k, IsTestFnBelow R (f k)) →
          (∀ k, ∀ l ≤ J + 2, ∀ x, 0 ≤ x → ‖iteratedDeriv l (f k) x‖ * h (e k) ^ l ≤ A k) →
          CkBound₂ N (fun k ↦ remainderKernel (β (e k)) (h (e k)) (f k) ψ J)
            (fun k ↦ (h (e k) ^ testLoss N)⁻¹ * A k) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : 2 * σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨n₁, hK⟩ := exists_ckBound₂_kernel (X := X) hσ0 N
  obtain ⟨C, hC0, hC⟩ := exists_smooth_euclidKr R J
  refine ⟨max n₁ (N + 2 * J + 4), fun {ι} β h hb r₀ hrad ψ hψ {μ} e f A hf hfA ↦ ?_⟩
  have hT := exists_ckBound₂_transportSum hb hrad
  have hinj := hrad.2.1
  have hh := fun k ↦ hb.1 (e k)
  have hhi : ∀ k, 1 ≤ (h (e k))⁻¹ := fun k ↦ (one_le_inv₀ (hh k).1).2 (hh k).2
  have hA0 : ∀ k, 0 ≤ A k := fun k ↦
    (mul_nonneg (norm_nonneg _) (pow_nonneg (hh k).1.le _)).trans (hfA k 0 (Nat.zero_le _) 0 le_rfl)
  -- the kernel
  have k1 := hK (fun k ↦ β (e k)) (fun k ↦ h (e k))
    ((hb.mono (by exact_mod_cast le_max_left _ _)).comp e) (fun k ↦ (h (e k))⁻¹) hhi
    (fun k ↦ hb.rpow_neg_le hσ (e k)) (fun k lam ↦ f k (h (e k) ^ 2 * lam))
    (fun k ↦ (1 + |R|) ^ kerExp N * ((h (e k))⁻¹ ^ (2 * kerExp N) * A k))
    (fun k ↦ (hf k).fastDecay_scale (hh k))
    fun k lam hl ↦ (hf k).norm_scale_mul_le (hh k)
      (fun x hx ↦ by simpa using hfA k 0 (Nat.zero_le _) x hx) _ hl
  -- the approximate kernel
  choose G hG hGe hGb using fun k ↦ hC (f k) (hf k) (h (e k)) (hh k).1
  have k2 := hT J N (by exact_mod_cast le_max_right _ _) ψ hψ e
    (fun k ↦ (h (e k) ^ 2)⁻¹) (fun k ↦ C * ((h (e k))⁻¹ ^ 4 * A k)) G
    (fun k ↦ by rw [← inv_pow]; exact one_le_pow₀ (hhi k))
    (fun k ↦ (hb.rpow_neg_le hσ (e k)).trans (by
      rw [← inv_pow]; exact le_self_pow₀ (hhi k) two_ne_zero))
    (fun k j _ ↦ hG k j)
    (fun k j hj i _ t ht ↦ by
      have h0 := (hh k).1
      have hp : 0 < h (e k) ^ (j + 2) := pow_pos h0 _
      refine (hGb k j hj (A k * (h (e k) ^ (j + 2))⁻¹) (fun l hl x hx ↦ ?_) i t ht.1).trans ?_
      · rw [← div_eq_mul_inv, le_div_iff₀ hp]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le (hh k).2 hl)
          (norm_nonneg _)).trans (hfA k l (by omega) x hx)
      · have h1 : h (e k) ^ j ≤ h (e k) ^ (2 * σ * j) := by
          rw [← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_ge h0 (hh k).2 ?_
          have : (0 : ℝ) ≤ j := by positivity
          nlinarith
        have h2 : (h (e k) ^ 2) ^ j * (h (e k) ^ (j + 2))⁻¹ * (h (e k) ^ 2)⁻¹ =
            h (e k) ^ j * (h (e k))⁻¹ ^ 4 := by
          field_simp
          ring
        calc _ = C * ((h (e k) ^ 2) ^ j * (h (e k) ^ (j + 2))⁻¹ * (h (e k) ^ 2)⁻¹) * A k *
              (h (e k) ^ 2)⁻¹ ^ i := by ring
          _ = C * ((h (e k))⁻¹ ^ 4 * A k) * h (e k) ^ j * (h (e k) ^ 2)⁻¹ ^ i := by rw [h2]; ring
          _ ≤ _ := by
            have := hA0 k
            gcongr)
  -- the difference
  intro x₀ y₀ K hKc hKt
  obtain ⟨D₁, hD₁⟩ := k1 x₀ y₀ K hKc hKt
  obtain ⟨D₂, hD₂⟩ := k2 x₀ y₀ K hKc hKt
  refine ⟨|D₁| * (1 + |R|) ^ kerExp N + |D₂| * C, fun k q hq j hj ↦ ?_⟩
  have h1 := approxKernel_eq_transportSum (β (e k)) (h (e k)) (f k) ψ J (G := G k)
    fun j _ r _ ↦ hGe k j r
  have h2 : inCharts₂ x₀ y₀ (remainderKernel (β (e k)) (h (e k)) (f k) ψ J) = fun q ↦
      inCharts₂ x₀ y₀ (fun x y ↦ kernel (β (e k)) (fun lam ↦ f k (h (e k) ^ 2 * lam))
        (toW (β (e k)) x) (toW (β (e k)) y)) q -
        inCharts₂ x₀ y₀ (transportSum (β (e k)) ψ J (G k)) q := by
    funext q
    simp only [inCharts₂, remainderKernel, h1]
    rfl
  have hO := ((isOpen_extChartAt_target (I := 𝓡 2) x₀).prod
    (isOpen_extChartAt_target (I := 𝓡 2) y₀)).mem_nhds (hKt hq)
  have s1 := ((contDiffOn_kernel (β (e k)) ((hf k).fastDecay_scale (hh k)) x₀ y₀).1.contDiffAt
    hO).of_le (natCast_le_infty j)
  have s2 := ((contDiffOn_transportSum (β (e k)) (hψ.mono (hinj (e k))) J (fun j _ ↦ hG k j)
    x₀ y₀).contDiffAt hO).of_le (natCast_le_infty j)
  rw [h2, fun_iteratedFDeriv_sub_apply s1 s2]
  refine (norm_sub_le _ _).trans ?_
  have hU := hhi k
  have hU0 : 0 ≤ (h (e k))⁻¹ := zero_le_one.trans hU
  have hA := hA0 k
  change _ ≤ _ * ((h (e k) ^ testLoss N)⁻¹ * A k)
  rw [← inv_pow, add_mul]
  refine add_le_add ((hD₁ k q hq j hj).trans ?_) ((hD₂ k q hq j hj).trans ?_)
  · calc _ ≤ |D₁| * ((h (e k))⁻¹ ^ kerExp N *
          ((1 + |R|) ^ kerExp N * ((h (e k))⁻¹ ^ (2 * kerExp N) * A k))) := by
          gcongr; exact le_abs_self _
      _ = |D₁| * (1 + |R|) ^ kerExp N * ((h (e k))⁻¹ ^ (kerExp N + 2 * kerExp N) * A k) := by
          rw [pow_add]; ring
      _ ≤ _ := by
          gcongr
          rw [testLoss]; omega
  · calc _ ≤ |D₂| * ((h (e k) ^ 2)⁻¹ ^ (2 * N) * (C * ((h (e k))⁻¹ ^ 4 * A k))) := by
          gcongr; exact le_abs_self _
      _ = |D₂| * C * ((h (e k))⁻¹ ^ (4 * N + 4) * A k) := by
          rw [← inv_pow, ← pow_mul, pow_add]; ring
      _ ≤ _ := by
          gcongr
          rw [testLoss]; omega

end HearSurface
