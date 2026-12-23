module

public import Solution.HearSurface.Kernels.Traces
public import Solution.HearSurface.LocalTests.Cyclic
public import Solution.HearSurface.Kernels.TruncTrace

/-!
# Lemma 26, item 2: the heat representation of the cyclic sums

* `norm_cyclicPartial_heat_le`, `lemma26_heat_rep`: the representation (24) and its bound.
* `lemma26_heat_rep_weight`: the representation of the cyclic sums of a function with a weight.
* `lemma26_weight_Gk`, `lemma26_weight_Gk_heat`: the weights of `G_k`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

section HeatRep

/-! ### The heat factors -/

theorem norm_cexp_neg_heat (z : ℂ) (s x : ℝ) :
    ‖Complex.exp (-(z * (s * x : ℝ)))‖ = Real.exp (-(z.re * (s * x))) := by
  rw [Complex.norm_exp]
  simp

/-- The first `N` eigenvectors, as an orthonormal family. -/
theorem orthonormal_eigenvectorC_fin (g : Metric X) (N : ℕ) :
    Orthonormal ℂ fun a : Fin N ↦ eigenvectorC g a := by
  have h : Orthonormal ℂ (eigenvectorC g) := by
    have h := (eigenbasisC g).orthonormal
    rwa [show (eigenbasisC g : ℕ → L2C g) = eigenvectorC g from funext (eigenbasisC_apply g)] at h
  exact h.comp _ Fin.val_injective

/-- The cyclic sum of the entries of `V_j` with the heat factors `e^{-z s_j μ}` at the nodes. -/
def heatCycle (g : Metric X) (h : ℝ) (z : ℂ) {k : ℕ} (V : Fin k → (L2C g →L[ℂ] L2C g)) (N : ℕ)
    (s : Fin k → ℝ) : ℂ :=
  ∑ i : Fin k → Fin N, (∏ j, Complex.exp (-(z * (s j * (h ^ 2 * eigenvalue g (i j)) : ℝ)))) *
    ∏ j, ⟪eigenvectorC g (i j), V j (eigenvectorC g (i (finRotate k j)))⟫_ℂ

theorem continuous_heatCycle (g : Metric X) (h : ℝ) (z : ℂ) {k : ℕ}
    (V : Fin k → (L2C g →L[ℂ] L2C g)) (N : ℕ) : Continuous (heatCycle g h z V N) := by
  unfold heatCycle
  fun_prop

/-- The bound of the cyclic sum with heat factors on the simplex, for `Re z ≥ 1/2`: one of the
coordinates is at least `1/k`. -/
theorem norm_heatCycle_le (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 1 / 2 ≤ z.re) {k : ℕ}
    (hk : 1 ≤ k) (V : Fin k → (L2C g →L[ℂ] L2C g)) (N : ℕ) {s : Fin k → ℝ} (hs : ∀ j, 0 ≤ s j)
    (hs1 : ∑ j, s j = 1) :
    ‖heatCycle g h z V N s‖ ≤
      (∑' a, Real.exp (-(h ^ 2 / (2 * k)) * eigenvalue g a)) * ∏ j, ‖V j‖ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨p, hp⟩ : ∃ p, 1 / (k : ℝ) ≤ s p := by
    by_contra hcon
    push Not at hcon
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have := Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hcon j
    rw [hs1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hk0.ne'] at this
    exact lt_irrefl _ this
  have hmu : ∀ a, 0 ≤ h ^ 2 * eigenvalue g a := fun a ↦
    mul_nonneg (sq_nonneg _) (eigenvalue_nonneg g a)
  have hsum := summable_exp_neg_mul_eigenvalue g (t := h ^ 2 / (2 * k)) (by positivity)
  have key := norm_sum_cycle_le
    (V := fun j ↦ (Matrix.of fun a b : Fin N ↦
      ⟪eigenvectorC g a, V j (eigenvectorC g b)⟫_ℂ : Matrix (Fin N) (Fin N) ℂ))
    (d := fun j a ↦ Complex.exp (-(z * (s j * (h ^ 2 * eigenvalue g a) : ℝ))))
    (c := fun _ ↦ 1) (M := fun j ↦ ‖V j‖) p (fun j a ↦ by
      rw [norm_cexp_neg_heat, Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (by linarith) (mul_nonneg (hs j) (hmu a)))
    (fun _ ↦ zero_le_one) (fun j ↦ norm_compress_le (orthonormal_eigenvectorC_fin g N) (V j))
  refine key.trans ?_
  rw [Finset.prod_const_one, one_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  calc ∑ a : Fin N, ‖Complex.exp (-(z * (s p * (h ^ 2 * eigenvalue g a) : ℝ)))‖
      ≤ ∑ a : Fin N, Real.exp (-(h ^ 2 / (2 * k)) * eigenvalue g a) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [norm_cexp_neg_heat, Real.exp_le_exp]
        have h1 : 1 / (2 * k) ≤ z.re * s p := by
          calc 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by field_simp
            _ ≤ z.re * s p := by gcongr
        have h2 := mul_le_mul_of_nonneg_right h1 (hmu a)
        calc -(z.re * (s p * (h ^ 2 * eigenvalue g a)))
            = -(z.re * s p * (h ^ 2 * eigenvalue g a)) := by ring
          _ ≤ -(1 / (2 * k) * (h ^ 2 * eigenvalue g a)) := neg_le_neg h2
          _ = _ := by ring
    _ = ∑ a ∈ Finset.range N, Real.exp (-(h ^ 2 / (2 * k)) * eigenvalue g a) :=
        (Finset.sum_range fun a ↦ Real.exp (-(h ^ 2 / (2 * k)) * eigenvalue g a)).symm
    _ ≤ _ := hsum.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le

/-- The partial cyclic sums of `E_z` as integrals over the simplex. -/
theorem cyclicPartial_heat_eq (g : Metric X) (h : ℝ) (z : ℂ) {k : ℕ}
    (V : Fin k → (L2C g →L[ℂ] L2C g)) (N : ℕ) :
    cyclicPartial g h (fun lam ↦ Complex.exp (-(z * lam))) V N =
      (-z) ^ (k - 1) * simplexIntegral k (heatCycle g h z V N) := by
  have hcpt : IsCompact (simplexChart (k - 1)) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_simplexChart _)
      ((Metric.isBounded_Icc (0 : Fin (k - 1) → ℝ) 1).subset fun t ht ↦
        ⟨fun l ↦ ht.1 l, fun l ↦ (mem_Icc_of_mem_simplexChart ht l).2⟩)
  simp only [cyclicPartial, divDiff, iteratedDeriv_cexp_neg_mul, simplexIntegral, heatCycle]
  rw [integral_finsetSum _ fun i _ ↦ (Continuous.continuousOn (by
    have := continuous_simplexPoint' (k := k)
    fun_prop)).integrableOn_compact hcpt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_mul_const, mul_assoc]
  congr 3
  funext s
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_neg_distrib]

/-- **Lemma 26, Step 1, the bound of the finite cyclic sums.** For `Re z = 1/2`, the partial
cyclic sums of `E_z` are bounded by `C (1 + |z|)^{k-1}`, uniformly in the number of
eigenvectors. In the paper: the partial sum is `(-z)^{k-1}` times the integral over the simplex
of the traces of the compressed products; for each point of the simplex one heat factor has time
at least `1/k`, so trace norm at most `Tr e^{-P/(2k)}`, and the other factors have operator norm
at most `‖V_j‖`. -/
theorem norm_cyclicPartial_heat_le (g : Metric X) {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k)
    (V : Fin k → (L2C g →L[ℂ] L2C g)) :
    ∃ C : ℝ, ∀ z : ℂ, z.re = 1 / 2 → ∀ N,
      ‖cyclicPartial g h (fun lam ↦ Complex.exp (-(z * lam))) V N‖ ≤ C * (1 + ‖z‖) ^ (k - 1) := by
  set S : ℝ := (∑' a, Real.exp (-(h ^ 2 / (2 * k)) * eigenvalue g a)) * ∏ j, ‖V j‖
  have hS : 0 ≤ S := mul_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have := isFiniteMeasure_restrict_simplexChart (k - 1)
  refine ⟨S * (volume.restrict (simplexChart (k - 1))).real univ, fun z hz N ↦ ?_⟩
  rw [cyclicPartial_heat_eq, norm_mul, norm_pow, norm_neg]
  have h1 : ‖simplexIntegral k (heatCycle g h z V N)‖ ≤
      S * (volume.restrict (simplexChart (k - 1))).real univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [ae_restrict_mem (measurableSet_simplexChart _)] with s hs
    exact norm_heatCycle_le g hh hz.ge hk V N (simplexPoint_nonneg_of_mem hs)
      (sum_simplexPoint_eq_one hk s)
  rw [mul_comm]
  gcongr
  linarith

/-- **The limit of the cyclic sums with heat factors** at a point with positive coordinates. -/
theorem tendsto_heatCycle_trace (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2)
    {n : ℕ} (V : Fin (n + 1) → (L2C g →L[ℂ] L2C g)) {s : Fin (n + 1) → ℝ} (hs : ∀ j, 0 < s j) :
    Tendsto (fun N ↦ heatCycle g h z V N (s ∘ (finRotate (n + 1)).symm)) atTop
      (𝓝 (heatProduct g h z V s).trace) := by
  have hbd : ∀ j, BoundedOnIci fun lam ↦ heatFn z (s j) (h ^ 2 * lam) := fun j ↦ by
    refine ⟨1, fun lam hlam ↦ ?_⟩
    have e : heatFn z (s j) (h ^ 2 * lam) = Complex.exp (-(z * (s j * (h ^ 2 * lam) : ℝ))) := by
      unfold heatFn; push_cast; ring_nf
    simp only [e]
    rw [norm_cexp_neg_heat, Real.exp_le_one_iff, neg_nonpos, hz]
    have : 0 ≤ lam := hlam
    have := (hs j).le
    positivity
  have hsum : Summable fun a ↦ ‖heatFn z (s (Fin.last n)) (h ^ 2 * eigenvalue g a)‖ := by
    refine (summable_exp_neg_mul_eigenvalue g (t := s (Fin.last n) * h ^ 2 / 2)
      (by have := hs (Fin.last n); positivity)).congr fun a ↦ ?_
    have e : heatFn z (s (Fin.last n)) (h ^ 2 * eigenvalue g a) =
        Complex.exp (-(z * (s (Fin.last n) * (h ^ 2 * eigenvalue g a) : ℝ))) := by
      unfold heatFn; push_cast; ring_nf
    rw [e, norm_cexp_neg_heat, hz]
    congr 1; ring
  have key := tendsto_sum_cycle_trace (eigenbasisC g) V (fun j ↦ opP g h (heatFn z (s j)))
    (fun j a ↦ heatFn z (s j) (h ^ 2 * eigenvalue g a)) (fun j a ↦ by
      rw [eigenbasisC_apply]; exact funCalcC_eigenvectorC g (hbd j) a) hsum
    (funCalcC_mem_traceClass g hsum)
  refine key.congr fun N ↦ ?_
  unfold heatCycle
  -- the factor `e^{-z s_{j+1} μ(i_{j+1})}` belongs to the node `j + 1`
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [eigenbasisC_apply]
  congr 1
  refine Eq.trans ?_ (Equiv.prod_comp (finRotate (n + 1)) _)
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply, heatFn]
  push_cast
  ring_nf

/-- **Lemma 26, item 2, (24).** For `E_z(λ) = e^{-zλ}`, `Re z = 1/2`, and bounded operators
`V_j`, the cyclic partial sums converge to
`(-z)^{k-1} ∫_{Σ_{k-1}} Tr(V₁ e^{-z s₁ P} ⋯ V_k e^{-z s_k P}) ds`. -/
theorem lemma26_heat_rep (g : Metric X) {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z.re = 1 / 2) (V : Fin k → (L2C g →L[ℂ] L2C g)) :
    Tendsto (cyclicPartial g h (fun lam ↦ Complex.exp (-(z * lam))) V) atTop
      (𝓝 ((-z) ^ (k - 1) * simplexIntegral k fun s ↦ (heatProduct g h z V s).trace)) := by
  rw [show cyclicPartial g h (fun lam ↦ Complex.exp (-(z * lam))) V = fun N ↦
    (-z) ^ (k - 1) * simplexIntegral k (heatCycle g h z V N) from
    funext fun N ↦ cyclicPartial_heat_eq g h z V N]
  refine Tendsto.const_mul _ ?_
  have hrot : ∀ N, simplexIntegral k (heatCycle g h z V N) =
      simplexIntegral k fun s ↦ heatCycle g h z V N (s ∘ (finRotate k).symm) := fun N ↦ by
    rw [← simplexIntegral_comp_finRotate k fun s ↦ heatCycle g h z V N (s ∘ (finRotate k).symm)]
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  simp only [hrot]
  set S : ℝ := (∑' a, Real.exp (-(h ^ 2 / (2 * k)) * eigenvalue g a)) * ∏ j, ‖V j‖
  have := isFiniteMeasure_restrict_simplexChart (k - 1)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ S) (fun N ↦ ?_) (integrable_const S)
    (fun N ↦ ?_) ?_
  · have h1 := continuous_simplexPoint' (k := k)
    exact ((continuous_heatCycle g h z V N).comp
      (continuous_pi fun j ↦ (continuous_apply _).comp h1)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_simplexChart _)] with s hs
    refine norm_heatCycle_le g hh hz.ge hk V N
      (fun j ↦ simplexPoint_nonneg_of_mem hs ((finRotate k).symm j)) ?_
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp (finRotate k).symm (simplexPoint s), sum_simplexPoint_eq_one hk]
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hpos : ∀ᵐ s ∂(volume.restrict (simplexChart (n + 1 - 1))),
        ∀ j, 0 < simplexPoint (k := n + 1) s j := by
      rcases n with _ | n
      · refine Eventually.of_forall fun s j ↦ ?_
        have := sum_simplexPoint_eq_one (k := 1) le_rfl s
        rw [Fin.sum_univ_one] at this
        rw [show j = 0 from Fin.ext (by omega), this]
        exact one_pos
      · exact ae_simplexPoint_pos n
    filter_upwards [hpos] with s hs
    exact tendsto_heatCycle_trace g hh hz V hs

/-- **Lemma 26, item 2**, weights. If `G` is smooth and `G(λ) = ∫ w(ξ) E_{1/2 - iξ}(λ) dξ` for
`λ ≥ 0` with a measurable weight `w` and `∫ (1 + |ξ|)^{k-1} |w(ξ)| dξ < ∞`, the cyclic partial
sums converge to the integral of (24) against `w`. -/
theorem lemma26_heat_rep_weight (g : Metric X) {h : ℝ} (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) {w : ℝ → ℂ}
    (hwm : AEStronglyMeasurable w)
    (hw : Integrable fun ξ ↦ (1 + |ξ|) ^ (k - 1) * ‖w ξ‖)
    (hGw : ∀ lam, 0 ≤ lam →
      G lam = ∫ ξ, w ξ * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam)))
    (V : Fin k → (L2C g →L[ℂ] L2C g)) :
    Tendsto (cyclicPartial g h G V) atTop
      (𝓝 (∫ ξ, w ξ * ((-(1 / 2 - Complex.I * ξ)) ^ (k - 1) *
        simplexIntegral k fun s ↦ (heatProduct g h (1 / 2 - Complex.I * ξ) V s).trace))) := by
  set E : ℝ → ℝ → ℂ := fun ξ lam ↦ Complex.exp (-((1 / 2 - Complex.I * ξ) * lam)) with hE
  set P : ∀ N, (Fin k → Fin N) → ℂ := fun N i ↦
    ∏ j, ⟪eigenvectorC g (i j), V j (eigenvectorC g (i (finRotate k j)))⟫_ℂ with hP
  have hxnn : ∀ N (i : Fin k → Fin N) j, 0 ≤ h ^ 2 * eigenvalue g (i j) := fun N i j ↦
    mul_nonneg (sq_nonneg _) (eigenvalue_nonneg _ _)
  have hdd := fun N (i : Fin k → Fin N) ↦
    divDiff_eq_integral_weight hG hwm hw hGw (fun j ↦ h ^ 2 * eigenvalue g (i j)) (hxnn N i)
  have hterm : ∀ N (i : Fin k → Fin N), Integrable (fun ξ ↦
      w ξ * divDiff (E ξ) (fun j ↦ h ^ 2 * eigenvalue g (i j)) * P N i) :=
    fun N i ↦ (hdd N i).1.mul_const _
  have hsum : ∀ N, (fun ξ ↦ w ξ * cyclicPartial g h (E ξ) V N) =
      fun ξ ↦ ∑ i, w ξ * divDiff (E ξ) (fun j ↦ h ^ 2 * eigenvalue g (i j)) * P N i := by
    intro N
    funext ξ
    simp only [cyclicPartial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrepN : ∀ N, cyclicPartial g h G V N = ∫ ξ, w ξ * cyclicPartial g h (E ξ) V N := by
    intro N
    rw [hsum N, integral_finsetSum _ fun i _ ↦ hterm N i]
    simp only [cyclicPartial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hdd N i).2, integral_mul_const]
  obtain ⟨C, hC⟩ := norm_cyclicPartial_heat_le g hh hk V
  have hmeasN : ∀ N, AEStronglyMeasurable (fun ξ ↦ w ξ * cyclicPartial g h (E ξ) V N) := by
    intro N
    rw [hsum N]
    exact (integrable_finsetSum _ fun i _ ↦ hterm N i).aestronglyMeasurable
  rw [show cyclicPartial g h G V = fun N ↦ ∫ ξ, w ξ * cyclicPartial g h (E ξ) V N from
    funext hrepN]
  refine tendsto_integral_of_dominated_convergence
    (fun ξ ↦ |C| * 2 ^ (k - 1) * ((1 + |ξ|) ^ (k - 1) * ‖w ξ‖)) hmeasN (hw.const_mul _)
    (fun N ↦ Eventually.of_forall fun ξ ↦ ?_) (Eventually.of_forall fun ξ ↦ ?_)
  · have hz : (1 / 2 - Complex.I * ξ).re = 1 / 2 := by simp
    have h1 := hC _ hz N
    have h2 : 1 + ‖1 / 2 - Complex.I * ξ‖ ≤ 2 * (1 + |ξ|) := by
      have := norm_one_half_sub_I_mul_le ξ
      linarith [abs_nonneg ξ]
    rw [norm_mul]
    calc ‖w ξ‖ * ‖cyclicPartial g h (E ξ) V N‖
        ≤ ‖w ξ‖ * (|C| * (2 * (1 + |ξ|)) ^ (k - 1)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg _)
          exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
            (abs_nonneg C)
      _ = |C| * 2 ^ (k - 1) * ((1 + |ξ|) ^ (k - 1) * ‖w ξ‖) := by rw [mul_pow]; ring
  · exact (lemma26_heat_rep g hh hk (z := 1 / 2 - Complex.I * ξ) (by simp) V).const_mul (w ξ)

/-- The derivatives of `G_k(λ) = λ^k F'(λ)` of order at most `b` on `[0, ∞)` are bounded by the
`C^{b+1}` norm of a test `F` of compact support in `[0, R]`. -/
theorem norm_iteratedDeriv_Gk_le (k : ℕ) (R : ℝ) (b : ℕ) :
    ∃ C : ℝ, ∀ F : ℝ → ℂ, IsTestFnBelow R F → ∀ j ≤ b, ∀ x, 0 ≤ x →
      ‖iteratedDeriv j (Gk F k) x‖ ≤ C * cNorm (b + 1) F := by
  set p : ℝ → ℂ := fun x ↦ (x : ℂ) ^ k
  have hp : ContDiff ℝ ∞ p := Complex.ofRealCLM.contDiff.pow k
  have hB : ∀ i : ℕ, ∃ B : ℝ, ∀ x ∈ Icc (0 : ℝ) (max R 0), ‖iteratedDeriv i p x‖ ≤ B := fun i ↦
    isCompact_Icc.exists_bound_of_continuousOn
      (hp.continuous_iteratedDeriv i (by exact_mod_cast le_top)).continuousOn
  choose B hB using hB
  refine ⟨2 ^ b * ∑ i ∈ Finset.range (b + 1), |B i|, fun F hF j hj x hx ↦ ?_⟩
  have hcN := cNorm_nonneg (b + 1) F
  have hdF : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.1 hF.1).2
  rcases le_or_gt x R with hxR | hxR
  · have hxI : x ∈ Icc (0 : ℝ) (max R 0) := ⟨hx, hxR.trans (le_max_left _ _)⟩
    have hG : Gk F k = fun x ↦ p x * deriv F x := rfl
    rw [hG, iteratedDeriv_fun_mul (hp.contDiffAt.of_le (by exact_mod_cast le_top))
      (hdF.contDiffAt.of_le (by exact_mod_cast le_top))]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (j + 1),
          ‖(j.choose i : ℂ) * iteratedDeriv i p x * iteratedDeriv (j - i) (deriv F) x‖
        ≤ ∑ i ∈ Finset.range (j + 1), 2 ^ b * |B i| * cNorm (b + 1) F := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [norm_mul, norm_mul, ← iteratedDeriv_succ']
          have h1 : ‖(j.choose i : ℂ)‖ ≤ 2 ^ b := by
            rw [Complex.norm_natCast]
            exact_mod_cast (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right (by norm_num) hj)
          have h2 : ‖iteratedDeriv i p x‖ ≤ |B i| := (hB i x hxI).trans (le_abs_self _)
          have h3 : ‖iteratedDeriv (j - i + 1) F x‖ ≤ cNorm (b + 1) F :=
            hF.norm_iteratedDeriv_le_cNorm (by omega) hx
          gcongr
      _ ≤ ∑ i ∈ Finset.range (b + 1), 2 ^ b * |B i| * cNorm (b + 1) F :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            fun _ _ _ ↦ by positivity
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  · have hz : ∀ lam, (R + x) / 2 ≤ lam → Gk F k lam = 0 := by
      intro lam hlam
      simp only [Gk]
      rw [← iteratedDeriv_one, iteratedDeriv_eq_zero_of_gt hF.2 1 (by linarith), mul_zero]
    rw [iteratedDeriv_eq_zero_of_gt hz j (by linarith), norm_zero]
    have : 0 ≤ ∑ i ∈ Finset.range (b + 1), |B i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity

/-- `G_k(λ) = λ^k F'(λ)` is smooth for a smooth `F`. -/
theorem smooth_Gk {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (k : ℕ) : ContDiff ℝ ∞ (Gk F k) :=
  (Complex.ofRealCLM.contDiff.pow k).mul (contDiff_infty_iff_deriv.1 hF).2

/-- `G_k` vanishes on `[R + 1, ∞)` for a test of compact support in `[0, R]`. -/
theorem Gk_eq_zero_of_le {F : ℝ → ℂ} {R : ℝ} (hF : IsTestFnBelow R F) (k : ℕ) {lam : ℝ}
    (hlam : R + 1 ≤ lam) : Gk F k lam = 0 := by
  simp only [Gk]
  rw [← iteratedDeriv_one, iteratedDeriv_eq_zero_of_gt hF.2 1 (by linarith), mul_zero]

/-- **Lemma 26, item 2**, the weight of `G_k` for a test of compact support in `[0, R]`, with
`∫ (1 + |ξ|)^{k-1} |w_k| ≤ C_k ‖F‖_{C^{k+2}}`. -/
theorem lemma26_weight_Gk {k : ℕ} (hk : 1 ≤ k) (R : ℝ) :
    ∃ C : ℝ, ∀ F : ℝ → ℂ, IsTestFnBelow R F → ∃ w : ℝ → ℂ, AEStronglyMeasurable w ∧
      Integrable (fun ξ ↦ (1 + |ξ|) ^ (k - 1) * ‖w ξ‖) ∧
      (∀ lam, 0 ≤ lam →
        Gk F k lam = ∫ ξ, w ξ * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam))) ∧
      ∫ ξ, (1 + |ξ|) ^ (k - 1) * ‖w ξ‖ ≤ C * cNorm (k + 2) F := by
  obtain ⟨Cd, hCd⟩ := norm_iteratedDeriv_Gk_le k R (k - 1 + 2)
  obtain ⟨C, hC⟩ := exists_laplaceWeight (R + 1) (k - 1)
  refine ⟨C * Cd, fun F hF ↦ ?_⟩
  have hk2 : k - 1 + 2 + 1 = k + 2 := by omega
  obtain ⟨w, hwc, hwi, hrep, hle⟩ := hC (Gk F k) (smooth_Gk hF.1 k)
    (fun x hx ↦ Gk_eq_zero_of_le hF k hx) _ (hCd F hF)
  have hpt : ∀ ξ : ℝ, (1 + |ξ|) ^ (k - 1) * ‖w ξ‖ ≤
      (1 + ‖1 / 2 - Complex.I * ξ‖) ^ (k - 1) * ‖w ξ‖ := fun ξ ↦ by
    gcongr
    exact abs_le_norm_one_half_sub ξ
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ (1 + |ξ|) ^ (k - 1) * ‖w ξ‖) volume :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ (1 + |ξ|) ^ (k - 1) * ‖w ξ‖).aestronglyMeasurable
  have hint : Integrable (fun ξ : ℝ ↦ (1 + |ξ|) ^ (k - 1) * ‖w ξ‖) :=
    hwi.mono' hmeas (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt ξ)
  refine ⟨w, hwc.aestronglyMeasurable, hint, hrep, ?_⟩
  rw [hk2] at hle
  calc ∫ ξ : ℝ, (1 + |ξ|) ^ (k - 1) * ‖w ξ‖
      ≤ ∫ ξ : ℝ, (1 + ‖1 / 2 - Complex.I * ξ‖) ^ (k - 1) * ‖w ξ‖ := integral_mono hint hwi hpt
    _ ≤ C * (Cd * cNorm (k + 2) F) := hle
    _ = C * Cd * cNorm (k + 2) F := by ring

/-- **Lemma 26, item 2**, the weight of `G_k` for the heat test `F(λ) = e^{-λ}`. -/
theorem lemma26_weight_Gk_heat {k : ℕ} (hk : 1 ≤ k) :
    ∃ w : ℝ → ℂ, AEStronglyMeasurable w ∧ Integrable (fun ξ ↦ (1 + |ξ|) ^ (k - 1) * ‖w ξ‖) ∧
      ∀ lam, 0 ≤ lam → Gk (fun lam : ℝ ↦ Complex.exp (-(lam : ℂ))) k lam =
        ∫ ξ, w ξ * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam)) := by
  obtain ⟨w, hwc, hw, hrep⟩ := exists_weight_pow_mul_exp hk
  refine ⟨fun ξ ↦ -w ξ, hwc.neg.aestronglyMeasurable, by simpa only [norm_neg] using hw,
    fun lam hlam ↦ ?_⟩
  have hd : deriv (fun lam : ℝ ↦ Complex.exp (-(lam : ℂ))) lam = -Complex.exp (-(lam : ℂ)) := by
    have h1 : HasDerivAt (fun lam : ℝ ↦ -(lam : ℂ)) (-1) lam := by
      simpa using ((hasDerivAt_id lam).ofReal_comp).fun_neg
    simpa using h1.cexp.deriv
  simp only [Gk, hd, neg_mul, integral_neg, ← hrep lam hlam, mul_neg]

/-- **Lemma 26, item 2**, convergence of the cyclic sums of `G_k` for the tests of §6.5 and
bounded operators. -/
theorem tendsto_cyclicPartial_Gk_cyclicSum {F : ℝ → ℂ} (hF : IsTraceTest F) (g : Metric X)
    {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) (V : Fin k → (L2C g →L[ℂ] L2C g)) :
    Tendsto (cyclicPartial g h (Gk F k) V) atTop (𝓝 (cyclicSum g h (Gk F k) V)) := by
  refine tendsto_nhds_limUnder ?_
  rcases hF with ⟨R, hR⟩ | rfl
  · obtain ⟨C, hC⟩ := lemma26_weight_Gk hk R
    obtain ⟨w, hwm, hw, hGw, -⟩ := hC F hR
    exact ⟨_, lemma26_heat_rep_weight g hh hk (smooth_Gk hR.1 k) hwm hw hGw V⟩
  · obtain ⟨w, hwm, hw, hGw⟩ := lemma26_weight_Gk_heat hk
    have hexp : ContDiff ℝ ∞ fun lam : ℝ ↦ Complex.exp (-(lam : ℂ)) :=
      Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff.neg
    exact ⟨_, lemma26_heat_rep_weight g hh hk (smooth_Gk hexp k) hwm hw hGw V⟩

end HeatRep

end HearSurface
