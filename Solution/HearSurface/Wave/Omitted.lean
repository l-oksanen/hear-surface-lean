module

public import Solution.HearSurface.Kernels.Traces

/-!
# The part of the quadratic coefficient omitted by the internal cutoffs

This module bounds the difference between the quadratic coefficient `𝒯_F^{[2]}` of (22) and the
coefficient with the internal cutoffs `Ξ(μ_i) Ξ(μ_j)` inserted, for a test `F` vanishing beyond
`a < 1/2` and a cutoff `Ξ = 1` on `[0, 25]` (§8.6).

* `divDiff_two`: the divided difference at two distinct nodes is the difference quotient.
* `inner_opP_mul`: `⟪e_p, Ξ(P) M e_q⟫ = Ξ(μ_p) ⟪e_p, M e_q⟫`.
* `norm_cyclicSum_two_sub_cut_le`: the bound of the omitted part.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

/-! ### Divided differences at two nodes -/

/-- The integral over the simplex `Σ₁` is the integral over `[0, 1]` in the first coordinate. -/
theorem simplexIntegral_two (φ : (Fin 2 → ℝ) → ℂ) :
    simplexIntegral 2 φ = ∫ t in Icc (0 : ℝ) 1, φ ![t, 1 - t] := by
  have hpt : ∀ s : Fin 1 → ℝ, simplexPoint (k := 2) s = ![s 0, 1 - s 0] := fun s ↦ by
    funext j
    fin_cases j <;> simp [simplexPoint]
  have hset : simplexChart 1 = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1 := by
    ext s
    simp [simplexChart, MeasurableEquiv.funUnique_apply]
  simp only [simplexIntegral, hset, hpt]
  exact (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (fun t ↦ φ ![t, 1 - t]) _

/-- The divided difference at two nodes: `G[x, y] = ∫₀¹ G'(t x + (1 - t) y) dt`. -/
theorem divDiff_two_eq_integral (G : ℝ → ℂ) (x y : ℝ) :
    divDiff G ![x, y] = ∫ t in Icc (0 : ℝ) 1, deriv G (t * x + (1 - t) * y) := by
  rw [divDiff, simplexIntegral_two]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  simp [iteratedDeriv_one, Fin.sum_univ_two]

/-- **The divided difference at two distinct nodes** is the difference quotient. -/
theorem divDiff_two (G : ℝ → ℂ) (hG : ContDiff ℝ 1 G) {x y : ℝ} (hxy : x ≠ y) :
    divDiff G ![x, y] = (G x - G y) / (x - y) := by
  rw [divDiff_two_eq_integral, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    zero_le_one]
  have hxy' : x - y ≠ 0 := sub_ne_zero.2 hxy
  have e : ∀ t : ℝ, t * x + (1 - t) * y = (x - y) * t + y := fun t ↦ by ring
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_add (fun u ↦ deriv G u) hxy' y]
  have hd : ∀ u, HasDerivAt G (deriv G u) u := fun u ↦
    ((hG.differentiable one_ne_zero) u).hasDerivAt
  have hc : Continuous (deriv G) := hG.continuous_deriv le_rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    (hc.intervalIntegrable _ _)]
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
  rw [div_eq_inv_mul, Complex.real_smul]
  push_cast
  ring

/-- The divided difference vanishes at two nodes beyond `a` if `G` vanishes on `[a, ∞)`. -/
theorem divDiff_two_eq_zero (G : ℝ → ℂ) {a : ℝ} (hG : ∀ u, a ≤ u → G u = 0) {x y : ℝ}
    (hx : a < x) (hy : a < y) : divDiff G ![x, y] = 0 := by
  rw [divDiff_two_eq_integral]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  have hu : a < t * x + (1 - t) * y := by
    have hm : a < min x y := lt_min hx hy
    have h1 : t * min x y ≤ t * x := mul_le_mul_of_nonneg_left (min_le_left _ _) ht.1
    have h2 : (1 - t) * min x y ≤ (1 - t) * y :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith [ht.2])
    linarith
  have hev : G =ᶠ[𝓝 (t * x + (1 - t) * y)] fun _ ↦ 0 :=
    Filter.mem_of_superset (Ioi_mem_nhds hu) fun u hu ↦ hG u (le_of_lt hu)
  rw [hev.deriv_eq, deriv_const]

/-- **The divided difference across the gap**: if `G` vanishes on `[a, ∞)`, `a ≤ 1/2`, and is
bounded by `M` on `[0, 1/2]`, then `|G[x, y]| ≤ M / 24` for `0 ≤ x ≤ 1/2` and `y ≥ 25`. -/
theorem norm_divDiff_two_le (G : ℝ → ℂ) (hG : ContDiff ℝ 1 G) {a : ℝ} (ha : a ≤ 1 / 2)
    (hG0 : ∀ u, a ≤ u → G u = 0) {M : ℝ} (hM : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ‖G u‖ ≤ M) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : 25 ≤ y) : ‖divDiff G ![x, y]‖ ≤ M / 24 := by
  have hxy : x ≠ y := by intro h; linarith [hx.2]
  rw [divDiff_two G hG hxy, hG0 y (by linarith), sub_zero, ← Complex.ofReal_sub, norm_div,
    Complex.norm_real,
    Real.norm_eq_abs, abs_of_neg (by linarith [hx.2])]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  rw [div_le_div_iff₀ (by linarith [hx.2]) (by norm_num)]
  nlinarith [hM x hx, norm_nonneg (G x), hx.2]

/-- **The divided difference across the gap**, the nodes in the other order. -/
theorem norm_divDiff_two_le' (G : ℝ → ℂ) (hG : ContDiff ℝ 1 G) {a : ℝ} (ha : a ≤ 1 / 2)
    (hG0 : ∀ u, a ≤ u → G u = 0) {M : ℝ} (hM : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ‖G u‖ ≤ M) {x y : ℝ}
    (hx : 25 ≤ x) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) : ‖divDiff G ![x, y]‖ ≤ M / 24 := by
  have hxy : x ≠ y := by intro h; linarith [hy.2]
  rw [divDiff_two G hG hxy, hG0 x (by linarith), zero_sub, ← Complex.ofReal_sub, norm_div,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hy.2])]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y hy)
  rw [div_le_div_iff₀ (by linarith [hy.2]) (by norm_num)]
  nlinarith [hM y hy, norm_nonneg (G y), hy.2]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### Matrix entries -/

/-- The vector `e_k` is the class of the eigenfunction `u_k`. -/
theorem eigenvector_ae_eq' (g : Metric S) (k : ℕ) :
    (eigenvector g k : WithMetric g → ℝ) =ᵐ[vol g] eigenfunction g k := by
  rw [eigenvector, ← (eigenbasis g).toLp_fn k]
  exact TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq _

/-- The complex vector `e_k` is the class of the eigenfunction `u_k`. -/
theorem eigenvectorC_ae_eq (g : Metric S) (k : ℕ) :
    (eigenvectorC g k : WithMetric g → ℂ) =ᵐ[vol g] fun x ↦ (eigenfunction g k x : ℂ) := by
  filter_upwards [ofRealLp_ae_eq (eigenvector g k), eigenvector_ae_eq' g k] with x h1 h2
  rw [eigenvectorC, h1, h2]

/-- The entries of a multiplication operator in the real eigenbasis are symmetric. -/
theorem inner_mulOp_comm (g : Metric S) {v : S → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)) (p q : ℕ) :
    ⟪eigenvectorC g p, mulOp g v (eigenvectorC g q)⟫_ℂ =
      ⟪eigenvectorC g q, mulOp g v (eigenvectorC g p)⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [eigenvectorC_ae_eq g p, eigenvectorC_ae_eq g q, mulOp_ae_eq g hv
    (eigenvectorC g p), mulOp_ae_eq g hv (eigenvectorC g q)] with x h1 h2 h3 h4
  simp only [RCLike.inner_apply, h1, h2, h3, h4, Complex.conj_ofReal]
  ring

/-- `‖v e_k‖² = ∫ |v|² u_k²`. -/
theorem norm_mulOp_eigenvectorC_sq (g : Metric S) {v : S → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)) (k : ℕ) :
    ‖mulOp g v (eigenvectorC g k)‖ ^ 2 =
      ∫ x, ‖v x.ofWithMetric‖ ^ 2 * eigenfunction g k x ^ 2 ∂vol g := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def]
  have e : ∫ x, ⟪(mulOp g v (eigenvectorC g k) : WithMetric g → ℂ) x,
      (mulOp g v (eigenvectorC g k) : WithMetric g → ℂ) x⟫_ℂ ∂vol g =
      ∫ x, ((‖v x.ofWithMetric‖ ^ 2 * eigenfunction g k x ^ 2 : ℝ) : ℂ) ∂vol g := by
    refine integral_congr_ae ?_
    filter_upwards [eigenvectorC_ae_eq g k, mulOp_ae_eq g hv (eigenvectorC g k)] with x h1 h2
    rw [h2, h1, RCLike.inner_apply, Complex.mul_conj']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, mul_pow, sq_abs]
  rw [e, integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

/-- The orthonormality of the complex eigenvectors. -/
theorem orthonormal_eigenvectorC (g : Metric S) : Orthonormal ℂ (eigenvectorC g) := by
  have := (eigenbasisC g).orthonormal
  simpa only [funext (eigenbasisC_apply g)] using this

/-- **The entries of `Ξ(P) M`**: `⟪e_p, Ξ(P) M e_q⟫ = Ξ(μ_p) ⟪e_p, M e_q⟫` for a bounded `Ξ`. -/
theorem inner_opP_mul (g : Metric S) (h : ℝ) {f : ℝ → ℂ} (hf : BoundedOnIci fun lam ↦ f (h ^ 2 * lam))
    (V : L2C g →L[ℂ] L2C g) (p q : ℕ) :
    ⟪eigenvectorC g p, (opP g h f * V) (eigenvectorC g q)⟫_ℂ =
      f (h ^ 2 * eigenvalue g p) * ⟪eigenvectorC g p, V (eigenvectorC g q)⟫_ℂ := by
  change ⟪eigenvectorC g p, opP g h f (V (eigenvectorC g q))⟫_ℂ = _
  rw [opP, funCalcC, ← eigenbasisC_apply g p]
  refine HilbertBasis.inner_diagonal_eq_mul _ _ (fun i hi ↦ ?_) _
  have hip : p = i := by
    by_contra hne
    exact hi ((orthonormal_iff_ite.1 (eigenbasisC g).orthonormal) p i ▸ if_neg hne)
  rw [← hip, boundedSeq_apply (hf.bddAbove g)]

/-- **The quadratic partial cyclic sums** as double sums over the eigenvectors `p, q < N`. -/
theorem cyclicPartial_two (g : Metric S) (h : ℝ) (G : ℝ → ℂ) (V : Fin 2 → (L2C g →L[ℂ] L2C g))
    (N : ℕ) : cyclicPartial g h G V N = ∑ x ∈ Finset.range N ×ˢ Finset.range N,
      divDiff G ![h ^ 2 * eigenvalue g x.1, h ^ 2 * eigenvalue g x.2] *
        (⟪eigenvectorC g x.1, V 0 (eigenvectorC g x.2)⟫_ℂ *
          ⟪eigenvectorC g x.2, V 1 (eigenvectorC g x.1)⟫_ℂ) := by
  set T : ℕ → ℕ → ℂ := fun p q ↦ divDiff G ![h ^ 2 * eigenvalue g p, h ^ 2 * eigenvalue g q] *
    (⟪eigenvectorC g p, V 0 (eigenvectorC g q)⟫_ℂ * ⟪eigenvectorC g q, V 1 (eigenvectorC g p)⟫_ℂ)
  rw [Finset.sum_product (f := fun x : ℕ × ℕ ↦ T x.1 x.2), cyclicPartial]
  have h1 : ∀ i : Fin 2 → Fin N, divDiff G (fun j ↦ h ^ 2 * eigenvalue g (i j)) *
      ∏ j, ⟪eigenvectorC g (i j), V j (eigenvectorC g (i (finRotate 2 j)))⟫_ℂ =
      T (i 0) (i 1) := by
    intro i
    have e : (fun j ↦ h ^ 2 * eigenvalue g (i j)) =
        ![h ^ 2 * eigenvalue g (i 0), h ^ 2 * eigenvalue g (i 1)] :=
      funext fun j ↦ by fin_cases j <;> rfl
    rw [e, Fin.prod_univ_two]
    rfl
  simp_rw [h1]
  rw [show (∑ x : Fin 2 → Fin N, T (x 0) (x 1)) = ∑ x : Fin N × Fin N, T x.1 x.2 from
    Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ Fin N) _ _ (fun i ↦ rfl), Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun p ↦ ∑ q : Fin N, T p q)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact Fin.sum_univ_eq_sum_range (fun q ↦ T p q) N

/-- The partial sums of a summable family over the squares `[0, N)²` converge to its sum. -/
theorem HasSum.tendsto_sum_range_prod {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ × ℕ → E} {a : E} (hf : HasSum f a) :
    Tendsto (fun N ↦ ∑ x ∈ Finset.range N ×ˢ Finset.range N, f x) atTop (𝓝 a) := by
  refine hf.comp (tendsto_atTop_finset_of_monotone (fun m n hmn ↦ ?_) fun x ↦ ?_)
  · exact Finset.product_subset_product (Finset.range_subset_range.2 hmn)
      (Finset.range_subset_range.2 hmn)
  · refine ⟨max x.1 x.2 + 1, Finset.mem_product.2 ⟨?_, ?_⟩⟩ <;>
      simp only [Finset.mem_range] <;> omega

/-- **Bessel and Cauchy–Schwarz**: `∑_{q ∈ s} |⟪e_q, x⟫| |⟪e_q, y⟫| ≤ ‖x‖ ‖y‖`. -/
theorem sum_norm_inner_mul_le (g : Metric S) (s : Finset ℕ) (x y : L2C g) :
    ∑ q ∈ s, ‖⟪eigenvectorC g q, x⟫_ℂ‖ * ‖⟪eigenvectorC g q, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  have hx := (orthonormal_eigenvectorC g).sum_inner_products_le (s := s) (x := x)
  have hy := (orthonormal_eigenvectorC g).sum_inner_products_le (s := s) (x := y)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun q ↦ ‖⟪eigenvectorC g q, x⟫_ℂ‖)
    (fun q ↦ ‖⟪eigenvectorC g q, y⟫_ℂ‖)
  have h0 : 0 ≤ ∑ q ∈ s, ‖⟪eigenvectorC g q, x⟫_ℂ‖ * ‖⟪eigenvectorC g q, y⟫_ℂ‖ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have h1 : (∑ q ∈ s, ‖⟪eigenvectorC g q, x⟫_ℂ‖ * ‖⟪eigenvectorC g q, y⟫_ℂ‖) ^ 2 ≤
      (‖x‖ * ‖y‖) ^ 2 := by
    rw [mul_pow]
    exact hcs.trans (mul_le_mul hx hy (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (by positivity))
  exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 h1

/-- **The band sum against `|v|²`**: if `∑_{μ_j ≤ 1} u_j(x)² ≤ C_b` everywhere, then
`∑_{p ∈ F} ‖v e_p‖² ≤ C_b ‖v‖₂²` for every finite set `F` of indices with `μ_p ≤ 1`. -/
theorem sum_norm_mulOp_sq_le (g : Metric S) {h : ℝ} (hh : 0 < h) {v : S → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)) {Cb : ℝ}
    (hband : ∀ x : WithMetric g, ∑' j, (if h ^ 2 * eigenvalue g j ≤ 1 then
      eigenfunction g j x ^ 2 else 0) ≤ Cb) (F : Finset ℕ)
    (hF : ∀ p ∈ F, h ^ 2 * eigenvalue g p ≤ 1) :
    ∑ p ∈ F, ‖mulOp g v (eigenvectorC g p)‖ ^ 2 ≤ Cb * lpNorm g 2 v ^ 2 := by
  have hv2 : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) 2 (vol g) :=
    hv.mono_exponent (by norm_num)
  have hint : ∀ p, Integrable (fun x : WithMetric g ↦
      ‖v x.ofWithMetric‖ ^ 2 * eigenfunction g p x ^ 2) (vol g) := by
    intro p
    have h1 := (Lp.memLp (mulOp g v (eigenvectorC g p))).integrable_norm_pow two_ne_zero
    refine h1.congr ?_
    filter_upwards [eigenvectorC_ae_eq g p, mulOp_ae_eq g hv (eigenvectorC g p)] with x h1 h2
    rw [h2, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hfin : {j | h ^ 2 * eigenvalue g j ≤ 1}.Finite := by
    refine (finite_setOf_eigenvalue_le g (1 / h ^ 2)).subset fun j hj ↦ ?_
    simp only [mem_ofPred_eq] at hj ⊢
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hpt : ∀ x : WithMetric g, ∑ p ∈ F, eigenfunction g p x ^ 2 ≤ Cb := by
    intro x
    have hs : Summable fun j ↦ (if h ^ 2 * eigenvalue g j ≤ 1 then
        eigenfunction g j x ^ 2 else 0) := by
      refine summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj ↦ ?_
      rw [if_neg]
      simpa using hj
    refine le_trans ?_ ((hs.sum_le_tsum F fun j _ ↦ by split_ifs <;> positivity).trans (hband x))
    exact Finset.sum_le_sum fun p hp ↦ by rw [if_pos (hF p hp)]
  have hL2 : lpNorm g 2 v ^ 2 = ∫ x, ‖v x.ofWithMetric‖ ^ 2 ∂vol g := by
    rw [lpNorm, hv2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    norm_num
  have hv2i : Integrable (fun x : WithMetric g ↦ ‖v x.ofWithMetric‖ ^ 2) (vol g) :=
    hv2.integrable_norm_pow two_ne_zero
  calc ∑ p ∈ F, ‖mulOp g v (eigenvectorC g p)‖ ^ 2
      = ∫ x, ‖v x.ofWithMetric‖ ^ 2 * ∑ p ∈ F, eigenfunction g p x ^ 2 ∂vol g := by
        simp_rw [norm_mulOp_eigenvectorC_sq g hv, Finset.mul_sum]
        rw [integral_finsetSum _ fun p _ ↦ hint p]
    _ ≤ ∫ x, ‖v x.ofWithMetric‖ ^ 2 * Cb ∂vol g := by
        have hI : Integrable (fun x : WithMetric g ↦
            ‖v x.ofWithMetric‖ ^ 2 * ∑ p ∈ F, eigenfunction g p x ^ 2) (vol g) := by
          simp_rw [Finset.mul_sum]
          exact integrable_finsetSum _ fun p _ ↦ hint p
        exact integral_mono hI (hv2i.mul_const _) fun x ↦
          mul_le_mul_of_nonneg_left (hpt x) (by positivity)
    _ = Cb * lpNorm g 2 v ^ 2 := by rw [integral_mul_const, hL2, mul_comm]

/-- **The part of the quadratic cyclic sum omitted by the internal cutoffs** (§8.6). Let `G`
vanish on `[a, ∞)` with `a ≤ 1/2`, with `|G| ≤ M` on `[0, 1/2]`, let `0 ≤ Ξ ≤ 1` with `Ξ = 1` on
`[0, 25]` and `Ξ = 0` on `[36, ∞)`, and let `∑_{μ_j ≤ 1} u_j(x)² ≤ C_b`. In a nonzero term of the
difference one node is at most `1/2` and the other at least `25`, so `|G[μ_p, μ_q]| ≤ M/24`;
Cauchy–Schwarz, Bessel and the band sum bound the difference by `2 (M/24) C_b ‖v₀‖₂ ‖v₁‖₂`. -/
theorem norm_cyclicSum_two_sub_cut_le (g : Metric S) {h : ℝ} (hh : 0 < h) {G : ℝ → ℂ}
    (hG : ContDiff ℝ 1 G) {a : ℝ} (ha : a ≤ 1 / 2) (hG0 : ∀ u, a ≤ u → G u = 0) {M : ℝ}
    (hM : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ‖G u‖ ≤ M) {Ξ : ℝ → ℝ} (hΞ01 : ∀ μ, Ξ μ ∈ Icc (0 : ℝ) 1)
    (hΞ1 : ∀ μ ∈ Icc (0 : ℝ) 25, Ξ μ = 1) (hΞ0 : ∀ μ, 36 ≤ μ → Ξ μ = 0) {u : Fin 2 → S → ℂ}
    (hu : ∀ j, MemLp (fun x : WithMetric g ↦ u j x.ofWithMetric) ∞ (vol g)) {Cb : ℝ}
    (hband : ∀ x : WithMetric g, ∑' j, (if h ^ 2 * eigenvalue g j ≤ 1 then
      eigenfunction g j x ^ 2 else 0) ≤ Cb) :
    ‖cyclicSum g h G (fun j ↦ mulOp g (u j)) -
        cyclicSum g h G (fun j ↦ opP g h (fun μ ↦ (Ξ μ : ℂ)) * mulOp g (u j))‖ ≤
      2 * (M / 24) * Cb * lpNorm g 2 (u 0) * lpNorm g 2 (u 1) := by
  classical
  set e := eigenvectorC g with he
  set μ : ℕ → ℝ := fun p ↦ h ^ 2 * eigenvalue g p with hμ
  have hμ0 : ∀ p, 0 ≤ μ p := fun p ↦ mul_nonneg (sq_nonneg _) (eigenvalue_nonneg g p)
  set A : ℕ → ℕ → ℂ := fun p q ↦ ⟪e p, mulOp g (u 0) (e q)⟫_ℂ with hA
  set B : ℕ → ℕ → ℂ := fun p q ↦ ⟪e p, mulOp g (u 1) (e q)⟫_ℂ with hB
  have hAs : ∀ p q, A p q = A q p := fun p q ↦ inner_mulOp_comm g (hu 0) p q
  have hBs : ∀ p q, B p q = B q p := fun p q ↦ inner_mulOp_comm g (hu 1) p q
  set dd : ℕ → ℕ → ℂ := fun p q ↦ divDiff G ![μ p, μ q] with hdd
  set Ξc : ℝ → ℂ := fun μ ↦ (Ξ μ : ℂ) with hΞc
  have hΞb : BoundedOnIci fun lam ↦ Ξc (h ^ 2 * lam) :=
    ⟨1, fun lam _ ↦ by simp [hΞc, abs_of_nonneg (hΞ01 _).1, (hΞ01 _).2]⟩
  set T : ℕ × ℕ → ℂ := fun x ↦ dd x.1 x.2 * (A x.1 x.2 * B x.2 x.1) with hT
  set Tc : ℕ × ℕ → ℂ := fun x ↦ dd x.1 x.2 * (Ξc (μ x.1) * A x.1 x.2 * (Ξc (μ x.2) * B x.2 x.1))
    with hTc
  set Td : ℕ × ℕ → ℂ := fun x ↦ T x - Tc x with hTd
  -- the partial sums
  have hfull : ∀ N, cyclicPartial g h G (fun j ↦ mulOp g (u j)) N =
      ∑ x ∈ Finset.range N ×ˢ Finset.range N, T x := fun N ↦ cyclicPartial_two g h G _ N
  have hcut : ∀ N, cyclicPartial g h G (fun j ↦ opP g h Ξc * mulOp g (u j)) N =
      ∑ x ∈ Finset.range N ×ˢ Finset.range N, Tc x := by
    intro N
    rw [cyclicPartial_two]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [inner_opP_mul g h hΞb, inner_opP_mul g h hΞb]
  -- the cut terms have finite support
  have hfin36 : {p | μ p < 36}.Finite := by
    refine (finite_setOf_eigenvalue_le g (36 / h ^ 2)).subset fun j hj ↦ ?_
    simp only [mem_ofPred_eq, hμ] at hj ⊢
    rw [le_div_iff₀ (by positivity)]
    linarith
  set P36 := hfin36.toFinset
  have hTc0 : ∀ x ∉ P36 ×ˢ P36, Tc x = 0 := by
    intro x hx
    rw [Finset.mem_product, not_and_or] at hx
    simp only [Set.Finite.mem_toFinset, mem_ofPred_eq, not_lt, P36] at hx
    rcases hx with hx | hx
    · simp [hTc, hΞc, hΞ0 _ hx]
    · simp [hTc, hΞc, hΞ0 _ hx]
  have hTcs : HasSum Tc (∑ x ∈ P36 ×ˢ P36, Tc x) := hasSum_sum_of_ne_finset_zero hTc0
  -- the bound of the omitted terms
  set K := M / 24 with hK
  set P := {p | μ p ≤ 1 / 2} with hP
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by norm_num⟩)
  have hK0 : 0 ≤ K := by positivity
  have hw : ∀ p q, ‖dd p q * (1 - Ξc (μ p) * Ξc (μ q))‖ ≤
      K * (P.indicator 1 p + P.indicator 1 q) := by
    intro p q
    have hξ : ‖1 - Ξc (μ p) * Ξc (μ q)‖ ≤ 1 := by
      have h1 := hΞ01 (μ p)
      have h2 := hΞ01 (μ q)
      simp only [hΞc, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    have hind : ∀ r, (0 : ℝ) ≤ P.indicator 1 r := fun r ↦ by
      by_cases hr : r ∈ P <;> simp [hr]
    by_cases h25 : μ p ≤ 25 ∧ μ q ≤ 25
    · show ‖dd p q * (1 - (Ξ (μ p) : ℂ) * Ξ (μ q))‖ ≤ _
      rw [hΞ1 _ ⟨hμ0 p, h25.1⟩, hΞ1 _ ⟨hμ0 q, h25.2⟩]
      simp only [Complex.ofReal_one, mul_one, sub_self, mul_zero, norm_zero]
      exact mul_nonneg hK0 (add_nonneg (hind p) (hind q))
    by_cases hhalf : 1 / 2 < μ p ∧ 1 / 2 < μ q
    · rw [hdd]
      simp only
      rw [divDiff_two_eq_zero G hG0 (by linarith [hhalf.1]) (by linarith [hhalf.2]), zero_mul,
        norm_zero]
      exact mul_nonneg hK0 (add_nonneg (hind p) (hind q))
    rw [norm_mul]
    rcases le_or_gt (μ p) (1 / 2) with hp | hp
    · have hq : 25 < μ q := by
        by_contra hq; push Not at hq
        exact h25 ⟨by linarith, hq⟩
      have h1 : ‖dd p q‖ ≤ K := norm_divDiff_two_le G hG ha hG0 hM ⟨hμ0 p, hp⟩ hq.le
      have hpP : P.indicator (1 : ℕ → ℝ) p = 1 := indicator_of_mem (show p ∈ P from hp) _
      calc ‖dd p q‖ * ‖1 - Ξc (μ p) * Ξc (μ q)‖ ≤ K * 1 :=
            mul_le_mul h1 hξ (norm_nonneg _) hK0
        _ ≤ K * (P.indicator 1 p + P.indicator 1 q) := by
            rw [hpP]; exact mul_le_mul_of_nonneg_left (by linarith [hind q]) hK0
    · have hq : μ q ≤ 1 / 2 := by
        by_contra hq; push Not at hq
        exact hhalf ⟨hp, hq⟩
      have hp25 : 25 < μ p := by
        by_contra hp'; push Not at hp'
        exact h25 ⟨hp', by linarith⟩
      have h1 : ‖dd p q‖ ≤ K := norm_divDiff_two_le' G hG ha hG0 hM hp25.le ⟨hμ0 q, hq⟩
      have hqP : P.indicator (1 : ℕ → ℝ) q = 1 := indicator_of_mem (show q ∈ P from hq) _
      calc ‖dd p q‖ * ‖1 - Ξc (μ p) * Ξc (μ q)‖ ≤ K * 1 :=
            mul_le_mul h1 hξ (norm_nonneg _) hK0
        _ ≤ K * (P.indicator 1 p + P.indicator 1 q) := by
            rw [hqP]; exact mul_le_mul_of_nonneg_left (by linarith [hind p]) hK0
  have hTd_eq : ∀ x : ℕ × ℕ, Td x = dd x.1 x.2 * (1 - Ξc (μ x.1) * Ξc (μ x.2)) *
      (A x.1 x.2 * B x.2 x.1) := fun x ↦ by simp only [hTd, hT, hTc]; ring
  have hind : ∀ r, (0 : ℝ) ≤ P.indicator 1 r := fun r ↦ by
    by_cases hr : r ∈ P <;> simp [hr]
  have hTdb : ∀ p q, ‖Td (p, q)‖ ≤
      K * (P.indicator 1 p * (‖A q p‖ * ‖B q p‖) + P.indicator 1 q * (‖A p q‖ * ‖B p q‖)) := by
    intro p q
    have e1 : ‖A p q‖ * ‖B q p‖ = ‖A q p‖ * ‖B q p‖ := by rw [hAs p q]
    have e2 : ‖A p q‖ * ‖B q p‖ = ‖A p q‖ * ‖B p q‖ := by rw [hBs q p]
    rw [hTd_eq]
    calc ‖dd (p, q).1 (p, q).2 * (1 - Ξc (μ (p, q).1) * Ξc (μ (p, q).2)) *
          (A (p, q).1 (p, q).2 * B (p, q).2 (p, q).1)‖
        = ‖dd p q * (1 - Ξc (μ p) * Ξc (μ q))‖ * (‖A p q‖ * ‖B q p‖) := by
          simp only [norm_mul]
      _ ≤ K * (P.indicator 1 p + P.indicator 1 q) * (‖A p q‖ * ‖B q p‖) :=
          mul_le_mul_of_nonneg_right (hw p q) (by positivity)
      _ = _ := by rw [← e1, ← e2]; ring
  have hPfin : P.Finite := hfin36.subset fun p hp ↦ by
    simp only [hP, mem_ofPred_eq] at hp ⊢; linarith
  set PF := hPfin.toFinset
  set X : ℕ → ℝ := fun p ↦ ‖mulOp g (u 0) (e p)‖ * ‖mulOp g (u 1) (e p)‖ with hX
  set c := 2 * K * ∑ p ∈ PF, X p with hc
  have hsq : ∀ N, ∑ x ∈ Finset.range N ×ˢ Finset.range N, ‖Td x‖ ≤ c := by
    intro N
    have h1 : ∀ s : Finset ℕ, ∑ p ∈ s, P.indicator 1 p *
        ∑ q ∈ Finset.range N, ‖A q p‖ * ‖B q p‖ ≤ ∑ p ∈ PF, X p := by
      intro s
      calc ∑ p ∈ s, P.indicator 1 p * ∑ q ∈ Finset.range N, ‖A q p‖ * ‖B q p‖
          ≤ ∑ p ∈ s.filter (· ∈ P), X p := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun p _ ↦ ?_
            by_cases hp : p ∈ P
            · rw [indicator_of_mem hp, if_pos hp, Pi.one_apply, one_mul]
              exact sum_norm_inner_mul_le g _ _ _
            · rw [indicator_of_notMem hp, if_neg hp, zero_mul]
        _ ≤ ∑ p ∈ PF, X p := Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp ↦ by simpa [PF] using (Finset.mem_filter.1 hp).2)
            fun _ _ _ ↦ by positivity
    calc ∑ x ∈ Finset.range N ×ˢ Finset.range N, ‖Td x‖
        ≤ ∑ x ∈ Finset.range N ×ˢ Finset.range N, K * (P.indicator 1 x.1 *
            (‖A x.2 x.1‖ * ‖B x.2 x.1‖) + P.indicator 1 x.2 * (‖A x.1 x.2‖ * ‖B x.1 x.2‖)) :=
          Finset.sum_le_sum fun x _ ↦ hTdb x.1 x.2
      _ = K * (∑ p ∈ Finset.range N, P.indicator 1 p *
            ∑ q ∈ Finset.range N, ‖A q p‖ * ‖B q p‖) +
          K * (∑ q ∈ Finset.range N, P.indicator 1 q *
            ∑ p ∈ Finset.range N, ‖A p q‖ * ‖B p q‖) := by
          rw [Finset.sum_product]
          simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_comm
      _ ≤ K * ∑ p ∈ PF, X p + K * ∑ p ∈ PF, X p := by
          gcongr
          · exact h1 _
          · exact h1 _
      _ = c := by rw [hc]; ring
  have hsum : ∀ s : Finset (ℕ × ℕ), ∑ x ∈ s, ‖Td x‖ ≤ c := by
    intro s
    obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range N ×ˢ Finset.range N := by
      refine ⟨s.sup (fun x ↦ max x.1 x.2) + 1, fun x hx ↦ Finset.mem_product.2 ⟨?_, ?_⟩⟩ <;>
        · have := Finset.le_sup (f := fun x : ℕ × ℕ ↦ max x.1 x.2) hx
          simp only [Finset.mem_range]
          omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ norm_nonneg _).trans (hsq N)
  have hTdn : Summable fun x ↦ ‖Td x‖ := summable_of_sum_le (fun _ ↦ norm_nonneg _) hsum
  have hTds : HasSum Td (∑' x, Td x) := (hTdn.of_norm).hasSum
  have hTs : HasSum T (∑ x ∈ P36 ×ˢ P36, Tc x + ∑' x, Td x) := by
    have := hTcs.add hTds
    refine this.congr_fun fun x ↦ ?_
    simp only [hTd]
    ring
  have hlimF : cyclicSum g h G (fun j ↦ mulOp g (u j)) = ∑ x ∈ P36 ×ˢ P36, Tc x + ∑' x, Td x := by
    rw [cyclicSum]
    refine Tendsto.limUnder_eq ?_
    rw [show cyclicPartial g h G (fun j ↦ mulOp g (u j)) = fun N ↦
      ∑ x ∈ Finset.range N ×ˢ Finset.range N, T x from funext hfull]
    exact HasSum.tendsto_sum_range_prod hTs
  have hlimC : cyclicSum g h G (fun j ↦ opP g h Ξc * mulOp g (u j)) =
      ∑ x ∈ P36 ×ˢ P36, Tc x := by
    rw [cyclicSum]
    refine Tendsto.limUnder_eq ?_
    rw [show cyclicPartial g h G (fun j ↦ opP g h Ξc * mulOp g (u j)) = fun N ↦
      ∑ x ∈ Finset.range N ×ˢ Finset.range N, Tc x from funext hcut]
    exact HasSum.tendsto_sum_range_prod hTcs
  rw [hlimF, hlimC, add_sub_cancel_left]
  -- the band sums
  have hPF1 : ∀ p ∈ PF, h ^ 2 * eigenvalue g p ≤ 1 := fun p hp ↦ by
    have : μ p ≤ 1 / 2 := by simpa [PF, hP] using hp
    simp only [hμ] at this
    linarith
  have hb0 := sum_norm_mulOp_sq_le g hh (hu 0) hband PF hPF1
  have hb1 := sum_norm_mulOp_sq_le g hh (hu 1) hband PF hPF1
  have hCb0 : 0 ≤ Cb := by
    obtain ⟨x⟩ : Nonempty (WithMetric g) := inferInstance
    exact (tsum_nonneg fun j ↦ by split_ifs <;> positivity).trans (hband x)
  have hXb : ∑ p ∈ PF, X p ≤ Cb * (lpNorm g 2 (u 0) * lpNorm g 2 (u 1)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq PF (fun p ↦ ‖mulOp g (u 0) (e p)‖)
      (fun p ↦ ‖mulOp g (u 1) (e p)‖)
    have h0 : 0 ≤ ∑ p ∈ PF, X p := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hn0 : 0 ≤ lpNorm g 2 (u 0) := ENNReal.toReal_nonneg
    have hn1 : 0 ≤ lpNorm g 2 (u 1) := ENNReal.toReal_nonneg
    refine (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 ?_
    calc (∑ p ∈ PF, X p) ^ 2 ≤ (Cb * lpNorm g 2 (u 0) ^ 2) * (Cb * lpNorm g 2 (u 1) ^ 2) :=
          hcs.trans (mul_le_mul hb0 hb1 (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (by positivity))
      _ = _ := by ring
  calc ‖∑' x, Td x‖ ≤ ∑' x, ‖Td x‖ := norm_tsum_le_tsum_norm hTdn
    _ ≤ c := tsum_le_of_sum_le' (by positivity) hsum
    _ ≤ 2 * K * (Cb * (lpNorm g 2 (u 0) * lpNorm g 2 (u 1))) := by
        rw [hc]; exact mul_le_mul_of_nonneg_left hXb (by positivity)
    _ = _ := by rw [hK]; ring

end HearSurface
