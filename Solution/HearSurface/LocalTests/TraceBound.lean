module

public import Solution.HearSurface.Kernels.HeatRep
public import Solution.HearSurface.Wave.Omitted
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt

/-!
# The trace bound of Lemma 27 at a finite order

This module proves the bound (25) of Lemma 27 for tests of compact support under the bounds
(16) of a finite order. The proof is the proof of the paper:

* each ordering of the cyclic sum of `G_k` is the integral of the traces of the products (24)
  against the Fourier weight of `G_k` (item 2 of Lemma 26);
* the trace of a product of bounded operators is at most the product of the Hilbert–Schmidt
  norms of two factors and the operator norms of the other factors;
* the Hilbert–Schmidt norm of `M_v e^{-zsP}` is at most `(C / (s h²))^{1/2} ‖v‖₂`, by the bound
  of the heat kernel on the diagonal (item 1 of Lemma 23 with the real heat parameter `1`);
* the function `(s_i s_j)^{-1/2}` is integrable on the simplex.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

/-! ### Traces of products of operators -/

section Operators

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A Hilbert–Schmidt operator on `E`: an element of the Hilbert–Schmidt ideal. -/
abbrev IsHS (T : E →L[ℂ] E) : Prop :=
  T ∈ ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge E E).finiteSubmodule

theorem IsHS.energy_ne_top {T : E →L[ℂ] E} (hT : IsHS T) {ι : Type*}
    (b : HilbertBasis ι ℂ E) : T.hilbertSchmidtEnergy b ≠ (⊤ : ℝ≥0∞) :=
  (OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T b).1 hT

theorem isHS_of_energy_ne_top {T : E →L[ℂ] E} {ι : Type*} (b : HilbertBasis ι ℂ E)
    (hT : T.hilbertSchmidtEnergy b ≠ (⊤ : ℝ≥0∞)) : IsHS T :=
  (OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T b).2 hT

/-- The product of a list of operators is bounded by the product of bounds of the factors. -/
theorem norm_list_prod_le (L : List (E →L[ℂ] E)) (N : ℕ → ℝ) (o : ℕ)
    (hN : ∀ j (hj : j < L.length), ‖L[j]‖ ≤ N (o + j)) :
    ‖L.prod‖ ≤ ∏ j ∈ Finset.range L.length, N (o + j) := by
  induction L generalizing o with
  | nil =>
    simp only [List.prod_nil, List.length_nil, Finset.range_zero, Finset.prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | cons a L ih =>
    simp only [List.prod_cons, List.length_cons]
    rw [Finset.prod_range_succ']
    have ha : ‖a‖ ≤ N (o + 0) := by
      have h0 := hN 0 (by simp)
      rwa [List.getElem_cons_zero] at h0
    have hL := ih (o + 1) fun j hj ↦ by
      have := hN (j + 1) (by simp; omega)
      simpa [add_assoc, add_comm 1 j] using this
    have hL' : ‖L.prod‖ ≤ ∏ j ∈ Finset.range L.length, N (o + (j + 1)) := by
      simpa [add_assoc, add_comm 1] using hL
    calc ‖a * L.prod‖ ≤ ‖a‖ * ‖L.prod‖ := norm_mul_le _ _
      _ ≤ (∏ j ∈ Finset.range L.length, N (o + (j + 1))) * N (o + 0) := by
          rw [mul_comm]
          exact mul_le_mul hL' ha (norm_nonneg _) ((norm_nonneg _).trans hL')

/-- **The trace of a product with two Hilbert–Schmidt factors.** If the factors of indices
`p < q` of a list of operators are Hilbert–Schmidt, then
`|Tr ∏ L_j| ≤ ‖L_p‖_HS ‖L_q‖_HS ∏_{j ≠ p, q} N_j` for bounds `‖L_j‖ ≤ N_j` of the other
factors. -/
theorem norm_trace_list_prod_le (L : List (E →L[ℂ] E)) {p q : ℕ} (hpq : p < q)
    (hq : q < L.length) (N : ℕ → ℝ)
    (hN : ∀ j (hj : j < L.length), j ≠ p → j ≠ q → ‖L[j]‖ ≤ N j)
    (hHp : IsHS L[p]) (hHq : IsHS L[q]) :
    ‖L.prod.trace‖ ≤ L[p].hilbertSchmidtNorm * L[q].hilbertSchmidtNorm *
      ∏ j ∈ Finset.range L.length, (if j = p ∨ j = q then 1 else N j) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ E
  have hp : p < L.length := hpq.trans hq
  set n := L.length with hn
  set L₀ := L.take p
  set L₁ := (L.drop (p + 1)).take (q - p - 1)
  set L₂ := L.drop (q + 1)
  have hsplit : L = L₀ ++ L[p] :: (L₁ ++ L[q] :: L₂) := by
    have h1 : L.drop (p + 1) = L₁ ++ L[q] :: L₂ := by
      rw [← List.take_append_drop (q - p - 1) (L.drop (p + 1)), List.drop_drop]
      congr 1
      rw [show p + 1 + (q - p - 1) = q by omega, List.drop_eq_getElem_cons hq]
    rw [← h1, ← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hprod : L.prod = (L₀.prod * L[p]) * (L₁.prod * L[q] * L₂.prod) := by
    conv_lhs => rw [hsplit]
    simp only [List.prod_append, List.prod_cons]
    noncomm_ring
  have hL₀ : ‖L₀.prod‖ ≤ ∏ j ∈ Finset.range p, N (0 + j) := by
    have hlen : L₀.length = p := by simp [L₀]; omega
    rw [← hlen]
    refine norm_list_prod_le L₀ N 0 fun j hj ↦ ?_
    simp only [L₀, List.getElem_take, zero_add]
    exact hN j (by simp [L₀] at hj; omega) (by simp [L₀] at hj; omega) (by simp [L₀] at hj; omega)
  have hL₁ : ‖L₁.prod‖ ≤ ∏ j ∈ Finset.range (q - p - 1), N (p + 1 + j) := by
    have hlen : L₁.length = q - p - 1 := by simp [L₁]; omega
    rw [← hlen]
    refine norm_list_prod_le L₁ N (p + 1) fun j hj ↦ ?_
    simp only [L₁, List.getElem_take, List.getElem_drop]
    simp [L₁] at hj
    exact hN _ (by omega) (by omega) (by omega)
  have hL₂ : ‖L₂.prod‖ ≤ ∏ j ∈ Finset.range (n - q - 1), N (q + 1 + j) := by
    have hlen : L₂.length = n - q - 1 := by simp [L₂, n]; omega
    rw [← hlen]
    refine norm_list_prod_le L₂ N (q + 1) fun j hj ↦ ?_
    simp only [L₂, List.getElem_drop]
    simp [L₂] at hj
    exact hN _ (by omega) (by omega) (by omega)
  -- the product of the bounds
  have hP : ∏ j ∈ Finset.range n, (if j = p ∨ j = q then 1 else N j) =
      (∏ j ∈ Finset.range p, N (0 + j)) * (∏ j ∈ Finset.range (q - p - 1), N (p + 1 + j)) *
        ∏ j ∈ Finset.range (n - q - 1), N (q + 1 + j) := by
    have hn' : n = p + (1 + ((q - p - 1) + (1 + (n - q - 1)))) := by omega
    set f : ℕ → ℝ := fun j ↦ if j = p ∨ j = q then 1 else N j
    rw [show ∏ j ∈ Finset.range n, (if j = p ∨ j = q then 1 else N j) =
        ∏ j ∈ Finset.range (p + (1 + ((q - p - 1) + (1 + (n - q - 1))))),
          (if j = p ∨ j = q then 1 else N j) by rw [← hn'],
      Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add,
      Finset.prod_range_add]
    simp only [Finset.prod_range_one, f]
    have e0 : ∏ x ∈ Finset.range p, (if x = p ∨ x = q then 1 else N x) =
        ∏ j ∈ Finset.range p, N (0 + j) :=
      Finset.prod_congr rfl fun x hx ↦ by
        simp at hx; rw [if_neg (by omega), zero_add]
    have e1 : ∏ x ∈ Finset.range (q - p - 1),
        (if p + (1 + x) = p ∨ p + (1 + x) = q then 1 else N (p + (1 + x))) =
        ∏ j ∈ Finset.range (q - p - 1), N (p + 1 + j) :=
      Finset.prod_congr rfl fun x hx ↦ by
        simp at hx; rw [if_neg (by omega), add_assoc]
    have e2 : ∏ x ∈ Finset.range (n - q - 1),
        (if p + (1 + (q - p - 1 + (1 + x))) = p ∨ p + (1 + (q - p - 1 + (1 + x))) = q then 1
          else N (p + (1 + (q - p - 1 + (1 + x))))) =
        ∏ j ∈ Finset.range (n - q - 1), N (q + 1 + j) :=
      Finset.prod_congr rfl fun x hx ↦ by
        rw [if_neg (by omega)]; congr 1; omega
    rw [e0, e1, e2, if_pos (Or.inl (by omega)), if_pos (Or.inr (by omega))]
    ring
  -- Hilbert–Schmidt bounds
  have hEp := hHp.energy_ne_top b
  have hEq := hHq.energy_ne_top b
  have hX : IsHS (L₀.prod * L[p]) := by
    refine isHS_of_energy_ne_top b (ne_top_of_le_ne_top ?_
      (ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_left L₀.prod L[p] b))
    exact ENNReal.mul_ne_top (by simp) hEp
  have hY : IsHS (L₁.prod * L[q] * L₂.prod) := by
    refine isHS_of_energy_ne_top b (ne_top_of_le_ne_top ?_
      (ContinuousLinearMap.hilbertSchmidtEnergy_comp_comp_le L₁.prod L[q] L₂.prod b b))
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hEq) (by simp)
  have hXn : (L₀.prod * L[p]).hilbertSchmidtNorm ≤ ‖L₀.prod‖ * L[p].hilbertSchmidtNorm :=
    ContinuousLinearMap.hilbertSchmidtNorm_comp_le_left _ _ b hEp
  have hYn : (L₁.prod * L[q] * L₂.prod).hilbertSchmidtNorm ≤
      ‖L₁.prod‖ * L[q].hilbertSchmidtNorm * ‖L₂.prod‖ :=
    ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le _ _ _ b hEq
  have htr := ContinuousLinearMap.norm_trace_comp_le hX hY
  rw [hprod, hP]
  have hsp := L[p].hilbertSchmidtNorm_nonneg
  have hsq := L[q].hilbertSchmidtNorm_nonneg
  calc ‖(L₀.prod * L[p] * (L₁.prod * L[q] * L₂.prod)).trace‖
      ≤ (‖L₀.prod‖ * L[p].hilbertSchmidtNorm) *
          (‖L₁.prod‖ * L[q].hilbertSchmidtNorm * ‖L₂.prod‖) :=
        htr.trans (mul_le_mul hXn hYn (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
          (by positivity))
    _ ≤ ((∏ j ∈ Finset.range p, N (0 + j)) * L[p].hilbertSchmidtNorm) *
          ((∏ j ∈ Finset.range (q - p - 1), N (p + 1 + j)) * L[q].hilbertSchmidtNorm *
            ∏ j ∈ Finset.range (n - q - 1), N (q + 1 + j)) := by
        have h0 := (norm_nonneg _).trans hL₀
        have h1 := (norm_nonneg _).trans hL₁
        have h2 := (norm_nonneg _).trans hL₂
        gcongr
    _ = _ := by ring

end Operators

/-! ### The Hilbert–Schmidt norm of `M_v e^{-zsP}` -/

section HilbertSchmidt

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

theorem heatFn_re_neg {z : ℂ} {s lam : ℝ} : (-(z * s * lam)).re = -(z.re * s * lam) := by
  simp [Complex.mul_re]

/-- The heat multiplier `e^{-zsλ}` is bounded by one for `Re z ≥ 0`, `s ≥ 0` and `λ ≥ 0`. -/
theorem norm_heatFn_le_one {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) {lam : ℝ}
    (hl : 0 ≤ lam) : ‖heatFn z s lam‖ ≤ 1 := by
  rw [heatFn, Complex.norm_exp, heatFn_re_neg, Real.exp_le_one_iff]
  have := mul_nonneg (mul_nonneg hz hs) hl
  linarith

/-- `|e^{-zsλ}|² = e^{-sλ}` for `Re z = 1/2`. -/
theorem norm_heatFn_sq {z : ℂ} (hz : z.re = 1 / 2) (s lam : ℝ) :
    ‖heatFn z s lam‖ ^ 2 = Real.exp (-(s * lam)) := by
  rw [heatFn, Complex.norm_exp, heatFn_re_neg, hz, sq, ← Real.exp_add]
  congr 1
  ring

/-- The operator `e^{-zsP}` has norm at most one for `Re z ≥ 0` and `s ≥ 0`. -/
theorem norm_opP_heatFn_le (g : Metric X) (h : ℝ) {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ}
    (hs : 0 ≤ s) : ‖opP g h (heatFn z s)‖ ≤ 1 :=
  norm_funCalcC_le g zero_le_one fun lam hl ↦
    norm_heatFn_le_one hz hs (mul_nonneg (sq_nonneg h) hl)

/-- The multiplication operator has norm at most the essential supremum of the function. -/
theorem norm_mulOp_le (g : Metric X) (v : X → ℂ) : ‖mulOp g v‖ ≤ lpNorm g ∞ v := by
  unfold mulOp
  split_ifs with hv
  · refine (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans ?_
    rw [Lp.norm_toLp]
    rfl
  · rw [norm_zero]
    exact ENNReal.toReal_nonneg

/-- The kernel of `e^{-sP}` on the diagonal is the sum `∑ e^{-s μ_i} e_i(x)²`. -/
theorem kerP_heatFn_diag (g : Metric X) {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : 0 < s)
    (x : WithMetric g) :
    HasSum (fun i ↦ Real.exp (-(s * (h ^ 2 * eigenvalue g i))) * eigenfunction g i x ^ 2)
      (kerP g h (heatFn 1 s) x.ofWithMetric x.ofWithMetric).re ∧
    (kerP g h (heatFn 1 s) x.ofWithMetric x.ofWithMetric).im = 0 := by
  have hfd : FastDecay fun lam ↦ heatFn 1 s (h ^ 2 * lam) :=
    fastDecay_heatFn_mul (by norm_num) hs (pow_pos hh 2)
  have hsum := summable_kernel_term (eigenbasis g) hfd x x
  have hterm : ∀ i, heatFn 1 s (h ^ 2 * (eigenbasis g).eigenvalue i) *
      ((eigenbasis g).eigenfn i x : ℂ) * ((eigenbasis g).eigenfn i x : ℂ) =
      ((Real.exp (-(s * (h ^ 2 * eigenvalue g i))) * eigenfunction g i x ^ 2 : ℝ) : ℂ) := by
    intro i
    have e1 : (eigenbasis g).eigenvalue i = eigenvalue g i := rfl
    have e2 : (eigenbasis g).eigenfn i x = eigenfunction g i x := rfl
    rw [e1, e2]
    simp only [heatFn, one_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow]
    ring
  simp only [hterm] at hsum
  have hK : kerP g h (heatFn 1 s) x.ofWithMetric x.ofWithMetric =
      ∑' i, ((Real.exp (-(s * (h ^ 2 * eigenvalue g i))) * eigenfunction g i x ^ 2 : ℝ) : ℂ) := by
    simp only [kerP, toW, WithMetric.toWithMetric_ofWithMetric, kernel]
    exact tsum_congr fun i ↦ hterm i
  have hr := Complex.summable_ofReal.1 hsum
  rw [hK, ← Complex.ofReal_tsum, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hr.hasSum, rfl⟩

/-- **The Hilbert–Schmidt energy of `M_v e^{-zsP}`.** For `Re z = 1/2`, if the kernel of
`e^{-sP}` is bounded by `K` on the diagonal, then `‖M_v e^{-zsP}‖_HS² ≤ K ‖v‖₂²`: the energy
in the eigenbasis is `∑_i e^{-s μ_i} ∫ |v|² e_i² = ∫ |v(x)|² e^{-sP}(x, x) dA(x)`. -/
theorem hilbertSchmidtEnergy_mulOp_opP_le (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z.re = 1 / 2) {s : ℝ} (hs : 0 < s) {K : ℝ}
    (hK : ∀ x : X, ‖kerP g h (heatFn 1 s) x x‖ ≤ K) {v : X → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)) :
    (mulOp g v * opP g h (heatFn z s)).hilbertSchmidtEnergy (eigenbasisC g) ≤
      ENNReal.ofReal (K * lpNorm g 2 v ^ 2) := by
  set T := mulOp g v * opP g h (heatFn z s)
  have hb : BoundedOnIci fun lam ↦ heatFn z s (h ^ 2 * lam) :=
    ⟨1, fun lam hl ↦ norm_heatFn_le_one (by rw [hz]; norm_num) hs.le
      (mul_nonneg (sq_nonneg h) hl)⟩
  have hTe : ∀ i, ‖T (eigenbasisC g i)‖ ^ 2 =
      Real.exp (-(s * (h ^ 2 * eigenvalue g i))) * ‖mulOp g v (eigenvectorC g i)‖ ^ 2 := by
    intro i
    change ‖mulOp g v (funCalcC g (fun lam ↦ heatFn z s (h ^ 2 * lam)) (eigenbasisC g i))‖ ^ 2 = _
    rw [eigenbasisC_apply, funCalcC_eigenvectorC g hb i, map_smul, norm_smul, mul_pow,
      norm_heatFn_sq hz]
  have hv2 : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) 2 (vol g) :=
    hv.mono_exponent (by norm_num)
  have hint : ∀ p, Integrable (fun x : WithMetric g ↦
      ‖v x.ofWithMetric‖ ^ 2 * eigenfunction g p x ^ 2) (vol g) := by
    intro p
    have h1 := (Lp.memLp (mulOp g v (eigenvectorC g p))).integrable_norm_pow two_ne_zero
    refine h1.congr ?_
    filter_upwards [eigenvectorC_ae_eq g p, mulOp_ae_eq g hv (eigenvectorC g p)] with x h1 h2
    rw [h2, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hL2 : lpNorm g 2 v ^ 2 = ∫ x, ‖v x.ofWithMetric‖ ^ 2 ∂vol g := by
    rw [lpNorm, hv2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    norm_num
  have hv2i : Integrable (fun x : WithMetric g ↦ ‖v x.ofWithMetric‖ ^ 2) (vol g) :=
    hv2.integrable_norm_pow two_ne_zero
  have hpt : ∀ (N : ℕ) (x : WithMetric g),
      ∑ i ∈ Finset.range N, Real.exp (-(s * (h ^ 2 * eigenvalue g i))) *
        eigenfunction g i x ^ 2 ≤ K := by
    intro N x
    obtain ⟨hsum, -⟩ := kerP_heatFn_diag g hh hs x
    refine (hsum.summable.sum_le_tsum _ fun i _ ↦ by positivity).trans ?_
    rw [hsum.tsum_eq]
    exact (Complex.re_le_norm _).trans (hK _)
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  have he : ∑ i ∈ Finset.range N, ‖T (eigenbasisC g i)‖ₑ ^ 2 =
      ENNReal.ofReal (∑ i ∈ Finset.range N, ‖T (eigenbasisC g i)‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [he]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ i ∈ Finset.range N, ‖T (eigenbasisC g i)‖ ^ 2
      = ∫ x, ‖v x.ofWithMetric‖ ^ 2 * ∑ i ∈ Finset.range N,
          Real.exp (-(s * (h ^ 2 * eigenvalue g i))) * eigenfunction g i x ^ 2 ∂vol g := by
        simp_rw [hTe, norm_mulOp_eigenvectorC_sq g hv, ← integral_const_mul]
        rw [← integral_finsetSum _ fun p _ ↦ (hint p).const_mul _]
        congr 1
        funext x
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∫ x, ‖v x.ofWithMetric‖ ^ 2 * K ∂vol g := by
        have hI : Integrable (fun x : WithMetric g ↦ ‖v x.ofWithMetric‖ ^ 2 *
            ∑ i ∈ Finset.range N, Real.exp (-(s * (h ^ 2 * eigenvalue g i))) *
              eigenfunction g i x ^ 2) (vol g) := by
          simp_rw [Finset.mul_sum]
          exact integrable_finsetSum _ fun p _ ↦ by
            simpa [mul_left_comm] using (hint p).const_mul (Real.exp (-(s * (h ^ 2 * eigenvalue g p))))
        exact integral_mono hI (hv2i.mul_const _) fun x ↦
          mul_le_mul_of_nonneg_left (hpt N x) (by positivity)
    _ = K * lpNorm g 2 v ^ 2 := by rw [integral_mul_const, hL2, mul_comm]

/-- **The Hilbert–Schmidt norm of `M_v e^{-zsP}`**: under the hypotheses of
`hilbertSchmidtEnergy_mulOp_opP_le`, the operator is Hilbert–Schmidt and
`‖M_v e^{-zsP}‖_HS ≤ √K ‖v‖₂`. -/
theorem hilbertSchmidtNorm_mulOp_opP_le (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z.re = 1 / 2) {s : ℝ} (hs : 0 < s) {K : ℝ}
    (hK : ∀ x : X, ‖kerP g h (heatFn 1 s) x x‖ ≤ K) {v : X → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)) :
    IsHS (mulOp g v * opP g h (heatFn z s)) ∧
      (mulOp g v * opP g h (heatFn z s)).hilbertSchmidtNorm ≤ √K * lpNorm g 2 v := by
  have hE := hilbertSchmidtEnergy_mulOp_opP_le g hh hz hs hK hv
  refine ⟨isHS_of_energy_ne_top (eigenbasisC g) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE),
    ?_⟩
  rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ (eigenbasisC g)]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (Classical.arbitrary X))
  calc √((mulOp g v * opP g h (heatFn z s)).hilbertSchmidtEnergy (eigenbasisC g)).toReal
      ≤ √(K * lpNorm g 2 v ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        exact (ENNReal.toReal_le_of_le_ofReal (by have : 0 ≤ lpNorm g 2 v := ENNReal.toReal_nonneg; positivity) hE)
    _ = √K * lpNorm g 2 v := by
        have hl : 0 ≤ lpNorm g 2 v := ENNReal.toReal_nonneg
        rw [Real.sqrt_mul hK0, Real.sqrt_sq hl]

end HilbertSchmidt

/-! ### A singular weight on the simplex -/

section SimplexWeight

/-- The singular weight `(y_p y_q)^{-1/2}` of two coordinates. -/
def pairWeight {m : ℕ} (p q : Fin m) (y : Fin m → ℝ) : ℝ :=
  (y p * y q) ^ (-(1 / 2 : ℝ))

theorem pairWeight_comm {m : ℕ} (p q : Fin m) (y : Fin m → ℝ) :
    pairWeight p q y = pairWeight q p y := by
  simp only [pairWeight, mul_comm]

theorem pairWeight_nonneg {m : ℕ} (p q : Fin m) (y : Fin m → ℝ) : 0 ≤ pairWeight p q y := by
  unfold pairWeight
  rcases le_or_gt 0 (y p * y q) with h | h
  · exact Real.rpow_nonneg h _
  · rw [Real.rpow_def_of_neg h]
    exact mul_nonneg (Real.exp_pos _).le (by
      -- the real power of a negative number
      nlinarith [Real.cos_sq_add_sin_sq (-(1 / 2 : ℝ) * Real.pi), Real.cos_nonneg_of_mem_Icc
        (show -(1 / 2 : ℝ) * Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by
          constructor <;> nlinarith [Real.pi_pos])])

theorem integrableOn_Icc_rpow_neg_half :
    IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Icc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)

theorem integrableOn_Icc_one_sub_rpow_neg_half :
    IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-(1 / 2 : ℝ))) (Icc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  have := (intervalIntegral.intervalIntegrable_rpow' (a := 1 - 1) (b := 1 - 0)
    (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left 1
  simpa using this.symm

/-- **The weight of two chart coordinates is integrable on the simplex.** -/
theorem integrableOn_simplexChart_rpow_mul {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    IntegrableOn (fun t : Fin n → ℝ ↦ (t a * t b) ^ (-(1 / 2 : ℝ))) (simplexChart n) := by
  classical
  set f : ℝ → ℝ := fun x ↦ x ^ (-(1 / 2 : ℝ))
  set G : Fin n → ℝ → ℝ := fun l ↦ (Icc (0 : ℝ) 1).indicator
    (fun x ↦ (if l = a then f x else 1) * (if l = b then f x else 1))
  have hG : ∀ l, Integrable (G l) := by
    intro l
    simp only [G]
    rw [integrable_indicator_iff measurableSet_Icc]
    by_cases hla : l = a
    · have hlb : l ≠ b := hla ▸ hab
      simpa [hla, hlb, hab, hab.symm, f] using integrableOn_Icc_rpow_neg_half
    · by_cases hlb : l = b
      · simpa [hla, hlb, hab, hab.symm, f] using integrableOn_Icc_rpow_neg_half
      · simp only [hla, hlb, if_false, mul_one]
        exact integrableOn_const (by simp)
  have hP : Integrable (fun t : Fin n → ℝ ↦ ∏ l, G l (t l)) :=
    Integrable.fintype_prod (μ := fun _ ↦ volume) hG
  refine hP.integrableOn.congr_fun (fun t ht ↦ ?_) (measurableSet_simplexChart n)
  simp only [G, indicator_of_mem (mem_Icc_of_mem_simplexChart ht _)]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ a,
    Finset.prod_ite_eq' Finset.univ b]
  simp only [Finset.mem_univ, if_true, f]
  rw [Real.mul_rpow (ht.1 a) (ht.1 b)]

/-- The weight bound on `[0, 1]`: `(x (1 - x))^{-1/2} ≤ 2 (x^{-1/2} + (1 - x)^{-1/2})`. -/
theorem rpow_mul_one_sub_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (x * (1 - x)) ^ (-(1 / 2 : ℝ)) ≤
      2 * (x ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ))) := by
  have h0 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ (-(1 / 2 : ℝ)) := fun y hy ↦ Real.rpow_nonneg hy _
  have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
  have hA := h0 x hx.1
  have hB := h0 (1 - x) hx1
  have hquarter : ((1 : ℝ) / 4) ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h, zero_mul, Real.zero_rpow (by norm_num)]; positivity
  rcases eq_or_lt_of_le hx1 with h' | h'
  · rw [← h', mul_zero, Real.zero_rpow (by norm_num)]; positivity
  rcases le_total x (1 / 2) with hle | hle
  · have hlow : x / 4 ≤ x * (1 - x) := by nlinarith
    calc (x * (1 - x)) ^ (-(1 / 2 : ℝ)) ≤ (x / 4) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)
      _ = 2 * x ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_one_div, Real.mul_rpow h.le (by norm_num), hquarter, mul_comm]
      _ ≤ _ := by linarith
  · have hlow : (1 - x) / 4 ≤ x * (1 - x) := by nlinarith
    calc (x * (1 - x)) ^ (-(1 / 2 : ℝ)) ≤ ((1 - x) / 4) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)
      _ = 2 * (1 - x) ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_one_div, Real.mul_rpow h'.le (by norm_num), hquarter, mul_comm]
      _ ≤ _ := by linarith

/-- The weight of the two coordinates of the points of `Σ_1` is integrable. -/
theorem integrableOn_pairWeight_two :
    IntegrableOn (fun t : Fin 1 → ℝ ↦ pairWeight (0 : Fin 2) 1 (simplexPoint (k := 2) t))
      (simplexChart 1) := by
  set G₁ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun x ↦ x ^ (-(1 / 2 : ℝ))
  set G₂ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun x ↦ (1 - x) ^ (-(1 / 2 : ℝ))
  have h₁ : Integrable fun t : Fin 1 → ℝ ↦ ∏ l, G₁ (t l) :=
    Integrable.fintype_prod (μ := fun _ ↦ volume) fun _ ↦
      (integrable_indicator_iff measurableSet_Icc).2 integrableOn_Icc_rpow_neg_half
  have h₂ : Integrable fun t : Fin 1 → ℝ ↦ ∏ l, G₂ (t l) :=
    Integrable.fintype_prod (μ := fun _ ↦ volume) fun _ ↦
      (integrable_indicator_iff measurableSet_Icc).2 integrableOn_Icc_one_sub_rpow_neg_half
  have hD : IntegrableOn (fun t : Fin 1 → ℝ ↦ 2 * (G₁ (t 0) + G₂ (t 0))) (simplexChart 1) := by
    refine ((h₁.add h₂).const_mul 2).integrableOn.congr_fun (fun t _ ↦ ?_)
      (measurableSet_simplexChart 1)
    simp
  refine hD.mono' ?_ ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    unfold pairWeight
    exact ((continuous_apply (0 : Fin 2)).comp continuous_simplexPoint |>.mul
      ((continuous_apply (1 : Fin 2)).comp continuous_simplexPoint)).measurable.pow_const _
  · rw [ae_restrict_iff' (measurableSet_simplexChart 1)]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hx := mem_Icc_of_mem_simplexChart ht 0
    have hsp0 : simplexPoint (k := 2) t 0 = t 0 :=
      simplexPoint_castSucc (n := 1) t 0
    have hsp1 : simplexPoint (k := 2) t 1 = 1 - t 0 := by
      have := simplexPoint_last (n := 1) t
      simpa using this
    rw [Real.norm_of_nonneg (pairWeight_nonneg _ _ _), pairWeight, hsp0, hsp1]
    simp only [G₁, G₂, indicator_of_mem hx]
    exact rpow_mul_one_sub_le hx

/-- The rotation of the coordinates of `Σ_{n+1}` preserves integrability on the simplex. -/
theorem integrableOn_simplexPoint_comp_finRotate (n : ℕ) (φ : (Fin (n + 2) → ℝ) → ℝ) :
    IntegrableOn (fun t ↦ φ (simplexPoint (k := n + 2) t ∘ finRotate (n + 2)))
        (simplexChart (n + 1)) ↔
      IntegrableOn (fun t ↦ φ (simplexPoint (k := n + 2) t)) (simplexChart (n + 1)) := by
  have hpre : simplexRotateEquiv n ⁻¹' simplexChart (n + 1) = simplexChart (n + 1) := by
    ext t
    simp only [mem_preimage, mem_simplexChart_iff]
    rw [simplexPoint_simplexRotate]
    constructor
    · intro h j; simpa using h ((finRotate (n + 2)).symm j)
    · intro h j; exact h _
  have hmp : MeasurePreserving (simplexRotateEquiv n) volume volume :=
    (measurePreserving_simplexReflect n).comp (measurePreserving_simplexShift n)
  have := hmp.integrableOn_comp_preimage (simplexRotateEquiv n).measurableEmbedding
    (f := fun t ↦ φ (simplexPoint (k := n + 2) t)) (s := simplexChart (n + 1))
  rw [hpre] at this
  refine Iff.trans ?_ this
  refine integrableOn_congr_fun (fun t _ ↦ ?_) (measurableSet_simplexChart _)
  simp only [Function.comp_apply, simplexPoint_simplexRotate]

/-- **The weight of two coordinates is integrable on the simplex** `Σ_{n+1}`. -/
theorem integrableOn_pairWeight {n : ℕ} {p q : Fin (n + 2)} (hpq : p ≠ q) :
    IntegrableOn (fun t ↦ pairWeight p q (simplexPoint (k := n + 2) t))
      (simplexChart (n + 1)) := by
  rcases n with _ | n
  · -- two coordinates
    have hcases : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
      fin_cases p <;> fin_cases q <;> simp_all
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact integrableOn_pairWeight_two
    · simpa only [pairWeight_comm (1 : Fin 2) 0] using integrableOn_pairWeight_two
  · -- rotate a third coordinate to the last place
    have hrot : ∀ m : ℕ, ∀ p q : Fin (n + 3),
        IntegrableOn (fun t ↦ pairWeight ((finRotate (n + 3) ^ m) p) ((finRotate (n + 3) ^ m) q)
          (simplexPoint (k := n + 3) t)) (simplexChart (n + 2)) →
        IntegrableOn (fun t ↦ pairWeight p q (simplexPoint (k := n + 3) t))
          (simplexChart (n + 2)) := by
      intro m
      induction m with
      | zero => intro p q h; simpa using h
      | succ m ih =>
        intro p q h
        refine ih p q ?_
        rw [← integrableOn_simplexPoint_comp_finRotate (n + 1)]
        simpa only [pow_succ', Equiv.Perm.mul_apply, pairWeight, Function.comp_apply] using h
    obtain ⟨r, hrp, hrq⟩ : ∃ r : Fin (n + 3), r ≠ p ∧ r ≠ q := by
      by_contra hne
      push_neg at hne
      have hsub : (Finset.univ : Finset (Fin (n + 3))) ⊆ {p, q} := fun r _ ↦ by
        rcases eq_or_ne r p with h | h
        · simp [h]
        · simp [hne r h]
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := this.trans (Finset.card_le_two)
      omega
    have hfix : ∀ x : Fin (n + 3), finRotate (n + 3) x ≠ x := fun x ↦ by
      have hx : x ∈ (finRotate (n + 3)).supportFinset := by
        rw [supportFinset_finRotate]; exact Finset.mem_univ x
      exact Equiv.Perm.mem_supportFinset_iff.1 hx
    obtain ⟨m, her⟩ := (isCycle_finRotate (n := n + 1)).exists_pow_eq (hfix r)
      (hfix (Fin.last (n + 2)))
    set e := finRotate (n + 3) ^ m
    have hp' : e p ≠ Fin.last (n + 2) := fun h ↦ hrp (e.injective (her.trans h.symm))
    have hq' : e q ≠ Fin.last (n + 2) := fun h ↦ hrq (e.injective (her.trans h.symm))
    refine hrot m p q ?_
    obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 hp'
    obtain ⟨b, hb⟩ := Fin.exists_castSucc_eq.2 hq'
    have hab : a ≠ b := by
      intro h
      exact hpq (e.injective (ha.symm.trans (h ▸ hb)))
    change IntegrableOn (fun t ↦ pairWeight (e p) (e q) (simplexPoint (k := n + 3) t)) _
    rw [← ha, ← hb]
    simp only [pairWeight, simplexPoint_castSucc]
    exact integrableOn_simplexChart_rpow_mul hab

end SimplexWeight

/-! ### Traces of the products (24) -/

section HeatProducts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The trace of a product with two Hilbert–Schmidt factors**, for a product indexed by
`Fin m`. -/
theorem norm_trace_ofFn_prod_le {m : ℕ} (A : Fin m → E →L[ℂ] E) {p q : Fin m} (hpq : p ≠ q)
    (N : Fin m → ℝ) (hN : ∀ j, j ≠ p → j ≠ q → ‖A j‖ ≤ N j) (hp : IsHS (A p))
    (hq : IsHS (A q)) :
    ‖(List.ofFn A).prod.trace‖ ≤ (A p).hilbertSchmidtNorm * (A q).hilbertSchmidtNorm *
      ∏ j, (if j = p ∨ j = q then 1 else N j) := by
  classical
  have key : ∀ p q : Fin m, p < q → IsHS (A p) → IsHS (A q) →
      (∀ j, j ≠ p → j ≠ q → ‖A j‖ ≤ N j) →
      ‖(List.ofFn A).prod.trace‖ ≤ (A p).hilbertSchmidtNorm * (A q).hilbertSchmidtNorm *
        ∏ j, (if j = p ∨ j = q then 1 else N j) := by
    intro p q hlt hp hq hN
    set N' : ℕ → ℝ := fun j ↦ if hj : j < m then N ⟨j, hj⟩ else 1
    have h := norm_trace_list_prod_le (List.ofFn A) (p := p.val) (q := q.val) hlt
      (by simp) N' (fun j hj h1 h2 ↦ by
        simp only [List.length_ofFn] at hj
        simp only [List.getElem_ofFn, N', dif_pos hj]
        exact hN _ (fun h ↦ h1 (by rw [← h])) (fun h ↦ h2 (by rw [← h])))
      (by simpa using hp) (by simpa using hq)
    simp only [List.getElem_ofFn, List.length_ofFn] at h
    refine h.trans_eq ?_
    congr 1
    rw [← Fin.prod_univ_eq_prod_range (fun j ↦ if j = (p : ℕ) ∨ j = (q : ℕ) then 1 else N' j)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_inj, N', dif_pos j.isLt, Fin.eta]
  rcases lt_or_gt_of_ne hpq with h | h
  · exact key p q h hp hq hN
  · have := key q p h hq hp fun j h1 h2 ↦ hN j h2 h1
    refine this.trans_eq ?_
    rw [mul_comm (A q).hilbertSchmidtNorm]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by simp only [or_comm]

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **The trace of a product (24)** with two `L²` factors: if the kernels of `e^{-s_p P}` and
`e^{-s_q P}` are bounded on the diagonal by `K_p` and `K_q`, then
`|Tr(M_{u_1} e^{-z s_1 P} ⋯ M_{u_m} e^{-z s_m P})| ≤ √K_p ‖u_p‖₂ √K_q ‖u_q‖₂ ∏_{j ≠ p, q} ‖u_j‖_∞`
for `Re z = 1/2`. -/
theorem norm_trace_heatProduct_le (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z.re = 1 / 2) {m : ℕ} (u : Fin m → X → ℂ)
    (hu : ∀ j, MemLp (fun x : WithMetric g ↦ u j x.ofWithMetric) ∞ (vol g)) {p q : Fin m}
    (hpq : p ≠ q) (s : Fin m → ℝ) (hs0 : ∀ j, 0 ≤ s j) (hsp : 0 < s p) (hsq : 0 < s q)
    {Kp Kq : ℝ} (hKp : ∀ x : X, ‖kerP g h (heatFn 1 (s p)) x x‖ ≤ Kp)
    (hKq : ∀ x : X, ‖kerP g h (heatFn 1 (s q)) x x‖ ≤ Kq) :
    ‖(heatProduct g h z (fun j ↦ mulOp g (u j)) s).trace‖ ≤
      √Kp * lpNorm g 2 (u p) * (√Kq * lpNorm g 2 (u q)) *
        ∏ j, (if j = p ∨ j = q then 1 else lpNorm g ∞ (u j)) := by
  obtain ⟨hHp, hnp⟩ := hilbertSchmidtNorm_mulOp_opP_le g hh hz hsp hKp (hu p)
  obtain ⟨hHq, hnq⟩ := hilbertSchmidtNorm_mulOp_opP_le g hh hz hsq hKq (hu q)
  have hz0 : 0 ≤ z.re := by rw [hz]; norm_num
  have h := norm_trace_ofFn_prod_le (fun j ↦ mulOp g (u j) * opP g h (heatFn z (s j))) hpq
    (fun j ↦ lpNorm g ∞ (u j)) (fun j _ _ ↦ by
      refine (norm_mul_le _ _).trans ?_
      have h1 := norm_mulOp_le g (u j)
      have h2 := norm_opP_heatFn_le g h hz0 (hs0 j)
      calc ‖mulOp g (u j)‖ * ‖opP g h (heatFn z (s j))‖ ≤ lpNorm g ∞ (u j) * 1 :=
            mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
        _ = _ := mul_one _) hHp hHq
  refine h.trans ?_
  have hP : 0 ≤ ∏ j, (if j = p ∨ j = q then 1 else lpNorm g ∞ (u j)) :=
    Finset.prod_nonneg fun j _ ↦ by split_ifs <;> first | exact zero_le_one | exact ENNReal.toReal_nonneg
  exact mul_le_mul_of_nonneg_right (mul_le_mul hnp hnq
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    ((ContinuousLinearMap.hilbertSchmidtNorm_nonneg _).trans hnp)) hP

theorem sqrt_div_mul_sqrt_div {a s t h : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) :
    √(a / (s * h ^ 2)) * √(a / (t * h ^ 2)) = a * (h ^ 2)⁻¹ * pairWeight 0 1 ![s, t] := by
  have hpw : pairWeight 0 1 ![s, t] = (√(s * t))⁻¹ := by
    simp only [pairWeight, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  rw [hpw, ← Real.sqrt_mul (by positivity)]
  have e : a / (s * h ^ 2) * (a / (t * h ^ 2)) = (a * (h ^ 2)⁻¹) ^ 2 / (s * t) := by
    field_simp
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity), div_eq_mul_inv]

end HeatProducts

/-! ### Lemma 27 at a finite order -/

section Lemma27

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

theorem contDiff_Gk_of_contDiff {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (k : ℕ) : ContDiff ℝ ∞ (Gk F k) := by
  unfold Gk
  exact (Complex.ofRealCLM.contDiff.pow k).mul (contDiff_infty_iff_deriv.1 hF).2

theorem norm_half_sub_I_mul_le (ξ : ℝ) : ‖1 / 2 - Complex.I * ξ‖ ≤ 1 + |ξ| := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- **Lemma 27 at a finite order**, for a smooth `F` such that `G_{k+2}` has a weight `w`. The
constant is a multiple of the moment `∫ (1 + |ξ|)^{k+1} |w|`. The order is the order of item 1 of
Lemma 23 for the heat parameters `Re z = 1`. -/
theorem norm_traceForm_le_of_weight {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (k : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, HasBounds16 σ n β h →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℝ → ℂ, ContDiff ℝ ∞ F → ∀ w : ℝ → ℂ, AEStronglyMeasurable w →
        Integrable (fun ξ ↦ (1 + |ξ|) ^ (k + 2 - 1) * ‖w ξ‖) →
        (∀ lam, 0 ≤ lam → Gk F (k + 2) lam =
          ∫ ξ, w ξ * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam))) → ∀ i, ∀ v : Fin (k + 2) → X → ℂ,
        (∀ j, MemLp (fun x : WithMetric (β i) ↦ v j x.ofWithMetric) ∞ (vol (β i))) →
        ‖traceForm (β i) (h i) F (k + 2) v‖ ≤
          C * (∫ ξ, (1 + |ξ|) ^ (k + 2 - 1) * ‖w ξ‖) * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) *
            ∏ j : Fin k, lpNorm (β i) ∞ (v j.succ.succ) := by
  classical
  obtain ⟨n, hn⟩ := lemma23_heat_bounds (X := X) hσ 1 1 one_pos
  refine ⟨n, fun {ι β h} hβ ↦ ?_⟩
  obtain ⟨C₀, N₀, hC₀⟩ := hn β h hβ
  set K : ℝ := |C₀| * 2 ^ N₀ with hKdef
  have hK0 : 0 ≤ K := by positivity
  set S : Equiv.Perm (Fin (k + 2)) → ℝ := fun τ ↦
    ∫ t in simplexChart (k + 1), pairWeight (τ.symm 0) (τ.symm 1) (simplexPoint (k := k + 2) t)
  have hS0 : ∀ τ, 0 ≤ S τ := fun τ ↦ setIntegral_nonneg (measurableSet_simplexChart _)
    fun t _ ↦ pairWeight_nonneg _ _ _
  refine ⟨4 * Real.pi * K * ∑ τ, S τ,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun τ _ ↦ hS0 τ),
    fun F hF w hwm hwi hGw i v hv ↦ ?_⟩
  set W : ℝ := ∫ ξ, (1 + |ξ|) ^ (k + 2 - 1) * ‖w ξ‖
  have hhi := hβ.1 i
  have hh : 0 < h i := hhi.1
  set g := β i
  set Pv : ℝ := lpNorm g 2 (v 0) * lpNorm g 2 (v 1) * ∏ j : Fin k, lpNorm g ∞ (v j.succ.succ)
  have hPv : 0 ≤ Pv := by
    have : ∀ (p : ℝ≥0∞) (u : X → ℂ), 0 ≤ lpNorm g p u := fun _ _ ↦ ENNReal.toReal_nonneg
    exact mul_nonneg (mul_nonneg (this _ _) (this _ _)) (Finset.prod_nonneg fun _ _ ↦ this _ _)
  -- the diagonal heat kernel bound
  have hdiag : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : X, ‖kerP g (h i) (heatFn 1 s) x x‖ ≤ K / (s * h i ^ 2) := by
    intro s hs x
    have := (hC₀ i s hs 1 (by norm_num) (by norm_num)).2.2 x x
    refine this.trans (div_le_div_of_nonneg_right ?_ (by have := hs.1; positivity))
    rw [norm_one, show (1 : ℝ) + 1 = 2 by norm_num]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  -- the bound of one ordering
  have hτ : ∀ τ : Equiv.Perm (Fin (k + 2)),
      ‖cyclicSum g (h i) (Gk F (k + 2)) (fun j ↦ mulOp g (v (τ j)))‖ ≤
        W * (K * (h i ^ 2)⁻¹ * S τ * Pv) := by
    intro τ
    set p := τ.symm 0
    set q := τ.symm 1
    have hpq : p ≠ q := fun e ↦ by have := congrArg τ e; simp [p, q] at this
    have hlim := lemma26_heat_rep_weight g hh (k := k + 2) (by omega) (contDiff_Gk_of_contDiff hF _) hwm hwi
      hGw (fun j ↦ mulOp g (v (τ j)))
    rw [cyclicSum, hlim.limUnder_eq]
    set B : ℝ := K * (h i ^ 2)⁻¹ * S τ * Pv
    have hB0 : 0 ≤ B := by have := hS0 τ; positivity
    -- the bound of the simplex integral
    have hSI : ∀ ξ : ℝ, ‖simplexIntegral (k + 2) (fun s ↦
        (heatProduct g (h i) (1 / 2 - Complex.I * ξ) (fun j ↦ mulOp g (v (τ j))) s).trace)‖ ≤
          B := by
      intro ξ
      have hzre : (1 / 2 - Complex.I * ξ).re = 1 / 2 := by simp
      have hint := (integrableOn_pairWeight (n := k) hpq).const_mul (K * (h i ^ 2)⁻¹ * Pv)
      refine (norm_integral_le_of_norm_le hint ?_).trans_eq ?_
      · filter_upwards [ae_simplexPoint_pos k] with t ht
        set sp := simplexPoint (k := k + 2) t
        have hsum := sum_simplexPoint' (n := k + 1) t
        have hs1 : ∀ j, sp j ≤ 1 := fun j ↦ by
          rw [← hsum]
          exact Finset.single_le_sum (fun l _ ↦ (ht l).le) (Finset.mem_univ j)
        have htr := norm_trace_heatProduct_le g hh hzre (fun j ↦ v (τ j)) (fun j ↦ hv _) hpq sp
          (fun j ↦ (ht j).le) (ht p) (ht q) (hdiag (sp p) ⟨ht p, hs1 p⟩)
          (hdiag (sp q) ⟨ht q, hs1 q⟩)
        refine htr.trans_eq ?_
        have hvp : v (τ p) = v 0 := by simp [p]
        have hvq : v (τ q) = v 1 := by simp [q]
        have hprod : ∏ j, (if j = p ∨ j = q then 1 else lpNorm g ∞ (v (τ j))) =
            ∏ j : Fin k, lpNorm g ∞ (v j.succ.succ) := by
          set f : Fin (k + 2) → ℝ := fun m ↦ if m = 0 ∨ m = 1 then 1 else lpNorm g ∞ (v m)
          have hf : ∀ j, (if j = p ∨ j = q then 1 else lpNorm g ∞ (v (τ j))) = f (τ j) := by
            intro j
            simp only [f, p, q, Equiv.eq_symm_apply]
          have f0 : f 0 = 1 := by simp [f]
          have f1 : f (Fin.succ 0) = 1 := by simp [f, Fin.succ_zero_eq_one]
          have fs : ∀ j : Fin k, f j.succ.succ = lpNorm g ∞ (v j.succ.succ) := by
            intro j
            simp only [f]
            rw [if_neg]
            rintro (h0 | h1)
            · exact Fin.succ_ne_zero _ h0
            · rw [← Fin.succ_zero_eq_one] at h1
              exact Fin.succ_ne_zero j (Fin.succ_injective _ h1)
          rw [Finset.prod_congr rfl fun j _ ↦ hf j, Equiv.prod_comp τ f, Fin.prod_univ_succ,
            Fin.prod_univ_succ, f0, f1, one_mul, one_mul]
          exact Finset.prod_congr rfl fun j _ ↦ fs j
        rw [hvp, hvq, hprod]
        have hpw : pairWeight p q sp = pairWeight 0 1 ![sp p, sp q] := by
          simp [pairWeight]
        rw [hpw]
        calc √(K / (sp p * h i ^ 2)) * lpNorm g 2 (v 0) * (√(K / (sp q * h i ^ 2)) *
              lpNorm g 2 (v 1)) * ∏ j : Fin k, lpNorm g ∞ (v j.succ.succ)
            = (√(K / (sp p * h i ^ 2)) * √(K / (sp q * h i ^ 2))) * Pv := by ring
          _ = _ := by rw [sqrt_div_mul_sqrt_div hK0 (ht p) (ht q) hh]; ring
      · rw [integral_const_mul]
        exact mul_right_comm (K * (h i ^ 2)⁻¹) Pv (S τ)
    have hpt : ∀ ξ : ℝ, ‖w ξ * ((-(1 / 2 - Complex.I * ξ)) ^ (k + 2 - 1) *
        simplexIntegral (k + 2) (fun s ↦
          (heatProduct g (h i) (1 / 2 - Complex.I * ξ) (fun j ↦ mulOp g (v (τ j))) s).trace))‖ ≤
        (1 + |ξ|) ^ (k + 2 - 1) * ‖w ξ‖ * B := by
      intro ξ
      rw [norm_mul, norm_mul, norm_pow, norm_neg]
      have h1 := norm_half_sub_I_mul_le ξ
      have h2 := hSI ξ
      calc ‖w ξ‖ * (‖1 / 2 - Complex.I * ξ‖ ^ (k + 2 - 1) * ‖simplexIntegral (k + 2) _‖)
          ≤ ‖w ξ‖ * ((1 + |ξ|) ^ (k + 2 - 1) * B) := by gcongr
        _ = _ := by ring
    refine (norm_integral_le_of_norm_le (hwi.mul_const B) (Eventually.of_forall hpt)).trans ?_
    rw [integral_mul_const]
  -- the sum over the orderings
  have hsum : ‖∑ τ : Equiv.Perm (Fin (k + 2)),
      cyclicSum g (h i) (Gk F (k + 2)) (fun j ↦ mulOp g (v (τ j)))‖ ≤
        W * (K * (h i ^ 2)⁻¹ * (∑ τ, S τ) * Pv) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun τ _ ↦ hτ τ).trans_eq ?_)
    rw [← Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hconst : ‖(-1 : ℂ) ^ (k + 2) / ((k + 2 : ℕ) : ℂ) * (4 * Real.pi * h i ^ 2) *
      (((k + 2).factorial : ℂ))⁻¹‖ ≤ 4 * Real.pi * h i ^ 2 := by
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_inv]
    have hA : ‖((k + 2 : ℕ) : ℂ)‖ = (k + 2 : ℕ) := Complex.norm_natCast _
    have hB : ‖(((k + 2).factorial : ℕ) : ℂ)‖ = ((k + 2).factorial : ℕ) := Complex.norm_natCast _
    have hC : ‖(4 * Real.pi * h i ^ 2 : ℂ)‖ = 4 * Real.pi * h i ^ 2 := by
      rw [show (4 * Real.pi * h i ^ 2 : ℂ) = ((4 * Real.pi * h i ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hA, hB, hC]
    have h1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    have h2 : (1 : ℝ) ≤ (((k + 2).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    have hpos : 0 ≤ 4 * Real.pi * h i ^ 2 := by positivity
    calc 1 / ((k + 2 : ℕ) : ℝ) * (4 * Real.pi * h i ^ 2) * ((((k + 2).factorial : ℕ) : ℝ))⁻¹
        ≤ 1 * (4 * Real.pi * h i ^ 2) * 1 := by
          gcongr
          · rw [div_le_one (by linarith)]; exact h1
          · exact inv_le_one_of_one_le₀ h2
      _ = _ := by ring
  unfold traceForm
  rw [norm_mul]
  have hh2 : h i ^ 2 * (h i ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  calc _ ≤ (4 * Real.pi * h i ^ 2) *
        (W * (K * (h i ^ 2)⁻¹ * (∑ τ, S τ) * Pv)) :=
        mul_le_mul hconst hsum (norm_nonneg _) (by positivity)
    _ = 4 * Real.pi * K * (∑ τ, S τ) * W * Pv * (h i ^ 2 * (h i ^ 2)⁻¹) := by
        ring
    _ = _ := by rw [hh2, mul_one]; simp only [Pv]; ring

/-- **Lemma 27 at a finite order**, for tests of compact support in `[0, R]` (the statement of
`lemma27_trace_bound_test_order`). -/
theorem lemma27_trace_bound_test_order_aux {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (k : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ F : ℝ → ℂ, IsTestFnBelow R F → ∀ i, ∀ v : Fin (k + 2) → X → ℂ,
        (∀ j, MemLp (fun x : WithMetric (β i) ↦ v j x.ofWithMetric) ∞ (vol (β i))) →
        ‖traceForm (β i) (h i) F (k + 2) v‖ ≤
          C * cNorm (k + 4) F * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) *
            ∏ j : Fin k, lpNorm (β i) ∞ (v j.succ.succ) := by
  obtain ⟨n, hn⟩ := norm_traceForm_le_of_weight (X := X) hσ k
  obtain ⟨Cw, hCw⟩ := lemma26_weight_Gk (k := k + 2) (by omega) R
  refine ⟨n, fun {ι β h} hβ ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hn hβ
  refine ⟨C * Cw, fun F hF i v hv ↦ ?_⟩
  obtain ⟨w, hwm, hwi, hGw, hwb⟩ := hCw F hF
  refine (hC F hF.1 w hwm hwi hGw i v hv).trans ?_
  have hlp : ∀ (p : ℝ≥0∞) (u : X → ℂ), 0 ≤ lpNorm (β i) p u := fun _ _ ↦ ENNReal.toReal_nonneg
  have h1 := hlp 2 (v 0)
  have h2 := hlp 2 (v 1)
  have h3 : 0 ≤ ∏ j : Fin k, lpNorm (β i) ∞ (v j.succ.succ) := Finset.prod_nonneg fun _ _ ↦ hlp _ _
  rw [mul_assoc C Cw]
  gcongr

/-- **Lemma 27**, for tests of compact support in `[0, R]`: `C_{F,k} = C_k ‖F‖_{C^{k+2}}`. -/
theorem lemma27_trace_bound_test {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type}
    {β : ι → Metric X} {h : ι → ℝ} (hβ : IsBackground σ β h) (R : ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ F : ℝ → ℂ, IsTestFnBelow R F → ∀ i, ∀ v : Fin (k + 2) → X → ℂ,
      (∀ j, MemLp (fun x : WithMetric (β i) ↦ v j x.ofWithMetric) ∞ (vol (β i))) →
      ‖traceForm (β i) (h i) F (k + 2) v‖ ≤
        C * cNorm (k + 4) F * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) *
          ∏ j : Fin k, lpNorm (β i) ∞ (v j.succ.succ) := by
  obtain ⟨n, hn⟩ := lemma27_trace_bound_test_order_aux (X := X) hσ R k
  exact hn (HasBounds16.mono hβ le_top)

/-- **Lemma 27, (25).** For `k ≥ 2` and bounded functions `v_j`,
`|𝒯_F^{[k]}(v₁, …, v_k)| ≤ C_{F,k} ‖v₁‖₂ ‖v₂‖₂ ∏_{j ≥ 3} ‖v_j‖_∞`, uniformly in `h` under (16).
By symmetry (`traceForm_perm`) any two arguments may be taken in `L²`; by density the form
extends continuously in these two arguments to `L²`. -/
theorem lemma27_trace_bound {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric X}
    {h : ι → ℝ} (hβ : IsBackground σ β h) {F : ℝ → ℂ} (hF : IsTraceTest F) (k : ℕ) :
    ∃ C : ℝ, ∀ i, ∀ v : Fin (k + 2) → X → ℂ,
      (∀ j, MemLp (fun x : WithMetric (β i) ↦ v j x.ofWithMetric) ∞ (vol (β i))) →
      ‖traceForm (β i) (h i) F (k + 2) v‖ ≤
        C * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) *
          ∏ j : Fin k, lpNorm (β i) ∞ (v j.succ.succ) := by
  rcases hF with ⟨R, hR⟩ | rfl
  · obtain ⟨C, hC⟩ := lemma27_trace_bound_test hσ hβ R k
    exact ⟨C * cNorm (k + 4) F, hC F hR⟩
  · obtain ⟨n, hn⟩ := norm_traceForm_le_of_weight (X := X) hσ k
    obtain ⟨C, -, hC⟩ := hn (HasBounds16.mono hβ le_top)
    obtain ⟨w, hwm, hw, hGw⟩ := lemma26_weight_Gk_heat (k := k + 2) (by omega)
    exact ⟨_, hC _ (Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff.neg) w hwm hw hGw⟩

end Lemma27

end HearSurface
