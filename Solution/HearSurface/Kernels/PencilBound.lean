module

public import Solution.HearSurface.Kernels.Pencil

/-!
# The derivatives of the heat traces of generalized eigenvalue problems, with bounds

* `genDeriv`: the `k`-th derivative of `∑_i e^{-z λ_i(t)}`, a cyclic sum of divided differences of
  `G_k(λ) = λ^k (e^{-zλ})'`.
* `hasDerivAt_genDeriv`: it is the derivative of the one of order `k - 1`.
* `exists_norm_genCycle_le`: the bound of Step 1 of the proof of Lemma 26, uniform in the
  dimension.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set Matrix
open scoped Matrix.Norms.L2Operator ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The derivatives -/

/-- The function `G_k(λ) = λ^k F'(λ)` for `F(λ) = e^{-zλ}`. -/
def heatGk (z : ℂ) (k : ℕ) (y : ℂ) : ℂ :=
  y ^ k * (-z * Complex.exp (-(z * y)))

theorem differentiable_heatGk (z : ℂ) (k : ℕ) : Differentiable ℂ (heatGk z k) := by
  unfold heatGk; fun_prop

theorem deriv_cexp_neg_mul (z y : ℂ) :
    deriv (fun y ↦ Complex.exp (-(z * y))) y = -z * Complex.exp (-(z * y)) := by
  have h1 : HasDerivAt (fun y ↦ -(z * y)) (-z) y := by
    simpa using ((hasDerivAt_id y).const_mul z).fun_neg
  rw [h1.cexp.deriv]; ring

/-- The cyclic sum `∑_i G_k[λ_{i_1}, …, λ_{i_k}] ∏_j W(i_j, i_{j+1})` for `F(λ) = e^{-zλ}`. -/
def genCycle (z : ℂ) (k : ℕ) (lam : ι → ℝ) (W : Matrix ι ι ℂ) : ℂ :=
  ∑ i : Fin k → ι, divDiff (fun y : ℝ ↦ heatGk z k y) (fun j ↦ lam (i j)) *
    ∏ j, W (i j) (i (finRotate k j))

/-- The derivative of order `k` of `∑_i e^{-z λ_i(t)}`. -/
def genDeriv (z : ℂ) (k : ℕ) (lam : ι → ℝ) (W : Matrix ι ι ℂ) : ℂ :=
  if k = 0 then ∑ i, Complex.exp (-(z * lam i)) else
    (-1) ^ k * ((k - 1).factorial : ℂ) * genCycle z k lam W

/-- **Step 2 of Lemma 26.** The derivatives of the traces `∑_i e^{-z λ_i(t)}` over the
generalized eigenvalues `A u = λ (1 + t V) u`, in an open set of parameters on which these
eigenvalues are bounded. -/
theorem hasDerivAt_genDeriv {A V : Matrix ι ι ℂ} {I : Set ℝ} (hI : IsOpen I)
    {lam : ℝ → ι → ℝ} {T : ℝ → Matrix ι ι ℂ} {R : ℝ} (hR : 0 < R)
    (hT : ∀ t ∈ I, IsGenDiag A (1 + (t : ℂ) • V) (lam t) (T t))
    (hlam : ∀ t ∈ I, ∀ i, |lam t i| < R) (z : ℂ) (k : ℕ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun t ↦ genDeriv z k (lam t) ((T t)ᴴ * V * T t))
      (genDeriv z (k + 1) (lam t) ((T t)ᴴ * V * T t)) t := by
  have hu : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, IsUnit (pencil A V ((t : ℂ), ζ)) := fun ζ hζ ↦
    (hT t ht).isUnit (sub_lam_ne_zero (hlam t ht) hζ)
  have hcyc : ∀ k, 1 ≤ k → ∀ t ∈ I, pencilCycle A V R (heatGk z k) k (t : ℂ) =
      genCycle z k (lam t) ((T t)ᴴ * V * T t) := fun k hk t ht ↦
    pencilCycle_eq_sum hR (differentiable_heatGk z k) (hT t ht) (hlam t ht) hk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hg : Differentiable ℂ fun y ↦ Complex.exp (-(z * y)) := by fun_prop
    have h := (hasDerivAt_pencilTrace hR hg hu).comp_ofReal
    have h2 : (fun t : ℝ ↦ genDeriv z 0 (lam t) ((T t)ᴴ * V * T t)) =ᶠ[𝓝 t]
        fun t : ℝ ↦ pencilTrace A V R (fun y ↦ Complex.exp (-(z * y))) t := by
      filter_upwards [hI.mem_nhds ht] with s hs
      rw [pencilTrace_eq_sum hR hg (hT s hs) (hlam s hs), genDeriv, ite_eq_left rfl]
    refine (h.congr_of_eventuallyEq h2).congr_deriv ?_
    have h3 : (fun ζ ↦ ζ * deriv (fun y ↦ Complex.exp (-(z * y))) ζ) = heatGk z 1 := by
      funext ζ; rw [deriv_cexp_neg_mul, heatGk, pow_one]
    rw [h3, zero_add, hcyc 1 le_rfl t ht, genDeriv, ite_eq_right one_ne_zero]
    simp
  · have h := (hasDerivAt_pencilCycle hR (differentiable_heatGk z k) hu k).comp_ofReal
    have h' := h.const_mul ((-1 : ℂ) ^ k * ((k - 1).factorial : ℂ))
    have h2 : (fun t : ℝ ↦ genDeriv z k (lam t) ((T t)ᴴ * V * T t)) =ᶠ[𝓝 t]
        fun t : ℝ ↦ (-1 : ℂ) ^ k * ((k - 1).factorial : ℂ) * pencilCycle A V R (heatGk z k) k t := by
      filter_upwards [hI.mem_nhds ht] with s hs
      rw [hcyc k hk s hs, genDeriv, ite_eq_right (by omega)]
    refine (h'.congr_of_eventuallyEq h2).congr_deriv ?_
    have h3 : (fun ζ ↦ ζ * heatGk z k ζ) = heatGk z (k + 1) := by
      funext ζ; simp only [heatGk, pow_succ]; ring
    rw [h3, hcyc (k + 1) (by omega) t ht, genDeriv, ite_eq_right (Nat.succ_ne_zero k),
      Nat.add_sub_cancel]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    ring

/-! ### The bound -/

/-- `x^n e^{-x/4} ≤ n! 4^n` for `x ≥ 0`. -/
theorem pow_mul_exp_neg_quarter_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ n * Real.exp (-(x / 4)) ≤ n.factorial * 4 ^ n := by
  have h := Real.pow_div_factorial_le_exp (x / 4) (by positivity) n
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- One term of the bound: the power `y^p` of the barycenter `y = ∑ s_j λ_{i_j}` expands into
products over the nodes. -/
theorem norm_sum_cycle_pow_mul_exp_le {k : ℕ} (hk : 1 ≤ k) {p : ℕ} (hp : p ≤ k) {z : ℂ}
    (hz : 1 / 2 ≤ z.re) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {W : Matrix ι ι ℂ} {m : ℝ}
    (hW : ‖W‖ ≤ m) {s : Fin k → ℝ} (hs : ∀ j, 0 ≤ s j) (hs1 : ∑ j, s j = 1) :
    ‖∑ i : Fin k → ι, (((∑ j, s j * lam (i j) : ℝ) : ℂ) ^ p *
        Complex.exp (-(z * (∑ j, s j * lam (i j) : ℝ)))) * ∏ j, W (i j) (i (finRotate k j))‖ ≤
      (k : ℝ) ^ p * ((k.factorial * 4 ^ k : ℝ) ^ k * (∑ a, Real.exp (-(lam a / (4 * k)))) * m ^ k) := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set K : ℝ := k.factorial * 4 ^ k
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 k.factorial_ne_zero
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by norm_num))
  obtain ⟨q, hq⟩ : ∃ q, 1 / (k : ℝ) ≤ s q := by
    by_contra hcon
    push Not at hcon
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have := Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hcon j
    rw [hs1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hk0.ne'] at this
    exact lt_irrefl _ this
  -- the factors at the nodes for a choice `c` of nodes in the power
  set n : (Fin p → Fin k) → Fin k → ℕ := fun c j ↦ (Finset.univ.filter fun l ↦ c l = j).card
  set d : (Fin p → Fin k) → Fin k → ι → ℂ := fun c j a ↦
    ((s j * lam a : ℝ) : ℂ) ^ n c j * Complex.exp (-(z * (s j * lam a : ℝ)))
  have hexp : ∀ i : Fin k → ι, ((∑ j, s j * lam (i j) : ℝ) : ℂ) ^ p *
      Complex.exp (-(z * (∑ j, s j * lam (i j) : ℝ))) = ∑ c : Fin p → Fin k, ∏ j, d c j (i j) := by
    intro i
    have h1 : ((∑ j, s j * lam (i j) : ℝ) : ℂ) ^ p =
        ∑ c : Fin p → Fin k, ∏ j, ((s j * lam (i j) : ℝ) : ℂ) ^ n c j := by
      rw [Complex.ofReal_sum, Fintype.sum_pow]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.prod_comp (fun j ↦ ((s j * lam (i j) : ℝ) : ℂ)) c]
      refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      rw [Finset.card_eq_zero.2, pow_zero]
      refine Finset.filter_eq_empty_iff.2 fun l _ hl ↦ hj ?_
      exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl⟩
    have h2 : Complex.exp (-(z * (∑ j, s j * lam (i j) : ℝ))) =
        ∏ j, Complex.exp (-(z * (s j * lam (i j) : ℝ))) := by
      rw [← Complex.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, Complex.ofReal_sum]
    rw [h1, h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [← Finset.prod_mul_distrib]
  have hd : ∀ c j a, ‖d c j a‖ ≤ K * Real.exp (-(s j * lam a / 4)) := by
    intro c j a
    have hx : 0 ≤ s j * lam a := mul_nonneg (hs j) (hlam a)
    have hn : n c j ≤ k := by
      refine (Finset.card_filter_le _ _).trans ?_
      simpa using hp
    have h1 := pow_mul_exp_neg_quarter_le (n c j) hx
    have h2 : ((n c j).factorial : ℝ) * 4 ^ n c j ≤ K := by
      refine mul_le_mul ?_ (pow_le_pow_right₀ (by norm_num) hn) (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le hn
    have h3 : ‖d c j a‖ = (s j * lam a) ^ n c j * Real.exp (-(z.re * (s j * lam a))) := by
      simp only [d]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_exp]
      simp
    rw [h3]
    calc (s j * lam a) ^ n c j * Real.exp (-(z.re * (s j * lam a)))
        ≤ (s j * lam a) ^ n c j * Real.exp (-(s j * lam a / 4) + -(s j * lam a / 4)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg hx _)
          nlinarith
      _ = ((s j * lam a) ^ n c j * Real.exp (-(s j * lam a / 4))) *
            Real.exp (-(s j * lam a / 4)) := by rw [Real.exp_add]; ring
      _ ≤ K * Real.exp (-(s j * lam a / 4)) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
  have hd1 : ∀ c j a, ‖d c j a‖ ≤ K := fun c j a ↦ (hd c j a).trans
    (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (by
      have := mul_nonneg (hs j) (hlam a); linarith)))
  set E : ℝ := ∑ a, Real.exp (-(lam a / (4 * k)))
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hW
  have hterm : ∀ c : Fin p → Fin k,
      ‖∑ i : Fin k → ι, (∏ j, d c j (i j)) * ∏ j, W (i j) (i (finRotate k j))‖ ≤ K ^ k * E * m ^ k := by
    intro c
    refine (norm_sum_cycle_le (fun _ ↦ W) (d c) (fun _ ↦ K) (fun _ ↦ m) q (hd1 c)
      (fun _ ↦ by linarith) (fun _ ↦ hW)).trans ?_
    rw [Finset.prod_const, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hm0 _)
    have h1 : ∑ a, ‖d c q a‖ ≤ K * E := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ (hd c q a).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by linarith)
      have := mul_le_mul_of_nonneg_right hq (hlam a)
      calc lam a / (4 * k) = 1 / k * lam a / 4 := by field_simp
        _ ≤ _ := by linarith
    calc K ^ (k - 1) * ∑ a, ‖d c q a‖ ≤ K ^ (k - 1) * (K * E) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K ^ k * E := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  simp only [hexp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ ↦ hterm c).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rfl

/-- The derivatives of `G_k(λ) = λ^k (e^{-zλ})'` of order `n ≤ k`. -/
theorem iteratedDeriv_heatGk (z : ℂ) (k n : ℕ) (y : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ heatGk z k y) y =
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℂ) * (k.descFactorial i : ℂ) * (-z) ^ (n - i + 1)) *
        ((y : ℂ) ^ (k - i) * Complex.exp (-(z * y))) := by
  have hp : ContDiff ℝ ∞ fun y : ℝ ↦ (y : ℂ) ^ k := Complex.ofRealCLM.contDiff.pow k
  have hE : ContDiff ℝ ∞ fun y : ℝ ↦ -z * Complex.exp (-(z * y)) := by
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff).neg)
  have hpd : ∀ i, iteratedDeriv i (fun y : ℝ ↦ (y : ℂ) ^ k) =
      fun y : ℝ ↦ (k.descFactorial i : ℂ) * (y : ℂ) ^ (k - i) := by
    intro i
    rw [iteratedDeriv_comp_ofReal (g := fun y ↦ y ^ k) (by fun_prop)]
    funext y
    rw [iteratedDeriv_pow]
  have hEd : ∀ i, iteratedDeriv i (fun y : ℝ ↦ -z * Complex.exp (-(z * y))) =
      fun y : ℝ ↦ (-z) ^ (i + 1) * Complex.exp (-(z * y)) := by
    intro i
    funext y
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_neg_mul]
    ring
  show iteratedDeriv n (fun y : ℝ ↦ (y : ℂ) ^ k * (-z * Complex.exp (-(z * y)))) y = _
  rw [iteratedDeriv_fun_mul (hp.contDiffAt.of_le (by exact_mod_cast le_top))
    (hE.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hpd, hEd]
  ring

/-- **The bound of Step 1 of Lemma 26 for `G_k`.** The cyclic sums of the divided differences of
`G_k(λ) = λ^k (e^{-zλ})'` are bounded by `C (1 + |z|)^k ‖W‖^k ∑_a e^{-λ_a / 4k}`, with a constant
that depends on `k` only, for `Re z ≥ 1/2` and nonnegative nodes. -/
theorem exists_norm_genCycle_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (z : ℂ), 1 / 2 ≤ z.re → ∀ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i) →
      ∀ (W : Matrix (Fin N) (Fin N) ℂ) (m : ℝ), ‖W‖ ≤ m →
        ‖genCycle z k lam W‖ ≤ C * (1 + ‖z‖) ^ k * m ^ k * ∑ a, Real.exp (-(lam a / (4 * k))) := by
  have := isFiniteMeasure_restrict_simplexChart (k - 1)
  set v : ℝ := (volume.restrict (simplexChart (k - 1))).real univ
  have hv : 0 ≤ v := measureReal_nonneg
  set Q : ℝ := (k.factorial * 4 ^ k : ℝ) ^ k
  set a : ℕ → ℝ := fun i ↦ ((k - 1).choose i : ℝ) * (k.descFactorial i : ℝ)
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by positivity
  refine ⟨(∑ i ∈ Finset.range (k - 1 + 1), a i * ((k : ℝ) ^ (k - i) * Q)) * v, by positivity,
    fun N z hz lam hlam W m hW ↦ ?_⟩
  set E : ℝ := ∑ a, Real.exp (-(lam a / (4 * k)))
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hW
  -- the cyclic sum as an integral over the simplex
  set Ψ : (Fin (k - 1) → ℝ) → ℂ := fun s ↦ ∑ i : Fin k → Fin N,
    iteratedDeriv (k - 1) (fun y : ℝ ↦ heatGk z k y) (∑ j, simplexPoint (k := k) s j * lam (i j)) *
      ∏ j, W (i j) (i (finRotate k j))
  have hcont : Continuous (iteratedDeriv (k - 1) fun y : ℝ ↦ heatGk z k y) := by
    rw [show (iteratedDeriv (k - 1) fun y : ℝ ↦ heatGk z k y) = _ from
      funext (iteratedDeriv_heatGk z k (k - 1))]
    fun_prop
  have hint : genCycle z k lam W = ∫ s in simplexChart (k - 1), Ψ s := by
    simp only [genCycle, divDiff, simplexIntegral, Ψ]
    rw [integral_finsetSum _ fun i _ ↦ (Continuous.continuousOn (by
      have := continuous_simplexPoint' (k := k)
      fun_prop)).integrableOn_compact (isCompact_simplexChart _)]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_mul_const _ _).symm
  rw [hint]
  have hbd : ∀ s ∈ simplexChart (k - 1), ‖Ψ s‖ ≤
      (∑ i ∈ Finset.range (k - 1 + 1), a i * ((k : ℝ) ^ (k - i) * Q)) *
        ((1 + ‖z‖) ^ k * m ^ k * E) := by
    intro s hs
    have h1 : Ψ s = ∑ l ∈ Finset.range (k - 1 + 1),
        ((((k - 1).choose l : ℂ) * (k.descFactorial l : ℂ)) * (-z) ^ (k - 1 - l + 1)) *
          ∑ i : Fin k → Fin N, (((∑ j, simplexPoint (k := k) s j * lam (i j) : ℝ) : ℂ) ^ (k - l) *
            Complex.exp (-(z * (∑ j, simplexPoint (k := k) s j * lam (i j) : ℝ)))) *
              ∏ j, W (i j) (i (finRotate k j)) := by
      simp only [Ψ, iteratedDeriv_heatGk, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
    have hl' : l ≤ k - 1 := by simpa [Nat.lt_succ_iff] using Finset.mem_range.1 hl
    have h2 := norm_sum_cycle_pow_mul_exp_le hk (Nat.sub_le k l) hz hlam hW
      (simplexPoint_nonneg_of_mem hs) (sum_simplexPoint_eq_one hk s)
    have h3 : ‖(((k - 1).choose l : ℂ) * (k.descFactorial l : ℂ)) * (-z) ^ (k - 1 - l + 1)‖ ≤
        a l * (1 + ‖z‖) ^ k := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow, norm_neg]
      refine mul_le_mul_of_nonneg_left ?_ (ha l)
      calc ‖z‖ ^ (k - 1 - l + 1) ≤ (1 + ‖z‖) ^ (k - 1 - l + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
        _ ≤ (1 + ‖z‖) ^ k := pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega)
    rw [norm_mul]
    refine (mul_le_mul h3 h2 (norm_nonneg _) (by have := ha l; positivity)).trans_eq ?_
    ring
  refine (norm_integral_le_of_norm_le_const ((ae_restrict_mem
    (measurableSet_simplexChart _)).mono hbd)).trans_eq ?_
  ring

end HearSurface
