module

public import Solution.HearSurface.Kernels.ExpRep
public import Solution.HearSurface.Kernels.Galerkin

/-!
# The traces of the Galerkin approximation

For `ρ_t = 1 + t v > 0` the sums `galF F N t = ∑_{i < N} F(λ_i^N(t))` over the eigenvalues of the
Galerkin approximation of `h² Δ_{ρ_t g}` approximate the trace of `F(h² Δ_{ρ_t g})`.

* `hasDerivAt_iteratedDeriv_galF`: these sums are smooth where `1 + t v > 0`.
* `exists_norm_iteratedDeriv_galF_le`: bounds of the derivatives that are uniform in `N`.
* `iteratedDeriv_galF_zero`: the derivatives at `0` are the partial cyclic sums of Lemma 26.
* `tendsto_galF`: the limit `N → ∞`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set Matrix
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace Matrix.Norms.L2Operator

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### The derivatives as functions of `z` -/

section Gen

variable {N : ℕ}

theorem continuous_divDiff_heatGk {k : ℕ} (x : Fin k → ℝ) :
    Continuous fun z ↦ divDiff (fun y : ℝ ↦ heatGk z k y) x := by
  simp only [divDiff, simplexIntegral, iteratedDeriv_heatGk]
  refine continuous_parametric_integral_of_continuous ?_ (isCompact_simplexChart _)
  have := continuous_simplexPoint' (k := k)
  simp only [Function.uncurry_def]
  fun_prop

/-- The divided differences of `λ^k (e^{-zλ})'` at fixed nonnegative nodes grow at most like
`(1 + |z|)^k`. -/
theorem exists_norm_divDiff_heatGk_le {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∃ B : ℝ, ∀ z : ℂ, 1 / 2 ≤ z.re → ‖divDiff (fun y : ℝ ↦ heatGk z k y) x‖ ≤
      B * (1 + ‖z‖) ^ k := by
  have := isFiniteMeasure_restrict_simplexChart (k - 1)
  set Y : ℝ := ∑ j, x j
  refine ⟨(∑ i ∈ Finset.range (k - 1 + 1), ((k - 1).choose i : ℝ) * (k.descFactorial i : ℝ) *
    Y ^ (k - i)) * (volume.restrict (simplexChart (k - 1))).real univ, fun z hz ↦ ?_⟩
  have hbd : ∀ s ∈ simplexChart (k - 1),
      ‖iteratedDeriv (k - 1) (fun y : ℝ ↦ heatGk z k y) (∑ j, simplexPoint (k := k) s j * x j)‖ ≤
      (∑ i ∈ Finset.range (k - 1 + 1), ((k - 1).choose i : ℝ) * (k.descFactorial i : ℝ) *
        Y ^ (k - i)) * (1 + ‖z‖) ^ k := by
    intro s hs
    have hs0 := simplexPoint_nonneg_of_mem hs
    set y := ∑ j, simplexPoint (k := k) s j * x j
    have hy0 : 0 ≤ y := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs0 j) (hx j)
    have hY0 : 0 ≤ Y := Finset.sum_nonneg fun j _ ↦ hx j
    have hyY : y ≤ Y := Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (hx j)
      ((Finset.single_le_sum (fun i _ ↦ hs0 i) (Finset.mem_univ j)).trans_eq
        (sum_simplexPoint_eq_one hk s))
    rw [iteratedDeriv_heatGk, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have h1 : ‖Complex.exp (-(z * y))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      nlinarith [mul_nonneg (by linarith : 0 ≤ z.re) hy0]
    have h2 : ‖z‖ ^ (k - 1 - i + 1) ≤ (1 + ‖z‖) ^ k :=
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega))
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hy0]
    calc _ ≤ ((k - 1).choose i : ℝ) * (k.descFactorial i : ℝ) * (1 + ‖z‖) ^ k * (Y ^ (k - i) * 1) := by
          gcongr
      _ = _ := by ring
  rw [divDiff, simplexIntegral]
  refine (norm_integral_le_of_norm_le_const ((ae_restrict_mem
    (measurableSet_simplexChart _)).mono hbd)).trans_eq ?_
  ring

theorem continuous_genDeriv (k : ℕ) (lam : Fin N → ℝ) (W : Matrix (Fin N) (Fin N) ℂ) :
    Continuous fun z ↦ genDeriv z k lam W := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [genDeriv, ite_true]; fun_prop
  · simp only [genDeriv, ite_eq_right (Nat.pos_iff_ne_zero.1 hk), genCycle]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ Continuous.mul ?_ continuous_const)
    exact continuous_divDiff_heatGk _

/-- The bound of the derivatives of order `k ≥ 0`, uniform in the dimension. -/
theorem exists_norm_genDeriv_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (z : ℂ), 1 / 2 ≤ z.re → ∀ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i) →
      ∀ (W : Matrix (Fin N) (Fin N) ℂ) (m : ℝ), ‖W‖ ≤ m →
        ‖genDeriv z k lam W‖ ≤
          C * (1 + ‖z‖) ^ k * m ^ k * ∑ a, Real.exp (-(lam a / (4 * (k + 1)))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_le_one, fun N z hz lam hlam W m _ ↦ ?_⟩
    simp only [genDeriv, ite_true, pow_zero, one_mul, Nat.cast_zero, zero_add, mul_one]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hz (hlam a)
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    linarith [hlam a]
  · obtain ⟨C, hC0, hC⟩ := exists_norm_genCycle_le hk
    refine ⟨(k - 1).factorial * C, by positivity, fun N z hz lam hlam W m hW ↦ ?_⟩
    have hm : 0 ≤ m := (norm_nonneg _).trans hW
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [genDeriv, ite_eq_right (Nat.pos_iff_ne_zero.1 hk), norm_mul, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, Complex.norm_natCast]
    have h1 : ∑ a, Real.exp (-(lam a / (4 * k))) ≤ ∑ a, Real.exp (-(lam a / (4 * (k + 1)))) := by
      refine Finset.sum_le_sum fun a _ ↦ Real.exp_le_exp.2 (neg_le_neg ?_)
      exact div_le_div_of_nonneg_left (hlam a) (by positivity) (by linarith)
    calc _ ≤ ((k - 1).factorial : ℝ) *
          (C * (1 + ‖z‖) ^ k * m ^ k * ∑ a, Real.exp (-(lam a / (4 * k)))) :=
        mul_le_mul_of_nonneg_left (hC N z hz lam hlam W m hW) (by positivity)
      _ ≤ ((k - 1).factorial : ℝ) *
          (C * (1 + ‖z‖) ^ k * m ^ k * ∑ a, Real.exp (-(lam a / (4 * (k + 1))))) := by gcongr
      _ = _ := by ring

end Gen

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### The set of parameters -/

/-- The parameters `t` with `1 + t v > 0`. -/
def posSet (v : X → ℝ) : Set ℝ := {t | ∀ x, 0 < 1 + t * v x}

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsClosedSurface X] in
theorem zero_mem_posSet (v : X → ℝ) : (0 : ℝ) ∈ posSet v := fun x ↦ by simp

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsClosedSurface X] in
theorem exists_abs_le_of_continuous [CompactSpace X] {v : X → ℝ} (hv : Continuous v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |v x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image hv).isBounded.exists_norm_le
  exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM _ ⟨x, trivial, rfl⟩).trans (le_max_left _ _)⟩

/-- Local bounds of `1 + t v` on the set where it is positive. -/
theorem exists_bounds_of_mem_posSet {v : X → ℝ} (hv : Continuous v) {t₀ : ℝ}
    (ht₀ : t₀ ∈ posSet v) : ∃ r > 0, ∃ c > 0, ∃ C > 0, ∀ t ∈ Metric.ball t₀ r, ∀ x,
      c ≤ 1 + t * v x ∧ 1 + t * v x ≤ C := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous hv
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMinOn (f := fun x ↦ 1 + t₀ * v x)
    ⟨x₀, mem_univ _⟩ (by fun_prop)
  set c₀ := 1 + t₀ * v x₁
  have hc₀ : 0 < c₀ := ht₀ x₁
  have hle : ∀ x, c₀ ≤ 1 + t₀ * v x := fun x ↦ hx₁ (mem_univ x)
  refine ⟨c₀ / (2 * (M + 1)), by positivity, c₀ / 2, by positivity,
    1 + |t₀| * M + c₀ / 2, by positivity, fun t ht x ↦ ?_⟩
  have h1 : |(t - t₀) * v x| ≤ c₀ / 2 := by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    rw [abs_mul]
    calc |t - t₀| * |v x| ≤ c₀ / (2 * (M + 1)) * (M + 1) :=
          mul_le_mul ht.le ((hM x).trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = c₀ / 2 := by field_simp
  have h2 := abs_le.1 h1
  have h3 : t₀ * v x ≤ |t₀| * M := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _))
  have h4 : 1 + t * v x = 1 + t₀ * v x + (t - t₀) * v x := by ring
  rw [h4]
  constructor <;> linarith [hle x, h2.1, h2.2]

theorem isOpen_posSet {v : X → ℝ} (hv : Continuous v) : IsOpen (posSet v) := by
  refine Metric.isOpen_iff.2 fun t ht ↦ ?_
  obtain ⟨r, hr, c, hc, C, -, h⟩ := exists_bounds_of_mem_posSet hv ht
  exact ⟨r, hr, fun s hs x ↦ hc.trans_le (h s hs x).1⟩

/-! ### The Galerkin approximation -/

/-- The matrix `diag(h² λ_a)`, `a < N`. -/
def stiffMat (g : Metric X) (h : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  diagonal fun a : Fin N ↦ h ^ 2 * eigenvalue g a

theorem exists_gal (g : Metric X) (h : ℝ) {ρ : X → ℝ} (hρ : Continuous ρ) {c : ℝ} (hc : 0 < c)
    (hle : ∀ x, c ≤ ρ x) (N : ℕ) :
    ∃ p : (Fin N → ℝ) × Matrix (Fin N) (Fin N) ℝ,
      IsRealGenDiag (stiffMat g h N) (massMat g ρ N) p.1 p.2 := by
  obtain ⟨lam, T, hT⟩ := exists_isRealGenDiag (A := stiffMat g h N) (B := massMat g ρ N)
    (isHermitian_diagonal _) (isHermitian_massMat g ρ N) fun x hx ↦ by
      refine lt_of_lt_of_le (mul_pos hc ?_) (le_quad_massMat g hρ hle N x)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ _, by
        have : x j ≠ 0 := hj
        positivity⟩
  exact ⟨(lam, T), hT⟩

open Classical in
/-- The generalized eigenvalues and eigenvectors of the Galerkin approximation for
`(1 + t v) g`. -/
def gal (g : Metric X) (h : ℝ) (v : X → ℝ) (N : ℕ) (t : ℝ) :
    (Fin N → ℝ) × Matrix (Fin N) (Fin N) ℝ :=
  if H : ∃ p : (Fin N → ℝ) × Matrix (Fin N) (Fin N) ℝ,
    IsRealGenDiag (stiffMat g h N) (massMat g (fun x ↦ 1 + t * v x) N) p.1 p.2 then H.choose else 0

theorem gal_spec (g : Metric X) (h : ℝ) {v : X → ℝ} (hv : Continuous v) (N : ℕ) {t : ℝ}
    (ht : t ∈ posSet v) : IsRealGenDiag (stiffMat g h N) (massMat g (fun x ↦ 1 + t * v x) N)
      (gal g h v N t).1 (gal g h v N t).2 := by
  obtain ⟨r, hr, c, hc, C, -, hb⟩ := exists_bounds_of_mem_posSet hv ht
  have H := exists_gal g h (ρ := fun x ↦ 1 + t * v x) (by fun_prop) hc
    (fun x ↦ (hb t (Metric.mem_ball_self hr) x).1) N
  rw [gal, dite_eq_left H]
  exact H.choose_spec

/-- The complex matrix of `v`. -/
def massC (g : Metric X) (v : X → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (massMat g v N).map Complex.ofReal

/-- The derivative of order `k` of `∑_i e^{-z λ_i^N(t)}`. -/
def galGen (g : Metric X) (h : ℝ) (v : X → ℝ) (N : ℕ) (z : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  genDeriv z k (gal g h v N t).1
    (((gal g h v N t).2.map Complex.ofReal)ᴴ * massC g v N * (gal g h v N t).2.map Complex.ofReal)

theorem isGenDiag_gal (g : Metric X) (h : ℝ) {v : X → ℝ} (hv : Continuous v) (N : ℕ) {t : ℝ}
    (ht : t ∈ posSet v) : IsGenDiag ((stiffMat g h N).map Complex.ofReal)
      (1 + (t : ℂ) • massC g v N) (gal g h v N t).1 ((gal g h v N t).2.map Complex.ofReal) := by
  have h1 := (gal_spec g h hv N ht).isGenDiag
  rw [massMat_one_add g hv] at h1
  convert h1 using 1
  ext i j
  simp only [massC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
    smul_eq_mul]
  push_cast
  split_ifs <;> simp

theorem quad_stiffMat_nonneg (g : Metric X) (h : ℝ) (N : ℕ) (x : Fin N → ℝ) :
    0 ≤ quad (stiffMat g h N) x := by
  rw [stiffMat, quad_diagonal]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (eigenvalue_nonneg g _)) (sq_nonneg _)

theorem gal_nonneg (g : Metric X) (h : ℝ) {v : X → ℝ} (hv : Continuous v) (N : ℕ) {t : ℝ}
    (ht : t ∈ posSet v) (i : Fin N) : 0 ≤ (gal g h v N t).1 i :=
  (gal_spec g h hv N ht).nonneg (quad_stiffMat_nonneg g h N) i

theorem hasDerivAt_galGen (g : Metric X) (h : ℝ) {v : X → ℝ} (hv : Continuous v) (N : ℕ) (z : ℂ)
    (k : ℕ) {t : ℝ} (ht : t ∈ posSet v) :
    HasDerivAt (galGen g h v N z k) (galGen g h v N z (k + 1) t) t := by
  obtain ⟨r, hr, c, hc, C, -, hb⟩ := exists_bounds_of_mem_posSet hv ht
  have hsub : Metric.ball t r ⊆ posSet v := fun s hs x ↦ hc.trans_le (hb s hs x).1
  set a : ℝ := ∑ i : Fin N, h ^ 2 * eigenvalue g i
  have hpos : ∀ i : ℕ, 0 ≤ h ^ 2 * eigenvalue g i := fun i ↦
    mul_nonneg (sq_nonneg _) (eigenvalue_nonneg g i)
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ hpos i
  have hA : ∀ x : Fin N → ℝ, quad (stiffMat g h N) x ≤ a * ∑ i, x i ^ 2 := by
    intro x
    rw [stiffMat, quad_diagonal, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i : Fin N ↦ h ^ 2 * eigenvalue g i) (fun j _ ↦ hpos j)
        (Finset.mem_univ i)) (sq_nonneg _)
  refine hasDerivAt_genDeriv (A := (stiffMat g h N).map Complex.ofReal) (V := massC g v N)
    (I := Metric.ball t r) (R := a / c + 1) Metric.isOpen_ball (by positivity)
    (lam := fun t ↦ (gal g h v N t).1) (T := fun t ↦ (gal g h v N t).2.map Complex.ofReal)
    (fun s hs ↦ isGenDiag_gal g h hv N (hsub hs)) (fun s hs i ↦ ?_) z k (Metric.mem_ball_self hr)
  rw [abs_of_nonneg (gal_nonneg g h hv N (hsub hs) i)]
  have := (gal_spec g h hv N (hsub hs)).le_div hc ha
    (le_quad_massMat g (by fun_prop) (fun x ↦ (hb s hs x).1) N) hA i
  linarith

theorem norm_mulOp_ofReal_le (g : Metric X) {v : X → ℝ} (hv : Continuous v) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ x, |v x| ≤ m) : ‖mulOp g fun x ↦ (v x : ℂ)‖ ≤ m := by
  refine ContinuousLinearMap.opNorm_le_bound _ hm0 fun u ↦ ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [mulOp_ae_eq g (v := fun x ↦ (v x : ℂ))
    (memLp_top_of_continuous g (Complex.continuous_ofReal.comp hv)) u] with x hx
  rw [hx, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)

theorem norm_massC_le (g : Metric X) {v : X → ℝ} (hv : Continuous v) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ x, |v x| ≤ m) (N : ℕ) : ‖massC g v N‖ ≤ m := by
  rw [massC, map_massMat g hv]
  exact (norm_compress_le (orthonormal_eigenvectorC_fin g N) _).trans
    (norm_mulOp_ofReal_le g hv hm0 hm)

/-- The heat sum `∑_a e^{-q h² λ_a}`. -/
def heatSum (g : Metric X) (h q : ℝ) : ℝ := ∑' a, Real.exp (-(q * (h ^ 2 * eigenvalue g a)))

theorem summable_heatSum (g : Metric X) {h q : ℝ} (hh : 0 < h) (hq : 0 < q) :
    Summable fun a ↦ Real.exp (-(q * (h ^ 2 * eigenvalue g a))) := by
  obtain ⟨c, hc, hle⟩ := exists_le_eigenvalue g
  have hqh : 0 < q * h ^ 2 := by positivity
  have h1 : Summable fun a : ℕ ↦ Real.exp (q * h ^ 2) * Real.exp (a * (-(q * h ^ 2 * c))) :=
    (Real.summable_exp_nat_mul_iff.2 (by have := mul_pos hqh hc; linarith)).mul_left _
  refine h1.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun a ↦ ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 := mul_le_mul_of_nonneg_left (hle a) hqh.le
  have h3 := mul_pos hqh hc
  nlinarith

theorem heatSum_nonneg (g : Metric X) (h q : ℝ) : 0 ≤ heatSum g h q :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- **The bound of the derivatives, uniform in `N`.** -/
theorem exists_norm_galGen_le (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : Metric X) (h : ℝ), 0 < h → ∀ v : X → ℝ, Continuous v →
      ∀ m c C t : ℝ, 0 ≤ m → 0 < c → 0 < C → (∀ x, |v x| ≤ m) →
      (∀ x, c ≤ 1 + t * v x ∧ 1 + t * v x ≤ C) → ∀ (N : ℕ) (z : ℂ), 1 / 2 ≤ z.re →
      ‖galGen g h v N z k t‖ ≤
        K * (1 + ‖z‖) ^ k * (m / c) ^ k * heatSum g h (1 / (4 * (k + 1) * C)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_genDeriv_le k
  refine ⟨K, hK0, fun g h hh v hv m c C t hm0 hc hC hm hb N z hz ↦ ?_⟩
  have ht : t ∈ posSet v := fun x ↦ hc.trans_le (hb x).1
  have hT := gal_spec g h hv N ht
  have hW := (hT.norm_conj_le hc (le_quad_massMat g (by fun_prop) (fun x ↦ (hb x).1) N)
    (massC g v N)).trans (div_le_div_of_nonneg_right (norm_massC_le g hv hm0 hm N) hc.le)
  refine (hK N z hz _ (gal_nonneg g h hv N ht) _ _ hW).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∀ a : Fin N, h ^ 2 * eigenvalue g a ≤ C * (gal g h v N t).1 a := fun a ↦
    IsRealGenDiag.diag_le (μ := fun a : Fin N ↦ h ^ 2 * eigenvalue g a)
      (fun a b hab ↦ mul_le_mul_of_nonneg_left (monotone_eigenvalue g hab) (sq_nonneg _))
      (fun a ↦ mul_nonneg (sq_nonneg _) (eigenvalue_nonneg g _)) hT
      (quad_massMat_le g (by fun_prop) (fun x ↦ (hb x).2) N) a
  have hk : (0 : ℝ) < 4 * (k + 1) := by positivity
  calc ∑ a, Real.exp (-((gal g h v N t).1 a / (4 * (k + 1))))
      ≤ ∑ a : Fin N, Real.exp (-(1 / (4 * (k + 1) * C) * (h ^ 2 * eigenvalue g a))) := by
        refine Finset.sum_le_sum fun a _ ↦ Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hk]
        nlinarith [h1 a]
    _ = ∑ a ∈ Finset.range N, Real.exp (-(1 / (4 * (k + 1) * C) * (h ^ 2 * eigenvalue g a))) :=
        (Finset.sum_range fun a : ℕ ↦
          Real.exp (-(1 / (4 * (k + 1) * C) * (h ^ 2 * eigenvalue g a)))).symm
    _ ≤ heatSum g h (1 / (4 * (k + 1) * C)) :=
        (summable_heatSum g hh (by positivity)).sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le

/-- **Heat sums are at most `C h^{-2}`**, uniformly in metrics with the bounds (16) of
order `0`. -/
theorem HasBounds16.exists_heatSum_le {σ : ℝ} {n : ℕ∞} {ι : Type*} {β : ι → Metric X}
    {h : ι → ℝ} (hβ : HasBounds16 σ n β h) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, h i ^ 2 * heatSum (β i) (h i) q ≤ C := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, le_rfl, fun i ↦ isEmptyElim i⟩
  obtain ⟨K, hK, hcomp⟩ := hβ.exists_inner_le
  obtain ⟨c, hc, hle⟩ := exists_le_eigenvalue (β i₀)
  -- the constant of the comparison of the metrics
  set b : ℝ := √K + 1
  have hb1 : 1 ≤ b := by simp only [b]; linarith [Real.sqrt_nonneg K]
  have hKb : K ≤ b ^ 2 := by
    have := Real.sq_sqrt hK.le
    simp only [b]; nlinarith [Real.sqrt_nonneg K]
  have hin : ∀ i i' (x : X) (v : TangentSpace (𝓡 2) x),
      (β i).inner x v v ≤ b ^ 2 * (β i').inner x v v := fun i i' x v ↦ by
    refine (hcomp i i' x v).trans (mul_le_mul_of_nonneg_right hKb ?_)
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact ((β i').pos x v hv).le
  set p : ℝ := q * c / b ^ 6
  have hb6 : 0 < b ^ 6 := by positivity
  have hp : 0 < p := by positivity
  refine ⟨Real.exp (q / b ^ 6) / p, by positivity, fun i ↦ ?_⟩
  obtain ⟨hh, hh1⟩ := hβ.1 i
  have hh2 : 0 < h i ^ 2 := by positivity
  have hh21 : h i ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
  set r : ℝ := Real.exp (-(p * h i ^ 2)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; have := mul_pos hp hh2; linarith
  have hterm : ∀ a : ℕ, Real.exp (-(q * (h i ^ 2 * eigenvalue (β i) a))) ≤
      Real.exp (q / b ^ 6) * r * r ^ a := by
    intro a
    have h1 := eigenvalue_le_of_inner_le hb1 (hin i₀ i) (hin i i₀) a
    have h2 : (c * (a + 1) - 1) / b ^ 6 ≤ eigenvalue (β i) a := by
      rw [div_le_iff₀' hb6]; exact (hle a).trans h1
    have h3 : q * h i ^ 2 * ((c * (a + 1) - 1) / b ^ 6) ≤ q * h i ^ 2 * eigenvalue (β i) a :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [hr, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : q * h i ^ 2 * ((c * (a + 1) - 1) / b ^ 6) =
        p * h i ^ 2 * (a + 1) - q / b ^ 6 * h i ^ 2 := by simp only [p]; field_simp
    have h5 : q / b ^ 6 * h i ^ 2 ≤ q / b ^ 6 := mul_le_of_le_one_right (by positivity) hh21
    linarith
  have hgeo := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (Real.exp (q / b ^ 6) * r)
  have hsum : heatSum (β i) (h i) q ≤ Real.exp (q / b ^ 6) * r * (1 - r)⁻¹ :=
    ((summable_heatSum (β i) hh hq).tsum_le_tsum hterm hgeo.summable).trans_eq hgeo.tsum_eq
  have hx : 0 < p * h i ^ 2 := by positivity
  have h6 : r * (1 - r)⁻¹ ≤ (p * h i ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith), ← div_eq_inv_mul, le_div_iff₀ hx]
    have h7 := Real.add_one_le_exp (p * h i ^ 2)
    have h8 : r * Real.exp (p * h i ^ 2) = 1 := by rw [hr, ← Real.exp_add]; simp
    nlinarith
  calc h i ^ 2 * heatSum (β i) (h i) q
      ≤ h i ^ 2 * (Real.exp (q / b ^ 6) * (p * h i ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans ?_) hh2.le
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
    _ = _ := by field_simp

/-! ### The sums for a test -/

/-- The approximate trace `∑_{i < N} F(λ_i^N(t))`. -/
def galF (g : Metric X) (h : ℝ) (v : X → ℝ) (F : ℝ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ i, F ((gal g h v N t).1 i)

section Rep

variable {F : ℝ → ℂ} {n : ℕ}

theorem aestronglyMeasurable_galGen (E : ExpRep F n) (g : Metric X) (h : ℝ) (v : X → ℝ) (N k : ℕ)
    (t : ℝ) : AEStronglyMeasurable (fun a ↦ E.w a * galGen g h v N (E.z a) k t) E.μ :=
  E.aesm_w.mul ((continuous_genDeriv k _ _).comp E.continuous_z).aestronglyMeasurable

/-- The bound of the integrand of the derivative of order `k`. -/
theorem norm_weight_mul_galGen_le (E : ExpRep F n) {g : Metric X} {h : ℝ} {v : X → ℝ} {N k : ℕ}
    {t B : ℝ} (hB : ∀ z : ℂ, 1 / 2 ≤ z.re → ‖galGen g h v N z k t‖ ≤ B * (1 + ‖z‖) ^ k) (a : ℝ) :
    ‖E.w a * galGen g h v N (E.z a) k t‖ ≤ B * ((1 + ‖E.z a‖) ^ k * ‖E.w a‖) := by
  rw [norm_mul]
  calc _ ≤ ‖E.w a‖ * (B * (1 + ‖E.z a‖) ^ k) :=
        mul_le_mul_of_nonneg_left (hB _ (E.half_le_re a)) (norm_nonneg _)
    _ = _ := by ring

/-- Local bounds of the derivatives. -/
theorem exists_local_bound_galGen (g : Metric X) {h : ℝ} (hh : 0 < h) {v : X → ℝ}
    (hv : Continuous v) (k : ℕ) {t₀ : ℝ} (ht₀ : t₀ ∈ posSet v) :
    ∃ r > 0, Metric.ball t₀ r ⊆ posSet v ∧ ∃ B, ∀ t ∈ Metric.ball t₀ r, ∀ N, ∀ z : ℂ,
      1 / 2 ≤ z.re → ‖galGen g h v N z k t‖ ≤ B * (1 + ‖z‖) ^ k := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_galGen_le (X := X) k
  obtain ⟨m, hm0, hm⟩ := exists_abs_le_of_continuous hv
  obtain ⟨r, hr, c, hc, C, hC, hb⟩ := exists_bounds_of_mem_posSet hv ht₀
  refine ⟨r, hr, fun s hs x ↦ hc.trans_le (hb s hs x).1,
    K * (m / c) ^ k * heatSum g h (1 / (4 * (k + 1) * C)), fun t ht N z hz ↦ ?_⟩
  refine (hK g h hh v hv m c C t hm0 hc hC hm (hb t ht) N z hz).trans_eq ?_
  ring

theorem galF_eq_integral (E : ExpRep F n) (g : Metric X) {h : ℝ} {v : X → ℝ}
    (hv : Continuous v) (N : ℕ) {t : ℝ} (ht : t ∈ posSet v) :
    galF g h v F N t = ∫ a, E.w a * galGen g h v N (E.z a) 0 t ∂E.μ := by
  simp only [galGen, genDeriv, ite_true, Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ E.rep _ (gal_nonneg g h hv N ht i)
  · intro i _
    have hz := E.continuous_z
    refine (E.integrable_of_le (Nat.zero_le n)).mono'
      (E.aesm_w.mul (by fun_prop : Continuous fun a ↦
        Complex.exp (-(E.z a * ((gal g h v N t).1 i : ℂ)))).aestronglyMeasurable)
      (Eventually.of_forall fun a ↦ ?_)
    rw [norm_mul, pow_zero, one_mul, Complex.norm_exp]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have h1 := gal_nonneg g h hv N ht i
    have h2 := E.half_le_re a
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    nlinarith [mul_nonneg (by linarith : 0 ≤ (E.z a).re) h1]

theorem hasDerivAt_integral_galGen (E : ExpRep F n) (g : Metric X) {h : ℝ} (hh : 0 < h)
    {v : X → ℝ} (hv : Continuous v) (N : ℕ) {k : ℕ} (hk : k + 1 ≤ n) {t : ℝ} (ht : t ∈ posSet v) :
    HasDerivAt (fun t ↦ ∫ a, E.w a * galGen g h v N (E.z a) k t ∂E.μ)
      (∫ a, E.w a * galGen g h v N (E.z a) (k + 1) t ∂E.μ) t := by
  obtain ⟨r, hr, hsub, B, hB⟩ := exists_local_bound_galGen g hh hv (k + 1) ht
  obtain ⟨r', hr', -, B', hB'⟩ := exists_local_bound_galGen g hh hv k ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := E.μ)
    (F := fun (t : ℝ) a ↦ E.w a * galGen g h v N (E.z a) k t)
    (F' := fun (t : ℝ) a ↦ E.w a * galGen g h v N (E.z a) (k + 1) t)
    (bound := fun a ↦ B * ((1 + ‖E.z a‖) ^ (k + 1) * ‖E.w a‖))
    (Metric.ball_mem_nhds t hr)
    (Eventually.of_forall fun s ↦ aestronglyMeasurable_galGen E g h v N k s)
    (((E.integrable_of_le (by omega : k ≤ n)).const_mul B').mono'
      (aestronglyMeasurable_galGen E g h v N k t) (Eventually.of_forall fun a ↦
        norm_weight_mul_galGen_le E (hB' t (Metric.mem_ball_self hr') N) a))
    (aestronglyMeasurable_galGen E g h v N (k + 1) t)
    (Eventually.of_forall fun a s hs ↦ norm_weight_mul_galGen_le E (hB s hs N) a)
    ((E.integrable_of_le hk).const_mul B)
    (Eventually.of_forall fun a s hs ↦
      (hasDerivAt_galGen g h hv N (E.z a) k (hsub hs)).const_mul (E.w a))).2

theorem iteratedDeriv_galF (E : ExpRep F n) (g : Metric X) {h : ℝ} (hh : 0 < h)
    {v : X → ℝ} (hv : Continuous v) (N : ℕ) {k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : t ∈ posSet v) :
    iteratedDeriv k (galF g h v F N) t = ∫ a, E.w a * galGen g h v N (E.z a) k t ∂E.μ := by
  induction k generalizing t with
  | zero => rw [iteratedDeriv_zero]; exact galF_eq_integral E g hv N ht
  | succ k ih =>
    rw [iteratedDeriv_succ]
    refine HasDerivAt.deriv ((hasDerivAt_integral_galGen E g hh hv N hk ht).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_posSet hv).mem_nhds ht] with s hs using ih (by omega) hs

end Rep

/-- **The sums are smooth**: all derivatives exist where `1 + t v > 0`. -/
theorem hasDerivAt_iteratedDeriv_galF {F : ℝ → ℂ} (hF : IsTraceTest F) (g : Metric X) {h : ℝ}
    (hh : 0 < h) {v : X → ℝ} (hv : Continuous v) (N k : ℕ) {t : ℝ} (ht : t ∈ posSet v) :
    HasDerivAt (iteratedDeriv k (galF g h v F N)) (iteratedDeriv (k + 1) (galF g h v F N) t) t := by
  obtain ⟨E⟩ := hF.nonempty_expRep (k + 1)
  rw [iteratedDeriv_galF E g hh hv N le_rfl ht]
  refine (hasDerivAt_integral_galGen E g hh hv N le_rfl ht).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_posSet hv).mem_nhds ht] with s hs
    using iteratedDeriv_galF E g hh hv N (by omega) hs

/-- **Bounds of the derivatives, uniform in `N`**, with a constant that depends on `k` only. -/
theorem exists_norm_iteratedDeriv_galF_le (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : ℝ → ℂ) (E : ExpRep F k) (g : Metric X) (h : ℝ), 0 < h →
      ∀ v : X → ℝ, Continuous v →
      ∀ m c C t : ℝ, 0 ≤ m → 0 < c → 0 < C → (∀ x, |v x| ≤ m) →
      (∀ x, c ≤ 1 + t * v x ∧ 1 + t * v x ≤ C) → ∀ N : ℕ,
      ‖iteratedDeriv k (galF g h v F N) t‖ ≤
        K * E.moment * (m / c) ^ k * heatSum g h (1 / (4 * (k + 1) * C)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_galGen_le (X := X) k
  refine ⟨K, hK0, fun F E g h hh v hv m c C t hm0 hc hC hm hb N ↦ ?_⟩
  have ht : t ∈ posSet v := fun x ↦ hc.trans_le (hb x).1
  rw [iteratedDeriv_galF E g hh hv N le_rfl ht]
  set B := K * (m / c) ^ k * heatSum g h (1 / (4 * (k + 1) * C))
  refine (norm_integral_le_of_norm_le (E.integrable.const_mul B)
    (Eventually.of_forall fun a ↦ norm_weight_mul_galGen_le E (fun z hz ↦ ?_) a)).trans_eq ?_
  · exact (hK g h hh v hv m c C t hm0 hc hC hm hb N z hz).trans_eq (by ring)
  · rw [integral_const_mul, ← ExpRep.moment]; ring

/-- Local bounds of the derivatives, uniform in `N`. -/
theorem exists_local_bound_iteratedDeriv_galF {F : ℝ → ℂ} (hF : IsTraceTest F) (g : Metric X)
    {h : ℝ} (hh : 0 < h) {v : X → ℝ} (hv : Continuous v) (k : ℕ) {t₀ : ℝ} (ht₀ : t₀ ∈ posSet v) :
    ∃ r > 0, Metric.ball t₀ r ⊆ posSet v ∧ ∃ B, ∀ t ∈ Metric.ball t₀ r, ∀ N,
      ‖iteratedDeriv k (galF g h v F N) t‖ ≤ B := by
  obtain ⟨E⟩ := hF.nonempty_expRep k
  obtain ⟨K, hK0, hK⟩ := exists_norm_iteratedDeriv_galF_le (X := X) k
  obtain ⟨m, hm0, hm⟩ := exists_abs_le_of_continuous hv
  obtain ⟨r, hr, c, hc, C, hC, hb⟩ := exists_bounds_of_mem_posSet hv ht₀
  exact ⟨r, hr, fun s hs x ↦ hc.trans_le (hb s hs x).1, _, fun t ht N ↦
    hK F E g h hh v hv m c C t hm0 hc hC hm (hb t ht) N⟩

/-- **The derivatives at `0`** are the partial cyclic sums of Lemma 26. -/
theorem iteratedDeriv_galF_zero {F : ℝ → ℂ} (hF : IsTraceTest F) (g : Metric X) {h : ℝ}
    (hh : 0 < h) {v : X → ℝ} (hv : Continuous v) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (galF g h v F N) 0 = (-1) ^ k * ((k - 1).factorial : ℂ) *
      cyclicPartial g h (Gk F k) (fun _ : Fin k ↦ mulOp g fun x ↦ (v x : ℂ)) N := by
  obtain ⟨E⟩ := hF.nonempty_expRep k
  rw [iteratedDeriv_galF E g hh hv N le_rfl (zero_mem_posSet v)]
  set μ : Fin N → ℝ := fun a ↦ h ^ 2 * eigenvalue g a
  have hμ0 : ∀ a, 0 ≤ μ a := fun a ↦ mul_nonneg (sq_nonneg _) (eigenvalue_nonneg g _)
  -- the eigenbasis of `g` diagonalizes the matrices at `t = 0`
  have h1 : IsGenDiag ((stiffMat g h N).map Complex.ofReal)
      (1 + ((0 : ℝ) : ℂ) • massC g v N) μ 1 := by
    constructor
    · simp
    · rw [stiffMat, diagonal_map Complex.ofReal_zero]; simp [μ]
  have h2 := isGenDiag_gal g h hv N (zero_mem_posSet v)
  have hgen : ∀ z : ℂ, galGen g h v N z k 0 =
      (-1) ^ k * ((k - 1).factorial : ℂ) * genCycle z k μ (massC g v N) := by
    intro z
    obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 < R ∧ (∀ i, |μ i| < R) ∧ ∀ i, |(gal g h v N 0).1 i| < R := by
      refine ⟨1 + ∑ i, |μ i| + ∑ i, |(gal g h v N 0).1 i|, by positivity, fun i ↦ ?_, fun i ↦ ?_⟩
      · have := Finset.single_le_sum (f := fun i ↦ |μ i|) (fun j _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
        have h3 : 0 ≤ ∑ i, |(gal g h v N 0).1 i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      · have := Finset.single_le_sum (f := fun i ↦ |(gal g h v N 0).1 i|) (fun j _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
        have h3 : 0 ≤ ∑ i, |μ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
    have e1 := pencilCycle_eq_sum hR.1 (differentiable_heatGk z k) h1 hR.2.1 hk
    have e2 := pencilCycle_eq_sum hR.1 (differentiable_heatGk z k) h2 hR.2.2 hk
    rw [galGen, genDeriv, ite_eq_right (by omega), genCycle, ← e2, e1]
    simp only [genCycle, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hcont : ∀ x : Fin k → ℝ, (∀ j, 0 ≤ x j) →
      Integrable (fun a ↦ E.w a * divDiff (fun y : ℝ ↦ heatGk (E.z a) k y) x) E.μ := by
    intro x hx
    obtain ⟨B, hB⟩ := exists_norm_divDiff_heatGk_le hk x hx
    have hz : Continuous fun a ↦ divDiff (fun y : ℝ ↦ heatGk (E.z a) k y) x :=
      (continuous_divDiff_heatGk x).comp E.continuous_z
    refine (E.integrable.const_mul B).mono' (E.aesm_w.mul hz.aestronglyMeasurable)
      (Eventually.of_forall fun a ↦ ?_)
    rw [norm_mul]
    calc _ ≤ ‖E.w a‖ * (B * (1 + ‖E.z a‖) ^ k) :=
          mul_le_mul_of_nonneg_left (hB _ (E.half_le_re a)) (norm_nonneg _)
      _ = _ := by ring
  simp only [hgen, genCycle, cyclicPartial]
  have h3 : ∀ a, E.w a * ((-1) ^ k * ((k - 1).factorial : ℂ) *
      ∑ i : Fin k → Fin N, divDiff (fun y : ℝ ↦ heatGk (E.z a) k y) (fun j ↦ μ (i j)) *
        ∏ j, massC g v N (i j) (i (finRotate k j))) =
      ∑ i : Fin k → Fin N, ((-1) ^ k * ((k - 1).factorial : ℂ) *
        ∏ j, massC g v N (i j) (i (finRotate k j))) *
        (E.w a * divDiff (fun y : ℝ ↦ heatGk (E.z a) k y) (fun j ↦ μ (i j))) := by
    intro a
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [h3]
  rw [integral_finsetSum _ fun i _ ↦ (hcont _ fun j ↦ hμ0 _).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, E.rep_divDiff k hk le_rfl _ fun j ↦ hμ0 _]
  have h4 : ∀ a b, massC g v N a b =
      ⟪eigenvectorC g a, mulOp g (fun x ↦ (v x : ℂ)) (eigenvectorC g b)⟫_ℂ := fun a b ↦ by
    rw [massC, map_massMat g hv]; rfl
  simp only [h4]
  ring

/-! ### The limit `N → ∞` -/

/-- The eigenvalues of the Galerkin approximation converge to those of `h² Δ_{(1 + t v) g}`. -/
theorem tendsto_gal (g : Metric X) {h : ℝ} (hh : 0 < h) {v : X → ℝ}
    (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) {t : ℝ} (ht : t ∈ posSet v) (i : ℕ) :
    Tendsto (fun N ↦ if hi : i < N then (gal g h v N t).1 ⟨i, hi⟩ else 0) atTop
      (𝓝 (h ^ 2 * eigenvalue (conformal g fun x ↦ 1 + t * v x) i)) := by
  have hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x ↦ 1 + t * v x :=
    contMDiff_const.add (contMDiff_const.mul hv)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop i] with N hN
    rw [dite_eq_left hN]
    exact ha.trans_le (le_lam_of_isRealGenDiag g hh hρ ht (gal_spec g h hv.continuous N ht) ⟨i, hN⟩)
  · obtain ⟨κ, hκ, hκa⟩ := exists_between ha
    filter_upwards [eventually_gt_atTop i, eventually_lam_le g hh hρ ht i hκ] with N hN h1
    rw [dite_eq_left hN]
    exact (h1 hN _ _ (gal_spec g h hv.continuous N ht)).trans_lt hκa

/-- **The limit of the approximate traces.** -/
theorem tendsto_galF {F : ℝ → ℂ} (hF : IsTraceTest F) (g : Metric X) {h : ℝ} (hh : 0 < h)
    {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) {t : ℝ} (ht : t ∈ posSet v) :
    Tendsto (fun N ↦ 4 * Real.pi * h ^ 2 * galF g h v F N t) atTop
      (𝓝 (traceT h F (conformal g fun x ↦ 1 + t * v x))) := by
  obtain ⟨E⟩ := hF.nonempty_expRep 0
  set g' := conformal g fun x ↦ 1 + t * v x with hg'
  have hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x ↦ 1 + t * v x :=
    contMDiff_const.add (contMDiff_const.mul hv)
  have hs : Summable fun i ↦ E.moment * Real.exp (-(1 / 2 * (h ^ 2 * eigenvalue g' i))) :=
    (summable_heatSum g' hh (by norm_num)).mul_left _
  have hnn : ∀ i, 0 ≤ h ^ 2 * eigenvalue g' i := fun i ↦
    mul_nonneg (sq_nonneg _) (eigenvalue_nonneg g' i)
  have hsF : Summable fun i ↦ F (h ^ 2 * eigenvalue g' i) :=
    Summable.of_norm_bounded hs fun i ↦ (E.norm_le (hnn i)).trans_eq (by congr 2; ring)
  rw [traceT, spectralSum_eq_tsum_eigenvalue g' (F := fun lam ↦ F (h ^ 2 * lam)) hsF]
  refine Tendsto.const_mul _ ?_
  have h1 : ∀ N, galF g h v F N t =
      ∑' i, if hi : i < N then F ((gal g h v N t).1 ⟨i, hi⟩) else 0 := by
    intro N
    rw [tsum_eq_sum (s := Finset.range N) fun i hi ↦ by
      rw [dite_eq_right (by simpa using hi)], Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left i.2]
  simp only [h1]
  refine tendsto_tsum_of_dominated_convergence hs (fun i ↦ ?_) (Eventually.of_forall fun N i ↦ ?_)
  · have h2 := (hF.contDiff.continuous.tendsto _).comp (tendsto_gal g hh hv ht i)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop i] with N hN
    simp only [Function.comp_apply, dite_eq_left hN]
  · split_ifs with hi
    · refine (E.norm_le (gal_nonneg g h hv.continuous N ht _)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) E.moment_nonneg
      have := le_lam_of_isRealGenDiag g hh hρ ht (gal_spec g h hv.continuous N ht) ⟨i, hi⟩
      simp only at this
      rw [← hg'] at this
      linarith
    · rw [norm_zero]
      exact mul_nonneg E.moment_nonneg (Real.exp_pos _).le

end HearSurface
