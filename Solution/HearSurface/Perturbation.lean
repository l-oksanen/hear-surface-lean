module

public import Solution.HearSurface.HeatBound
public import Solution.HearSurface.Comparison
public import Solution.HearSurface.Kernels
public import Solution.HearSurface.Spectral.Calculus

/-!
# The perturbations of §3.1

The estimates of §3.1 of the paper for the perturbation `V_h = ∑_i A_i(Q_g) u_{i,h}` of (3):

* `filterFn_eq_sum`, `perturbationFn_eq_sum`: a filtered function is a finite sum of
  eigenfunctions, over the eigenvalues `λ ≤ (R/h)²` if the filter vanishes above `R`;
* `integral_sum_sq_eigenfunction`: the eigenfunctions are orthonormal in `L²(dA)`;
* `exists_sobolevNorm_le_of_spectral` (**spectral support and elliptic regularity**): a finite
  sum `ρ = ∑ c_k e_k` of eigenfunctions with eigenvalues at most `Λ` has
  `‖ρ‖_{H^{2j}} ≤ C (1 + Λ)^j (∑ c_k²)^{1/2}`; it is derived from the elliptic estimate
  `exists_sobolevNorm_sq_le_leadingEnergy_of_metric`;
* `exists_norm_iteratedFDeriv_perturbationFn_le` (**`‖V_h‖_{C^m} ≤ C h^{-2j}` for
  `m + 2 ≤ 2j`**): the derivatives of `V_h` in a chart, by Sobolev embedding
  (`exists_norm_iteratedFDeriv_le_sobolevNorm`);
* `exists_abs_perturbationFn_le`: `‖V_h‖_∞ ≤ C h⁻²`;
* `eventually_pos_perturbation'`, `eventually_perturbedMetric_mem`: the factor `1 + h^M V_h` is
  positive for `M ≥ 3` and small `h`, and the metrics `g_h = (1 + h^M V_h) g` converge to `g`
  in the `C^∞` topology for `M` large and then `h` small.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### Finite spectral expansions -/

/-- The indices `k` with `λ_k ≤ Λ`. -/
def lowIdx (η : Metric S) (Λ : ℝ) : Finset ℕ :=
  (finite_setOf_eigenvalue_le η Λ).toFinset

theorem mem_lowIdx {η : Metric S} {Λ : ℝ} {k : ℕ} : k ∈ lowIdx η Λ ↔ eigenvalue η k ≤ Λ := by
  simp [lowIdx]

/-- A filtered function is a finite sum of eigenfunctions: if `A` vanishes above `R ≥ 0`, only
the eigenvalues `λ ≤ (R/h)²` contribute. -/
theorem filterFn_eq_sum (η : Metric S) {h : ℝ} (hh : 0 < h) {A : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ p, R < p → A p = 0) (u : L2 η) (x : S) :
    filterFn η h A u x = ∑ k ∈ lowIdx η ((R / h) ^ 2),
      A (h * √(eigenvalue η k)) * ⟪eigenvector η k, u⟫_ℝ *
        eigenfunction η k (WithMetric.toWithMetric η x) := by
  unfold filterFn
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [mem_lowIdx, not_le] at hk
  have h1 : R / h < √(eigenvalue η k) := (Real.lt_sqrt (div_nonneg hR hh.le)).2 hk
  have h2 : R < h * √(eigenvalue η k) := by
    rw [div_lt_iff₀ hh] at h1
    linarith
  rw [hA _ h2, zero_mul, zero_mul]

/-- The coefficients of the perturbation in the eigenbasis. -/
def pertCoeff (g : Metric S) {N : ℕ} (h : ℝ) (A : Fin N → ℝ → ℝ) (u : Fin N → L2 g) (k : ℕ) :
    ℝ :=
  ∑ i, A i (h * √(eigenvalue g k)) * ⟪eigenvector g k, u i⟫_ℝ

/-- **The perturbation is a finite sum of eigenfunctions** (§3.1). -/
theorem perturbationFn_eq_sum (g : Metric S) {N : ℕ} {h : ℝ} (hh : 0 < h)
    {A : Fin N → ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hA : ∀ i p, R < p → A i p = 0)
    (u : Fin N → L2 g) (x : S) :
    perturbationFn g h A u x = ∑ k ∈ lowIdx g ((R / h) ^ 2),
      pertCoeff g h A u k * eigenfunction g k (WithMetric.toWithMetric g x) := by
  unfold perturbationFn pertCoeff
  simp_rw [filterFn_eq_sum g hh hR (hA _), Finset.sum_mul]
  exact Finset.sum_comm

/-- The coefficients of the perturbation are square summable with the bound
`∑ c_k² ≤ N B² ∑_i ‖u_i‖²`, where `|A_i| ≤ B`. -/
theorem sum_pertCoeff_sq_le (g : Metric S) {N : ℕ} (h : ℝ) {A : Fin N → ℝ → ℝ} {B : ℝ}
    (hB : ∀ i p, |A i p| ≤ B) (u : Fin N → L2 g) (F : Finset ℕ) :
    ∑ k ∈ F, pertCoeff g h A u k ^ 2 ≤ N * B ^ 2 * ∑ i, ‖u i‖ ^ 2 := by
  have hk (k : ℕ) : pertCoeff g h A u k ^ 2 ≤
      N * ∑ i, B ^ 2 * ⟪eigenvector g k, u i⟫_ℝ ^ 2 := by
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB _ _) 2
  have horth : Orthonormal ℝ (eigenvector g) := (eigenbasis g).basis.orthonormal
  calc ∑ k ∈ F, pertCoeff g h A u k ^ 2
      ≤ ∑ k ∈ F, N * ∑ i, B ^ 2 * ⟪eigenvector g k, u i⟫_ℝ ^ 2 := Finset.sum_le_sum fun k _ ↦ hk k
    _ = N * B ^ 2 * ∑ i, ∑ k ∈ F, ⟪eigenvector g k, u i⟫_ℝ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
      simp_rw [← Finset.mul_sum]
    _ ≤ N * B ^ 2 * ∑ i, ‖u i‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      have := horth.sum_inner_products_le (s := F) (x := u i)
      simpa [Real.norm_eq_abs, sq_abs] using this

/-! ### Orthonormality of the eigenfunctions -/

/-- The vector `e_k` is the class of the eigenfunction `u_k`. -/
theorem eigenvector_ae_eq (η : Metric S) (k : ℕ) :
    (eigenvector η k : WithMetric η → ℝ) =ᵐ[vol η] eigenfunction η k := by
  rw [eigenvector, ← (eigenbasis η).toLp_fn k]
  exact SobolevH1.toLp_ofSmooth_ae_eq _

theorem sum_smul_eigenvector_ae_eq (η : Metric S) (F : Finset ℕ) (d : ℕ → ℝ) :
    ((∑ k ∈ F, d k • eigenvector η k : L2 η) : WithMetric η → ℝ) =ᵐ[vol η]
      fun y ↦ ∑ k ∈ F, d k * eigenfunction η k y := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (vol η)] with y hy
    simp
  | insert k F hk ih =>
    rw [Finset.sum_insert hk]
    filter_upwards [Lp.coeFn_add (d k • eigenvector η k) (∑ k ∈ F, d k • eigenvector η k),
      Lp.coeFn_smul (d k) (eigenvector η k), eigenvector_ae_eq η k, ih] with y h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert hk, smul_eq_mul]

/-- **Orthonormality**: `∫ (∑ d_k u_k)² dA = ∑ d_k²`. -/
theorem integral_sum_sq_eigenfunction (η : Metric S) (F : Finset ℕ) (d : ℕ → ℝ) :
    ∫ y, (∑ k ∈ F, d k * eigenfunction η k y) ^ 2 ∂vol η = ∑ k ∈ F, d k ^ 2 := by
  have h1 : ⟪(∑ k ∈ F, d k • eigenvector η k : L2 η), ∑ k ∈ F, d k • eigenvector η k⟫_ℝ =
      ∑ k ∈ F, d k ^ 2 := by
    change ⟪∑ k ∈ F, d k • (eigenbasis η).basis k, ∑ k ∈ F, d k • (eigenbasis η).basis k⟫_ℝ = _
    rw [(eigenbasis η).basis.orthonormal.inner_sum]
    simp [sq]
  rw [← h1, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sum_smul_eigenvector_ae_eq η F d] with y hy
  rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-! ### Spectral support and Sobolev norms -/

theorem iterate_laplace_sum (η : Metric S) (F : Finset ℕ) (d : ℕ → ℝ) (j : ℕ) :
    (⇑(smoothLaplaceBeltrami (𝓡 2) (WithMetric η)))^[j]
        (∑ k ∈ F, d k • (eigenbasis η).eigenfn k) =
      ∑ k ∈ F, (d k * (-eigenvalue η k) ^ j) • (eigenbasis η).eigenfn k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, (eigenbasis η).laplace_fn k, smul_smul, eigenbasis_eigenvalue]
    congr 1
    ring

/-- **Spectral support and elliptic regularity.** A finite sum `ρ = ∑_{k ∈ F} c_k e_k` of
eigenfunctions with eigenvalues at most `Λ` has `‖ρ‖_{H^{2j}} ≤ C (1 + Λ)^j (∑ c_k²)^{1/2}`. It
follows from the elliptic estimate `‖ρ‖²_{H^{2j}} ≤ C (‖Δ^j ρ‖² + ‖ρ‖²)`. -/
theorem exists_sobolevNorm_le_of_spectral (η : Metric S) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : ℝ), 0 ≤ Λ → ∀ (F : Finset ℕ) (c : ℕ → ℝ) (ρ : C^∞⟮𝓡 2, S; ℝ⟯),
      (∀ k ∈ F, eigenvalue η k ≤ Λ) →
      (∀ x, ρ x = ∑ k ∈ F, c k * eigenfunction η k (WithMetric.toWithMetric η x)) →
      sobolevNorm (2 * j) ρ ≤ C * (1 + Λ) ^ j * √(∑ k ∈ F, c k ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := exists_sobolevNorm_sq_le_leadingEnergy_of_metric η (2 * j)
  refine ⟨√(2 * max C₀ 0), Real.sqrt_nonneg _, fun Λ hΛ F c ρ hF hρ ↦ ?_⟩
  set s := ∑ k ∈ F, c k ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw : toWithMetricFun η ρ = ∑ k ∈ F, c k • (eigenbasis η).eigenfn k := by
    ext y
    rw [toWithMetricFun, ContMDiffMap.coeFn_mk, hρ, WithMetric.toWithMetric_ofWithMetric]
    simp [eigenfunction]
  have hL : ∫ x, toWithMetricFun η ρ x ^ 2 ∂riemannianVolume (𝓡 2) (WithMetric η) = s := by
    rw [hs, ← integral_sum_sq_eigenfunction η F c, hw]
    simp [eigenfunction]
  have hE : leadingEnergy (2 * j) η ρ ≤ Λ ^ (2 * j) * s := by
    have h2 : (2 * j) / 2 = j := by omega
    have hev : Even (2 * j) := even_two_mul j
    rw [leadingEnergy]
    simp only [leadingIntegrand, h2, hev, ite_true, hw, iterate_laplace_sum]
    have := integral_sum_sq_eigenfunction η F fun k ↦ c k * (-eigenvalue η k) ^ j
    simp only [eigenfunction] at this
    simp only [ContMDiffMap.coe_sum, ContMDiffMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [this, hs, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hl0 := eigenvalue_nonneg η k
    have h1 : ((-eigenvalue η k) ^ j) ^ 2 = eigenvalue η k ^ (2 * j) := by
      rw [← pow_mul, mul_comm j 2, pow_mul, neg_sq, ← pow_mul]
    rw [mul_pow, h1, mul_comm (Λ ^ _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 (hF k hk) _) (sq_nonneg _)
  have hE0 : 0 ≤ leadingEnergy (2 * j) η ρ := leadingEnergy_nonneg _ _ _
  have hΛ1 : Λ ^ (2 * j) ≤ (1 + Λ) ^ (2 * j) := pow_le_pow_left₀ hΛ (by linarith) _
  have h11 : 1 ≤ (1 + Λ) ^ (2 * j) := one_le_pow₀ (by linarith)
  have hsq : sobolevNorm (2 * j) ρ ^ 2 ≤ (√(2 * max C₀ 0) * (1 + Λ) ^ j * √s) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs0, ← pow_mul,
      mul_comm j 2]
    calc sobolevNorm (2 * j) ρ ^ 2 ≤ C₀ * (leadingEnergy (2 * j) η ρ + s) := by
          rw [← hL]; exact hC₀ ρ
      _ ≤ max C₀ 0 * (leadingEnergy (2 * j) η ρ + s) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ max C₀ 0 * ((1 + Λ) ^ (2 * j) * s + (1 + Λ) ^ (2 * j) * s) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          have := mul_le_mul_of_nonneg_right hΛ1 hs0
          have := mul_le_mul_of_nonneg_right h11 hs0
          linarith
      _ = 2 * max C₀ 0 * (1 + Λ) ^ (2 * j) * s := by ring
  exact (pow_le_pow_iff_left₀ (sobolevNorm_nonneg _ _) (by positivity) two_ne_zero).1 hsq

/-! ### Derivatives of the perturbation -/

/-- `V_h` as a smooth function. -/
def pertSmooth (g : Metric S) {N : ℕ} {h : ℝ} (hh : 0 < h) {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, Bornology.IsBounded (Function.support (A i))) (u : Fin N → L2 g) :
    C^∞⟮𝓡 2, S; ℝ⟯ :=
  ⟨perturbationFn g h A u, contMDiff_perturbationFn g hh hA u⟩

/-- **`‖V_h‖_{C^m} ≤ C h^{-2j}` for `m + 2 ≤ 2j`** (§3.1), in a chart: by Sobolev embedding
`‖V‖_{C^m} ≤ C ‖V‖_{H^{m+2}}` and the spectral support of `V_h` in `λ ≤ (R/h)²`. The constant
does not depend on `h ∈ (0, 1)` nor on the trial functions `u`. -/
theorem exists_norm_iteratedFDeriv_perturbationFn_le (g : Metric S) {N : ℕ}
    {A : Fin N → ℝ → ℝ} {B R : ℝ} (hR : 0 ≤ R) (hAR : ∀ i, Function.support (A i) ⊆ Icc 0 R)
    (hAB : ∀ i p, |A i p| ≤ B) (x : S) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt (𝓡 2) x).target) {m j : ℕ}
    (hmj : m + 2 ≤ 2 * j) :
    ∃ C : ℝ, ∀ h ∈ Ioo (0 : ℝ) 1, ∀ (u : Fin N → L2 g), ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (perturbationFn g h A u ∘ (extChartAt (𝓡 2) x).symm) z‖ ≤
        C * (h ^ (2 * j))⁻¹ * √(∑ i, ‖u i‖ ^ 2) := by
  have hAs : ∀ i, Bornology.IsBounded (Function.support (A i)) :=
    fun i ↦ Metric.isBounded_Icc (0 : ℝ) R |>.subset (hAR i)
  have hAR' : ∀ i p, R < p → A i p = 0 := fun i p hp ↦
    Function.notMem_support.1 fun h ↦ (not_le.2 hp) (hAR i h).2
  obtain ⟨CK, hCK⟩ := exists_norm_iteratedFDeriv_le_sobolevNorm x hK hKT m
  obtain ⟨CS, hCS0, hCS⟩ := exists_sobolevNorm_le_of_spectral g j
  refine ⟨|CK| * CS * (1 + R ^ 2) ^ j * √(N * B ^ 2), fun h hh u z hz ↦ ?_⟩
  set ρ := pertSmooth g hh.1 hAs u
  have hpos : 0 < h := hh.1
  have h1 : ‖iteratedFDeriv ℝ m (perturbationFn g h A u ∘ (extChartAt (𝓡 2) x).symm) z‖ ≤
      CK * sobolevNorm (m + 2) ρ := hCK ρ z hz
  have h2 : sobolevNorm (m + 2) ρ ≤ sobolevNorm (2 * j) ρ := sobolevNorm_mono hmj ρ
  have h3 := hCS ((R / h) ^ 2) (sq_nonneg _) (lowIdx g ((R / h) ^ 2)) (pertCoeff g h A u) ρ
    (fun k hk ↦ mem_lowIdx.1 hk) (fun y ↦ perturbationFn_eq_sum g hh.1 hR hAR' u y)
  have h4 : √(∑ k ∈ lowIdx g ((R / h) ^ 2), pertCoeff g h A u k ^ 2) ≤
      √(N * B ^ 2) * √(∑ i, ‖u i‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (sum_pertCoeff_sq_le g h hAB u _)
  have hh2 : 0 < h ^ 2 := by have := hh.1; positivity
  have h5 : (1 + (R / h) ^ 2) ^ j ≤ (1 + R ^ 2) ^ j * (h ^ (2 * j))⁻¹ := by
    have h51 : 1 + (R / h) ^ 2 ≤ (1 + R ^ 2) / h ^ 2 := by
      have : h ^ 2 ≤ 1 := pow_le_one₀ hh.1.le hh.2.le
      have h1' : 1 ≤ 1 / h ^ 2 := by rw [le_div_iff₀ hh2, one_mul]; exact this
      rw [div_pow, add_div]
      linarith
    calc (1 + (R / h) ^ 2) ^ j ≤ ((1 + R ^ 2) / h ^ 2) ^ j :=
          pow_le_pow_left₀ (by positivity) h51 j
      _ = (1 + R ^ 2) ^ j * (h ^ (2 * j))⁻¹ := by
          rw [div_pow, ← pow_mul, div_eq_mul_inv, mul_comm 2 j]
  have hS0 : 0 ≤ sobolevNorm (m + 2) ρ := sobolevNorm_nonneg _ _
  calc ‖iteratedFDeriv ℝ m (perturbationFn g h A u ∘ (extChartAt (𝓡 2) x).symm) z‖
      ≤ |CK| * sobolevNorm (m + 2) ρ := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hS0)
    _ ≤ |CK| * (CS * (1 + (R / h) ^ 2) ^ j *
          √(∑ k ∈ lowIdx g ((R / h) ^ 2), pertCoeff g h A u k ^ 2)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg _)
    _ ≤ |CK| * (CS * ((1 + R ^ 2) ^ j * (h ^ (2 * j))⁻¹) *
          (√(N * B ^ 2) * √(∑ i, ‖u i‖ ^ 2))) := by
        gcongr
    _ = |CK| * CS * (1 + R ^ 2) ^ j * √(N * B ^ 2) * (h ^ (2 * j))⁻¹ *
          √(∑ i, ‖u i‖ ^ 2) := by ring

/-- **`‖V_h‖_∞ ≤ C h⁻²`** (§3.1), uniformly in `h ∈ (0, 1)` and in the trial functions. -/
theorem exists_abs_perturbationFn_le (g : Metric S) {N : ℕ} {A : Fin N → ℝ → ℝ} {B R : ℝ}
    (hR : 0 ≤ R) (hAR : ∀ i, Function.support (A i) ⊆ Icc 0 R) (hAB : ∀ i p, |A i p| ≤ B) :
    ∃ C : ℝ, ∀ h ∈ Ioo (0 : ℝ) 1, ∀ (u : Fin N → L2 g), ∀ y,
      |perturbationFn g h A u y| ≤ C * (h ^ 2)⁻¹ * √(∑ i, ‖u i‖ ^ 2) := by
  obtain ⟨P⟩ := exists_chartPieces (X := S)
  have hP := fun p ↦ exists_norm_iteratedFDeriv_perturbationFn_le g hR hAR hAB (P.pt p)
    (P.isCompact_K p) (P.K_subset p) (m := 0) (j := 1) le_rfl
  choose C hC using hP
  refine ⟨∑ p, |C p|, fun h hh u y ↦ ?_⟩
  obtain ⟨p, hyp, hyK⟩ := P.covers y
  have h1 := hC p h hh u _ (interior_subset hyK)
  rw [norm_iteratedFDeriv_zero, Function.comp_apply, PartialEquiv.left_inv _ hyp,
    Real.norm_eq_abs, mul_one] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_)
    (Real.sqrt_nonneg _))
  · exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun p ↦ |C p|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p))
  · have := hh.1
    positivity

/-! ### Label filters and trial families -/

/-- A filter of a label of `lab` is supported in `[0, 1.005]` and bounded. -/
theorem labelFilter_bounds {N : ℕ} {lab : Labels N} {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) :
    (∀ i, Function.support (A i) ⊆ Icc 0 1.005) ∧ ∃ B, ∀ i p, |A i p| ≤ B := by
  have hsupp : ∀ i, Function.support (A i) ⊆ Icc 0 1.005 := fun i p hp ↦ by
    have h := (hA i).support_subset hp
    have h1 := lab.lower i
    have h2 := lab.upper i
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨hsupp, ?_⟩
  have hb : ∀ i, ∃ B, ∀ p, |A i p| ≤ B := fun i ↦ by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1.005)).exists_bound_of_continuousOn
      (hA i).smooth.continuous.continuousOn
    refine ⟨max B 0, fun p ↦ ?_⟩
    by_cases hp : p ∈ Icc (0 : ℝ) 1.005
    · exact (hB p hp).trans (le_max_left _ _)
    · have : A i p = 0 := Function.notMem_support.1 fun h ↦ hp (hsupp i h)
      simp [this]
  choose B hB using hb
  exact ⟨∑ i, |B i|, fun i p ↦ (hB i p).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i ↦ |B i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)))⟩

/-- Trial functions are bounded in `L²` for small `h`. -/
theorem IsTrialFamily.exists_sqrt_sum_le {g : Metric S} {N : ℕ} {u : ℝ → Fin N → L2 g}
    (hu : IsTrialFamily g u) :
    ∃ D h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h ∈ Ioo 0 h₀, √(∑ i, ‖u h i‖ ^ 2) ≤ D := by
  obtain ⟨C, h₀, hh₀, hC⟩ := hu
  refine ⟨√(N * (1 + |C|)), min h₀ 1, lt_min hh₀ one_pos, min_le_right _ _, fun h hh ↦ ?_⟩
  refine Real.sqrt_le_sqrt ?_
  have hh1 : h ^ 2 ≤ 1 := pow_le_one₀ hh.1.le (hh.2.trans_le (min_le_right _ _)).le
  calc ∑ i, ‖u h i‖ ^ 2 ≤ ∑ _i : Fin N, (1 + |C|) := Finset.sum_le_sum fun i _ ↦ by
        refine (hC h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ i).trans ?_
        have : C * h ^ 2 ≤ |C| := by
          calc C * h ^ 2 ≤ |C| * h ^ 2 :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
            _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hh1 (abs_nonneg _)
            _ = |C| := mul_one _
        linarith
    _ = N * (1 + |C|) := by simp; ring

/-- **`‖V_h‖_{C^m} ≤ C h^{-2j}`** for label filters and trial functions, in a chart, for small
`h`, if `m + 2 ≤ 2j`. -/
theorem exists_norm_iteratedFDeriv_perturbation_le (g : Metric S) {N : ℕ} {lab : Labels N}
    {A : Fin N → ℝ → ℝ} (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    {u : ℝ → Fin N → L2 g} (hu : IsTrialFamily g u) (x : S)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt (𝓡 2) x).target) {m j : ℕ} (hmj : m + 2 ≤ 2 * j) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h ∈ Ioo 0 h₀, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (perturbationFn g h A (u h) ∘ (extChartAt (𝓡 2) x).symm) z‖ ≤
        C * (h ^ (2 * j))⁻¹ := by
  obtain ⟨hsupp, B, hB⟩ := labelFilter_bounds hA
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_perturbationFn_le g (by norm_num) hsupp hB x hK
    hKT hmj
  obtain ⟨D, h₀, hh₀, hh₀1, hD⟩ := hu.exists_sqrt_sum_le
  refine ⟨|C| * D, h₀, hh₀, hh₀1, fun h hh z hz ↦ ?_⟩
  have hh1 : h ∈ Ioo (0 : ℝ) 1 := ⟨hh.1, hh.2.trans_le hh₀1⟩
  have hp : 0 ≤ (h ^ (2 * j))⁻¹ := by have := hh.1; positivity
  refine (hC h hh1 (u h) z hz).trans ?_
  calc C * (h ^ (2 * j))⁻¹ * √(∑ i, ‖u h i‖ ^ 2) ≤ |C| * (h ^ (2 * j))⁻¹ * D := by
        gcongr
        · exact le_abs_self _
        · exact hD h hh
    _ = |C| * D * (h ^ (2 * j))⁻¹ := by ring

/-- **`‖V_h‖_∞ ≤ C h⁻²`** for label filters and trial functions, for small `h`. -/
theorem exists_abs_perturbation_le (g : Metric S) {N : ℕ} {lab : Labels N}
    {A : Fin N → ℝ → ℝ} (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    {u : ℝ → Fin N → L2 g} (hu : IsTrialFamily g u) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h ∈ Ioo 0 h₀, ∀ y,
      |perturbationFn g h A (u h) y| ≤ C * (h ^ 2)⁻¹ := by
  obtain ⟨hsupp, B, hB⟩ := labelFilter_bounds hA
  obtain ⟨C, hC⟩ := exists_abs_perturbationFn_le g (by norm_num) hsupp hB
  obtain ⟨D, h₀, hh₀, hh₀1, hD⟩ := hu.exists_sqrt_sum_le
  refine ⟨|C| * D, h₀, ?_, hh₀, hh₀1, fun h hh y ↦ ?_⟩
  · exact mul_nonneg (abs_nonneg _) ((Real.sqrt_nonneg _).trans (hD (h₀ / 2) ⟨by linarith,
      by linarith⟩))
  have hh1 : h ∈ Ioo (0 : ℝ) 1 := ⟨hh.1, hh.2.trans_le hh₀1⟩
  have hp : 0 ≤ (h ^ 2)⁻¹ := by have := hh.1; positivity
  refine (hC h hh1 (u h) y).trans ?_
  calc C * (h ^ 2)⁻¹ * √(∑ i, ‖u h i‖ ^ 2) ≤ |C| * (h ^ 2)⁻¹ * D := by
        gcongr
        · exact le_abs_self _
        · exact hD h hh
    _ = |C| * D * (h ^ 2)⁻¹ := by ring

/-- **Positivity of `1 + τ V_h`** (§3.1): for `M ≥ 3` and small `h`, `h^M ‖V_h‖_∞ < 1`. -/
theorem eventually_pos_perturbation' (g : Metric S) {N : ℕ} {lab : Labels N}
    {A : Fin N → ℝ → ℝ} (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    {u : ℝ → Fin N → L2 g} (hu : IsTrialFamily g u) :
    ∀ M ≥ 3, ∃ h₁ > 0, ∀ h ∈ Ioo 0 h₁, ∀ x, 0 < 1 + h ^ M * perturbationFn g h A (u h) x := by
  intro M hM
  obtain ⟨C, h₀, hC0, hh₀, hh₀1, hC⟩ := exists_abs_perturbation_le g hA hu
  refine ⟨min h₀ (1 / (C + 1)), lt_min hh₀ (by positivity), fun h hh x ↦ ?_⟩
  have hpos : 0 < h := hh.1
  have hh1 : h < 1 := hh.2.trans_le ((min_le_left _ _).trans hh₀1)
  have hhC : h < 1 / (C + 1) := hh.2.trans_le (min_le_right _ _)
  have hV := hC h ⟨hpos, hh.2.trans_le (min_le_left _ _)⟩ x
  have hpow : h ^ M = h ^ (M - 2) * h ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hM2 : h ^ (M - 2) ≤ h := by
    simpa using pow_le_pow_of_le_one hpos.le hh1.le (show 1 ≤ M - 2 by omega)
  have key : |h ^ M * perturbationFn g h A (u h) x| ≤ C * h := by
    rw [abs_mul, abs_of_pos (pow_pos hpos M), hpow]
    calc h ^ (M - 2) * h ^ 2 * |perturbationFn g h A (u h) x|
        ≤ h ^ (M - 2) * h ^ 2 * (C * (h ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hV (by positivity)
      _ = C * h ^ (M - 2) := by field_simp
      _ ≤ C * h := mul_le_mul_of_nonneg_left hM2 hC0
  have hCh : C * h < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hhC
    nlinarith
  have := neg_abs_le (h ^ M * perturbationFn g h A (u h) x)
  linarith

/-! ### Convergence of the metrics `g_h` -/

/-- The `C^∞` topology on metrics is the infimum of the `C^n` topologies, `n ∈ ℕ`. -/
theorem chartCInftyTopology_eq_iInf :
    (ContMDiffRiemannianMetric.chartCInftyTopology : TopologicalSpace (Metric S)) =
      ⨅ n : ℕ, ContMDiffRiemannianMetric.chartCkTopology (I := 𝓡 2) (M := S) (n : ℕ∞) := by
  refine le_antisymm (le_iInf fun n ↦
    ContMDiffRiemannianMetric.antitone_chartCkTopology (I := 𝓡 2) (M := S) le_top) ?_
  let _ : TopologicalSpace (Metric S) :=
    ⨅ n : ℕ, ContMDiffRiemannianMetric.chartCkTopology (I := 𝓡 2) (M := S) (n : ℕ∞)
  have hc : Continuous[_, ContMDiffRiemannianMetric.chartCInftyTopology] (id : Metric S → Metric S) :=
    (ContMDiffRiemannianMetric.continuous_chartCk_iff_continuous_chartMetricDerivative
      (I := 𝓡 2) (M := S) ⊤ (g := id)).2 fun x m _ ↦ continuous_iInf_dom (i := m)
        (ContMDiffRiemannianMetric.continuous_chartMetricDerivative (I := 𝓡 2) (M := S)
          ((m : ℕ) : ℕ∞) x le_rfl)
  exact continuous_id_iff_le.1 hc

/-- A `C^∞` neighborhood of a metric is a `C^n` neighborhood for some `n`: it constrains
finitely many derivatives. -/
theorem exists_mem_nhds_chartCk {g : Metric S} {U : Set (Metric S)} (hU : U ∈ 𝓝 g) :
    ∃ n : ℕ, U ∈ @nhds _ (ContMDiffRiemannianMetric.chartCkTopology (n : ℕ∞)) g := by
  have h : 𝓝 g = ⨅ n : ℕ,
      @nhds _ (ContMDiffRiemannianMetric.chartCkTopology (I := 𝓡 2) (M := S) (n : ℕ∞)) g := by
    change @nhds _ ContMDiffRiemannianMetric.chartCInftyTopology g = _
    rw [chartCInftyTopology_eq_iInf, nhds_iInf]
  rw [h, mem_iInf_of_directed] at hU
  · exact hU
  · intro n₁ n₂
    refine ⟨max n₁ n₂, ?_, ?_⟩
    · exact nhds_mono (ContMDiffRiemannianMetric.antitone_chartCkTopology
        (by exact_mod_cast le_max_left n₁ n₂))
    · exact nhds_mono (ContMDiffRiemannianMetric.antitone_chartCkTopology
        (by exact_mod_cast le_max_right n₁ n₂))

/-- **The metrics `g_h` converge to `g` in `C^n`** (§3.1) for a fixed step `M > 2(n + 1)`:
`‖g_h - g‖_{C^n} ≤ C h^{M - 2(n+1)}` in every chart. -/
theorem tendsto_perturbedMetric_chartCk (g : Metric S) {N : ℕ} {lab : Labels N}
    {A : Fin N → ℝ → ℝ} (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    {u : ℝ → Fin N → L2 g} (hu : IsTrialFamily g u) (n M : ℕ) (hM : 2 * (n + 1) < M) :
    Tendsto (fun h ↦ perturbedMetric g (h ^ M) (perturbationFn g h A (u h))) (𝓝[>] 0)
      (@nhds _ (ContMDiffRiemannianMetric.chartCkTopology (n : ℕ∞)) g) := by
  let : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  rw [ContMDiffRiemannianMetric.tendsto_chartCk_iff]
  intro x m hm K hKT hK
  have hmn : m ≤ n := by exact_mod_cast hm
  set T := (extChartAt (𝓡 2) x).target
  have hTo : IsOpen T := isOpen_extChartAt_target x
  set G := g.toNondegenerateMetric.chartMetric x
  have hG : ContDiffOn ℝ ∞ G T := g.toNondegenerateMetric.contDiffOn_chartMetric x
  -- Bounds for the derivatives of `V_h` in the chart.
  have hW := fun i : Fin (m + 1) ↦ exists_norm_iteratedFDeriv_perturbation_le g hA hu x hK hKT
    (m := i) (j := n + 1) (by omega)
  choose Cw h₀ hh₀ hh₀1 hCw using hW
  -- Bounds for the derivatives of the chart metric of `g`.
  have hB := fun k : Fin (m + 1) ↦ hK.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv (k := k) hG hTo
      (by exact_mod_cast le_top)).mono hKT)
  choose Bg hBg using hB
  set C₁ := ∑ i, |Cw i|
  set B₁ := ∑ k, |Bg k|
  have hC₁ : ∀ i, Cw i ≤ C₁ := fun i ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i ↦ |Cw i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have hB₁ : ∀ k, Bg k ≤ B₁ := fun k ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k ↦ |Bg k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB₁0 : 0 ≤ B₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set h₂ := Finset.univ.inf' Finset.univ_nonempty h₀
  have hh₂ : 0 < h₂ := (Finset.lt_inf'_iff _).2 fun i _ ↦ hh₀ i
  obtain ⟨h₃, hh₃, hpos⟩ := eventually_pos_perturbation' g hA hu M (by omega)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set L := 2 ^ m * C₁ * B₁ + 1
  have hL : 0 < L := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hh₂ hh₃) (div_pos hε hL))] with h hh z hz
  have hh0 : 0 < h := hh.1
  have hh2 : h < h₂ := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh3 : h < h₃ := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hhε : h < ε / L := hh.2.trans_le (min_le_right _ _)
  have hh0i : ∀ i, h < h₀ i := fun i ↦ hh2.trans_le (Finset.inf'_le _ (Finset.mem_univ i))
  have hh1 : h < 1 := (hh0i 0).trans_le (hh₀1 0)
  have hzT : z ∈ T := hKT hz
  -- The perturbed metric as a rescaling.
  have hsm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun y ↦ 1 + h ^ M * perturbationFn g h A (u h) y) :=
    contMDiff_const.add (contMDiff_const.mul
      (contMDiff_perturbationFn g hh0 (fun i ↦ Metric.isBounded_Icc (0 : ℝ) 1.005 |>.subset
        ((labelFilter_bounds hA).1 i)) (u h)))
  rw [perturbedMetric_eq g hsm (hpos h ⟨hh0, hh3⟩), chartMetric_rescale]
  set W := fun z ↦ perturbationFn g h A (u h) ((extChartAt (𝓡 2) x).symm z)
  have hWs : ContDiffOn ℝ ∞ W T := by
    have hV := contMDiff_perturbationFn g hh0 (fun i ↦ Metric.isBounded_Icc (0 : ℝ) 1.005 |>.subset
        ((labelFilter_bounds hA).1 i)) (u h)
    exact contMDiffOn_iff_contDiffOn.mp
      ((hV.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm x) fun _ _ ↦ mem_univ _)
  have hsplit : (fun z ↦ (1 + h ^ M * perturbationFn g h A (u h)
      ((extChartAt (𝓡 2) x).symm z)) • G z) = G + (h ^ M) • fun z ↦ W z • G z := by
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, add_smul, one_smul, mul_smul, W]
  have hWG := hWs.smul hG
  have hle : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  rw [hsplit, iteratedFDeriv_add_apply ((hG.contDiffAt (hTo.mem_nhds hzT)).of_le hle)
    (show ContDiffAt ℝ m ((h ^ M) • fun z ↦ W z • G z) z from
      ((hWG.const_smul (h ^ M)).contDiffAt (hTo.mem_nhds hzT)).of_le hle),
    iteratedFDeriv_const_smul_apply (show ContDiffAt ℝ m (fun z ↦ W z • G z) z from
      (hWG.contDiffAt (hTo.mem_nhds hzT)).of_le hle),
    dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
    ← iteratedFDerivWithin_of_isOpen m hTo hzT]
  have hLeib := norm_iteratedFDerivWithin_smul_le hWs hG hTo.uniqueDiffOn hzT (n := m) hle
  have hterm : ∀ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i W T z‖ *
      ‖iteratedFDerivWithin ℝ (m - i) G T z‖ ≤
      (m.choose i : ℝ) * (C₁ * (h ^ (2 * (n + 1)))⁻¹) * B₁ := by
    intro i hi
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    rw [iteratedFDerivWithin_of_isOpen i hTo hzT, iteratedFDerivWithin_of_isOpen _ hTo hzT]
    have h1 : ‖iteratedFDeriv ℝ i W z‖ ≤ C₁ * (h ^ (2 * (n + 1)))⁻¹ := by
      have := hCw ⟨i, hi'⟩ h ⟨hh0, hh0i _⟩ z hz
      refine this.trans (mul_le_mul_of_nonneg_right (hC₁ _) (by positivity))
    have h2 : ‖iteratedFDeriv ℝ (m - i) G z‖ ≤ B₁ :=
      (hBg ⟨m - i, by omega⟩ z hz).trans (hB₁ _)
    gcongr
  have hsum : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (C₁ * (h ^ (2 * (n + 1)))⁻¹) * B₁ =
      2 ^ m * C₁ * B₁ * (h ^ (2 * (n + 1)))⁻¹ := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = 2 ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [this]
    ring
  have hpow : ‖h ^ M‖ * (h ^ (2 * (n + 1)))⁻¹ ≤ h := by
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hh0 M)]
    have : h ^ M = h ^ (M - 2 * (n + 1)) * h ^ (2 * (n + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [this, mul_assoc, mul_inv_cancel₀ (pow_pos hh0 _).ne', mul_one]
    simpa using pow_le_pow_of_le_one hh0.le hh1.le (show 1 ≤ M - 2 * (n + 1) by omega)
  calc ‖h ^ M‖ * ‖iteratedFDerivWithin ℝ m (fun z ↦ W z • G z) T z‖
      ≤ ‖h ^ M‖ * (2 ^ m * C₁ * B₁ * (h ^ (2 * (n + 1)))⁻¹) :=
        mul_le_mul_of_nonneg_left (hLeib.trans ((Finset.sum_le_sum hterm).trans hsum.le))
          (norm_nonneg _)
    _ = (‖h ^ M‖ * (h ^ (2 * (n + 1)))⁻¹) * (2 ^ m * C₁ * B₁) := by ring
    _ ≤ h * L := mul_le_mul hpow (by linarith) (by positivity) hh0.le
    _ < ε := by rwa [lt_div_iff₀ hL] at hhε

/-- **The metrics `g_h` converge to `g`** (§3.1): every `C^∞` neighborhood of `g` contains
`g_h` for `M` large and then `h` small. -/
theorem eventually_perturbedMetric_mem (g : Metric S) {N : ℕ} {lab : Labels N}
    {A : Fin N → ℝ → ℝ} (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    {u : ℝ → Fin N → L2 g} (hu : IsTrialFamily g u) :
    ∀ U ∈ 𝓝 g, ∃ M₁ : ℕ, ∀ M ≥ M₁, ∃ h₁ > 0, ∀ h ∈ Ioo 0 h₁,
      perturbedMetric g (h ^ M) (perturbationFn g h A (u h)) ∈ U := by
  intro U hU
  obtain ⟨n, hn⟩ := exists_mem_nhds_chartCk hU
  refine ⟨2 * (n + 1) + 1, fun M hM ↦ ?_⟩
  have h := tendsto_perturbedMetric_chartCk g hA hu n M (by omega) hn
  obtain ⟨h₁, hh₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h
  exact ⟨h₁, hh₁, fun h hh ↦ hsub hh⟩

/-! ### Plateau filters -/

/-- `expNegInvGlue x = e^{-1/x}` for `x > 0`. -/
theorem expNegInvGlue_of_pos' {x : ℝ} (hx : 0 < x) : expNegInvGlue x = Real.exp (-1 / x) := by
  simp [expNegInvGlue, not_le.2 hx, neg_div, one_div]

/-- The plateau `S((p - lo)/δ₁) S((hi - p)/δ₂)`, `S` the smooth transition. -/
def plateau (lo hi δ₁ δ₂ : ℝ) (p : ℝ) : ℝ :=
  Real.smoothTransition ((p - lo) / δ₁) * Real.smoothTransition ((hi - p) / δ₂)

/-- The endpoint form of the smooth transition at `0`: `S(u/δ) = e^{-δ/u} φ(u)` for `u > 0`, with
`φ(u) = 1/(e(u/δ) + e(1 - u/δ))` smooth and positive. -/
theorem smoothTransition_div_eq {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    Real.smoothTransition (u / δ) = Real.exp (-δ / u) *
      (expNegInvGlue (u / δ) + expNegInvGlue (1 - u / δ))⁻¹ := by
  have h2 : -1 / (u / δ) = -δ / u := by field_simp
  rw [Real.smoothTransition, div_eq_mul_inv]
  congr 1
  rw [expNegInvGlue_of_pos' (div_pos hu hδ), h2]

/-- **A plateau filter**: for `lo < hi` and `δ₁, δ₂ > 0` with `lo + δ₁ ≤ hi - δ₂`, the plateau is a
filter of the label `[lo, hi]` with values in `[0, 1]`, equal to one on `[lo + δ₁, hi - δ₂]`. -/
theorem isLabelFilter_plateau {lo hi δ₁ δ₂ : ℝ} (hlh : lo < hi) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    IsLabelFilter lo hi (plateau lo hi δ₁ δ₂) ∧ (∀ p, plateau lo hi δ₁ δ₂ p ≤ 1) ∧
      ∀ p ∈ Icc (lo + δ₁) (hi - δ₂), plateau lo hi δ₁ δ₂ p = 1 := by
  have hS := Real.smoothTransition.contDiff (n := ⊤)
  have hden (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ ∞ fun u : ℝ ↦
      (expNegInvGlue (u / δ) + expNegInvGlue (1 - u / δ))⁻¹ := by
    refine ContDiff.inv ?_ fun u ↦ (Real.smoothTransition.pos_denom _).ne'
    exact ((expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_id.div_const δ)).add
      ((expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_id.div_const δ)))
  refine ⟨⟨⟨?_, fun p ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩, ?_, ?_⟩, fun p ↦ ?_, fun p hp ↦ ?_⟩
  · exact (hS.comp ((contDiff_id.sub contDiff_const).div_const δ₁)).mul
      (hS.comp ((contDiff_const.sub contDiff_id).div_const δ₂))
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · by_contra hc
    apply hp
    rcases not_and_or.1 (show ¬ (lo ≤ p ∧ p ≤ hi) from hc) with h1 | h1
    · simp [plateau, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : p - lo ≤ 0) hδ₁.le)]
    · simp [plateau, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : hi - p ≤ 0) hδ₂.le)]
  · exact mul_pos (Real.smoothTransition.pos_of_pos (div_pos (by linarith [hp.1]) hδ₁))
      (Real.smoothTransition.pos_of_pos (div_pos (by linarith [hp.2]) hδ₂))
  · refine ⟨δ₁, hδ₁, fun u ↦ Real.smoothTransition ((hi - lo - u) / δ₂) *
      (expNegInvGlue (u / δ₁) + expNegInvGlue (1 - u / δ₁))⁻¹,
      (hS.comp ((contDiff_const.sub contDiff_id).div_const δ₂)).mul (hden δ₁ hδ₁), hi - lo,
      by linarith, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · exact mul_pos (Real.smoothTransition.pos_of_pos (div_pos (by linarith [hu.2]) hδ₂))
        (inv_pos.2 (Real.smoothTransition.pos_denom _))
    · simp only [plateau]
      rw [show lo + 1 * u - lo = u by ring, show hi - (lo + 1 * u) = hi - lo - u by ring,
        smoothTransition_div_eq hδ₁ hu.1]
      ring
  · refine ⟨δ₂, hδ₂, fun u ↦ Real.smoothTransition ((hi - lo - u) / δ₁) *
      (expNegInvGlue (u / δ₂) + expNegInvGlue (1 - u / δ₂))⁻¹,
      (hS.comp ((contDiff_const.sub contDiff_id).div_const δ₁)).mul (hden δ₂ hδ₂), hi - lo,
      by linarith, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · exact mul_pos (Real.smoothTransition.pos_of_pos (div_pos (by linarith [hu.2]) hδ₁))
        (inv_pos.2 (Real.smoothTransition.pos_denom _))
    · simp only [plateau]
      rw [show hi + -1 * u - lo = hi - lo - u by ring, show hi - (hi + -1 * u) = u by ring,
        smoothTransition_div_eq hδ₂ hu.1]
      ring
  · calc plateau lo hi δ₁ δ₂ p ≤ 1 * 1 :=
          mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp only [plateau]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
    · rw [le_div_iff₀ hδ₂]; linarith [hp.2]
    · rw [le_div_iff₀ hδ₁]; linarith [hp.1]

end HearSurface
