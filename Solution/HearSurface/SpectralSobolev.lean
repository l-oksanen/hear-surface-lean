module

public import Solution.HearSurface.HeatBound

/-!
# Spectral form of the leading energies

For a metric `b` with eigenbasis `e_i`, eigenvalues `λ_i`, and a smooth function `ρ` with
coefficients `c_i = ⟪e_i, ρ⟫`, the unweighted leading term of §11 is the spectral sum
`E_m(ρ) = ∑_i λ_i^m c_i²` (`hasSum_leadingEnergy`). For even `m` this is Parseval's identity for
`Δ^{m/2} ρ`, whose coefficients are `(-λ_i)^{m/2} c_i`; for odd `m` it is moreover Green's
identity `∫ |∇v|² = ⟪v, -Δ v⟫`.

With the uniform elliptic estimates of `Solution.HearSurface.HeatBound` this gives the uniform
equivalence of the spectral and the chart Sobolev norms on a compact set of metrics
(`exists_sobolevNorm_sq_le_spectral`, `exists_spectral_le_sobolevNorm_sq`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- The class in `L²` of a smooth function on `WithMetric b`. -/
abbrev smoothL2 (b : Metric Y) (u : C^∞⟮𝓡 2, WithMetric b; ℝ⟯) : L2 b :=
  SobolevH1.toLp (SobolevH1.ofSmooth u)

/-- The eigenvector `e_i` is the class of the eigenfunction. -/
theorem eigenvector_eq_smoothL2 (b : Metric Y) (i : ℕ) :
    eigenvector b i = smoothL2 b ((eigenbasis b).eigenfn i) :=
  ((eigenbasis b).toLp_fn i).symm

/-- **The coefficients of the Laplacian.** `⟪e_i, Δ u⟫ = -λ_i ⟪e_i, u⟫` for smooth `u`, by the
self-adjointness of the Laplacian. -/
theorem inner_eigenvector_laplace (b : Metric Y) (i : ℕ) (u : C^∞⟮𝓡 2, WithMetric b; ℝ⟯) :
    ⟪eigenvector b i, smoothL2 b (smoothLaplaceBeltrami (𝓡 2) (WithMetric b) u)⟫_ℝ =
      -eigenvalue b i * ⟪eigenvector b i, smoothL2 b u⟫_ℝ := by
  have hsa := (SobolevH1.isSelfAdjoint_negLaplacian (I := 𝓡 2) (M := WithMetric b)).isFormalAdjoint
  have h := hsa ⟨_, SobolevH1.toLp_ofSmooth_mem_domain_negLaplacian ((eigenbasis b).eigenfn i)⟩
    ⟨_, SobolevH1.toLp_ofSmooth_mem_domain_negLaplacian u⟩
  rw [SobolevH1.negLaplacian_toLp_ofSmooth, SobolevH1.negLaplacian_toLp_ofSmooth,
    (eigenbasis b).laplace_fn i] at h
  simp only [map_smul, inner_neg_left, inner_neg_right, real_inner_smul_left] at h
  rw [eigenvector_eq_smoothL2, ← eigenbasis_eigenvalue]
  linarith

/-- `⟪e_i, Δ^k u⟫ = (-λ_i)^k ⟪e_i, u⟫` for smooth `u`. -/
theorem inner_eigenvector_iterate_laplace (b : Metric Y) (i : ℕ) (k : ℕ)
    (u : C^∞⟮𝓡 2, WithMetric b; ℝ⟯) :
    ⟪eigenvector b i,
        smoothL2 b ((⇑(smoothLaplaceBeltrami (𝓡 2) (WithMetric b)))^[k] u)⟫_ℝ =
      (-eigenvalue b i) ^ k * ⟪eigenvector b i, smoothL2 b u⟫_ℝ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', inner_eigenvector_laplace, ih, pow_succ]
    ring

/-- `‖u‖²_{L²} = ∫ u²` for smooth `u`. -/
theorem inner_smoothL2_self (b : Metric Y) (u : C^∞⟮𝓡 2, WithMetric b; ℝ⟯) :
    ⟪smoothL2 b u, smoothL2 b u⟫_ℝ = ∫ x, u x ^ 2 ∂riemannianVolume (𝓡 2) (WithMetric b) := by
  rw [SobolevH1.inner_toLp_ofSmooth_right]
  refine integral_congr_ae ?_
  filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq u] with x hx
  rw [hx, sq]

/-- **Parseval's identity** in the eigenbasis: `∑_i ⟪e_i, v⟫ ⟪e_i, w⟫ = ⟪v, w⟫`. -/
theorem hasSum_inner_eigenvector (b : Metric Y) (v w : L2 b) :
    HasSum (fun i ↦ ⟪eigenvector b i, v⟫_ℝ * ⟪eigenvector b i, w⟫_ℝ) ⟪v, w⟫_ℝ := by
  convert (eigenbasis b).basis.hasSum_inner_mul_inner v w using 1
  funext i
  rw [real_inner_comm v]
  rfl

theorem neg_pow_sq (x : ℝ) (k : ℕ) : ((-x) ^ k) ^ 2 = x ^ (2 * k) := by
  rw [← pow_mul, mul_comm k 2, pow_mul, neg_sq, ← pow_mul]

/-- **The leading energy in the eigenbasis**: `E_m(ρ) = ∑_i λ_i^m ⟪e_i, ρ⟫²`. -/
theorem hasSum_leadingEnergy (b : Metric Y) (m : ℕ) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) :
    HasSum (fun i ↦ eigenvalue b i ^ m *
      ⟪eigenvector b i, smoothL2 b (toWithMetricFun b ρ)⟫_ℝ ^ 2) (leadingEnergy m b ρ) := by
  set u := toWithMetricFun b ρ
  set L := smoothLaplaceBeltrami (𝓡 2) (WithMetric b)
  set v := (⇑L)^[m / 2] u with hv
  set c := fun i ↦ ⟪eigenvector b i, smoothL2 b u⟫_ℝ
  have hcv : ∀ i, ⟪eigenvector b i, smoothL2 b v⟫_ℝ = (-eigenvalue b i) ^ (m / 2) * c i :=
    fun i ↦ inner_eigenvector_iterate_laplace b i (m / 2) u
  rcases Nat.even_or_odd m with hm | hm
  · have hE : leadingEnergy m b ρ = ⟪smoothL2 b v, smoothL2 b v⟫_ℝ := by
      rw [inner_smoothL2_self]
      simp only [leadingEnergy, leadingIntegrand, hm, ite_true]
      rfl
    rw [hE]
    convert hasSum_inner_eigenvector b (smoothL2 b v) (smoothL2 b v) using 1
    funext i
    rw [hcv]
    obtain ⟨k, rfl⟩ := hm
    have hk : (k + k) / 2 = k := by omega
    rw [hk]
    have : ((-eigenvalue b i) ^ k) ^ 2 = eigenvalue b i ^ (k + k) := by
      rw [neg_pow_sq, two_mul]
    rw [show (-eigenvalue b i) ^ k * c i * ((-eigenvalue b i) ^ k * c i) =
      ((-eigenvalue b i) ^ k) ^ 2 * c i ^ 2 by ring, this]
  · have hodd : ¬ Even m := Nat.not_even_iff_odd.2 hm
    set W := -smoothL2 b (L v)
    have hE : leadingEnergy m b ρ = ⟪W, smoothL2 b v⟫_ℝ := by
      have h1 := SobolevH1.dirichletForm_eq_inner_negLaplacian
        (SobolevH1.toLp_ofSmooth_mem_domain_negLaplacian v) (SobolevH1.ofSmooth v)
      rw [SobolevH1.negLaplacian_toLp_ofSmooth, SobolevH1.dirichletForm_ofSmooth] at h1
      rw [show W = -smoothL2 b (L v) from rfl, ← h1]
      simp only [leadingEnergy, leadingIntegrand, hodd, ite_false]
      rfl
    rw [hE]
    convert hasSum_inner_eigenvector b W (smoothL2 b v) using 1
    funext i
    have hW : ⟪eigenvector b i, W⟫_ℝ = eigenvalue b i * ⟪eigenvector b i, smoothL2 b v⟫_ℝ := by
      rw [inner_neg_right, inner_eigenvector_laplace]
      ring
    rw [hW, hcv]
    obtain ⟨k, rfl⟩ := hm
    have hk : (2 * k + 1) / 2 = k := by omega
    rw [hk]
    have : ((-eigenvalue b i) ^ k) ^ 2 = eigenvalue b i ^ (2 * k) := neg_pow_sq _ _
    rw [show eigenvalue b i * ((-eigenvalue b i) ^ k * c i) * ((-eigenvalue b i) ^ k * c i) =
      ((-eigenvalue b i) ^ k) ^ 2 * eigenvalue b i * c i ^ 2 by ring, this, pow_succ]

/-- `E_0(ρ) = ‖ρ‖²_{L²}`. -/
theorem leadingEnergy_zero (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) :
    leadingEnergy 0 b ρ =
      ∫ x, toWithMetricFun b ρ x ^ 2 ∂riemannianVolume (𝓡 2) (WithMetric b) := by
  simp [leadingEnergy, leadingIntegrand]

theorem pow_add_one_le_two_mul_one_add_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ m + 1 ≤ 2 * (1 + x) ^ m := by
  have h1 : x ^ m ≤ (1 + x) ^ m := pow_le_pow_left₀ hx (by linarith) m
  have h2 : 1 ≤ (1 + x) ^ m := one_le_pow₀ (by linarith)
  linarith

theorem one_add_pow_le_two_pow_mul {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (1 + x) ^ m ≤ 2 ^ m * (1 + x ^ m) := by
  rcases le_total x 1 with h | h
  · have h1 : (1 + x) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
    have h2 : 0 ≤ 2 ^ m * x ^ m := by positivity
    nlinarith
  · have h1 : (1 + x) ^ m ≤ (2 * x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
    rw [mul_pow] at h1
    have h2 : (0 : ℝ) ≤ 2 ^ m := by positivity
    nlinarith

/-- The spectral Sobolev sum `∑_i (1 + λ_i)^m ⟪e_i, ρ⟫²` of a smooth function converges, and it is
at most `2^m (E_0(ρ) + E_m(ρ))`. -/
theorem summable_spectral (b : Metric Y) (m : ℕ) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) :
    Summable (fun i ↦ (1 + eigenvalue b i) ^ m *
      ⟪eigenvector b i, smoothL2 b (toWithMetricFun b ρ)⟫_ℝ ^ 2) ∧
    ∑' i, (1 + eigenvalue b i) ^ m * ⟪eigenvector b i, smoothL2 b (toWithMetricFun b ρ)⟫_ℝ ^ 2 ≤
      2 ^ m * (leadingEnergy 0 b ρ + leadingEnergy m b ρ) := by
  set c := fun i ↦ ⟪eigenvector b i, smoothL2 b (toWithMetricFun b ρ)⟫_ℝ
  have h0 := hasSum_leadingEnergy b 0 ρ
  have hm := hasSum_leadingEnergy b m ρ
  simp only [pow_zero, one_mul] at h0
  have hsum := (h0.add hm).mul_left (2 ^ m)
  have hle : ∀ i, (1 + eigenvalue b i) ^ m * c i ^ 2 ≤
      2 ^ m * (c i ^ 2 + eigenvalue b i ^ m * c i ^ 2) := fun i ↦ by
    have := one_add_pow_le_two_pow_mul (eigenvalue_nonneg b i) m
    have hc := sq_nonneg (c i)
    nlinarith
  have hnn : ∀ i, 0 ≤ (1 + eigenvalue b i) ^ m * c i ^ 2 := fun i ↦
    mul_nonneg (pow_nonneg (by linarith [eigenvalue_nonneg b i]) _) (sq_nonneg _)
  have hS : Summable fun i ↦ (1 + eigenvalue b i) ^ m * c i ^ 2 :=
    Summable.of_nonneg_of_le hnn hle hsum.summable
  exact ⟨hS, (hS.tsum_le_tsum hle hsum.summable).trans_eq hsum.tsum_eq⟩

/-- `E_0(ρ) + E_m(ρ) ≤ 2 ∑_i (1 + λ_i)^m ⟪e_i, ρ⟫²`. -/
theorem leadingEnergy_add_le_spectral (b : Metric Y) (m : ℕ) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) :
    leadingEnergy m b ρ + leadingEnergy 0 b ρ ≤
      2 * ∑' i, (1 + eigenvalue b i) ^ m *
        ⟪eigenvector b i, smoothL2 b (toWithMetricFun b ρ)⟫_ℝ ^ 2 := by
  set c := fun i ↦ ⟪eigenvector b i, smoothL2 b (toWithMetricFun b ρ)⟫_ℝ
  have h0 := hasSum_leadingEnergy b 0 ρ
  have hm := hasSum_leadingEnergy b m ρ
  simp only [pow_zero, one_mul] at h0
  have hS := ((summable_spectral b m ρ).1).mul_left 2
  rw [← hm.tsum_eq, ← h0.tsum_eq, ← hm.summable.tsum_add h0.summable, ← tsum_mul_left]
  refine hm.summable.add h0.summable |>.tsum_le_tsum (fun i ↦ ?_) hS
  have := pow_add_one_le_two_mul_one_add_pow (eigenvalue_nonneg b i) m
  have hc := sq_nonneg (c i)
  nlinarith

/-- **Uniform equivalence of the Sobolev norms, the lower bound.** On a compact set `𝒦` of
metrics, `‖ρ‖²_{H^m} ≤ C ∑_i (1 + λ_i)^m ⟪e_i, ρ⟫²` for every `b ∈ 𝒦` and smooth `ρ`. -/
theorem exists_sobolevNorm_sq_le_spectral {K : Set (Metric Y)} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ, ∀ b ∈ K, ∀ ρ : C^∞⟮𝓡 2, Y; ℝ⟯, sobolevNorm m ρ ^ 2 ≤
      C * ∑' i, (1 + eigenvalue b i) ^ m *
        ⟪eigenvector b i, smoothL2 b (toWithMetricFun b ρ)⟫_ℝ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_sobolevNorm_sq_le_leadingEnergy hK m
  refine ⟨2 * |C|, fun b hb ρ ↦ ?_⟩
  have h1 := hC b hb ρ
  rw [← leadingEnergy_zero] at h1
  have h2 := leadingEnergy_add_le_spectral b m ρ
  have h3 : 0 ≤ leadingEnergy m b ρ + leadingEnergy 0 b ρ :=
    add_nonneg (leadingEnergy_nonneg _ _ _) (leadingEnergy_nonneg _ _ _)
  calc sobolevNorm m ρ ^ 2 ≤ |C| * (leadingEnergy m b ρ + leadingEnergy 0 b ρ) :=
        h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h3)
    _ ≤ |C| * (2 * _) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = _ := by ring

/-- **Uniform equivalence of the Sobolev norms, the upper bound.** On a compact set `𝒦` of
metrics, the sum `∑_i (1 + λ_i)^m ⟪e_i, ρ⟫²` converges and is at most `C ‖ρ‖²_{H^m}` for every
`b ∈ 𝒦` and smooth `ρ`. -/
theorem exists_spectral_le_sobolevNorm_sq {K : Set (Metric Y)} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ, ∀ b ∈ K, ∀ ρ : C^∞⟮𝓡 2, Y; ℝ⟯,
      Summable (fun i ↦ (1 + eigenvalue b i) ^ m *
        ⟪eigenvector b i, smoothL2 b (toWithMetricFun b ρ)⟫_ℝ ^ 2) ∧
      ∑' i, (1 + eigenvalue b i) ^ m *
        ⟪eigenvector b i, smoothL2 b (toWithMetricFun b ρ)⟫_ℝ ^ 2 ≤ C * sobolevNorm m ρ ^ 2 := by
  obtain ⟨C0, hC0⟩ := exists_leadingEnergy_le_sobolevNorm_sq hK 0
  obtain ⟨Cm, hCm⟩ := exists_leadingEnergy_le_sobolevNorm_sq hK m
  refine ⟨2 ^ m * (|C0| + |Cm|), fun b hb ρ ↦ ⟨(summable_spectral b m ρ).1, ?_⟩⟩
  have hs := sq_nonneg (sobolevNorm m ρ)
  have h0 : leadingEnergy 0 b ρ ≤ |C0| * sobolevNorm m ρ ^ 2 := by
    refine (hC0 b hb ρ).trans ?_
    calc C0 * sobolevNorm 0 ρ ^ 2 ≤ |C0| * sobolevNorm 0 ρ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |C0| * sobolevNorm m ρ ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sobolevNorm_nonneg _ _) (sobolevNorm_mono (Nat.zero_le m) ρ) 2)
          (abs_nonneg _)
  have hm : leadingEnergy m b ρ ≤ |Cm| * sobolevNorm m ρ ^ 2 :=
    (hCm b hb ρ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hs)
  refine (summable_spectral b m ρ).2.trans ?_
  have h2 : (0 : ℝ) ≤ 2 ^ m := by positivity
  calc 2 ^ m * (leadingEnergy 0 b ρ + leadingEnergy m b ρ)
      ≤ 2 ^ m * (|C0| * sobolevNorm m ρ ^ 2 + |Cm| * sobolevNorm m ρ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 hm) h2
    _ = _ := by ring

end HearSurface
