module

public import Solution.HearSurface.Kernels.Feynman
public import Solution.HearSurface.Kernels.CyclicMatrix
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Traces of generalized eigenvalue problems

For matrices `A`, `V` and the pencil `ζ B(t) - A`, `B(t) = 1 + t V`, this module computes the
derivatives in `t` of `∑_i g(λ_i(t))`, where `λ_i(t)` are the generalized eigenvalues
`A u = λ B(t) u` and `g` is an entire function. This is Step 2 of the proof of Lemma 26.

* `IsGenDiag A B lam T`: the columns of `T` are a `B`-orthonormal basis of generalized
  eigenvectors, with the eigenvalues `lam`.
* `hasDerivAt_pencilTrace`: the first derivative.
* `hasDerivAt_pencilCycle`: the higher derivatives.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Generalized diagonalization -/

/-- `T` diagonalizes the pair `(A, B)`: `Tᴴ B T = 1` and `Tᴴ A T = diag(λ)`. -/
structure IsGenDiag (A B : Matrix ι ι ℂ) (lam : ι → ℝ) (T : Matrix ι ι ℂ) : Prop where
  mass : Tᴴ * B * T = 1
  energy : Tᴴ * A * T = diagonal fun i ↦ (lam i : ℂ)

/-- The resolvent of the pencil in the generalized eigenbasis. -/
theorem IsGenDiag.mul_eq_one {A B : Matrix ι ι ℂ} {lam : ι → ℝ} {T : Matrix ι ι ℂ}
    (hT : IsGenDiag A B lam T) {ζ : ℂ} (hζ : ∀ i, ζ - lam i ≠ 0) :
    (ζ • B - A) * (T * diagonal (fun i ↦ (ζ - lam i)⁻¹) * Tᴴ) = 1 := by
  have h1 : T * (Tᴴ * B) = 1 := mul_eq_one_comm.1 hT.mass
  have h2 : B * T * Tᴴ = 1 := by
    have h3 : Tᴴ * (B * T) = 1 := by rw [← Matrix.mul_assoc]; exact hT.mass
    exact mul_eq_one_comm.1 h3
  have h4 : Tᴴ * (ζ • B - A) * T = diagonal fun i ↦ ζ - lam i := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hT.mass, hT.energy,
      ← diagonal_one, ← diagonal_smul, diagonal_sub]
    congr 1; funext i; simp
  calc (ζ • B - A) * (T * diagonal (fun i ↦ (ζ - lam i)⁻¹) * Tᴴ)
      = (B * T * Tᴴ) * ((ζ • B - A) * (T * diagonal (fun i ↦ (ζ - lam i)⁻¹) * Tᴴ)) := by
        rw [h2, Matrix.one_mul]
    _ = B * T * ((Tᴴ * (ζ • B - A) * T) * diagonal (fun i ↦ (ζ - lam i)⁻¹)) * Tᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [h4, diagonal_mul_diagonal]
        simp only [mul_inv_cancel₀ (hζ _), diagonal_one, Matrix.mul_one, h2]

theorem IsGenDiag.isUnit {A B : Matrix ι ι ℂ} {lam : ι → ℝ} {T : Matrix ι ι ℂ}
    (hT : IsGenDiag A B lam T) {ζ : ℂ} (hζ : ∀ i, ζ - lam i ≠ 0) : IsUnit (ζ • B - A) :=
  IsUnit.of_mul_eq_one _ (hT.mul_eq_one hζ)

theorem IsGenDiag.inv_eq {A B : Matrix ι ι ℂ} {lam : ι → ℝ} {T : Matrix ι ι ℂ}
    (hT : IsGenDiag A B lam T) {ζ : ℂ} (hζ : ∀ i, ζ - lam i ≠ 0) :
    (ζ • B - A)⁻¹ = T * diagonal (fun i ↦ (ζ - lam i)⁻¹) * Tᴴ :=
  Matrix.inv_eq_right_inv (hT.mul_eq_one hζ)

/-- The trace of the resolvent against the mass matrix. -/
theorem IsGenDiag.trace_inv_mul {A B : Matrix ι ι ℂ} {lam : ι → ℝ} {T : Matrix ι ι ℂ}
    (hT : IsGenDiag A B lam T) {ζ : ℂ} (hζ : ∀ i, ζ - lam i ≠ 0) :
    ((ζ • B - A)⁻¹ * B).trace = ∑ i, (ζ - lam i)⁻¹ := by
  rw [hT.inv_eq hζ, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hT.mass,
    Matrix.one_mul, trace_diagonal]

/-- The cyclic traces of the resolvent in the generalized eigenbasis. -/
theorem IsGenDiag.trace_pow {A B : Matrix ι ι ℂ} {lam : ι → ℝ} {T : Matrix ι ι ℂ}
    (hT : IsGenDiag A B lam T) (V : Matrix ι ι ℂ) {ζ : ℂ} (hζ : ∀ i, ζ - lam i ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    ((V * (ζ • B - A)⁻¹) ^ k).trace =
      ∑ i : Fin k → ι, (∏ j, (ζ - lam (i j))⁻¹) *
        ∏ j, (Tᴴ * V * T) (i j) (i (finRotate k j)) := by
  set D : Matrix ι ι ℂ := diagonal fun i ↦ (ζ - lam i)⁻¹
  have h1 : ∀ k : ℕ, (V * (ζ • B - A)⁻¹) ^ (k + 1) = V * T * (D * (Tᴴ * V * T)) ^ k * D * Tᴴ := by
    intro k
    induction k with
    | zero => rw [hT.inv_eq hζ]; simp [D, Matrix.mul_assoc]
    | succ k ih =>
      rw [pow_succ, ih, hT.inv_eq hζ, pow_succ]
      simp only [D, Matrix.mul_assoc]
  have h2 : ((V * (ζ • B - A)⁻¹) ^ k).trace = ((D * (Tᴴ * V * T)) ^ k).trace := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [h1, Matrix.trace_mul_comm, pow_succ' (D * (Tᴴ * V * T)), ← Matrix.mul_assoc,
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h3 : (List.ofFn fun _ : Fin k ↦ D * (Tᴴ * V * T)).prod = (D * (Tᴴ * V * T)) ^ k := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [h2, ← h3, ← sum_cycle_eq_trace hk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [D, diagonal_mul]

/-! ### Differentiation of contour integrals in a parameter -/

theorem hasDerivAt_circleIntegral_param {f : ℂ × ℂ → ℂ} {f' : ℂ → ℂ} {τ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, AnalyticAt ℂ f (τ, ζ))
    (hf' : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, HasDerivAt (fun q ↦ f (q, ζ)) (f' ζ) τ) :
    HasDerivAt (fun q ↦ ∮ ζ in C(0, R), f (q, ζ)) (∮ ζ in C(0, R), f' ζ) τ := by
  have hR' : |R| = R := abs_of_pos hR
  have h := (TauCeti.hasFDerivAt_circleIntegral (p := τ) (c := 0) (R := R) (f := f)
    (by rwa [hR'])).hasDerivAt
  convert h using 1
  have hci : IntervalIntegrable (fun θ ↦ deriv (circleMap 0 R) θ •
      ((fderiv ℂ f (τ, circleMap 0 R θ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ))) volume 0
        (2 * Real.pi) := by
    have hdc : Continuous (deriv (circleMap 0 R)) := by
      rw [show deriv (circleMap 0 R) = fun θ ↦ circleMap 0 R θ * Complex.I from
        funext fun θ ↦ by simp [deriv_circleMap]]
      fun_prop
    refine Continuous.intervalIntegrable (hdc.smul ?_) _ _
    refine Continuous.clm_comp ?_ continuous_const
    refine continuous_iff_continuousAt.2 fun θ ↦ ?_
    have hmem : circleMap 0 R θ ∈ Metric.sphere (0 : ℂ) R := circleMap_mem_sphere 0 hR.le θ
    exact ContinuousAt.comp (f := fun θ ↦ (τ, circleMap 0 R θ)) (g := fderiv ℂ f)
      ((hf _ hmem).fderiv.continuousAt) (by fun_prop)
  rw [circleIntegral, circleIntegral, ContinuousLinearMap.intervalIntegral_apply hci]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmem : circleMap 0 R θ ∈ Metric.sphere (0 : ℂ) R := circleMap_mem_sphere 0 hR.le θ
  have h1 : HasDerivAt (fun q : ℂ ↦ (q, circleMap 0 R θ)) ((1 : ℂ), (0 : ℂ)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ _)
  have h2 := (hf _ hmem).differentiableAt.hasFDerivAt.comp_hasDerivAt τ h1
  show _ = deriv (circleMap 0 R) θ • (fderiv ℂ f (τ, circleMap 0 R θ)) (1, 0)
  rw [← (hf' _ hmem).unique h2]

/-! ### The resolvent of the pencil -/

/-- The pencil `ζ (1 + τ V) - A`. -/
def pencil (A V : Matrix ι ι ℂ) (p : ℂ × ℂ) : Matrix ι ι ℂ :=
  p.2 • (1 + p.1 • V) - A

theorem analyticAt_pencil_inv {A V : Matrix ι ι ℂ} {p : ℂ × ℂ} (hp : IsUnit (pencil A V p)) :
    AnalyticAt ℂ (fun p ↦ (pencil A V p)⁻¹) p := by
  obtain ⟨u, hu⟩ := hp
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  have h1 : AnalyticAt ℂ (pencil A V) p := by
    unfold pencil
    exact (analyticAt_snd.smul (analyticAt_const.add (analyticAt_fst.smul analyticAt_const))).sub
      analyticAt_const
  have h2 := analyticAt_inverse (𝕜 := ℂ) u
  rw [hu] at h2
  exact h2.comp h1

theorem analyticAt_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix ι ι ℂ} {p : E} (hM : AnalyticAt ℂ M p) :
    AnalyticAt ℂ (fun p ↦ (M p).trace) p :=
  ((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℂ ℂ)).analyticAt _).comp hM

theorem HasDerivAt.matrix_trace {M : ℂ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ} {τ : ℂ}
    (hM : HasDerivAt M M' τ) : HasDerivAt (fun p ↦ (M p).trace) M'.trace τ :=
  (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℂ ℂ)).hasFDerivAt.comp_hasDerivAt τ hM

/-- The derivative of the inverse of a matrix. -/
theorem hasDerivAt_matrix_inv {M : ℂ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ} {τ : ℂ}
    (hM : HasDerivAt M M' τ) (hu : IsUnit (M τ)) :
    HasDerivAt (fun p ↦ (M p)⁻¹) (-((M τ)⁻¹ * M' * (M τ)⁻¹)) τ := by
  obtain ⟨u, hu⟩ := hu
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℂ) u
  rw [hu] at h2
  refine (h2.comp_hasDerivAt τ hM).congr_deriv ?_
  simp [← hu]

/-- The derivative of the resolvent in the parameter. -/
theorem hasDerivAt_pencil_inv_fst {A V : Matrix ι ι ℂ} {τ ζ : ℂ} (hp : IsUnit (pencil A V (τ, ζ))) :
    HasDerivAt (fun q ↦ (pencil A V (q, ζ))⁻¹)
      (-ζ • ((pencil A V (τ, ζ))⁻¹ * V * (pencil A V (τ, ζ))⁻¹)) τ := by
  have h1 : HasDerivAt (fun q ↦ pencil A V (q, ζ)) (ζ • V) τ := by
    unfold pencil
    have := ((((hasDerivAt_id τ).smul_const V).const_add 1).const_smul ζ).sub_const A
    simpa using this
  refine (hasDerivAt_matrix_inv h1 hp).congr_deriv ?_
  simp

/-- The derivative of the resolvent in the spectral variable. -/
theorem hasDerivAt_pencil_inv_snd {A V : Matrix ι ι ℂ} {τ ζ : ℂ} (hp : IsUnit (pencil A V (τ, ζ))) :
    HasDerivAt (fun ζ ↦ (pencil A V (τ, ζ))⁻¹)
      (-((pencil A V (τ, ζ))⁻¹ * (1 + τ • V) * (pencil A V (τ, ζ))⁻¹)) ζ := by
  have h1 : HasDerivAt (fun ζ ↦ pencil A V (τ, ζ)) (1 + τ • V) ζ := by
    unfold pencil
    have := ((hasDerivAt_id ζ).smul_const (1 + τ • V)).sub_const A
    simpa using this
  exact hasDerivAt_matrix_inv h1 hp

/-- The derivative of the powers of `V S`. -/
theorem hasDerivAt_pencil_pow {A V : Matrix ι ι ℂ} {τ ζ : ℂ} (hp : IsUnit (pencil A V (τ, ζ)))
    (k : ℕ) :
    HasDerivAt (fun q ↦ (V * (pencil A V (q, ζ))⁻¹) ^ k)
      (-(k * ζ) • (V * (pencil A V (τ, ζ))⁻¹) ^ (k + 1)) τ := by
  have h1 : HasDerivAt (fun q ↦ V * (pencil A V (q, ζ))⁻¹)
      (-ζ • (V * (pencil A V (τ, ζ))⁻¹) ^ 2) τ := by
    refine ((hasDerivAt_pencil_inv_fst hp).const_mul V).congr_deriv ?_
    rw [Matrix.mul_smul, pow_two]
    simp only [Matrix.mul_assoc]
  induction k with
  | zero => simpa using hasDerivAt_const τ (1 : Matrix ι ι ℂ)
  | succ k ih =>
    simp only [pow_succ _ k]
    refine (ih.mul h1).congr_deriv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← pow_add, ← add_smul]
    congr 1
    push_cast; ring

/-! ### The derivatives of the trace -/

/-- The contour integral `(2πi)⁻¹ ∮ G(ζ) Tr((V S_ζ(τ))^k) dζ`. -/
def pencilCycle (A V : Matrix ι ι ℂ) (R : ℝ) (G : ℂ → ℂ) (k : ℕ) (τ : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∮ ζ in C(0, R), G ζ * ((V * (pencil A V (τ, ζ))⁻¹) ^ k).trace

/-- **Higher derivatives.** The derivative of the contour integral of order `k` is `-k` times the
integral of order `k + 1` with one more factor `ζ`. -/
theorem hasDerivAt_pencilCycle {A V : Matrix ι ι ℂ} {R : ℝ} (hR : 0 < R) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {τ : ℂ}
    (hu : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, IsUnit (pencil A V (τ, ζ))) (k : ℕ) :
    HasDerivAt (pencilCycle A V R G k)
      (-k * pencilCycle A V R (fun ζ ↦ ζ * G ζ) (k + 1) τ) τ := by
  have h := hasDerivAt_circleIntegral_param (τ := τ) hR
    (f := fun p ↦ G p.2 * ((V * (pencil A V p)⁻¹) ^ k).trace)
    (f' := fun ζ ↦ G ζ * (-(k * ζ) * ((V * (pencil A V (τ, ζ))⁻¹) ^ (k + 1)).trace))
    (fun ζ hζ ↦ ((hG.analyticAt _).comp analyticAt_snd).mul
      (analyticAt_trace ((analyticAt_const.mul (analyticAt_pencil_inv (hu ζ hζ))).pow k)))
    (fun ζ hζ ↦ by
      have := HasDerivAt.matrix_trace (hasDerivAt_pencil_pow (hu ζ hζ) k)
      rw [Matrix.trace_smul, smul_eq_mul] at this
      exact this.const_mul (G ζ))
  refine (h.const_mul (2 * Real.pi * Complex.I)⁻¹).congr_deriv ?_
  rw [pencilCycle, mul_left_comm (-(k : ℂ)), ← circleIntegral.integral_const_mul (-(k : ℂ))]
  congr 2
  funext ζ
  ring

/-- The contour integral `(2πi)⁻¹ ∮ g(ζ) Tr(S_ζ(τ) B(τ)) dζ`. -/
def pencilTrace (A V : Matrix ι ι ℂ) (R : ℝ) (g : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∮ ζ in C(0, R), g ζ * ((pencil A V (τ, ζ))⁻¹ * (1 + τ • V)).trace

/-- **The first derivative.** -/
theorem hasDerivAt_pencilTrace {A V : Matrix ι ι ℂ} {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {τ : ℂ}
    (hu : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, IsUnit (pencil A V (τ, ζ))) :
    HasDerivAt (pencilTrace A V R g) (-pencilCycle A V R (fun ζ ↦ ζ * deriv g ζ) 1 τ) τ := by
  set S : ℂ → Matrix ι ι ℂ := fun ζ ↦ (pencil A V (τ, ζ))⁻¹
  set B : Matrix ι ι ℂ := 1 + τ • V
  set φ : ℂ → ℂ := fun ζ ↦ (V * S ζ).trace - ζ * (S ζ * V * S ζ * B).trace
  have h := hasDerivAt_circleIntegral_param (τ := τ) hR
    (f := fun p ↦ g p.2 * ((pencil A V p)⁻¹ * (1 + p.1 • V)).trace) (f' := fun ζ ↦ g ζ * φ ζ)
    (fun ζ hζ ↦ ((hg.analyticAt _).comp analyticAt_snd).mul
      (analyticAt_trace ((analyticAt_pencil_inv (hu ζ hζ)).mul
        (analyticAt_const.add (analyticAt_fst.smul analyticAt_const)))))
    (fun ζ hζ ↦ by
      have h1 : HasDerivAt (fun q : ℂ ↦ (1 : Matrix ι ι ℂ) + q • V) V τ := by
        simpa using ((hasDerivAt_id τ).smul_const V).const_add (1 : Matrix ι ι ℂ)
      have := HasDerivAt.matrix_trace ((hasDerivAt_pencil_inv_fst (hu ζ hζ)).mul h1)
      refine (this.const_mul (g ζ)).congr_deriv ?_
      simp only [φ, S, B]
      rw [Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm _ V]
      ring)
  -- integration by parts on the circle
  have hpart : (∮ ζ in C(0, R), (g ζ * φ ζ + ζ * deriv g ζ * (V * S ζ).trace)) = 0 := by
    refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
      (f := fun ζ ↦ g ζ * (ζ * (V * S ζ).trace)) hR.le fun ζ hζ ↦ ?_
    have h1 := HasDerivAt.matrix_trace ((hasDerivAt_pencil_inv_snd (hu ζ hζ)).const_mul V)
    refine (((hg ζ).hasDerivAt.mul ((hasDerivAt_id ζ).mul h1)).congr_deriv ?_).hasDerivWithinAt
    have h2 : (V * -(S ζ * B * S ζ)).trace = -(S ζ * V * S ζ * B).trace := by
      rw [Matrix.mul_neg, Matrix.trace_neg, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simp only [id, one_mul]
    rw [show (V * -((pencil A V (τ, ζ))⁻¹ * (1 + τ • V) * (pencil A V (τ, ζ))⁻¹)).trace =
      -(S ζ * V * S ζ * B).trace from h2]
    simp only [φ, S, Pi.mul_apply, id]
    ring
  have hSc : ContinuousOn S (Metric.sphere 0 R) := fun ζ hζ ↦
    (hasDerivAt_pencil_inv_snd (hu ζ hζ)).continuousAt.continuousWithinAt
  have htc : Continuous (Matrix.trace : Matrix ι ι ℂ → ℂ) :=
    (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℂ ℂ)).continuous
  have hVS : ContinuousOn (fun ζ ↦ (V * S ζ).trace) (Metric.sphere 0 R) :=
    htc.comp_continuousOn (continuousOn_const.mul hSc)
  have hi1 : CircleIntegrable (fun ζ ↦ g ζ * φ ζ) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le (hg.continuous.continuousOn.mul (hVS.sub
      (continuousOn_id.mul (htc.comp_continuousOn ?_))))
    exact ((hSc.mul continuousOn_const).mul hSc).mul continuousOn_const
  have hi2 : CircleIntegrable (fun ζ ↦ ζ * deriv g ζ * (V * S ζ).trace) 0 R :=
    ContinuousOn.circleIntegrable hR.le ((continuousOn_id.mul
      ((hg.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn).mul hVS)
  rw [circleIntegral.integral_add hi1 hi2] at hpart
  refine (h.const_mul (2 * Real.pi * Complex.I)⁻¹).congr_deriv ?_
  rw [eq_neg_of_add_eq_zero_left hpart, pencilCycle]
  simp only [pow_one, S]
  ring

/-! ### The formulas in the generalized eigenbasis -/

theorem two_pi_I_ne_zero' : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero

omit [Fintype ι] [DecidableEq ι] in
theorem sub_lam_ne_zero {lam : ι → ℝ} {R : ℝ} (hlam : ∀ i, |lam i| < R) {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) R) (i : ι) : ζ - lam i ≠ 0 :=
  sub_ofReal_ne_zero le_rfl (by rw [mem_sphere_zero_iff_norm.1 hζ]; exact hlam i)

/-- The trace is the sum over the generalized eigenvalues. -/
theorem pencilTrace_eq_sum {A V : Matrix ι ι ℂ} {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {t : ℂ} {lam : ι → ℝ} {T : Matrix ι ι ℂ}
    (hT : IsGenDiag A (1 + t • V) lam T) (hlam : ∀ i, |lam i| < R) :
    pencilTrace A V R g t = ∑ i, g (lam i) := by
  have h1 : (∮ ζ in C(0, R), g ζ * ((pencil A V (t, ζ))⁻¹ * (1 + t • V)).trace) =
      ∮ ζ in C(0, R), ∑ i, g ζ * (ζ - lam i)⁻¹ := by
    refine circleIntegral.integral_congr hR.le fun ζ hζ ↦ ?_
    simp only [pencil]
    rw [hT.trace_inv_mul (sub_lam_ne_zero hlam hζ), Finset.mul_sum]
  have h2 : ∀ i, (∮ ζ in C(0, R), g ζ * (ζ - lam i)⁻¹) = 2 * Real.pi * Complex.I * g (lam i) := by
    intro i
    have := circleIntegral_prod_inv_eq_divDiff hg (k := 1) le_rfl (fun _ ↦ lam i) (R := R)
      fun _ ↦ hlam i
    simp only [Finset.univ_unique, Finset.prod_singleton] at this
    rw [this]
    congr 1
    have hset : simplexChart 0 = univ := by ext s; simp [simplexChart]
    have hsp : ∀ s : Fin 0 → ℝ, simplexPoint (k := 1) s 0 = 1 := fun s ↦ by
      simpa using sum_simplexPoint' (n := 0) s
    rw [divDiff, simplexIntegral]
    show ∫ s in simplexChart 0, _ = _
    rw [hset, Measure.restrict_univ, volume_pi, Measure.pi_of_empty _ 0, integral_dirac]
    simp [hsp]
  rw [pencilTrace, h1, circleIntegral.integral_fun_sum]
  · simp only [h2]
    rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero', one_mul]
  · intro i _
    refine ContinuousOn.circleIntegrable hR.le (hg.continuous.continuousOn.mul
      (ContinuousOn.inv₀ (by fun_prop) fun ζ hζ ↦ sub_lam_ne_zero hlam hζ i))

/-- The contour integrals are cyclic sums of divided differences. -/
theorem pencilCycle_eq_sum {A V : Matrix ι ι ℂ} {R : ℝ} (hR : 0 < R) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {t : ℂ} {lam : ι → ℝ} {T : Matrix ι ι ℂ}
    (hT : IsGenDiag A (1 + t • V) lam T) (hlam : ∀ i, |lam i| < R) {k : ℕ} (hk : 1 ≤ k) :
    pencilCycle A V R G k t = ∑ i : Fin k → ι, divDiff (fun y : ℝ ↦ G y) (fun j ↦ lam (i j)) *
      ∏ j, (Tᴴ * V * T) (i j) (i (finRotate k j)) := by
  have h1 : (∮ ζ in C(0, R), G ζ * ((V * (pencil A V (t, ζ))⁻¹) ^ k).trace) =
      ∮ ζ in C(0, R), ∑ i : Fin k → ι, (∏ j, (Tᴴ * V * T) (i j) (i (finRotate k j))) *
        (G ζ * ∏ j, (ζ - lam (i j))⁻¹) := by
    refine circleIntegral.integral_congr hR.le fun ζ hζ ↦ ?_
    simp only [pencil]
    rw [hT.trace_pow V (sub_lam_ne_zero hlam hζ) hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [pencilCycle, h1, circleIntegral.integral_fun_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [circleIntegral.integral_const_mul,
      circleIntegral_prod_inv_eq_divDiff hG hk (fun j ↦ lam (i j)) fun j ↦ hlam _]
    have := two_pi_I_ne_zero'
    field_simp
  · intro i _
    refine ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul
      (hG.continuous.continuousOn.mul (continuousOn_finsetProd _ fun j _ ↦
        ContinuousOn.inv₀ (by fun_prop) fun ζ hζ ↦ sub_lam_ne_zero hlam hζ _)))

end HearSurface
