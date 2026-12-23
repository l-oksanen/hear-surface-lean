module

public import Solution.HearSurface.Kernels.Pencil

/-!
# Generalized diagonalization of real symmetric matrices and the min–max principle

For a real symmetric matrix `A` and a positive definite matrix `B` there is a real matrix `T`
with `Tᵀ B T = 1` and `Tᵀ A T = diag(λ)`, with nondecreasing `λ` (`exists_isRealGenDiag`). The
eigenvalues satisfy the min–max principle (`IsRealGenDiag.le_of_injective`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-- The quadratic form `xᵀ A x`. -/
def quad (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

/-- `T` diagonalizes the pair `(A, B)` of real matrices: `Tᵀ B T = 1` and `Tᵀ A T = diag(λ)`,
with nondecreasing `λ`. -/
structure IsRealGenDiag (A B : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ)
    (T : Matrix (Fin N) (Fin N) ℝ) : Prop where
  mono : Monotone lam
  mass : Tᵀ * B * T = 1
  energy : Tᵀ * A * T = diagonal lam

theorem exists_orthogonal_diagonal {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin N) (Fin N) ℝ) (e : Fin N → ℝ), Uᵀ * U = 1 ∧ Uᵀ * A * U = diagonal e := by
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    exact this

theorem quad_mulVec (A T : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    quad A (T *ᵥ y) = quad (Tᵀ * A * T) y := by
  simp only [quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem quad_diagonal (e y : Fin N → ℝ) : quad (diagonal e) y = ∑ i, e i * y i ^ 2 := by
  simp only [quad, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem quad_one (y : Fin N → ℝ) : quad (1 : Matrix (Fin N) (Fin N) ℝ) y = ∑ i, y i ^ 2 := by
  rw [← diagonal_one, quad_diagonal]; simp

/-- **Generalized diagonalization.** -/
theorem exists_isRealGenDiag {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hpos : ∀ x, x ≠ 0 → 0 < quad B x) :
    ∃ lam T, IsRealGenDiag A B lam T := by
  obtain ⟨U, β, hU, hUB⟩ := exists_orthogonal_diagonal hB
  have hβ : ∀ i, 0 < β i := by
    intro i
    have h1 : U *ᵥ Pi.single i 1 ≠ 0 := by
      intro h
      have h2 : (Uᵀ * U) *ᵥ Pi.single i 1 = 0 := by rw [← mulVec_mulVec, h, mulVec_zero]
      rw [hU, one_mulVec] at h2
      simpa using congrFun h2 i
    have h2 := hpos _ h1
    rw [quad_mulVec, hUB, quad_diagonal, Finset.sum_eq_single i] at h2
    · simpa using h2
    · intro j _ hj; simp [hj]
    · simp
  set P := U * diagonal fun i ↦ (√(β i))⁻¹ with hP
  have hPB : Pᵀ * B * P = 1 := by
    have : Pᵀ * B * P = diagonal (fun i ↦ (√(β i))⁻¹) * (Uᵀ * B * U) *
        diagonal fun i ↦ (√(β i))⁻¹ := by
      rw [hP, transpose_mul, diagonal_transpose]; simp only [Matrix.mul_assoc]
    rw [this, hUB, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    have h1 := Real.sqrt_pos.2 (hβ i)
    have h2 := Real.mul_self_sqrt (hβ i).le
    field_simp
    nlinarith
  have hH : (Pᵀ * A * P).IsHermitian := by
    have := isHermitian_conjTranspose_mul_mul P hA
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨Q, e, hQ, hQe⟩ := exists_orthogonal_diagonal hH
  set σ := Tuple.sort e
  refine ⟨e ∘ σ, (P * Q).submatrix id σ, Tuple.monotone_sort e, ?_, ?_⟩
  · have : ((P * Q).submatrix id σ)ᵀ * B * (P * Q).submatrix id σ =
        (Qᵀ * (Pᵀ * B * P) * Q).submatrix σ σ := by
      rw [show Qᵀ * (Pᵀ * B * P) * Q = (P * Q)ᵀ * B * (P * Q) by
        rw [transpose_mul P Q]; simp only [Matrix.mul_assoc]]
      rfl
    rw [this, hPB, Matrix.mul_one, hQ, submatrix_one_equiv]
  · have : ((P * Q).submatrix id σ)ᵀ * A * (P * Q).submatrix id σ =
        (Qᵀ * (Pᵀ * A * P) * Q).submatrix σ σ := by
      rw [show Qᵀ * (Pᵀ * A * P) * Q = (P * Q)ᵀ * A * (P * Q) by
        rw [transpose_mul P Q]; simp only [Matrix.mul_assoc]]
      rfl
    rw [this, hQe, submatrix_diagonal_equiv]

namespace IsRealGenDiag

variable {A B : Matrix (Fin N) (Fin N) ℝ} {lam : Fin N → ℝ} {T : Matrix (Fin N) (Fin N) ℝ}

theorem quad_energy (hT : IsRealGenDiag A B lam T) (y : Fin N → ℝ) :
    quad A (T *ᵥ y) = ∑ i, lam i * y i ^ 2 := by
  rw [quad_mulVec, hT.energy, quad_diagonal]

theorem quad_mass (hT : IsRealGenDiag A B lam T) (y : Fin N → ℝ) :
    quad B (T *ᵥ y) = ∑ i, y i ^ 2 := by
  rw [quad_mulVec, hT.mass, quad_one]

theorem mulVec_inv (hT : IsRealGenDiag A B lam T) (x : Fin N → ℝ) :
    T *ᵥ ((Tᵀ * B) *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_eq_one_comm.1 hT.mass, one_mulVec]

theorem injective_mulVec (hT : IsRealGenDiag A B lam T) : Function.Injective (T *ᵥ ·) := by
  intro x y hxy
  have h := congrArg ((Tᵀ * B) *ᵥ ·) hxy
  simpa only [mulVec_mulVec, hT.mass, one_mulVec] using h

/-- **The min–max principle**, upper bound: if `xᵀAx ≤ κ xᵀBx` on the image of an injective map
from `ℝ^{i+1}`, then `λ_i ≤ κ`. -/
theorem le_of_injective (hT : IsRealGenDiag A B lam T) {i : Fin N}
    (Φ : (Fin (i + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (hΦ : Function.Injective Φ) {κ : ℝ}
    (hκ : ∀ c, quad A (Φ c) ≤ κ * quad B (Φ c)) : lam i ≤ κ := by
  let L : (Fin (i + 1) → ℝ) →ₗ[ℝ] (Fin i → ℝ) :=
    LinearMap.pi fun j ↦ (LinearMap.proj (⟨j, j.2.trans i.2⟩ : Fin N)).comp
      ((Matrix.mulVecLin (Tᵀ * B)).comp Φ)
  have hker : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  set y := (Tᵀ * B) *ᵥ Φ c with hy
  have hx : T *ᵥ y = Φ c := hT.mulVec_inv _
  have hy0 : ∀ j : Fin N, j < i → y j = 0 := fun j hj ↦
    congrFun (LinearMap.mem_ker.1 hc) ⟨j, hj⟩
  have hyne : y ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hx
    exact hc0 (hΦ (by rw [← hx, map_zero]))
  have h1 := hκ c
  rw [← hx, hT.quad_energy, hT.quad_mass] at h1
  have hpos : 0 < ∑ j, y j ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hyne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ _, by
      have : y j ≠ 0 := hj
      positivity⟩
  have h2 : lam i * ∑ j, y j ^ 2 ≤ ∑ j, lam j * y j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases lt_or_ge j i with hj | hj
    · simp [hy0 j hj]
    · exact mul_le_mul_of_nonneg_right (hT.mono hj) (sq_nonneg _)
  exact le_of_mul_le_mul_right (h2.trans h1) hpos

/-- The map from `ℝ^{i+1}` onto the span of the first `i + 1` generalized eigenvectors. -/
def initMap (T : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    (Fin (i + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  (Matrix.mulVecLin T).comp
    (LinearMap.pi fun j : Fin N ↦ if hj : (j : ℕ) < i + 1 then LinearMap.proj ⟨j, hj⟩ else 0)

theorem initMap_apply (T : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (c : Fin (i + 1) → ℝ) :
    initMap T i c = T *ᵥ fun j : Fin N ↦ if hj : (j : ℕ) < i + 1 then c ⟨j, hj⟩ else 0 := by
  simp only [initMap, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  congr 1; funext j
  simp only [LinearMap.pi_apply]
  split_ifs <;> rfl

theorem injective_initMap (hT : IsRealGenDiag A B lam T) (i : Fin N) :
    Function.Injective (initMap T i) := by
  intro c d hcd
  rw [initMap_apply, initMap_apply] at hcd
  funext j
  have := congrFun (hT.injective_mulVec hcd) ⟨j, by omega⟩
  simpa [j.2] using this

/-- On the span of the first `i + 1` generalized eigenvectors, `xᵀAx ≤ λ_i xᵀBx`. -/
theorem quad_initMap_le (hT : IsRealGenDiag A B lam T) (i : Fin N) (c : Fin (i + 1) → ℝ) :
    quad A (initMap T i c) ≤ lam i * quad B (initMap T i c) := by
  rw [initMap_apply, hT.quad_energy, hT.quad_mass, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hj
  · exact mul_le_mul_of_nonneg_right (hT.mono (Fin.le_def.2 (by omega))) (sq_nonneg _)
  · simp

/-- The generalized eigenvalues are nonnegative for `A ≥ 0`. -/
theorem nonneg (hT : IsRealGenDiag A B lam T) (hA : ∀ x, 0 ≤ quad A x) (i : Fin N) :
    0 ≤ lam i := by
  have h := hA (T *ᵥ Pi.single i 1)
  rw [hT.quad_energy, Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hj; simp [hj]
  · simp

/-- If `B ≥ c > 0`, then `|T y|² ≤ |y|² / c`. -/
theorem sum_sq_mulVec_le (hT : IsRealGenDiag A B lam T) {c : ℝ} (hc : 0 < c)
    (hB : ∀ x, c * ∑ i, x i ^ 2 ≤ quad B x) (y : Fin N → ℝ) :
    ∑ i, (T *ᵥ y) i ^ 2 ≤ c⁻¹ * ∑ i, y i ^ 2 := by
  have h := hB (T *ᵥ y)
  rw [hT.quad_mass] at h
  rw [← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

/-- If `B ≥ c > 0` and `A ≤ a`, then `λ_i ≤ a / c`. -/
theorem le_div (hT : IsRealGenDiag A B lam T) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hB : ∀ x, c * ∑ i, x i ^ 2 ≤ quad B x) (hA : ∀ x, quad A x ≤ a * ∑ i, x i ^ 2) (i : Fin N) :
    lam i ≤ a / c := by
  have h := hA (T *ᵥ Pi.single i 1)
  have h1 := hT.sum_sq_mulVec_le hc hB (Pi.single i 1)
  have h2 : ∑ j, (Pi.single i (1 : ℝ) : Fin N → ℝ) j ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [hT.quad_energy, Finset.sum_eq_single i] at h
  · rw [h2] at h1
    simp only [Pi.single_eq_same, one_pow, mul_one] at h
    rw [div_eq_mul_inv]
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa using h1) ha)
  · intro j _ hj; simp [hj]
  · simp

/-- If `B ≤ C` and `A = diag(μ)` with nondecreasing `μ`, then `μ_i ≤ C λ_i`. -/
theorem diag_le {μ : Fin N → ℝ} (hμ : Monotone μ) (hμ0 : ∀ i, 0 ≤ μ i)
    (hT : IsRealGenDiag (diagonal μ) B lam T) {C : ℝ}
    (hB : ∀ x, quad B x ≤ C * ∑ i, x i ^ 2) (i : Fin N) : μ i ≤ C * lam i := by
  have h1 : IsRealGenDiag (diagonal μ) 1 μ 1 := ⟨hμ, by simp, by simp⟩
  have hlam := hT.nonneg (fun x ↦ by
    rw [quad_diagonal]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ0 j) (sq_nonneg _)) i
  refine h1.le_of_injective (initMap T i) (hT.injective_initMap i) fun c ↦ ?_
  refine (hT.quad_initMap_le i c).trans ?_
  rw [quad_one, mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB _) hlam

/-- The complex matrices. -/
theorem isGenDiag (hT : IsRealGenDiag A B lam T) :
    IsGenDiag (A.map Complex.ofReal) (B.map Complex.ofReal) lam (T.map Complex.ofReal) := by
  have hmap : ∀ M P : Matrix (Fin N) (Fin N) ℝ,
      (M * P).map Complex.ofReal = M.map Complex.ofReal * P.map Complex.ofReal := fun M P ↦
    Matrix.map_mul (f := Complex.ofRealHom)
  have hct : (T.map Complex.ofReal)ᴴ = Tᵀ.map Complex.ofReal := by
    ext i j; simp
  constructor
  · rw [hct, ← hmap, ← hmap, hT.mass]
    exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  · rw [hct, ← hmap, ← hmap, hT.energy, diagonal_map Complex.ofReal_zero]

/-- The norm of the complexification of `T`, for `B ≥ c > 0`. -/
theorem norm_map_sq_le (hT : IsRealGenDiag A B lam T) {c : ℝ} (hc : 0 < c)
    (hB : ∀ x, c * ∑ i, x i ^ 2 ≤ quad B x) : ‖T.map Complex.ofReal‖ ^ 2 ≤ c⁻¹ := by
  have h : ‖T.map Complex.ofReal‖ ≤ √c⁻¹ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have key : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (T.map Complex.ofReal)) x‖ ^ 2 ≤
        c⁻¹ * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hre := hT.sum_sq_mulVec_le hc hB fun i ↦ (x i).re
      have him := hT.sum_sq_mulVec_le hc hB fun i ↦ (x i).im
      have e : ∀ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (T.map Complex.ofReal) x) i‖ ^ 2 =
          (T *ᵥ fun i ↦ (x i).re) i ^ 2 + (T *ᵥ fun i ↦ (x i).im) i ^ 2 := by
        intro i
        have h1 : (Matrix.toEuclideanCLM (𝕜 := ℂ) (T.map Complex.ofReal) x) i =
            ((T *ᵥ fun i ↦ (x i).re) i : ℂ) + ((T *ᵥ fun i ↦ (x i).im) i : ℂ) * Complex.I := by
          rw [Matrix.ofLp_toEuclideanCLM]
          simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Finset.sum_mul,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_lhs => rw [← Complex.re_add_im (x j)]
          push_cast; ring
        rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
      have e2 : ∀ i, ‖x i‖ ^ 2 = (x i).re ^ 2 + (x i).im ^ 2 := fun i ↦ by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      simp only [e, e2, Finset.sum_add_distrib, mul_add]
      exact add_le_add hre him
    refine (Real.le_sqrt_of_sq_le key).trans_eq ?_
    rw [Real.sqrt_mul (inv_nonneg.2 hc.le), Real.sqrt_sq (norm_nonneg _)]
  calc ‖T.map Complex.ofReal‖ ^ 2 ≤ √c⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = c⁻¹ := Real.sq_sqrt (inv_nonneg.2 hc.le)

/-- The norm of a matrix in the generalized eigenbasis, for `B ≥ c > 0`. -/
theorem norm_conj_le (hT : IsRealGenDiag A B lam T) {c : ℝ} (hc : 0 < c)
    (hB : ∀ x, c * ∑ i, x i ^ 2 ≤ quad B x) (V : Matrix (Fin N) (Fin N) ℂ) :
    ‖(T.map Complex.ofReal)ᴴ * V * T.map Complex.ofReal‖ ≤ ‖V‖ / c := by
  have h := hT.norm_map_sq_le hc hB
  calc _ ≤ ‖(T.map Complex.ofReal)ᴴ‖ * ‖V‖ * ‖T.map Complex.ofReal‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖V‖ * ‖T.map Complex.ofReal‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose]; ring
    _ ≤ ‖V‖ * c⁻¹ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := (div_eq_mul_inv _ _).symm

end IsRealGenDiag

end HearSurface
