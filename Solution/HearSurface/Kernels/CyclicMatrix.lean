module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic sums of matrix entries

The cyclic sums of Lemma 26 are traces of products of matrices. This module proves this identity
and the bound of a cyclic sum with a diagonal factor at each node by the operator norms and the
`ℓ¹` norm of one diagonal factor.

* `sum_cycle_eq_trace`: `∑_i ∏_j A_j(i_j, i_{j+1}) = Tr (A₁ ⋯ A_k)`.
* `norm_sum_cycle_le`: the bound.
* `norm_compress_le`: the matrix of an operator in an orthonormal family is bounded by the norm.
-/

@[expose] public noncomputable section

namespace HearSurface

open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entries of a product of matrices are sums over paths. -/
theorem list_prod_apply_eq_sum_paths {R : Type*} [CommRing R] (n : ℕ)
    (A : Fin (n + 1) → Matrix ι ι R) (a b : ι) :
    (List.ofFn A).prod a b =
      ∑ p : Fin n → ι, ∏ j, A j (Fin.cons (α := fun _ ↦ ι) a p j)
        (Fin.snoc (α := fun _ ↦ ι) p b j) := by
  induction n generalizing a with
  | zero => simp [Fin.snoc]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ih (fun j ↦ A j.succ) c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fin.prod_univ_succ (n := n + 1)]
    refine congrArg₂ (· * ·) ?_ ?_
    · simp [Fin.consEquiv, Fin.snoc]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1
      simp only [Fin.consEquiv, Equiv.coe_fn_mk]
      rw [← Fin.cons_snoc_eq_snoc_cons]
      simp

/-- **A cyclic sum is a trace**: `∑_i ∏_j A_j(i_j, i_{j+1}) = Tr (A₁ ⋯ A_k)` for `k ≥ 1`. -/
theorem sum_cycle_eq_trace {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (A : Fin k → Matrix ι ι R) :
    ∑ i : Fin k → ι, ∏ j, A j (i j) (i (finRotate k j)) = (List.ofFn A).prod.trace := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Matrix.trace, ← (Fin.consEquiv fun _ : Fin (n + 1) ↦ ι).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, list_prod_apply_eq_sum_paths]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  induction j using Fin.lastCases with
  | last => rw [finRotate_last]; simp
  | cast j => rw [show finRotate (n + 1) j.castSucc = j.succ from finRotate_of_lt j.isLt]; simp

/-- The norm of a product of a list in a normed ring with `‖1‖ ≤ 1`. -/
theorem norm_list_prod_le_prod {R : Type*} [NormedRing R] (h1 : ‖(1 : R)‖ ≤ 1) (L : List R) :
    ‖L.prod‖ ≤ (L.map norm).prod := by
  induction L with
  | nil => simpa using h1
  | cons a L ih =>
    simp only [List.prod_cons, List.map_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem l2_opNorm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by simp

/-- The trace of a matrix with a diagonal factor. -/
theorem norm_trace_diagonal_mul_le (d : ι → ℂ) (M : Matrix ι ι ℂ) :
    ‖(Matrix.diagonal d * M).trace‖ ≤ (∑ a, ‖d a‖) * ‖M‖ := by
  rw [Matrix.trace, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [Matrix.diag_apply, Matrix.diagonal_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_l2_opNorm M a a) (norm_nonneg _)

/-- **The bound of a cyclic sum.** With a factor `d_j` of absolute value at most `c_j` at each
node, `|∑_i ∏_j d_j(i_j) V_j(i_j, i_{j+1})| ≤ ∏_{j ≠ p} c_j ∑_a |d_p(a)| ∏_j ‖V_j‖`. -/
theorem norm_sum_cycle_le {k : ℕ} (V : Fin k → Matrix ι ι ℂ) (d : Fin k → ι → ℂ)
    (c M : Fin k → ℝ) (p : Fin k) (hc : ∀ j a, ‖d j a‖ ≤ c j) (hc0 : ∀ j, 0 ≤ c j)
    (hM : ∀ j, ‖V j‖ ≤ M j) :
    ‖∑ i : Fin k → ι, (∏ j, d j (i j)) * ∏ j, V j (i j) (i (finRotate k j))‖ ≤
      (∏ j ∈ Finset.univ.erase p, c j) * (∑ a, ‖d p a‖) * ∏ j, M j := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h ↦ by subst h; exact p.elim0
  set A : Fin k → Matrix ι ι ℂ := fun j ↦ Matrix.diagonal (d j) * V j
  have h1 : ∑ i : Fin k → ι, (∏ j, d j (i j)) * ∏ j, V j (i j) (i (finRotate k j)) =
      (List.ofFn A).prod.trace := by
    rw [← sum_cycle_eq_trace hk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [A, Matrix.diagonal_mul]
  have hA : ∀ j, ‖A j‖ ≤ c j * M j := fun j ↦ by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hM j) (norm_nonneg _) (hc0 j))
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (hc0 j)).2 (hc j)
  -- splitting the list at `p`
  set L := List.ofFn A with hL
  have hlen : (p : ℕ) < L.length := by simp [L]
  have hsplit : L = L.take p ++ A p :: L.drop (p + 1) := by
    have : A p = L[(p : ℕ)] := by simp [L]
    rw [this, ← List.drop_eq_getElem_cons hlen, List.take_append_drop]
  have htr : L.prod.trace =
      (Matrix.diagonal (d p) * (V p * ((L.drop (p + 1)).prod * (L.take p).prod))).trace := by
    conv_lhs => rw [hsplit]
    rw [List.prod_append, List.prod_cons, Matrix.trace_mul_comm]
    simp only [A, mul_assoc]
  have hprod : (L.map norm).prod = ∏ j, ‖A j‖ := by
    simp [L, List.map_ofFn, List.prod_ofFn]
  have hT := norm_list_prod_le_prod l2_opNorm_one_le (L.take p)
  have hD := norm_list_prod_le_prod l2_opNorm_one_le (L.drop (p + 1))
  -- the product of the norms of the other factors
  have hrest : ((L.drop (p + 1)).map norm).prod * ((L.take p).map norm).prod =
      ∏ j ∈ Finset.univ.erase p, ‖A j‖ := by
    set A' : Fin k → ℝ := fun j ↦ if j = p then 1 else ‖A j‖
    have e1 : ∏ j ∈ Finset.univ.erase p, ‖A j‖ = ∏ j, A' j := by
      rw [← Finset.mul_prod_erase Finset.univ A' (Finset.mem_univ p)]
      simp only [A', ite_true, one_mul]
      exact Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    have hlen' : (p : ℕ) < (List.ofFn A').length := by simp
    have e2 : (List.ofFn A') = (L.take p).map norm ++ 1 :: (L.drop (p + 1)).map norm := by
      have h0 : (1 : ℝ) = (List.ofFn A')[(p : ℕ)] := by simp [A']
      have ht : (L.take p).map norm = (List.ofFn A').take p := by
        refine List.ext_getElem (by simp [L]) fun n h1 h2 ↦ ?_
        have hn : n < p := by simp at h1; omega
        have : (⟨n, hn.trans p.isLt⟩ : Fin k) ≠ p := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [L, A', this]
      have hd : (L.drop (p + 1)).map norm = (List.ofFn A').drop (p + 1) := by
        refine List.ext_getElem (by simp [L]) fun n h1 h2 ↦ ?_
        simp only [List.length_map, List.length_drop, L, List.length_ofFn] at h1
        have : (⟨p + 1 + n, by omega⟩ : Fin k) ≠ p := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [L, A', this]
      rw [ht, hd, h0, ← List.drop_eq_getElem_cons hlen', List.take_append_drop]
    rw [e1, ← List.prod_ofFn, e2, List.prod_append, List.prod_cons, one_mul, mul_comm]
  rw [h1, htr]
  refine (norm_trace_diagonal_mul_le _ _).trans ?_
  have hc1 : 0 ≤ ∏ j ∈ Finset.univ.erase p, c j := Finset.prod_nonneg fun j _ ↦ hc0 j
  have hM0 : ∀ j, 0 ≤ M j := fun j ↦ (norm_nonneg _).trans (hM j)
  have hbd : ‖V p * ((L.drop (p + 1)).prod * (L.take p).prod)‖ ≤
      M p * ∏ j ∈ Finset.univ.erase p, (c j * M j) := by
    refine (norm_mul_le _ _).trans (mul_le_mul (hM p) ?_ (norm_nonneg _) (hM0 p))
    refine (norm_mul_le _ _).trans ((mul_le_mul hD hT (norm_nonneg _)
      ((norm_nonneg _).trans hD)).trans ?_)
    rw [hrest]
    exact Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ hA j
  calc (∑ a, ‖d p a‖) * ‖V p * ((L.drop (p + 1)).prod * (L.take p).prod)‖
      ≤ (∑ a, ‖d p a‖) * (M p * ∏ j ∈ Finset.univ.erase p, (c j * M j)) :=
        mul_le_mul_of_nonneg_left hbd (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    _ = _ := by
        rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ p)]
        ring

/-- **Compression.** The matrix `⟪e_a, T e_b⟫` of an operator in a finite orthonormal family has
norm at most `‖T‖`. -/
theorem norm_compress_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e : ι → E} (he : Orthonormal ℂ e) (T : E →L[ℂ] E) :
    ‖(Matrix.of fun a b ↦ ⟪e a, T (e b)⟫_ℂ : Matrix ι ι ℂ)‖ ≤ ‖T‖ := by
  set M : Matrix ι ι ℂ := Matrix.of fun a b ↦ ⟪e a, T (e b)⟫_ℂ
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  set y : E := ∑ b, x b • e b
  have hy : ‖y‖ = ‖x‖ := by
    have h := he.inner_sum (fun b ↦ x b) (fun b ↦ x b) Finset.univ
    have h1 : (‖y‖ : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2 := by
      have hx := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ x
      have hy' := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ y
      simp only [Complex.coe_algebraMap] at hx hy'
      rw [← hx, ← hy', h, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [RCLike.inner_apply, mul_comm]
    have h2 : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have hcoord : ∀ a, (Matrix.toEuclideanCLM (𝕜 := ℂ) M x) a = ⟪e a, T y⟫_ℂ := by
    intro a
    simp only [y, map_sum, map_smul, inner_sum, inner_smul_right]
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, M, mul_comm]
  have hb := he.sum_inner_products_le (T y) (s := Finset.univ)
  rw [← hy]
  refine le_trans ?_ (T.le_opNorm y)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [hcoord]
  exact hb

end HearSurface
