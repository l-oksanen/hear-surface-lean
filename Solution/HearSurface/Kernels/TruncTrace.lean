module

public import Solution.HearSurface.Kernels.CyclicMatrix
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Truncated traces of products of operators

For a Hilbert basis `b` and bounded operators `V_j`, the sums over the first `N` basis vectors
of cyclic products of the matrix entries of `V_j K_j`, with diagonal operators `K_j`, converge to
the trace of `V₁ K₁ ⋯ V_k K_k` if the last factor `K_k` is of trace class
(`tendsto_sum_cycle_trace`). This is the limit of Step 1 of the proof of Lemma 26.
-/

@[expose] public noncomputable section

namespace HearSurface

open Filter Topology TauCeti
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The partial sum `∑_{i < N} ⟪b_i, x⟫ b_i` of the expansion of `x`. -/
def truncVec (b : ℕ → E) (N : ℕ) (x : E) : E :=
  ∑ i ∈ Finset.range N, ⟪b i, x⟫_ℂ • b i

theorem norm_truncVec_le {b : ℕ → E} (hb : Orthonormal ℂ b) (N : ℕ) (x : E) :
    ‖truncVec b N x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((le_of_eq ?_).trans
    (hb.sum_inner_products_le x (s := Finset.range N)))
  have h := hb.inner_sum (fun i ↦ ⟪b i, x⟫_ℂ) (fun i ↦ ⟪b i, x⟫_ℂ) (Finset.range N)
  have h1 := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (truncVec b N x)
  rw [truncVec, h] at h1
  have h2 : ((‖truncVec b N x‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i ∈ Finset.range N, ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Eq.trans h1.symm (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  exact_mod_cast h2

theorem truncVec_sub (b : ℕ → E) (N : ℕ) (x y : E) :
    truncVec b N (x - y) = truncVec b N x - truncVec b N y := by
  simp only [truncVec, inner_sub_right, sub_smul, Finset.sum_sub_distrib]

/-- The value at `x` of the product of the operators in a list, with the expansion of the
argument of each operator truncated to the first `N` vectors. -/
def truncProd (b : ℕ → E) (N : ℕ) : List (E →L[ℂ] E) → E → E
  | [], x => x
  | A :: L, x => A (truncVec b N (truncProd b N L x))

theorem truncProd_append (b : ℕ → E) (N : ℕ) (L L' : List (E →L[ℂ] E)) (x : E) :
    truncProd b N (L ++ L') x = truncProd b N L (truncProd b N L' x) := by
  induction L with
  | nil => rfl
  | cons A L ih => simp only [List.cons_append, truncProd, ih]

theorem norm_truncProd_le {b : ℕ → E} (hb : Orthonormal ℂ b) (N : ℕ) (L : List (E →L[ℂ] E))
    (x : E) : ‖truncProd b N L x‖ ≤ (L.map norm).prod * ‖x‖ := by
  induction L with
  | nil => simp [truncProd]
  | cons A L ih =>
    simp only [truncProd, List.map_cons, List.prod_cons, mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_truncVec_le hb N _).trans ih) (norm_nonneg _))

/-- The matrix entries of the truncated product are those of the product of the matrices. -/
theorem inner_truncProd {b : ℕ → E} (hb : Orthonormal ℂ b) (N : ℕ) (L : List (E →L[ℂ] E))
    (a c : Fin N) : ⟪b a, truncProd b N L (b c)⟫_ℂ =
      (L.map fun T ↦ (Matrix.of fun a b' : Fin N ↦ ⟪b a, T (b b')⟫_ℂ : Matrix (Fin N) (Fin N) ℂ)).prod
        a c := by
  induction L generalizing a with
  | nil =>
    simp only [truncProd, List.map_nil, List.prod_nil, Matrix.one_apply]
    rw [orthonormal_iff_ite.1 hb]
    simp [Fin.val_inj]
  | cons A L ih =>
    simp only [truncProd, List.map_cons, List.prod_cons, Matrix.mul_apply, ← ih]
    rw [truncVec, map_sum, inner_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, inner_smul_right, Matrix.of_apply, mul_comm]

/-- The truncated products converge strongly. -/
theorem tendsto_truncProd (b : HilbertBasis ℕ ℂ E) (L : List (E →L[ℂ] E)) (x : E) :
    Tendsto (fun N ↦ truncProd b N L x) atTop (𝓝 (L.prod x)) := by
  induction L with
  | nil => simp [truncProd]
  | cons A L ih =>
    rw [List.prod_cons]
    refine (A.continuous.tendsto _).comp ?_
    have h1 : Tendsto (fun N ↦ truncVec b N (L.prod x)) atTop (𝓝 (L.prod x)) := by
      have := (b.hasSum_repr (L.prod x)).tendsto_sum_nat
      simp only [b.repr_apply_apply] at this
      exact this
    have h2 : Tendsto (fun N ↦ truncVec b N (truncProd b N L x) - truncVec b N (L.prod x)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun N ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.1 ih)
      rw [← truncVec_sub]
      exact norm_truncVec_le b.orthonormal N _
    simpa using h2.add h1

/-- **The limit of Step 1 of Lemma 26.** The cyclic sums over the first `N` basis vectors
converge to the trace, if the operators `K_j` are diagonal in the basis and the last one is of
trace class. -/
theorem tendsto_sum_cycle_trace [CompleteSpace E] (b : HilbertBasis ℕ ℂ E) {n : ℕ}
    (V K : Fin (n + 1) → E →L[ℂ] E) (κ : Fin (n + 1) → ℕ → ℂ)
    (hK : ∀ j a, K j (b a) = κ j a • b a) (hκ : Summable fun a ↦ ‖κ (Fin.last n) a‖)
    (htc : K (Fin.last n) ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule) :
    Tendsto (fun N ↦ ∑ i : Fin (n + 1) → Fin N,
      (∏ j, κ j (i (finRotate (n + 1) j))) *
        ∏ j, ⟪b (i j), V j (b (i (finRotate (n + 1) j)))⟫_ℂ) atTop
      (𝓝 (List.ofFn fun j ↦ V j * K j).prod.trace) := by
  set L := List.ofFn fun j ↦ V j * K j with hL
  set L₀ := List.ofFn fun j : Fin n ↦ V j.castSucc * K j.castSucc
  have hsplit : L = L₀ ++ [V (Fin.last n) * K (Fin.last n)] := by
    rw [hL, List.ofFn_succ_last]
  -- the trace as a sum
  have hmem : L.prod ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule := by
    rw [hsplit, List.prod_append, List.prod_singleton, ← mul_assoc]
    exact OperatorIdealFamily.mul_left_mem_finiteSubmodule _ htc
  rw [ContinuousLinearMap.trace_eq_tsum_inner_apply b hmem]
  -- the partial sums
  have hpart : ∀ N, (∑ i : Fin (n + 1) → Fin N, (∏ j, κ j (i (finRotate (n + 1) j))) *
        ∏ j, ⟪b (i j), V j (b (i (finRotate (n + 1) j)))⟫_ℂ) =
      ∑' a : ℕ, if a < N then ⟪b a, truncProd b N L (b a)⟫_ℂ else 0 := by
    intro N
    rw [tsum_eq_sum (s := Finset.range N) (fun a ha ↦ by
      rw [ite_eq_right (by simpa using ha)]), Finset.sum_range]
    have h1 := sum_cycle_eq_trace (k := n + 1) (by omega) fun j ↦
      (Matrix.of fun a b' : Fin N ↦ ⟪b a, (V j * K j) (b b')⟫_ℂ : Matrix (Fin N) (Fin N) ℂ)
    have h2 : (List.ofFn fun j ↦
        (Matrix.of fun a b' : Fin N ↦ ⟪b a, (V j * K j) (b b')⟫_ℂ : Matrix (Fin N) (Fin N) ℂ)) =
        L.map fun T ↦ (Matrix.of fun a b' : Fin N ↦ ⟪b a, T (b b')⟫_ℂ : Matrix (Fin N) (Fin N) ℂ) := by
      rw [hL, List.map_ofFn]; rfl
    rw [h2, Matrix.trace] at h1
    have h3 : ∑ a : Fin N, (if (a : ℕ) < N then ⟪b a, truncProd b N L (b a)⟫_ℂ else 0) =
        ∑ a : Fin N, (L.map fun T ↦ (Matrix.of fun a b' : Fin N ↦ ⟪b a, T (b b')⟫_ℂ :
          Matrix (Fin N) (Fin N) ℂ)).prod.diag a := Finset.sum_congr rfl fun a _ ↦ by
      rw [ite_eq_left a.isLt, inner_truncProd b.orthonormal, Matrix.diag_apply]
    rw [h3]
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Matrix.of_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hK, map_smul, inner_smul_right]
  simp only [hpart]
  set C : ℝ := (L₀.map norm).prod * ‖V (Fin.last n)‖
  refine tendsto_tsum_of_dominated_convergence (bound := fun a ↦ C * ‖κ (Fin.last n) a‖)
    (hκ.mul_left C) (fun a ↦ ?_) (Eventually.of_forall fun N a ↦ ?_)
  · have h := (tendsto_truncProd b L (b a))
    have h2 := (tendsto_const_nhds (x := b a)).inner (𝕜 := ℂ) h
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop a] with N hN
    rw [ite_eq_left hN]
  · split_ifs with haN
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [b.orthonormal.1 a, one_mul, hsplit, truncProd_append]
      refine (norm_truncProd_le b.orthonormal N L₀ _).trans ?_
      have hC0 : 0 ≤ (L₀.map norm).prod := List.prod_nonneg fun x hx ↦ by
        obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      have htv : truncVec b N (b a) = b a := by
        rw [truncVec, Finset.sum_eq_single a]
        · rw [inner_self_eq_one_of_norm_eq_one (b.orthonormal.1 a), one_smul]
        · intro i _ hi; rw [b.orthonormal.2 hi, zero_smul]
        · intro h; exact absurd (Finset.mem_range.2 haN) h
      simp only [truncProd, htv, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hK, map_smul, norm_smul]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa [b.orthonormal.1 a] using (V (Fin.last n)).le_opNorm (b a)
    · rw [norm_zero]
      have hC0 : 0 ≤ (L₀.map norm).prod := List.prod_nonneg fun x hx ↦ by
        obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _
      positivity

end HearSurface
