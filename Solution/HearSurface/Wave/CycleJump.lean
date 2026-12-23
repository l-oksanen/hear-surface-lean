module

public import Solution.HearSurface.Kernels.CyclicMatrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic sums of nonnegative entries, and jumps on a cycle

* `sum_cycle_le_prod_sqrt`: a cyclic sum of at least two matrices with nonnegative entries is at most
  the product of the Hilbert–Schmidt norms.
* `exists_jump_of_cycle`: values on the nodes of a cycle, one at most `1` and one greater than `5`,
  have a jump at a link other than a given one, if the sum of the step bounds is at most `4`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Set

section Frobenius

open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem frobenius_norm_eq_sqrt (A : Matrix ι ι ℝ) : ‖A‖ = √(∑ p, ∑ q, A p q ^ 2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp

theorem trace_mul_le_frobenius (A B : Matrix ι ι ℝ) : (A * B).trace ≤ ‖A‖ * ‖B‖ := by
  have h1 : (A * B).trace = ∑ x : ι × ι, A x.1 x.2 * B x.2 x.1 := by
    rw [Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.mul_apply]
  have hB : ∑ x : ι × ι, B x.2 x.1 ^ 2 = ∑ p, ∑ q, B p q ^ 2 := by
    rw [Fintype.sum_prod_type_right]
  have hA : ∑ x : ι × ι, A x.1 x.2 ^ 2 = ∑ p, ∑ q, A p q ^ 2 := by
    rw [Fintype.sum_prod_type]
  rw [h1, frobenius_norm_eq_sqrt, frobenius_norm_eq_sqrt, ← hA, ← hB]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- **A cyclic sum is at most the product of the Hilbert–Schmidt norms**, for at least two factors. -/
theorem sum_cycle_le_prod_sqrt {k : ℕ} (hk : 2 ≤ k) (A : Fin k → Matrix ι ι ℝ) :
    ∑ i : Fin k → ι, ∏ j, A j (i j) (i (finRotate k j)) ≤
      ∏ j, √(∑ p, ∑ q, A j p q ^ 2) := by
  rw [sum_cycle_eq_trace (by omega) A]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 + 1 := ⟨k - 2, by omega⟩
  rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
  refine (trace_mul_le_frobenius _ _).trans ?_
  rw [frobenius_norm_eq_sqrt (A 0)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine (List.norm_prod_le' (by simp)).trans_eq ?_
  rw [List.map_ofFn, List.prod_ofFn]
  exact Finset.prod_congr rfl fun j _ ↦ frobenius_norm_eq_sqrt _

end Frobenius

open Fin.NatCast Fin.CommRing in
/-- **Jumps on a cycle.** Let `f` have values on the nodes of a cycle, `f b ≤ 1` and `5 < f c`. If the
sum of the numbers `A j ≥ 0` over the links other than `j₀` is at most `4`, then at some link
`j ≠ j₀` the values differ by more than `A j`, and one of the two values is at most `5`. -/
theorem exists_jump_of_cycle {k : ℕ} (f A : Fin k → ℝ) (hA : ∀ j, 0 ≤ A j) (j₀ b c : Fin k)
    (hsum : ∑ j ∈ Finset.univ.erase j₀, A j ≤ 4) (hb : f b ≤ 1) (hc : 5 < f c) :
    ∃ j ≠ j₀, min (f j) (f (finRotate k j)) ≤ 5 ∧ A j < |f (finRotate k j) - f j| := by
  by_contra! hcon
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := j₀.pos; omega⟩
  -- the nodes in the order that starts after the link `j₀`
  set e : ℕ → Fin (n + 1) := fun t ↦ j₀ + 1 + (t : Fin (n + 1)) with he
  have hne : ∀ t < n, e t ≠ j₀ := by
    intro t ht h
    have h1 : (1 : Fin (n + 1)) + (t : Fin (n + 1)) = 0 := by
      have : j₀ + (1 + (t : Fin (n + 1))) = j₀ + 0 := by rw [← add_assoc, add_zero]; exact h
      exact add_left_cancel this
    have h2 : (((1 + t : ℕ)) : Fin (n + 1)) = 0 := by push_cast; exact h1
    have h3 := congrArg Fin.val h2
    rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h3
    omega
  have hsucc : ∀ t, finRotate (n + 1) (e t) = e (t + 1) := by
    intro t
    rw [finRotate_apply]
    simp only [he]; push_cast; rw [add_assoc]
  have hsurj : ∀ d : Fin (n + 1), ∃ t ≤ n, e t = d := by
    intro d
    refine ⟨((d - j₀ - 1 : Fin (n + 1)) : ℕ), Nat.lt_succ_iff.1 (Fin.is_lt _), ?_⟩
    simp only [he, Fin.cast_val_eq_self]
    abel
  have hinj : ∀ s < n, ∀ t < n, e s = e t → s = t := by
    intro s hs t ht h
    have h1 := congrArg Fin.val (add_left_cancel h)
    rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h1
  have hpart : ∀ s ⊆ Finset.range n, ∑ t ∈ s, A (e t) ≤ 4 := by
    intro s hs
    refine le_trans ?_ hsum
    rw [← Finset.sum_image (g := e) (f := A) fun x hx y hy h ↦
      hinj x (Finset.mem_range.1 (hs hx)) y (Finset.mem_range.1 (hs hy)) h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun _ _ _ ↦ hA _
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_erase.2 ⟨hne t (Finset.mem_range.1 (hs ht)), Finset.mem_univ _⟩
  obtain ⟨tb, htb, rfl⟩ := hsurj b
  obtain ⟨tc, htc, rfl⟩ := hsurj c
  have hstep : ∀ t < n, min (f (e t)) (f (e (t + 1))) ≤ 5 → |f (e (t + 1)) - f (e t)| ≤ A (e t) :=
    fun t ht h ↦ by rw [← hsucc]; exact hcon _ (hne t ht) (by rw [hsucc]; exact h)
  have hup : ∀ m, tb + m ≤ n → f (e (tb + m)) ≤ 1 + ∑ t ∈ Finset.Ico tb (tb + m), A (e t) := by
    intro m
    induction m with
    | zero => intro _; simpa using hb
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hpart (Finset.Ico tb (tb + m)) fun x hx ↦ by
        rw [Finset.mem_Ico] at hx; exact Finset.mem_range.2 (by omega)
      have h3 := hstep (tb + m) (by omega) ((min_le_left _ _).trans (by linarith))
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
      linarith [(abs_le.1 h3).2]
  have hdown : ∀ m ≤ tb, f (e (tb - m)) ≤ 1 + ∑ t ∈ Finset.Ico (tb - m) tb, A (e t) := by
    intro m
    induction m with
    | zero => intro _; simpa using hb
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hpart (Finset.Ico (tb - m) tb) fun x hx ↦ by
        rw [Finset.mem_Ico] at hx; exact Finset.mem_range.2 (by omega)
      have e1 : tb - m = tb - (m + 1) + 1 := by omega
      have h3 := hstep (tb - (m + 1)) (by omega)
        ((min_le_right _ _).trans (by rw [← e1]; linarith))
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), ← e1]
      rw [← e1] at h3
      linarith [(abs_le.1 h3).1]
  rcases le_total tb tc with h | h
  · have h1 := hup (tc - tb) (by omega)
    rw [Nat.add_sub_cancel' h] at h1
    have h2 := hpart (Finset.Ico tb tc) fun x hx ↦ by
      rw [Finset.mem_Ico] at hx; exact Finset.mem_range.2 (by omega)
    linarith
  · have h1 := hdown (tb - tc) (by omega)
    rw [Nat.sub_sub_self h] at h1
    have h2 := hpart (Finset.Ico tc tb) fun x hx ↦ by
      rw [Finset.mem_Ico] at hx; exact Finset.mem_range.2 (by omega)
    linarith

end HearSurface
