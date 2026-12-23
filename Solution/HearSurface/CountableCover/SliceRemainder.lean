module

public import Solution.HearSurface.CountableCover.HolderCalculus

/-!
# The nonlinear remainder of the slice equation

The equation of the local slice is `F^*γ = (1 + λ)(b + ∑ cᵢ qᵢ)`. Read in an ambient space `ℝ^N`,
this equation has the unknowns `z`, `D`, `λ` and `c`: the displacement `z`, the differential `D` of
the displacement, the conformal factor and the coefficients of the tensors `qᵢ`.
`sliceRem` is the difference of the equation and of the linear part of the equation at `b`.

* `HBound.sliceRem_sub`: the remainder is a contraction for small unknowns if `γ` is close to `b`.
* `HBound.sliceRem_zero`: the remainder at zero is small if `γ` is close to `b`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace HearSurface

open Set Function

variable {X : Type*} {μ : X → X → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ}

local instance instNormedGroupDualRem : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceDualRem : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNormedGroupBilinRem : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceBilinRem : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The tensor `∑ cᵢ qᵢ`. -/
def coeffSum (q : Fin m → X → E →L[ℝ] E →L[ℝ] ℝ) (c : EuclideanSpace ℝ (Fin m)) (x : X) :
    E →L[ℝ] E →L[ℝ] ℝ := ∑ i, c i • q i x

/-- The remainder of the slice equation. The function `e` is the embedding, `A` is the projection
onto the tangent plane, `B` is the metric `b` and `H` is the difference `γ - b`. -/
def sliceRem (e : X → E) (A : X → E →L[ℝ] E) (B H : E → E →L[ℝ] E →L[ℝ] ℝ)
    (q : Fin m → X → E →L[ℝ] E →L[ℝ] ℝ) (z : X → E) (D : X → E →L[ℝ] E) (l : X → ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (x : X) : E →L[ℝ] E →L[ℝ] ℝ :=
  trilin (H (e x + z x)) (A x + D x) (A x + D x) +
    (trilin (B (e x + z x) - B (e x) - fderiv ℝ B (e x) (z x)) (A x) (A x) +
      (trilin (B (e x + z x) - B (e x)) (D x) (A x) +
        (trilin (B (e x + z x) - B (e x)) (A x) (D x) +
          (trilin (B (e x + z x)) (D x) (D x) - l x • coeffSum q c x))))

/-- The remainder is the nonlinear equation without the linear part. -/
theorem sliceRem_eq (e : X → E) (A : X → E →L[ℝ] E) (B H : E → E →L[ℝ] E →L[ℝ] ℝ)
    (q : Fin m → X → E →L[ℝ] E →L[ℝ] ℝ) (z : X → E) (D : X → E →L[ℝ] E) (l : X → ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (x : X) :
    sliceRem e A B H q z D l c x =
      (trilin ((B + H) (e x + z x)) (A x + D x) (A x + D x) -
        (1 + l x) • (trilin (B (e x)) (A x) (A x) + coeffSum q c x)) -
      (trilin (fderiv ℝ B (e x) (z x)) (A x) (A x) + trilin (B (e x)) (D x) (A x) +
        trilin (B (e x)) (A x) (D x) - l x • trilin (B (e x)) (A x) (A x) - coeffSum q c x) := by
  ext v w
  simp only [sliceRem, trilin_apply, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    Pi.add_apply, map_add, smul_eq_mul]
  ring

theorem abs_apply_le_norm (c : EuclideanSpace ℝ (Fin m)) (i : Fin m) : |c i| ≤ ‖c‖ := by
  simpa using PiLp.norm_apply_le c i

theorem HBound.coeffSum (hμ : ∀ x y, 0 ≤ μ x y) {q : Fin m → X → E →L[ℝ] E →L[ℝ] ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hq : ∀ i, HBound μ (q i) M) {c : EuclideanSpace ℝ (Fin m)} {δ : ℝ}
    (hc : ‖c‖ ≤ δ) : HBound μ (coeffSum q c) (m * (δ * M)) := by
  have h1 := HBound.sum (μ := μ) Finset.univ (f := fun i x ↦ c i • q i x)
    (A := fun _ ↦ δ * M) fun i _ ↦ ((hq i).smul_const (c i)).mono hμ
      (mul_le_mul_of_nonneg_right ((abs_apply_le_norm c i).trans hc) hM)
  refine h1.mono hμ (le_of_eq ?_)
  simp

theorem coeffSum_sub (q : Fin m → X → E →L[ℝ] E →L[ℝ] ℝ) (c c' : EuclideanSpace ℝ (Fin m))
    (x : X) : coeffSum q c x - coeffSum q c' x = coeffSum q (c - c') x := by
  unfold HearSurface.coeffSum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (c i) (c' i) (q i x)).symm

theorem coeffSum_add (q : Fin m → X → E →L[ℝ] E →L[ℝ] ℝ) (c c' : EuclideanSpace ℝ (Fin m))
    (x : X) : coeffSum q (c + c') x = coeffSum q c x + coeffSum q c' x := by
  unfold HearSurface.coeffSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ add_smul (c i) (c' i) (q i x)

theorem coeffSum_zero (q : Fin m → X → E →L[ℝ] E →L[ℝ] ℝ) (x : X) : coeffSum q 0 x = 0 :=
  Finset.sum_eq_zero fun i _ ↦ zero_smul ℝ (q i x)

variable [CompleteSpace E] {e : X → E} {A : X → E →L[ℝ] E} {B H : E → E →L[ℝ] E →L[ℝ] ℝ}
  {q : Fin m → X → E →L[ℝ] E →L[ℝ] ℝ} {κ M ε : ℝ}

/-- The constant of the contraction estimate. -/
def remConst (m : ℕ) (κ M : ℝ) : ℝ :=
  12 * ((κ + 1) * (M + 1) ^ 2) + 12 * ((κ + 1) * M ^ 3) + 24 * ((κ + 1) * M ^ 2) +
    12 * ((κ + 1) * M) + 4 * (m * M) + 1

theorem remConst_pos (hκ : 0 ≤ κ) (hM : 0 ≤ M) : 0 < remConst m κ M := by
  unfold remConst
  positivity

/-- **The remainder is a contraction for small unknowns.** -/
theorem HBound.sliceRem_sub (hμ : ∀ x y, 0 ≤ μ x y) (hκ : 0 ≤ κ)
    (he : ∀ x y, ‖e x - e y‖ ≤ κ * μ x y) (hA : HBound μ A M) (hB : C2Bound B M)
    (hB' : C2Bound (fderiv ℝ B) M) (hH : C2Bound H ε) (hq : ∀ i, HBound μ (q i) M)
    {z z' : X → E} {D D' : X → E →L[ℝ] E} {l l' : X → ℝ} {c c' : EuclideanSpace ℝ (Fin m)}
    {δ d : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hd : 0 ≤ d)
    (hz : HBound μ z δ) (hz' : HBound μ z' δ) (hD : HBound μ D δ) (hD' : HBound μ D' δ)
    (hl' : HBound μ l' δ) (hc : ‖c‖ ≤ δ)
    (hdz : HBound μ (fun x ↦ z x - z' x) d) (hdD : HBound μ (fun x ↦ D x - D' x) d)
    (hdl : HBound μ (fun x ↦ l x - l' x) d) (hdc : ‖c - c'‖ ≤ d) :
    HBound μ (fun x ↦ sliceRem e A B H q z D l c x - sliceRem e A B H q z' D' l' c' x)
      (remConst m κ M * (ε + δ) * d) := by
  have hM := hB.nonneg
  have hε := hH.nonneg
  have hK : 0 ≤ κ + 1 := by linarith
  have hAD : HBound μ (fun x ↦ A x + D x) (M + 1) := (hA.add hD).mono hμ (by linarith)
  have hAD' : HBound μ (fun x ↦ A x + D' x) (M + 1) := (hA.add hD').mono hμ (by linarith)
  have hdAD : HBound μ (fun x ↦ (A x + D x) - (A x + D' x)) d :=
    hdD.congr fun x ↦ add_sub_add_left_eq_sub _ _ _
  have hdA : HBound μ (fun x ↦ A x - A x) 0 :=
    (HBound.zero (V := E →L[ℝ] E)).congr fun x ↦ sub_self _
  have hz1 := hz.mono hμ hδ1
  have hz1' := hz'.mono hμ hδ1
  -- The term with `H`.
  have t1 := HBound.trilin_sub hμ (by positivity) (by positivity) (by positivity) (by positivity)
    hd hd (HBound.lipschitz_comp hε hκ hH.norm_le hH.lipschitz he hz1') hAD hAD' hAD
    (HBound.comp_sub hμ hκ he hH hd hz1 hz1' hdz) hdAD hdAD
  -- The Taylor remainder of `B`.
  have t2 := HBound.trilin hμ (by positivity) hM hM
    (HBound.taylor_sub hμ hκ he hB hB' hd hδ hδ1 hz hz' hdz) hA hA
  -- The increment of `B`.
  have hg : ∀ {w : X → E}, HBound μ w δ →
      HBound μ (fun x ↦ B (e x + w x) - B (e x)) (2 * ((κ + 1) * M * δ)) := fun {w} hw ↦ by
    have h1 := HBound.comp_sub hμ hκ he hB hδ (hw.mono hμ hδ1)
      ((HBound.zero (V := E)).mono hμ zero_le_one) (hw.congr fun x ↦ sub_zero _)
    exact h1.congr fun x ↦ by rw [add_zero]
  have hdg : HBound μ (fun x ↦ (B (e x + z x) - B (e x)) - (B (e x + z' x) - B (e x)))
      (2 * ((κ + 1) * M * d)) :=
    (HBound.comp_sub hμ hκ he hB hd hz1 hz1' hdz).congr fun x ↦
      sub_sub_sub_cancel_right (B (e x + z x)) (B (e x + z' x)) (B (e x))
  have t3 := HBound.trilin_sub hμ (by positivity) hδ hM (by positivity) hd le_rfl
    (hg hz') hD hD' hA hdg hdD hdA
  have t4 := HBound.trilin_sub hμ (by positivity) hM hδ (by positivity) le_rfl hd
    (hg hz') hA hA hD hdg hdA hdD
  -- The term that is quadratic in `D`.
  have t5 := HBound.trilin_sub hμ (by positivity) hδ hδ (by positivity) hd hd
    (HBound.lipschitz_comp hM hκ hB.norm_le hB.lipschitz he hz1') hD hD' hD
    (HBound.comp_sub hμ hκ he hB hd hz1 hz1' hdz) hdD hdD
  -- The term with the conformal factor.
  have t6 := (HBound.smul hd (by positivity) hdl (HBound.coeffSum hμ hM hq hc)).add
    (HBound.smul hδ (by positivity) hl' (HBound.coeffSum hμ hM hq hdc))
  have h := t1.add (t2.add (t3.add (t4.add (t5.add t6.neg))))
  refine (h.congr fun x ↦ ?_).mono hμ ?_
  · rw [← coeffSum_sub]
    have h2 : HearSurface.trilin (B (e x + z x) - B (e x) - fderiv ℝ B (e x) (z x) -
        (B (e x + z' x) - B (e x) - fderiv ℝ B (e x) (z' x))) (A x) (A x) =
        HearSurface.trilin (B (e x + z x) - B (e x) - fderiv ℝ B (e x) (z x)) (A x) (A x) -
        HearSurface.trilin (B (e x + z' x) - B (e x) - fderiv ℝ B (e x) (z' x)) (A x) (A x) := by
      ext v w
      simp only [HearSurface.trilin_apply, _root_.sub_apply]
    rw [h2]
    simp only [sliceRem, sub_smul, smul_sub]
    abel
  · have hδδ : δ * δ ≤ δ := by nlinarith
    have hεd : 0 ≤ ε * d := by positivity
    have hδd : 0 ≤ δ * d := by positivity
    have a1 : (κ + 1) * (M + 1) * (ε * d) ≤ (κ + 1) * (M + 1) ^ 2 * (ε * d) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) hεd
      nlinarith
    have a2 : (κ + 1) * M * (δ * δ * d) ≤ (κ + 1) * M * (δ * d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδδ hd) (by positivity)
    have a3 : 0 ≤ (κ + 1) * (M + 1) ^ 2 * (δ * d) := by positivity
    have a4 : 0 ≤ (κ + 1) * M ^ 3 * (ε * d) := by positivity
    have a5 : 0 ≤ (κ + 1) * M ^ 2 * (ε * d) := by positivity
    have a6 : 0 ≤ (κ + 1) * M * (ε * d) := by positivity
    have a7 : 0 ≤ (m : ℝ) * M * (ε * d) := by positivity
    unfold remConst
    linear_combination 6 * a1 + 6 * a2 + 12 * a3 + 12 * a4 + 24 * a5 + 12 * a6 + 4 * a7 +
      hεd + hδd

/-- **The remainder at zero is small.** -/
theorem HBound.sliceRem_zero (hμ : ∀ x y, 0 ≤ μ x y) (hκ : 0 ≤ κ)
    (he : ∀ x y, ‖e x - e y‖ ≤ κ * μ x y) (hA : HBound μ A M) (hM : 0 ≤ M) (hH : C2Bound H ε) :
    HBound μ (sliceRem e A B H q (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 0) (remConst m κ M * ε) := by
  have hε := hH.nonneg
  have h1 := HBound.trilin hμ (by positivity) hM hM
    (HBound.lipschitz_comp hε hκ hH.norm_le hH.lipschitz he
      ((HBound.zero (V := E)).mono hμ zero_le_one)) hA hA
  refine (h1.congr fun x ↦ ?_).mono hμ ?_
  · ext v w
    simp [sliceRem, trilin_apply]
  · have a1 : (κ + 1) * M ^ 2 * ε ≤ (κ + 1) * (M + 1) ^ 2 * ε := by
      gcongr
      linarith
    have a3 : 0 ≤ (κ + 1) * M ^ 2 * ε := by positivity
    have a4 : 0 ≤ (κ + 1) * M ^ 3 * ε := by positivity
    have a6 : 0 ≤ (κ + 1) * M * ε := by positivity
    have a7 : 0 ≤ (m : ℝ) * M * ε := by positivity
    unfold remConst
    nlinarith

end HearSurface
