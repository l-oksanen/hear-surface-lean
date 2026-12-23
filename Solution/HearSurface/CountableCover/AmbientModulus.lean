module

public import Solution.HearSurface.CountableCover.SliceAmbient

/-!
# The modulus of continuity on the surface

* `AmbientData.mod`: the modulus of continuity `|e x - e y|^(1/2)`.
* `AmbientData.exists_hBound`: a smooth function on the surface has a bound for this modulus.
* `AmbientData.exists_c2Bound`: a smooth function with compact support has bounds for the
  derivatives up to order two.
* `AmbientData.disp_add`, `AmbientData.dd_disp_add`: the ambient functions of a vector field depend
  linearly on the field.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function
open scoped Manifold ContDiff

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

local notation "E²" => EuclideanSpace ℝ (Fin 2)

namespace AmbientData

variable (a : AmbientData Y)

local notation "Eₐ" => EuclideanSpace ℝ (Fin a.N)

/-- The modulus of continuity of the Hölder exponent `1/2`. -/
def mod (x y : Y) : ℝ := √‖a.e x - a.e y‖

theorem mod_nonneg (x y : Y) : 0 ≤ a.mod x y := Real.sqrt_nonneg _

theorem exists_mod_bound : ∃ κ, 0 ≤ κ ∧ ∀ x y, ‖a.e x - a.e y‖ ≤ κ * a.mod x y := by
  obtain ⟨R, hR⟩ := (isCompact_range a.smooth_e.continuous).isBounded.exists_norm_le
  refine ⟨√(R + R), Real.sqrt_nonneg _, fun x y ↦ ?_⟩
  have h1 : ‖a.e x - a.e y‖ ≤ R + R :=
    (norm_sub_le _ _).trans (add_le_add (hR _ ⟨x, rfl⟩) (hR _ ⟨y, rfl⟩))
  calc ‖a.e x - a.e y‖ = √‖a.e x - a.e y‖ * √‖a.e x - a.e y‖ :=
        (Real.mul_self_sqrt (norm_nonneg _)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _)

theorem exists_c2Bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Eₐ → V}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ∃ M, C2Bound f M := 
  C2Bound.exists_of_hasCompactSupport (hf.of_le (by simp)) hc

theorem exists_c2Bound_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Eₐ → V}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ∃ M, C2Bound (fderiv ℝ f) M :=
  a.exists_c2Bound (hf.fderiv_right (by simp)) (hc.fderiv ℝ)

theorem cutoff_e {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Y → V) (x : Y) :
    a.χ (a.e x) • g (a.P (a.e x)) = g x := by
  rw [a.χ_eq x _ (by simpa using a.δ₀_pos), one_smul, a.P_e]

theorem exists_hBound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Y → V}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ g) : ∃ M, HBound a.mod g M := by
  obtain ⟨M, hM⟩ := a.exists_c2Bound (a.contDiff_cutoff le_rfl (a.contDiffOn_comp_P le_rfl hg))
    (a.hasCompactSupport_cutoff _)
  obtain ⟨κ, hκ, hκ'⟩ := a.exists_mod_bound
  have h0 := hM.nonneg
  refine ⟨M + M * κ, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := hM.norm_le (a.e x)
    rw [comp_apply, a.cutoff_e] at h1
    nlinarith
  · have h1 := hM.lipschitz (a.e x) (a.e y)
    rw [comp_apply, comp_apply, a.cutoff_e, a.cutoff_e] at h1
    have h2 := mul_le_mul_of_nonneg_left (hκ' x y) h0
    nlinarith [mul_nonneg h0 (a.mod_nonneg x y)]

theorem disp_add (Z W : SmoothField Y) (x : Y) : a.disp (Z + W) x = a.disp Z x + a.disp W x :=
  map_add (a.J x) (Z x) (W x)

theorem disp_sub (Z W : SmoothField Y) (x : Y) : a.disp (Z - W) x = a.disp Z x - a.disp W x :=
  map_sub (a.J x) (Z x) (W x)

theorem disp_zero (x : Y) : a.disp 0 x = 0 := map_zero (a.J x)

theorem dd_disp_add (Z W : SmoothField Y) (x : Y) :
    a.dd (a.disp (Z + W)) x = a.dd (a.disp Z) x + a.dd (a.disp W) x := by
  have h1 := (a.hasFDerivAt_comp_P (a.mdifferentiableAt_disp Z x)).add
    (a.hasFDerivAt_comp_P (a.mdifferentiableAt_disp W x))
  have h2 : a.disp (Z + W) ∘ a.P = (a.disp Z ∘ a.P) + (a.disp W ∘ a.P) :=
    funext fun y ↦ a.disp_add Z W (a.P y)
  rw [dd, h2]
  exact h1.fderiv

theorem dd_disp_zero (x : Y) : a.dd (a.disp 0) x = 0 := by
  have h2 : a.disp 0 ∘ a.P = fun _ ↦ 0 := funext fun y ↦ a.disp_zero (a.P y)
  rw [dd, h2, fderiv_const_apply]

theorem dd_disp_sub (Z W : SmoothField Y) (x : Y) :
    a.dd (a.disp (Z - W)) x = a.dd (a.disp Z) x - a.dd (a.disp W) x := by
  rw [eq_sub_iff_add_eq, ← dd_disp_add, sub_add_cancel]

end AmbientData

end HearSurface
