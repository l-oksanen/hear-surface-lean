module

public import Solution.HearSurface.CountableCover.HolderReadings

/-!
# The ambient functions as differential operators

Let `Y` be a closed surface with an embedding into `ℝ^N`.

* `AmbientData.classOp b`: the operator that sends a function with values in the bilinear forms on
  `ℝ^N` to the class of its symmetric part modulo the multiples of the metric `b`. This operator
  has order zero.
* `AmbientData.dispOp`: the operator `Z ↦ disp Z`. This operator has order zero.
* `AmbientData.ddOp`: the operator `Z ↦ dd (disp Z)`. This operator has order one.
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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (Y X) in
/-- The smooth functions with values in `X`, as sections of the trivial bundle. -/
abbrev TrivField := Cₛ^∞⟮𝓡 2; X, Bundle.Trivial Y X⟯

theorem TrivField.contMDiff_coe (f : TrivField Y X) :
    ContMDiff (𝓡 2) 𝓘(ℝ, X) ∞ (fun x ↦ (f x : X)) :=
  ((Trivial.contMDiff_mk_iff (b := fun y : Y ↦ y)).1 f.contMDiff).2

/-- A smooth function as a section of the trivial bundle. -/
def TrivField.mk (f : Y → X) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, X) ∞ f) : TrivField Y X :=
  ⟨f, (Trivial.contMDiff_mk_iff (b := fun y : Y ↦ y)).2 ⟨contMDiff_id, hf⟩⟩

/-- The value of a section of the trivial bundle. -/
def TrivField.val (f : TrivField Y X) (x : Y) : X := f x

namespace TrivField

theorem mk_val (f : Y → X) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, X) ∞ f) (x : Y) :
    (TrivField.mk f hf).val x = f x := rfl

theorem ext_val {f g : TrivField Y X} (h : ∀ x, f.val x = g.val x) : f = g :=
  ContMDiffSection.ext h

theorem contMDiff_val (f : TrivField Y X) : ContMDiff (𝓡 2) 𝓘(ℝ, X) ∞ f.val :=
  f.contMDiff_coe

theorem add_val (f g : TrivField Y X) (x : Y) : (f + g).val x = f.val x + g.val x := rfl

theorem sub_val (f g : TrivField Y X) (x : Y) : (f - g).val x = f.val x - g.val x := rfl

theorem const_smul_val (c : ℝ) (f : TrivField Y X) (x : Y) : (c • f).val x = c • f.val x := rfl

theorem smul_val (g : C^∞⟮𝓡 2, Y; ℝ⟯) (f : TrivField Y X) (x : Y) :
    (g • f).val x = g x • f.val x := by
  unfold val
  rw [ContMDiffSection.coe_smul_contMDiffMap]
  rfl

end TrivField

namespace AmbientData

variable (a : AmbientData Y)

local notation "Eₐ" => EuclideanSpace ℝ (Fin a.N)

/-- The bilinear forms on the ambient space. -/
abbrev Bil : Type := Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ

theorem contMDiff_symm_part (f : TrivField Y a.Bil) :
    ContMDiff (𝓡 2) 𝓘(ℝ, a.Bil) ∞ (fun x ↦ (1 / 2 : ℝ) • (f.val x + (f.val x).flip)) := by
  have h1 : ContDiff ℝ ∞ (fun B : a.Bil ↦ B.flip) := by
    refine contDiff_clm_apply_iff.2 fun v ↦ contDiff_clm_apply_iff.2 fun w ↦ ?_
    exact (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ (fun B : a.Bil ↦ (1 / 2 : ℝ) • (B + B.flip)) :=
    (contDiff_id.add h1).const_smul (1 / 2 : ℝ)
  exact h2.contMDiff.comp f.contMDiff_val

/-- The symmetric tensor of the symmetric part of a function with values in the bilinear forms. -/
def symPart (f : TrivField Y a.Bil) : SymTensor Y :=
  a.ofAmbient _ (a.contMDiff_symm_part f) fun x v w ↦ by
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring

theorem symPart_formAt (f : TrivField Y a.Bil) (x : Y) (u w : E²) :
    (a.symPart f).formAt x u w = (1 / 2 : ℝ) *
      (f.val x (a.J x u) (a.J x w) + f.val x (a.J x w) (a.J x u)) := rfl

theorem ext_formAt {h k : SymTensor Y} (H : ∀ (x : Y) (u w : E²), h.formAt x u w = k.formAt x u w) :
    h = k := SymTensor.ext_form H

theorem formAt_add (h k : SymTensor Y) (x : Y) (u w : E²) :
    (h + k).formAt x u w = h.formAt x u w + k.formAt x u w := rfl

theorem formAt_const_smul (c : ℝ) (h : SymTensor Y) (x : Y) (u w : E²) :
    (c • h).formAt x u w = c * h.formAt x u w := rfl

theorem formAt_smul (g : C^∞⟮𝓡 2, Y; ℝ⟯) (h : SymTensor Y) (x : Y) (u w : E²) :
    (g • h).formAt x u w = g x * h.formAt x u w := SymTensor.form_smul g h x u w

/-- The operator that sends a function to the symmetric tensor of the symmetric part. -/
def symOp : TrivField Y a.Bil →ₗ[ℝ] SymTensor Y where
  toFun := a.symPart
  map_add' f g := ext_formAt fun x v w ↦ by
    rw [formAt_add, symPart_formAt, symPart_formAt, symPart_formAt, TrivField.add_val]
    simp only [_root_.add_apply]
    ring
  map_smul' c f := ext_formAt fun x v w ↦ by
    rw [RingHom.id_apply, formAt_const_smul, symPart_formAt, symPart_formAt,
      TrivField.const_smul_val]
    simp only [_root_.smul_apply, smul_eq_mul]
    ring

theorem symOp_smul (g : C^∞⟮𝓡 2, Y; ℝ⟯) (f : TrivField Y a.Bil) :
    a.symOp (g • f) = g • a.symOp f := by
  refine ext_formAt fun x v w ↦ ?_
  rw [formAt_smul]
  change (a.symPart _).formAt x v w = g x * (a.symPart f).formAt x v w
  rw [symPart_formAt, symPart_formAt, TrivField.smul_val]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

/-- The function with values in the bilinear forms that a symmetric tensor defines. -/
def ambField (h : SymTensor Y) : TrivField Y a.Bil :=
  TrivField.mk (fun x ↦ a.amb h (a.e x)) ((a.contDiff_amb h).contMDiff.comp a.smooth_e)

theorem symOp_ambField (h : SymTensor Y) : a.symOp (a.ambField h) = h := by
  refine ext_formAt fun x v w ↦ ?_
  change (a.symPart _).formAt x v w = _
  rw [symPart_formAt, ambField, TrivField.mk_val, a.amb_symm h _ (a.J x w), amb_e_J]
  ring

/-- The class of the symmetric part of a function modulo the multiples of `b`. -/
def classOp (b : Metric Y) : TrivField Y a.Bil →ₗ[ℝ] ModTensor b := modClass b ∘ₗ a.symOp

theorem classOp_ambField (b : Metric Y) (h : SymTensor Y) :
    a.classOp b (a.ambField h) = modClass b h :=
  congrArg (modClass b) (a.symOp_ambField h)

theorem classOp_mem (b : Metric Y) : a.classOp b ∈
    differentialOperators ℝ C^∞⟮𝓡 2, Y; ℝ⟯ (TrivField Y a.Bil) (ModTensor b) 0 := by
  refine mem_differentialOperators_zero_iff.2 fun g f ↦ ?_
  rw [classOp, LinearMap.comp_apply, symOp_smul, modClass_smul]
  rfl

theorem disp_smul (g : C^∞⟮𝓡 2, Y; ℝ⟯) (Z : SmoothField Y) (x : Y) :
    a.disp (g • Z) x = g x • a.disp Z x := by
  have h1 : (g • Z) x = g x • Z x := by
    rw [ContMDiffSection.coe_smul_contMDiffMap]
    rfl
  rw [disp, h1]
  exact map_smul (a.J x) (g x) (Z x)

/-- The operator `Z ↦ disp Z`. -/
def dispOp : SmoothField Y →ₗ[ℝ] TrivField Y Eₐ where
  toFun Z := TrivField.mk (a.disp Z) (a.contMDiff_disp Z)
  map_add' Z W := TrivField.ext_val fun x ↦ a.disp_add Z W x
  map_smul' c Z := TrivField.ext_val fun x ↦ map_smul (a.J x) c (Z x)

theorem dispOp_val (Z : SmoothField Y) (x : Y) : (a.dispOp Z).val x = a.disp Z x := rfl

theorem dispOp_mem : a.dispOp ∈
    differentialOperators ℝ C^∞⟮𝓡 2, Y; ℝ⟯ (SmoothField Y) (TrivField Y Eₐ) 0 := by
  refine mem_differentialOperators_zero_iff.2 fun g Z ↦ TrivField.ext_val fun x ↦ ?_
  rw [TrivField.smul_val]
  exact a.disp_smul g Z x

/-- The Leibniz rule for the derivative of the ambient function of a vector field. -/
theorem dd_disp_smul (g : C^∞⟮𝓡 2, Y; ℝ⟯) (Z : SmoothField Y) (x : Y) :
    a.dd (a.disp (g • Z)) x = g x • a.dd (a.disp Z) x + (a.dd g x).smulRight (a.disp Z x) := by
  have h0 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) g x := g.contMDiff.mdifferentiable (by simp) x
  have h1 := (a.hasFDerivAt_comp_P h0).smul (a.hasFDerivAt_comp_P (a.mdifferentiableAt_disp Z x))
  have h2 : a.disp (g • Z) ∘ a.P = (g ∘ a.P) • (a.disp Z ∘ a.P) :=
    funext fun y ↦ a.disp_smul g Z (a.P y)
  rw [dd, h2]
  refine h1.fderiv.trans ?_
  simp only [comp_apply, a.P_e]

theorem dd_disp_const_smul (c : ℝ) (Z : SmoothField Y) (x : Y) :
    a.dd (a.disp (c • Z)) x = c • a.dd (a.disp Z) x := by
  have h2 : a.disp (c • Z) ∘ a.P = c • (a.disp Z ∘ a.P) :=
    funext fun y ↦ map_smul (a.J (a.P y)) c (Z (a.P y))
  rw [dd, h2]
  exact ((a.hasFDerivAt_comp_P (a.mdifferentiableAt_disp Z x)).const_smul c).fderiv

/-- The operator `Z ↦ dd (disp Z)`. -/
def ddOp : SmoothField Y →ₗ[ℝ] TrivField Y (Eₐ →L[ℝ] Eₐ) where
  toFun Z := TrivField.mk (a.dd (a.disp Z)) (a.contMDiff_dd (a.contMDiff_disp Z))
  map_add' Z W := TrivField.ext_val fun x ↦ a.dd_disp_add Z W x
  map_smul' c Z := TrivField.ext_val fun x ↦ a.dd_disp_const_smul c Z x

theorem ddOp_val (Z : SmoothField Y) (x : Y) : (a.ddOp Z).val x = a.dd (a.disp Z) x := rfl

theorem ddOp_mem : a.ddOp ∈
    differentialOperators ℝ C^∞⟮𝓡 2, Y; ℝ⟯ (SmoothField Y) (TrivField Y (Eₐ →L[ℝ] Eₐ)) 1 := by
  refine mem_differentialOperators_succ_iff.2 fun f ↦ mem_differentialOperators_zero_iff.2
    fun g Z ↦ TrivField.ext_val fun x ↦ ?_
  have h1 : ∀ W : SmoothField Y, (smulCommutator ℝ f a.ddOp W).val x =
      (a.dd f x).smulRight (a.disp W x) := fun W ↦ by
    rw [smulCommutator_apply_apply, TrivField.sub_val, TrivField.smul_val, ddOp_val, ddOp_val,
      dd_disp_smul, add_sub_cancel_left]
  rw [TrivField.smul_val, h1, h1, disp_smul]
  ext v i
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end AmbientData

end HearSurface
