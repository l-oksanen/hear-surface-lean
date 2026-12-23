module

public import Solution.HearSurface.Euclidean.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# The multiplier `B(|D|)` as an operator on `L²(ℝ²)`

For a real test function `B` on `(0, ∞)`:

* `kernelRow hB X`: the row `Y ↦ Re k_B(X - Y)` of the kernel, an element of `L²(ℝ²)`;
  `eucMult B U X = ⟪kernelRow hB X, U⟫` for every `X` (`eucMult_eq_inner`).
* `supConst hB`, `l2Const hB`: the constants of the bounds `|B(|D|) U (X)| ≤ C ‖U‖₂` and
  `‖B(|D|) U‖₂ ≤ C ‖U‖₂`.
* `eucMultL hB`: the operator `B(|D|)` on `L²(ℝ²)`.
* `transl y U = U(· + y)`: translation on `L²(ℝ²)`, which commutes with `B(|D|)`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped InnerProductSpace ENNReal

variable {B : ℝ → ℝ}

/-! ### Kernel rows -/

theorem IsTestFn.memLp_kernelRow (hB : IsTestFn B) (X : E2) :
    MemLp (fun Y ↦ eucKernelRe B (X - Y)) 2 volume :=
  (hB.memLp_eucKernelRe (by norm_num)).comp_measurePreserving
    (volume.measurePreserving_sub_left X)

/-- The kernel row `Y ↦ Re k_B(X - Y)`, as an element of `L²(ℝ²)`. -/
def kernelRow (hB : IsTestFn B) (X : E2) : L2E :=
  (hB.memLp_kernelRow X).toLp _

/-- The constant `‖Re k_B‖₂` of the bound `|B(|D|) U (X)| ≤ C ‖U‖₂`. -/
def supConst (_hB : IsTestFn B) : ℝ :=
  (eLpNorm (eucKernelRe B) 2 volume).toReal

/-- The constant `‖Re k_B‖₁` of the bound `‖B(|D|) U‖₂ ≤ C ‖U‖₂`. -/
def l2Const (_hB : IsTestFn B) : ℝ :=
  (eLpNorm (eucKernelRe B) 1 volume).toReal

theorem supConst_nonneg (hB : IsTestFn B) : 0 ≤ supConst hB := ENNReal.toReal_nonneg

theorem l2Const_nonneg (hB : IsTestFn B) : 0 ≤ l2Const hB := ENNReal.toReal_nonneg

theorem norm_kernelRow (hB : IsTestFn B) (X : E2) : ‖kernelRow hB X‖ = supConst hB := by
  rw [kernelRow, Lp.norm_toLp, supConst]
  congr 1
  exact eLpNorm_comp_measurePreserving (hB.memLp_eucKernelRe (p := 2) (by norm_num)).aestronglyMeasurable
    (volume.measurePreserving_sub_left X)

/-- `B(|D|) U (X) = ⟪k_B(X - ·), U⟫`. -/
theorem eucMult_eq_inner (hB : IsTestFn B) (U : L2E) (X : E2) :
    eucMult B U X = ⟪kernelRow hB X, U⟫_ℝ := by
  rw [eucMult, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (hB.memLp_kernelRow X)] with Y hY
  rw [kernelRow, hY]
  simp [eucKernelRe, mul_comm]

theorem abs_eucMult_le (hB : IsTestFn B) (U : L2E) (X : E2) :
    |eucMult B U X| ≤ supConst hB * ‖U‖ := by
  rw [eucMult_eq_inner hB, ← norm_kernelRow hB X]
  exact abs_real_inner_le_norm _ _

theorem eucMult_congr_ae {U V : E2 → ℝ} (h : U =ᵐ[volume] V) : eucMult B U = eucMult B V := by
  ext X
  exact integral_congr_ae (h.mono fun Y hY ↦ by simp [hY])

theorem eucMult_add (hB : IsTestFn B) (U V : L2E) :
    eucMult B ⇑(U + V) = eucMult B U + eucMult B V := by
  ext X
  rw [Pi.add_apply, eucMult_eq_inner hB, eucMult_eq_inner hB, eucMult_eq_inner hB, inner_add_right]

theorem eucMult_sub (hB : IsTestFn B) (U V : L2E) :
    eucMult B ⇑(U - V) = eucMult B U - eucMult B V := by
  ext X
  rw [Pi.sub_apply, eucMult_eq_inner hB, eucMult_eq_inner hB, eucMult_eq_inner hB, inner_sub_right]

theorem eucMult_smul (hB : IsTestFn B) (s : ℝ) (U : L2E) :
    eucMult B ⇑(s • U) = s • eucMult B U := by
  ext X
  rw [Pi.smul_apply, eucMult_eq_inner hB, eucMult_eq_inner hB, inner_smul_right, smul_eq_mul]

/-- Weak convergence in `L²(ℝ²)` gives pointwise convergence after `B(|D|)`. -/
theorem tendsto_eucMult_of_weak (hB : IsTestFn B) {V : ℕ → L2E} {W : L2E}
    (h : ∀ φ : L2E, Tendsto (fun n ↦ ⟪φ, V n⟫_ℝ) atTop (𝓝 ⟪φ, W⟫_ℝ)) (X : E2) :
    Tendsto (fun n ↦ eucMult B (V n) X) atTop (𝓝 (eucMult B W X)) := by
  simp_rw [eucMult_eq_inner hB]
  exact h _

/-- Convergence in the weak topology gives convergence of the inner products. -/
theorem tendsto_inner_of_tendsto_toWeakSpace {V : ℕ → L2E} {W : L2E}
    (h : Tendsto (fun n ↦ toWeakSpace ℝ L2E (V n)) atTop (𝓝 (toWeakSpace ℝ L2E W)))
    (φ : L2E) : Tendsto (fun n ↦ ⟪φ, V n⟫_ℝ) atTop (𝓝 ⟪φ, W⟫_ℝ) := by
  have hc : Continuous fun x : WeakSpace ℝ L2E ↦ WeakSpace.pairing ℝ L2E x (innerSL ℝ φ) := by
    fun_prop
  have := (hc.tendsto _).comp h
  simpa [Function.comp_def] using this

/-! ### The `L²` bound -/

theorem eLpNorm_eucMult_le (hB : IsTestFn B) (U : L2E) :
    eLpNorm (eucMult B U) 2 volume ≤
      ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm (eucKernelRe B) 1 volume *
        eLpNorm U 2 volume := by
  rw [eucMult_eq_convolution]
  exact eLpNorm_convolution_le _ hB.integrable_eucKernelRe.1 (Lp.aestronglyMeasurable U)
    (by norm_num)

theorem norm_toLp_eucMult_le (hB : IsTestFn B) (U : L2E) :
    ‖(memLp_eucMult hB U).toLp _‖ ≤ l2Const hB * ‖U‖ := by
  rw [Lp.norm_toLp, l2Const, Lp.norm_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top
    ((memLp_one_iff_integrable.2 hB.integrable_eucKernelRe).eLpNorm_ne_top) (Lp.eLpNorm_ne_top U)) ?_
  refine (eLpNorm_eucMult_le hB U).trans ?_
  have h1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  calc ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm (eucKernelRe B) 1 volume * eLpNorm U 2 volume
      ≤ 1 * eLpNorm (eucKernelRe B) 1 volume * eLpNorm U 2 volume := by gcongr
    _ = _ := by rw [one_mul]

/-- The operator `B(|D|)` on `L²(ℝ²)`. -/
def eucMultL (hB : IsTestFn B) : L2E →L[ℝ] L2E :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ (memLp_eucMult hB U).toLp _
      map_add' := fun U V ↦ by
        simp only [eucMult_add hB]
        exact MemLp.toLp_add _ _
      map_smul' := fun s U ↦ by
        simp only [eucMult_smul hB]
        exact MemLp.toLp_const_smul _ _ }
    (l2Const hB) (norm_toLp_eucMult_le hB)

theorem eucMultL_apply (hB : IsTestFn B) (U : L2E) :
    eucMultL hB U = (memLp_eucMult hB U).toLp _ := rfl

theorem coeFn_eucMultL (hB : IsTestFn B) (U : L2E) :
    (eucMultL hB U : E2 → ℝ) =ᵐ[volume] eucMult B U :=
  MemLp.coeFn_toLp (memLp_eucMult hB U)

theorem norm_eucMultL_le (hB : IsTestFn B) (U : L2E) : ‖eucMultL hB U‖ ≤ l2Const hB * ‖U‖ :=
  norm_toLp_eucMult_le hB U

/-! ### Translations -/

/-- The translation `U ↦ U(· + y)` on `L²(ℝ²)`. -/
def transl (y : E2) (U : L2E) : L2E :=
  Lp.compMeasurePreserving (fun X ↦ X + y) (measurePreserving_add_right volume y) U

theorem norm_transl (y : E2) (U : L2E) : ‖transl y U‖ = ‖U‖ :=
  Lp.norm_compMeasurePreserving _ _

theorem eucMult_transl (y : E2) (U : L2E) (X : E2) :
    eucMult B (transl y U) X = eucMult B U (X + y) := by
  unfold transl
  rw [eucMult_congr_ae (Lp.coeFn_compMeasurePreserving U _)]
  simp only [eucMult, Function.comp]
  rw [← integral_add_right_eq_self (fun Z ↦ (eucKernel (fun p ↦ (B p : ℂ)) (X + y - Z)).re *
    U Z) y]
  congr 1
  ext Y
  congr 3
  abel

end HearSurface
