module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Nonnegative times as squares of lengths

The map `v ↦ |v|²` from the plane to `[0, ∞)` carries the Lebesgue measure of the plane to `π` times
the Lebesgue measure. Therefore an integral over the times `t_j ≥ 0` is an integral over a full
vector space, without a boundary (`integral_orthant_eq`).
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set
open scoped ENNReal

/-- The model plane `ℝ²`. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The map `v ↦ |v|²` carries `π⁻¹ dv` to the Lebesgue measure on `[0, ∞)`. -/
theorem measurePreserving_normSq :
    MeasurePreserving (fun v : E2 ↦ ‖v‖ ^ 2) (ENNReal.ofReal Real.pi⁻¹ • volume)
      (volume.restrict (Ici (0 : ℝ))) := by
  have hm : Measurable fun v : E2 ↦ ‖v‖ ^ 2 := measurable_norm.pow_const 2
  have hball : ∀ r : ℝ, (ENNReal.ofReal Real.pi⁻¹ • (volume : Measure E2)) (Metric.ball 0 r) =
      ENNReal.ofReal r ^ 2 := fun r ↦ by
    rw [smul_apply, EuclideanSpace.volume_ball_fin_two, smul_eq_mul, mul_comm, mul_assoc]
    have : ENNReal.ofReal Real.pi * ENNReal.ofReal Real.pi⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one]
    rw [this, mul_one]
  have hlt : ∀ b : ℝ, (fun v : E2 ↦ ‖v‖ ^ 2) ⁻¹' Iio b = Metric.ball 0 (√b) := fun b ↦ by
    ext v
    rw [mem_preimage, mem_Iio, mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _)]
  have hIio : ∀ b : ℝ, (Measure.map (fun v : E2 ↦ ‖v‖ ^ 2) (ENNReal.ofReal Real.pi⁻¹ • volume))
      (Iio b) = ENNReal.ofReal b := fun b ↦ by
    rw [Measure.map_apply hm measurableSet_Iio, hlt, hball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    rcases le_total 0 b with hb | hb
    · rw [Real.sq_sqrt hb]
    · rw [Real.sqrt_eq_zero_of_nonpos hb, ENNReal.ofReal_of_nonpos hb]; simp
  have : IsLocallyFiniteMeasure
      (Measure.map (fun v : E2 ↦ ‖v‖ ^ 2) (ENNReal.ofReal Real.pi⁻¹ • volume)) :=
    ⟨fun x ↦ ⟨Iio (x + 1), Iio_mem_nhds (by linarith), by rw [hIio]; exact ENNReal.ofReal_lt_top⟩⟩
  refine ⟨hm, Measure.ext_of_Ico _ _ fun a b hab ↦ ?_⟩
  have h1 : Ico a b = Iio b \ Iio a := by ext x; simp
  have hR : ∀ b : ℝ, (volume.restrict (Ici (0 : ℝ))) (Iio b) = ENNReal.ofReal b := fun b ↦ by
    rw [Measure.restrict_apply measurableSet_Iio]
    have : Iio b ∩ Ici 0 = Ico 0 b := by ext x; simp [and_comm]
    rw [this, Real.volume_Ico, sub_zero]
  rw [h1, measure_sdiff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
      (by rw [hIio]; exact ENNReal.ofReal_ne_top),
    measure_sdiff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
      (by rw [hR]; exact ENNReal.ofReal_ne_top), hIio, hIio, hR, hR]

instance : SigmaFinite (ENNReal.ofReal Real.pi⁻¹ • (volume : Measure E2)) :=
  inferInstanceAs (SigmaFinite (Real.toNNReal Real.pi⁻¹ • (volume : Measure E2)))

/-- The measure `π⁻¹ dv` in each of the variables. -/
def polarVol (k : ℕ) : Measure (Fin k → E2) :=
  Measure.pi fun _ ↦ ENNReal.ofReal Real.pi⁻¹ • volume

theorem polarVol_eq (k : ℕ) : polarVol k = ENNReal.ofReal Real.pi⁻¹ ^ k • volume := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, volume_pi_pi]
  simp [Finset.prod_mul_distrib]

/-- **Integrals over nonnegative times** are integrals over the vectors `v_j` with
`t_j = |v_j|²`. -/
theorem integral_orthant_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    (f : (Fin k → ℝ) → F) (hf : AEStronglyMeasurable f (volume.restrict (Set.pi univ fun _ ↦ Ici 0))) :
    ∫ t in Set.pi univ fun _ : Fin k ↦ Ici (0 : ℝ), f t =
      (Real.pi⁻¹) ^ k • ∫ v : Fin k → E2, f fun j ↦ ‖v j‖ ^ 2 := by
  have hr : (volume : Measure (Fin k → ℝ)).restrict (Set.pi univ fun _ ↦ Ici 0) =
      Measure.pi fun _ ↦ volume.restrict (Ici (0 : ℝ)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hp : MeasurePreserving (fun (v : Fin k → E2) j ↦ ‖v j‖ ^ 2) (polarVol k)
      (Measure.pi fun _ ↦ volume.restrict (Ici (0 : ℝ))) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_normSq
  rw [hr] at hf ⊢
  rw [← hp.map_eq] at hf ⊢
  rw [integral_map hp.measurable.aemeasurable hf, polarVol_eq, integral_smul_measure]
  simp [Real.pi_pos.le]

end HearSurface
