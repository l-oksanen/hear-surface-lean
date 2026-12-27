module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The area of a thin shell of a function with nonzero gradient

* `HearSurface.volume_shell_le`: if a partial derivative of `g` has absolute value at least `c` on a
  square of side `2ρ`, then the part of the square where `g` lies in an interval of length `w` has
  area at most `2ρ w / c`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set

/-- If the derivative of `g` has absolute value at least `c` on an interval `I`, then the part of `I`
where `g` lies in an interval of length `w` has length at most `w / c`. -/
theorem volume_shell_interval_le {g g' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) {c : ℝ}
    (hc : 0 < c) (hg : ∀ t ∈ I, HasDerivAt g (g' t) t ∧ c ≤ |g' t|) (a w : ℝ) :
    volume {t | t ∈ I ∧ g t ∈ Icc a (a + w)} ≤ ENNReal.ofReal (w / c) := by
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun s hs t ht ↦ ?_)
  wlog hst : s < t generalizing s t
  · rcases (not_lt.1 hst).eq_or_lt with rfl | h
    · simp
    · rw [edist_comm]; exact this t ht s hs h
  have hsub : Icc s t ⊆ I := hI.out hs.1 ht.1
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope g g' hst
    (fun x hx ↦ (hg x (hsub hx)).1.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hg x (hsub (Ioo_subset_Icc_self hx))).1)
  have h1 := (hg u (hsub (Ioo_subset_Icc_self hu))).2
  have hpos : 0 < t - s := sub_pos.2 hst
  rw [hu', abs_div, abs_of_pos hpos, le_div_iff₀ hpos] at h1
  have h2 : |g t - g s| ≤ w := by
    rw [abs_le]; constructor <;> linarith [hs.2.1, hs.2.2, ht.2.1, ht.2.2]
  rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_pos hpos]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hc]; linarith

/-- **The area of a thin shell.** -/
theorem volume_shell_le {g : EuclideanSpace ℝ (Fin 2) → ℝ} {ξ₀ : EuclideanSpace ℝ (Fin 2)}
    {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (i₀ : Fin 2)
    (hg : ∀ ξ, (∀ i, |ξ i - ξ₀ i| < ρ) → DifferentiableAt ℝ g ξ ∧
      c ≤ |fderiv ℝ g ξ (EuclideanSpace.single i₀ 1)|) (a : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    volume {ξ | (∀ i, |ξ i - ξ₀ i| < ρ) ∧ g ξ ∈ Icc a (a + w)} ≤
      ENNReal.ofReal (2 * ρ * (w / c)) := by
  set Q : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ∀ i, |ξ i - ξ₀ i| < ρ} with hQ
  have hQo : IsOpen Q := by
    have : Q = ⋂ i, {ξ | |ξ i - ξ₀ i| < ρ} := by ext; simp [hQ]
    rw [this]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const
  set A : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | (∀ i, |ξ i - ξ₀ i| < ρ) ∧ g ξ ∈ Icc a (a + w)}
  have hA : MeasurableSet A := by
    have hcont : ContinuousOn g Q := fun ξ hξ ↦ (hg ξ hξ).1.continuousAt.continuousWithinAt
    obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hcont _ (isClosed_Icc (a := a) (b := a + w))
    have : A = u ∩ Q := by rw [← hu']; ext ξ; exact and_comm
    rw [this]
    exact hu.measurableSet.inter hQo.measurableSet
  -- the coordinates, the coordinate `i₀` first
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × (Fin 1 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) i₀)
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) i₀).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let ins : ℝ → (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun t u ↦
    WithLp.toLp 2 (i₀.insertNth (α := fun _ ↦ ℝ) t u)
  have hes : ∀ t u, e.symm (t, u) = ins t u := fun t u ↦ rfl
  have hins0 : ∀ t u, ins t u i₀ = t := fun t u ↦ by simp [ins]
  have hins1 : ∀ t u i, ins t u (i₀.succAbove i) = u i := fun t u i ↦ by simp [ins]
  have hline : ∀ t u, ins t u = ins 0 u + t • EuclideanSpace.single i₀ 1 := by
    intro t u
    ext i
    refine Fin.succAboveCases i₀ ?_ (fun k ↦ ?_) i
    · simp [hins0]
    · simp [hins1]
  have hder : ∀ t u, HasDerivAt (fun t ↦ ins t u) (EuclideanSpace.single i₀ 1) t := by
    intro t u
    have h1 : HasDerivAt (fun t : ℝ ↦ ins 0 u + t • EuclideanSpace.single i₀ (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)) t :=
      ((hasDerivAt_id t).smul_const _).const_add _
    rw [one_smul] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hline s u)
  set b := ξ₀ (i₀.succAbove 0)
  set B : Set (Fin 1 → ℝ) := univ.pi fun _ ↦ Ioo (b - ρ) (b + ρ)
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hvB : volume B = ENNReal.ofReal (2 * ρ) := by
    rw [Real.volume_pi_Ioo, Fin.prod_univ_one]; congr 1; ring
  have hslice : ∀ u, volume ((fun t ↦ (t, u)) ⁻¹' (e.symm ⁻¹' A)) ≤
      B.indicator (fun _ ↦ ENNReal.ofReal (w / c)) u := by
    intro u
    by_cases hu : u ∈ B
    · rw [indicator_of_mem hu]
      have hu0 : |u 0 - b| < ρ := by
        have := hu 0 (mem_univ _); rw [abs_lt]; constructor <;> linarith [this.1, this.2]
      have hmem : ∀ t, |t - ξ₀ i₀| < ρ → ∀ i, |ins t u i - ξ₀ i| < ρ := fun t ht i ↦ by
        refine Fin.succAboveCases i₀ ?_ (fun k ↦ ?_) i
        · rw [hins0]; exact ht
        · rw [hins1, Subsingleton.elim k 0]; exact hu0
      refine le_trans (measure_mono ?_) (volume_shell_interval_le (g := fun t ↦ g (ins t u))
        (g' := fun t ↦ fderiv ℝ g (ins t u) (EuclideanSpace.single i₀ 1))
        (I := Ioo (ξ₀ i₀ - ρ) (ξ₀ i₀ + ρ)) ordConnected_Ioo hc (fun t ht ↦ ?_) a w)
      · intro t ht
        have ht' : ins t u ∈ A := ht
        refine ⟨?_, ht'.2⟩
        have := ht'.1 i₀
        rw [hins0, abs_lt] at this
        constructor <;> linarith [this.1, this.2]
      · have h1 := hg (ins t u) (hmem t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))
        exact ⟨HasFDerivAt.comp_hasDerivAt t h1.1.hasFDerivAt (hder t u), h1.2⟩
    · rw [indicator_of_notMem hu]
      have : (fun t ↦ (t, u)) ⁻¹' (e.symm ⁻¹' A) = ∅ := by
        refine eq_empty_of_forall_notMem fun t ht ↦ hu fun i _ ↦ ?_
        have ht' : ins t u ∈ A := ht
        have := ht'.1 (i₀.succAbove i)
        rw [hins1, abs_lt, Subsingleton.elim i 0] at this
        rw [Subsingleton.elim i 0]
        constructor <;> linarith [this.1, this.2]
      rw [this, measure_empty]
  have hmA : MeasurableSet (e.symm ⁻¹' A) := e.symm.measurable hA
  calc volume A = volume (e.symm ⁻¹' A) := ((he.symm e).measure_preimage_equiv A).symm
    _ = ∫⁻ u, volume ((fun t ↦ (t, u)) ⁻¹' (e.symm ⁻¹' A)) := by
        rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmA]
    _ ≤ ∫⁻ u, B.indicator (fun _ ↦ ENNReal.ofReal (w / c)) u := lintegral_mono hslice
    _ = ENNReal.ofReal (2 * ρ * (w / c)) := by
        rw [lintegral_indicator hB, setLIntegral_const, hvB,
          ← ENNReal.ofReal_mul (by positivity), mul_comm]

end HearSurface
