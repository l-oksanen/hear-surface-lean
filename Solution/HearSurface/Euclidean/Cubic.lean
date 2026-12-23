module

public import Solution.HearSurface.Euclidean.Multiplier
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
public import TauCeti.Analysis.Convex.Uniform.Basic

/-!
# The Euclidean cubic functional (§4.1, §4.3)

* `cubicJ0 a U = ∫ (a(|D|) U)³ dX` (9), `supJ0 a = L` and `IsEucMaximizer a U`.
* The trilinear estimate `|J₀(U)| ≤ C ‖U‖³` (`abs_cubicJ0_le`), the homogeneity and the
  translation invariance of `J₀`.
* The splitting of `J₀` along weakly convergent sequences (`tendsto_cubicJ0_split`), the
  Euclidean form of item 2 of **Lemma 13**.
* The existence of a Euclidean maximizer if `J₀` takes a positive value
  (`exists_isEucMaximizer`), the Euclidean part of item 1 of **Lemma 14**. The proof is the
  argument of Lemma 14 with translations in place of the centers.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped InnerProductSpace ENNReal

/-! ### Definitions -/

/-- The Euclidean cubic functional `J₀(U) = ∫_{ℝ²} (a(|D|) U)³ dX` of (9). -/
def cubicJ0 (a : ℝ → ℝ) (U : L2E) : ℝ :=
  ∫ X, (eucMult a U X) ^ 3

/-- The supremum `L` of `J₀` on the unit sphere of the real `L²(ℝ²)`. -/
def supJ0 (a : ℝ → ℝ) : ℝ :=
  sSup (cubicJ0 a '' {U | ‖U‖ = 1})

/-- `U` is a **Euclidean maximizer**: a unit vector of `L²(ℝ²)` with `J₀(U) = L`. -/
def IsEucMaximizer (a : ℝ → ℝ) (U : L2E) : Prop :=
  ‖U‖ = 1 ∧ cubicJ0 a U = supJ0 a

variable {a : ℝ → ℝ}

/-! ### Square integrals and cubes -/

theorem integral_sq_eq_norm_sq (U : L2E) : ∫ X, U X ^ 2 = ‖U‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
  simp [sq]

theorem integral_sq_eucMult (hB : IsTestFn a) (U : L2E) :
    ∫ X, eucMult a U X ^ 2 = ‖eucMultL hB U‖ ^ 2 := by
  rw [← integral_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_eucMultL hB U] with X hX
  rw [hX]

theorem integrable_sq_eucMult (hB : IsTestFn a) (U : L2E) :
    Integrable fun X ↦ eucMult a U X ^ 2 :=
  (memLp_eucMult hB U).integrable_sq

theorem aestronglyMeasurable_eucMult (hB : IsTestFn a) (U : L2E) :
    AEStronglyMeasurable (eucMult a U) :=
  (memLp_eucMult hB U).aestronglyMeasurable

/-- A bounded function times an integrable function is integrable. -/
theorem integrable_bdd_mul' {f g : E2 → ℝ} {M : ℝ} (hg : Integrable g)
    (hf : AEStronglyMeasurable f) (hM : ∀ X, |f X| ≤ M) : Integrable fun X ↦ f X * g X :=
  hg.bdd_mul hf (Eventually.of_forall fun X ↦ by simpa using hM X)

theorem integrable_cube_eucMult (hB : IsTestFn a) (U : L2E) :
    Integrable fun X ↦ eucMult a U X ^ 3 := by
  have := integrable_bdd_mul' (integrable_sq_eucMult hB U) (aestronglyMeasurable_eucMult hB U)
    (abs_eucMult_le hB U)
  simpa [pow_succ, mul_comm] using this

/-- **The trilinear estimate** in the plane: `|J₀(U)| ≤ C ‖U‖³`. -/
theorem abs_cubicJ0_le (hB : IsTestFn a) (U : L2E) :
    |cubicJ0 a U| ≤ supConst hB * l2Const hB ^ 2 * ‖U‖ ^ 3 := by
  set M := supConst hB * ‖U‖
  have hM0 : 0 ≤ M := mul_nonneg (supConst_nonneg hB) (norm_nonneg U)
  calc |cubicJ0 a U| ≤ ∫ X, |eucMult a U X ^ 3| := abs_integral_le_integral_abs
    _ ≤ ∫ X, M * eucMult a U X ^ 2 := by
        refine integral_mono (integrable_cube_eucMult hB U).abs
          ((integrable_sq_eucMult hB U).const_mul M) fun X ↦ ?_
        rw [abs_pow, pow_succ', ← sq_abs (eucMult a U X)]
        exact mul_le_mul_of_nonneg_right (abs_eucMult_le hB U X) (sq_nonneg _)
    _ = M * ‖eucMultL hB U‖ ^ 2 := by rw [integral_const_mul, integral_sq_eucMult]
    _ ≤ M * (l2Const hB * ‖U‖) ^ 2 := by
        gcongr
        exact norm_eucMultL_le hB U
    _ = _ := by ring

/-- `J₀` is homogeneous of degree three. -/
theorem cubicJ0_smul (hB : IsTestFn a) (s : ℝ) (U : L2E) :
    cubicJ0 a (s • U) = s ^ 3 * cubicJ0 a U := by
  rw [cubicJ0, cubicJ0, eucMult_smul hB, ← integral_const_mul]
  simp [mul_pow]

theorem cubicJ0_zero (hB : IsTestFn a) : cubicJ0 a 0 = 0 := by
  simpa using cubicJ0_smul hB 0 0

/-- `J₀` is invariant under translations. -/
theorem cubicJ0_transl (y : E2) (U : L2E) : cubicJ0 a (transl y U) = cubicJ0 a U := by
  simp only [cubicJ0, eucMult_transl]
  exact integral_add_right_eq_self (fun X ↦ eucMult a U X ^ 3) y

theorem bddAbove_cubicJ0 (hB : IsTestFn a) : BddAbove (cubicJ0 a '' {U | ‖U‖ = 1}) := by
  refine ⟨supConst hB * l2Const hB ^ 2, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  have := abs_cubicJ0_le hB U
  rw [show ‖U‖ = 1 from hU, one_pow, mul_one] at this
  exact (le_abs_self _).trans this

/-- `J₀(U) ≤ L ‖U‖³`. -/
theorem cubicJ0_le_supJ0_mul (hB : IsTestFn a) (U : L2E) :
    cubicJ0 a U ≤ supJ0 a * ‖U‖ ^ 3 := by
  rcases eq_or_ne U 0 with rfl | hU
  · simp [cubicJ0_zero hB]
  · have hn : ‖U‖ ≠ 0 := norm_ne_zero_iff.2 hU
    have h1 : ‖‖U‖⁻¹ • U‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h2 := le_csSup (bddAbove_cubicJ0 hB) ⟨_, h1, rfl⟩
    have h3 : U = ‖U‖ • (‖U‖⁻¹ • U) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    calc cubicJ0 a U = ‖U‖ ^ 3 * cubicJ0 a (‖U‖⁻¹ • U) := by
          conv_lhs => rw [h3]
          rw [cubicJ0_smul hB]
      _ ≤ ‖U‖ ^ 3 * supJ0 a := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := mul_comm _ _

/-! ### Splitting along weakly convergent sequences -/

/-- **Lemma 13, item 2**, Euclidean form: if `V_n ⇀ W` weakly in `L²(ℝ²)` and `‖V_n‖₂` is
bounded, then `J₀(V_n) = J₀(W) + J₀(V_n - W) + o(1)`. -/
theorem tendsto_cubicJ0_split (hB : IsTestFn a) {V : ℕ → L2E} {W : L2E} {K : ℝ}
    (hw : ∀ φ : L2E, Tendsto (fun n ↦ ⟪φ, V n⟫_ℝ) atTop (𝓝 ⟪φ, W⟫_ℝ))
    (hK : ∀ n, ‖V n‖ ≤ K) :
    Tendsto (fun n ↦ cubicJ0 a (V n) - cubicJ0 a W - cubicJ0 a (V n - W)) atTop (𝓝 0) := by
  set p := eucMult a W
  set q : ℕ → E2 → ℝ := fun n ↦ eucMult a ⇑(V n - W)
  set M := supConst hB * (K + ‖W‖)
  have hM : ∀ n X, |q n X| ≤ M := fun n X ↦ by
    refine (abs_eucMult_le hB _ X).trans (mul_le_mul_of_nonneg_left ?_ (supConst_nonneg hB))
    exact (norm_sub_le _ _).trans (by linarith [hK n])
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hpM : ∀ X, |p X| ≤ supConst hB * ‖W‖ := abs_eucMult_le hB W
  have hq0 : ∀ X, Tendsto (fun n ↦ q n X) atTop (𝓝 0) := fun X ↦ by
    have : ∀ φ : L2E, Tendsto (fun n ↦ ⟪φ, V n - W⟫_ℝ) atTop (𝓝 ⟪φ, (0 : L2E)⟫_ℝ) := by
      intro φ
      simpa [inner_sub_right] using (hw φ).sub_const ⟪φ, W⟫_ℝ
    have h := this (kernelRow hB X)
    rw [inner_zero_right] at h
    refine h.congr fun n ↦ ?_
    simp only [q]
    rw [eucMult_eq_inner hB]
  have hVq : ∀ n, eucMult a ⇑(V n) = p + q n := fun n ↦ by
    simp only [q, eucMult_sub hB, p]
    abel
  have hpm := aestronglyMeasurable_eucMult hB W
  have hqm : ∀ n, AEStronglyMeasurable (q n) := fun n ↦ aestronglyMeasurable_eucMult hB _
  have hp2 := integrable_sq_eucMult hB W
  have hq2 : ∀ n, Integrable fun X ↦ q n X ^ 2 := fun n ↦ integrable_sq_eucMult hB _
  -- the two mixed terms
  have hI1 : ∀ n, Integrable fun X ↦ q n X * p X ^ 2 := fun n ↦
    integrable_bdd_mul' hp2 (hqm n) (hM n)
  have hI2 : ∀ n, Integrable fun X ↦ p X * q n X ^ 2 := fun n ↦
    integrable_bdd_mul' (hq2 n) hpm hpM
  have hI3 : ∀ n, Integrable fun X ↦ p X ^ 2 * q n X ^ 2 := fun n ↦ by
    have := integrable_bdd_mul' hp2 ((hqm n).pow 2) (M := M ^ 2) fun X ↦ by
      rw [Pi.pow_apply, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM n X) 2
    simpa [mul_comm] using this
  have hsplit : ∀ n, cubicJ0 a (V n) - cubicJ0 a W - cubicJ0 a (V n - W) =
      3 * (∫ X, q n X * p X ^ 2) + 3 * ∫ X, p X * q n X ^ 2 := fun n ↦ by
    have hJW : cubicJ0 a W = ∫ X, p X ^ 3 := rfl
    have hJr : cubicJ0 a (V n - W) = ∫ X, q n X ^ 3 := rfl
    have hJV : cubicJ0 a (V n) = ∫ X, (p X ^ 3 + q n X ^ 3 +
        (3 * (q n X * p X ^ 2) + 3 * (p X * q n X ^ 2))) := by
      simp only [cubicJ0, hVq n, Pi.add_apply]
      congr 1
      ext X
      ring
    have i1 : Integrable fun X ↦ p X ^ 3 := integrable_cube_eucMult hB W
    have i2 : Integrable fun X ↦ q n X ^ 3 := integrable_cube_eucMult hB _
    have i3 : Integrable fun X ↦ 3 * (q n X * p X ^ 2) := (hI1 n).const_mul 3
    have i4 : Integrable fun X ↦ 3 * (p X * q n X ^ 2) := (hI2 n).const_mul 3
    have i12 : Integrable fun X ↦ p X ^ 3 + q n X ^ 3 := i1.add i2
    have i34 : Integrable fun X ↦ 3 * (q n X * p X ^ 2) + 3 * (p X * q n X ^ 2) := i3.add i4
    rw [hJV, hJW, hJr, integral_add i12 i34, integral_add i1 i2, integral_add i3 i4,
      integral_const_mul, integral_const_mul]
    ring
  simp_rw [hsplit]
  -- the first mixed term tends to zero by dominated convergence
  have hT1 : Tendsto (fun n ↦ ∫ X, q n X * p X ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun X ↦ M * p X ^ 2)
      (fun n ↦ (hI1 n).1) (hp2.const_mul M) (fun n ↦ Eventually.of_forall fun X ↦ ?_)
      (Eventually.of_forall fun X ↦ (hq0 X).mul_const (p X ^ 2))
    · simpa using this
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (p X))]
      exact mul_le_mul_of_nonneg_right (hM n X) (sq_nonneg _)
  -- the second mixed term: `|p| q² ≤ ε q²/2 + p² q²/(2ε)`
  have hT3 : Tendsto (fun n ↦ ∫ X, p X ^ 2 * q n X ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun X ↦ M ^ 2 * p X ^ 2)
      (fun n ↦ (hI3 n).1) (hp2.const_mul _)
      (fun n ↦ Eventually.of_forall fun X ↦ ?_)
      (Eventually.of_forall fun X ↦ ((hq0 X).pow 2).const_mul (p X ^ 2))
    · simpa using this
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (p X)),
        abs_of_nonneg (sq_nonneg _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM n X) 2
  set N := (l2Const hB * (K + ‖W‖)) ^ 2
  have hN : ∀ n, ∫ X, q n X ^ 2 ≤ N := fun n ↦ by
    simp only [q]
    rw [integral_sq_eucMult hB]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_eucMultL_le hB _).trans ?_) 2
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hK n]))
      (l2Const_nonneg hB)
  have hT2 : Tendsto (fun n ↦ ∫ X, p X * q n X ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set ε := δ / (N + 1)
    have hN0 : 0 ≤ N := sq_nonneg _
    have hε : 0 < ε := div_pos hδ (by linarith)
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hT3 (ε * δ) (mul_pos hε hδ)
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have h3 := hn₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun X ↦ by positivity)] at h3
    rw [Real.dist_eq, sub_zero]
    have hpt : ∀ X, |p X * q n X ^ 2| ≤ ε / 2 * q n X ^ 2 + (2 * ε)⁻¹ * (p X ^ 2 * q n X ^ 2) :=
      fun X ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (q n X))]
        have h : 0 ≤ (ε * |q n X| - |p X| * |q n X|) ^ 2 := sq_nonneg _
        have e1 : (|p X| * |q n X|) ^ 2 = p X ^ 2 * q n X ^ 2 := by
          rw [mul_pow, sq_abs, sq_abs]
        have e2 : |q n X| ^ 2 = q n X ^ 2 := sq_abs _
        rw [show (2 * ε)⁻¹ * (p X ^ 2 * q n X ^ 2) = (|p X| * |q n X|) ^ 2 / (2 * ε) by
          rw [e1]; field_simp, show ε / 2 * q n X ^ 2 = ε ^ 2 * |q n X| ^ 2 / (2 * ε) by
          rw [e2]; field_simp]
        rw [← add_div, le_div_iff₀ (by positivity)]
        have key : ε ^ 2 * |q n X| ^ 2 + (|p X| * |q n X|) ^ 2 - |p X| * q n X ^ 2 * (2 * ε) =
            (ε - |p X|) ^ 2 * |q n X| ^ 2 := by
          rw [← e2]; ring
        nlinarith [mul_nonneg (sq_nonneg (ε - |p X|)) (sq_nonneg |q n X|)]
    calc |∫ X, p X * q n X ^ 2| ≤ ∫ X, |p X * q n X ^ 2| := abs_integral_le_integral_abs
      _ ≤ ∫ X, (ε / 2 * q n X ^ 2 + (2 * ε)⁻¹ * (p X ^ 2 * q n X ^ 2)) :=
          integral_mono (hI2 n).abs (((hq2 n).const_mul _).add ((hI3 n).const_mul _)) hpt
      _ = ε / 2 * (∫ X, q n X ^ 2) + (2 * ε)⁻¹ * ∫ X, p X ^ 2 * q n X ^ 2 := by
          rw [integral_add ((hq2 n).const_mul _) ((hI3 n).const_mul _), integral_const_mul,
            integral_const_mul]
      _ < δ := by
          have h4 : (2 * ε)⁻¹ * ∫ X, p X ^ 2 * q n X ^ 2 < δ / 2 := by
            rw [inv_mul_lt_iff₀ (by positivity)]
            nlinarith
          have h5 : ε / 2 * (∫ X, q n X ^ 2) ≤ ε / 2 * N :=
            mul_le_mul_of_nonneg_left (hN n) (by positivity)
          have h6 : ε / 2 * N < δ / 2 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right two_pos]
            calc ε * N = δ * (N / (N + 1)) := by ring
              _ < δ * 1 := mul_lt_mul_of_pos_left
                  ((div_lt_one (by linarith)).2 (by linarith)) hδ
              _ = δ := mul_one δ
          linarith
  have := (hT1.const_mul 3).add (hT2.const_mul 3)
  simpa using this

/-! ### Existence of a maximizer -/

/-- **Lemma 14, item 1**, Euclidean part, from a positive value: if `J₀` takes a positive value,
then `L > 0` and `L` is attained. A maximizing sequence is translated so that its filtered
functions are large at the origin; a weak limit is then nonzero, and the splitting of the norm
and of `J₀` together with `b³ + s³ < b² + s² = 1` for `0 < b, s < 1` shows that the weak limit is
a maximizer. -/
theorem exists_isEucMaximizer (hB : IsTestFn a) (hpos : ∃ U, 0 < cubicJ0 a U) :
    0 < supJ0 a ∧ ∃ U, IsEucMaximizer a U := by
  set L := supJ0 a
  have hbdd := bddAbove_cubicJ0 hB
  obtain ⟨U₀, hU₀⟩ := hpos
  have hU0 : U₀ ≠ 0 := by
    rintro rfl
    simp [cubicJ0_zero hB] at hU₀
  have hn0 : 0 < ‖U₀‖ := norm_pos_iff.2 hU0
  have hL : 0 < L := by
    have h := cubicJ0_le_supJ0_mul hB U₀
    have : 0 < ‖U₀‖ ^ 3 := by positivity
    by_contra hle
    push Not at hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle this.le]
  refine ⟨hL, ?_⟩
  have hne : (cubicJ0 a '' {U | ‖U‖ = 1}).Nonempty :=
    ⟨_, ‖U₀‖⁻¹ • U₀, by simp [norm_smul, inv_mul_cancel₀ hn0.ne'], rfl⟩
  set C₂ := l2Const hB
  set c := L / (4 * (C₂ ^ 2 + 1))
  have hc : 0 < c := by positivity
  -- a maximizing sequence with values above `L / 2`
  have hseq : ∀ n : ℕ, ∃ U : L2E, ‖U‖ = 1 ∧ max (L / 2) (L - 1 / ((n : ℝ) + 1)) < cubicJ0 a U :=
    fun n ↦ by
      have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have : max (L / 2) (L - 1 / ((n : ℝ) + 1)) < L := max_lt (by linarith) (by linarith)
      obtain ⟨_, ⟨U, hU, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne this
      exact ⟨U, hU, h⟩
  choose U hU1 hUJ using hseq
  -- a point where the filtered function is large
  have hX : ∀ n, ∃ X, c < |eucMult a (U n) X| := fun n ↦ by
    by_contra h
    push Not at h
    have h1 : cubicJ0 a (U n) ≤ c * C₂ ^ 2 := by
      calc cubicJ0 a (U n) ≤ ∫ X, c * eucMult a (U n) X ^ 2 := by
            refine integral_mono (integrable_cube_eucMult hB _)
              ((integrable_sq_eucMult hB _).const_mul c) fun X ↦ ?_
            have e : eucMult a (U n) X ^ 3 = eucMult a (U n) X * eucMult a (U n) X ^ 2 := by ring
            rw [e]
            exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h X)) (sq_nonneg _)
        _ = c * ‖eucMultL hB (U n)‖ ^ 2 := by rw [integral_const_mul, integral_sq_eucMult]
        _ ≤ c * (C₂ * 1) ^ 2 := by
            gcongr
            simpa [hU1 n] using norm_eucMultL_le hB (U n)
        _ = c * C₂ ^ 2 := by ring
    have h2 : c * C₂ ^ 2 < L / 2 := by
      have hC : 0 ≤ C₂ ^ 2 := sq_nonneg _
      rw [show c * C₂ ^ 2 = L / 4 * (C₂ ^ 2 / (C₂ ^ 2 + 1)) by
        simp only [c]; field_simp]
      have : C₂ ^ 2 / (C₂ ^ 2 + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      nlinarith
    linarith [le_max_left (L / 2) (L - 1 / ((n : ℝ) + 1)), hUJ n]
  choose X hXc using hX
  -- translate the large values to the origin
  set V : ℕ → L2E := fun n ↦ transl (X n) (U n)
  have hV1 : ∀ n, ‖V n‖ = 1 := fun n ↦ by simp [V, norm_transl, hU1 n]
  have hVJ : ∀ n, cubicJ0 a (V n) = cubicJ0 a (U n) := fun n ↦ cubicJ0_transl _ _
  have hV0 : ∀ n, c < |eucMult a (V n) 0| := fun n ↦ by
    simpa [V, eucMult_transl] using hXc n
  -- a weak limit
  have hbd : Bornology.IsBounded (range V) :=
    isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨n, rfl⟩; exact (hV1 n).le⟩
  obtain ⟨W, φ, hφ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isBounded (𝕜 := ℝ)
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hbd
  have hw := tendsto_inner_of_tendsto_toWeakSpace hlim
  have hJL : Tendsto (fun n ↦ cubicJ0 a (V (φ n))) atTop (𝓝 L) := by
    have hlow : Tendsto (fun n ↦ L - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 L) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_sub L
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_)
      (fun n ↦ ?_)
    · rw [hVJ]
      exact ((le_max_right _ _).trans_lt (hUJ (φ n))).le
    · exact le_csSup hbdd ⟨_, hV1 _, rfl⟩
  -- the weak limit is nonzero
  have hW0 : c ≤ |eucMult a W 0| :=
    ge_of_tendsto ((tendsto_eucMult_of_weak hB hw 0).abs)
      (Eventually.of_forall fun n ↦ (hV0 (φ n)).le)
  set b := ‖W‖
  have hb0 : 0 < b := by
    refine norm_pos_iff.2 fun hW ↦ ?_
    rw [hW, eucMult_eq_inner hB, inner_zero_right, abs_zero] at hW0
    linarith
  have hb1 : b ≤ 1 := by
    have h : b ^ 2 ≤ b * 1 := by
      rw [← real_inner_self_eq_norm_sq]
      refine le_of_tendsto' (hw W) fun n ↦ ?_
      rw [← hV1 (φ n)]
      exact real_inner_le_norm _ _
    nlinarith
  -- the norm of the remainder
  have hs2 : Tendsto (fun n ↦ ‖V (φ n) - W‖ ^ 2) atTop (𝓝 (1 - b ^ 2)) := by
    have h := ((hw W).const_mul 2).const_sub (1 + b ^ 2)
    rw [real_inner_self_eq_norm_sq, show 1 + b ^ 2 - 2 * b ^ 2 = 1 - b ^ 2 by ring] at h
    refine h.congr fun n ↦ ?_
    rw [norm_sub_sq_real, hV1, real_inner_comm]
    ring
  set s := √(1 - b ^ 2)
  have hs : Tendsto (fun n ↦ ‖V (φ n) - W‖) atTop (𝓝 s) := by
    have := hs2.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  -- the splitting of the cubic
  have hsplit := tendsto_cubicJ0_split hB hw (K := 1) fun n ↦ (hV1 _).le
  have hJW : L - L * s ^ 3 ≤ cubicJ0 a W := by
    have h1 := (hJL.sub ((hs.pow 3).const_mul L)).sub hsplit
    rw [sub_zero] at h1
    refine le_of_tendsto' h1 fun n ↦ ?_
    have := cubicJ0_le_supJ0_mul hB (V (φ n) - W)
    linarith
  have hJW' : cubicJ0 a W ≤ L * b ^ 3 := cubicJ0_le_supJ0_mul hB W
  -- the profile carries the whole norm
  have hs0 : s = 0 := by
    by_contra hs0
    have hspos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
    have hss : s ^ 2 = 1 - b ^ 2 := by
      refine Real.sq_sqrt ?_
      by_contra h
      push Not at h
      exact hs0 (Real.sqrt_eq_zero'.2 h.le)
    have hb1' : b < 1 := by nlinarith
    have hs1 : s < 1 := by nlinarith
    have h1 : 1 ≤ b ^ 3 + s ^ 3 := by
      have : L * 1 ≤ L * (b ^ 3 + s ^ 3) := by nlinarith
      exact le_of_mul_le_mul_left this hL
    have h2 : b ^ 3 < b ^ 2 := pow_lt_pow_right_of_lt_one₀ hb0 hb1' (by norm_num)
    have h3 : s ^ 3 < s ^ 2 := pow_lt_pow_right_of_lt_one₀ hspos hs1 (by norm_num)
    nlinarith
  have hb : b = 1 := by
    have : 1 - b ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 hs0
    nlinarith
  refine ⟨W, hb, le_antisymm ?_ ?_⟩
  · simpa [hb] using hJW'
  · simpa [hs0] using hJW

end HearSurface
