module

public import Solution.HearSurface.LocalTests.CubicWeight
public import Solution.HearSurface.LocalTests.CubicEuclid

/-!
# Comparison of the cubic form with the Euclidean form at one point

Step 4 of the proof of Proposition 32. Let `x` be a point and use the normal chart about `x` at the
scale `h`. If the filtered functions and the heat kernels differ from their Euclidean counterparts
by `h²` times a polynomial weight, the integrals over the internal points differ by `O(h²)`
(`cubic_compare` for the heat form, `product_compare` for the product form).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal NNReal

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The data of a normal chart of radius `r` about `x` for the comparison at the scale `h`. -/
structure CubicChart (g : Metric X) (h r C V : ℝ) (x : X) (E : Frame g x) : Prop where
  h_pos : 0 < h
  h_le : h ≤ 1
  r_pos : 0 < r
  r_le : r ≤ 1
  C_ge : 1 ≤ C
  V_nonneg : 0 ≤ V
  chart : IsNormalChart g x E r C
  dist : ∀ a b : E2, ‖a‖ < r → ‖b‖ < r →
    |gdist g (normalCoord g x E a) (normalCoord g x E b) - ‖a - b‖| ≤
      C * (‖a‖ + ‖b‖) ^ 2 * ‖a - b‖
  small : C * (2 * r) ^ 2 ≤ 1 / 2
  ball : ∀ (y : X) (t : ℝ), 0 < t →
    vol g {y' : WithMetric g | gdist g y'.ofWithMetric y < t} ≤ ENNReal.ofReal (V * t ^ 2)
  area : vol g univ ≤ ENNReal.ofReal V

/-- The integral of `(1 + |Z|)⁻⁴` over the plane. -/
def planeConst : ℝ :=
  ∫ Z : E2, ((1 + ‖Z‖) ^ 4)⁻¹

theorem integrable_planeConst : Integrable fun Z : E2 ↦ ((1 + ‖Z‖) ^ 4)⁻¹ := by
  have h := integrable_one_add_norm (E := E2) (μ := volume) (r := 4) (by
    rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)
  refine h.congr (Eventually.of_forall fun Z ↦ ?_)
  have : (0 : ℝ) ≤ 1 + ‖Z‖ := by positivity
  simp only
  rw [Real.rpow_neg this]
  norm_cast

theorem planeConst_nonneg : 0 ≤ planeConst :=
  integral_nonneg fun _ ↦ by positivity

theorem lintegral_planeConst :
    ∫⁻ Z : E2, ENNReal.ofReal ((1 + ‖Z‖) ^ 4)⁻¹ = ENNReal.ofReal planeConst := by
  rw [planeConst, ofReal_integral_eq_lintegral_ofReal integrable_planeConst
    (Eventually.of_forall fun _ ↦ by positivity)]

/-- The constant of the integrals of the weights. -/
def weightConst (V : ℝ) : ℝ :=
  10 * V + planeConst + 4

/-- The weight of a point of the surface. -/
def aX (g : Metric X) (h : ℝ) (x : X) (y : WithMetric g) : ℝ :=
  1 + gdist g x y.ofWithMetric / h

/-- The weight of a pair of points of the surface. -/
def bX (g : Metric X) (h : ℝ) (y y' : WithMetric g) : ℝ :=
  1 + gdist g y.ofWithMetric y'.ofWithMetric / h

/-- The weight of a point of the plane. -/
def aE (Z : E2) : ℝ := 1 + ‖Z‖

/-- The weight of a pair of points of the plane. -/
def bE (Z Z' : E2) : ℝ := 1 + ‖Z - Z'‖

theorem continuous_gdistW (g : Metric X) :
    Continuous fun p : WithMetric g × WithMetric g ↦ gdist g p.1.ofWithMetric p.2.ofWithMetric :=
  (continuous_gdist g).comp
    (WithMetric.continuous_ofWithMetric.prodMap WithMetric.continuous_ofWithMetric)

/-- The integral of `s⁻¹ (1 + |Z| / √s)⁻⁴` over the plane does not depend on `s`. -/
theorem lintegral_prof_plane {s : ℝ} (hs : 0 < s) (Z : E2) :
    ∫⁻ Z' : E2, ENNReal.ofReal (s⁻¹ * ((1 + ‖Z - Z'‖ / √s) ^ 4)⁻¹) = ENNReal.ofReal planeConst := by
  have hq : 0 < √s := Real.sqrt_pos.2 hs
  have h0 := lintegral_sub_left_eq_self (μ := (volume : Measure E2)) (fun Z' : E2 ↦
    ENNReal.ofReal (s⁻¹ * ((1 + ‖Z'‖ / √s) ^ 4)⁻¹)) Z
  have hsc := Measure.map_addHaar_smul (volume : Measure E2) (inv_ne_zero hq.ne')
  have hf : Measurable fun Z : E2 ↦ ENNReal.ofReal ((1 + ‖Z‖) ^ 4)⁻¹ := by fun_prop
  rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, Real.sq_sqrt hs.le,
    abs_of_pos hs] at hsc
  have h1 := lintegral_map (μ := (volume : Measure E2)) hf
    ((continuous_const_smul (√s)⁻¹).measurable : Measurable fun Z : E2 ↦ (√s)⁻¹ • Z)
  rw [hsc, lintegral_smul_measure, smul_eq_mul, lintegral_planeConst] at h1
  rw [h0]
  have h2 : ∀ Z : E2, ENNReal.ofReal (s⁻¹ * ((1 + ‖Z‖ / √s) ^ 4)⁻¹) =
      ENNReal.ofReal s⁻¹ * ENNReal.ofReal ((1 + ‖(√s)⁻¹ • Z‖) ^ 4)⁻¹ := fun Z ↦ by
    rw [ENNReal.ofReal_mul (by positivity), norm_smul, Real.norm_of_nonneg (by positivity),
      div_eq_inv_mul]
  simp only [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h1, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]

/-- The kernels of the majorant on the surface. -/
def QX (g : Metric X) (h : ℝ) (s : Fin 3 → ℝ) (j : Fin 3) (y y' : WithMetric g) : ℝ≥0∞ :=
  ENNReal.ofReal (heatProf (h ^ 2) (s j) (gdist g y.ofWithMetric y'.ofWithMetric / h))

open Classical in
/-- The constant term of the majorant on the plane, which is present on the ball. -/
def ballTerm (h ρ : ℝ) (Z Z' : E2) : ℝ :=
  if ‖Z‖ < ρ ∧ ‖Z'‖ < ρ then h ^ 2 else 0

/-- The kernels of the majorant on the plane. -/
def QE (h ρ : ℝ) (s : Fin 3 → ℝ) (j : Fin 3) (Z Z' : E2) : ℝ≥0∞ :=
  ENNReal.ofReal (heatProf (ballTerm h ρ Z Z') (s j) ‖Z - Z'‖)

theorem ballTerm_nonneg (h ρ : ℝ) (Z Z' : E2) : 0 ≤ ballTerm h ρ Z Z' := by
  unfold ballTerm; split_ifs <;> positivity

theorem ballTerm_le {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (ρ : ℝ) (Z Z' : E2) :
    ballTerm h ρ Z Z' ≤ 1 := by
  unfold ballTerm; split_ifs
  · exact pow_le_one₀ hh h1
  · exact zero_le_one

theorem measurable_heatProf (s : ℝ) : Measurable fun q : ℝ × ℝ ↦ heatProf q.1 s q.2 := by
  unfold heatProf; fun_prop

/-- The profile is bounded if `s ≥ 1/3`. -/
theorem heatProf_le {e s δ : ℝ} (he : e ≤ 1) (hs : 1 / 3 ≤ s) (hδ : 0 ≤ δ) :
    heatProf e s δ ≤ 4 := by
  have h1 : s⁻¹ ≤ 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : ((1 + δ / √s) ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by
    have : 0 ≤ δ / √s := by positivity
    linarith))
  have h3 : 0 ≤ s⁻¹ := by positivity
  unfold heatProf
  nlinarith [mul_le_mul h1 h2 (by positivity) (by norm_num)]

section Spaces

variable {g : Metric X} {h r C V : ℝ} {x : X} {E : Frame g x} (H : CubicChart g h r C V x E)
include H

theorem CubicChart.lintegral_decay_le (y : X) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y' : WithMetric g, ENNReal.ofReal (((1 + gdist g y y'.ofWithMetric / (h * t)) ^ 4)⁻¹)
      ∂(scaledVol g h) ≤ ENNReal.ofReal (9 * V * t ^ 2) := by
  have hh := H.h_pos
  rw [scaledVol, lintegral_smul_measure, smul_eq_mul]
  refine (mul_le_mul_right (lintegral_decayWeight_le H.V_nonneg H.ball (h := h * t)
    (by positivity) y) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem CubicChart.weightSpace_X : WeightSpace (scaledVol g h) (aX g h x) (bX g h)
    (weightConst V) := by
  have hh := H.h_pos
  have hd := gdist_nonneg g
  have hP := planeConst_nonneg
  have hV := H.V_nonneg
  refine ⟨?_, fun y ↦ ?_, fun y y' ↦ ?_, fun y y' ↦ ?_, fun y y' ↦ ?_, ?_, ?_⟩
  · unfold aX
    exact (((continuous_gdistW g).comp
      (continuous_const.prodMk continuous_id : Continuous fun y : WithMetric g ↦ (toW g x, y))).div_const
        h |>.const_add 1).measurable
  · unfold aX
    have := hd x y.ofWithMetric
    exact le_add_of_nonneg_right (by positivity)
  · unfold bX
    have := hd y.ofWithMetric y'.ofWithMetric
    exact le_add_of_nonneg_right (by positivity)
  · unfold aX bX
    have h1 := gdist_triangle g x y.ofWithMetric y'.ofWithMetric
    have h2 := hd x y.ofWithMetric
    have h3 := hd y.ofWithMetric y'.ofWithMetric
    have h4 : gdist g x y'.ofWithMetric / h ≤
        gdist g x y.ofWithMetric / h + gdist g y.ofWithMetric y'.ofWithMetric / h := by
      rw [← add_div]; gcongr
    have h5 : 0 ≤ gdist g x y.ofWithMetric / h * (gdist g y.ofWithMetric y'.ofWithMetric / h) := by
      positivity
    nlinarith
  · unfold bX; rw [gdist_comm]
  · unfold weightConst; linarith
  · have h1 := H.lintegral_decay_le x one_pos
    rw [mul_one] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold weightConst; nlinarith

theorem CubicChart.QX_row {s : Fin 3 → ℝ} (hs : ∀ j, 0 < s j) (j : Fin 3) (y : WithMetric g) :
    ∫⁻ y', QX g h s j y y' ∂(scaledVol g h) ≤ ENNReal.ofReal (weightConst V) := by
  have hh := H.h_pos
  have hV := H.V_nonneg
  have hq : 0 < √(s j) := Real.sqrt_pos.2 (hs j)
  have h1 := H.lintegral_decay_le y.ofWithMetric hq
  have h2 : scaledVol g h univ ≤ ENNReal.ofReal ((h ^ 2)⁻¹ * V) := by
    rw [scaledVol, smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact H.area
  have e : ∀ y', QX g h s j y y' = ENNReal.ofReal (s j)⁻¹ * ENNReal.ofReal
      (((1 + gdist g y.ofWithMetric y'.ofWithMetric / (h * √(s j))) ^ 4)⁻¹) +
        ENNReal.ofReal (h ^ 2) := fun y' ↦ by
    have := hs j
    have := gdist_nonneg g y.ofWithMetric y'.ofWithMetric
    rw [QX, heatProf, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), div_div]
  simp only [e]
  rw [lintegral_add_right _ measurable_const, lintegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ENNReal.ofReal (s j)⁻¹ * ENNReal.ofReal (9 * V * √(s j) ^ 2) +
        ENNReal.ofReal (h ^ 2) * ENNReal.ofReal ((h ^ 2)⁻¹ * V) := by gcongr
    _ = ENNReal.ofReal (10 * V) := by
        have := hs j
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), Real.sq_sqrt (hs j).le]
        congr 1
        field_simp
        norm_num
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold weightConst; linarith [planeConst_nonneg]

omit H in
theorem measurable_QX (s : Fin 3 → ℝ) (j : Fin 3) :
    Measurable fun p : WithMetric g × WithMetric g ↦ QX g h s j p.1 p.2 := by
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  exact ((measurable_heatProf (s j)).comp (measurable_const.prodMk
    ((continuous_gdistW g).div_const h).measurable)).ennreal_ofReal

theorem CubicChart.weightSpace_E : WeightSpace (volume : Measure E2) aE bE (weightConst V) := by
  have hP := planeConst_nonneg
  have hV := H.V_nonneg
  refine ⟨?_, fun y ↦ ?_, fun y y' ↦ ?_, fun y y' ↦ ?_, fun y y' ↦ ?_, ?_, ?_⟩
  · unfold aE; fun_prop
  · unfold aE; linarith [norm_nonneg y]
  · unfold bE; linarith [norm_nonneg (y - y')]
  · unfold aE bE
    have h1 : ‖y'‖ ≤ ‖y‖ + ‖y - y'‖ := by
      have := norm_sub_le y (y - y')
      rwa [sub_sub_cancel] at this
    nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg (y - y'))]
  · unfold bE; rw [norm_sub_rev]
  · unfold weightConst; linarith
  · refine lintegral_planeConst.le.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold weightConst; linarith

omit H in
theorem measurable_QE (ρ : ℝ) (s : Fin 3 → ℝ) (j : Fin 3) :
    Measurable fun p : E2 × E2 ↦ QE h ρ s j p.1 p.2 := by
  have h1 : Measurable fun p : E2 × E2 ↦ ballTerm h ρ p.1 p.2 := by
    unfold ballTerm
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt (measurable_norm.comp measurable_fst) measurable_const).inter
      (measurableSet_lt (measurable_norm.comp measurable_snd) measurable_const)
  exact ((measurable_heatProf (s j)).comp (h1.prodMk (by fun_prop))).ennreal_ofReal

omit H in
theorem QE_symm (ρ : ℝ) (s : Fin 3 → ℝ) (j : Fin 3) (Z Z' : E2) :
    QE h ρ s j Z Z' = QE h ρ s j Z' Z := by
  simp only [QE, ballTerm, norm_sub_rev Z Z', and_comm]

theorem CubicChart.QE_row {s : Fin 3 → ℝ} (hs : ∀ j, 0 < s j) (j : Fin 3) (Z : E2) :
    ∫⁻ Z', QE h (r / h) s j Z Z' ≤ ENNReal.ofReal (weightConst V) := by
  have hh := H.h_pos
  have hr := H.r_pos
  have hP := planeConst_nonneg
  have h1 : ∀ Z', QE h (r / h) s j Z Z' ≤
      ENNReal.ofReal ((s j)⁻¹ * ((1 + ‖Z - Z'‖ / √(s j)) ^ 4)⁻¹) +
        (Metric.ball (0 : E2) (r / h)).indicator (fun _ ↦ ENNReal.ofReal (h ^ 2)) Z' := fun Z' ↦ by
    have := hs j
    rw [QE, heatProf, ENNReal.ofReal_add (by positivity) (ballTerm_nonneg _ _ _ _)]
    gcongr
    unfold ballTerm
    split_ifs with hZ
    · rw [indicator_of_mem (mem_ball_zero_iff.2 hZ.2)]
    · simp
  have h2 : volume (Metric.ball (0 : E2) (r / h)) = ENNReal.ofReal (Real.pi * (r / h) ^ 2) := by
    rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul Real.pi_pos.le, mul_comm,
      ENNReal.ofReal_pow (by positivity), ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator measurableSet_ball),
    lintegral_prof_plane (hs j), lintegral_indicator_const measurableSet_ball, h2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hP (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : h ^ 2 * (Real.pi * (r / h) ^ 2) = Real.pi * r ^ 2 := by field_simp
  have h4 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le H.r_le
  rw [h3]
  unfold weightConst
  nlinarith [Real.pi_pos, Real.pi_lt_four, H.V_nonneg]

end Spaces

/-! ### The comparison of the cubic heat form -/

/-- The integrand of the cubic heat form. -/
def cubInt {Y : Type*} (f : Fin 3 → Y → ℂ) (H : Fin 3 → Y → Y → ℂ) (p : Y × Y × Y) : ℂ :=
  f 0 p.1 * (f 1 p.2.1 * f 2 p.2.2) * (H 0 p.1 p.2.1 * H 1 p.2.1 p.2.2 * H 2 p.2.2 p.1)

/-- The weights of the three filtered functions. -/
def fWeight (a : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then (a ^ 46)⁻¹ else a ^ 6

theorem enorm_cubInt_le {Y : Type*} {f : Fin 3 → Y → ℂ} {G : Fin 3 → Y → Y → ℂ} {a : Y → ℝ}
    {b : Y → Y → ℝ} {q : Fin 3 → Y → Y → ℝ} {c : Fin 3 → ℝ} {K : ℝ} (hc : ∀ j, 0 ≤ c j)
    (hK : 0 ≤ K) (ha : ∀ y, 1 ≤ a y) (hb : ∀ y y', 1 ≤ b y y') (hq : ∀ j y y', 0 ≤ q j y y')
    (hf : ∀ j y, ‖f j y‖ ≤ c j * fWeight (a y) j)
    (hG : ∀ j y y', ‖G j y y'‖ ≤ K * (((b y y') ^ 16)⁻¹ * q j y y')) (p : Y × Y × Y) :
    ‖cubInt f G p‖ₑ ≤
      cubMaj a b (fun j y y' ↦ ENNReal.ofReal (q j y y')) (c 0 * c 1 * c 2 * K ^ 3) p := by
  have a0 := ha p.1
  have a1 := ha p.2.1
  have a2 := ha p.2.2
  have b0 := hb p.1 p.2.1
  have b1 := hb p.2.1 p.2.2
  have b2 := hb p.2.2 p.1
  have q0 := hq 0 p.1 p.2.1
  have q1 := hq 1 p.2.1 p.2.2
  have q2 := hq 2 p.2.2 p.1
  have hW := cubWeight_nonneg a0 a1 a2 b0 b1 b2
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  rw [cubMaj, ← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_mul (mul_nonneg q0 q1),
    ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [cubInt, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  have f0 := hf 0 p.1
  have f1 := hf 1 p.2.1
  have f2 := hf 2 p.2.2
  simp only [fWeight, ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    ite_false] at f0 f1 f2
  have hsq : 1 ≤ (a p.1 * a p.2.1) ^ 2 * (a p.2.1 * a p.2.2) ^ 2 * (a p.2.2 * a p.1) ^ 2 := by
    have : ∀ {u v : ℝ}, 1 ≤ u → 1 ≤ v → 1 ≤ (u * v) ^ 2 := fun hu hv ↦
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hu hv)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (this a0 a1) (this a1 a2))
      (this a2 a0)
  calc _ ≤ (c 0 * (a p.1 ^ 46)⁻¹) * ((c 1 * a p.2.1 ^ 6) * (c 2 * a p.2.2 ^ 6)) *
        ((K * (((b p.1 p.2.1) ^ 16)⁻¹ * q 0 p.1 p.2.1)) *
          (K * (((b p.2.1 p.2.2) ^ 16)⁻¹ * q 1 p.2.1 p.2.2)) *
          (K * (((b p.2.2 p.1) ^ 16)⁻¹ * q 2 p.2.2 p.1))) := by
        gcongr
        · exact hG 0 _ _
        · exact hG 1 _ _
        · exact hG 2 _ _
    _ = c 0 * c 1 * c 2 * K ^ 3 * ((a p.1 ^ 46)⁻¹ * a p.2.1 ^ 6 * a p.2.2 ^ 6 * 1 *
          (((b p.1 p.2.1) ^ 16)⁻¹ * ((b p.2.1 p.2.2) ^ 16)⁻¹ * ((b p.2.2 p.1) ^ 16)⁻¹)) *
        (q 0 p.1 p.2.1 * q 1 p.2.1 p.2.2 * q 2 p.2.2 p.1) := by ring
    _ ≤ _ := by unfold cubWeight; gcongr

section Compare

variable {g : Metric X} {h r C V : ℝ} {x : X} {E : Frame g x}

/-- Outside the ball the weight of a point is at least `r / h`. -/
theorem CubicChart.one_le_of_notMem (H : CubicChart g h r C V x E) {y : WithMetric g}
    (hy : y ∉ gball g x r) : 1 ≤ h ^ 2 * (r ^ 2)⁻¹ * aX g h x y ^ 2 := by
  have hh := H.h_pos
  have hr := H.r_pos
  have h1 : r ≤ gdist g x y.ofWithMetric := not_lt.1 hy
  have h2 : r / h ≤ aX g h x y := by
    unfold aX
    have : r / h ≤ gdist g x y.ofWithMetric / h := by gcongr
    linarith
  calc 1 = h ^ 2 * (r ^ 2)⁻¹ * (r / h) ^ 2 := by field_simp
    _ ≤ _ := by gcongr

theorem CubicChart.one_le_of_notMem_ball (H : CubicChart g h r C V x E) {Z : E2}
    (hZ : Z ∉ Metric.ball (0 : E2) (r / h)) : 1 ≤ h ^ 2 * (r ^ 2)⁻¹ * aE Z ^ 2 := by
  have hh := H.h_pos
  have hr := H.r_pos
  have h1 : r / h ≤ ‖Z‖ := by rwa [mem_ball_zero_iff, not_lt] at hZ
  have h2 : r / h ≤ aE Z := by unfold aE; linarith
  calc 1 = h ^ 2 * (r ^ 2)⁻¹ * (r / h) ^ 2 := by field_simp
    _ ≤ _ := by gcongr

theorem one_le_triple {Y : Type*} {a : Y → ℝ} (ha : ∀ y, 1 ≤ a y) {ε : ℝ} (hε : 0 ≤ ε) {T : Set Y}
    (hT : ∀ y ∉ T, 1 ≤ ε * a y ^ 2) {p : Y × Y × Y} (hp : p ∉ T ×ˢ (T ×ˢ T)) :
    1 ≤ ε * (a p.1 * a p.2.1 * a p.2.2) ^ 2 := by
  have a0 := ha p.1
  have a1 := ha p.2.1
  have a2 := ha p.2.2
  have key : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → 1 ≤ ε * u ^ 2 → 1 ≤ ε * v ^ 2 := fun hu huv h ↦
    h.trans (by gcongr)
  have hor : p.1 ∉ T ∨ p.2.1 ∉ T ∨ p.2.2 ∉ T := by
    by_contra h
    push Not at h
    exact hp ⟨h.1, h.2.1, h.2.2⟩
  rcases hor with h | h | h
  · refine key (by linarith) ?_ (hT _ h)
    calc a p.1 = a p.1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  · refine key (by linarith) ?_ (hT _ h)
    calc a p.2.1 = 1 * a p.2.1 * 1 := by ring
      _ ≤ _ := by gcongr
  · refine key (by linarith) ?_ (hT _ h)
    calc a p.2.2 = 1 * 1 * a p.2.2 := by ring
      _ ≤ _ := by gcongr

/-- The constant of the comparison. -/
def cmpConst (V r : ℝ) : ℝ :=
  3 * (384 * 4 * weightConst V ^ 3 * (1 + (r ^ 2)⁻¹))

set_option maxHeartbeats 800000 in
/-- **The comparison of the cubic heat form at one point.** -/
theorem CubicChart.cubic_compare (H : CubicChart g h r C V x E) {s : Fin 3 → ℝ}
    (hs : ∀ j, 0 < s j) {l : Fin 3} (hl : 1 / 3 ≤ s l) {f : Fin 3 → WithMetric g → ℂ}
    {f' : Fin 3 → E2 → ℂ} {G : Fin 3 → WithMetric g → WithMetric g → ℂ}
    {G' : Fin 3 → E2 → E2 → ℂ} {c : Fin 3 → ℝ} {K : ℝ} (hc : ∀ j, 0 ≤ c j) (hK : 0 ≤ K)
    (hf : ∀ j y, ‖f j y‖ ≤ c j * fWeight (aX g h x y) j)
    (hf' : ∀ j Z, ‖f' j Z‖ ≤ c j * fWeight (aE Z) j)
    (hff : ∀ j, ∀ Z ∈ Metric.ball (0 : E2) (r / h),
      ‖f j (scaledChart g x E h Z) - f' j Z‖ ≤ h ^ 2 * (c j * fWeight (aE Z) j))
    (hG : ∀ j y y', ‖G j y y'‖ ≤
      K * heatMaj (h ^ 2) (s j) (gdist g y.ofWithMetric y'.ofWithMetric / h))
    (hG' : ∀ j Z Z', ‖G' j Z Z'‖ ≤ K * heatMaj 0 (s j) ‖Z - Z'‖)
    (hGG : ∀ j, ∀ Z ∈ Metric.ball (0 : E2) (r / h), ∀ Z' ∈ Metric.ball (0 : E2) (r / h),
      ‖G j (scaledChart g x E h Z) (scaledChart g x E h Z') * scaledDensity g x E h Z' - G' j Z Z'‖ ≤
        h ^ 2 * (K * ((aE Z * aE Z') ^ 2 * heatMaj (h ^ 2) (s j) ‖Z - Z'‖)))
    (hFi : Integrable (cubInt f G) ((scaledVol g h).prod ((scaledVol g h).prod (scaledVol g h))))
    (hF' : AEStronglyMeasurable (cubInt f' G')) :
    ‖∫ p, cubInt f G p ∂((scaledVol g h).prod ((scaledVol g h).prod (scaledVol g h))) -
        ∫ p, cubInt f' G' p‖ ≤ h ^ 2 * (cmpConst V r * (c 0 * c 1 * c 2 * K ^ 3)) := by
  have hh := H.h_pos
  have hr := H.r_pos
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le H.h_le
  set ρ := r / h
  set A := weightConst V
  have WX := H.weightSpace_X
  have WE := H.weightSpace_E
  have hA : 0 ≤ A := WX.A_nonneg
  set c' := c 0 * c 1 * c 2 * K ^ 3
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have hc' : 0 ≤ c' := by positivity
  set ε := h ^ 2 * (r ^ 2)⁻¹
  have hε : 0 ≤ ε := by positivity
  have hD0 : ∀ Z, 0 ≤ scaledDensity g x E h Z := fun Z ↦ Real.sqrt_nonneg _
  have hDm := measurable_scaledDensity g x E h
  have hΦ := measurable_scaledChart g x E h
  have hq : ∀ j Z Z', 0 ≤ heatProf (ballTerm h ρ Z Z') (s j) ‖Z - Z'‖ := fun j Z Z' ↦
    heatProf_nonneg (ballTerm_nonneg _ _ _ _) (hs j).le
  have hmX := enorm_cubInt_le (f := f) (G := G) (a := aX g h x) (b := bX g h)
    (q := fun j y y' ↦ heatProf (h ^ 2) (s j) (gdist g y.ofWithMetric y'.ofWithMetric / h))
    hc hK WX.one_le_a WX.one_le_b (fun j _ _ ↦ heatProf_nonneg (sq_nonneg h) (hs j).le) hf hG
  have hmE := enorm_cubInt_le (f := f') (G := G') (a := aE) (b := bE)
    (q := fun j Z Z' ↦ heatProf (ballTerm h ρ Z Z') (s j) ‖Z - Z'‖) hc hK WE.one_le_a WE.one_le_b
    hq hf' (fun j Z Z' ↦ (hG' j Z Z').trans (by
      unfold heatMaj bE heatProf
      have := ballTerm_nonneg h ρ Z Z'
      gcongr))
  set S := Metric.ball (0 : E2) ρ
  set T := gball g x r
  have hTm : MeasurableSet T := measurableSet_gball g x r
  have hSm : MeasurableSet S := measurableSet_ball
  have bX4 : ∀ y y', QX g h s l y y' ≤ ENNReal.ofReal 4 := fun y y' ↦
    ENNReal.ofReal_le_ofReal (heatProf_le hh2 hl (div_nonneg (gdist_nonneg _ _ _) hh.le))
  have bE4 : ∀ Z Z', QE h ρ s l Z Z' ≤ ENNReal.ofReal 4 := fun y y' ↦
    ENNReal.ofReal_le_ofReal (heatProf_le (ballTerm_le hh.le H.h_le _ _ _) hl (norm_nonneg _))
  have QXs : ∀ j y, ∫⁻ y', QX g h s j y' y ∂(scaledVol g h) ≤ ENNReal.ofReal A := fun j y ↦ by
    simp only [QX, gdist_comm g _ y.ofWithMetric]
    exact H.QX_row hs j y
  have QEs : ∀ j Z, ∫⁻ Z', QE h ρ s j Z' Z ≤ ENNReal.ofReal A := fun j Z ↦ by
    simp only [QE_symm ρ s j _ Z]
    exact H.QE_row hs j Z
  have h384 : ∀ p, cubMaj aE bE (QE h ρ s) c' p ≤ cubMaj aE bE (QE h ρ s) (384 * c') p := fun p ↦ by
    unfold cubMaj
    have := cubWeight_nonneg (WE.one_le_a p.1) (WE.one_le_a p.2.1) (WE.one_le_a p.2.2)
      (WE.one_le_b p.1 p.2.1) (WE.one_le_b p.2.1 p.2.2) (WE.one_le_b p.2.2 p.1)
    gcongr
    linarith
  have hM : 0 ≤ 384 * 4 * A ^ 3 * (1 + (r ^ 2)⁻¹) * c' := by positivity
  have main := norm_integral_sub_le_of_chart (ν := (volume : Measure (E2 × E2 × E2)))
    (hΦ.prodMap (hΦ.prodMap hΦ)) (hSm.prod (hSm.prod hSm)) (hTm.prod (hTm.prod hTm))
    (D := fun p ↦ scaledDensity g x E h p.1 *
      (scaledDensity g x E h p.2.1 * scaledDensity g x E h p.2.2))
    ((hDm.comp measurable_fst).mul ((hDm.comp (measurable_fst.comp measurable_snd)).mul
      (hDm.comp (measurable_snd.comp measurable_snd))))
    (fun p _ ↦ mul_nonneg (hD0 _) (mul_nonneg (hD0 _) (hD0 _)))
    (map_rescaledChart₃ H.chart hh) hFi hF' (m := cubMaj (aX g h x) (bX g h) (QX g h s) c')
    (m' := cubMaj aE bE (QE h ρ s) (384 * c')) hmX (fun p ↦ (hmE p).trans (h384 p))
    (ε := h ^ 2) (sq_nonneg h) hM ?_ ?_ ?_ ?_
  · refine main.trans_eq ?_
    unfold cmpConst
    ring
  · -- the pointwise difference
    rintro p ⟨hp0, hp1, hp2⟩
    have a0 := WE.one_le_a p.1
    have a1 := WE.one_le_a p.2.1
    have a2 := WE.one_le_a p.2.2
    have b0 := WE.one_le_b p.1 p.2.1
    have b1 := WE.one_le_b p.2.1 p.2.2
    have b2 := WE.one_le_b p.2.2 p.1
    have n0 := mem_ball_zero_iff.1 hp0
    have n1 := mem_ball_zero_iff.1 hp1
    have n2 := mem_ball_zero_iff.1 hp2
    have hqq : ∀ (j : Fin 3) (Z Z' : E2), Z ∈ S → Z' ∈ S →
        heatProf (ballTerm h ρ Z Z') (s j) ‖Z - Z'‖ = heatProf (h ^ 2) (s j) ‖Z - Z'‖ :=
      fun j Z Z' hZ hZ' ↦ by
        rw [ballTerm, ite_eq_left ⟨mem_ball_zero_iff.1 hZ, mem_ball_zero_iff.1 hZ'⟩]
    set P : Fin 3 → E2 → E2 → ℝ := fun j Z Z' ↦
      2 * (K * ((aE Z * aE Z') ^ 2 * heatMaj (h ^ 2) (s j) ‖Z - Z'‖)) with hP
    have hMaj : ∀ (j : Fin 3) (Z Z' : E2), 0 ≤ heatMaj (h ^ 2) (s j) ‖Z - Z'‖ := fun j Z Z' ↦
      heatMaj_nonneg (sq_nonneg h) (hs j).le
    have g1 : ∀ j : Fin 3, ∀ Z ∈ S, ∀ Z' ∈ S, ‖G' j Z Z'‖ ≤ P j Z Z' := fun j Z hZ Z' hZ' ↦ by
      have k1 := hMaj j Z Z'
      have k2 : 1 ≤ (aE Z * aE Z') ^ 2 := one_le_pow₀
        (one_le_mul_of_one_le_of_one_le (WE.one_le_a _) (WE.one_le_a _))
      have k3 : heatMaj 0 (s j) ‖Z - Z'‖ ≤ heatMaj (h ^ 2) (s j) ‖Z - Z'‖ := by
        unfold heatMaj heatProf; gcongr; exact sq_nonneg h
      calc _ ≤ _ := hG' j Z Z'
        _ ≤ K * (1 * heatMaj (h ^ 2) (s j) ‖Z - Z'‖) := by rw [one_mul]; gcongr
        _ ≤ K * ((aE Z * aE Z') ^ 2 * heatMaj (h ^ 2) (s j) ‖Z - Z'‖) := by gcongr
        _ ≤ _ := by simp only [hP]; linarith [mul_nonneg hK (mul_nonneg (sq_nonneg (aE Z * aE Z')) k1)]
    have g2 : ∀ j : Fin 3, ∀ Z ∈ S, ∀ Z' ∈ S, ‖G j (scaledChart g x E h Z) (scaledChart g x E h Z') *
        scaledDensity g x E h Z' - G' j Z Z'‖ ≤ h ^ 2 * P j Z Z' := fun j Z hZ Z' hZ' ↦ by
      refine (hGG j Z hZ Z' hZ').trans ?_
      have k1 := mul_nonneg hK (mul_nonneg (sq_nonneg (aE Z * aE Z')) (hMaj j Z Z'))
      gcongr
      simp only [hP]; linarith
    have g3 : ∀ j : Fin 3, ∀ Z ∈ S, ∀ Z' ∈ S, ‖G j (scaledChart g x E h Z) (scaledChart g x E h Z') *
        scaledDensity g x E h Z'‖ ≤ P j Z Z' := fun j Z hZ Z' hZ' ↦ by
      have k1 := mul_nonneg hK (mul_nonneg (sq_nonneg (aE Z * aE Z')) (hMaj j Z Z'))
      have k2 : 1 ≤ (aE Z * aE Z') ^ 2 := one_le_pow₀
        (one_le_mul_of_one_le_of_one_le (WE.one_le_a _) (WE.one_le_a _))
      have k3 : heatMaj 0 (s j) ‖Z - Z'‖ ≤ heatMaj (h ^ 2) (s j) ‖Z - Z'‖ := by
        unfold heatMaj heatProf; gcongr; exact sq_nonneg h
      have k4 : ‖G' j Z Z'‖ ≤ K * ((aE Z * aE Z') ^ 2 * heatMaj (h ^ 2) (s j) ‖Z - Z'‖) :=
        (hG' j Z Z').trans (mul_le_mul_of_nonneg_left
          (k3.trans (le_mul_of_one_le_left (hMaj j Z Z') k2)) hK)
      have k5 := norm_add_le (G j (scaledChart g x E h Z) (scaledChart g x E h Z') *
        scaledDensity g x E h Z' - G' j Z Z') (G' j Z Z')
      rw [sub_add_cancel] at k5
      have k6 := (hGG j Z hZ Z' hZ').trans (mul_le_of_le_one_left k1 hh2)
      simp only [hP]; linarith
    have w0 : ∀ (j : Fin 3) {a : ℝ}, 1 ≤ a → 0 ≤ c j * fWeight a j := fun j a ha ↦ by
      have := hc j
      unfold fWeight; split_ifs <;> positivity
    have f1 : ∀ j : Fin 3, ∀ Z ∈ S, ‖f j (scaledChart g x E h Z)‖ ≤ 2 * (c j * fWeight (aE Z) j) :=
      fun j Z hZ ↦ by
        have k5 := norm_add_le (f j (scaledChart g x E h Z) - f' j Z) (f' j Z)
        rw [sub_add_cancel] at k5
        have := (hff j Z hZ).trans (mul_le_of_le_one_left (w0 j (WE.one_le_a Z)) hh2)
        linarith [hf' j Z]
    have f2 : ∀ j Z, ‖f' j Z‖ ≤ 2 * (c j * fWeight (aE Z) j) := fun j Z ↦ by
      linarith [hf' j Z, w0 j (WE.one_le_a Z)]
    have f3 : ∀ j : Fin 3, ∀ Z ∈ S, ‖f j (scaledChart g x E h Z) - f' j Z‖ ≤
        h ^ 2 * (2 * (c j * fWeight (aE Z) j)) := fun j Z hZ ↦ by
      refine (hff j Z hZ).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg h))
      linarith [w0 j (WE.one_le_a Z)]
    set Φ := scaledChart g x E h
    set D := scaledDensity g x E h
    have key := norm_prod_sub_prod_le (Finset.univ : Finset (Fin 6))
      (a := ![f 0 (Φ p.1), f 1 (Φ p.2.1), f 2 (Φ p.2.2), G 0 (Φ p.1) (Φ p.2.1) * D p.2.1,
        G 1 (Φ p.2.1) (Φ p.2.2) * D p.2.2, G 2 (Φ p.2.2) (Φ p.1) * D p.1])
      (b := ![f' 0 p.1, f' 1 p.2.1, f' 2 p.2.2, G' 0 p.1 p.2.1, G' 1 p.2.1 p.2.2, G' 2 p.2.2 p.1])
      (M := ![2 * (c 0 * fWeight (aE p.1) 0), 2 * (c 1 * fWeight (aE p.2.1) 1),
        2 * (c 2 * fWeight (aE p.2.2) 2), P 0 p.1 p.2.1, P 1 p.2.1 p.2.2, P 2 p.2.2 p.1])
      (ε := h ^ 2)
      (fun i _ ↦ by
        fin_cases i
        exacts [f1 0 _ hp0, f1 1 _ hp1, f1 2 _ hp2, g3 0 _ hp0 _ hp1, g3 1 _ hp1 _ hp2,
          g3 2 _ hp2 _ hp0])
      (fun i _ ↦ by
        fin_cases i
        exacts [f2 0 _, f2 1 _, f2 2 _, g1 0 _ hp0 _ hp1, g1 1 _ hp1 _ hp2, g1 2 _ hp2 _ hp0])
      (fun i _ ↦ by
        fin_cases i
        exacts [f3 0 _ hp0, f3 1 _ hp1, f3 2 _ hp2, g2 0 _ hp0 _ hp1, g2 1 _ hp1 _ hp2,
          g2 2 _ hp2 _ hp0])
    rw [Fin.prod_univ_six, Fin.prod_univ_six, Fin.prod_univ_six] at key
    simp only [Matrix.cons_val, Finset.card_univ, Fintype.card_fin] at key
    have hW := cubWeight_nonneg a0 a1 a2 b0 b1 b2
    have q0 := hq 0 p.1 p.2.1
    have q1 := hq 1 p.2.1 p.2.2
    have q2 := hq 2 p.2.2 p.1
    rw [cubMaj, QE, QE, QE, ← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_mul (mul_nonneg q0 q1),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg h), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have eL : cubInt f G (Prod.map Φ (Prod.map Φ Φ) p) * ((D p.1 * (D p.2.1 * D p.2.2) : ℝ) : ℂ) -
        cubInt f' G' p = f 0 (Φ p.1) * f 1 (Φ p.2.1) * f 2 (Φ p.2.2) *
          (G 0 (Φ p.1) (Φ p.2.1) * D p.2.1) * (G 1 (Φ p.2.1) (Φ p.2.2) * D p.2.2) *
          (G 2 (Φ p.2.2) (Φ p.1) * D p.1) -
        f' 0 p.1 * f' 1 p.2.1 * f' 2 p.2.2 * G' 0 p.1 p.2.1 * G' 1 p.2.1 p.2.2 * G' 2 p.2.2 p.1 := by
      simp only [cubInt, Prod.map_fst, Prod.map_snd]
      push_cast
      ring
    rw [eL]
    refine key.trans_eq ?_
    rw [hqq 0 _ _ hp0 hp1, hqq 1 _ _ hp1 hp2, hqq 2 _ _ hp2 hp0]
    simp only [hP, fWeight, ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      ite_false, heatMaj, cubWeight, bE, c']
    push_cast
    ring
  · -- the integral outside the chart on the surface
    refine (lintegral_cubMaj_le WX (measurable_QX s) (H.QX_row hs) QXs (by norm_num) bX4 hc' hε
      (hTm.prod (hTm.prod hTm)).compl fun p hp ↦ one_le_triple WX.one_le_a hε
        (fun y hy ↦ H.one_le_of_notMem hy) hp).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (r ^ 2)⁻¹ := by positivity
    calc ε * (c' * 4 * A ^ 3) = h ^ 2 * (1 * 4 * A ^ 3 * (r ^ 2)⁻¹ * c') := by simp only [ε]; ring
      _ ≤ _ := by gcongr <;> linarith
  · refine (lintegral_cubMaj_le WE (measurable_QE ρ s) (H.QE_row hs) QEs (by norm_num) bE4
      (by positivity : 0 ≤ 384 * c') hε
      (hSm.prod (hSm.prod hSm)).compl fun p hp ↦ one_le_triple WE.one_le_a hε
        (fun y hy ↦ H.one_le_of_notMem_ball hy) hp).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (r ^ 2)⁻¹ := by positivity
    calc ε * (384 * c' * 4 * A ^ 3) = h ^ 2 * (384 * 4 * A ^ 3 * (r ^ 2)⁻¹ * c') := by
          simp only [ε]; ring
      _ ≤ _ := by gcongr; linarith
  · refine (lintegral_cubMaj_univ_le WE (measurable_QE ρ s) (H.QE_row hs) QEs (by norm_num) bE4
      (by positivity : 0 ≤ 384 * c')).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (r ^ 2)⁻¹ := by positivity
    calc 384 * c' * 4 * A ^ 3 = 384 * 4 * A ^ 3 * 1 * c' := by ring
      _ ≤ _ := by gcongr; linarith

end Compare

/-! ### The comparison of the product form -/

/-- The integrand of the product form. -/
def prodInt {Y : Type*} (f : Fin 3 → Y → ℂ) (y : Y) : ℂ :=
  f 0 y * (f 1 y * f 2 y)

/-- The constant of the comparison of the product forms. -/
def prodConst (C V r : ℝ) : ℝ :=
  3 * (32 * C * weightConst V * (1 + (r ^ 2)⁻¹))

omit [IsClosedSurface X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [TopologicalSpace X] in
theorem enorm_prodInt_le {Y : Type*} {f : Fin 3 → Y → ℂ} {a : Y → ℝ} {c : Fin 3 → ℝ}
    (hc : ∀ j, 0 ≤ c j) (ha : ∀ y, 1 ≤ a y) (hf : ∀ j y, ‖f j y‖ ≤ c j * fWeight (a y) j) (y : Y) :
    ‖prodInt f y‖ₑ ≤ ENNReal.ofReal (c 0 * c 1 * c 2 * ((a y) ^ 6)⁻¹) := by
  have a0 := ha y
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have f0 := hf 0 y
  have f1 := hf 1 y
  have f2 := hf 2 y
  simp only [fWeight, ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    ite_false] at f0 f1 f2
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [prodInt, norm_mul, norm_mul]
  calc _ ≤ (c 0 * (a y ^ 46)⁻¹) * ((c 1 * a y ^ 6) * (c 2 * a y ^ 6)) := by gcongr
    _ = c 0 * c 1 * c 2 * (a y ^ 34)⁻¹ := by field_simp
    _ ≤ _ := by gcongr; norm_num

section CompareProduct

variable {g : Metric X} {h r C V : ℝ} {x : X} {E : Frame g x}

/-- The integral of `a⁻⁶` far from the center. -/
theorem WeightSpace.lintegral_far_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a : Y → ℝ}
    {b : Y → Y → ℝ} {A : ℝ} (H : WeightSpace μ a b A) {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c)
    {U : Set Y} (hU : MeasurableSet U) (hUε : ∀ y ∈ U, 1 ≤ ε * a y ^ 2) :
    ∫⁻ y in U, ENNReal.ofReal (c * (a y ^ 6)⁻¹) ∂μ ≤ ENNReal.ofReal (ε * (c * A)) := by
  calc _ ≤ ∫⁻ y in U, ENNReal.ofReal (ε * c) * ENNReal.ofReal ((a y ^ 4)⁻¹) ∂μ := by
        refine setLIntegral_mono' hU fun y hy ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have a0 := H.one_le_a y
        have a1 : 0 < a y := by linarith
        calc c * (a y ^ 6)⁻¹ = c * (a y ^ 6)⁻¹ * 1 := (mul_one _).symm
          _ ≤ c * (a y ^ 6)⁻¹ * (ε * a y ^ 2) := by gcongr; exact hUε y hy
          _ = _ := by field_simp
    _ ≤ ∫⁻ y, ENNReal.ofReal (ε * c) * ENNReal.ofReal ((a y ^ 4)⁻¹) ∂μ :=
        setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal (ε * c) * ENNReal.ofReal A := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact H.int_a
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **The comparison of the product form at one point.** -/
theorem CubicChart.product_compare (H : CubicChart g h r C V x E) {f : Fin 3 → WithMetric g → ℂ}
    {f' : Fin 3 → E2 → ℂ} {c : Fin 3 → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hf : ∀ j y, ‖f j y‖ ≤ c j * fWeight (aX g h x y) j)
    (hf' : ∀ j Z, ‖f' j Z‖ ≤ c j * fWeight (aE Z) j)
    (hff : ∀ j, ∀ Z ∈ Metric.ball (0 : E2) (r / h),
      ‖f j (scaledChart g x E h Z) - f' j Z‖ ≤ h ^ 2 * (c j * fWeight (aE Z) j))
    (hFi : Integrable (prodInt f) (scaledVol g h)) (hF' : AEStronglyMeasurable (prodInt f')) :
    ‖∫ p, prodInt f p ∂(scaledVol g h) - ∫ p, prodInt f' p‖ ≤
      h ^ 2 * (prodConst C V r * (c 0 * c 1 * c 2)) := by
  have hh := H.h_pos
  have hr := H.r_pos
  have hC1 := H.C_ge
  have hC : 0 ≤ C := by linarith
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le H.h_le
  have WX := H.weightSpace_X
  have WE := H.weightSpace_E
  set A := weightConst V
  have hA : 0 ≤ A := WX.A_nonneg
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  set c' := c 0 * c 1 * c 2 with hc'def
  have hc' : 0 ≤ c' := by positivity
  set ε := h ^ 2 * (r ^ 2)⁻¹
  have hε : 0 ≤ ε := by positivity
  have hD0 : ∀ Z, 0 ≤ scaledDensity g x E h Z := fun Z ↦ Real.sqrt_nonneg _
  have hR : 0 ≤ (r ^ 2)⁻¹ := by positivity
  have hM : 0 ≤ 32 * C * A * (1 + (r ^ 2)⁻¹) * c' := by positivity
  have main := norm_integral_sub_le_of_chart (ν := (volume : Measure E2))
    (measurable_scaledChart g x E h) measurableSet_ball (measurableSet_gball g x r)
    (measurable_scaledDensity g x E h) (fun Z _ ↦ hD0 Z) (map_rescaledChart H.chart hh) hFi hF'
    (m := fun y ↦ ENNReal.ofReal (c' * ((aX g h x y) ^ 6)⁻¹))
    (m' := fun Z ↦ ENNReal.ofReal (32 * C * c' * (aE Z ^ 6)⁻¹))
    (enorm_prodInt_le hc WX.one_le_a hf) (fun Z ↦ (enorm_prodInt_le hc WE.one_le_a hf' Z).trans
      (ENNReal.ofReal_le_ofReal (by
        have := WE.one_le_a Z
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc' (by linarith))
          (by positivity)))) (ε := h ^ 2) (sq_nonneg h) hM ?_ ?_ ?_ ?_
  · refine main.trans_eq ?_
    unfold prodConst
    ring
  · intro Z hZ
    have a0 := WE.one_le_a Z
    have hZr : h • Z ∈ Metric.ball (0 : E2) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hh.le, mul_comm, ← lt_div_iff₀ hh]
      exact mem_ball_zero_iff.1 hZ
    obtain ⟨-, d1, d2⟩ := H.chart.2.2 _ hZr
    have w0 : ∀ j : Fin 3, 0 ≤ c j * fWeight (aE Z) j := fun j ↦ by
      have := hc j
      unfold fWeight; split_ifs <;> positivity
    have f1 : ∀ j : Fin 3, ‖f j (scaledChart g x E h Z)‖ ≤ 2 * (c j * fWeight (aE Z) j) := fun j ↦ by
      have k5 := norm_add_le (f j (scaledChart g x E h Z) - f' j Z) (f' j Z)
      rw [sub_add_cancel] at k5
      have := (hff j Z hZ).trans (mul_le_of_le_one_left (w0 j) hh2)
      linarith [hf' j Z]
    have f2 : ∀ j : Fin 3, ‖f' j Z‖ ≤ 2 * (c j * fWeight (aE Z) j) := fun j ↦ by
      linarith [hf' j Z, w0 j]
    have f3 : ∀ j : Fin 3, ‖f j (scaledChart g x E h Z) - f' j Z‖ ≤
        h ^ 2 * (2 * (c j * fWeight (aE Z) j)) := fun j ↦ by
      refine (hff j Z hZ).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg h))
      linarith [w0 j]
    have hCa : C ≤ C * aE Z ^ 2 := le_mul_of_one_le_right hC (one_le_pow₀ a0)
    have e1 : ‖(scaledDensity g x E h Z : ℂ)‖ ≤ C * aE Z ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hD0 Z)]
      exact (show scaledDensity g x E h Z ≤ C from d1).trans hCa
    have e2 : ‖(1 : ℂ)‖ ≤ C * aE Z ^ 2 := by rw [norm_one]; linarith
    have e3 : ‖(scaledDensity g x E h Z : ℂ) - 1‖ ≤ h ^ 2 * (C * aE Z ^ 2) := by
      rw [show (scaledDensity g x E h Z : ℂ) - 1 = ((scaledDensity g x E h Z - 1 : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
      refine (show |scaledDensity g x E h Z - 1| ≤ _ from d2).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hh.le, mul_pow]
      have : ‖Z‖ ≤ aE Z := by unfold aE; linarith
      calc C * (h ^ 2 * ‖Z‖ ^ 2) ≤ C * (h ^ 2 * aE Z ^ 2) := by gcongr
        _ = _ := by ring
    have key := norm_prod_sub_prod_le (Finset.univ : Finset (Fin 4))
      (a := ![f 0 (scaledChart g x E h Z), f 1 (scaledChart g x E h Z), f 2 (scaledChart g x E h Z),
        scaledDensity g x E h Z]) (b := ![f' 0 Z, f' 1 Z, f' 2 Z, 1])
      (M := ![2 * (c 0 * fWeight (aE Z) 0), 2 * (c 1 * fWeight (aE Z) 1),
        2 * (c 2 * fWeight (aE Z) 2), C * aE Z ^ 2]) (ε := h ^ 2)
      (fun i _ ↦ by fin_cases i; exacts [f1 0, f1 1, f1 2, e1])
      (fun i _ ↦ by fin_cases i; exacts [f2 0, f2 1, f2 2, e2])
      (fun i _ ↦ by fin_cases i; exacts [f3 0, f3 1, f3 2, e3])
    rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four] at key
    simp only [Matrix.cons_val, Finset.card_univ, Fintype.card_fin, mul_one] at key
    rw [← ENNReal.ofReal_mul (sq_nonneg h), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have eL : prodInt f (scaledChart g x E h Z) * (scaledDensity g x E h Z : ℂ) - prodInt f' Z =
        f 0 (scaledChart g x E h Z) * f 1 (scaledChart g x E h Z) * f 2 (scaledChart g x E h Z) *
          scaledDensity g x E h Z - f' 0 Z * f' 1 Z * f' 2 Z := by
      simp only [prodInt]; ring
    rw [eL]
    refine key.trans ?_
    simp only [fWeight, ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      ite_false]
    have e4 : (aE Z ^ 32)⁻¹ ≤ (aE Z ^ 6)⁻¹ := by gcongr; norm_num
    calc _ = h ^ 2 * (32 * C * c' * (aE Z ^ 32)⁻¹) := by
          rw [hc'def]; push_cast; field_simp; ring
      _ ≤ _ := by gcongr
  · refine (WX.lintegral_far_le hε hc' (measurableSet_gball g x r).compl
      fun y hy ↦ H.one_le_of_notMem hy).trans (ENNReal.ofReal_le_ofReal ?_)
    calc ε * (c' * A) = h ^ 2 * (1 * 1 * A * (r ^ 2)⁻¹ * c') := by simp only [ε]; ring
      _ ≤ _ := by gcongr <;> linarith
  · refine (WE.lintegral_far_le hε (by positivity : 0 ≤ 32 * C * c') measurableSet_ball.compl
      fun y hy ↦ H.one_le_of_notMem_ball hy).trans (ENNReal.ofReal_le_ofReal ?_)
    calc ε * (32 * C * c' * A) = h ^ 2 * (32 * C * A * (r ^ 2)⁻¹ * c') := by simp only [ε]; ring
      _ ≤ _ := by gcongr; linarith
  · have h1 := WE.lintegral_far_le zero_le_one (by positivity : 0 ≤ 32 * C * c') MeasurableSet.univ
      fun y _ ↦ by rw [one_mul]; exact one_le_pow₀ (WE.one_le_a y)
    rw [Measure.restrict_univ] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    calc 1 * (32 * C * c' * A) = 32 * C * A * 1 * c' := by ring
      _ ≤ _ := by gcongr; linarith

end CompareProduct

end HearSurface
