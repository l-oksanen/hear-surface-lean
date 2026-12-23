module

public import Solution.HearSurface.LocalTests.CubicMajorant
public import Solution.HearSurface.LocalTests.NormalFamily

/-!
# Weights and the rescaled chart

* `lintegral_cubWeight_le`: the integral of the weighted product of three kernels along a
  triangle, on all triples and on the triples with a point far from the center;
* `map_rescaledChart`: the normal chart at the scale `h` pushes the density to the area divided by
  `h²`; `map_rescaledChart₃` is the version for triples of points.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal NNReal

/-- The weight of the six factors of the cubic form. Here `a₀, a₁, a₂` are the weights of the
points, and `b₀, b₁, b₂` are the weights of the sides of the triangle. -/
def cubWeight (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) : ℝ :=
  (a₀ ^ 46)⁻¹ * a₁ ^ 6 * a₂ ^ 6 * ((a₀ * a₁) ^ 2 * (a₁ * a₂) ^ 2 * (a₂ * a₀) ^ 2) *
    ((b₀ ^ 16)⁻¹ * (b₁ ^ 16)⁻¹ * (b₂ ^ 16)⁻¹)

theorem cubWeight_le {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (h₀ : 1 ≤ a₀) (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂)
    (k₀ : 1 ≤ b₀) (k₁ : 1 ≤ b₁) (k₂ : 1 ≤ b₂) (e₁ : a₁ ≤ a₀ * b₀) (e₂ : a₂ ≤ a₀ * b₂) :
    cubWeight a₀ a₁ a₂ b₀ b₁ b₂ * (a₀ * a₁ * a₂) ^ 2 ≤ (a₀ ^ 4)⁻¹ := by
  have p1 : a₁ ^ 12 ≤ (a₀ * b₀) ^ 12 := by gcongr
  have p2 : a₂ ^ 12 ≤ (a₀ * b₂) ^ 12 := by gcongr
  have e : cubWeight a₀ a₁ a₂ b₀ b₁ b₂ * (a₀ * a₁ * a₂) ^ 2 =
      a₀ ^ 6 * (a₁ ^ 12 * a₂ ^ 12) / (a₀ ^ 46 * (b₀ ^ 16 * b₁ ^ 16 * b₂ ^ 16)) := by
    unfold cubWeight; field_simp
  rw [e, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have q0 : b₀ ^ 12 ≤ b₀ ^ 16 := pow_le_pow_right₀ k₀ (by norm_num)
  have q2 : b₂ ^ 12 ≤ b₂ ^ 16 := pow_le_pow_right₀ k₂ (by norm_num)
  have q1 : 1 ≤ b₁ ^ 16 := one_le_pow₀ k₁
  have q3 : a₀ ^ 34 ≤ a₀ ^ 46 := pow_le_pow_right₀ h₀ (by norm_num)
  calc a₀ ^ 6 * (a₁ ^ 12 * a₂ ^ 12) * a₀ ^ 4
      ≤ a₀ ^ 6 * ((a₀ * b₀) ^ 12 * (a₀ * b₂) ^ 12) * a₀ ^ 4 := by gcongr
    _ = a₀ ^ 34 * (b₀ ^ 12 * 1 * b₂ ^ 12) := by ring
    _ ≤ a₀ ^ 46 * (b₀ ^ 16 * b₁ ^ 16 * b₂ ^ 16) := by gcongr

theorem cubWeight_nonneg {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (h₀ : 1 ≤ a₀) (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂)
    (k₀ : 1 ≤ b₀) (k₁ : 1 ≤ b₁) (k₂ : 1 ≤ b₂) : 0 ≤ cubWeight a₀ a₁ a₂ b₀ b₁ b₂ := by
  unfold cubWeight; positivity

/-- A space with a weight `a` of the points and a weight `b` of the pairs of points, for the
bound of the cubic form: `a` is integrable to the power `-4`, and `a(y') ≤ a(y) b(y, y')`. -/
structure WeightSpace {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (a : Y → ℝ)
    (b : Y → Y → ℝ) (A : ℝ) : Prop where
  meas_a : Measurable a
  one_le_a : ∀ y, 1 ≤ a y
  one_le_b : ∀ y y', 1 ≤ b y y'
  a_le : ∀ y y', a y' ≤ a y * b y y'
  b_symm : ∀ y y', b y y' = b y' y
  A_nonneg : 0 ≤ A
  int_a : ∫⁻ y, ENNReal.ofReal ((a y ^ 4)⁻¹) ∂μ ≤ ENNReal.ofReal A

/-- The majorant of the cubic form on a weight space. -/
def cubMaj {Y : Type*} (a : Y → ℝ) (b : Y → Y → ℝ) (Q : Fin 3 → Y → Y → ℝ≥0∞) (c : ℝ)
    (p : Y × Y × Y) : ℝ≥0∞ :=
  ENNReal.ofReal (c * cubWeight (a p.1) (a p.2.1) (a p.2.2) (b p.1 p.2.1) (b p.2.1 p.2.2)
    (b p.2.2 p.1)) * (Q 0 p.1 p.2.1 * Q 1 p.2.1 p.2.2 * Q 2 p.2.2 p.1)

section

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {a : Y → ℝ} {b : Y → Y → ℝ}
  {A : ℝ} (H : WeightSpace μ a b A) {Q : Fin 3 → Y → Y → ℝ≥0∞}
  (hQ : ∀ j, Measurable fun p : Y × Y ↦ Q j p.1 p.2)
  (hrow : ∀ j x, ∫⁻ y, Q j x y ∂μ ≤ ENNReal.ofReal A)
  (hcol : ∀ j y, ∫⁻ x, Q j x y ∂μ ≤ ENNReal.ofReal A)
  {l : Fin 3} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x y, Q l x y ≤ ENNReal.ofReal B) {c : ℝ} (hc : 0 ≤ c)
include H hQ hrow hcol hB0 hB hc

/-- **The integral of the majorant far from the center.** On a set of triples on which
`1 ≤ ε (a₀ a₁ a₂)²`, the integral of the majorant is at most `ε c B A³`. -/
theorem lintegral_cubMaj_le {ε : ℝ} (hε : 0 ≤ ε) {U : Set (Y × Y × Y)} (hU : MeasurableSet U)
    (hUε : ∀ p ∈ U, 1 ≤ ε * (a p.1 * a p.2.1 * a p.2.2) ^ 2) :
    ∫⁻ p in U, cubMaj a b Q c p ∂(μ.prod (μ.prod μ)) ≤ ENNReal.ofReal (ε * (c * B * A ^ 3)) := by
  have hA := H.A_nonneg
  have hm : Measurable fun y ↦ ENNReal.ofReal ((a y ^ 4)⁻¹) :=
    (H.meas_a.pow_const 4).inv.ennreal_ofReal
  have h1 := lintegral_triple_le (μ := μ) hQ hrow hcol hB (hm.const_mul (ENNReal.ofReal (ε * c)))
  calc ∫⁻ p in U, cubMaj a b Q c p ∂(μ.prod (μ.prod μ))
      ≤ ∫⁻ p in U, ENNReal.ofReal (ε * c) * ENNReal.ofReal ((a p.1 ^ 4)⁻¹) *
          (Q 0 p.1 p.2.1 * Q 1 p.2.1 p.2.2 * Q 2 p.2.2 p.1) ∂(μ.prod (μ.prod μ)) := by
        refine setLIntegral_mono' hU fun p hp ↦ ?_
        rw [cubMaj]
        gcongr
        rw [← ENNReal.ofReal_mul (mul_nonneg hε hc)]
        refine ENNReal.ofReal_le_ofReal ?_
        have a0 := H.one_le_a p.1
        have a1 := H.one_le_a p.2.1
        have a2 := H.one_le_a p.2.2
        have b0 := H.one_le_b p.1 p.2.1
        have b1 := H.one_le_b p.2.1 p.2.2
        have b2 := H.one_le_b p.2.2 p.1
        have w0 := cubWeight_nonneg a0 a1 a2 b0 b1 b2
        have w1 := cubWeight_le a0 a1 a2 b0 b1 b2 (H.a_le _ _) (by
          rw [H.b_symm]; exact H.a_le _ _)
        set W := cubWeight (a p.1) (a p.2.1) (a p.2.2) (b p.1 p.2.1) (b p.2.1 p.2.2) (b p.2.2 p.1)
        calc c * W = c * W * 1 := (mul_one _).symm
          _ ≤ c * W * (ε * (a p.1 * a p.2.1 * a p.2.2) ^ 2) :=
              mul_le_mul_of_nonneg_left (hUε p hp) (mul_nonneg hc w0)
          _ = ε * c * (W * (a p.1 * a p.2.1 * a p.2.2) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left w1 (mul_nonneg hε hc)
    _ ≤ _ := (setLIntegral_le_lintegral _ _).trans h1
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal A ^ 2 * (ENNReal.ofReal (ε * c) * ENNReal.ofReal A) := by
        rw [lintegral_const_mul _ hm]
        gcongr
        exact H.int_a
    _ = _ := by
        rw [← ENNReal.ofReal_pow hA, ← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- The integral of the majorant over all triples. -/
theorem lintegral_cubMaj_univ_le :
    ∫⁻ p, cubMaj a b Q c p ∂(μ.prod (μ.prod μ)) ≤ ENNReal.ofReal (c * B * A ^ 3) := by
  have h := lintegral_cubMaj_le H hQ hrow hcol hB0 hB hc zero_le_one MeasurableSet.univ
    (fun p _ ↦ by
      rw [one_mul]
      exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (H.one_le_a _) (H.one_le_a _)) (H.one_le_a _)))
  rwa [Measure.restrict_univ, one_mul] at h

end

/-! ### The rescaled chart -/

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The area divided by `h²`. -/
def scaledVol (g : Metric S) (h : ℝ) : Measure (WithMetric g) :=
  ENNReal.ofReal (h ^ 2)⁻¹ • vol g

instance (g : Metric S) (h : ℝ) : IsFiniteMeasure (scaledVol g h) := by
  unfold scaledVol
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The normal chart at the scale `h`. -/
def scaledChart (g : Metric S) (x : S) (E : Frame g x) (h : ℝ) (Z : E2) : WithMetric g :=
  normalCoordW g x E (h • Z)

theorem measurable_scaledChart (g : Metric S) (x : S) (E : Frame g x) (h : ℝ) :
    Measurable (scaledChart g x E h) :=
  ((continuous_normalCoordW g x E).comp (continuous_const_smul h)).measurable

/-- The area density at the scale `h`. -/
def scaledDensity (g : Metric S) (x : S) (E : Frame g x) (h : ℝ) (Z : E2) : ℝ :=
  areaDensity g x E (h • Z)

theorem measurable_scaledDensity (g : Metric S) (x : S) (E : Frame g x) (h : ℝ) :
    Measurable (scaledDensity g x E h) :=
  (measurable_areaDensity g x E).comp (continuous_const_smul h).measurable

/-- **Change of variables in the chart at the scale `h`.** -/
theorem map_rescaledChart {g : Metric S} {x : S} {E : Frame g x} {r C h : ℝ}
    (hc : IsNormalChart g x E r C) (hh : 0 < h) :
    Measure.map (scaledChart g x E h) ((volume.restrict (Metric.ball (0 : E2) (r / h))).withDensity
      fun Z ↦ ENNReal.ofReal (scaledDensity g x E h Z)) = (scaledVol g h).restrict (gball g x r) := by
  have hm := measurable_scaledChart g x E h
  have hD := (measurable_scaledDensity g x E h).ennreal_ofReal
  have hW : Measurable (normalCoordW g x E) := (continuous_normalCoordW g x E).measurable
  have hD' := (measurable_areaDensity g x E).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hsc := Measure.map_addHaar_smul (volume : Measure E2) hh.ne'
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity)] at hsc
  have hsm : Measurable fun Z : E2 ↦ h • Z := (continuous_const_smul h).measurable
  have hfm : Measurable fun Z ↦ f (scaledChart g x E h Z) := hf.comp hm
  set G : E2 → ℝ≥0∞ := (Metric.ball (0 : E2) r).indicator fun Z ↦
    ENNReal.ofReal (areaDensity g x E Z) * f (normalCoordW g x E Z)
  have hG : Measurable G := (hD'.mul (hf.comp hW)).indicator measurableSet_ball
  have h1 : ∫⁻ Z, G (h • Z) = ENNReal.ofReal (h ^ 2)⁻¹ * ∫⁻ Z, G Z := by
    rw [← lintegral_map hG hsm, hsc, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_map hf hm, lintegral_withDensity_eq_lintegral_mul _ hD hfm, scaledVol,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← hc.image_ball le_rfl,
    hc.lintegral_image, ← lintegral_indicator measurableSet_ball,
    ← lintegral_indicator measurableSet_ball]
  refine Eq.trans (lintegral_congr fun Z ↦ ?_) h1
  have hmem : Z ∈ Metric.ball (0 : E2) (r / h) ↔ h • Z ∈ Metric.ball (0 : E2) r := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hh.le,
      lt_div_iff₀ hh, mul_comm]
  by_cases hZ : Z ∈ Metric.ball (0 : E2) (r / h)
  · simp only [G, indicator_of_mem hZ, indicator_of_mem (hmem.1 hZ), Pi.mul_apply,
      scaledDensity, scaledChart]
  · simp only [G, indicator_of_notMem hZ, indicator_of_notMem (mt hmem.2 hZ)]

/-- **Change of variables for triples.** -/
theorem map_rescaledChart₃ {g : Metric S} {x : S} {E : Frame g x} {r C h : ℝ}
    (hc : IsNormalChart g x E r C) (hh : 0 < h) :
    Measure.map (Prod.map (scaledChart g x E h) (Prod.map (scaledChart g x E h)
        (scaledChart g x E h)))
      (((volume : Measure (E2 × E2 × E2)).restrict (Metric.ball (0 : E2) (r / h) ×ˢ
          (Metric.ball (0 : E2) (r / h) ×ˢ Metric.ball (0 : E2) (r / h)))).withDensity
        fun p ↦ ENNReal.ofReal (scaledDensity g x E h p.1 *
          (scaledDensity g x E h p.2.1 * scaledDensity g x E h p.2.2))) =
      ((scaledVol g h).prod ((scaledVol g h).prod (scaledVol g h))).restrict
        (gball g x r ×ˢ (gball g x r ×ˢ gball g x r)) := by
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  have hm := measurable_scaledChart g x E h
  have hD := (measurable_scaledDensity g x E h).ennreal_ofReal
  have hD0 : ∀ Z, 0 ≤ scaledDensity g x E h Z := fun Z ↦ Real.sqrt_nonneg _
  have e : (fun p : E2 × E2 × E2 ↦ ENNReal.ofReal (scaledDensity g x E h p.1 *
      (scaledDensity g x E h p.2.1 * scaledDensity g x E h p.2.2))) = fun p ↦
      ENNReal.ofReal (scaledDensity g x E h p.1) * (ENNReal.ofReal (scaledDensity g x E h p.2.1) *
        ENNReal.ofReal (scaledDensity g x E h p.2.2)) := by
    funext p
    rw [ENNReal.ofReal_mul (hD0 _), ENNReal.ofReal_mul (hD0 _)]
  have hD2 : Measurable fun p : E2 × E2 ↦ ENNReal.ofReal (scaledDensity g x E h p.1) *
      ENNReal.ofReal (scaledDensity g x E h p.2) :=
    (hD.comp measurable_fst).mul (hD.comp measurable_snd)
  rw [e, Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.prod_restrict, ← prod_withDensity hD hD2, ← prod_withDensity hD hD,
    ← Measure.map_prod_map _ _ hm (hm.prodMap hm), ← Measure.map_prod_map _ _ hm hm,
    map_rescaledChart hc hh, Measure.prod_restrict, Measure.prod_restrict]

end HearSurface
