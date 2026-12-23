module

public import Solution.HearSurface.LocalTests.TransportExpansion
public import Solution.HearSurface.Kernels.RescaledKernel

/-!
# Normal charts of a family of metrics

For a family of metrics with finitely many of the bounds (16) with `σ = 0` there are a common
radius and a common constant for the normal charts about all points
(`exists_family_normalChart`):
* the normal coordinates are injective and have the image of a ball;
* the area density is `1 + O(|Z|²)`;
* the distance of two points is the Euclidean distance of their coordinates up to a relative error
  of second order.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal NNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The Jacobian of the exponential maps is `1 + O(|v|²)` for `|v| < r`, with the constant `C`. -/
def JacobianBound (g : Metric S) (r C : ℝ) : Prop :=
  ∀ (x : S) (v : TangentSpace (𝓡 2) (pt g x)), ‖v‖ < r →
    |LinearMap.normDet (U := TangentSpace (𝓡 2) (pt g x))
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
        (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) v).toLinearMap - 1| ≤ C * ‖v‖ ^ 2

/-- **The distance in normal coordinates**, for all metrics with a lower bound of the injectivity
radii and a bound of the Jacobians. -/
theorem exists_abs_gdist_sub_le_of_jacobian {r₁ r₂ C₀ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ g : Metric S,
      (∀ x : S, ENNReal.ofReal r₁ ≤ injRadiusAt g x) → JacobianBound g r₂ C₀ →
      ∀ (x : S) (E : Frame g x) (a b : E2), ‖a‖ < r → ‖b‖ < r →
        |gdist g (normalCoord g x E a) (normalCoord g x E b) - ‖a - b‖| ≤
          C * (‖a‖ + ‖b‖) ^ 2 * ‖a - b‖ := by
  set κ := max C₀ 1
  have hκ1 : 1 ≤ κ := le_max_right _ _
  have hκ : 0 < κ := by linarith
  set r := min (min r₁ r₂) (1 / (2 * κ)) / 8
  have hr : 0 < r := by positivity
  have hrr₁ : 8 * r ≤ r₁ := by
    simp only [r]; linarith [min_le_left (min r₁ r₂) (1 / (2 * κ)), min_le_left r₁ r₂]
  have hrr₂ : 8 * r ≤ r₂ := by
    simp only [r]; linarith [min_le_left (min r₁ r₂) (1 / (2 * κ)), min_le_right r₁ r₂]
  have hrκ : 8 * r ≤ 1 / (2 * κ) := by
    simp only [r]; linarith [min_le_right (min r₁ r₂) (1 / (2 * κ))]
  refine ⟨r, hr, 32 * κ, by positivity, fun g hn₁ hn₂ ↦ ?_⟩
  intro x E a b ha hb'
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  have : IsRiemannianManifold (𝓡 2) (WithMetric g) := ⟨fun _ _ ↦ rfl⟩
  set ρ := ‖a‖ + ‖b‖
  rcases (add_nonneg (norm_nonneg a) (norm_nonneg b)).eq_or_lt with h0 | hρ
  · have ha0 : a = 0 := norm_eq_zero.1 (by linarith [norm_nonneg a, norm_nonneg b])
    have hb0 : b = 0 := norm_eq_zero.1 (by linarith [norm_nonneg a, norm_nonneg b])
    subst ha0 hb0
    simp
  change 0 < ρ at hρ
  have hρr : 4 * ρ < 8 * r := by simp only [ρ]; linarith
  have hR : ENNReal.ofReal (4 * ρ) ≤ injectivityRadiusAt (𝓡 2) (WithMetric g) (pt g x) :=
    (ENNReal.ofReal_le_ofReal (hρr.le.trans hrr₁)).trans (hn₁ x)
  have hnd := isNormalDomain_ball_of_le_injectivityRadiusAt (by positivity : 0 < 4 * ρ) hR
  set ε := κ * (4 * ρ) ^ 2 with hεdef
  have hε0 : 0 < ε := by positivity
  have hε : ε ≤ 1 / 2 := by
    have h4 : 4 * ρ ≤ 1 / (2 * κ) := hρr.le.trans hrκ
    calc ε ≤ κ * (1 / (2 * κ)) ^ 2 := by simp only [ε]; gcongr
      _ = 1 / (4 * κ) := by field_simp; ring
      _ ≤ 1 / 2 := by gcongr; linarith
  set c : ℝ≥0 := ⟨1 + 2 * ε, by positivity⟩
  have hcc : (c : ℝ) = 1 + 2 * ε := rfl
  have hc : 1 < c := by rw [← NNReal.coe_lt_coe, hcc]; push_cast; linarith
  have hcinv : (c : ℝ)⁻¹ ≤ 1 - ε := by
    rw [hcc, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 2) (pt g x)) = 2 :=
    finrank_tangentSpace_withMetric g _
  have hbd : ∀ v ∈ Metric.ball (0 : TangentSpace (𝓡 2) (pt g x)) (4 * ρ),
      ∀ w : TangentSpace (𝓡 2) (pt g x),
      (c : ℝ)⁻¹ * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
        (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) v w‖ ∧
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
        (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) v w‖ ≤ (c : ℝ) * ‖w‖ := by
    intro v hv w
    have hv' : ‖v‖ < 4 * ρ := mem_ball_zero_iff.1 hv
    rcases eq_or_ne v 0 with rfl | hv0
    · have h1 : ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
        (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) 0 w‖ = ‖w‖ := by
        rw [mfderiv_riemannianExp_apply_zero, riemannianExp_zero]
      rw [h1]
      have := norm_nonneg w
      constructor
      · nlinarith
      · nlinarith
    · let D : TangentSpace (𝓡 2) (pt g x) →ₗ[ℝ] TangentSpace (𝓡 2)
          (riemannianExp (𝓡 2) (WithMetric g) (pt g x) v) :=
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
          (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) v).toLinearMap
      have hdet : |D.normDet - 1| ≤ ε := by
        refine (hn₂ x v (by linarith)).trans ?_
        simp only [ε]
        gcongr
        exact le_max_left _ _
      have hrad : ∀ w, ⟪D v, D w⟫_ℝ = ⟪v, w⟫_ℝ := fun w ↦
        inner_mfderiv_riemannianExp_radial (by simp [expDomain_eq_univ_of_compactSpace])
      have h1 := norm_bounds_of_radial hfin D hv0 hrad hε0.le (by linarith) hdet w
      have := norm_nonneg w
      refine ⟨le_trans ?_ h1.1, h1.2.trans ?_⟩
      · gcongr
      · rw [hcc]; gcongr; linarith
  have hEball : ∀ Z : E2, ‖Z‖ ≤ ρ → E Z ∈ Metric.ball (0 : TangentSpace (𝓡 2) (pt g x))
      (4 * ρ / 3) := fun Z hZ ↦ by
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]; linarith
  have hab := edist_bounds_of_norm_mfderiv_bounds hnd hc hbd
    (hEball a (by simp only [ρ]; linarith [norm_nonneg b]))
    (hEball b (by simp only [ρ]; linarith [norm_nonneg a]))
  have hed : (edist (E a) (E b)).toReal = ‖a - b‖ := by
    rw [eDist_eq_eNorm_sub, toReal_eNorm, ← map_sub, LinearIsometryEquiv.norm_map]
  have hed' : edist (E a) (E b) ≠ ⊤ := by
    rw [eDist_eq_eNorm_sub]; exact eNorm_ne_top
  have hne := riemannianEDist_ne_top (𝓡 2) (riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E a))
    (riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E b))
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hne) hab.1
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hed') hab.2
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hed, hcc] at h3
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hed, hcc] at h4
  change ‖a - b‖ ≤ (1 + 2 * ε) * gdist g (normalCoord g x E a) (normalCoord g x E b) at h3
  change gdist g (normalCoord g x E a) (normalCoord g x E b) ≤ (1 + 2 * ε) * ‖a - b‖ at h4
  have h5 : 32 * κ * ρ ^ 2 = 2 * ε := by simp only [ε]; ring
  rw [h5, abs_le]
  have := norm_nonneg (a - b)
  have hd0 := gdist_nonneg g (normalCoord g x E a) (normalCoord g x E b)
  generalize gdist g (normalCoord g x E a) (normalCoord g x E b) = d at *
  generalize ‖a - b‖ = t at *
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - 2 * ε), mul_nonneg hε0.le hd0,
      mul_nonneg (mul_nonneg hε0.le hε0.le) hd0]
  · linarith

/-- **Normal charts**, for all metrics with a lower bound of the injectivity radii and a bound of
the Jacobians. -/
theorem exists_isNormalChart_of_jacobian {r₁ r₂ C₀ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ r > 0, ∃ C > 0, ∀ g : Metric S,
      (∀ x : S, ENNReal.ofReal r₁ ≤ injRadiusAt g x) → JacobianBound g r₂ C₀ →
      ∀ (x : S) (E : Frame g x), IsNormalChart g x E r C := by
  set C := max C₀ 2
  have hC2 : 2 ≤ C := le_max_right _ _
  have hC0 : 0 < C := by linarith
  set r := min (min r₁ r₂) (1 / (2 * C))
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (by positivity)
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hrC : r ≤ 1 / (2 * C) := min_le_right _ _
  refine ⟨r, hr, C, hC0, fun g hn₁ hn₂ x E ↦ ?_⟩
  have hinj : ENNReal.ofReal r ≤ injRadiusAt g x :=
    (ENNReal.ofReal_le_ofReal hrr₁).trans (hn₁ x)
  refine ⟨injOn_expX_comp g hinj E, image_expX_comp_ball g hinj E,
    fun Z hZ ↦ ?_⟩
  have hZr : ‖Z‖ < r := mem_ball_zero_iff.1 hZ
  have hEZ : ‖E Z‖ = ‖Z‖ := E.norm_map Z
  have hD := hn₂ x (E Z) (by rw [hEZ]; exact hZr.trans_le hrr₂)
  rw [hEZ, ← show areaDensity g x E Z = _ from sqrt_gram_mfderiv_riemannianExp_comp g x E Z] at hD
  have hZ2 : ‖Z‖ ^ 2 ≤ (1 / (2 * C)) ^ 2 := by
    gcongr
    exact hZr.le.trans hrC
  have hsmall : C * ‖Z‖ ^ 2 ≤ 1 / 8 := by
    calc C * ‖Z‖ ^ 2 ≤ C * (1 / (2 * C)) ^ 2 := by gcongr
      _ = 1 / (4 * C) := by field_simp; ring
      _ ≤ 1 / 8 := by gcongr; linarith
  have hD' : |areaDensity g x E Z - 1| ≤ C * ‖Z‖ ^ 2 :=
    hD.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have habs := abs_le.1 (hD'.trans hsmall)
  have hCinv : C⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos hC2
  exact ⟨by linarith, by linarith, hD'⟩

/-- A normal chart on a smaller ball and with a larger constant. -/
theorem IsNormalChart.mono {g : Metric S} {x : S} {E : Frame g x} {r r' C C' : ℝ}
    (h : IsNormalChart g x E r C) (hr : 0 < r) (hrr : r' ≤ r) (hC : C ≤ C') :
    IsNormalChart g x E r' C' := by
  have hC0 := h.C_pos hr
  have hb := Metric.ball_subset_ball (x := (0 : E2)) hrr
  have himg : normalCoord g x E '' Metric.ball 0 r' = {y | gdist g x y < r'} := by
    ext y
    have h1 := Set.ext_iff.1 (h.image_ball hrr) (toW g y)
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact h1.1 ⟨Z, hZ, rfl⟩
    · intro hy
      obtain ⟨Z, hZ, hZy⟩ := h1.2 hy
      exact ⟨Z, hZ, congrArg WithMetric.ofWithMetric hZy⟩
  refine ⟨h.1.mono hb, himg, fun Z hZ ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2.2 Z (hb hZ)
  exact ⟨(inv_anti₀ hC0 hC).trans h1, h2.trans hC, h3.trans (by gcongr)⟩

/-- The Jacobians of a metric with `|U₀ - 1| ≤ C d²`. -/
theorem jacobianBound_of_transportX {g : Metric S} {r C : ℝ} (hC : 0 ≤ C) (hr : r ≤ injRad g)
    (hrC : C * r ^ 2 ≤ 1 / 2) (h : ∀ x y : S, gdist g x y < r →
      |transportX g 0 x y - 1| ≤ C * gdist g x y ^ 2) : JacobianBound g r (10 * C) := by
  intro y v hv
  have hvi : v ∈ Metric.ball (0 : TangentSpace (𝓡 2) (pt g y)) (injRad g) :=
    mem_ball_zero_iff.2 (hv.trans_le hr)
  have hN := isNormalDomain_injRad g (pt g y)
  set x : S := (riemannianExp (𝓡 2) (WithMetric g) (pt g y) v).ofWithMetric
  have hlog : normalLog g (toW g y) (toW g x) = v := hN.riemannianLog_riemannianExp hvi
  have hd : gdist g x y = ‖v‖ := by
    let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
    have he : riemannianEDist (𝓡 2) (pt g y) (riemannianExp (𝓡 2) (WithMetric g) (pt g y) v) =
        ‖v‖ₑ := hN.edist_riemannianExp_eq_of_mem_ball subset_rfl hvi
    rw [gdist_comm]
    change (riemannianEDist (𝓡 2) (pt g y)
      (riemannianExp (𝓡 2) (WithMetric g) (pt g y) v)).toReal = _
    rw [he, toReal_eNorm]
  have h1 := h x y (by rw [hd]; exact hv)
  rw [hd] at h1
  rw [← normalDensity_eq_normDet]
  have hθ := normalDensity_pos g (pt g y) (hv.trans_le hr)
  have h2 : transportX g 0 x y = (normalDensity g (pt g y) v) ^ (-(1 / 2 : ℝ)) := by
    change (normalDensity g (toW g y) (normalLog g (toW g y) (toW g x))) ^ (-(1 / 2 : ℝ)) = _
    rw [hlog]
  rw [h2] at h1
  set θ := normalDensity g (pt g y) v
  set s := θ ^ (-(1 / 2 : ℝ)) with hs
  have hss : s ^ 2 * θ = 1 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hθ.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hθ.ne']
  have h3 : C * ‖v‖ ^ 2 ≤ 1 / 2 := by
    refine le_trans ?_ hrC
    gcongr
  have h4 := abs_le.1 (h1.trans h3)
  have hs2 : 1 / 2 ≤ s := by linarith [h4.1]
  have h5 : θ ≤ 4 := by
    have : (1 / 4) * θ ≤ s ^ 2 * θ := by gcongr; nlinarith
    linarith
  have h6 : θ - 1 = θ * (1 + s) * (1 - s) := by linear_combination hss
  rw [h6, abs_mul, abs_of_nonneg (by nlinarith), abs_sub_comm]
  calc θ * (1 + s) * |s - 1| ≤ 4 * (1 + 3 / 2) * (C * ‖v‖ ^ 2) := by gcongr; linarith
    _ = _ := by ring

/-- **Normal charts of a family.** Finitely many of the bounds (16) with `σ = 0` give a common
radius `r` and a common constant `C` for the normal charts about all points, for the distances in
these charts and for the leading transport coefficient. -/
theorem exists_family_normalChart :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ), HasBounds16 0 n β h →
      ∃ r > 0, ∃ C > 0, ∀ i, r ≤ injRad (β i) ∧
        (∀ x y : S, gdist (β i) x y < r → |transportX (β i) 0 x y - 1| ≤ C * gdist (β i) x y ^ 2) ∧
        ∀ (x : S) (E : Frame (β i) x), IsNormalChart (β i) x E r C ∧
          ∀ a b : E2, ‖a‖ < r → ‖b‖ < r →
            |gdist (β i) (normalCoord (β i) x E a) (normalCoord (β i) x E b) - ‖a - b‖| ≤
              C * (‖a‖ + ‖b‖) ^ 2 * ‖a - b‖ := by
  obtain ⟨n, hn⟩ := exists_transportX_expansion (X := S) 0
  refine ⟨n, fun {ι} β h hb ↦ ?_⟩
  obtain ⟨r₀, hr₀, hinj, C, hC, H⟩ := hn β h hb
  set r₂ := min (min r₀ 1) (1 / (2 * (2 * C + 1)))
  have hr₂ : 0 < r₂ := by positivity
  have hr₂1 : r₂ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₂0 : r₂ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂C : 2 * C * r₂ ^ 2 ≤ 1 / 2 := by
    have h1 : r₂ ≤ 1 / (2 * (2 * C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hU : ∀ i, ∀ x y : S, gdist (β i) x y < r₂ →
      |transportX (β i) 0 x y - 1| ≤ 2 * C * gdist (β i) x y ^ 2 := fun i x y hxy ↦ by
    obtain ⟨hκ, h1⟩ := H i
    have h2 := (h1 x y (hxy.trans_le hr₂0)).2.1
    have k1 := abs_le.1 (hκ x)
    have k2 := abs_le.1 (hκ y)
    have hd := gdist_nonneg (β i) x y
    have hd4 : gdist (β i) x y ^ 4 ≤ gdist (β i) x y ^ 2 :=
      pow_le_pow_of_le_one hd (hxy.le.trans hr₂1) (by norm_num)
    have hd2 : 0 ≤ gdist (β i) x y ^ 2 := by positivity
    have h3 : |(gaussCurv (β i) x + gaussCurv (β i) y) / 24 * gdist (β i) x y ^ 2| ≤
        C * gdist (β i) x y ^ 2 := by
      rw [abs_mul, abs_of_nonneg hd2]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hd2
    calc _ = |(transportX (β i) 0 x y - 1 -
          (gaussCurv (β i) x + gaussCurv (β i) y) / 24 * gdist (β i) x y ^ 2) +
          (gaussCurv (β i) x + gaussCurv (β i) y) / 24 * gdist (β i) x y ^ 2| := by congr 1; ring
      _ ≤ C * gdist (β i) x y ^ 4 + C * gdist (β i) x y ^ 2 := (abs_add_le _ _).trans
          (add_le_add h2 h3)
      _ ≤ _ := by nlinarith
  have hJ : ∀ i, JacobianBound (β i) r₂ (10 * (2 * C)) := fun i ↦
    jacobianBound_of_transportX (by positivity) (hr₂0.trans (hinj i)) hr₂C (hU i)
  have hI : ∀ i, ∀ x : S, ENNReal.ofReal r₀ ≤ injRadiusAt (β i) x := fun i x ↦
    ((ENNReal.ofReal_le_ofReal (hinj i)).trans ENNReal.ofReal_toReal_le).trans
      (injectivityRadius_le _)
  obtain ⟨r₃, hr₃, C₃, hC₃, h₃⟩ := exists_isNormalChart_of_jacobian (S := S) (C₀ := 10 * (2 * C))
    hr₀ hr₂
  obtain ⟨r₄, hr₄, C₄, hC₄, h₄⟩ := exists_abs_gdist_sub_le_of_jacobian (S := S)
    (C₀ := 10 * (2 * C)) hr₀ hr₂
  set r := min (min r₂ r₃) r₄
  have e2 : r ≤ r₂ := (min_le_left _ _).trans (min_le_left _ _)
  have e3 : r ≤ r₃ := (min_le_left _ _).trans (min_le_right _ _)
  have e4 : r ≤ r₄ := min_le_right _ _
  refine ⟨r, by positivity, C₃ + C₄ + 2 * C, by positivity, fun i ↦
    ⟨e2.trans (hr₂0.trans (hinj i)), fun x y hxy ↦ (hU i x y (hxy.trans_le e2)).trans ?_,
      fun x E ↦ ⟨(h₃ (β i) (hI i) (hJ i) x E).mono hr₃ e3 (by linarith), fun a b ha hb ↦
        (h₄ (β i) (hI i) (hJ i) x E a b (ha.trans_le e4) (hb.trans_le e4)).trans ?_⟩⟩⟩
  · gcongr; linarith
  · gcongr; linarith

end HearSurface
