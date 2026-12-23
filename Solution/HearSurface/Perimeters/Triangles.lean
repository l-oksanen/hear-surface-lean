module

public import Solution.HearSurface.Perimeters.Distance
public import Solution.HearSurface.Perimeters.UniformExp
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Convex

/-!
# Small geodesic triangles

The geometric input to the proof of Lemma 8.

* `expX g x v`: the exponential map of `g` at `x`, with values in `X`.
* `exists_injRadius_lower`: a positive lower bound of the injectivity radius.
* `gdist_expX`, `expX_logMap`: the exponential map below the injectivity radius.
* `exists_norm_eq_one_angle_eq`: a unit vector at a given angle from a unit vector.
* `isPreconnected_setOf_gdist_mem`: shells about a point are preconnected.
* `exists_dist_expX_bounds`: the exponential map on small tangent balls nearly preserves
  distances, uniformly in the base point.
* `exists_isConvexNormal_ball`: small balls are convex normal neighborhoods.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set Function Module
open scoped Manifold ContDiff ENNReal NNReal

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In a real inner product space of dimension at least two, for every unit vector `u` and every
`θ ∈ [0, π]` there is a unit vector `v` at the angle `θ` from `u`. -/
theorem exists_norm_eq_one_angle_eq [FiniteDimensional ℝ V] (hV : 2 ≤ finrank ℝ V) {u : V}
    (hu : ‖u‖ = 1) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    ∃ v : V, ‖v‖ = 1 ∧ InnerProductGeometry.angle u v = θ := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (ℝ ∙ u)ᗮ, w ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ by
      rw [Submodule.orthogonal_eq_bot_iff] at h
      have := finrank_span_singleton (K := ℝ) hu0
      rw [h, finrank_top] at this
      omega
  set w' := ‖w‖⁻¹ • w
  have hw' : ‖w'‖ = 1 := norm_smul_inv_norm hw0
  have huw : inner ℝ u w' = 0 := by
    rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, mul_zero]
  refine ⟨Real.cos θ • u + Real.sin θ • w', ?_, ?_⟩
  · have : ‖Real.cos θ • u + Real.sin θ • w'‖ ^ 2 = 1 := by
      rw [@norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, huw]
      simp only [Real.norm_eq_abs, hu, hw', mul_one, mul_zero, conj_trivial, sq_abs, add_zero]
      linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg (Real.cos θ • u + Real.sin θ • w')]
  · rw [InnerProductGeometry.angle, inner_add_right, inner_smul_right, inner_smul_right, huw,
      real_inner_self_eq_norm_sq, hu]
    have : ‖Real.cos θ • u + Real.sin θ • w'‖ = 1 := by
      have h2 : ‖Real.cos θ • u + Real.sin θ • w'‖ ^ 2 = 1 := by
        rw [@norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, huw]
        simp only [Real.norm_eq_abs, hu, hw', mul_one, mul_zero, conj_trivial, sq_abs, add_zero]
        linarith [Real.sin_sq_add_cos_sq θ]
      nlinarith [norm_nonneg (Real.cos θ • u + Real.sin θ • w')]
    rw [this]
    simp only [one_pow, mul_one, mul_zero, add_zero, div_one]
    exact Real.arccos_cos hθ.1 hθ.2

/-- In a real normed space of dimension at least two, the set of vectors whose norm lies in a
preconnected set of positive numbers is preconnected. -/
theorem isPreconnected_setOf_norm_mem [FiniteDimensional ℝ V] (hV : 2 ≤ finrank ℝ V) {S : Set ℝ}
    (hS : IsPreconnected S) (hS0 : S ⊆ Ioi 0) : IsPreconnected {v : V | ‖v‖ ∈ S} := by
  have hrank : 1 < Module.rank ℝ V := by
    rw [← finrank_eq_rank]
    exact_mod_cast hV
  have hsph := (isConnected_sphere hrank (0 : V) zero_le_one).isPreconnected
  have heq : {v : V | ‖v‖ ∈ S} = (fun p : V × ℝ ↦ p.2 • p.1) '' (Metric.sphere 0 1 ×ˢ S) := by
    ext v
    constructor
    · intro hv
      have hv0 : v ≠ 0 := fun h ↦ by
        have := hS0 hv
        simp [h] at this
      refine ⟨(‖v‖⁻¹ • v, ‖v‖), ⟨?_, hv⟩, ?_⟩
      · simp only [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)
      · simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0)]
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      simp only [mem_sphere_iff_norm, sub_zero] at hu
      simp only [mem_ofPred_eq, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_pos (hS0 ht), ht]
  rw [heq]
  exact (hsph.prod hS).image _ (continuous_snd.smul continuous_fst).continuousOn

end InnerProduct

section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

variable (g : Metric X)

/-- The exponential map of `g` at `x`, with values in `X`. -/
def expX (x : X) (v : TangentSpace (𝓡 2) (pt g x)) : X :=
  (riemannianExp (𝓡 2) (WithMetric g) (pt g x) v).ofWithMetric

theorem continuous_expX (x : X) : Continuous (expX g x) := by
  have h := continuousOn_riemannianExp (I := 𝓡 2) (M := WithMetric g) (pt g x)
  rw [expDomain_eq_univ_of_compactSpace, continuousOn_univ] at h
  exact WithMetric.continuous_ofWithMetric.comp h

/-- The tangent spaces of a surface have dimension two. -/
theorem finrank_tangentSpace (x : X) : finrank ℝ (TangentSpace (𝓡 2) (pt g x)) = 2 :=
  finrank_euclideanSpace_fin

instance (x : X) : FiniteDimensional ℝ (TangentSpace (𝓡 2) (pt g x)) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))

/-- A positive lower bound of the injectivity radius of `g`. -/
theorem exists_injRadius_lower : ∃ r > 0, ∀ x, ENNReal.ofReal r ≤ injRadiusAt g x := by
  have h := injectivityRadius_pos (I := 𝓡 2) (M := WithMetric g)
  obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  exact ⟨r, ENNReal.ofReal_pos.1 hr0, fun x ↦ hr.le.trans (injectivityRadius_le _)⟩

/-- Below the injectivity radius, the exponential map at `x` moves by the norm of the vector. -/
theorem gdist_expX {x : X} {v : TangentSpace (𝓡 2) (pt g x)}
    (hv : ENNReal.ofReal ‖v‖ < injRadiusAt g x) : gdist g x (expX g x v) = ‖v‖ := by
  have h := riemannianEDist_riemannianExp_eq_enorm_of_enorm_lt_injectivityRadiusAt
    (I := 𝓡 2) (M := WithMetric g) (p := pt g x) (v := v) (by rwa [← ofReal_norm])
  simp only [gdist, expX, WithMetric.toWithMetric_ofWithMetric]
  rw [h, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg v)]

/-- Below the injectivity radius, `exp_x⁻¹ z` is a vector of norm `d_g(x, z)` with
exponential `z`. -/
theorem expX_logMap {x z : X} (hz : ENNReal.ofReal (gdist g x z) < injRadiusAt g x) :
    expX g x (logMap g x z) = z ∧ ‖logMap g x z‖ = gdist g x z := by
  rw [ofReal_gdist] at hz
  obtain ⟨v, ⟨hv, hvz⟩, -⟩ :=
    existsUnique_riemannianExp_eq_of_riemannianEDist_lt_injectivityRadiusAt hz
  have hmem : pt g z ∈ riemannianExp (𝓡 2) (WithMetric g) (pt g x) ''
      {v : TangentSpace (𝓡 2) (pt g x) | ‖v‖ₑ < injRadiusAt g x} := ⟨v, hv, hvz⟩
  have h1 : riemannianExp (𝓡 2) (WithMetric g) (pt g x) (logMap g x z) = pt g z :=
    riemannianExp_riemannianLog hmem
  have h2 : ‖logMap g x z‖ₑ < injRadiusAt g x := riemannianLog_mem hmem
  refine ⟨congrArg WithMetric.ofWithMetric h1, ?_⟩
  have h3 := riemannianEDist_riemannianExp_eq_enorm_of_enorm_lt_injectivityRadiusAt
    (I := 𝓡 2) (M := WithMetric g) (p := pt g x) h2
  rw [h1] at h3
  simp only [gdist, h3, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- The shells `{z | d_g(x, z) ∈ S}` for preconnected sets `S` of radii between `0` and the
injectivity radius are preconnected. -/
theorem isPreconnected_setOf_gdist_mem {r : ℝ} (hr : ∀ x, ENNReal.ofReal r ≤ injRadiusAt g x)
    (x : X) {S : Set ℝ} (hS : IsPreconnected S) (hS0 : S ⊆ Ioi 0) (hSr : S ⊆ Iio r) :
    IsPreconnected {z | gdist g x z ∈ S} := by
  have hpre := isPreconnected_setOf_norm_mem (V := TangentSpace (𝓡 2) (pt g x))
    (finrank_tangentSpace g x).ge hS hS0
  have heq : {z | gdist g x z ∈ S} = expX g x '' {v | ‖v‖ ∈ S} := by
    ext z
    constructor
    · intro hz
      have hlt : ENNReal.ofReal (gdist g x z) < injRadiusAt g x :=
        ((ENNReal.ofReal_lt_ofReal_iff ((hS0 hz).trans (hSr hz))).2 (hSr hz)).trans_le (hr x)
      obtain ⟨h1, h2⟩ := expX_logMap g hlt
      exact ⟨logMap g x z, by simpa [h2] using hz, h1⟩
    · rintro ⟨v, hv, rfl⟩
      have hlt : ENNReal.ofReal ‖v‖ < injRadiusAt g x :=
        ((ENNReal.ofReal_lt_ofReal_iff ((hS0 hv).trans (hSr hv))).2 (hSr hv)).trans_le (hr x)
      simpa [mem_ofPred_eq, gdist_expX g hlt] using hv
  rw [heq]
  exact hpre.image _ (continuous_expX g x).continuousOn

/-- **Uniform distortion of the exponential map.** For every `c > 1` there is `r > 0` such that at
every point `x` the exponential map changes the distances of the vectors of norm less than `r` by
at most the factor `c` in either direction. At each point this is
`TauCeti.Manifold.exists_isNormalDomain_ball_dist_riemannianExp_bounds`. The radius is uniform in
`x` since the metric in normal coordinates depends continuously on the base point and `X` is
compact (`exists_pos_edist_riemannianExp_bounds`). -/
theorem exists_dist_expX_bounds {c : ℝ} (hc : 1 < c) :
    ∃ r > 0, ∀ x : X, ∀ B C : TangentSpace (𝓡 2) (pt g x), ‖B‖ < r → ‖C‖ < r →
      ‖B - C‖ ≤ c * gdist g (expX g x B) (expX g x C) ∧
        gdist g (expX g x B) (expX g x C) ≤ c * ‖B - C‖ := by
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  have hc0 : 0 ≤ c := zero_le_one.trans hc.le
  obtain ⟨r, hr, h⟩ := exists_pos_edist_riemannianExp_bounds (I := 𝓡 2) (M := WithMetric g)
    (c := Real.toNNReal c) (by rw [← Real.toNNReal_one]; exact Real.toNNReal_lt_toNNReal_iff_of_nonneg zero_le_one |>.2 hc)
  refine ⟨r, hr, fun x B C hB hC ↦ ?_⟩
  obtain ⟨h1, h2⟩ := (h (pt g x)).2 B (mem_ball_zero_iff.2 hB) C (mem_ball_zero_iff.2 hC)
  set d := edist (riemannianExp (𝓡 2) (WithMetric g) (pt g x) B)
    (riemannianExp (𝓡 2) (WithMetric g) (pt g x) C)
  have hfin : d ≠ ⊤ := riemannianEDist_ne_top (𝓡 2) _ _
  have hg : gdist g (expX g x B) (expX g x C) = d.toReal := by
    simp only [gdist, expX, WithMetric.toWithMetric_ofWithMetric]
    rfl
  have hBC : edist B C = ENNReal.ofReal ‖B - C‖ := by rw [edist_dist, dist_eq_norm]
  have hcc : ((Real.toNNReal c : ℝ≥0) : ℝ≥0∞).toReal = c := by
    rw [ENNReal.coe_toReal, Real.coe_toNNReal _ hc0]
  constructor
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) h1
    rwa [hBC, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), hcc, ← hg] at this
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (by rw [hBC]; exact ENNReal.ofReal_ne_top)) h2
    rwa [hBC, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), hcc, ← hg] at this

/-- **Small balls are convex normal neighborhoods**, uniformly: there is `r > 0` such that every
ball of radius at most `r` is a convex normal neighborhood. -/
theorem exists_isConvexNormal_ball :
    ∃ r > 0, ∀ x : X, ∀ t ∈ Ioc 0 r, IsConvexNormal g {y | gdist g x y < t} := by
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  obtain ⟨-, -, rc, hrc, -, -, hconv⟩ :=
    (isCompact_univ (X := WithMetric g)).exists_pos_isNormalDomain_and_isStronglyGeodesicallyConvex_eball
      (I := 𝓡 2)
  obtain ⟨R, hR, hRinj⟩ := exists_injRadius_lower g
  refine ⟨min rc (R / 2), lt_min hrc (half_pos hR), fun x t ht ↦ ?_⟩
  have ht0 := ht.1
  have htR : 2 * t ≤ R := by linarith [ht.2.trans (min_le_right _ _)]
  have hW := (hconv (pt g x) (mem_univ _) t ⟨ht0, ht.2.trans (min_le_left _ _)⟩).1
  have hmem : ∀ y, gdist g x y < t ↔ pt g y ∈ Metric.eball (pt g x) (ENNReal.ofReal t) := by
    intro y
    rw [Metric.mem_eball, edist_comm]
    change gdist g x y < t ↔ riemannianEDist (𝓡 2) (pt g x) (pt g y) < ENNReal.ofReal t
    rw [← ofReal_gdist, ENNReal.ofReal_lt_ofReal_iff ht0]
  have hpq : ∀ p q, gdist g x p < t → gdist g x q < t → gdist g p q < R := by
    intro p q hp hq
    have := gdist_triangle g p x q
    rw [gdist_comm g p x] at this
    linarith
  have hinj : ∀ p q, gdist g x p < t → gdist g x q < t →
      riemannianEDist (𝓡 2) (pt g p) (pt g q) < injRadiusAt g p := by
    intro p q hp hq
    rw [← ofReal_gdist]
    exact ((ENNReal.ofReal_lt_ofReal_iff hR).2 (hpq p q hp hq)).trans_le (hRinj p)
  refine ⟨isOpen_ball g x t, fun p hp q hq ↦ hinj p q hp hq, fun p hp q hq τ hτ ↦ ?_⟩
  obtain ⟨γ, -, -, -, -, hγW, huniq⟩ := isStronglyGeodesicallyConvex_def.1 hW ((hmem p).1 hp)
    ((hmem q).1 hq)
  obtain ⟨v, hvn, hvq, hgeo, hlen, -⟩ :=
    exists_isGeodesicCurveOn_Icc_and_unique_of_riemannianEDist_lt_injectivityRadiusAt
      (hinj p q hp hq)
  -- The radial geodesic is the minimizing geodesic of `W`.
  have heq := huniq hgeo (by simp [riemannianExp_zero]) (by simpa using hvq) hlen.le
  -- The vector `v` is `exp_p⁻¹ q`.
  have hlog : logMap g p q = v := by
    have hlt : ENNReal.ofReal (gdist g p q) < injRadiusAt g p := by
      rw [ofReal_gdist]; exact hinj p q hp hq
    obtain ⟨h1, h2⟩ := expX_logMap g hlt
    obtain ⟨w, -, hw⟩ :=
      existsUnique_riemannianExp_eq_of_riemannianEDist_lt_injectivityRadiusAt (hinj p q hp hq)
    have hl : ‖logMap g p q‖ₑ < injRadiusAt g p := by
      rw [← ofReal_norm, h2]; exact hlt
    rw [hw (logMap g p q) ⟨hl, congrArg (WithMetric.toWithMetric g) h1⟩,
      hw v ⟨by rw [hvn]; exact hinj p q hp hq, hvq⟩]
  rw [hlog]
  have := hγW hτ
  rw [← heq hτ] at this
  exact (hmem _).2 this


end

end HearSurface
