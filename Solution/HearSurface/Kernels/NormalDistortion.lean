module

public import Solution.HearSurface.Kernels.JacobiDensity
public import Solution.HearSurface.NormalChart

/-!
# Distances in normal coordinates

In normal coordinates about `x` the Riemannian distance of two points is the Euclidean distance of
their coordinates up to a relative error of second order in the distance to `x`
(`ScaleSeq.exists_abs_gdist_sub_le`), uniformly for metrics that converge in `C^∞`.

The proof uses the dimension two. By the Gauss lemma the differential of the exponential map at `v`
preserves the radial component of a vector. It multiplies the length of the angular component by
its Jacobian, which is `1 + O(‖v‖²)`. So the differential distorts every length by the factor
`1 + O(‖v‖²)`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal NNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### Linear algebra in dimension two -/

/-- Let `D : V → W` be linear with `dim V = 2`, and let `v ≠ 0` with `⟪D v, D w⟫ = ⟪v, w⟫` for all
`w`. If the Jacobian of `D` is in `[1 - ε, 1 + ε]`, then
`(1 - ε) ‖w‖ ≤ ‖D w‖ ≤ (1 + ε) ‖w‖` for all `w`. -/
theorem norm_bounds_of_radial {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (hV : Module.finrank ℝ V = 2)
    [FiniteDimensional ℝ V] (D : V →ₗ[ℝ] W) {v : V} (hv : v ≠ 0)
    (hD : ∀ w, ⟪D v, D w⟫_ℝ = ⟪v, w⟫_ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hdet : |D.normDet - 1| ≤ ε) (w : V) :
    (1 - ε) * ‖w‖ ≤ ‖D w‖ ∧ ‖D w‖ ≤ (1 + ε) * ‖w‖ := by
  obtain ⟨e, he, hve⟩ := exists_unit_orthogonal hV v
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨u, hu, hue, hDu⟩ : ∃ u : V, ‖u‖ = 1 ∧ ⟪u, e⟫_ℝ = 0 ∧
      ∀ w, ⟪D u, D w⟫_ℝ = ⟪u, w⟫_ℝ := by
    refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, hn.ne'], by simp [real_inner_smul_left, hve],
      fun w ↦ ?_⟩
    simp only [map_smul, real_inner_smul_left, hD]
  have heu : ⟪e, u⟫_ℝ = 0 := by rw [real_inner_comm, hue]
  have hon : Orthonormal ℝ ![u, e] := by
    simp [orthonormal_iff_ite, Fin.forall_fin_two, hue, heu, hu, he]
  let b₀ := basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent (by simp [hV])
  have hb₀ : ⇑b₀ = ![u, e] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let b : OrthonormalBasis (Fin 2) ℝ V := b₀.toOrthonormalBasis (by rw [hb₀]; exact hon)
  have hb : ⇑b = ![u, e] := by simp [b, hb₀]
  have hsq := D.normDet_sq_eq_det_gram b
  rw [Matrix.det_fin_two] at hsq
  simp only [Matrix.gram, Matrix.of_apply, hb, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.ofReal_real_eq_id, id_eq, hDu, hue, zero_mul, sub_zero,
    real_inner_self_eq_norm_sq, hu, one_pow, one_mul] at hsq
  have h1 := abs_le.1 hdet
  have hdet0 : 0 ≤ D.normDet := by linarith [h1.1]
  set δ := D.normDet
  obtain ⟨p, q, hpq⟩ : ∃ p q : ℝ, w = p • u + q • e := by
    have := b.sum_repr w
    rw [Fin.sum_univ_two, hb] at this
    exact ⟨_, _, this.symm⟩
  have hw : ‖w‖ ^ 2 = p ^ 2 + q ^ 2 := by
    rw [hpq, norm_add_sq_real, norm_smul, norm_smul, hu, he, real_inner_smul_left,
      real_inner_smul_right, hue]
    simp [sq_abs]
  have hDw : ‖D w‖ ^ 2 = p ^ 2 + q ^ 2 * δ ^ 2 := by
    have h2 : ‖D u‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hDu,
      real_inner_self_eq_norm_sq, hu, one_pow]
    rw [hpq, map_add, map_smul, map_smul, norm_add_sq_real, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, hDu, hue, mul_pow, mul_pow, h2, hsq]
    simp [sq_abs]
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, hw, hDw]
    have h3 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
    have h4 : (1 - ε) ^ 2 ≤ δ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg p),
      mul_le_mul_of_nonneg_left h4 (sq_nonneg q)]
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hw, hDw]
    have h3 : 1 ≤ (1 + ε) ^ 2 := by nlinarith
    have h4 : δ ^ 2 ≤ (1 + ε) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg p),
      mul_le_mul_of_nonneg_left h4 (sq_nonneg q)]

/-! ### Distances in a normal ball -/

section Normal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Distances in a normal ball.** Suppose that the differential of the exponential map at `p`
distorts lengths by at most the factor `c > 1` on the normal ball of radius `R`. Then the
exponential map distorts the distances of points of the ball of radius `R / 3` by at most the
factor `c`. A curve that leaves the ball of radius `R` is longer than the distance of the
coordinates of its end points. -/
theorem edist_bounds_of_norm_mfderiv_bounds {p : M} {R : ℝ}
    (hn : IsNormalDomain I M p (Metric.ball 0 R)) {c : ℝ≥0} (hc : 1 < c)
    (hb : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      (c : ℝ)⁻¹ * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ∧
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ (c : ℝ) * ‖w‖)
    {v w : TangentSpace I p} (hv : v ∈ Metric.ball 0 (R / 3)) (hw : w ∈ Metric.ball 0 (R / 3)) :
    edist v w ≤ c * riemannianEDist I (riemannianExp I M p v) (riemannianExp I M p w) ∧
      riemannianEDist I (riemannianExp I M p v) (riemannianExp I M p w) ≤ c * edist v w := by
  have hr : 0 < R / 3 := Metric.pos_of_mem_ball hv
  have hsub : Metric.ball (0 : TangentSpace I p) (R / 3) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have hcpos : (0 : ℝ) < c := by exact_mod_cast zero_lt_one.trans hc
  constructor
  · have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hc).ne'
    suffices key : edist v w / c ≤ riemannianEDist I (riemannianExp I M p v)
        (riemannianExp I M p w) by
      calc edist v w = c * (edist v w / c) :=
            (ENNReal.mul_div_cancel hc0 ENNReal.coe_ne_top).symm
        _ ≤ _ := by gcongr
    refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦
      ENNReal.div_le_of_le_mul' ?_
    by_cases hmaps : MapsTo γ (Icc 0 1) (riemannianExp I M p '' Metric.ball 0 R)
    · have h := enorm_sub_le_mul_pathELength (f := riemannianLog I M p (Metric.ball 0 R))
        zero_le_one (hγ.mdifferentiableOn one_ne_zero)
        ((hn.contMDiffOn_riemannianLog.of_le (by simp)).comp hγ hmaps)
        (fun t ht ↦ hn.mdifferentiableAt_riemannianLog (hmaps ht))
        (C := c) fun t ht ↦ by
          obtain ⟨v', hv', hq⟩ := hmaps ht
          have hlog : ∀ (q : M), riemannianExp I M p v' = q → ∀ w : TangentSpace I q,
              ‖mfderiv I 𝓘(ℝ, TangentSpace I p)
                (riemannianLog I M p (Metric.ball 0 R)) q w‖ ≤ c * ‖w‖ := by
            rintro q rfl w
            have hcomp : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v'
                (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 R))
                  (riemannianExp I M p v') w) = w :=
              DFunLike.congr_fun (hn.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv') w
            have hw := (hb v' hv' (mfderiv I 𝓘(ℝ, TangentSpace I p)
              (riemannianLog I M p (Metric.ball 0 R)) (riemannianExp I M p v') w)).1
            rw [hcomp] at hw
            exact (inv_mul_le_iff₀ hcpos).1 hw
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hlog _ hq _)
      rwa [hγ0, hγ1, hn.riemannianLog_riemannianExp (hsub hv),
        hn.riemannianLog_riemannianExp (hsub hw), ← eDist_eq_eNorm_sub, edist_comm] at h
    · refine le_trans ?_ (le_mul_of_one_le_left' (by exact_mod_cast hc.le))
      simp only [MapsTo, not_forall] at hmaps
      obtain ⟨t, ht, hγt⟩ := hmaps
      rw [hn.image_riemannianExp_ball subset_rfl, Metric.mem_eball', not_lt] at hγt
      have hp0 : edist p (γ 0) < ENNReal.ofReal (R / 3) := by
        rw [hγ0, hn.edist_riemannianExp_eq_of_mem_ball subset_rfl (hsub hv), ← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).2 (mem_ball_zero_iff.1 hv)
      have hvw : edist v w ≤ ENNReal.ofReal (2 * (R / 3)) := by
        rw [eDist_eq_eNorm_sub, ← ofReal_norm, two_mul]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le v w).trans
          (add_le_add (mem_ball_zero_iff.1 hv).le (mem_ball_zero_iff.1 hw).le))
      have hR3 : ENNReal.ofReal R = ENNReal.ofReal (R / 3) + ENNReal.ofReal (2 * (R / 3)) := by
        rw [← ENNReal.ofReal_add hr.le (by positivity)]
        ring_nf
      calc edist v w ≤ ENNReal.ofReal (2 * (R / 3)) := hvw
        _ ≤ edist (γ 0) (γ t) := by
          have htri := hγt.trans (edist_triangle p (γ 0) (γ t))
          rw [hR3] at htri
          exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 (htri.trans (by gcongr))
        _ ≤ pathELength I γ 0 t :=
          IsRiemannianManifold.edist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) ht.1
        _ ≤ pathELength I γ 0 1 := by
          rw [← pathELength_add ht.1 ht.2]
          exact le_self_add
  · have h := hn.lipschitzOnWith_riemannianExp_of_norm_mfderiv_le (fun v hv w ↦ (hb v hv w).2)
      (hsub hv) (hsub hw)
    rwa [IsRiemannianManifold.out (I := I) (riemannianExp I M p v)] at h

end Normal

/-! ### Uniform bounds along a sequence of metrics -/

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The Riemannian distance in normal coordinates**: there are `r > 0` and `C` with
`|d(Φ(a), Φ(b)) - |a - b|| ≤ C (|a| + |b|)² |a - b|` for `|a|, |b| < r`, uniformly in the center,
the frame and the metric along a sequence of metrics that converges in `C^∞`. -/
theorem ScaleSeq.exists_abs_gdist_sub_le (σ : ScaleSeq S) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (x : S) (E : Frame (σ.η n) x) (a b : E2),
      ‖a‖ < r → ‖b‖ < r →
      |gdist (σ.η n) (normalCoord (σ.η n) x E a) (normalCoord (σ.η n) x E b) - ‖a - b‖| ≤
        C * (‖a‖ + ‖b‖) ^ 2 * ‖a - b‖ := by
  obtain ⟨r₁, hr₁, h₁⟩ := σ.exists_injRadius_lower
  obtain ⟨r₂, hr₂, C₀, h₂⟩ := exists_abs_normDet_sub_one_le_of_tendsto σ.tendsto_η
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
  refine ⟨r, hr, 32 * κ, by positivity, ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  generalize σ.η n = g at hn₁ hn₂ ⊢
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

end HearSurface
