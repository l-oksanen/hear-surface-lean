module

public import Solution.HearSurface.Spectral.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.Relative
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
public import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Continuity of the eigenvalues in the metric

Each eigenvalue `λ_i(g)` of the Laplacian is a continuous function of the metric `g` for the `C^∞`
topology (`continuous_eigenvalue`).

If two metrics satisfy `g' ≤ c² g` and `g ≤ c² g'` pointwise, then on a surface the Dirichlet
energy of a smooth function changes at most by the factor `c⁴` and the square of its `L²` norm at
most by the factor `c²`. The min–max principle then gives `λ_i(g') ≤ c⁶ λ_i(g)`
(`eigenvalue_le_of_inner_le`). A metric close to `g` in the `C^∞` topology satisfies both bounds
for a constant `c` close to `1` (`eventually_inner_le`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

-- Normed instances of the operator spaces of the chart metrics, for instance search.
local instance : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### Pointwise comparison of gradients -/

/-- If `g ≤ c² g'` at `x`, then the `g'`-length of the `g'`-gradient of a function at `x` is at
most `c` times the `g`-length of its `g`-gradient. -/
theorem norm_sq_mgradient_le {g g' : Metric X} {x : X} {c : ℝ}
    (h : ∀ v : TangentSpace (𝓡 2) x, g.inner x v v ≤ c ^ 2 * g'.inner x v v) (φ : X → ℝ) :
    (letI : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g'.toRiemannianMetric⟩;
      ‖mgradient (𝓡 2) φ x‖ ^ 2) ≤
      c ^ 2 * (letI : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) :=
        ⟨g.toRiemannianMetric⟩; ‖mgradient (𝓡 2) φ x‖ ^ 2) := by
  set a := (letI : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩;
    mgradient (𝓡 2) φ x)
  set b := (letI : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g'.toRiemannianMetric⟩;
    mgradient (𝓡 2) φ x)
  have ha : ∀ v, g.inner x a v = mvfderiv (𝓡 2) φ x v := fun v ↦ by
    let : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
    exact inner_mgradient v
  have hb : ∀ v, g'.inner x b v = mvfderiv (𝓡 2) φ x v := fun v ↦ by
    let : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g'.toRiemannianMetric⟩
    exact inner_mgradient v
  have na : (letI : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩;
      ‖mgradient (𝓡 2) φ x‖ ^ 2) = g.inner x a a := by
    let : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
    rw [← real_inner_self_eq_norm_sq]
    rfl
  have nb : (letI : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g'.toRiemannianMetric⟩;
      ‖mgradient (𝓡 2) φ x‖ ^ 2) = g'.inner x b b := by
    let : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g'.toRiemannianMetric⟩
    rw [← real_inner_self_eq_norm_sq]
    rfl
  have cs : g.inner x a b * g.inner x a b ≤ g.inner x a a * g.inner x b b := by
    let : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
    exact real_inner_mul_inner_self_le a b
  rw [na, nb]
  have hab : g'.inner x b b = g.inner x a b := by rw [hb, ha]
  have hA : 0 ≤ g.inner x a a := by
    rw [← na]
    positivity
  have hB : 0 ≤ g'.inner x b b := by
    rw [← nb]
    positivity
  rw [hab] at hB ⊢
  have hbb := h b
  rw [hab] at hbb
  rcases hB.lt_or_eq with hB | hB
  · nlinarith [mul_le_mul_of_nonneg_left hbb hA]
  · rw [← hB]
    positivity

/-! ### Comparison of the energy and the mass of a function -/

/-- If `g ≤ c² g'` pointwise, then `∫ φ² dV_g ≤ c² ∫ φ² dV_{g'}`. -/
theorem integral_sq_le_of_inner_le {g g' : Metric X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x (v : TangentSpace (𝓡 2) x), g.inner x v v ≤ c ^ 2 * g'.inner x v v) {φ : X → ℝ}
    (hφ : Continuous φ) :
    ∫ x : WithMetric g, φ x.ofWithMetric ^ 2 ∂vol g ≤
      c ^ 2 * ∫ x : WithMetric g', φ x.ofWithMetric ^ 2 ∂vol g' := by
  rw [g.integral_riemannianVolume_eq_integral_relativeVolumeDensity_smul g' (fun x ↦ φ x ^ 2),
    ← integral_const_mul]
  have hJ : Continuous (g.relativeVolumeDensity g') := g.continuous_relativeVolumeDensity g'
  have hφ' : Continuous fun x : WithMetric g ↦ φ x.ofWithMetric :=
    hφ.comp WithMetric.continuous_ofWithMetric
  refine integral_mono (hφ'.pow 2).integrable_of_compactSpace
    (continuous_const.mul ((hJ.comp WithMetric.continuous_ofWithMetric).smul
      (hφ'.pow 2))).integrable_of_compactSpace fun x ↦ ?_
  have hle := g'.relativeVolumeDensity_le_pow_of_inner_le g hc (h x.ofWithMetric)
  rw [finrank_euclideanSpace_fin, ← g.inv_relativeVolumeDensity g'] at hle
  have hpos := g.relativeVolumeDensity_pos g' x.ofWithMetric
  have h1 : 1 ≤ c ^ 2 * g.relativeVolumeDensity g' x.ofWithMetric := by
    rw [inv_le_iff_one_le_mul₀ hpos] at hle
    linarith
  simp only [smul_eq_mul]
  nlinarith [sq_nonneg (φ x.ofWithMetric)]

/-- If `g' ≤ c² g` and `g ≤ c² g'` pointwise, then the Dirichlet energy of a smooth function for
`g'` is at most `c⁴` times its Dirichlet energy for `g`. -/
theorem integral_norm_sq_mgradient_le_of_inner_le {g g' : Metric X} {c : ℝ} (hc : 0 ≤ c)
    (h₁ : ∀ x (v : TangentSpace (𝓡 2) x), g'.inner x v v ≤ c ^ 2 * g.inner x v v)
    (h₂ : ∀ x (v : TangentSpace (𝓡 2) x), g.inner x v v ≤ c ^ 2 * g'.inner x v v) {φ : X → ℝ}
    (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ) :
    ∫ x : WithMetric g', ‖mgradient (𝓡 2) (φ ∘ WithMetric.ofWithMetric) x‖ ^ 2 ∂vol g' ≤
      c ^ 4 * ∫ x : WithMetric g, ‖mgradient (𝓡 2) (φ ∘ WithMetric.ofWithMetric) x‖ ^ 2 ∂vol g := by
  have hφd : MDifferentiable (𝓡 2) 𝓘(ℝ) φ := hφ.mdifferentiable (by simp)
  have e' := g.scalarSchrodingerForm_eq_integral_relativeVolumeDensity g' 0 hφd
  simp only [ContMDiffRiemannianMetric.scalarSchrodingerForm_def, Pi.zero_apply, zero_mul,
    add_zero] at e'
  rw [e', ← integral_const_mul]
  have hiso : (letI : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) :=
      ⟨g.toRiemannianMetric⟩; IsLocalRiemannianIsometry (𝓡 2) (𝓡 2)
      (WithMetric.ofWithMetric : WithMetric g → X)) := by
    let : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
    simpa only [WithMetric.coe_riemannianIsometry] using
      (WithMetric.riemannianIsometry g).isLocalRiemannianIsometry
  have hgrad (x : WithMetric g) : ‖mgradient (𝓡 2) (φ ∘ WithMetric.ofWithMetric) x‖ ^ 2 =
      (letI : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩;
        ‖mgradient (𝓡 2) φ x.ofWithMetric‖ ^ 2) := by
    let : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
    rw [hiso.norm_mgradient_comp (hφd _)]
  have hφ1 : ContMDiff (𝓡 2) 𝓘(ℝ) 1 (φ ∘ (WithMetric.ofWithMetric : WithMetric g → X)) :=
    (hφ.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp)
  refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦
    mul_nonneg (g.relativeVolumeDensity_nonneg g' _) (by positivity))
    (continuous_const.mul (continuous_norm_sq_mgradient hφ1)).integrable_of_compactSpace
    (Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [hgrad]
  have hJ := g.relativeVolumeDensity_le_pow_of_inner_le g' hc (h₁ x.ofWithMetric)
  rw [finrank_euclideanSpace_fin] at hJ
  have hG := norm_sq_mgradient_le (h₂ x.ofWithMetric) φ
  have hJ0 := g.relativeVolumeDensity_nonneg g' x.ofWithMetric
  calc _ ≤ c ^ 2 * (c ^ 2 * (letI : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) :=
          ⟨g.toRiemannianMetric⟩; ‖mgradient (𝓡 2) φ x.ofWithMetric‖ ^ 2)) :=
        mul_le_mul hJ hG (by positivity) (by positivity)
    _ = _ := by ring

/-- **Comparison of eigenvalues.** If `g' ≤ c² g` and `g ≤ c² g'` pointwise, then
`λ_i(g') ≤ c⁶ λ_i(g)`. -/
theorem eigenvalue_le_of_inner_le {g g' : Metric X} {c : ℝ} (hc : 1 ≤ c)
    (h₁ : ∀ x (v : TangentSpace (𝓡 2) x), g'.inner x v v ≤ c ^ 2 * g.inner x v v)
    (h₂ : ∀ x (v : TangentSpace (𝓡 2) x), g.inner x v v ≤ c ^ 2 * g'.inner x v v) (i : ℕ) :
    eigenvalue g' i ≤ c ^ 6 * eigenvalue g i := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  set E := eigenbasis g
  -- Transport of smooth functions from `WithMetric g` to `WithMetric g'`.
  let T : C^∞⟮𝓡 2, WithMetric g; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓡 2, WithMetric g'; ℝ⟯ :=
    { toFun := fun u ↦ u.comp (WithMetric.diffeomorphWithMetric g' g ∞).toContMDiffMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hT (u : C^∞⟮𝓡 2, WithMetric g; ℝ⟯) (x : WithMetric g') :
      T u x = u (WithMetric.toWithMetric g x.ofWithMetric) := by
    change u (WithMetric.diffeomorphWithMetric g' g ∞ x) = _
    simp
  let J : SobolevH1 (𝓡 2) (WithMetric g) →ₗ[ℝ] L2 g :=
    (SobolevH1.toLp : SobolevH1 (𝓡 2) (WithMetric g) →L[ℝ] L2 g).toLinearMap
  let J' : SobolevH1 (𝓡 2) (WithMetric g') →ₗ[ℝ] L2 g' :=
    (SobolevH1.toLp : SobolevH1 (𝓡 2) (WithMetric g') →L[ℝ] L2 g').toLinearMap
  let L := J' ∘ₗ SobolevH1.ofSmooth ∘ₗ T
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun u hu ↦ ?_
    have h1 : SobolevH1.ofSmooth (T u) = 0 :=
      SobolevH1.toLp_injective (hu.trans (map_zero _).symm)
    rw [SobolevH1.ofSmooth_eq_zero_iff] at h1
    ext x
    simpa [hT] using congrArg (fun w ↦ w (WithMetric.toWithMetric g' x.ofWithMetric)) h1
  have hli : LinearIndependent ℝ E.eigenfn := by
    refine LinearIndependent.of_comp (J ∘ₗ SobolevH1.ofSmooth) ?_
    have : (J ∘ₗ SobolevH1.ofSmooth) ∘ E.eigenfn = E.basis := funext E.toLp_fn
    rw [this]
    exact E.basis.orthonormal.linearIndependent
  let S := Submodule.span ℝ (Set.range fun j : Fin (i + 1) ↦ E.eigenfn j)
  refine ((eigenbasis g').isLeast_minMax i).2 ⟨S.map (SobolevH1.ofSmooth ∘ₗ T), ?_, ?_⟩
  · -- The transported eigenfunctions span a subspace of dimension `i + 1` in `L²(g')`.
    have hmap : (S.map (SobolevH1.ofSmooth ∘ₗ T)).map J' =
        Submodule.span ℝ (Set.range (L ∘ fun j : Fin (i + 1) ↦ E.eigenfn j)) := by
      rw [← Submodule.map_comp, Submodule.map_span, ← Set.range_comp]
    have hli' : LinearIndependent ℝ (L ∘ fun j : Fin (i + 1) ↦ E.eigenfn j) :=
      (hli.comp _ Fin.val_injective).map' L (LinearMap.ker_eq_bot.2 hL)
    rw [hmap, finrank_span_eq_card hli', Fintype.card_fin]
  · rintro v hv
    obtain ⟨ψ, hψ, rfl⟩ := Submodule.mem_map.1 hv
    let φ : X → ℝ := fun x ↦ ψ (WithMetric.toWithMetric g x)
    have hφ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ := ψ.contMDiff.comp WithMetric.contMDiff_toWithMetric
    have hψφ : ⇑ψ = φ ∘ WithMetric.ofWithMetric := funext fun x ↦ by simp [φ]
    have hTψφ : ⇑(T ψ) = φ ∘ WithMetric.ofWithMetric := funext fun x ↦ by simp [φ, hT]
    -- The energy and the mass of `φ` for `g'`.
    have hD' : SobolevH1.dirichletForm (SobolevH1.ofSmooth (T ψ)) (SobolevH1.ofSmooth (T ψ)) =
        ∫ x : WithMetric g', ‖mgradient (𝓡 2) (φ ∘ WithMetric.ofWithMetric) x‖ ^ 2 ∂vol g' := by
      rw [SobolevH1.dirichletForm_ofSmooth, ← hTψφ]
      simp only [real_inner_self_eq_norm_sq]
    have hM' : ‖SobolevH1.toLp (SobolevH1.ofSmooth (T ψ))‖ ^ 2 =
        ∫ x : WithMetric g', φ x.ofWithMetric ^ 2 ∂vol g' := by
      rw [← real_inner_self_eq_norm_sq, SobolevH1.inner_toLp_ofSmooth, hTψφ]
      simp only [Function.comp_apply, sq]
    -- The energy and the mass of `φ` for `g`.
    have hD : SobolevH1.dirichletForm (SobolevH1.ofSmooth ψ) (SobolevH1.ofSmooth ψ) =
        ∫ x : WithMetric g, ‖mgradient (𝓡 2) (φ ∘ WithMetric.ofWithMetric) x‖ ^ 2 ∂vol g := by
      rw [SobolevH1.dirichletForm_ofSmooth, ← hψφ]
      simp only [real_inner_self_eq_norm_sq]
    have hM : ‖SobolevH1.toLp (SobolevH1.ofSmooth ψ)‖ ^ 2 =
        ∫ x : WithMetric g, φ x.ofWithMetric ^ 2 ∂vol g := by
      rw [← real_inner_self_eq_norm_sq, SobolevH1.inner_toLp_ofSmooth, hψφ]
      simp only [Function.comp_apply, sq]
    -- The upper half of the min–max principle for `g`.
    have hmem : SobolevH1.ofSmooth ψ ∈ Submodule.span ℝ
        (Set.range fun j : Fin (i + 1) ↦ SobolevH1.ofSmooth (E.eigenfn j)) := by
      have := Submodule.mem_map_of_mem (f := SobolevH1.ofSmooth) hψ
      rwa [Submodule.map_span, ← Set.range_comp] at this
    have hupper := TauCeti.re_apply_self_le_mul_norm_sq_of_mem_span
      (B := SobolevH1.dirichletForm.toLinearMap₁₂) (J := J)
      (u := fun j ↦ SobolevH1.ofSmooth (E.eigenfn j)) (kappa := E.eigenvalue)
      (fun _ hj ↦ E.monotone_eigenvalue hj)
      (by simpa only [J, ContinuousLinearMap.coe_coe, E.toLp_fn] using E.basis.orthonormal)
      (fun j v ↦ SobolevH1.mem_weakEigenspace_iff.1
        (SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (E.laplace_fn j)) v)
      hmem
    simp only [RCLike.re_to_real, J, ContinuousLinearMap.coe_coe] at hupper
    change SobolevH1.dirichletForm (SobolevH1.ofSmooth ψ) (SobolevH1.ofSmooth ψ) ≤ _ at hupper
    rw [hD, hM] at hupper
    have hlam : 0 ≤ E.eigenvalue i := E.eigenvalue_nonneg i
    have hE := integral_norm_sq_mgradient_le_of_inner_le hc0 h₁ h₂ hφ
    have hm := integral_sq_le_of_inner_le hc0 h₂ hφ.continuous
    change SobolevH1.dirichletForm (SobolevH1.ofSmooth (T ψ)) (SobolevH1.ofSmooth (T ψ)) ≤
      c ^ 6 * eigenvalue g i * ‖SobolevH1.toLp (SobolevH1.ofSmooth (T ψ))‖ ^ 2
    rw [hD', hM', ← eigenbasis_eigenvalue]
    calc _ ≤ c ^ 4 * (E.eigenvalue i * ∫ x : WithMetric g, φ x.ofWithMetric ^ 2 ∂vol g) :=
          hE.trans (mul_le_mul_of_nonneg_left hupper (by positivity))
      _ ≤ c ^ 4 * (E.eigenvalue i * (c ^ 2 * ∫ x : WithMetric g', φ x.ofWithMetric ^ 2 ∂vol g')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hlam) (by positivity)
      _ = _ := by ring

/-- Two bilinear forms close to a positive definite form `B₀` are comparable on the unit
sphere, with a constant `c > 1`. -/
theorem eventually_forall_sphere_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {B₀ : E →L[ℝ] E →L[ℝ] ℝ} (hB₀ : ∀ w, w ≠ 0 → 0 < B₀ w w) {c : ℝ}
    (hc : 1 < c) :
    ∀ᶠ B : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) in 𝓝 (B₀, B₀),
      ∀ w ∈ Metric.sphere (0 : E) 1, B.1 w w < c ^ 2 * B.2 w w ∧ B.2 w w < c ^ 2 * B.1 w w := by
  refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun w hw ↦ ?_
  have hw0 : w ≠ 0 := ne_zero_of_mem_unit_sphere ⟨w, hw⟩
  have hc2 : 1 < c ^ 2 := one_lt_pow₀ hc two_ne_zero
  have hpos := hB₀ w hw0
  have h₁ : ContinuousAt (fun p : ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) × E ↦
      p.1.1 p.2 p.2 - c ^ 2 * p.1.2 p.2 p.2) ((B₀, B₀), w) :=
    Continuous.continuousAt (by fun_prop)
  have h₂ : ContinuousAt (fun p : ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) × E ↦
      p.1.2 p.2 p.2 - c ^ 2 * p.1.1 p.2 p.2) ((B₀, B₀), w) :=
    Continuous.continuousAt (by fun_prop)
  have hneg : B₀ w w - c ^ 2 * B₀ w w < 0 := by nlinarith
  filter_upwards [h₁.eventually (gt_mem_nhds hneg), h₂.eventually (gt_mem_nhds hneg)]
    with p hp₁ hp₂
  exact ⟨by linarith, by linarith⟩

/-- Near a metric `g` and a point `x₀`, every metric `g'` is comparable to `g` at every point
`y`, with a constant `c > 1`. -/
theorem eventually_inner_le_nhds (g : Metric X) (x₀ : X) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ q : Metric X × X in 𝓝 (g, x₀), ∀ v : TangentSpace (𝓡 2) q.2,
      q.1.inner q.2 v v ≤ c ^ 2 * g.inner q.2 v v ∧
        g.inner q.2 v v ≤ c ^ 2 * q.1.inner q.2 v v := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) x₀
  let B : Metric X → EuclideanSpace ℝ (Fin 2) → _ := fun g' z ↦
    g'.toNondegenerateMetric.chartMetric x₀ z
  -- The chart metric at `x₀` depends continuously on the metric and the point.
  have hcont : ContinuousAt (fun q : Metric X × X ↦ B q.1 (extChartAt (𝓡 2) x₀ q.2)) (g, x₀) := by
    have h := ContMDiffRiemannianMetric.continuousAt_iteratedFDeriv_chartMetric (I := 𝓡 2)
      (M := X) ⊤ x₀ (m := 0) bot_le g (mem_extChartAt_target x₀)
    have heval : Continuous (fun L : ContinuousMultilinearMap ℝ
        (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ↦ L 0) :=
      continuous_eval_const (0 : Fin 0 → EuclideanSpace ℝ (Fin 2))
    have hchart := heval.continuousAt.comp' h
    simp only [iteratedFDeriv_zero_apply] at hchart
    exact ContinuousAt.comp (x := (g, x₀)) (f := fun q : Metric X × X ↦
      (q.1, extChartAt (𝓡 2) x₀ q.2)) hchart
      (continuous_fst.continuousAt.prodMk
        ((continuousAt_extChartAt (I := 𝓡 2) x₀).comp continuous_snd.continuousAt))
  have hcont₀ : ContinuousAt (fun q : Metric X × X ↦ B g (extChartAt (𝓡 2) x₀ q.2)) (g, x₀) :=
    ContinuousAt.comp (g := fun q : Metric X × X ↦ B q.1 (extChartAt (𝓡 2) x₀ q.2))
      (f := fun q : Metric X × X ↦ (g, q.2)) hcont
      (continuousAt_const.prodMk continuous_snd.continuousAt)
  -- In the chart at `x₀`, a metric at `y` is its chart metric on the coordinates of vectors.
  have hrepr (g' : Metric X) {y : X} (hy : y ∈ (extChartAt (𝓡 2) x₀).source)
      (v : TangentSpace (𝓡 2) y) :
      g'.inner y v v = B g' (extChartAt (𝓡 2) x₀ y) (e ⟨y, v⟩).2 (e ⟨y, v⟩).2 := by
    have hb : y ∈ e.baseSet := by simpa [e] using hy
    simp only [B]
    rw [g'.toNondegenerateMetric.chartMetric_extChartAt_apply hy,
      ContMDiffRiemannianMetric.toNondegenerateMetric_apply, e.symm_apply_apply_mk hb]
  -- The chart metric of `g` at `x₀` is positive definite.
  have hpos : ∀ w, w ≠ 0 → 0 < B g (extChartAt (𝓡 2) x₀ x₀) w w := fun w hw ↦ by
    have hb : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x₀
    have h := hrepr g (mem_extChartAt_source x₀) (e.symm x₀ w)
    rw [e.apply_mk_symm hb] at h
    rw [← h]
    refine g.pos _ _ fun h0 ↦ hw ?_
    have := e.apply_mk_symm hb w
    rw [h0] at this
    have h00 : (e ⟨x₀, (0 : TangentSpace (𝓡 2) x₀)⟩).2 = 0 := by
      have h0 := (e.linearMapAt ℝ x₀).map_zero
      rw [e.coe_linearMapAt_of_mem hb] at h0
      exact h0
    rw [← h00, this]
  have hlim := (hcont.prodMk hcont₀).tendsto.eventually (eventually_forall_sphere_lt hpos hc)
  filter_upwards [hlim, continuous_snd.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡 2) x₀)] with q hq hsrc v
  rw [hrepr q.1 hsrc, hrepr g hsrc]
  set w := (e ⟨q.2, v⟩).2
  by_cases hw : w = 0
  · simp [hw]
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    obtain ⟨h1, h2⟩ := hq (‖w‖⁻¹ • w) (by simp [norm_smul, hn.ne'])
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h1 h2
    have hk : 0 < ‖w‖⁻¹ * ‖w‖⁻¹ := by positivity
    constructor
    · refine (lt_of_mul_lt_mul_left (a := ‖w‖⁻¹ * ‖w‖⁻¹) ?_ hk.le).le
      linarith
    · refine (lt_of_mul_lt_mul_left (a := ‖w‖⁻¹ * ‖w‖⁻¹) ?_ hk.le).le
      linarith

/-- A metric close to `g` in the `C^∞` topology is pointwise comparable to `g` with a constant
close to `1`. -/
theorem eventually_inner_le (g : Metric X) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ g' in 𝓝 g, ∀ x (v : TangentSpace (𝓡 2) x),
      g'.inner x v v ≤ c ^ 2 * g.inner x v v ∧ g.inner x v v ≤ c ^ 2 * g'.inner x v v := by
  have h := (isCompact_univ (X := X)).eventually_forall_of_forall_eventually (x₀ := g)
    (P := fun (g' : Metric X) (x : X) ↦ ∀ v : TangentSpace (𝓡 2) x,
      g'.inner x v v ≤ c ^ 2 * g.inner x v v ∧ g.inner x v v ≤ c ^ 2 * g'.inner x v v)
    fun x₀ _ ↦ eventually_inner_le_nhds g x₀ hc
  filter_upwards [h] with g' hg' x v
  exact hg' x (mem_univ x) v

/-- **Each eigenvalue is continuous in the metric**, for the `C^∞` topology. -/
theorem continuous_eigenvalue (i : ℕ) : Continuous fun g : Metric X ↦ eigenvalue g i := by
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  have key (c : ℝ) (hc : 1 < c) : ∀ᶠ g' in 𝓝 g,
      eigenvalue g' i ≤ c ^ 6 * eigenvalue g i ∧ eigenvalue g i ≤ c ^ 6 * eigenvalue g' i := by
    filter_upwards [eventually_inner_le g hc] with g' h
    exact ⟨eigenvalue_le_of_inner_le hc.le (fun x v ↦ (h x v).1) (fun x v ↦ (h x v).2) i,
      eigenvalue_le_of_inner_le hc.le (fun x v ↦ (h x v).2) (fun x v ↦ (h x v).1) i⟩
  have hpow : Tendsto (fun c : ℝ ↦ c ^ 6) (𝓝[>] 1) (𝓝 1) := by
    simpa using ((continuous_pow 6).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact Eventually.of_forall fun g' ↦ ha0.trans_le (eigenvalue_nonneg g' i)
    · have hev : ∀ᶠ c in 𝓝[>] (1 : ℝ), a * c ^ 6 < eigenvalue g i :=
        (hpow.const_mul a).eventually (gt_mem_nhds (by simpa using ha))
      obtain ⟨c, hc, hc1⟩ := (hev.and self_mem_nhdsWithin).exists
      filter_upwards [key c hc1] with g' hg'
      have hc6 : 0 < c ^ 6 := by positivity
      by_contra hle
      push Not at hle
      nlinarith [hg'.2, mul_le_mul_of_nonneg_left hle hc6.le]
  · have hev : ∀ᶠ c in 𝓝[>] (1 : ℝ), c ^ 6 * eigenvalue g i < b :=
      (hpow.mul_const _).eventually (gt_mem_nhds (by simpa using hb))
    obtain ⟨c, hc, hc1⟩ := (hev.and self_mem_nhdsWithin).exists
    filter_upwards [key c hc1] with g' hg'
    linarith [hg'.1]

end HearSurface
