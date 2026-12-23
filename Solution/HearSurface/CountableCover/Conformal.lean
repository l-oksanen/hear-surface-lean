module

public import Solution.HearSurface.CountableCover.ConformalPlane
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

/-!
# Conformal maps between closed surfaces

* `contMDiff_of_conformal`: a map of class `C¹` between closed surfaces that is conformal for
  smooth metrics is smooth.
* `exists_diffeomorph_of_conformal`: a bijective conformal map of class `C¹` is a diffeomorphism,
  and the conformal factor is smooth.

These results give the smoothness of the diffeomorphism in the local slice of §10. In the paper the
smoothness comes from elliptic regularity for a quasilinear system.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti Topology Filter Set Function
open scoped Manifold ContDiff

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- `F` is **conformal** from `b` to `γ` with the factor `ρ`: `F^*γ = ρ b`. -/
def IsConformalMap (b : Metric X) (γ : Metric Y) (F : X → Y) (ρ : X → ℝ) : Prop :=
  ∀ x (v w : TangentSpace (𝓡 2) x),
    γ.inner (F x) (mfderiv (𝓡 2) (𝓡 2) F x v) (mfderiv (𝓡 2) (𝓡 2) F x w) = ρ x * b.inner x v w

/-- The differential of the chart at `x₀` at the point `x`. -/
def chartDeriv (x₀ x : X) : TangentSpace (𝓡 2) x →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡 2) x₀) x

theorem inner_eq_chartMetric_chartDeriv (g : Metric X) {x₀ x : X}
    (hx : x ∈ (extChartAt (𝓡 2) x₀).source) (v w : TangentSpace (𝓡 2) x) :
    g.inner x v w = g.toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ x)
      (chartDeriv x₀ x v) (chartDeriv x₀ x w) := by
  have h := g.toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt hx v w
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at h
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hx)] at h
  exact h

theorem chartDeriv_surjective {x₀ x : X} (hx : x ∈ (extChartAt (𝓡 2) x₀).source) :
    Surjective (chartDeriv x₀ x) := by
  have hb : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) x₀).baseSet := by
    simpa using hx
  intro u
  refine ⟨(trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) x₀).symmL ℝ x u, ?_⟩
  have h := Trivialization.continuousLinearMapAt_symmL (R := ℝ)
    (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) x₀) hb u
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hx)] at h
  exact h

theorem chartMetric_symm (g : Metric X) {x₀ : X} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (u w : EuclideanSpace ℝ (Fin 2)) :
    g.toNondegenerateMetric.chartMetric x₀ z u w = g.toNondegenerateMetric.chartMetric x₀ z w u := by
  have hx := (extChartAt (𝓡 2) x₀).map_target hz
  obtain ⟨v, rfl⟩ := chartDeriv_surjective hx u
  obtain ⟨v', rfl⟩ := chartDeriv_surjective hx w
  have h1 := inner_eq_chartMetric_chartDeriv g hx v v'
  have h2 := inner_eq_chartMetric_chartDeriv g hx v' v
  rw [(extChartAt (𝓡 2) x₀).right_inv hz] at h1 h2
  rw [← h1, ← h2, g.symm]

theorem chartMetric_pos (g : Metric X) {x₀ : X} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    0 < g.toNondegenerateMetric.chartMetric x₀ z u u := by
  have hx := (extChartAt (𝓡 2) x₀).map_target hz
  obtain ⟨v, rfl⟩ := chartDeriv_surjective hx u
  have h1 := inner_eq_chartMetric_chartDeriv g hx v v
  rw [(extChartAt (𝓡 2) x₀).right_inv hz] at h1
  rw [← h1]
  exact g.pos _ v fun h ↦ hu (by rw [h, map_zero])

/-- The differential of a map between surfaces in charts. -/
theorem fderiv_comp_chartDeriv {F : X → Y} (hF : ContMDiff (𝓡 2) (𝓡 2) 1 F) {x₀ x : X} {y₀ : Y}
    (hx : x ∈ (extChartAt (𝓡 2) x₀).source) (hy : F x ∈ (extChartAt (𝓡 2) y₀).source)
    (v : TangentSpace (𝓡 2) x) :
    fderiv ℝ (extChartAt (𝓡 2) y₀ ∘ F ∘ (extChartAt (𝓡 2) x₀).symm) (extChartAt (𝓡 2) x₀ x)
      (chartDeriv x₀ x v) = chartDeriv y₀ (F x) (mfderiv (𝓡 2) (𝓡 2) F x v) := by
  set φ := extChartAt (𝓡 2) x₀
  set ψ := extChartAt (𝓡 2) y₀
  have hφ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ x :=
    mdifferentiableAt_extChartAt (by simpa [φ] using hx)
  have hψ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (F x) :=
    mdifferentiableAt_extChartAt (by simpa [ψ] using hy)
  have hFd := (hF.mdifferentiable one_ne_zero) x
  have hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm (φ x) :=
    ((contMDiffOn_extChartAt_symm (n := 1) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (φ.map_source hx))).mdifferentiableAt one_ne_zero
  have hg : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ψ ∘ F ∘ φ.symm) (φ x) := by
    have h1 : φ.symm (φ x) = x := φ.left_inv hx
    refine MDifferentiableAt.comp (φ x) (by rw [comp_apply, h1]; exact hψ) ?_
    exact MDifferentiableAt.comp (φ x) (by rw [h1]; exact hFd) hs
  have h1 := (hg.hasMFDerivAt.comp x hφ.hasMFDerivAt)
  have h2 := (hψ.hasMFDerivAt.comp x hFd.hasMFDerivAt)
  have h3 : ((ψ ∘ F ∘ φ.symm) ∘ φ) =ᶠ[𝓝 x] ψ ∘ F := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with y hy
    simp only [comp_apply, φ.left_inv hy]
  have h4 := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq h3)
  rw [mfderiv_eq_fderiv] at h4
  exact DFunLike.congr_fun h4 v

/-- The linear isometry from `ℝ²` to `ℂ`. -/
def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- The metric of a chart, read on `ℂ`. -/
def planeMetric (g : Metric X) (x₀ : X) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (g.toNondegenerateMetric.chartMetric x₀ (planeEquiv.symm z)).bilinearComp
    (planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))

theorem planeMetric_apply (g : Metric X) (x₀ : X) (z v w : ℂ) :
    planeMetric g x₀ z v w = g.toNondegenerateMetric.chartMetric x₀ (planeEquiv.symm z)
      (planeEquiv.symm v) (planeEquiv.symm w) := rfl

theorem contDiffOn_planeMetric (g : Metric X) (x₀ : X) :
    ContDiffOn ℝ ∞ (planeMetric g x₀) (planeEquiv.symm ⁻¹' (extChartAt (𝓡 2) x₀).target) := by
  have h1 : ContDiffOn ℝ ∞ (fun z ↦ g.toNondegenerateMetric.chartMetric x₀ (planeEquiv.symm z))
      (planeEquiv.symm ⁻¹' (extChartAt (𝓡 2) x₀).target) :=
    (g.toNondegenerateMetric.contDiffOn_chartMetric x₀).comp
      planeEquiv.symm.contDiff.contDiffOn fun _ h ↦ h
  refine contDiffOn_clm_apply.2 fun v ↦ contDiffOn_clm_apply.2 fun w ↦ ?_
  simp only [planeMetric_apply]
  exact (h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- **Conformal maps are smooth.** A map of class `C¹` between closed surfaces that is conformal
for smooth metrics is smooth. -/
theorem contMDiff_of_conformal {b : Metric X} {γ : Metric Y} {F : X → Y} {ρ : X → ℝ}
    (hF : ContMDiff (𝓡 2) (𝓡 2) 1 F) (hρ : ∀ x, 0 < ρ x) (h : IsConformalMap b γ F ρ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ F := by
  intro x₀
  set φ := extChartAt (𝓡 2) x₀ with hφ
  set ψ := extChartAt (𝓡 2) (F x₀) with hψ
  set f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := ψ ∘ F ∘ φ.symm with hf'
  set U' : Set (EuclideanSpace ℝ (Fin 2)) := φ.target ∩ φ.symm ⁻¹' (F ⁻¹' ψ.source) with hU'
  have hU'o : IsOpen U' := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) ((isOpen_extChartAt_source (F x₀)).preimage hF.continuous)
  have hx₀ : φ x₀ ∈ U' := by
    refine ⟨mem_extChartAt_target x₀, ?_⟩
    rw [mem_preimage, extChartAt_to_inv]
    exact mem_extChartAt_source (F x₀)
  have hf'c : ContDiffOn ℝ 1 f' U' := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine (contMDiffOn_extChartAt (n := 1) (x := F x₀)).comp
      ((hF.contMDiffOn (s := univ)).comp ((contMDiffOn_extChartAt_symm (n := 1) x₀).mono
        inter_subset_left) fun _ _ ↦ mem_univ _) fun z hz ↦ ?_
    simpa [hψ] using hz.2
  set f : ℂ → ℂ := planeEquiv ∘ f' ∘ planeEquiv.symm with hf
  set U : Set ℂ := planeEquiv.symm ⁻¹' U' with hU
  set V : Set ℂ := planeEquiv.symm ⁻¹' ψ.target with hV
  have hUo : IsOpen U := hU'o.preimage planeEquiv.symm.continuous
  have hVo : IsOpen V := (isOpen_extChartAt_target (F x₀)).preimage planeEquiv.symm.continuous
  have hfc : ContDiffOn ℝ 1 f U :=
    planeEquiv.contDiff.comp_contDiffOn (hf'c.comp planeEquiv.symm.contDiff.contDiffOn fun _ h ↦ h)
  have hfV : MapsTo f U V := fun z hz ↦ by
    simp only [hV, hf, mem_preimage, comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact ψ.map_source hz.2
  have hdf : ∀ z ∈ U, ∀ v, fderiv ℝ f z v =
      planeEquiv (fderiv ℝ f' (planeEquiv.symm z) (planeEquiv.symm v)) := fun z hz v ↦ by
    have h1 : HasFDerivAt f' (fderiv ℝ f' (planeEquiv.symm z)) (planeEquiv.symm z) :=
      ((hf'c.contDiffAt (hU'o.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    have h2 := planeEquiv.hasFDerivAt.comp z (h1.comp z planeEquiv.symm.hasFDerivAt)
    rw [h2.fderiv]
    rfl
  have key : ContDiffAt ℝ ∞ f (planeEquiv (φ x₀)) := by
    refine contDiffAt_of_conformal (g₁ := planeMetric b x₀) (g₂ := planeMetric γ (F x₀))
      (ρ := fun z ↦ ρ (φ.symm (planeEquiv.symm z))) hUo hVo
      ((contDiffOn_planeMetric b x₀).mono fun z hz ↦ hz.1) (contDiffOn_planeMetric γ (F x₀))
      (fun z hz ↦ chartMetric_symm b hz.1 _ _) (fun z hz ↦ chartMetric_symm γ hz _ _)
      (fun z hz v hv ↦ chartMetric_pos b hz.1 (by simpa using hv))
      (fun z hz v hv ↦ chartMetric_pos γ hz (by simpa using hv)) hfc hfV (fun z _ ↦ hρ _)
      (fun z hz v w ↦ ?_) (by simpa [hU] using hx₀)
    set x := φ.symm (planeEquiv.symm z) with hx
    have hxs : x ∈ φ.source := φ.map_target hz.1
    have hφx : φ x = planeEquiv.symm z := φ.right_inv hz.1
    obtain ⟨v', hv'⟩ := chartDeriv_surjective hxs (planeEquiv.symm v)
    obtain ⟨w', hw'⟩ := chartDeriv_surjective hxs (planeEquiv.symm w)
    have hfz : planeEquiv.symm (f z) = ψ (F x) := by simp [hf, hf', hx]
    have e1 := fderiv_comp_chartDeriv hF hxs hz.2 v'
    have e2 := fderiv_comp_chartDeriv hF hxs hz.2 w'
    have e3 := h x v' w'
    rw [inner_eq_chartMetric_chartDeriv γ hz.2, inner_eq_chartMetric_chartDeriv b hxs, ← e1, ← e2,
      hv', hw'] at e3
    rw [planeMetric_apply, planeMetric_apply, hdf z hz, hdf z hz, hfz,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [show extChartAt (𝓡 2) x₀ x = planeEquiv.symm z from hφx] at e3
    exact e3
  have hf's : ContDiffAt ℝ ∞ f' (φ x₀) := by
    have h1 : f' = planeEquiv.symm ∘ f ∘ planeEquiv := by
      funext u
      simp [hf]
    rw [h1]
    exact planeEquiv.symm.contDiff.contDiffAt.comp _ (key.comp _ planeEquiv.contDiff.contDiffAt)
  exact contMDiffAt_iff.2 ⟨hF.continuous.continuousAt, hf's.contDiffWithinAt⟩

/-- **A bijective conformal map is a diffeomorphism**, and the conformal factor is smooth. -/
theorem exists_diffeomorph_of_conformal {b : Metric X} {γ : Metric Y} {F : X → Y} {ρ : X → ℝ}
    (hF : ContMDiff (𝓡 2) (𝓡 2) 1 F) (hbij : Bijective F) (hρ : ∀ x, 0 < ρ x)
    (h : IsConformalMap b γ F ρ) :
    ∃ (Φ : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y) (hρs : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ),
      Φ.pullbackMetricHomeomorph ⊤ γ = b.rescale ρ hρs hρ := by
  have hFs := contMDiff_of_conformal hF hρ h
  have hinj : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 2) F x) := fun x ↦ by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    by_contra h0
    have h1 := h x v v
    rw [hv, map_zero] at h1
    exact (mul_pos (hρ x) (b.pos x v h0)).ne h1
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ F := by
    intro x
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) F x
    let E : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearEquiv.ofInjectiveEndo L.toLinearMap (hinj x)).toContinuousLinearEquiv
    exact isLocalDiffeomorphAt_of_mfderiv_eq (n := ∞) hFs.contMDiffOn isOpen_univ (mem_univ x)
      BoundarylessManifold.isInteriorPoint (by simp) (e := E) (by ext v; rfl)
  set Φ : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y := hloc.diffeomorphOfBijective hbij with hΦ
  have hΦF : ⇑Φ = F := by simp [hΦ]
  set g' := Φ.pullbackMetricHomeomorph ⊤ γ with hg'
  have hg'i : ∀ x (v w : TangentSpace (𝓡 2) x), g'.inner x v w = ρ x * b.inner x v w := by
    intro x v w
    rw [hg', Diffeomorph.pullbackMetricHomeomorph_apply_inner]
    have h1 : ∀ G : X → Y, G = F → γ.inner (G x) (mfderiv (𝓡 2) (𝓡 2) G x v)
        (mfderiv (𝓡 2) (𝓡 2) G x w) = ρ x * b.inner x v w := by
      rintro _ rfl
      exact h x v w
    exact h1 _ hΦF
  have hρs : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ := by
    intro x₀
    set φ := extChartAt (𝓡 2) x₀ with hφ
    obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    have hc : ∀ g : Metric X, ContDiffOn ℝ ∞
        (fun z ↦ g.toNondegenerateMetric.chartMetric x₀ z u u) φ.target := fun g ↦
      ((g.toNondegenerateMetric.contDiffOn_chartMetric x₀).clm_apply contDiffOn_const).clm_apply
        contDiffOn_const
    have hq : ContDiffAt ℝ ∞ (fun z ↦ g'.toNondegenerateMetric.chartMetric x₀ z u u /
        b.toNondegenerateMetric.chartMetric x₀ z u u) (φ x₀) :=
      ((hc g').div (hc b) fun z hz ↦ (chartMetric_pos b hz hu).ne').contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
    have h1 := hq.contMDiffAt.comp x₀ (contMDiffAt_extChartAt (I := 𝓡 2) (n := ∞) (x := x₀))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) x₀] with x hx
    obtain ⟨v, hv⟩ := chartDeriv_surjective hx u
    have h2 := hg'i x v v
    rw [inner_eq_chartMetric_chartDeriv g' hx, inner_eq_chartMetric_chartDeriv b hx, hv] at h2
    rw [comp_apply, h2, mul_div_cancel_right₀ _
      (chartMetric_pos b ((extChartAt (𝓡 2) x₀).map_source hx) hu).ne']
  refine ⟨Φ, hρs, ?_⟩
  refine ContMDiffRiemannianMetric.ext fun x v w ↦ ?_
  rw [ContMDiffRiemannianMetric.rescale_inner]
  exact hg'i x v w

end HearSurface
