module

public import Solution.HearSurface.CountableCover.LinearSlice
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Green
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2.Real
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.PrincipalSymbol
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.SmoothDensity
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# A pseudodifferential solution operator of a real elliptic operator

Let `D : Γ(V) → Γ(W)` be an elliptic differential operator of order `k` between real vector bundles
on a compact manifold.

* `exists_classical_generalizedInverse`: a formally self-adjoint elliptic operator `L` has a
  classical pseudodifferential operator `G` of order `-k` with `L G L = L`.
* `exists_solution_operator`: there is a classical pseudodifferential operator `S` of order `-k`
  such that `f - D (Re (S f))` lies in a fixed subspace of finite dimension for every section `f`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory ContMDiffSection Module
open scoped Manifold ContDiff TensorProduct RealInnerProductSpace TauCeti.Complexification

section SelfAdjoint

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {k : ℕ} {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **A generalized inverse of a self-adjoint elliptic operator.** Let `L` be a real elliptic
differential operator of order `k` that is its own formal adjoint. Then there is a classical
pseudodifferential operator `G` of order `-k` with `L G L = L`, for the complexification of `L`. -/
theorem exists_classical_generalizedInverse
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hL : L ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ k)
    (hLe : IsSectionElliptic ⟨L, hL⟩) (hLL : L.IsFormalAdjoint L μ) :
    ∃ G ∈ sectionClassicalPseudodifferentialOperators (n := n) (M := M)
        (V := Complexification F) (E := fun x ↦ ℂ ⊗[ℝ] V x)
        (W := Complexification F) (F := fun x ↦ ℂ ⊗[ℝ] V x) (-(k : ℝ)),
      ∀ u, complexifyLinearMap L (G (complexifyLinearMap L u)) = complexifyLinearMap L u := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  let g := ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ F V
  have hg : ∀ x (v w : V x), g.inner x v w = ⟪v, w⟫ := fun x v w ↦
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner x v w
  have hPe := (isSectionClassicalElliptic_complexifyLinearMap_iff hL).2 hLe
  have hP := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hL
  have hs := tsupport_differentialOperators_section_apply_subset hL
  have hPP := fun σ τ ↦
    hLL.integral_complexificationInnerProductSpace_inner_complexifyLinearMap hs hs hg hg
      (σ := σ) (τ := τ) (.inl (isClosed_tsupport σ).isCompact)
  have hS : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ := inferInstance
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  let := g.continuousFiberNorm_complexification
  let : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
  let := fun x ↦ (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
  have : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
    instVectorBundleRealComplexification F V
  have : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ := hS
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  have h := hPe.isCompl_range_ker hμ hE hE hP hPP
  refine ⟨_, hPe.groupInverse_mem_sectionClassicalPseudodifferentialOperators hμ hE hP hPP h,
    fun u ↦ ?_⟩
  rw [LinearMap.apply_groupInverse_apply, sub_eq_self]
  exact Submodule.projection_apply_of_mem_right h.symm ⟨u, rfl⟩

end SelfAdjoint

section Solution

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {k : ℕ} {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **A solution operator of a real elliptic operator.** Let `D` be a real elliptic differential
operator of order `k`. There is a classical pseudodifferential operator `S` of order `-k` on the
complexified bundles, and a subspace `K` of finite dimension, such that the real part `Z` of
`S (1 ⊗ f)` satisfies `f - D Z ∈ K` for every smooth section `f`. -/
theorem exists_solution_operator
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) :
    ∃ S ∈ sectionClassicalPseudodifferentialOperators (n := n) (M := M)
        (V := Complexification G) (E := fun x ↦ ℂ ⊗[ℝ] W x)
        (W := Complexification F) (F := fun x ↦ ℂ ⊗[ℝ] V x) (-(k : ℝ)),
      ∃ K : Submodule ℝ Cₛ^∞⟮I₀; G, W⟯, FiniteDimensional ℝ K ∧
        ∀ f, f - D (realPartLinearMap I₀ F ∞ V (S (oneTmulLinearMap I₀ G ∞ W f))) ∈ K := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ, hμf⟩ := exists_hasSmoothPositiveDensity (E := CoordinateSpace n) (M := M)
  obtain ⟨gV⟩ := nonempty_contMDiffRiemannianMetric (IB := I₀) (n := ⊤) (F := F) (E := V)
  obtain ⟨gW⟩ := nonempty_contMDiffRiemannianMetric (IB := I₀) (n := ⊤) (F := G) (E := W)
  let : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
  let : RiemannianBundle W := ⟨gW.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I₀ ∞ F V := Bundle.instIsContMDiffRiemannianBundle gV
  have : IsContMDiffRiemannianBundle I₀ ∞ G W := Bundle.instIsContMDiffRiemannianBundle gW
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  obtain ⟨D', hD', hDD'⟩ := LinearMap.exists_isFormalAdjoint_of_hasSmoothPositiveDensity hμ hD
  have hDe' : IsSectionElliptic ⟨D', hD'⟩ := 
    (LinearMap.IsFormalAdjoint.isSectionElliptic_iff (P := ⟨D, hD⟩) (Q := ⟨D', hD'⟩) hDD').2 hDe
  have hL := comp_mem_differentialOperators hD' hD
  have hLe := hDe'.comp hDe
  have hLL : (D' ∘ₗ D).IsFormalAdjoint (D' ∘ₗ D) μ := 
    hDD'.symm.comp hDD' (tsupport_differentialOperators_section_apply_subset hD)
      (tsupport_differentialOperators_section_apply_subset hD)
  obtain ⟨G₀, hG₀, hG₀L⟩ := exists_classical_generalizedInverse hμ hL hLe hLL
  have hD'c := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD'
  refine ⟨G₀ ∘ₗ complexifyLinearMap D', ?_, LinearMap.ker D',
    hDe.finiteDimensional_ker_of_isFormalAdjoint hμ hD hDD', fun f ↦ ?_⟩
  · have h1 := comp_mem_sectionClassicalPseudodifferentialOperators hG₀ hD'c
    convert h1 using 2
    push_cast
    ring
  · obtain ⟨_, ⟨u, rfl⟩, v, hv, huv⟩ := Submodule.mem_sup.1
      ((hDe.isCompl_range_ker_of_isFormalAdjoint hμ hD hDD').sup_eq_top ▸
        Submodule.mem_top (x := f))
    have h1 : D' f = (D' ∘ₗ D) u := by
      rw [← huv, map_add, LinearMap.mem_ker.1 hv, add_zero]
      rfl
    have h2 := congrArg (realPartLinearMap I₀ F ∞ V) (hG₀L (oneTmulLinearMap I₀ F ∞ V u))
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, LinearMap.comp_apply,
      complexifyLinearMap_oneTmulLinearMap, h1]
    rw [realPartLinearMap_complexifyLinearMap, complexifyLinearMap_oneTmulLinearMap,
      realPartLinearMap_oneTmulLinearMap] at h2
    exact h2.symm

end Solution

end HearSurface
