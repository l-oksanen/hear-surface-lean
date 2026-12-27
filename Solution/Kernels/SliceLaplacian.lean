module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Chart
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
public import TauCeti.Geometry.Manifold.VectorField.Prod
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The Laplacian in one variable of a smooth function of two points

For a function `F` on `M × M`, the Laplacian `(x, y) ↦ Δ (F(·, y)) x` in the first variable is
smooth on every open set on which `F` is smooth (`contMDiffOn_laplaceBeltrami_slice`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Set Riemannian.Tensor
open scoped Manifold ContDiff TauCeti Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **The Laplacian in the first variable of a smooth function on `M × M` is smooth.** If `F` is
smooth on an open set `W` of `M × M`, then `(x, y) ↦ Δ (F(·, y)) x` is smooth on `W`. In the chart
frame at `x₀` the Laplacian is the contraction of the Hessian with the inverse Gram matrix. The
Hessian of the slice `F(·, y)` is the Hessian of `F` for the product metric on vectors tangent to
the first factor, and the latter is smooth in `(x, y)`. -/
theorem contMDiffOn_laplaceBeltrami_slice {F : M × M → ℝ} {W : Set (M × M)} (hW : IsOpen W)
    (hF : ContMDiffOn (I.prod I) 𝓘(ℝ) ∞ F W) :
    ContMDiffOn (I.prod I) 𝓘(ℝ) ∞ (fun p ↦ laplaceBeltrami I (fun x ↦ F (x, p.2)) p.1) W := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  intro p hp
  set α := p.1
  set V := W ∩ ((chartAt H α).source ×ˢ univ) with hVdef
  have hV : IsOpen V := hW.inter ((chartAt H α).open_source.prod isOpen_univ)
  have hpV : p ∈ V := ⟨hp, mem_chart_source H α, mem_univ _⟩
  set X : Fin (Module.finrank ℝ E) → Π x : M, TangentSpace I x :=
    fun i ↦ chartLocalFrame (I := I) α i
  set Z : Π x : M, TangentSpace I x := fun _ ↦ 0
  have key : ∀ q ∈ V, laplaceBeltrami I (fun x ↦ F (x, q.2)) q.1 =
      ∑ i, ∑ j, chartInvGramMatrix (I := I) α q.1 i j *
        hessian (I.prod I) F q (prodVectorField (X i) Z q) (prodVectorField (X j) Z q) := by
    intro q hq
    have hFq : ContMDiffAt (I.prod I) 𝓘(ℝ) 2 F q :=
      ((hF.contMDiffAt (hW.mem_nhds hq.1)).of_le (by simp))
    rw [laplaceBeltrami_eq_sum_chartInvGramMatrix_hessian α hq.2.1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hv : ∀ k, prodVectorField (X k) Z q =
        ((X k q.1, 0) : TangentSpace I q.1 × TangentSpace I q.2) := fun k ↦
      Prod.ext (prodVectorField_fst (X k) Z q) (prodVectorField_snd (X k) Z q)
    rw [hv, hv]
    exact (hessian_prod_mk_zero hFq (X i q.1) (X j q.1)).symm
  have hR : ContMDiffAt (I.prod I) 𝓘(ℝ) ∞ (fun q ↦ ∑ i, ∑ j, chartInvGramMatrix (I := I) α q.1 i j *
        hessian (I.prod I) F q (prodVectorField (X i) Z q) (prodVectorField (X j) Z q)) p := by
    have hbase : (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
      TangentBundle.trivializationAt_baseSet α
    have hsrc : (chartAt H α).source ∈ 𝓝 p.1 := (chartAt H α).open_source.mem_nhds
      (mem_chart_source H α)
    have hXs : ∀ i, ContMDiffAt I I.tangent ∞ (T% (X i)) p.1 := fun i ↦
      (contMDiffOn_chartLocalFrame (I := I) (n := ∞) α i).contMDiffAt (hbase ▸ hsrc)
    have hZs : ContMDiffAt I I.tangent ∞ (T% Z) p.2 :=
      (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).contMDiffAt
    refine ContMDiffAt.sum fun i _ ↦ ContMDiffAt.sum fun j _ ↦ ContMDiffAt.mul ?_ ?_
    · exact ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) α i j).contMDiffAt
        (hbase ▸ hsrc)).comp p contMDiffAt_fst
    · exact contMDiffAt_hessian_pair (m := ∞) (k := ∞) (by simp) (by simp) hW
        (hF.of_le (by simp)) (γ := id) hp (contMDiffAt_prodVectorField (hXs i) hZs)
        (contMDiffAt_prodVectorField (hXs j) hZs)
  refine (hR.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hV.mem_nhds hpV] with q hq
  exact key q hq

end HearSurface

namespace HearSurface

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

section ParametricIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Smoothness of a parametric integral on a manifold.** If `f` is smooth on `A × [0, 1]` for
an open set `A` of a manifold without boundary, then `a ↦ ∫₀¹ f(a, w) dw` is smooth on `A`. -/
theorem contMDiffOn_intervalIntegral_param {f : M × ℝ → ℝ} {A : Set M} (hA : IsOpen A)
    (hf : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ f (A ×ˢ Icc 0 1)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun a ↦ ∫ w in (0 : ℝ)..1, f (a, w)) A := by
  intro a₀ ha₀
  set φ := extChartAt I a₀
  set T := φ.target ∩ φ.symm ⁻¹' A
  have hT : IsOpen T :=
    (continuousOn_extChartAt_symm a₀).isOpen_inter_preimage (isOpen_extChartAt_target a₀) hA
  set G : E → ℝ → ℝ := fun z w ↦ f (φ.symm z, w)
  have hGm : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : E × ℝ ↦ f (φ.symm q.1, q.2))
      (T ×ˢ Icc 0 1) := by
    refine hf.comp (((contMDiffOn_extChartAt_symm a₀).comp contMDiffOn_fst ?_).prodMk
      contMDiffOn_snd) ?_
    · exact fun q hq ↦ hq.1.1
    · exact fun q hq ↦ ⟨hq.1.2, hq.2⟩
  have hG : ContDiffOn ℝ ∞ (Function.uncurry G) (T ×ˢ uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, ← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hGm
  have hInt : ContDiffOn ℝ ∞ (fun z ↦ ∫ w in (0 : ℝ)..1, G z w) T :=
    ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume) hT hG
  have hcomp : ContMDiffOn I 𝓘(ℝ) ∞ (fun a ↦ ∫ w in (0 : ℝ)..1, G (φ a) w)
      (φ.source ∩ A) :=
    hInt.contMDiffOn.comp (contMDiffOn_extChartAt.mono (by rw [← extChartAt_source I]; exact inter_subset_left))
      fun a ha ↦ ⟨φ.map_source ha.1, by simpa [T, φ.left_inv ha.1] using ha.2⟩
  have hnhds : φ.source ∩ A ∈ 𝓝 a₀ :=
    Filter.inter_mem (extChartAt_source_mem_nhds a₀) (hA.mem_nhds ha₀)
  refine ((hcomp.contMDiffAt hnhds).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hnhds] with a ha
  simp only [G, φ.left_inv ha.1]

end ParametricIntegral

end HearSurface
