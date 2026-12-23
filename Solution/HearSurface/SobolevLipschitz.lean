module

public import Solution.HearSurface.Kernels
public import Solution.HearSurface.HeatBound

/-!
# The Lipschitz bound of the `H³` norm

This module proves that a smooth function `f` on a closed surface is Lipschitz for the distance
of a metric `g`, with the constant `C ‖f‖_{H³}` (`exists_lipschitz_sobolevNorm'`). The proof
reads the differential of `f` in a finite atlas of compact chart pieces:

* the Sobolev embedding `H³ ⊆ C¹` bounds the first chart derivatives of `f` by `‖f‖_{H³}`;
* the uniform ellipticity of the chart metrics on the pieces bounds the chart coordinates of a
  tangent vector by its length for `g`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff NNReal ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The pointwise bound of the differential by the `H³` norm.** For a metric `g`, the
differential of a smooth function `f` at `z` satisfies `|df(v)|² ≤ D² ‖f‖²_{H³} g(v, v)`. -/
theorem exists_sq_mfderiv_le_sobolevNorm (g : Metric S) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : C^∞⟮𝓡 2, S; ℝ⟯) (z : S) (v : TangentSpace (𝓡 2) z),
      ‖mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f z v‖ ^ 2 ≤ D * sobolevNorm 3 f ^ 2 * g.inner z v v := by
  obtain ⟨P⟩ := exists_chartPieces (X := S)
  have hC := fun p ↦ exists_norm_iteratedFDeriv_le_sobolevNorm (P.pt p) (P.isCompact_K p)
    (P.K_subset p) 1
  choose C hC using hC
  have hc := fun p ↦ exists_elliptic_chartMetric g (P.pt p) (P.isCompact_K p) (P.K_subset p)
  choose c hc0 hc using hc
  refine ⟨∑ p, C p ^ 2 / c p,
    Finset.sum_nonneg fun q _ ↦ div_nonneg (sq_nonneg _) (hc0 q).le, fun f z v ↦ ?_⟩
  obtain ⟨p, hzs, hzK⟩ := P.covers z
  set e := extChartAt (𝓡 2) (P.pt p) with he
  have hzK' : e z ∈ P.K p := interior_subset hzK
  have hzc : z ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) (P.pt p)).source := by
    simpa [he, extChartAt_source] using hzs
  set T := (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) (P.pt p)).continuousLinearMapAt
    ℝ z with hT
  -- the differential of `f` through the chart
  have hsm : ContDiffAt ℝ 1 (f ∘ e.symm) (e z) := by
    have h := contMDiffOn_iff_contDiffOn.mp
      ((f.contMDiff.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm (P.pt p))
        fun _ _ ↦ mem_univ _)
    exact (h.contDiffAt ((isOpen_extChartAt_target (P.pt p)).mem_nhds
      (e.map_source hzs))).of_le (by exact_mod_cast le_top)
  have hfeq : (f : S → ℝ) =ᶠ[𝓝 z] (f ∘ e.symm) ∘ e := by
    filter_upwards [extChartAt_source_mem_nhds' hzs] with y hy
    simp [e.left_inv hy]
  have hdf : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f z v = fderiv ℝ (f ∘ e.symm) (e z) (T v) := by
    rw [hfeq.mfderiv_eq, mfderiv_comp z (hsm.differentiableAt one_ne_zero).mdifferentiableAt
      (mdifferentiableAt_extChartAt hzc), mfderiv_eq_fderiv,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hzc]
    rfl
  -- the bound of the chart derivative
  have hD : ‖fderiv ℝ (f ∘ e.symm) (e z)‖ ≤ C p * sobolevNorm 3 f := by
    have := hC p f _ hzK'
    rwa [norm_iteratedFDeriv_one] at this
  -- ellipticity
  have hg : g.inner z v v = chartMetric g (P.pt p) (e z) (T v) (T v) := by
    rw [← ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    exact g.toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt hzs v v
  have hell := hc p (e z) hzK' (T v)
  rw [← hg] at hell
  have hc0p := hc0 p
  have h1 : |fderiv ℝ (f ∘ e.symm) (e z) (T v)| ≤ C p * sobolevNorm 3 f * ‖T v‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have hTv : ‖T v‖ ^ 2 ≤ g.inner z v v / c p := by
    rw [le_div_iff₀ hc0p]; linarith
  have hgnn : 0 ≤ g.inner z v v := le_trans (by positivity) hell
  have h2 : (fderiv ℝ (f ∘ e.symm) (e z) (T v)) ^ 2 ≤
      C p ^ 2 / c p * sobolevNorm 3 f ^ 2 * g.inner z v v := by
    rw [← sq_abs]
    calc |fderiv ℝ (f ∘ e.symm) (e z) (T v)| ^ 2
        ≤ (C p * sobolevNorm 3 f * ‖T v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = C p ^ 2 * sobolevNorm 3 f ^ 2 * ‖T v‖ ^ 2 := by ring
      _ ≤ C p ^ 2 * sobolevNorm 3 f ^ 2 * (g.inner z v v / c p) :=
          mul_le_mul_of_nonneg_left hTv (by positivity)
      _ = C p ^ 2 / c p * sobolevNorm 3 f ^ 2 * g.inner z v v := by ring
  rw [norm_tangentSpace_vectorSpace, hdf, Real.norm_eq_abs, sq_abs]
  refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hgnn)
  exact Finset.single_le_sum (f := fun p ↦ C p ^ 2 / c p)
    (fun q _ ↦ div_nonneg (sq_nonneg _) (hc0 q).le) (Finset.mem_univ p)

/-- **Sobolev embedding `H³ ⊆ C¹` and the Lipschitz bound.** A smooth function is Lipschitz for
the distance of `g`, with constant `C ‖f‖_{H³}`. -/
theorem exists_lipschitz_sobolevNorm' (g : Metric S) :
    ∃ C : ℝ, ∀ (f : C^∞⟮𝓡 2, S; ℝ⟯) (y y' : S),
      |f y - f y'| ≤ C * sobolevNorm 3 f * gdist g y y' := by
  obtain ⟨D, hD0, hD⟩ := exists_sq_mfderiv_le_sobolevNorm g
  refine ⟨√D, fun f y y' ↦ ?_⟩
  set F : WithMetric g → ℝ := fun x ↦ f x.ofWithMetric with hFdef
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F := f.contMDiff.comp WithMetric.contMDiff_ofWithMetric
  set L : ℝ≥0 := ⟨√D * sobolevNorm 3 f, mul_nonneg (Real.sqrt_nonneg _) (sobolevNorm_nonneg _ _)⟩
  have hbound (z : WithMetric g) (v : TangentSpace (𝓡 2) z) :
      ‖mfderiv (𝓡 2) 𝓘(ℝ, ℝ) F z v‖ ≤ L * ‖v‖ := by
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) F z v = mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f z.ofWithMetric v := by
      have := WithMetric.mfderiv_comp_ofWithMetric (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (g := g) (u := (f : S → ℝ)) z
      change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ((f : S → ℝ) ∘ WithMetric.ofWithMetric) z v = _
      rw [this, ContinuousLinearMap.comp_apply, WithMetric.mfderiv_ofWithMetric_apply]
    have h2 : ‖v‖ ^ 2 = g.inner z.ofWithMetric v v := by
      rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def,
        WithMetric.mfderiv_ofWithMetric_apply]
    have h3 := hD f z.ofWithMetric v
    rw [← h2] at h3
    have h4 : D * sobolevNorm 3 f ^ 2 * ‖v‖ ^ 2 = (√D * sobolevNorm 3 f * ‖v‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hD0]
    rw [h4] at h3
    rw [h1]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (sobolevNorm_nonneg _ _)) (norm_nonneg _)) two_ne_zero).1 h3
  have h := Manifold.riemannianEDist_le_mul_of_ne_zero_or_lt_top (I := 𝓡 2) (J := 𝓘(ℝ, ℝ))
    (hF.of_le (by simp)) hbound (x := WithMetric.toWithMetric g y)
    (y := WithMetric.toWithMetric g y')
    (Or.inr (Manifold.riemannianEDist_ne_top (I := 𝓡 2) _ _).lt_top)
  rw [← IsRiemannianManifold.out] at h
  simp only [hFdef, edist_dist, Real.dist_eq] at h
  have hne := Manifold.riemannianEDist_ne_top (I := 𝓡 2) (WithMetric.toWithMetric g y)
    (WithMetric.toWithMetric g y')
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hne),
    ENNReal.toReal_mul] at h
  exact h

end HearSurface
