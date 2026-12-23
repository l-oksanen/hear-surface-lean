module

public import Solution.HearSurface.Comparison
public import Solution.HearSurface.Kernels

/-!
# Functions of bounded frequencies as band functions

An element `u` of the real `L²(S, dA_η)` with frequencies in `[0, R]` (`HasFreqIn`) has the
smooth representative `filterFn η h 𝟙_{[0,R]} u`, which is a band function (`IsBandFn`) of the
same `L²` norm (`exists_isBandFn_of_hasFreqIn_Icc`). The Bernstein inequality of Lemma 24 then
bounds the essential supremum of `u` (`lpNorm_top_le_of_hasFreqIn`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- Frequencies in `I` are frequencies in every `J ⊇ I`. -/
theorem hasFreqIn_of_subset {η : Metric S} {h : ℝ} {I J : Set ℝ} {v : L2 η}
    (hv : HasFreqIn η h I v) (hIJ : I ⊆ J) : HasFreqIn η h J v := by
  unfold HasFreqIn at hv ⊢
  conv_lhs => rw [← hv]
  rw [filterOp_indicator_indicator η h hIJ, hv]

/-- An element of `L²` with frequencies in `[0, R]` has a band function as a representative, with
the same `L²` norm. -/
theorem exists_isBandFn_of_hasFreqIn_Icc (η : Metric S) {h : ℝ} (hh : 0 < h) (R : ℝ) (u : L2 η)
    (hu : HasFreqIn η h (Icc 0 R) u) :
    ∃ u' : S → ℂ, IsBandFn η h (Icc 0 R) u' ∧
      (fun x : WithMetric η ↦ u' x.ofWithMetric) =ᵐ[vol η]
        (fun x : WithMetric η ↦ ((u : WithMetric η → ℝ) x : ℂ)) ∧
      lpNorm η 2 u' = ‖u‖ := by
  set A : ℝ → ℝ := (Icc 0 R).indicator fun _ ↦ 1 with hA
  have hAb : Bornology.IsBounded (Function.support A) :=
    (Metric.isBounded_Icc 0 R).subset Set.support_indicator_subset
  have hae := filterFn_ae_eq η hh hAb u
  rw [show filterOp η h A u = u from hu] at hae
  refine ⟨fun x ↦ (filterFn η h A u x : ℂ), ⟨fun i ↦ ((A (h * √(eigenvalue η i)) *
    ⟪eigenvector η i, u⟫_ℝ : ℝ) : ℂ), fun i hi ↦ ?_, fun x ↦ ?_⟩, ?_, ?_⟩
  · simp [hA, Set.indicator_of_notMem hi]
  · simp only [filterFn, toW]
    rw [Complex.ofReal_tsum]
    congr 1
    ext i
    push_cast
    ring
  · filter_upwards [hae] with x hx
    rw [hx]
  · have hc : (fun x : WithMetric η ↦ (filterFn η h A u x.ofWithMetric : ℂ)) =ᵐ[vol η]
        fun x ↦ ((u : WithMetric η → ℝ) x : ℂ) := by
      filter_upwards [hae] with x hx
      rw [hx]
    rw [lpNorm, eLpNorm_congr_ae hc, eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      (Lp.aestronglyMeasurable u) (Eventually.of_forall fun x ↦ by simp), Lp.norm_def]

/-- **Bernstein inequality for `L²` classes** (item 3 of Lemma 24): along a family satisfying the
bounds (16), the essential supremum of an element of `L²` with frequencies in `[0, R]` is at most
`C_R h⁻¹` times its `L²` norm, and it is essentially bounded. -/
theorem lpNorm_top_le_of_hasFreqIn {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) {ι : Type}
    (β : ι → Metric S) (h : ι → ℝ) (hb : IsBackground σ β h) :
    ∃ C : ℝ, ∀ i (u : L2 (β i)), HasFreqIn (β i) (h i) (Icc 0 R) u →
      MemLp (fun x : WithMetric (β i) ↦ ((u : WithMetric (β i) → ℝ) x : ℂ)) ∞ (vol (β i)) ∧
      lpNorm (β i) ∞ (fun x ↦ ((u : WithMetric (β i) → ℝ) (toW (β i) x) : ℂ)) ≤
        C * (h i)⁻¹ * ‖u‖ := by
  obtain ⟨n, hn⟩ := lemma24_sup_le (X := S) hσ R
  obtain ⟨C, hC⟩ := hn β h (hb.mono le_top)
  refine ⟨C, fun i u hu ↦ ?_⟩
  obtain ⟨u', hband, hae, hnorm⟩ := exists_isBandFn_of_hasFreqIn_Icc (β i) (hb.1 i).1 R u hu
  have hbd : ∀ᵐ x ∂(vol (β i)), ‖((u : WithMetric (β i) → ℝ) x : ℂ)‖ ≤ C * (h i)⁻¹ * ‖u‖ := by
    filter_upwards [hae] with x hx
    rw [← hx, ← hnorm]
    exact hC i u' hband _
  have hmeas : AEStronglyMeasurable (fun x : WithMetric (β i) ↦
      ((u : WithMetric (β i) → ℝ) x : ℂ)) (vol (β i)) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
  refine ⟨memLp_top_of_bound hmeas _ hbd, ?_⟩
  have hB : 0 ≤ C * (h i)⁻¹ * ‖u‖ := by
    obtain ⟨x⟩ : Nonempty S := inferInstance
    exact (norm_nonneg _).trans (hnorm ▸ hC i u' hband x)
  rw [lpNorm]
  exact ENNReal.toReal_le_of_le_ofReal hB (by rw [eLpNorm_exponent_top hmeas]; exact eLpNormEssSup_le_of_ae_bound (f := fun x : WithMetric (β i) ↦ ((u : WithMetric (β i) → ℝ) x : ℂ)) hbd)

end HearSurface
