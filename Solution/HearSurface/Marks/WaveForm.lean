module

public import Solution.HearSurface.Comparison
public import Solution.HearSurface.Perimeters.Distance

/-!
# Elementary properties of the wave forms

The wave forms `waveFormFn` of §3.3 do not change if their arguments change on null sets, and
they are trilinear on square integrable functions, since the wave kernel (4) is continuous and
hence bounded on the compact space `S³`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The amplitudes of a wave family are continuous. -/
theorem IsWaveFamily.continuous {t : WaveTest} {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) {η : Metric S} (hη : η ∈ 𝒰)
    (h : ℝ) : Continuous (B η).B0 ∧ Continuous ((B η).Bh h) :=
  ⟨(hB.smooth η hη).1.continuous, ((hB.smooth η hη).2 h).continuous⟩

/-- The wave form does not change if its arguments change on null sets. -/
theorem waveFormFn_congr_ae (t : WaveTest) (η : Metric S) (B : WaveAmplitude S) (h : ℝ)
    {v v' : Fin 3 → WithMetric η → ℝ} (hv : ∀ j, v j =ᵐ[vol η] v' j) :
    waveFormFn t η B h v = waveFormFn t η B h v' := by
  unfold waveFormFn
  refine integral_congr_ae ?_
  have : ∀ j, ∀ᵐ x ∂(Measure.pi fun _ : Fin 3 ↦ vol η), v j (x j) = v' j (x j) :=
    fun j ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 3 ↦ vol η) (i := j)).eventually (hv j)
  filter_upwards [this 0, this 1, this 2] with x h0 h1 h2
  simp only [Fin.prod_univ_three, h0, h1, h2]

/-- The perimeter is continuous. -/
theorem continuous_perim (η : Metric S) : Continuous (perim η) := by
  unfold perim perimeter
  have hd := continuous_gdist η
  have h : ∀ a b : Fin 3, Continuous fun x : Fin 3 → S ↦ gdist η (x a) (x b) := fun a b ↦
    hd.comp (f := fun x : Fin 3 → S ↦ (x a, x b))
      ((continuous_apply a).prodMk (continuous_apply b))
  exact ((h 0 1).add (h 1 2)).add (h 2 0)

/-- The wave kernel (4) is continuous, for continuous amplitudes. -/
theorem continuous_waveKernel (t : WaveTest) (η : Metric S) (B : WaveAmplitude S) (h : ℝ)
    (h0 : Continuous B.B0) (h1 : Continuous (B.Bh h)) :
    Continuous (waveKernel t η B h) := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  unfold waveKernel
  refine continuous_const.mul ?_
  have hR : waveR = Ioo (1 / √3 - 0.0025) (1 / √3 + 0.0025) := rfl
  simp_rw [hR, ← integral_Icc_eq_integral_Ioo]
  refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
  have hp : Continuous fun q : (Fin 3 → S) × ℝ ↦ perim η q.1 :=
    (continuous_perim η).comp continuous_fst
  have hw : Continuous fun q : (Fin 3 → S) × ℝ ↦ t.weight q.2 :=
    t.smooth.continuous.comp continuous_snd
  have hsw : Continuous fun q : (Fin 3 → S) × ℝ ↦ (q.2, q.1) := continuous_snd.prodMk continuous_fst
  refine Continuous.mul ?_ ?_
  · refine Complex.continuous_exp.comp ?_
    refine Continuous.div_const (Continuous.mul (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_snd)) ?_) _
    exact (Complex.continuous_ofReal.comp hp).sub continuous_const
  · exact ((Complex.continuous_ofReal.comp hw).mul (h0.comp hsw)).add
      (continuous_const.mul (h1.comp hsw))

/-- For square integrable arguments the integrand of the wave form is integrable. -/
theorem integrable_waveFormFn_integrand (t : WaveTest) (η : Metric S) (B : WaveAmplitude S)
    (h : ℝ) (h0 : Continuous B.B0) (h1 : Continuous (B.Bh h)) {v : Fin 3 → WithMetric η → ℝ}
    (hv : ∀ j, MemLp (v j) 2 (vol η)) :
    Integrable (fun x : Fin 3 → WithMetric η ↦ waveKernel t η B h (fun j ↦ (x j).ofWithMetric) *
      ∏ j, (v j (x j) : ℂ)) (Measure.pi fun _ ↦ vol η) := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have hK := continuous_waveKernel t η B h h0 h1
  have hc : Continuous fun x : Fin 3 → WithMetric η ↦ (fun j ↦ (x j).ofWithMetric : Fin 3 → S) :=
    continuous_pi fun j ↦ WithMetric.continuous_ofWithMetric.comp (continuous_apply j)
  obtain ⟨M, hM⟩ := (isCompact_univ.image hK).isBounded.exists_norm_le
  refine Integrable.bdd_mul (c := M) ?_ (hK.comp hc).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ hM _ ⟨_, mem_univ _, rfl⟩)
  refine Integrable.fintype_prod (f := fun j y ↦ (v j y : ℂ)) fun j ↦ ?_
  exact ((hv j).integrable one_le_two).ofReal

/-- The wave form is trilinear: the form of a sum is the sum of the forms of the triples. -/
theorem waveFormFn_sum (t : WaveTest) (η : Metric S) (B : WaveAmplitude S) (h : ℝ)
    (h0 : Continuous B.B0) (h1 : Continuous (B.Bh h)) {ι : Type*} [Fintype ι]
    (f : ι → WithMetric η → ℝ) (hf : ∀ i, MemLp (f i) 2 (vol η)) :
    waveFormFn t η B h (fun _ ↦ ∑ i, f i) =
      ∑ i : Fin 3 → ι, waveFormFn t η B h (fun j ↦ f (i j)) := by
  unfold waveFormFn
  rw [← integral_finsetSum _ fun i _ ↦
    integrable_waveFormFn_integrand t η B h h0 h1 fun j ↦ hf (i j)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Finset.sum_apply, Complex.ofReal_sum, ← Finset.mul_sum]
  congr 1
  exact Fintype.prod_sum fun j i ↦ (f i (x j) : ℂ)

end HearSurface
