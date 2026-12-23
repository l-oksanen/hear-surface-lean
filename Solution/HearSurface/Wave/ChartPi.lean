module

public import Solution.HearSurface.Kernels.ChartVolume
public import Solution.HearSurface.Kernels.LocalFourier
public import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Integrals over products of the surface in one chart

The area measure on the domain of a chart is the image of the measure with the density
`chartDensity` on the target of the chart. Therefore an integral over `S^k` of a function that
vanishes outside the product of the chart domains is an integral over `(ℝ²)^k`
(`integral_pi_chart`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

open Classical in
/-- The inverse of the chart at `x₀`, constant outside the target. -/
def chartInv (g : Metric S) (x₀ : S) : E2 → WithMetric g :=
  (extChartAt (𝓡 2) x₀).target.piecewise (fun z ↦ toW g ((extChartAt (𝓡 2) x₀).symm z))
    fun _ ↦ toW g x₀

open Classical in
theorem chartInv_of_mem (g : Metric S) {x₀ : S} {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    chartInv g x₀ z = toW g ((extChartAt (𝓡 2) x₀).symm z) :=
  piecewise_eq_of_mem _ _ _ hz

open Classical in
theorem measurable_chartInv (g : Metric S) (x₀ : S) : Measurable (chartInv g x₀) := by
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
    (isOpen_extChartAt_target x₀).measurableSet
  exact WithMetric.continuous_toWithMetric.comp_continuousOn (continuousOn_extChartAt_symm x₀)

/-- The domain of the chart at `x₀`. -/
def chartDom (g : Metric S) (x₀ : S) : Set (WithMetric g) :=
  {x | x.ofWithMetric ∈ (extChartAt (𝓡 2) x₀).source}

theorem isOpen_chartDom (g : Metric S) (x₀ : S) : IsOpen (chartDom g x₀) :=
  (isOpen_extChartAt_source x₀).preimage WithMetric.continuous_ofWithMetric

/-- The integral of the density over the coordinates of a measurable set. -/
theorem setIntegral_chartDensity (g : Metric S) (x₀ : S) {s : Set (WithMetric g)}
    (hs : s ⊆ chartDom g x₀) (hm : MeasurableSet s) :
    (vol g).real s = ∫ z in (extChartAt (𝓡 2) x₀).target ∩ chartInv g x₀ ⁻¹' s,
      chartDensity g x₀ z := by
  set α := WithMetric.toWithMetric g x₀
  have htarget : (extChartAt (𝓡 2) α).target = (extChartAt (𝓡 2) x₀).target :=
    extChartAt_toWithMetric_target g x₀
  have hsrc : ∀ x : WithMetric g, x ∈ (chartAt E2 α).source ↔ x ∈ chartDom g x₀ := fun x ↦ by
    rw [chartDom, mem_ofPred_eq, extChartAt_source]
    simp only [α, WithMetric.chartAt_eq]
    simp [Homeomorph.transOpenPartialHomeomorph]
  have h3 : ∀ z, ((extChartAt (𝓡 2) α).symm z) = toW g ((extChartAt (𝓡 2) x₀).symm z) := fun z ↦ by
    simp only [α, WithMetric.chartAt_eq, extChartAt]
    simp [Homeomorph.transOpenPartialHomeomorph]
  have himage : extChartAt (𝓡 2) α '' s = (extChartAt (𝓡 2) x₀).target ∩ chartInv g x₀ ⁻¹' s := by
    have h4 : s ⊆ (extChartAt (𝓡 2) α).source := fun x hx ↦ by
      rw [extChartAt_source]; exact (hsrc x).2 (hs hx)
    rw [(extChartAt (𝓡 2) α).image_eq_target_inter_inv_preimage h4, htarget]
    ext z
    refine and_congr_right fun hz ↦ ?_
    rw [mem_preimage, mem_preimage, chartInv_of_mem g hz, h3]
  have h1 := setIntegral_riemannianVolume_std_of_subset (I := 𝓡 2) (α := α)
    (fun x hx ↦ (hsrc x).2 (hs hx)) hm fun _ ↦ (1 : ℝ)
  rw [himage] at h1
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  refine h1.trans (setIntegral_congr_fun ((isOpen_extChartAt_target x₀).measurableSet.inter
    (measurable_chartInv g x₀ hm)) fun z hz ↦ ?_)
  simp only [smul_eq_mul, mul_one]
  exact stdChartVolumeDensity_eq g hz.1

theorem integrableOn_chartDensity (g : Metric S) (x₀ : S) :
    IntegrableOn (chartDensity g x₀) (extChartAt (𝓡 2) x₀).target := by
  by_contra h
  have h1 := setIntegral_chartDensity g x₀ subset_rfl (isOpen_chartDom g x₀).measurableSet
  have h2 : (extChartAt (𝓡 2) x₀).target ∩ chartInv g x₀ ⁻¹' chartDom g x₀ =
      (extChartAt (𝓡 2) x₀).target := inter_eq_left.2 fun z hz ↦ by
    rw [mem_preimage, chartInv_of_mem g hz]
    exact (extChartAt (𝓡 2) x₀).map_target hz
  rw [h2, integral_undef h] at h1
  have h3 : 0 < (vol g) (chartDom g x₀) :=
    (isOpen_chartDom g x₀).measure_pos _ ⟨toW g x₀, mem_extChartAt_source x₀⟩
  exact (ENNReal.toReal_pos h3.ne' (measure_ne_top _ _)).ne' h1

/-- The measure with the density of the area on the target of the chart. -/
def chartVol (g : Metric S) (x₀ : S) : Measure E2 :=
  (volume.restrict (extChartAt (𝓡 2) x₀).target).withDensity
    fun z ↦ ENNReal.ofReal (chartDensity g x₀ z)

instance (g : Metric S) (x₀ : S) : IsFiniteMeasure (chartVol g x₀) := by
  refine isFiniteMeasure_withDensity ?_
  exact (Integrable.lintegral_lt_top (integrableOn_chartDensity g x₀)).ne

theorem measurePreserving_chartInv (g : Metric S) (x₀ : S) :
    MeasurePreserving (chartInv g x₀) (chartVol g x₀) ((vol g).restrict (chartDom g x₀)) := by
  have hm := measurable_chartInv g x₀
  have ht : MeasurableSet (extChartAt (𝓡 2) x₀).target := (isOpen_extChartAt_target x₀).measurableSet
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.restrict_apply hs, chartVol,
    withDensity_apply _ (hm hs), Measure.restrict_restrict (hm hs)]
  have hD := (isOpen_chartDom g x₀).measurableSet
  have h1 := setIntegral_chartDensity g x₀ (s := s ∩ chartDom g x₀) inter_subset_right (hs.inter hD)
  have h2 : (extChartAt (𝓡 2) x₀).target ∩ chartInv g x₀ ⁻¹' (s ∩ chartDom g x₀) =
      chartInv g x₀ ⁻¹' s ∩ (extChartAt (𝓡 2) x₀).target := by
    ext z
    constructor
    · exact fun hz ↦ ⟨hz.2.1, hz.1⟩
    · refine fun hz ↦ ⟨hz.2, hz.1, ?_⟩
      rw [chartInv_of_mem g hz.2]
      exact (extChartAt (𝓡 2) x₀).map_target hz.2
  rw [h2] at h1
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_chartDensity g x₀).mono_set
      inter_subset_right) (ae_restrict_of_forall_mem ((hm hs).inter ht) fun z hz ↦
        (chartDensity_pos g hz.2).le), ← h1, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The product of the measures on the target of the chart. -/
theorem pi_chartVol (g : Metric S) (x₀ : S) (k : ℕ) :
    Measure.pi (fun _ : Fin k ↦ chartVol g x₀) =
      ((volume : Measure (Fin k → E2)).restrict (Set.pi univ fun _ ↦ (extChartAt (𝓡 2) x₀).target)
        ).withDensity fun z ↦ ∏ j, ENNReal.ofReal (chartDensity g x₀ (z j)) := by
  have hae : AEMeasurable (fun z ↦ ENNReal.ofReal (chartDensity g x₀ z))
      (volume.restrict (extChartAt (𝓡 2) x₀).target) :=
    ((integrableOn_chartDensity g x₀).aestronglyMeasurable.aemeasurable).ennreal_ofReal
  have : ∀ _ : Fin k, SigmaFinite ((volume.restrict (extChartAt (𝓡 2) x₀).target).withDensity
      fun z ↦ ENNReal.ofReal (chartDensity g x₀ z)) := fun _ ↦
    inferInstanceAs (SigmaFinite (chartVol g x₀))
  rw [volume_pi, Measure.restrict_pi_pi]
  exact pi_withDensity₀ (fun _ : Fin k ↦ volume.restrict (extChartAt (𝓡 2) x₀).target) fun _ ↦ hae

/-- **Integrals over `S^k` in one chart.** -/
theorem integral_pi_chart (g : Metric S) (x₀ : S) {k : ℕ} {F : (Fin k → S) → ℂ}
    (hF : AEStronglyMeasurable (fun x : Fin k → WithMetric g ↦ F fun j ↦ (x j).ofWithMetric)
      (Measure.pi fun _ ↦ vol g))
    (h0 : ∀ x, (∃ j, x j ∉ (extChartAt (𝓡 2) x₀).source) → F x = 0) :
    ∫ x : Fin k → WithMetric g, F (fun j ↦ (x j).ofWithMetric) ∂(Measure.pi fun _ ↦ vol g) =
      ∫ z in Set.pi univ fun _ : Fin k ↦ (extChartAt (𝓡 2) x₀).target,
        ((∏ j, chartDensity g x₀ (z j) : ℝ) : ℂ) * F fun j ↦ (extChartAt (𝓡 2) x₀).symm (z j) := by
  have hT : MeasurableSet (Set.pi univ fun _ : Fin k ↦ (extChartAt (𝓡 2) x₀).target) :=
    MeasurableSet.univ_pi fun _ ↦ (isOpen_extChartAt_target x₀).measurableSet
  have hp := measurePreserving_pi (fun _ : Fin k ↦ chartVol g x₀)
    (fun _ ↦ (vol g).restrict (chartDom g x₀)) fun _ ↦ measurePreserving_chartInv g x₀
  have hr := Measure.restrict_pi_pi (fun _ : Fin k ↦ vol g) fun _ ↦ chartDom g x₀
  have h1 : ∫ x : Fin k → WithMetric g, F (fun j ↦ (x j).ofWithMetric) ∂(Measure.pi fun _ ↦ vol g) =
      ∫ x in Set.pi univ fun _ : Fin k ↦ chartDom g x₀, F (fun j ↦ (x j).ofWithMetric)
        ∂(Measure.pi fun _ ↦ vol g) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ h0 _ ?_]
    simpa [chartDom] using hx
  rw [h1]
  have hF' := hF.mono_measure (Measure.restrict_le_self
    (s := Set.pi univ fun _ : Fin k ↦ chartDom g x₀))
  rw [hr] at hF' ⊢
  rw [← hp.map_eq] at hF' ⊢
  rw [integral_map hp.measurable.aemeasurable hF', pi_chartVol,
    integral_withDensity_eq_integral_toReal_smul₀]
  · refine setIntegral_congr_fun hT fun z hz ↦ ?_
    have h2 : ∀ j, chartInv g x₀ (z j) = toW g ((extChartAt (𝓡 2) x₀).symm (z j)) := fun j ↦
      chartInv_of_mem g (hz j (mem_univ j))
    simp only [h2, WithMetric.ofWithMetric_toWithMetric, ENNReal.toReal_prod, Complex.real_smul]
    congr 2
    exact Finset.prod_congr rfl fun j _ ↦
      ENNReal.toReal_ofReal (chartDensity_pos g (hz j (mem_univ j))).le
  · have hc : ContinuousOn (fun z : Fin k → E2 ↦ ∏ j, ENNReal.ofReal (chartDensity g x₀ (z j)))
        (Set.pi univ fun _ ↦ (extChartAt (𝓡 2) x₀).target) := by
      have h3 : ContinuousOn (fun z : Fin k → E2 ↦ ENNReal.ofReal (∏ j, chartDensity g x₀ (z j)))
          (Set.pi univ fun _ ↦ (extChartAt (𝓡 2) x₀).target) :=
        ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_finsetProd _ fun j _ ↦
          (continuousOn_chartDensity g x₀).comp (continuous_apply j).continuousOn
            fun z hz ↦ hz j (mem_univ j))
      refine h3.congr fun z hz ↦ ?_
      exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (chartDensity_pos g (hz j (mem_univ j))).le).symm
    exact hc.aemeasurable hT
  · exact Eventually.of_forall fun z ↦ ENNReal.prod_lt_top fun j _ ↦ ENNReal.ofReal_lt_top

end HearSurface
