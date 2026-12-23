module

public import Solution.HearSurface.Wave.PathForm
public import Solution.HearSurface.Wave.Paths

/-!
# The integral of a closed path in one chart

`pathForm_chart_eq`: for the approximate propagator and functions that are localized in one chart,
the integral of a closed path is a sum of oscillatory integrals over the coordinates of the
vertices, the momenta and the vectors `v_j` with `t_j = |v_j|²`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric
attribute [local instance] secondCountable_withMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A product of sums of integrals is a sum of integrals over the product. -/
theorem prod_sum_integral {n : ℕ} (s : Finset ℕ) (f : Fin n → ℕ → E2 → ℂ) :
    ∏ j, ∑ l ∈ s, ∫ ξ, f j l ξ =
      ∑ l ∈ Fintype.piFinset fun _ : Fin n ↦ s, ∫ ξ : Fin n → E2, ∏ j, f j (l j) (ξ j) := by
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun l _ ↦ (integral_fintype_prod_volume_eq_prod fun j ↦ f j (l j)).symm

/-- The integrand of the path in the chart, for fixed vertices and times. -/
theorem pathFun_chart_eq (g : Metric S) {h r : ℝ} {n : ℕ} (pr : Fin n → Fin n) {χ : ℝ → ℝ}
    {G : (Fin n → S) → (Fin n → ℝ) → ℂ} {ψ : ℝ → ℝ} {Ξ : ℝ → ℂ} (hΞ : ContDiff ℝ ∞ Ξ) (J : ℕ)
    (p : S) (hψ : ∀ x y, ψ (gdist g x y) ≠ 0 → gdist g x y < injRad g) {φ φ' : Fin n → E2 → ℝ}
    (hφφ' : ∀ j z, φ j z ≠ 0 → φ' j z = 1) {cut : PathVar n → ℂ} (u : Fin n → S → ℂ) {z : Fin n → E2}
    (hz : ∀ j, z j ∈ (extChartAt (𝓡 2) p).target) (v : Fin n → E2)
    (hcut : ∀ ξ, cut (z, ξ, v) = χ (2 * r * ∑ j, ‖v j‖ ^ 2) *
      G (fun j ↦ (extChartAt (𝓡 2) p).symm (z j)) (fun j ↦ ‖v j‖ ^ 2)) :
    ((∏ j, chartDensity g p (z j) : ℝ) : ℂ) *
      pathFun h r pr χ G (fun t ↦ approxKernel g h (propFn Ξ h t) ψ J)
        (fun j x ↦ ((chartFn p (φ j) x : ℝ) : ℂ) * u j x) (fun j ↦ (extChartAt (𝓡 2) p).symm (z j))
        (fun j ↦ ‖v j‖ ^ 2) =
      ((((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) : ℂ) ^ n *
        ∑ l ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.range (J + 1), ∫ ξ : Fin n → E2,
          (∏ j, localize p (φ' j) (u j) (z j)) *
            (oscPhase (chartPhase g p pr ∅ r 0) h (z, ξ, v) *
              chartAmp g h Ξ ψ p pr l φ cut (z, ξ, v)) := by
  set P : Fin n → S := fun j ↦ (extChartAt (𝓡 2) p).symm (z j)
  have hK : ∀ j, approxKernel g h (propFn Ξ h (‖v j‖ ^ 2)) ψ J (P j) (P (pr j)) =
      (((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) * ∑ l ∈ Finset.range (J + 1), ∫ ξ : E2,
        Complex.exp (Complex.I * ((⟪normalCoordChart g p (z j, z (pr j)), ξ⟫_ℝ -
          ‖v j‖ ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) / h) *
          (propSpatial g ψ l (P j) (P (pr j)) * propSymbol h Ξ l (‖v j‖ ^ 2, ξ)) := fun j ↦ by
    refine approxKernel_propFn_eq g hΞ ψ J _ _ _ _ fun h0 ↦ ?_
    exact norm_normalCoordChart' g p (hz j) (hz (pr j)) (hψ _ _ h0)
  rw [pathFun]
  simp only [hK]
  have hcf : ∀ j, chartFn p (φ j) (P j) = φ j (z j) := fun j ↦ chartFn_symm (hz j)
  simp only [hcf]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, prod_sum_integral]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show ∀ a b c d e : ℂ, a * (b * (c * d * e)) = c * (a * b * e * d) from fun a b c d e ↦ by ring]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [chartAmp, hcut, oscPhase, chartPhase, Finset.sum_empty, add_zero, inCharts₂]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib (f := fun j ↦ Complex.exp _),
    ← Complex.exp_sum]
  have h1 : ∀ j, localize p (φ' j) (u j) (z j) * (φ j (z j) : ℂ) = (φ j (z j) : ℂ) * u j (P j) :=
    fun j ↦ by
      by_cases h0 : φ j (z j) = 0
      · simp [h0]
      · rw [localize, hφφ' j _ h0]; simp only [inChart, Complex.ofReal_one, one_mul]; ring
  have h2 : (∏ j, localize p (φ' j) (u j) (z j)) * ∏ j, (chartDensity g p (z j) : ℂ) * (φ j (z j) : ℂ) =
      ((∏ j, chartDensity g p (z j) : ℝ) : ℂ) * ∏ j, (φ j (z j) : ℂ) * u j (P j) := by
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by linear_combination (chartDensity g p (z j) : ℂ) * h1 j
  have h3 : Complex.exp (Complex.I * ((∑ j, (⟪normalCoordChart g p (z j, z (pr j)), ξ j⟫_ℝ +
      ‖v j‖ ^ 2 * (r ^ 2 - ‖ξ j‖ ^ 2)) : ℝ) : ℂ) / h) =
      Complex.exp (Complex.I * ((r ^ 2 * ∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) / h) *
        Complex.exp (∑ j, Complex.I * ((⟪normalCoordChart g p (z j, z (pr j)), ξ j⟫_ℝ -
          ‖v j‖ ^ 2 * ‖ξ j‖ ^ 2 : ℝ) : ℂ) / h) := by
    rw [← Complex.exp_add]
    congr 1
    rw [← Finset.sum_div, ← Finset.mul_sum, ← add_div, ← mul_add]
    congr 2
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h3, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.prod_mul_distrib] at h2 ⊢
  linear_combination (-(Complex.exp (Complex.I * ((r ^ 2 * ∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) / h) *
    Complex.exp (∑ j, Complex.I * ((⟪normalCoordChart g p (z j, z (pr j)), ξ j⟫_ℝ -
      ‖v j‖ ^ 2 * ‖ξ j‖ ^ 2 : ℝ) : ℂ) / h) * χ (2 * r * ∑ j, ‖v j‖ ^ 2) *
    G P (fun j ↦ ‖v j‖ ^ 2) * ((∏ j, propSpatial g ψ (l j) (P j) (P (pr j))) *
      ∏ j, propSymbol h Ξ (l j) (‖v j‖ ^ 2, ξ j)))) * h2

/-- **The integral of a closed path in one chart** as a sum of oscillatory integrals. -/
theorem pathForm_chart_eq (g : Metric S) {h r T : ℝ} (hr : 1 / 2 < r) {n : ℕ} (pr : Fin n → Fin n)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχT : ∀ s, 2 * T < s → χ s = 0)
    {G : (Fin n → S) → (Fin n → ℝ) → ℂ}
    (hG : Continuous fun q : (Fin n → ℝ) × (Fin n → S) ↦ G q.2 q.1) {ψ : ℝ → ℝ} {Ξ : ℝ → ℂ}
    (hΞ : ContDiff ℝ ∞ Ξ) (J : ℕ)
    (h𝒦 : Continuous fun q : ℝ × S × S ↦ approxKernel g h (propFn Ξ h q.1) ψ J q.2.1 q.2.2)
    (p : S) (hψ : ∀ x y, ψ (gdist g x y) ≠ 0 → gdist g x y < injRad g) {φ φ' : Fin n → E2 → ℝ}
    (hφ : ∀ j, Continuous (φ j)) (hφc : ∀ j, HasCompactSupport (φ j))
    (hφt : ∀ j, tsupport (φ j) ⊆ (extChartAt (𝓡 2) p).target)
    (hφφ' : ∀ j z, φ j z ≠ 0 → φ' j z = 1) {cut : PathVar n → ℂ} {u : Fin n → S → ℂ}
    (hcut : ∀ z ξ v, (∀ j, z j ∈ (extChartAt (𝓡 2) p).target) → cut (z, ξ, v) =
      χ (2 * r * ∑ j, ‖v j‖ ^ 2) * G (fun j ↦ (extChartAt (𝓡 2) p).symm (z j)) (fun j ↦ ‖v j‖ ^ 2))
    (hu : ∀ j, MemLp (fun x : WithMetric g ↦ u j x.ofWithMetric) ∞ (vol g))
    (hL : ∀ j, Integrable (localize p (φ' j) (u j)))
    (hamp : ∀ l : Fin n → ℕ, Continuous (fun y ↦ oscPhase (chartPhase g p pr ∅ r 0) h y *
      chartAmp g h Ξ ψ p pr l φ cut y) ∧ HasCompactSupport (fun y ↦
        oscPhase (chartPhase g p pr ∅ r 0) h y * chartAmp g h Ξ ψ p pr l φ cut y)) :
    pathForm g h r pr χ G (fun t ↦ approxKernel g h (propFn Ξ h t) ψ J)
      (fun j x ↦ ((chartFn p (φ j) x : ℝ) : ℂ) * u j x) =
      ((Real.pi⁻¹ ^ n : ℝ) : ℂ) * ((((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) : ℂ) ^ n *
        ∑ l ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.range (J + 1), ∫ y : PathVar n,
          (∏ j, localize p (φ' j) (u j) (y.1 j)) *
            (oscPhase (chartPhase g p pr ∅ r 0) h y * chartAmp g h Ξ ψ p pr l φ cut y) := by
  set T' := (extChartAt (𝓡 2) p).target
  set u' : Fin n → S → ℂ := fun j x ↦ ((chartFn p (φ j) x : ℝ) : ℂ) * u j x with hu'
  set O : Set (Fin n → ℝ) := Set.pi univ fun _ : Fin n ↦ Ici (0 : ℝ)
  set W : (Fin n → ℕ) → PathVar n → ℂ := fun l y ↦ oscPhase (chartPhase g p pr ∅ r 0) h y *
    chartAmp g h Ξ ψ p pr l φ cut y with hW
  set M : (Fin n → E2) → ℂ := fun z ↦ ∏ j, localize p (φ' j) (u j) (z j)
  set c0 : ℂ := ((((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) : ℂ) ^ n
  have hcf : ∀ j, Continuous (chartFn p (φ j)) := fun j ↦ continuous_chartFn (hφ j) (hφc j) (hφt j)
  have hu'm : ∀ j, MemLp (fun x : WithMetric g ↦ u' j x.ofWithMetric) ∞ (vol g) := fun j ↦ by
    obtain ⟨B, hB⟩ := (hφc j).exists_bound_of_continuous (hφ j)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hc1 : Continuous fun x : WithMetric g ↦ ((chartFn p (φ j) x.ofWithMetric : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((hcf j).comp WithMetric.continuous_ofWithMetric)
    refine (hu j).of_le_mul (c := B) (hc1.aestronglyMeasurable.mul (hu j).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [hu']
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (norm_chartFn_le hB0 (hB) _) (norm_nonneg _)
  have hint := integrable_pathFun (h := h) (pr := pr)
    (𝒦 := fun t ↦ approxKernel g h (propFn Ξ h t) ψ J) g hr hχ hχT hG h𝒦 hu'm
  -- the integral over the vertices in the chart
  have h1 : ∀ v : Fin n → E2, ∫ x : Fin n → WithMetric g,
      pathFun h r pr χ G (fun t ↦ approxKernel g h (propFn Ξ h t) ψ J) u'
        (fun j ↦ (x j).ofWithMetric) (fun j ↦ ‖v j‖ ^ 2) ∂(Measure.pi fun _ ↦ vol g) =
      ∫ z, ∫ ξ, c0 * ∑ l ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.range (J + 1),
        M z * W l (z, ξ, v) := fun v ↦ by
    have hmeas : AEStronglyMeasurable (fun x : Fin n → WithMetric g ↦
        pathFun h r pr χ G (fun t ↦ approxKernel g h (propFn Ξ h t) ψ J) u'
          (fun j ↦ (x j).ofWithMetric) (fun j ↦ ‖v j‖ ^ 2)) (Measure.pi fun _ ↦ vol g) := by
      simp only [pathFun_eq]
      refine AEStronglyMeasurable.mul ?_ (integrable_prod_vertices g hu'm).aestronglyMeasurable
      have h2 := continuous_pathCoef (h := h) (r := r) (pr := pr)
        (𝒦 := fun t ↦ approxKernel g h (propFn Ξ h t) ψ J) hχ hG h𝒦
      have h3 : Continuous fun x : Fin n → WithMetric g ↦
          (((fun j ↦ ‖v j‖ ^ 2), fun j ↦ (x j).ofWithMetric) : (Fin n → ℝ) × (Fin n → S)) :=
        continuous_const.prodMk (continuous_pi fun j ↦ WithMetric.continuous_ofWithMetric.comp
          (continuous_apply j))
      exact (h2.comp' h3).aestronglyMeasurable
    rw [integral_pi_chart g p (F := fun x ↦ pathFun h r pr χ G
      (fun t ↦ approxKernel g h (propFn Ξ h t) ψ J) u' x (fun j ↦ ‖v j‖ ^ 2)) hmeas]
    · rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦
        (isOpen_extChartAt_target p).measurableSet)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ Set.pi univ fun _ : Fin n ↦ (extChartAt (𝓡 2) p).target
      · have hz' : ∀ j, z j ∈ (extChartAt (𝓡 2) p).target := fun j ↦ hz j (mem_univ j)
        simp only [indicator_of_mem hz]
        rw [pathFun_chart_eq g pr hΞ J p hψ hφφ' u hz' v fun ξ ↦ hcut z ξ v hz', integral_const_mul]
        congr 1
        rw [integral_finsetSum _ fun l _ ↦ ?_]
        refine Integrable.const_mul ?_ _
        have hc1 : Continuous fun ξ : Fin n → E2 ↦ ((z, ξ, v) : PathVar n) := by fun_prop
        refine ((hamp l).1.comp' hc1).integrable_of_hasCompactSupport (HasCompactSupport.intro
          ((hamp l).2.image (f := fun y : PathVar n ↦ y.2.1) (by fun_prop)) fun ξ hξ ↦ ?_)
        exact image_eq_zero_of_notMem_tsupport (f := W l) (x := (z, ξ, v))
          fun h ↦ hξ ⟨(z, ξ, v), h, rfl⟩
      · simp only [indicator_of_notMem hz]
        obtain ⟨j, hj⟩ : ∃ j, z j ∉ (extChartAt (𝓡 2) p).target := by simpa using hz
        have h0 : ∀ l ξ, W l (z, ξ, v) = 0 := fun l ξ ↦ by
          simp only [hW, chartAmp]
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
            rw [image_eq_zero_of_notMem_tsupport fun h ↦ hj (hφt j h)]; simp), mul_zero, mul_zero]
        simp [h0]
    · rintro x ⟨j, hj⟩
      rw [pathFun, Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
      have : chartFn p (φ j) (x j) = 0 := indicator_of_notMem (by rwa [extChartAt_source] at hj) _
      simp [hu', this]
  rw [pathForm, integral_orthant_eq n _ hint.integral_prod_left.aestronglyMeasurable]
  simp only [h1]
  have hWi : ∀ l, Integrable (fun y : PathVar n ↦ M y.1 * W l y) := fun l ↦ by
    have hloc : LocallyIntegrable (fun y : PathVar n ↦ M y.1) := by
      have := locallyIntegrable_prod_fst (Y := (Fin n → E2) × (Fin n → E2)) (ν := volume)
        Finset.univ (F := fun j ↦ localize p (φ' j) (u j)) (μ := volume) fun j _ ↦ hL j
      exact this
    exact integrable_mul_of_tsupport (hamp l).2 hloc (hamp l).1 subset_rfl
  have hsum : Integrable (fun y : PathVar n ↦
      c0 * ∑ l ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.range (J + 1), M y.1 * W l y) :=
    (integrable_finsetSum _ fun l _ ↦ hWi l).const_mul c0
  have h4 := integral_prod_three (X := Fin n → E2) (Y := Fin n → E2) (V := Fin n → E2) hsum
  rw [← h4, integral_const_mul]
  have h5 := integral_finsetSum (μ := (volume : Measure (PathVar n)))
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (J + 1)) fun l _ ↦ hWi l
  refine (congrArg (fun a : ℂ ↦ (Real.pi⁻¹ ^ n : ℝ) • (c0 * a)) h5).trans ?_
  rw [Complex.real_smul]
  push_cast
  ring

end HearSurface
