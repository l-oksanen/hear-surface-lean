module

public import Solution.HearSurface.Wave.KernelContinuity
public import Solution.HearSurface.Wave.PolarTime
public import Solution.HearSurface.KernelOps

/-!
# The integral of a closed path over the times and the vertices

* `pathForm`: the integral over the times `t_j ≥ 0` and the vertices of a product of kernels,
  functions of the vertices, a cutoff of the total time and a further factor.
* `integrable_pathFun`, `norm_pathForm_sub_le`: the integrand is integrable, and the integral
  changes little if the kernel changes little.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The integrand of a closed path** with the times `t_j` and the vertices `x_j`. The vertex
before `j` is `pr j`. -/
def pathFun (h r : ℝ) {n : ℕ} (pr : Fin n → Fin n) (χ : ℝ → ℝ)
    (G : (Fin n → S) → (Fin n → ℝ) → ℂ) (𝒦 : ℝ → S → S → ℂ) (u : Fin n → S → ℂ)
    (x : Fin n → S) (t : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((r ^ 2 * ∑ j, t j : ℝ) : ℂ) / h) * χ (2 * r * ∑ j, t j) * G x t *
    ∏ j, (𝒦 (t j) (x j) (x (pr j)) * u j (x j))

/-- **The integral of a closed path** over the times `t_j ≥ 0` and the vertices. -/
def pathForm (g : Metric S) (h r : ℝ) {n : ℕ} (pr : Fin n → Fin n) (χ : ℝ → ℝ)
    (G : (Fin n → S) → (Fin n → ℝ) → ℂ) (𝒦 : ℝ → S → S → ℂ) (u : Fin n → S → ℂ) : ℂ :=
  ∫ t in Set.pi univ fun _ : Fin n ↦ Ici (0 : ℝ), ∫ x : Fin n → WithMetric g,
    pathFun h r pr χ G 𝒦 u (fun j ↦ (x j).ofWithMetric) t ∂(Measure.pi fun _ ↦ vol g)

section Integrable

variable (g : Metric S) {h r T : ℝ} {n : ℕ} {pr : Fin n → Fin n} {χ : ℝ → ℝ}
  {G : (Fin n → S) → (Fin n → ℝ) → ℂ} {𝒦 𝒦' : ℝ → S → S → ℂ} {u : Fin n → S → ℂ}

/-- The factor of the integrand without the functions `u_j`. -/
def pathCoef (h r : ℝ) (pr : Fin n → Fin n) (χ : ℝ → ℝ)
    (G : (Fin n → S) → (Fin n → ℝ) → ℂ) (𝒦 : ℝ → S → S → ℂ) (q : (Fin n → ℝ) × (Fin n → S)) : ℂ :=
  Complex.exp (Complex.I * ((r ^ 2 * ∑ j, q.1 j : ℝ) : ℂ) / h) * χ (2 * r * ∑ j, q.1 j) *
    G q.2 q.1 * ∏ j, 𝒦 (q.1 j) (q.2 j) (q.2 (pr j))

omit [TopologicalSpace S] [ChartedSpace E2 S] [IsClosedSurface S] in
theorem pathFun_eq (x : Fin n → S) (t : Fin n → ℝ) :
    pathFun h r pr χ G 𝒦 u x t = pathCoef h r pr χ G 𝒦 (t, x) * ∏ j, u j (x j) := by
  rw [pathFun, pathCoef, Finset.prod_mul_distrib]
  ring

omit [ChartedSpace E2 S] [IsClosedSurface S] in
theorem continuous_pathCoef (hχ : Continuous χ)
    (hG : Continuous fun q : (Fin n → ℝ) × (Fin n → S) ↦ G q.2 q.1)
    (h𝒦 : Continuous fun q : ℝ × S × S ↦ 𝒦 q.1 q.2.1 q.2.2) :
    Continuous (pathCoef h r pr χ G 𝒦) := by
  have hs : Continuous fun q : (Fin n → ℝ) × (Fin n → S) ↦ ∑ j, q.1 j := by fun_prop
  refine ((Continuous.mul (by fun_prop) ?_).mul hG).mul (continuous_finsetProd _ fun j _ ↦ ?_)
  · exact Complex.continuous_ofReal.comp (hχ.comp (continuous_const.mul hs))
  · have h1 : Continuous fun q : (Fin n → ℝ) × (Fin n → S) ↦ ((q.1 j, q.2 j, q.2 (pr j)) : ℝ × S × S) :=
      by fun_prop
    exact h𝒦.comp' h1

/-- The total time is at most `2T` on the support of the cutoff, so every time is at most `2T`. -/
theorem time_le (hr : 1 / 2 < r) (hχT : ∀ s, 2 * T < s → χ s = 0) {t : Fin n → ℝ}
    (ht : t ∈ Set.pi univ fun _ : Fin n ↦ Ici (0 : ℝ)) (h0 : χ (2 * r * ∑ j, t j) ≠ 0) (j : Fin n) :
    t j ∈ Icc 0 (2 * T) := by
  have h1 : ∀ i, 0 ≤ t i := fun i ↦ ht i (mem_univ i)
  have h2 : 2 * r * ∑ j, t j ≤ 2 * T := by
    by_contra hlt
    exact h0 (hχT _ (not_le.1 hlt))
  have h3 := Finset.single_le_sum (fun i _ ↦ h1 i) (Finset.mem_univ j)
  have h4 : 0 ≤ ∑ j, t j := Finset.sum_nonneg fun i _ ↦ h1 i
  exact ⟨h1 j, by nlinarith⟩

theorem integrable_prod_vertices
    (hu : ∀ j, MemLp (fun x : WithMetric g ↦ u j x.ofWithMetric) ∞ (vol g)) :
    Integrable (fun x : Fin n → WithMetric g ↦ ∏ j, u j (x j).ofWithMetric)
      (Measure.pi fun _ ↦ vol g) :=
  Integrable.fintype_prod (f := fun j (x : WithMetric g) ↦ u j x.ofWithMetric) fun j ↦
    (hu j).integrable (by simp)

/-- **The integrand is integrable** in the times and the vertices. -/
theorem integrable_pathFun (hr : 1 / 2 < r) (hχ : Continuous χ) (hχT : ∀ s, 2 * T < s → χ s = 0)
    (hG : Continuous fun q : (Fin n → ℝ) × (Fin n → S) ↦ G q.2 q.1)
    (h𝒦 : Continuous fun q : ℝ × S × S ↦ 𝒦 q.1 q.2.1 q.2.2)
    (hu : ∀ j, MemLp (fun x : WithMetric g ↦ u j x.ofWithMetric) ∞ (vol g)) :
    Integrable (fun q : (Fin n → ℝ) × (Fin n → WithMetric g) ↦
      pathFun h r pr χ G 𝒦 u (fun j ↦ (q.2 j).ofWithMetric) q.1)
      ((volume.restrict (Set.pi univ fun _ : Fin n ↦ Ici (0 : ℝ))).prod
        (Measure.pi fun _ ↦ vol g)) := by
  have : SecondCountableTopology (WithMetric g) := secondCountable_withMetric g
  set O : Set (Fin n → ℝ) := Set.pi univ fun _ : Fin n ↦ Ici (0 : ℝ)
  set B : Set (Fin n → ℝ) := Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) (2 * T)
  have hBc : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hO : MeasurableSet O := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  have hcoe : Continuous fun q : (Fin n → ℝ) × (Fin n → WithMetric g) ↦
      ((q.1, fun j ↦ (q.2 j).ofWithMetric) : (Fin n → ℝ) × (Fin n → S)) :=
    continuous_fst.prodMk (continuous_pi fun j ↦ WithMetric.continuous_ofWithMetric.comp
      ((continuous_apply j).comp continuous_snd))
  have ha := (continuous_pathCoef (h := h) (r := r) (pr := pr) hχ hG h𝒦).comp' hcoe
  obtain ⟨C, hC⟩ := (hBc.prod (isCompact_univ (X := Fin n → WithMetric g))
    ).exists_bound_of_continuousOn ha.continuousOn
  have hfin : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBc.measure_lt_top⟩
  have h1 : Integrable (fun q : (Fin n → ℝ) × (Fin n → WithMetric g) ↦
      pathCoef h r pr χ G 𝒦 (q.1, fun j ↦ (q.2 j).ofWithMetric) * ∏ j, u j (q.2 j).ofWithMetric)
      ((volume.restrict B).prod (Measure.pi fun _ ↦ vol g)) := by
    refine Integrable.bdd_mul (c := C) ((integrable_prod_vertices g hu).comp_snd _)
      ha.aestronglyMeasurable ?_
    have : ((volume.restrict B).prod (Measure.pi fun _ : Fin n ↦ vol g)) =
        (volume.prod (Measure.pi fun _ ↦ vol g)).restrict (B ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [this]
    exact ae_restrict_of_forall_mem (hBc.measurableSet.prod MeasurableSet.univ) hC
  simp only [← pathFun_eq] at h1
  have h2 : ∀ q : (Fin n → ℝ) × (Fin n → WithMetric g), q ∈ (O ×ˢ univ) \ (B ×ˢ univ) →
      pathFun h r pr χ G 𝒦 u (fun j ↦ (q.2 j).ofWithMetric) q.1 = 0 := fun q hq ↦ by
    by_cases h0 : χ (2 * r * ∑ j, q.1 j) = 0
    · simp [pathFun, h0]
    · exact absurd ⟨fun j _ ↦ time_le hr hχT hq.1.1 h0 j, mem_univ _⟩ hq.2
  have e : ∀ s : Set (Fin n → ℝ), ((volume.restrict s).prod (Measure.pi fun _ : Fin n ↦ vol g)) =
      (volume.prod (Measure.pi fun _ ↦ vol g)).restrict (s ×ˢ univ) := fun s ↦ by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e] at h1 ⊢
  exact IntegrableOn.of_forall_sdiff_eq_zero h1 (hO.prod MeasurableSet.univ) h2

/-- **The change of the integral under a change of the kernel.** -/
theorem norm_pathForm_sub_le (hr : 1 / 2 < r) (hT : 0 ≤ T) (hχ : Continuous χ)
    (hχT : ∀ s, 2 * T < s → χ s = 0) {Mχ MG a δ : ℝ} (hMχ : ∀ s, |χ s| ≤ Mχ)
    (hG : Continuous fun q : (Fin n → ℝ) × (Fin n → S) ↦ G q.2 q.1) (hMG0 : 0 ≤ MG)
    (hMG : ∀ x t, ‖G x t‖ ≤ MG)
    (h𝒦 : Continuous fun q : ℝ × S × S ↦ 𝒦 q.1 q.2.1 q.2.2)
    (h𝒦' : Continuous fun q : ℝ × S × S ↦ 𝒦' q.1 q.2.1 q.2.2) (hδ0 : 0 ≤ δ) (ha0 : 0 ≤ a)
    (ha : ∀ t ∈ Icc 0 (2 * T), ∀ x y, ‖𝒦 t x y‖ ≤ a) (ha' : ∀ t ∈ Icc 0 (2 * T), ∀ x y, ‖𝒦' t x y‖ ≤ a)
    (hδ : ∀ t ∈ Icc 0 (2 * T), ∀ x y, ‖𝒦 t x y - 𝒦' t x y‖ ≤ δ * a)
    (hu : ∀ j, MemLp (fun x : WithMetric g ↦ u j x.ofWithMetric) ∞ (vol g)) :
    ‖pathForm g h r pr χ G 𝒦 u - pathForm g h r pr χ G 𝒦' u‖ ≤
      Mχ * MG * n * (2 * T) ^ n * δ * a ^ n * ∏ j, ∫ x : WithMetric g, ‖u j x.ofWithMetric‖ ∂(vol g) := by
  have h1 := integrable_pathFun (h := h) (pr := pr) g hr hχ hχT hG h𝒦 hu
  have h2 := integrable_pathFun (h := h) (pr := pr) g hr hχ hχT hG h𝒦' hu
  set O : Set (Fin n → ℝ) := Set.pi univ fun _ : Fin n ↦ Ici (0 : ℝ)
  set B : Set (Fin n → ℝ) := Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) (2 * T)
  have hBc : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hO : MeasurableSet O := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  have hMχ0 : 0 ≤ Mχ := (abs_nonneg _).trans (hMχ 0)
  set N : ℝ := ∏ j, ∫ x : WithMetric g, ‖u j x.ofWithMetric‖ ∂(vol g)
  have hNn : 0 ≤ N := Finset.prod_nonneg fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hUi := integrable_prod_vertices (n := n) g hu
  have hN : ∫ x : Fin n → WithMetric g, ‖∏ j, u j (x j).ofWithMetric‖ ∂(Measure.pi fun _ ↦ vol g) = N := by
    simp only [norm_prod]
    exact integral_fintype_prod_eq_prod fun j (x : WithMetric g) ↦ ‖u j x.ofWithMetric‖
  have e1 : pathForm g h r pr χ G 𝒦 u - pathForm g h r pr χ G 𝒦' u =
      ∫ t in O, (∫ x : Fin n → WithMetric g, pathFun h r pr χ G 𝒦 u (fun j ↦ (x j).ofWithMetric) t
        ∂(Measure.pi fun _ ↦ vol g) - ∫ x : Fin n → WithMetric g,
          pathFun h r pr χ G 𝒦' u (fun j ↦ (x j).ofWithMetric) t ∂(Measure.pi fun _ ↦ vol g)) :=
    (integral_sub h1.integral_prod_left h2.integral_prod_left).symm
  set c : ℝ := Mχ * MG * (n * δ * a ^ n) with hc
  have hc0 : 0 ≤ c := by positivity
  -- the bound of the integrand
  have hpt : ∀ t ∈ O, ∀ x : Fin n → WithMetric g,
      ‖pathFun h r pr χ G 𝒦 u (fun j ↦ (x j).ofWithMetric) t -
        pathFun h r pr χ G 𝒦' u (fun j ↦ (x j).ofWithMetric) t‖ ≤
        B.indicator (fun _ ↦ c) t * ‖∏ j, u j (x j).ofWithMetric‖ := fun t ht x ↦ by
    by_cases h0 : χ (2 * r * ∑ j, t j) = 0
    · have : 0 ≤ B.indicator (fun _ ↦ c) t := indicator_nonneg (fun _ _ ↦ hc0) t
      simp only [pathFun, h0, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, norm_zero]
      positivity
    · have htB : ∀ j, t j ∈ Icc 0 (2 * T) := time_le hr hχT ht h0
      have hB : t ∈ B := fun j _ ↦ htB j
      rw [indicator_of_mem hB, pathFun_eq, pathFun_eq, ← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simp only [pathCoef]
      rw [← mul_sub, norm_mul, norm_mul, norm_mul]
      have h3 := norm_path_prod_sub_prod_le Finset.univ (a := fun _ : Fin n ↦ a) (δ := δ)
        (f := fun j ↦ 𝒦 (t j) (x j).ofWithMetric (x (pr j)).ofWithMetric)
        (g := fun j ↦ 𝒦' (t j) (x j).ofWithMetric (x (pr j)).ofWithMetric)
        (fun j _ ↦ ha _ (htB j) _ _) (fun j _ ↦ ha' _ (htB j) _ _) fun j _ ↦ hδ _ (htB j) _ _
      simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_const] at h3
      have h4 : ‖Complex.exp (Complex.I * ((r ^ 2 * ∑ j, t j : ℝ) : ℂ) / h)‖ = 1 := by
        have : Complex.I * ((r ^ 2 * ∑ j, t j : ℝ) : ℂ) / h =
            (((r ^ 2 * ∑ j, t j) / h : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h4, one_mul, Complex.norm_real, hc]
      exact mul_le_mul (mul_le_mul (hMχ _) (hMG _ _) (norm_nonneg _) hMχ0) h3 (norm_nonneg _)
        (by positivity)
  have hinner : ∀ᵐ t ∂(volume.restrict O),
      ‖∫ x : Fin n → WithMetric g, pathFun h r pr χ G 𝒦 u (fun j ↦ (x j).ofWithMetric) t
        ∂(Measure.pi fun _ ↦ vol g) - ∫ x : Fin n → WithMetric g,
          pathFun h r pr χ G 𝒦' u (fun j ↦ (x j).ofWithMetric) t ∂(Measure.pi fun _ ↦ vol g)‖ ≤
        B.indicator (fun _ ↦ c * N) t := by
    filter_upwards [h1.prod_right_ae, h2.prod_right_ae, ae_restrict_mem hO] with t h1t h2t ht
    rw [← integral_sub h1t h2t]
    refine (norm_integral_le_of_norm_le (hUi.norm.const_mul _)
      (Eventually.of_forall (hpt t ht))).trans_eq ?_
    rw [integral_const_mul, hN]
    by_cases hB : t ∈ B <;> simp [hB]
  rw [e1]
  have hBO : B ⊆ O := pi_mono fun _ _ ↦ Icc_subset_Ici_self
  have hBi : Integrable (B.indicator fun _ ↦ c * N) (volume.restrict O) :=
    ((integrable_indicator_iff hBc.measurableSet).2 (integrableOn_const hBc.measure_lt_top.ne)).restrict
  refine (norm_integral_le_of_norm_le hBi hinner).trans_eq ?_
  rw [setIntegral_indicator hBc.measurableSet, inter_eq_right.2 hBO, setIntegral_const, smul_eq_mul]
  have hvol : volume.real B = (2 * T) ^ n := by
    simp only [Measure.real, B, volume_pi_pi, Real.volume_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, sub_zero, ENNReal.toReal_pow]
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [hvol, hc]
  ring

end Integrable

end HearSurface
