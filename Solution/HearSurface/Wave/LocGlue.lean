module

public import Solution.HearSurface.Wave.LocSetup

/-!
# The wave coefficients as integrals of closed paths

* `timeForm`: the integral over `r ∈ ℛ` of the integral of a closed path with the density (38).
* `locForm_eq_sum_timeForm`, `integral_cycleJ_eq_sum_timeForm`: the localized forms and the integrals
  of Lemma 36 are averages of these integrals over the orderings of the arguments.
* `exists_timeForm_le`: the integrals of closed paths without stationary points are `O(h^L)`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### Changes of the order of integration -/

section Fubini

variable (g : Metric S) {n : ℕ} {Φ : ℝ × (Fin n → ℝ) × (Fin n → S) → ℂ} {T : ℝ}
  {u : Fin n → S → ℂ}

theorem measurableSet_orthant (n : ℕ) : MeasurableSet (orthant n) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici

theorem integrable_triple (hΦ : Continuous Φ)
    (hT : ∀ r ∈ waveR, ∀ t ∈ orthant n, ∀ x, Φ (r, t, x) ≠ 0 → ∀ j, t j ∈ Icc 0 T)
    (hu : ∀ j, MemLp (fun x : WithMetric g ↦ u j x.ofWithMetric) ∞ (vol g)) :
    Integrable (fun q : ℝ × (Fin n → ℝ) × (Fin n → WithMetric g) ↦
      Φ (q.1, q.2.1, fun j ↦ (q.2.2 j).ofWithMetric) * ∏ j, u j (q.2.2 j).ofWithMetric)
      ((volume.restrict waveR).prod ((volume.restrict (orthant n)).prod
        (Measure.pi fun _ ↦ vol g))) := by
  have : SecondCountableTopology (WithMetric g) := secondCountable_withMetric g
  set B : Set (Fin n → ℝ) := Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) T
  set R : Set ℝ := closure waveR
  have hRc : IsCompact R := (Metric.isBounded_Ioo _ _).isCompact_closure
  have hBc : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcoe : Continuous fun q : ℝ × (Fin n → ℝ) × (Fin n → WithMetric g) ↦
      ((q.1, q.2.1, fun j ↦ (q.2.2 j).ofWithMetric) : ℝ × (Fin n → ℝ) × (Fin n → S)) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_pi fun j ↦ WithMetric.continuous_ofWithMetric.comp
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))))
  have ha := hΦ.comp' hcoe
  obtain ⟨C, hC⟩ := (hRc.prod (hBc.prod (isCompact_univ (X := Fin n → WithMetric g)))
    ).exists_bound_of_continuousOn ha.continuousOn
  have e : ∀ (R : Set ℝ) (s : Set (Fin n → ℝ)), ((volume.restrict R).prod ((volume.restrict s).prod
      (Measure.pi fun _ : Fin n ↦ vol g))) = (volume.prod (volume.prod
        (Measure.pi fun _ : Fin n ↦ vol g))).restrict (R ×ˢ (s ×ˢ univ)) := fun R s ↦ by
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
  have hfR : IsFiniteMeasure (volume.restrict R) := ⟨by simpa using hRc.measure_lt_top⟩
  have hfin : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBc.measure_lt_top⟩
  have h1 : Integrable (fun q : ℝ × (Fin n → ℝ) × (Fin n → WithMetric g) ↦
      Φ (q.1, q.2.1, fun j ↦ (q.2.2 j).ofWithMetric) * ∏ j, u j (q.2.2 j).ofWithMetric)
      ((volume.restrict R).prod ((volume.restrict B).prod (Measure.pi fun _ ↦ vol g))) := by
    refine Integrable.bdd_mul (c := C) (((integrable_prod_vertices g hu).comp_snd _).comp_snd _)
      ha.aestronglyMeasurable ?_
    rw [e]
    exact ae_restrict_of_forall_mem (hRc.measurableSet.prod
      (hBc.measurableSet.prod MeasurableSet.univ)) hC
  have h2 : ∀ q : ℝ × (Fin n → ℝ) × (Fin n → WithMetric g),
      q ∈ (waveR ×ˢ (orthant n ×ˢ univ)) \ (waveR ×ˢ (B ×ˢ univ)) →
      Φ (q.1, q.2.1, fun j ↦ (q.2.2 j).ofWithMetric) * ∏ j, u j (q.2.2 j).ofWithMetric = 0 :=
    fun q hq ↦ by
      by_cases h0 : Φ (q.1, q.2.1, fun j ↦ (q.2.2 j).ofWithMetric) = 0
      · rw [h0, zero_mul]
      · exact absurd ⟨hq.1.1, fun j _ ↦ hT _ hq.1.1 _ hq.1.2.1 _ h0 j, mem_univ _⟩ hq.2
  rw [e] at h1 ⊢
  have h3 := IntegrableOn.mono_set h1 (prod_mono_left (t := B ×ˢ (univ : Set (Fin n → WithMetric g)))
    (subset_closure (s := waveR)))
  exact IntegrableOn.of_forall_sdiff_eq_zero h3
    (isOpen_Ioo.measurableSet.prod ((measurableSet_orthant n).prod MeasurableSet.univ)) h2

/-- **The change of the order of integration** in the localized forms. -/
theorem integral_triple_swap (hΦ : Continuous Φ)
    (hT : ∀ r ∈ waveR, ∀ t ∈ orthant n, ∀ x, Φ (r, t, x) ≠ 0 → ∀ j, t j ∈ Icc 0 T)
    (hu : ∀ j, MemLp (fun x : WithMetric g ↦ u j x.ofWithMetric) ∞ (vol g)) :
    ∫ x : Fin n → WithMetric g, (∫ r in waveR, ∫ t in orthant n,
      Φ (r, t, fun j ↦ (x j).ofWithMetric)) * ∏ j, u j (x j).ofWithMetric
        ∂(Measure.pi fun _ ↦ vol g) =
    ∫ r in waveR, ∫ t in orthant n, ∫ x : Fin n → WithMetric g,
      Φ (r, t, fun j ↦ (x j).ofWithMetric) * ∏ j, u j (x j).ofWithMetric
        ∂(Measure.pi fun _ ↦ vol g) := by
  have h := integrable_triple g hΦ hT hu
  set m : Measure (Fin n → WithMetric g) := Measure.pi fun _ ↦ vol g
  set F : ℝ × (Fin n → ℝ) × (Fin n → WithMetric g) → ℂ := fun q ↦
    Φ (q.1, q.2.1, fun j ↦ (q.2.2 j).ofWithMetric) * ∏ j, u j (q.2.2 j).ofWithMetric with hF
  have h1 : ∫ q, F q ∂((volume.restrict waveR).prod ((volume.restrict (orthant n)).prod m)) =
      ∫ r in waveR, ∫ t in orthant n, ∫ x, F (r, t, x) ∂m := by
    rw [integral_prod _ h]
    refine integral_congr_ae ?_
    filter_upwards [h.prod_right_ae] with r hr
    exact integral_prod _ hr
  have hmp := measurePreserving_prodAssoc (volume.restrict waveR) (volume.restrict (orthant n)) m
  have h2 : Integrable (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → WithMetric g) ↦
      F (q.1.1, q.1.2, q.2)) (((volume.restrict waveR).prod (volume.restrict (orthant n))).prod m) :=
    hmp.integrable_comp_of_integrable h
  have h3 : ∫ q, F q ∂((volume.restrict waveR).prod ((volume.restrict (orthant n)).prod m)) =
      ∫ q : (ℝ × (Fin n → ℝ)) × (Fin n → WithMetric g), F (q.1.1, q.1.2, q.2)
        ∂(((volume.restrict waveR).prod (volume.restrict (orthant n))).prod m) :=
    (hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding F).symm
  rw [show (∫ r in waveR, ∫ t in orthant n, ∫ x : Fin n → WithMetric g,
      Φ (r, t, fun j ↦ (x j).ofWithMetric) * ∏ j, u j (x j).ofWithMetric ∂m) =
      ∫ r in waveR, ∫ t in orthant n, ∫ x, F (r, t, x) ∂m from rfl, ← h1, h3,
    integral_prod_symm _ h2]
  refine integral_congr_ae ?_
  filter_upwards [h2.prod_left_ae] with x hx
  simp only [hF] at hx ⊢
  rw [integral_mul_const]
  by_cases h0 : ∏ j, u j (x j).ofWithMetric = 0
  · rw [h0, mul_zero, mul_zero]
  · congr 1
    have h4 : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ Φ (q.1, q.2, fun j ↦ (x j).ofWithMetric))
        ((volume.restrict waveR).prod (volume.restrict (orthant n))) := by
      have := hx.mul_const (∏ j, u j (x j).ofWithMetric)⁻¹
      refine this.congr (Eventually.of_forall fun q ↦ ?_)
      change Φ _ * _ * _ = _
      rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
    rw [integral_prod _ h4]

end Fubini

/-! ### The integrals of closed paths with the density (38) -/

/-- The factor of the density (38) that does not depend on the times. -/
def waveCoef (wt : WaveTest) (k : ℕ) (h r : ℝ) : ℂ :=
  2 * (-1) ^ k * (-Complex.I) ^ (k - 1) / k * ((h ^ ((3 / 2 : ℝ) - k) : ℝ) : ℂ) *
    Complex.exp (-(Complex.I * r * wt.T / h)) * (r : ℂ) ^ (2 * k) *
    (-Complex.I * wt.T * wt.weight r + h * deriv wt.weight r)

theorem continuous_waveCoef (wt : WaveTest) (k : ℕ) (h : ℝ) : Continuous (waveCoef wt k h) := by
  have h1 := wt.smooth.continuous
  have h2 := wt.smooth.continuous_deriv (by simp)
  unfold waveCoef
  fun_prop

theorem exists_waveCoef_le (wt : WaveTest) (k : ℕ) : ∃ C ≥ (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ r ∈ waveR, ‖waveCoef wt k h r‖ ≤ C * h ^ ((3 / 2 : ℝ) - k) := by
  obtain ⟨M₀, hM₀⟩ := wt.hasCompactSupport.exists_bound_of_continuous wt.smooth.continuous
  obtain ⟨M₁, hM₁⟩ := wt.hasCompactSupport.deriv.exists_bound_of_continuous
    (wt.smooth.continuous_deriv (by simp))
  have hT := wt.T_pos
  have h0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have h1 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  set c : ℝ := ‖(2 * (-1) ^ k * (-Complex.I) ^ (k - 1) / k : ℂ)‖
  refine ⟨c * (wt.T * M₀ + M₁), by positivity, fun h hh hh1 r hr ↦ ?_⟩
  obtain ⟨hr0, hr1⟩ := waveR_bounds hr
  have e1 : ‖Complex.exp (-(Complex.I * r * wt.T / h))‖ = 1 := by
    rw [show -(Complex.I * r * wt.T / h) = ((-(r * wt.T / h) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have e2 : ‖(r : ℂ) ^ (2 * k)‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact pow_le_one₀ (by linarith) hr1.le
  have e3 : ‖(-Complex.I * wt.T * wt.weight r + h * deriv wt.weight r : ℂ)‖ ≤ wt.T * M₀ + M₁ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
      gcongr
      exact hM₀ r
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
      have h2 : ‖((deriv wt.weight r : ℝ) : ℂ)‖ ≤ M₁ := by rw [Complex.norm_real]; exact hM₁ r
      exact (mul_le_mul hh1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hp : 0 ≤ h ^ ((3 / 2 : ℝ) - k) := by positivity
  rw [waveCoef, norm_mul, norm_mul, norm_mul, norm_mul, e1, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hp]
  calc c * h ^ ((3 / 2 : ℝ) - k) * ‖(r : ℂ) ^ (2 * k)‖ * _
      ≤ c * h ^ ((3 / 2 : ℝ) - k) * 1 * (wt.T * M₀ + M₁) := by gcongr
    _ = _ := by ring

/-- **The integral over `r ∈ ℛ` of the integrals of closed paths**, with the density (38) and a
further factor `G`. -/
def timeForm (wt : WaveTest) (χT Ξ : ℝ → ℝ) (β : Metric S) (h : ℝ) {k : ℕ}
    (G : (Fin k → S) → (Fin k → ℝ) → ℂ) (u : Fin k → S → ℂ) : ℂ :=
  ∫ r in waveR, waveCoef wt k h r * pathForm β h r prevIdx χT G (propKernel β h Ξ) u

section Glue

variable (wt : WaveTest) {χT Ξ : ℝ → ℝ} (hχ : IsTimeCutoff wt.T χT) (hΞ : IsInternalCutoff Ξ)
  (β : Metric S) {h : ℝ} (hh : 0 < h) {k : ℕ} {G G' : (Fin k → S) → (Fin k → ℝ) → ℂ}
  (hG : Continuous fun q : (Fin k → ℝ) × (Fin k → S) ↦ G q.2 q.1)
  (hG' : Continuous fun q : (Fin k → ℝ) × (Fin k → S) ↦ G' q.2 q.1) {u : Fin k → S → ℂ}
  (hu : ∀ j, MemLp (fun x : WithMetric β ↦ u j x.ofWithMetric) ∞ (vol β))

omit [TopologicalSpace S] [ChartedSpace E2 S] [IsClosedSurface S] in
theorem waveDensity_mul (r : ℝ) (t : Fin k → ℝ) (z c : ℂ) :
    waveDensity wt χT k h r t * (z * c) = waveCoef wt k h r *
      (Complex.exp (Complex.I * ((r ^ 2 * ∑ j, t j : ℝ) : ℂ) / h) * χT (2 * r * ∑ j, t j) *
        z * c) := by
  have e : Complex.exp (Complex.I * ((∑ j, t j) * r ^ 2 - r * wt.T) / h) =
      Complex.exp (-(Complex.I * r * wt.T / h)) *
        Complex.exp (Complex.I * ((r ^ 2 * ∑ j, t j : ℝ) : ℂ) / h) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [waveDensity, waveCoef, e]
  ring

include hχ in
theorem IsTimeCutoff.eq_zero_of_lt {s : ℝ} (hs : 2 * wt.T < s) : χT s = 0 := by
  by_contra h0
  exact absurd (hχ.tsupport_subset (subset_tsupport _ h0)).2 (not_lt.2 hs.le)

include hΞ hh in
theorem continuous_propKernel :
    Continuous fun q : ℝ × S × S ↦ propKernel β h Ξ q.1 q.2.1 q.2.2 :=
  continuous_kerP_propFn β hh hΞ.eq_zero

/-- The integrand of `timeForm` without the arguments `u_j`. -/
def timeIntegrand (χT Ξ : ℝ → ℝ) (β : Metric S) (h : ℝ) (G : (Fin k → S) → (Fin k → ℝ) → ℂ)
    (q : ℝ × (Fin k → ℝ) × (Fin k → S)) : ℂ :=
  waveCoef wt k h q.1 * pathCoef h q.1 prevIdx χT G (propKernel β h Ξ) q.2

include hχ hΞ hh hG in
theorem continuous_timeIntegrand : Continuous (timeIntegrand wt χT Ξ β h G) := by
  have hs : Continuous fun q : ℝ × (Fin k → ℝ) × (Fin k → S) ↦ ∑ j, q.2.1 j := by fun_prop
  refine ((continuous_waveCoef wt k h).comp continuous_fst).mul ?_
  unfold pathCoef
  refine ((Continuous.mul (by fun_prop) ?_).mul (hG.comp' continuous_snd)).mul
    (continuous_finsetProd _ fun j _ ↦ ?_)
  · exact Complex.continuous_ofReal.comp
      (hχ.smooth.continuous.comp ((continuous_const.mul continuous_fst).mul hs))
  · have h1 : Continuous fun q : ℝ × (Fin k → ℝ) × (Fin k → S) ↦
        ((q.2.1 j, q.2.2 j, q.2.2 (prevIdx j)) : ℝ × S × S) := by fun_prop
    exact (continuous_propKernel hΞ β hh).comp' h1

include hχ in
theorem timeIntegrand_time : ∀ r ∈ waveR, ∀ t ∈ orthant k, ∀ x,
    timeIntegrand wt χT Ξ β h G (r, t, x) ≠ 0 → ∀ j, t j ∈ Icc 0 (2 * wt.T) := by
  intro r hr t ht x h0
  refine time_le (χ := χT) (waveR_bounds hr).1 (fun s hs ↦ hχ.eq_zero_of_lt wt hs) ht fun h1 ↦ h0 ?_
  simp [timeIntegrand, pathCoef, h1]

theorem timeForm_eq : timeForm wt χT Ξ β h G u = ∫ r in waveR, ∫ t in orthant k,
    ∫ x : Fin k → WithMetric β, timeIntegrand wt χT Ξ β h G (r, t, fun j ↦ (x j).ofWithMetric) *
      ∏ j, u j (x j).ofWithMetric ∂(Measure.pi fun _ ↦ vol β) := by
  unfold timeForm pathForm timeIntegrand orthant
  simp only [pathFun_eq, mul_assoc, integral_const_mul]

include hχ hΞ hh hG hu in
/-- The integral over the times and the vertices is integrable in `r`. -/
theorem integrable_timeForm : Integrable (fun r ↦ ∫ t in orthant k, ∫ x : Fin k → WithMetric β,
    timeIntegrand wt χT Ξ β h G (r, t, fun j ↦ (x j).ofWithMetric) *
      ∏ j, u j (x j).ofWithMetric ∂(Measure.pi fun _ ↦ vol β)) (volume.restrict waveR) := by
  have h1 := integrable_triple β (continuous_timeIntegrand wt hχ hΞ β hh hG)
    (timeIntegrand_time wt hχ β) hu
  refine h1.integral_prod_left.congr ?_
  filter_upwards [h1.prod_right_ae] with r hr
  exact integral_prod _ hr

include hχ hΞ hh hG hG' hu in
/-- **The integrals are additive in the further factor.** -/
theorem timeForm_sub : timeForm wt χT Ξ β h G u - timeForm wt χT Ξ β h G' u =
    timeForm wt χT Ξ β h (fun x t ↦ G x t - G' x t) u := by
  have h1 := integrable_triple β (continuous_timeIntegrand wt hχ hΞ β hh hG)
    (timeIntegrand_time wt hχ β) hu
  have h2 := integrable_triple β (continuous_timeIntegrand wt hχ hΞ β hh hG')
    (timeIntegrand_time wt hχ β) hu
  rw [timeForm_eq, timeForm_eq, timeForm_eq,
    ← integral_sub (integrable_timeForm wt hχ hΞ β hh hG hu) (integrable_timeForm wt hχ hΞ β hh hG' hu)]
  refine integral_congr_ae ?_
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with r g1 g2
  rw [← integral_sub g1.integral_prod_left g2.integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [g1.prod_right_ae, g2.prod_right_ae] with t f1 f2
  rw [← integral_sub f1 f2]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [timeIntegrand, pathCoef]
  ring

include hχ hΞ hh hu in
/-- **The localized form is an average of integrals of closed paths.** -/
theorem locForm_eq_sum_timeForm {ζ : (Fin k → S) → ℝ} {ν : ℝ → ℝ} (hζ : Continuous ζ)
    (hν : Continuous ν) : locForm wt χT Ξ ν ζ β h u = (k.factorial : ℂ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin k), timeForm wt χT Ξ β h
        (fun x t ↦ ((ζ x * ∏ j, ν (t j) : ℝ) : ℂ)) (u ∘ τ) := by
  rw [locForm]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hG : Continuous fun q : (Fin k → ℝ) × (Fin k → S) ↦ ((ζ q.2 * ∏ j, ν (q.1 j) : ℝ) : ℂ) := by
    fun_prop
  have h1 := integral_triple_swap (u := u ∘ τ) β (continuous_timeIntegrand
      (G := fun x t ↦ ((ζ x * ∏ j, ν (t j) : ℝ) : ℂ)) wt hχ hΞ β hh hG)
    (timeIntegrand_time wt hχ β) fun j ↦ hu (τ j)
  rw [timeForm_eq, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  simp only [locKernel]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only
  rw [Finset.prod_mul_distrib, waveDensity_mul, timeIntegrand, pathCoef]
  push_cast
  ring

include hχ hΞ hh hu in
/-- **The integral of Lemma 36 is an average of integrals of closed paths.** -/
theorem integral_cycleJ_eq_sum_timeForm :
    ∫ r in waveR, ∫ t in orthant k, cycleJ β h Ξ t u * waveDensity wt χT k h r t =
      (k.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin k), timeForm wt χT Ξ β h (fun _ _ ↦ 1) (u ∘ τ) := by
  have hG : Continuous fun _ : (Fin k → ℝ) × (Fin k → S) ↦ (1 : ℂ) := continuous_const
  have h1 := fun τ : Equiv.Perm (Fin k) ↦ integrable_triple (u := u ∘ τ) β
    (continuous_timeIntegrand (G := fun _ _ ↦ 1) wt hχ hΞ β hh hG) (timeIntegrand_time wt hχ β)
    fun j ↦ hu (τ j)
  have h3 := fun τ : Equiv.Perm (Fin k) ↦ integrable_timeForm (G := fun _ _ ↦ 1)
    (u := u ∘ τ) wt hχ hΞ β hh hG fun j ↦ hu (τ j)
  simp only [timeForm_eq]
  rw [← integral_finsetSum _ fun τ _ ↦ h3 τ, ← integral_const_mul]
  refine integral_congr_ae ?_
  have h2 : ∀ᵐ r ∂(volume.restrict waveR), ∀ τ : Equiv.Perm (Fin k), _ :=
    ae_all_iff.2 fun τ ↦ (h1 τ).prod_right_ae
  filter_upwards [h2] with r hr
  rw [← integral_finsetSum _ fun τ _ ↦ (hr τ).integral_prod_left, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [cycleJ]
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [cycleIntegral, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [Finset.prod_mul_distrib, mul_comm, waveDensity_mul, timeIntegrand, pathCoef]
  ring

end Glue

/-! ### The bound without stationary points -/

/-- The integrals of closed paths depend only on the classes of the arguments. -/
theorem pathForm_congr_ae (g : Metric S) {h r : ℝ} {n : ℕ} {pr : Fin n → Fin n} {χ : ℝ → ℝ}
    {G : (Fin n → S) → (Fin n → ℝ) → ℂ} {𝒦 : ℝ → S → S → ℂ} {u u' : Fin n → S → ℂ}
    (hu : ∀ j, (fun x : WithMetric g ↦ u j x.ofWithMetric) =ᵐ[vol g] fun x ↦ u' j x.ofWithMetric) :
    pathForm g h r pr χ G 𝒦 u = pathForm g h r pr χ G 𝒦 u' := by
  have h1 : ∀ᵐ x : Fin n → WithMetric g ∂(Measure.pi fun _ ↦ vol g), ∀ j,
      u j (x j).ofWithMetric = u' j (x j).ofWithMetric := ae_all_iff.2 fun j ↦
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ vol g) j).ae (hu j)
  unfold pathForm
  refine integral_congr_ae (Eventually.of_forall fun t ↦ integral_congr_ae ?_)
  filter_upwards [h1] with x hx
  simp only [pathFun, hx]

theorem lpNorm_congr_ae' (g : Metric S) {p : ℝ≥0∞} {u u' : S → ℂ}
    (hu : (fun x : WithMetric g ↦ u x.ofWithMetric) =ᵐ[vol g] fun x ↦ u' x.ofWithMetric) :
    lpNorm g p u = lpNorm g p u' := by
  unfold lpNorm
  rw [eLpNorm_congr_ae hu]

namespace PathData

variable {β₀ : Metric S} {A : WaveAtlas β₀} {n : ℕ} [NeZero n] (P : PathData A n)
  {ι : Type} {β : ι → Metric S} (hβ : ∀ i, β i ∈ A.𝒰) {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5)
  {h : ι → ℝ} (hb : IsBackground σ β h)
include hβ hσ hb

/-- `exists_pathForm_le` for arguments that equal band functions almost everywhere. -/
theorem exists_pathForm_ae_le {t₀ : ℝ} (ht₀ : A.HasPropTime P.ψ t₀) (hT : 2 * P.T ≤ min t₀ 1)
    {𝒱 : Set (Metric S)} (hNS : P.IsNonstat 𝒱) (h𝒱 : ∀ i, β i ∈ 𝒱)
    {a : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε) (ha : ∀ j ∈ P.J, 0 ≤ a j ∧ a j + ε ≤ P.b j) (L : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i, ∀ r ∈ waveR, ∀ u : Fin n → S → ℂ,
      (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
      (∀ j ∈ P.J, ∃ u', IsBandFn (β i) (h i) (Icc 0 (a j)) u' ∧
        (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) =ᵐ[vol (β i)] fun x ↦ u' x.ofWithMetric) →
      ‖pathForm (β i) (h i) r P.pr P.χ P.G (propKernel (β i) (h i) P.Ξ) u‖ ≤
        C * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
  classical
  obtain ⟨C, hC0, hC⟩ := P.exists_pathForm_le hβ hσ hb ht₀ hT hNS h𝒱 hε ha L
  refine ⟨C, hC0, fun i r hr u hu hband ↦ ?_⟩
  have h1 : ∀ j, ∃ u', (j ∈ P.J → IsBandFn (β i) (h i) (Icc 0 (a j)) u') ∧
      (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) =ᵐ[vol (β i)] fun x ↦ u' x.ofWithMetric :=
    fun j ↦ by
      by_cases hj : j ∈ P.J
      · obtain ⟨u', h1, h2⟩ := hband j hj
        exact ⟨u', fun _ ↦ h1, h2⟩
      · exact ⟨u j, fun h ↦ absurd h hj, ae_eq_rfl⟩
  choose u' hu'b hu'e using h1
  rw [pathForm_congr_ae (β i) hu'e, Finset.prod_congr rfl fun j _ ↦ lpNorm_congr_ae' (β i) (hu'e j)]
  exact hC i r hr u' (fun j ↦ (memLp_congr_ae (hu'e j)).1 (hu j)) hu'b

/-- **The integrals of closed paths without stationary points are `O(h^L)`.** -/
theorem exists_timeForm_le (hpr : P.pr = prevIdx) (wt : WaveTest) {t₀ : ℝ}
    (ht₀ : A.HasPropTime P.ψ t₀) (hT : 2 * P.T ≤ min t₀ 1)
    {𝒱 : Set (Metric S)} (hNS : P.IsNonstat 𝒱) (h𝒱 : ∀ i, β i ∈ 𝒱)
    {a : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε) (ha : ∀ j ∈ P.J, 0 ≤ a j ∧ a j + ε ≤ P.b j) (L : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i, ∀ u : Fin n → S → ℂ,
      (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
      (∀ j ∈ P.J, ∃ u', IsBandFn (β i) (h i) (Icc 0 (a j)) u' ∧
        (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) =ᵐ[vol (β i)] fun x ↦ u' x.ofWithMetric) →
      ‖timeForm wt P.χ P.Ξ (β i) (h i) P.G u‖ ≤ C * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
  obtain ⟨C, hC0, hC⟩ := P.exists_pathForm_ae_le hβ hσ hb ht₀ hT hNS h𝒱 hε ha (L + n)
  obtain ⟨C', hC'0, hC'⟩ := exists_waveCoef_le wt n
  have hfin : volume waveR < (⊤ : ℝ≥0∞) := measure_Ioo_lt_top
  refine ⟨C' * C * volume.real waveR, by positivity, fun i u hu hband ↦ ?_⟩
  have hh := hb.1 i
  set N := ∏ j, lpNorm (β i) 2 (u j)
  have hN : 0 ≤ N := Finset.prod_nonneg fun j _ ↦ ENNReal.toReal_nonneg
  have hpow : h i ^ ((3 / 2 : ℝ) - n) * h i ^ (L + n) ≤ h i ^ L := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hh.1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by push_cast; linarith)
  have h1 : ∀ r ∈ waveR, ‖waveCoef wt n (h i) r *
      pathForm (β i) (h i) r prevIdx P.χ P.G (propKernel (β i) (h i) P.Ξ) u‖ ≤
        C' * C * h i ^ L * N := fun r hr ↦ by
    have h2 := hC i r hr u hu hband
    rw [hpr] at h2
    rw [norm_mul]
    have hp : 0 ≤ h i ^ ((3 / 2 : ℝ) - n) := by have := hh.1; positivity
    calc _ ≤ (C' * h i ^ ((3 / 2 : ℝ) - n)) * (C * h i ^ (L + n) * N) :=
          mul_le_mul (hC' _ hh.1 hh.2 r hr) h2 (norm_nonneg _) (by positivity)
      _ = C' * C * (h i ^ ((3 / 2 : ℝ) - n) * h i ^ (L + n)) * N := by ring
      _ ≤ _ := by gcongr
  refine (norm_setIntegral_le_of_norm_le_const hfin h1).trans (le_of_eq ?_)
  ring

end PathData

end HearSurface
