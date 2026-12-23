module

public import Solution.HearSurface.LocalTests.CycleKernel
public import Solution.HearSurface.LocalTests.Cyclic
public import Solution.HearSurface.LocalTests.TraceBound
public import Solution.HearSurface.Kernels.HeatRep

/-!
# Cyclic sums with plane waves

The cyclic sum of a bounded function `w` and of plane waves is an integral over the simplex and over
the surface of the kernel of the cycle after the integration over the heat parameter
(`HearSurface.cyclicSum_eq_integral`). The bounds of the kernel give the leading term of the cyclic
sum and the disk exclusion (`HearSurface.exists_form_bounds`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The times of a cycle, continued by `1`. -/
def extS (m : ℕ) (s : Fin m → ℝ) (j : ℕ) : ℝ :=
  if h : j < m + 1 then simplexPoint (k := m + 1) s ⟨j, h⟩ else 1

/-- The points of the simplex with positive coordinates. -/
def openSimplex (m : ℕ) : Set (Fin m → ℝ) := {s | ∀ j : Fin (m + 1), 0 < simplexPoint (k := m + 1) s j}

theorem continuous_extS (m j : ℕ) : Continuous fun s : Fin m → ℝ ↦ extS m s j := by
  unfold extS
  split_ifs with h
  · exact (continuous_apply _).comp (continuous_simplexPoint (k := m + 1))
  · exact continuous_const

theorem isOpen_openSimplex (m : ℕ) : IsOpen (openSimplex m) := by
  unfold openSimplex
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
    ((continuous_apply j).comp (continuous_simplexPoint (k := m + 1)))

theorem openSimplex_subset (m : ℕ) : openSimplex m ⊆ simplexChart m := fun s hs ↦
  (mem_simplexChart_iff s).2 fun j ↦ (hs j).le

theorem openSimplex_ae_eq {m : ℕ} (hm : 1 ≤ m) : openSimplex m =ᵐ[volume] simplexChart m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := (ae_restrict_iff' (measurableSet_simplexChart (n + 1))).1 (ae_simplexPoint_pos n)
  filter_upwards [h] with s hs
  exact ⟨fun h ↦ openSimplex_subset _ h, fun h ↦ hs h⟩

theorem extS_val {m : ℕ} (s : Fin m → ℝ) (j : Fin (m + 1)) :
    extS m s j = simplexPoint (k := m + 1) s j := dite_eq_left j.2

theorem sum_extS (m : ℕ) (s : Fin m → ℝ) : ∑ j ∈ Finset.range (m + 1), extS m s j = 1 := by
  rw [← sum_simplexPoint_eq_one (k := m + 1) (by omega) s, Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ extS_val s j

theorem extS_mem {m : ℕ} {s : Fin m → ℝ} (hs : s ∈ openSimplex m) (j : ℕ) :
    extS m s j ∈ Ioc (0 : ℝ) 1 := by
  have h0 : ∀ j, 0 < extS m s j := fun j ↦ by
    unfold extS; split_ifs with h
    · exact hs _
    · exact one_pos
  refine ⟨h0 j, ?_⟩
  by_cases h : j < m + 1
  · rw [← sum_extS m s]
    exact Finset.single_le_sum (fun j _ ↦ (h0 j).le) (Finset.mem_range.2 h)
  · simp [extS, h]

theorem volume_simplexChart_lt_top (m : ℕ) : volume (simplexChart m) < ⊤ :=
  (measure_mono fun _ hs ↦ (⟨fun l ↦ (mem_Icc_of_mem_simplexChart hs l).1,
    fun l ↦ (mem_Icc_of_mem_simplexChart hs l).2⟩ :
      _ ∈ Icc (0 : Fin m → ℝ) 1)).trans_lt isCompact_Icc.measure_lt_top

section Fubini

variable (g : Metric X) {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 1 ≤ m) {b : ℝ} {G γ : ℝ → ℂ}
  (hw : HeatWeight b G γ) {w : X → ℂ}
  (hwb : MemLp (fun x : WithMetric g ↦ w x.ofWithMetric) ∞ (vol g)) {v : ℕ → X → ℂ}
  (hv : ∀ j, Continuous (v j)) {C : ℝ} {E : ℕ}
  (hC : ∀ s ∈ openSimplex m, ∀ z : ℂ, z.re = 1 / 2 → ∀ x, w x ≠ 0 →
    ‖chainB g h z m (extS m s) v 0 x‖ ≤ C * (1 + ‖z‖) ^ E)
include hh hm hw hwb hv hC

omit hm in
/-- The integrand of the cyclic sum is integrable in the heat parameter, the times and the point. -/
theorem integrable_cycle : Integrable (fun p : ℝ × (Fin m → ℝ) × WithMetric g ↦
      γ p.1 * (-zLine p.1) ^ m * (w p.2.2.ofWithMetric *
        chainB g h (zLine p.1) m (extS m p.2.1) v 0 p.2.2.ofWithMetric))
      (volume.prod ((volume.restrict (openSimplex m)).prod (vol g))) := by
  have hU := isOpen_openSimplex m
  have : IsFiniteMeasure (volume.restrict (openSimplex m)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (openSimplex_subset m)).trans_lt (volume_simplexChart_lt_top m)⟩
  set ν := (volume.restrict (openSimplex m)).prod (vol g)
  have hof : Continuous fun x : WithMetric g ↦ x.ofWithMetric := continuous_id.withMetric g
  have hwi : Integrable (fun x : WithMetric g ↦ w x.ofWithMetric) (vol g) := hwb.integrable le_top
  -- measurability of the kernel
  have hB : AEStronglyMeasurable (fun p : ℝ × (Fin m → ℝ) × WithMetric g ↦
      chainB g h (zLine p.1) m (extS m p.2.1) v 0 p.2.2.ofWithMetric) (volume.prod ν) := by
    have hS : MeasurableSet ((univ : Set ℝ) ×ˢ (openSimplex m ×ˢ (univ : Set (WithMetric g)))) :=
      MeasurableSet.univ.prod (hU.measurableSet.prod MeasurableSet.univ)
    have hν : volume.prod ν = (volume.prod ((volume : Measure (Fin m → ℝ)).prod (vol g))).restrict
        ((univ : Set ℝ) ×ˢ (openSimplex m ×ˢ (univ : Set (WithMetric g)))) := by
      rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_univ]
    rw [hν]
    refine ContinuousOn.aestronglyMeasurable ?_ hS
    have : LocallyCompactSpace (openSimplex m) := hU.locallyCompactSpace
    have hc := continuous_chainB_param g hh (T := ℝ × openSimplex m) (z := fun t ↦ zLine t.1)
      (fun t ↦ zLine_re _) (continuous_zLine.comp continuous_fst) m 0
      (s := fun t j ↦ extS m t.2.1 j) (fun t j ↦ (extS_mem t.2.2 j).1)
      (fun j ↦ (continuous_extS m j).comp (continuous_subtypeVal.comp continuous_snd)) hv
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.comp (f := fun p : ((univ : Set ℝ) ×ˢ (openSimplex m ×ˢ
      (univ : Set (WithMetric g))) : Set (ℝ × (Fin m → ℝ) × WithMetric g)) ↦
        (((p.1.1, ⟨p.1.2.1, p.2.2.1⟩) : ℝ × openSimplex m), p.1.2.2.ofWithMetric))
      (by
        refine Continuous.prodMk (Continuous.prodMk (by fun_prop)
          (Continuous.subtype_mk (by fun_prop) _)) (hof.comp (by fun_prop)))
  have hwm : AEStronglyMeasurable (fun p : ℝ × (Fin m → ℝ) × WithMetric g ↦
      w p.2.2.ofWithMetric) (volume.prod ν) := (hwi.aestronglyMeasurable.comp_snd).comp_snd
  have hγm : AEStronglyMeasurable (fun p : ℝ × (Fin m → ℝ) × WithMetric g ↦
      γ p.1 * (-zLine p.1) ^ m) (volume.prod ν) := by
    have h1 := hw.cont
    have h2 := continuous_zLine
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have hdom : Integrable (fun p : ℝ × (Fin m → ℝ) × WithMetric g ↦
      ((1 + ‖zLine p.1‖) ^ (m + E) * ‖γ p.1‖) * (|C| * (1 * ‖w p.2.2.ofWithMetric‖)))
      (volume.prod ν) :=
    (hw.int (m + E)).mul_prod (((integrable_const (1 : ℝ)).mul_prod hwi.norm).const_mul |C|)
  refine hdom.mono' (hγm.mul (hwm.mul hB)) ?_
  have hae : ∀ᵐ p ∂((volume : Measure ℝ).prod ν), p.2.1 ∈ openSimplex m := by
    have h1 : ∀ᵐ s ∂(volume.restrict (openSimplex m)), s ∈ openSimplex m :=
      ae_restrict_mem hU.measurableSet
    have h2 : ∀ᵐ q ∂ν, q.1 ∈ openSimplex m :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (openSimplex m)) (ν := vol g)).ae h1
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := ν)).ae h2
  filter_upwards [hae] with p hp
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg]
  have h1 : ‖zLine p.1‖ ^ m ≤ (1 + ‖zLine p.1‖) ^ m := by gcongr; linarith
  have h2 : ‖w p.2.2.ofWithMetric‖ *
      ‖chainB g h (zLine p.1) m (extS m p.2.1) v 0 p.2.2.ofWithMetric‖ ≤
      ‖w p.2.2.ofWithMetric‖ * (|C| * (1 + ‖zLine p.1‖) ^ E) := by
    by_cases h0 : w p.2.2.ofWithMetric = 0
    · rw [h0]; simp
    · refine mul_le_mul_of_nonneg_left ((hC _ hp _ (zLine_re _) _ h0).trans ?_) (norm_nonneg _)
      gcongr; exact le_abs_self C
  calc _ ≤ ‖γ p.1‖ * (1 + ‖zLine p.1‖) ^ m *
        (‖w p.2.2.ofWithMetric‖ * (|C| * (1 + ‖zLine p.1‖) ^ E)) :=
        mul_le_mul (by gcongr) h2 (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- **The cyclic sum as an integral over the simplex and the surface.** -/
theorem cyclicSum_eq_integral :
    Integrable (fun p : (Fin m → ℝ) × WithMetric g ↦ w p.2.ofWithMetric * (∫ t, γ t *
        (-zLine t) ^ m * chainB g h (zLine t) m (extS m p.1) v 0 p.2.ofWithMetric))
        ((volume.restrict (openSimplex m)).prod (vol g)) ∧
    cyclicSum g h G (Fin.cons (mulOp g w) fun j : Fin m ↦ mulOp g (v j)) =
      ∫ p : (Fin m → ℝ) × WithMetric g, w p.2.ofWithMetric * (∫ t, γ t *
        (-zLine t) ^ m * chainB g h (zLine t) m (extS m p.1) v 0 p.2.ofWithMetric)
        ∂((volume.restrict (openSimplex m)).prod (vol g)) := by
  have : IsFiniteMeasure (volume.restrict (openSimplex m)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (openSimplex_subset m)).trans_lt (volume_simplexChart_lt_top m)⟩
  have hint := integrable_cycle g hh hw hwb hv hC
  have hswap := hint.integral_prod_right
  have e1 : ∀ p : (Fin m → ℝ) × WithMetric g, ∫ t, γ t * (-zLine t) ^ m * (w p.2.ofWithMetric *
      chainB g h (zLine t) m (extS m p.1) v 0 p.2.ofWithMetric) = w p.2.ofWithMetric *
        ∫ t, γ t * (-zLine t) ^ m * chainB g h (zLine t) m (extS m p.1) v 0 p.2.ofWithMetric :=
    fun p ↦ by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp only; ring)
  simp only [e1] at hswap
  refine ⟨hswap, ?_⟩
  have hsm : ∀ l, G l = ∫ ξ, γ ξ * Complex.exp (-((1 / 2 - Complex.I * ξ) * l)) := fun l ↦ by
    have := hw.rep 0 l
    rw [iteratedDeriv_zero] at this
    rw [this]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp only [zLine]; ring)
  have hmom : Integrable fun ξ : ℝ ↦ (1 + |ξ|) ^ (m + 1 - 1) * ‖γ ξ‖ := by
    refine (hw.int m).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · have := hw.cont
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (by positivity), Nat.add_sub_cancel]
      have h1 : |ξ| ≤ ‖zLine ξ‖ := by
        have := Complex.abs_im_le_norm (zLine ξ)
        simpa [zLine] using this
      gcongr
  have hlim := (lemma26_heat_rep_weight g hh (k := m + 1) (by omega) hw.smooth
    hw.cont.aestronglyMeasurable hmom (fun l _ ↦ hsm l)
    (Fin.cons (mulOp g w) fun j : Fin m ↦ mulOp g (v j))).limUnder_eq
  rw [cyclicSum, hlim]
  -- the traces
  have htr : ∀ t : ℝ, simplexIntegral (m + 1) (fun s ↦ (heatProduct g h (1 / 2 - Complex.I * t)
      (Fin.cons (mulOp g w) fun j : Fin m ↦ mulOp g (v j)) s).trace) =
      ∫ s in openSimplex m, ∫ x : WithMetric g, w x.ofWithMetric *
        chainB g h (zLine t) m (extS m s) v 0 x.ofWithMetric ∂(vol g) := fun t ↦ by
    unfold simplexIntegral
    change ∫ s in simplexChart m, _ = _
    rw [← setIntegral_congr_set (openSimplex_ae_eq hm)]
    refine setIntegral_congr_fun (isOpen_openSimplex m).measurableSet fun s hs ↦ ?_
    have h1 := trace_heatProduct_eq g hh (zLine_re t) (m := m) (fun j ↦ (extS_mem hs j).1) hv hwb
    simp only
    rw [← h1]
    congr 2
    · funext j
      refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp
    · funext j; exact (extS_val s j).symm
  have e2 : ∀ᵐ t : ℝ, γ t * ((-(1 / 2 - Complex.I * t)) ^ (m + 1 - 1) *
      simplexIntegral (m + 1) (fun s ↦ (heatProduct g h (1 / 2 - Complex.I * t)
        (Fin.cons (mulOp g w) fun j : Fin m ↦ mulOp g (v j)) s).trace)) =
      ∫ p : (Fin m → ℝ) × WithMetric g, γ t * (-zLine t) ^ m * (w p.2.ofWithMetric *
        chainB g h (zLine t) m (extS m p.1) v 0 p.2.ofWithMetric)
          ∂((volume.restrict (openSimplex m)).prod (vol g)) := by
    filter_upwards [hint.prod_right_ae] with t ht
    rw [integral_prod _ ht, htr t, Nat.add_sub_cancel, ← mul_assoc]
    simp only [integral_const_mul]
    rfl
  rw [integral_congr_ae e2, integral_integral_swap hint]
  exact integral_congr_ae (Eventually.of_forall e1)

end Fubini

theorem prod_phase (h : ℝ) (θ : ℕ → E2) (y : E2) (m : ℕ) :
    ∏ j ∈ Finset.range m, phase h (θ j) y = phase h (cycleEta θ m) y := by
  induction m with
  | zero => simp [cycleEta, phase]
  | succ m ih => rw [Finset.prod_range_succ, ih, ← phase_add, cycleEta, cycleEta,
      Finset.sum_range_succ]

omit [IsClosedSurface X] in
theorem prod_waveV_of_mem {x₀ x : X} (hx : x ∈ (extChartAt (𝓡 2) x₀).source) (h : ℝ) (θ : ℕ → E2)
    (a : ℕ → E2 → ℂ) (m : ℕ) : ∏ j ∈ Finset.range m, waveV x₀ h θ a j x =
      phase h (cycleEta θ m) (extChartAt (𝓡 2) x₀ x) *
        ∏ j ∈ Finset.range m, a j (extChartAt (𝓡 2) x₀ x) := by
  simp only [waveV, chartFn_of_mem hx]
  rw [Finset.prod_mul_distrib, prod_phase]

theorem continuousAt_covSq (g : Metric X) {x₀ : X} {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) x₀).target) (θ : E2) : ContinuousAt (covSq g x₀ θ) y := by
  have h1 : ∀ a b, ContinuousAt (lapCoeff2 g x₀ a b) y := fun a b ↦
    ((contDiffOn_lapCoeff2 g x₀ a b).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).continuousAt
  unfold covSq
  fun_prop

/-- The variance is continuous in the times and in the point. -/
theorem continuousAt_cycleVar (g : Metric X) {x₀ : X} (m : ℕ) (θ : ℕ → E2)
    (p : (Fin m → ℝ) × E2) (hy : p.2 ∈ (extChartAt (𝓡 2) x₀).target) :
    ContinuousAt (fun p : (Fin m → ℝ) × E2 ↦ cycleVar g x₀ m (extS m p.1) θ p.2) p := by
  have h1 : ∀ a b, ContinuousAt (fun p : (Fin m → ℝ) × E2 ↦ lapCoeff2 g x₀ a b p.2) p := fun a b ↦
    (((contDiffOn_lapCoeff2 g x₀ a b).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).continuousAt).comp
        (f := fun p : (Fin m → ℝ) × E2 ↦ p.2) continuousAt_snd
  have h2 : ∀ j, ContinuousAt (fun p : (Fin m → ℝ) × E2 ↦ extS m p.1 j) p := fun j ↦
    ((continuous_extS m j).comp continuous_fst).continuousAt
  have h3 : ContinuousAt (fun p : (Fin m → ℝ) × E2 ↦
      ∑ j ∈ Finset.range (m + 1), extS m p.1 j • cycleEta θ j) p :=
    tendsto_finsetSum _ fun j _ ↦ (h2 j).smul continuousAt_const
  have h4 : ∀ a, ContinuousAt (fun p : (Fin m → ℝ) × E2 ↦
      (∑ j ∈ Finset.range (m + 1), extS m p.1 j • cycleEta θ j) a) p := fun a ↦
    (EuclideanSpace.proj a : E2 →L[ℝ] ℝ).continuous.continuousAt.comp h3
  unfold cycleVar covSq
  refine ContinuousAt.sub (tendsto_finsetSum _ fun j _ ↦ (h2 j).mul
    (tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦ (h1 a b).mul continuousAt_const))
    (tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦
      (h1 a b).mul ((h4 a).mul (h4 b)))

/-- **The leading term and the disk exclusion for a cyclic sum with plane waves.** The exponent `E`
depends only on `σ`, `m` and `L`. -/
theorem exists_form_bounds {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    ∃ E : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∀ {x₀ : X} {K₀ : Set E2}, IsCompact K₀ → K₀ ⊆ (extChartAt (𝓡 2) x₀).target →
      ∀ {a : ℕ → E2 → ℂ}, (∀ j, ContDiff ℝ ∞ (a j)) → (∀ j y, y ∉ K₀ → a j y = 0) →
      (∀ j, m ≤ j → ∀ y, a j y = 0) → ∀ Θ b : ℝ, ∃ C, 0 ≤ C ∧ ∀ i, ∀ {θ : ℕ → E2},
      (∀ j, ‖θ j‖ ≤ Θ) → ∀ {G γ : ℝ → ℂ}, HeatWeight b G γ → ∀ {w : X → ℂ},
      MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
      (∀ x, w x ≠ 0 → x ∈ chartSet x₀ K₀) →
      ‖(4 * Real.pi * h i ^ 2 : ℝ) * cyclicSum (β i) (h i) G (Fin.cons (mulOp (β i) w)
            fun j : Fin m ↦ mulOp (β i) (waveV x₀ (h i) θ a j)) +
          ∫ x : WithMetric (β i), w x.ofWithMetric *
            (∏ j ∈ Finset.range m, waveV x₀ (h i) θ a j x.ofWithMetric) *
            (∫ s in simplexChart m, iteratedDeriv (m - 1) G (cycleVar (β i) x₀ m (extS m s) θ
              (extChartAt (𝓡 2) x₀ x.ofWithMetric))) ∂(vol (β i))‖ ≤
        C * h i ^ (1 - σ) * hwMoment γ E * ∫ x : WithMetric (β i), ‖w x.ofWithMetric‖ ∂(vol (β i)) ∧
      ((∀ x, w x ≠ 0 → ∀ s ∈ simplexChart m, cycleVar (β i) x₀ m (extS m s) θ
          (extChartAt (𝓡 2) x₀ x) ∉ tsupport G) →
        ‖(4 * Real.pi * h i ^ 2 : ℝ) * cyclicSum (β i) (h i) G (Fin.cons (mulOp (β i) w)
            fun j : Fin m ↦ mulOp (β i) (waveV x₀ (h i) θ a j))‖ ≤
          C * h i ^ L * hwMoment γ E *
            ∫ x : WithMetric (β i), ‖w x.ofWithMetric‖ ∂(vol (β i))) := by
  obtain ⟨E, hE⟩ := exists_cycle_integral (X := X) hσ hm L
  refine ⟨E, fun {ι β h} hβ {x₀ K₀} hK₀ hK₀t {a} ha ha0 ham Θ b ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hE hβ hK₀ hK₀t ha ha0 ham Θ b
  set Vs := (volume : Measure (Fin m → ℝ)).real (openSimplex m)
  have hVs : 0 ≤ Vs := measureReal_nonneg
  refine ⟨C * Vs, by positivity, fun i {θ} hθ {G γ} hw {w} hwb hwS ↦ ?_⟩
  set g := β i
  set t := h i
  have ht0 : 0 < t := (hβ.1 i).1
  have hU := isOpen_openSimplex m
  have : IsFiniteMeasure (volume.restrict (openSimplex m)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (openSimplex_subset m)).trans_lt (volume_simplexChart_lt_top m)⟩
  set ν := (volume.restrict (openSimplex m)).prod (vol g)
  have hvc := continuous_waveV hK₀ hK₀t ha ha0 t θ
  have hcb : ∀ s ∈ openSimplex m, ∀ x, w x ≠ 0 →
      CycleBounds g t σ x₀ m L E b C (extS m s) θ a x := fun s hs x hx ↦
    hC i (extS_mem hs) (sum_extS m s) hθ x (hwS x hx)
  obtain ⟨hKi, hS⟩ := cyclicSum_eq_integral g ht0 hm hw hwb hvc (C := C * t⁻¹ ^ 2) (E := E)
    fun s hs z hz x hx ↦ (hcb s hs x hx).1 z hz
  rw [hS, ← integral_const_mul]
  set N := hwMoment γ E
  have hN0 : 0 ≤ N := hwMoment_nonneg _ _
  have hwi : Integrable (fun x : WithMetric g ↦ w x.ofWithMetric) (vol g) := hwb.integrable le_top
  have hwn : ∀ c : ℝ, ∫ p : (Fin m → ℝ) × WithMetric g, c * (1 * ‖w p.2.ofWithMetric‖) ∂ν =
      c * Vs * ∫ x : WithMetric g, ‖w x.ofWithMetric‖ ∂(vol g) := fun c ↦ by
    rw [integral_const_mul]
    have h1 := integral_prod_mul (μ := volume.restrict (openSimplex m)) (ν := vol g)
      (fun _ : Fin m → ℝ ↦ (1 : ℝ)) fun x : WithMetric g ↦ ‖w x.ofWithMetric‖
    rw [h1, integral_const]
    simp [Vs, mul_assoc]
  have hwpi : ∀ c : ℝ, Integrable (fun p : (Fin m → ℝ) × WithMetric g ↦
      c * (1 * ‖w p.2.ofWithMetric‖)) ν := fun c ↦
    ((integrable_const (1 : ℝ)).mul_prod hwi.norm).const_mul c
  have hae : ∀ᵐ p ∂ν, p.1 ∈ openSimplex m :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (openSimplex m)) (ν := vol g)).ae
      (ae_restrict_mem hU.measurableSet)
  constructor
  · -- the leading term
    set u : (Fin m → ℝ) → E2 → ℂ := fun s y ↦ (∏ j ∈ Finset.range m, (phase t (θ j) y * a j y)) *
      iteratedDeriv (m - 1) G (cycleVar g x₀ m (extS m s) θ y)
    have hu0 : ∀ s y, y ∉ K₀ → u s y = 0 := fun s y hy ↦ by
      simp only [u]
      rw [Finset.prod_eq_zero (Finset.mem_range.2 (by omega : 0 < m)) (by rw [ha0 0 y hy, mul_zero]),
        zero_mul]
    have huc : Continuous fun p : (Fin m → ℝ) × E2 ↦ u p.1 p.2 :=
      continuous_of_zero_off hK₀.isClosed (fun p hp ↦ hu0 _ _ hp) fun p hp ↦ by
        refine ContinuousAt.mul ?_ ?_
        · refine Continuous.continuousAt (continuous_finsetProd _ fun j _ ↦ ?_)
          exact ((contDiff_phase t (θ j)).continuous.comp continuous_snd).mul
            ((ha j).continuous.comp continuous_snd)
        · exact (contDiff_iteratedDeriv hw.smooth (m - 1)).continuous.continuousAt.comp
            (continuousAt_cycleVar g m θ p (hK₀t hp))
    have hlc := continuous_chartFn_param hK₀ hK₀t huc hu0
    have hof : Continuous fun x : WithMetric g ↦ x.ofWithMetric := continuous_id.withMetric g
    have hlc' : Continuous fun p : (Fin m → ℝ) × WithMetric g ↦
        chartFn x₀ (u p.1) p.2.ofWithMetric :=
      hlc.comp (f := fun p : (Fin m → ℝ) × WithMetric g ↦ (p.1, p.2.ofWithMetric))
        (continuous_fst.prodMk (hof.comp continuous_snd))
    have hsc : IsCompact (simplexChart m) := by
      refine isCompact_Icc.of_isClosed_subset (isClosed_simplexChart m) (s := Icc (0 : Fin m → ℝ) 1)
        fun s hs ↦ ⟨fun l ↦ (mem_Icc_of_mem_simplexChart hs l).1,
          fun l ↦ (mem_Icc_of_mem_simplexChart hs l).2⟩
    obtain ⟨M, hM⟩ := (hsc.prod (isCompact_univ (X := WithMetric g))).exists_bound_of_continuousOn
      hlc'.continuousOn
    have hli : Integrable (fun p : (Fin m → ℝ) × WithMetric g ↦
        w p.2.ofWithMetric * chartFn x₀ (u p.1) p.2.ofWithMetric) ν := by
      refine (hwpi |M|).mono' (hwi.aestronglyMeasurable.comp_snd.mul hlc'.aestronglyMeasurable) ?_
      filter_upwards [hae] with p hp
      rw [norm_mul, one_mul, mul_comm]
      gcongr
      exact (hM p ⟨openSimplex_subset m hp, mem_univ _⟩).trans (le_abs_self _)
    have hlead : ∫ x : WithMetric g, w x.ofWithMetric *
        (∏ j ∈ Finset.range m, waveV x₀ t θ a j x.ofWithMetric) *
        (∫ s in simplexChart m, iteratedDeriv (m - 1) G (cycleVar g x₀ m (extS m s) θ
          (extChartAt (𝓡 2) x₀ x.ofWithMetric))) ∂(vol g) =
        ∫ p : (Fin m → ℝ) × WithMetric g,
          w p.2.ofWithMetric * chartFn x₀ (u p.1) p.2.ofWithMetric ∂ν := by
      rw [integral_prod_symm _ hli]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only
      rw [integral_const_mul, mul_assoc]
      by_cases h0 : w x.ofWithMetric = 0
      · rw [h0, zero_mul, zero_mul]
      · have hx := (hwS _ h0).1
        congr 1
        rw [← setIntegral_congr_set (openSimplex_ae_eq hm), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        simp only
        rw [chartFn_of_mem hx]
        simp only [u, waveV, chartFn_of_mem hx]
    rw [hlead, ← integral_add (hKi.const_mul _) hli]
    refine (norm_integral_le_of_norm_le (hwpi (C * t ^ (1 - σ) * N)) ?_).trans
      (le_of_eq (by rw [hwn]; ring))
    filter_upwards [hae] with p hp
    by_cases h0 : w p.2.ofWithMetric = 0
    · rw [h0]; simp
    · have h1 := ((hcb p.1 hp _ h0).2 hw).1
      have hx := (hwS _ h0).1
      rw [chartFn_of_mem hx]
      have e1 : (4 * Real.pi * t ^ 2 : ℝ) * (w p.2.ofWithMetric * (∫ r, γ r * (-zLine r) ^ m *
          chainB g t (zLine r) m (extS m p.1) (waveV x₀ t θ a) 0 p.2.ofWithMetric)) +
          w p.2.ofWithMetric * u p.1 (extChartAt (𝓡 2) x₀ p.2.ofWithMetric) =
          w p.2.ofWithMetric * ((4 * Real.pi * t ^ 2 : ℝ) * (∫ r, γ r * (-zLine r) ^ m *
          chainB g t (zLine r) m (extS m p.1) (waveV x₀ t θ a) 0 p.2.ofWithMetric) +
          phase t (cycleEta θ m) (extChartAt (𝓡 2) x₀ p.2.ofWithMetric) *
          (∏ j ∈ Finset.range m, a j (extChartAt (𝓡 2) x₀ p.2.ofWithMetric)) *
          iteratedDeriv (m - 1) G (cycleVar g x₀ m (extS m p.1) θ
            (extChartAt (𝓡 2) x₀ p.2.ofWithMetric))) := by
        simp only [u]
        rw [Finset.prod_mul_distrib, prod_phase]; ring
      rw [e1, norm_mul, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · intro hD
    refine (norm_integral_le_of_norm_le (hwpi (C * t ^ L * N)) ?_).trans
      (le_of_eq (by rw [hwn]; ring))
    filter_upwards [hae] with p hp
    by_cases h0 : w p.2.ofWithMetric = 0
    · rw [h0]; simp
    · have h1 := ((hcb p.1 hp _ h0).2 hw).2 (hD _ h0 _ (openSimplex_subset m hp))
      rw [mul_left_comm, norm_mul, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

end HearSurface
