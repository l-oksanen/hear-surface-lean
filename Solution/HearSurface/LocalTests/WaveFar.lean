module

public import Solution.HearSurface.LocalTests.WaveKernel

/-!
# The part of a cycle outside of a chart

The points of a cycle outside of a neighbourhood of the supports of the multipliers contribute
`O(h^L)` to the kernel of the cycle (`HearSurface.norm_integral_far_le`). The neighbourhood is given
by a cutoff function in a chart (`HearSurface.exists_cutoff_far`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The points of a chart with coordinates in `K`. -/
def chartSet (x₀ : X) (K : Set E2) : Set X :=
  {x | x ∈ (extChartAt (𝓡 2) x₀).source ∧ extChartAt (𝓡 2) x₀ x ∈ K}

omit [IsClosedSurface X] in
theorem isCompact_chartSet {x₀ : X} {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) : IsCompact (chartSet x₀ K) := by
  have h1 : chartSet x₀ K = (extChartAt (𝓡 2) x₀).symm '' K := by
    ext x
    constructor
    · exact fun h ↦ ⟨_, h.2, (extChartAt (𝓡 2) x₀).left_inv h.1⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(extChartAt (𝓡 2) x₀).map_target (hKt hy), ?_⟩
      rwa [(extChartAt (𝓡 2) x₀).right_inv (hKt hy)]
  rw [h1]
  exact hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKt)

omit [IsClosedSurface X] in
theorem chartFn_of_mem {F : Type*} [Zero F] {x₀ x : X} (hx : x ∈ (extChartAt (𝓡 2) x₀).source)
    (u : E2 → F) : chartFn x₀ u x = u (extChartAt (𝓡 2) x₀ x) := by
  rw [extChartAt_source] at hx
  rw [chartFn, indicator_of_mem hx]; rfl

omit [IsClosedSurface X] in
theorem mem_chartSet_of_chartFn_ne_zero {F : Type*} [Zero F] {x₀ x : X} {u : E2 → F} {K : Set E2}
    (hu : ∀ y, y ∉ K → u y = 0) (hx : chartFn x₀ u x ≠ 0) : x ∈ chartSet x₀ K := by
  have h1 : x ∈ (chartAt E2 x₀).source := by
    by_contra h
    exact hx (indicator_of_notMem h _)
  have h2 : x ∈ (extChartAt (𝓡 2) x₀).source := by rwa [extChartAt_source]
  refine ⟨h2, ?_⟩
  by_contra h
  rw [chartFn_of_mem h2] at hx
  exact hx (hu _ h)

/-- If a function in a chart is `1` near a compact set, the points at which the function is not `1`
have a positive distance from the compact set, for all metrics of the family. -/
theorem exists_far_of_cutoff {σ : ℝ} {ι : Type} {β : ι → Metric X} {h : ι → ℝ}
    (hβ : IsBackground σ β h) {x₀ : X} {K₀ : Set E2} (hK₀ : IsCompact K₀)
    (hK₀t : K₀ ⊆ (extChartAt (𝓡 2) x₀).target) {ρ : E2 → ℝ}
    (h2 : ∀ y ∈ K₀, ρ =ᶠ[𝓝 y] fun _ ↦ 1) :
    ∃ δ > 0, ∀ i, ∀ x ∈ chartSet x₀ K₀, ∀ y, chartFn x₀ ρ y ≠ 1 → δ ≤ gdist (β i) x y := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨1, one_pos, fun i ↦ (IsEmpty.false i).elim⟩
  obtain ⟨M, hM0, hM⟩ := HasBounds16.exists_inner_le hβ
  set V : Set X := (extChartAt (𝓡 2) x₀).source ∩
    extChartAt (𝓡 2) x₀ ⁻¹' interior {y | ρ y = 1}
  have hV : IsOpen V := isOpen_extChartAt_preimage' x₀ isOpen_interior
  have hdis : ∀ x ∈ chartSet x₀ K₀, x ∈ V := fun x hx ↦
    ⟨hx.1, mem_interior_iff_mem_nhds.2 (h2 _ hx.2)⟩
  have hyV : ∀ y, chartFn x₀ ρ y ≠ 1 → y ∈ Vᶜ := fun y hy hV ↦ hy (by
    rw [chartFn_of_mem hV.1]; exact interior_subset hV.2)
  have hcomp : IsCompact (chartSet x₀ K₀ ×ˢ Vᶜ) :=
    (isCompact_chartSet hK₀ hK₀t).prod hV.isClosed_compl.isCompact
  have hc : ∃ δ > 0, ∀ p ∈ chartSet x₀ K₀ ×ˢ Vᶜ, δ ≤ gdist (β i₀) p.1 p.2 := by
    rcases (chartSet x₀ K₀ ×ˢ Vᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp ↦ by rw [he] at hp; exact hp.elim⟩
    · obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne (continuous_gdist (β i₀)).continuousOn
      refine ⟨gdist (β i₀) p.1 p.2, (gdist_pos _).2 fun h ↦ hp.2 (h ▸ hdis _ hp.1), fun q hq ↦ hmin hq⟩
  obtain ⟨δ, hδ, hδ'⟩ := hc
  have hsM : 0 < √M := Real.sqrt_pos.2 hM0
  refine ⟨δ / √M, by positivity, fun i x hx y hy ↦ ?_⟩
  rw [div_le_iff₀' hsM]
  exact (hδ' (x, y) ⟨hx, hyV y hy⟩).trans (gdist_le_of_inner_le hsM (g := β i)
    (fun x v ↦ by rw [Real.sq_sqrt hM0.le]; exact hM i₀ i x v) _ _)

/-- **A cutoff in a chart.** The points at which the cutoff is not `1` have a positive distance from
the points with coordinates in `K₀`, for all metrics of the family. -/
theorem exists_cutoff_far {σ : ℝ} {ι : Type} {β : ι → Metric X} {h : ι → ℝ}
    (hβ : IsBackground σ β h) {x₀ : X} {K₀ : Set E2} (hK₀ : IsCompact K₀)
    (hK₀t : K₀ ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ ρ : E2 → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ y, ρ y ∈ Icc (0 : ℝ) 1) ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ (extChartAt (𝓡 2) x₀).target ∧ (∀ y ∈ K₀, ρ =ᶠ[𝓝 y] fun _ ↦ 1) ∧
      ∃ δ > 0, ∀ i, ∀ x ∈ chartSet x₀ K₀, ∀ y, chartFn x₀ ρ y ≠ 1 → δ ≤ gdist (β i) x y := by
  obtain ⟨ρ, h1, h0, h2, h3, h4⟩ := hK₀.exists_contDiff_cutoff_eventuallyEq_one
    (isOpen_extChartAt_target x₀) hK₀t
  exact ⟨ρ, h1, fun y ↦ h0 (mem_range_self y), h3, h4, h2, exists_far_of_cutoff hβ hK₀ hK₀t h2⟩

section Far

variable (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2)
include hh hz

/-- The kernel of a chain in `L¹`. -/
theorem integral_norm_chainK_le {R M : ℝ} (hR0 : 0 ≤ R) (hM0 : 0 ≤ M)
    (hR : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : X,
      ∫ y : WithMetric g, ‖kerP g h (heatFn z t) x y.ofWithMetric‖ ∂(vol g) ≤ R) (n : ℕ) :
    ∀ {s : ℕ → ℝ} {v : ℕ → X → ℂ}, (∀ j, s j ∈ Ioc (0 : ℝ) 1) → (∀ j, Continuous (v j)) →
    (∀ j x, ‖v j x‖ ≤ M) → ∀ x,
    ∫ y : WithMetric g, ‖chainK g h z n s v x y.ofWithMetric‖ ∂(vol g) ≤ R * (M * R) ^ n := by
  induction n with
  | zero => exact fun {s v} hs hv hM x ↦ by simpa [chainK] using hR _ (hs 0) x
  | succ n ih =>
    intro s v hs hv hM x
    have hc := continuous_chainK g hh hz n x (fun j ↦ (hs (j + 1)).1) fun j ↦ hv (j + 1)
    refine (integral_norm_heatU_le g hh hz (hs 0).1 (hR _ (hs 0)) ((hv 0).mul hc)).trans ?_
    have h1 : ∫ y : WithMetric g, ‖v 0 y.ofWithMetric * chainK g h z n (fun j ↦ s (j + 1))
        (fun j ↦ v (j + 1)) x y.ofWithMetric‖ ∂(vol g) ≤ M * (R * (M * R) ^ n) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (fun j ↦ hs (j + 1)) (fun j ↦ hv (j + 1))
        (fun j ↦ hM (j + 1)) x) hM0)
      rw [← integral_const_mul]
      refine integral_mono (((hv 0).mul hc).integrable_vol g).norm
        ((hc.integrable_vol g).norm.const_mul M) fun y ↦ ?_
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM 0 _) (norm_nonneg _)
    calc _ ≤ R * (M * (R * (M * R) ^ n)) := mul_le_mul_of_nonneg_left h1 hR0
      _ = _ := by ring

/-- The kernel of a chain away from the supports of the multipliers. -/
theorem norm_chainK_far_le {R M K δ : ℝ} (hR0 : 0 ≤ R) (hM0 : 0 ≤ M) (hK0 : 0 ≤ K)
    (hR : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : X,
      ∫ y : WithMetric g, ‖kerP g h (heatFn z t) x y.ofWithMetric‖ ∂(vol g) ≤ R)
    (hK : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, δ ≤ gdist g x y → ‖kerP g h (heatFn z t) x y‖ ≤ K)
    {S : Set X} {y : X} (hy : ∀ x ∈ S, δ ≤ gdist g x y) (n : ℕ) :
    ∀ {s : ℕ → ℝ} {v : ℕ → X → ℂ}, (∀ j, s j ∈ Ioc (0 : ℝ) 1) → (∀ j, Continuous (v j)) →
    (∀ j x, ‖v j x‖ ≤ M) → (∀ j x, v j x ≠ 0 → x ∈ S) → ∀ x ∈ S,
    ‖chainK g h z n s v x y‖ ≤ K * (M * R) ^ n := by
  cases n with
  | zero => exact fun {s v} hs hv hM hS x hx ↦ by simpa [chainK] using hK _ (hs 0) x y (hy x hx)
  | succ n =>
    intro s v hs hv hM hS x hx
    have hc := continuous_chainK g hh hz n x (fun j ↦ (hs (j + 1)).1) fun j ↦ hv (j + 1)
    refine (norm_heatU_le_of_off g (K := K) y ((hv 0).mul hc) fun y' hy' ↦ ?_).trans ?_
    · refine hK _ (hs 0) _ _ ?_
      rw [gdist_comm]
      exact hy _ (hS 0 _ (left_ne_zero_of_mul hy'))
    · have h1 : ∫ y : WithMetric g, ‖v 0 y.ofWithMetric * chainK g h z n (fun j ↦ s (j + 1))
          (fun j ↦ v (j + 1)) x y.ofWithMetric‖ ∂(vol g) ≤ M * (R * (M * R) ^ n) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_norm_chainK_le g hh hz hR0 hM0 hR n
          (fun j ↦ hs (j + 1)) (fun j ↦ hv (j + 1)) (fun j ↦ hM (j + 1)) x) hM0)
        rw [← integral_const_mul]
        refine integral_mono (((hv 0).mul hc).integrable_vol g).norm
          ((hc.integrable_vol g).norm.const_mul M) fun y ↦ ?_
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM 0 _) (norm_nonneg _)
      calc _ ≤ K * (M * (R * (M * R) ^ n)) := mul_le_mul_of_nonneg_left h1 hK0
        _ = _ := by ring

/-- **The part of a cycle outside of the chart.** -/
theorem norm_integral_far_le {R M K δ D : ℝ} (hR0 : 0 ≤ R) (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (hD : 0 ≤ D)
    (hR : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : X,
      ∫ y : WithMetric g, ‖kerP g h (heatFn z t) x y.ofWithMetric‖ ∂(vol g) ≤ R)
    (hK : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, δ ≤ gdist g x y → ‖kerP g h (heatFn z t) x y‖ ≤ K)
    {S : Set X} {c : X → ℂ} (hc : ∀ y, ‖c y‖ ≤ D) (hcS : ∀ y, c y ≠ 0 → ∀ x ∈ S, δ ≤ gdist g x y)
    (n n' : ℕ) {s s' : ℕ → ℝ} {v v' : ℕ → X → ℂ} (hs : ∀ j, s j ∈ Ioc (0 : ℝ) 1)
    (hs' : ∀ j, s' j ∈ Ioc (0 : ℝ) 1) (hv : ∀ j, Continuous (v j)) (hv' : ∀ j, Continuous (v' j))
    (hM : ∀ j x, ‖v j x‖ ≤ M) (hM' : ∀ j x, ‖v' j x‖ ≤ M) (hS : ∀ j x, v j x ≠ 0 → x ∈ S)
    {x : X} (hx : x ∈ S) :
    ‖∫ y : WithMetric g, c y.ofWithMetric * (chainK g h z n s v x y.ofWithMetric *
      chainK g h z n' s' v' x y.ofWithMetric) ∂(vol g)‖ ≤
      D * (K * (M * R) ^ n) * (R * (M * R) ^ n') := by
  have hc' := continuous_chainK g hh hz n' x (fun j ↦ (hs' j).1) hv'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (integral_norm_chainK_le g hh hz hR0 hM0 hR n' hs' hv' hM' x) (by positivity))
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hc'.integrable_vol g).norm.const_mul _)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases h0 : c y.ofWithMetric = 0
  · rw [h0, norm_zero, zero_mul]; positivity
  · exact mul_le_mul (hc _) (norm_chainK_far_le g hh hz hR0 hM0 hK0 hR hK (hcS _ h0) n hs hv hM hS
      x hx) (norm_nonneg _) hD

end Far

end HearSurface
