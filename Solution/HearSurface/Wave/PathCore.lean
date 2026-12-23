module

public import Solution.HearSurface.Wave.PathChart

/-!
# The data of a closed path and its amplitude in a chart

* `PathData`: the cutoffs, the radii and the varied vertices of an integral of a closed path.
* `PathData.IsNonstat`: the phases of the paths have no stationary point in the varied variables on
  the support of the cutoffs, uniformly on a set of metrics.
* `PathData.wBd_cut`, `PathData.chartAmp_eventuallyEq_zero`: the bounds of the cutoff and the
  support of the amplitude in a chart.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The radii of `ℛ` lie between `1/2` and `1`. -/
theorem waveR_bounds {r : ℝ} (hr : r ∈ waveR) : 1 / 2 < r ∧ r < 1 := by
  have h3 : √3 < 1.9 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3' : (1.7 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h4 : 1 / 1.9 < 1 / √3 := one_div_lt_one_div_of_lt (by linarith) h3
  have h5 : 1 / √3 < 1 / 1.7 := one_div_lt_one_div_of_lt (by norm_num) h3'
  obtain ⟨h1, h2⟩ := hr
  norm_num at *
  constructor <;> linarith

/-- **The data of an integral of a closed path** with `n` edges, for an atlas of radius `r₀`:

* the vertex `pr j` before `j`, and the set `J` of the varied vertices;
* the cutoff `χ` of the total time, supported in `[T/2, 2T]`;
* a smooth bounded factor `G` of the vertices and the times that vanishes outside a closed set `W`;
* the distance cutoff `ψ`, which vanishes from a distance below `r₁ < r₀` on;
* the internal cutoff `Ξ` and a bound `M` of the momenta;
* the bounds `b_j` of the lengths of the momenta of the plane waves. -/
structure PathData {β₀ : Metric S} (A : WaveAtlas β₀) (n : ℕ) [NeZero n] where
  /-- The vertex before a vertex. -/
  pr : Fin n → Fin n
  /-- The varied vertices. -/
  J : Finset (Fin n)
  /-- The time. -/
  T : ℝ
  /-- The bound of the momenta. -/
  M : ℝ
  /-- The bound of the lengths of the edges. -/
  r₁ : ℝ
  /-- The cutoff of the total time. -/
  χ : ℝ → ℝ
  /-- The further factor. -/
  G : (Fin n → S) → (Fin n → ℝ) → ℂ
  /-- The closed set that contains the support of the further factor. -/
  W : Set ((Fin n → S) × (Fin n → ℝ))
  /-- The distance cutoff. -/
  ψ : ℝ → ℝ
  /-- The internal cutoff. -/
  Ξ : ℝ → ℝ
  /-- The bounds of the momenta of the plane waves. -/
  b : Fin n → ℝ
  pr_near : ∀ (g : Metric S) (x : Fin n → S), (∀ j, gdist g (x j) (x (pr j)) < A.r₀) →
    ∀ j, gdist g (x 0) (x j) < 7 * A.r₀
  T_pos : 0 < T
  M_pos : 0 < M
  M_ge : 36 < M ^ 2
  T_lt : 2 * T < M ^ 2
  r₁_lt : r₁ < A.r₀
  smooth_χ : ContDiff ℝ ∞ χ
  tsupport_χ : tsupport χ ⊆ Icc (T / 2) (2 * T)
  continuous_G : Continuous fun q : (Fin n → ℝ) × (Fin n → S) ↦ G q.2 q.1
  smooth_G : ∀ p : S, ContDiffOn ℝ ∞ (fun q : (Fin n → E2) × (Fin n → ℝ) ↦
    G (fun j ↦ (extChartAt (𝓡 2) p).symm (q.1 j)) q.2)
      ((Set.pi univ fun _ ↦ (extChartAt (𝓡 2) p).target) ×ˢ univ)
  norm_G : ∀ x t, ‖G x t‖ ≤ 1
  isClosed_W : IsClosed W
  G_eq_zero : ∀ x t, (x, t) ∉ W → G x t = 0
  cutoff_ψ : IsCutoff A.r₀ ψ
  ψ_eq_zero : ∃ r < r₁, ∀ d, r ≤ d → ψ d = 0
  smooth_Ξ : ContDiff ℝ ∞ Ξ
  Ξ_eq_zero : ∀ μ, 36 ≤ μ → Ξ μ = 0

namespace PathData

variable {β₀ : Metric S} {A : WaveAtlas β₀} {n : ℕ} [NeZero n] (P : PathData A n)

/-- The complex internal cutoff. -/
abbrev Ξc : ℝ → ℂ := fun μ ↦ (P.Ξ μ : ℂ)

theorem isTest : IsTestFnBelow 36 P.Ξc :=
  ⟨Complex.ofRealCLM.contDiff.comp P.smooth_Ξ, fun lam h ↦ by simp [P.Ξ_eq_zero lam h]⟩

theorem χ_eq_zero {s : ℝ} (hs : 2 * P.T < s) : P.χ s = 0 := by
  by_contra h
  exact absurd (P.tsupport_χ (subset_tsupport _ h)).2 (not_le.2 hs)

theorem r₁_pos : 0 < P.r₁ := by
  obtain ⟨r, hr, h0⟩ := P.ψ_eq_zero
  obtain ⟨-, h1, -⟩ := P.cutoff_ψ
  by_contra hle
  have := h1.self_of_nhds
  rw [h0 0 (by linarith)] at this
  exact zero_ne_one this

/-- **No stationary points**, uniformly for the metrics of `𝒱`. The variables range over the
vertices in the compact pieces of the atlas, the momenta and the times in the supports of the
cutoffs, the radii in `ℛ` and the momenta of the plane waves of lengths at most `b_j`. -/
def IsNonstat (𝒱 : Set (Metric S)) : Prop :=
  ∃ c > (0 : ℝ), ∀ β ∈ 𝒱, ∀ p ∈ A.t, ∀ r ∈ waveR, ∀ (θ : Fin n → E2) (y : PathVar n),
    y ∈ pathDom β p P.pr (A.K' p) P.r₁ P.M →
    2 * r * ∑ j, ‖y.2.2 j‖ ^ 2 ∈ Icc (P.T / 2) (2 * P.T) →
    ((fun j ↦ (extChartAt (𝓡 2) p).symm (y.1 j)), fun j ↦ ‖y.2.2 j‖ ^ 2) ∈ P.W →
    (∀ j ∈ P.J, covNorm β p (y.1 j) (θ j) ≤ P.b j) →
    c ≤ gradSq pathDir (fun b _ ↦ pathWeight P.J b) (chartPhase β p P.pr P.J r θ) y

/-- The cutoff of the amplitude in the chart at `p`, with a function `f` of the first vertex. -/
def cut (p : S) (f : S → ℝ) (r : ℝ) (y : PathVar n) : ℂ :=
  P.χ (2 * r * ∑ j, ‖y.2.2 j‖ ^ 2) * (P.G (fun j ↦ (extChartAt (𝓡 2) p).symm (y.1 j))
    (fun j ↦ ‖y.2.2 j‖ ^ 2) * f ((extChartAt (𝓡 2) p).symm (y.1 0)))

/-- The set that contains the support of the amplitude. -/
def dom (β : Metric S) (p : S) (φ : Fin n → E2 → ℝ) (r : ℝ) : Set (PathVar n) :=
  {y | y ∈ pathDom β p P.pr (A.K' p) P.r₁ P.M ∧ (∀ j, y.1 j ∈ tsupport (φ j)) ∧
    2 * r * ∑ j, ‖y.2.2 j‖ ^ 2 ∈ tsupport P.χ ∧
    ((fun j ↦ (extChartAt (𝓡 2) p).symm (y.1 j)), fun j ↦ ‖y.2.2 j‖ ^ 2) ∈ P.W}

section Amplitude

variable {p : S} (hp : p ∈ A.t) {f : S → ℝ}
  (hf : tsupport f ⊆ {x | x ∈ (extChartAt (𝓡 2) p).source ∧ extChartAt (𝓡 2) p x ∈ A.K p})
  {φ : Fin n → E2 → ℝ} (hφt : ∀ j, tsupport (φ j) ⊆ (extChartAt (𝓡 2) p).target)
include hp hf hφt

/-- **The support of the amplitude.** -/
theorem chartAmp_eventuallyEq_zero {β : Metric S} (hβ : β ∈ A.𝒰) (h : ℝ) {r : ℝ} (hr : r ∈ waveR)
    (l : Fin n → ℕ) {y : PathVar n} (hy : y ∉ P.dom β p φ r) :
    chartAmp β h P.Ξc P.ψ p P.pr l φ (P.cut p f r) =ᶠ[𝓝 y] 0 := by
  have hr1 := waveR_bounds hr
  -- a factor of the product that vanishes near `y`
  have hfac : ∀ j, (∀ᶠ y' : PathVar n in 𝓝 y, (((chartDensity β p (y'.1 j) : ℂ) *
      (φ j (y'.1 j) : ℂ)) * (inCharts₂ p p (propSpatial β P.ψ (l j)) (y'.1 j, y'.1 (P.pr j)) *
        propSymbol h P.Ξc (l j) (‖y'.2.2 j‖ ^ 2, y'.2.1 j))) = 0) →
      chartAmp β h P.Ξc P.ψ p P.pr l φ (P.cut p f r) =ᶠ[𝓝 y] 0 := fun j hj ↦ by
    filter_upwards [hj] with y' hy'
    rw [chartAmp, Finset.prod_eq_zero (Finset.mem_univ j) hy', mul_zero, Pi.zero_apply]
  have hcut : (∀ᶠ y' in 𝓝 y, P.cut p f r y' = 0) →
      chartAmp β h P.Ξc P.ψ p P.pr l φ (P.cut p f r) =ᶠ[𝓝 y] 0 := fun hj ↦ by
    filter_upwards [hj] with y' hy'
    rw [chartAmp, hy', zero_mul, Pi.zero_apply]
  by_cases h1 : ∀ j, y.1 j ∈ tsupport (φ j)
  swap
  · push Not at h1
    obtain ⟨j, hj⟩ := h1
    have hc : ContinuousAt (fun y' : PathVar n ↦ y'.1 j) y := by fun_prop
    refine hfac j ?_
    filter_upwards [hc.eventually (notMem_tsupport_iff_eventuallyEq.1 hj)] with y' hy'
    rw [show φ j (y'.1 j) = 0 from hy']; simp
  have ht : ∀ j, y.1 j ∈ (extChartAt (𝓡 2) p).target := fun j ↦ hφt j (h1 j)
  have hcS : ∀ j, ContinuousAt (fun y' : PathVar n ↦ (extChartAt (𝓡 2) p).symm (y'.1 j)) y :=
    fun j ↦ ContinuousAt.comp (g := (extChartAt (𝓡 2) p).symm)
      (continuousAt_extChartAt_symm'' (ht j)) (by fun_prop)
  have hcs : Continuous fun y' : PathVar n ↦ 2 * r * ∑ j, ‖y'.2.2 j‖ ^ 2 := by fun_prop
  by_cases h2 : 2 * r * ∑ j, ‖y.2.2 j‖ ^ 2 ∈ tsupport P.χ
  swap
  · refine hcut ?_
    filter_upwards [hcs.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 h2)] with y' hy'
    rw [cut, show P.χ (2 * r * ∑ j, ‖y'.2.2 j‖ ^ 2) = 0 from hy']; simp
  by_cases h3 : ((fun j ↦ (extChartAt (𝓡 2) p).symm (y.1 j)), fun j ↦ ‖y.2.2 j‖ ^ 2) ∈ P.W
  swap
  · refine hcut ?_
    have hc : ContinuousAt (fun y' : PathVar n ↦ (((fun j ↦ (extChartAt (𝓡 2) p).symm (y'.1 j)),
        fun j ↦ ‖y'.2.2 j‖ ^ 2) : (Fin n → S) × (Fin n → ℝ))) y :=
      (continuousAt_pi.2 hcS).prodMk (by fun_prop)
    filter_upwards [hc.eventually (P.isClosed_W.isOpen_compl.mem_nhds h3)] with y' hy'
    rw [cut, P.G_eq_zero _ _ hy']; simp
  by_cases h4 : (extChartAt (𝓡 2) p).symm (y.1 0) ∈ tsupport f
  swap
  · refine hcut ?_
    filter_upwards [(hcS 0).eventually (notMem_tsupport_iff_eventuallyEq.1 h4)] with y' hy'
    rw [cut, show f ((extChartAt (𝓡 2) p).symm (y'.1 0)) = 0 from hy']; simp
  by_cases h5 : ∀ j, inCharts₂ p p (gdist β) (y.1 j, y.1 (P.pr j)) ≤ P.r₁
  swap
  · push Not at h5
    obtain ⟨j, hj⟩ := h5
    obtain ⟨r', hr', hψ0⟩ := P.ψ_eq_zero
    have hc : ContinuousAt (fun y' : PathVar n ↦
        inCharts₂ p p (gdist β) (y'.1 j, y'.1 (P.pr j))) y :=
      ContinuousAt.comp (g := fun q : S × S ↦ gdist β q.1 q.2) (continuous_gdist β).continuousAt
        ((hcS j).prodMk (hcS (P.pr j)))
    refine hfac j ?_
    filter_upwards [hc.eventually (lt_mem_nhds (hr'.trans hj))] with y' hy'
    have : P.ψ (gdist β ((extChartAt (𝓡 2) p).symm (y'.1 j))
        ((extChartAt (𝓡 2) p).symm (y'.1 (P.pr j)))) = 0 := hψ0 _ (le_of_lt hy')
    simp only [inCharts₂, propSpatial, this]; simp
  by_cases h6 : ∀ j, ‖y.2.1 j‖ ≤ P.M
  swap
  · push Not at h6
    obtain ⟨j, hj⟩ := h6
    have hc : Continuous fun y' : PathVar n ↦ ‖y'.2.1 j‖ := by fun_prop
    refine hfac j ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hj)] with y' hy'
    have hy'' : P.M < ‖y'.2.1 j‖ := hy'
    rw [propSymbol_eq_zero P.isTest h (l j) (by
      have h7 := P.M_pos
      have h8 := P.M_ge
      show 36 < ‖y'.2.1 j‖ ^ 2
      nlinarith)]
    simp
  -- the remaining conditions
  exfalso
  refine hy ⟨⟨fun j ↦ ?_, h5, h6, fun j ↦ ?_⟩, h1, h2, h3⟩
  · obtain ⟨hs, hK⟩ := hf h4
    have h7 := A.near β hβ p hp ((extChartAt (𝓡 2) p).symm (y.1 j)) _ hs hK
      (P.pr_near β (fun j ↦ (extChartAt (𝓡 2) p).symm (y.1 j)) (fun j ↦ (h5 j).trans_lt P.r₁_lt) j)
    rw [(extChartAt (𝓡 2) p).right_inv (ht j)] at h7
    exact h7.2
  · have h7 := (P.tsupport_χ h2).2
    have h8 := Finset.single_le_sum (f := fun j ↦ ‖y.2.2 j‖ ^ 2) (fun i _ ↦ sq_nonneg _)
      (Finset.mem_univ j)
    have h9 : 0 ≤ ∑ j, ‖y.2.2 j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h10 := P.T_lt
    exact le_of_sq_le_sq (by nlinarith) P.M_pos.le

omit hp hf hφt in
/-- **The bounds of the cutoff.** -/
theorem wBd_cut (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) (hK : A.K' p ⊆ (extChartAt (𝓡 2) p).target)
    (hKc : IsCompact (A.K' p)) {κ : Type} {lam : κ → ℝ} (hl : ∀ k, 1 ≤ lam k) (β : κ → Metric S)
    {r : κ → ℝ} (hr : ∀ k, r k ∈ waveR) (N : ℕ) :
    WBd lam N 0 (fun k ↦ P.dom (β k) p φ (r k)) fun k ↦ P.cut p f (r k) := by
  set Q : PathVar n × ℝ → ℂ := fun q ↦ P.cut p f q.2 q.1
  set O : Set (PathVar n × ℝ) :=
    {q | ∀ j, q.1.1 j ∈ (extChartAt (𝓡 2) p).target} with hO
  have hOo : IsOpen O := by
    simp only [hO, ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ (isOpen_extChartAt_target p).preimage (by fun_prop)
  have hQ : ContDiffOn ℝ ∞ Q O := by
    have hs : ContDiff ℝ ∞ fun q : PathVar n × ℝ ↦ (fun j ↦ ‖q.1.2.2 j‖ ^ 2 : Fin n → ℝ) :=
      contDiff_pi.2 fun j ↦ ContDiff.norm_sq ℝ (by fun_prop)
    have hs' : ContDiff ℝ ∞ fun q : PathVar n × ℝ ↦ 2 * q.2 * ∑ j, ‖q.1.2.2 j‖ ^ 2 :=
      (contDiff_const.mul contDiff_snd).mul (ContDiff.sum fun j _ ↦ contDiff_pi.1 hs j)
    refine ContDiffOn.mul ?_ (ContDiffOn.mul ?_ ?_)
    · exact (Complex.ofRealCLM.contDiff.comp (P.smooth_χ.comp hs')).contDiffOn
    · have h1 : ContDiffOn ℝ ∞ (fun q : PathVar n × ℝ ↦
          ((q.1.1, fun j ↦ ‖q.1.2.2 j‖ ^ 2) : (Fin n → E2) × (Fin n → ℝ))) O :=
        (contDiff_fst.fst.prodMk hs).contDiffOn
      exact (P.smooth_G p).comp h1 fun q hq ↦ ⟨fun j _ ↦ hq j, mem_univ _⟩
    · have h1 : ContDiffOn ℝ ∞ (fun z ↦ f ((extChartAt (𝓡 2) p).symm z))
          (extChartAt (𝓡 2) p).target := contDiffOn_inChart hf p
      have h2 : ContDiffOn ℝ ∞ (fun q : PathVar n × ℝ ↦ f ((extChartAt (𝓡 2) p).symm (q.1.1 0))) O :=
        h1.comp (f := fun q : PathVar n × ℝ ↦ q.1.1 0) (by fun_prop) fun q hq ↦ hq 0
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn h2
  have hbox : ∀ k, ∀ y ∈ P.dom (β k) p φ (r k), y ∈ pathBox n (A.K' p) P.M := fun k y hy ↦
    pathDom_subset_pathBox _ _ _ _ _ P.M_pos.le hy.1
  obtain ⟨R, hR⟩ := (isCompact_pathBox n hKc P.M).isBounded.exists_norm_le
  have h1 : WMap lam N (fun k ↦ P.dom (β k) p φ (r k)) fun k y ↦ ((y, r k) : PathVar n × ℝ) :=
    (WMap.linear hl N (ContinuousLinearMap.id ℝ (PathVar n)) fun k y hy ↦ hR y (hbox k y hy)).prodMk
      hl (WMap.const_family hl N (C := 1) fun k ↦ by
        have := waveR_bounds (hr k)
        rw [Real.norm_eq_abs, abs_of_pos] <;> linarith)
  refine (h1.fixed_comp hl hOo hQ ((isCompact_pathBox n hKc P.M).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_ ?_).wBd hl
  · rintro q ⟨hq, -⟩ j
    exact hK (hq.1 j (mem_univ j))
  · intro k y hy
    have := waveR_bounds (hr k)
    exact ⟨hbox k y hy, by linarith, by linarith⟩

end Amplitude

end PathData

end HearSurface
