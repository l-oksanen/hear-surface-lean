module

public import Solution.HearSurface.LocalTests.WaveEdge

/-!
# The error of the heat semigroup on a plane wave

The function `heatWaveFn x₀ h θ z Φ q` is the plane wave `e^{iy·θ/h} e^{-zΦ(y)} q(y)` in the chart at
`x₀`.
The main result is `HearSurface.exists_edge`: the heat semigroup maps it to the plane wave with the
weight `Φ + s |θ|²` and another symbol, up to an error of every order in `h`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- A function that vanishes outside of a closed set is continuous if it is continuous at the points
of the set. -/
theorem continuous_of_zero_off {T F : Type*} [TopologicalSpace T] [TopologicalSpace F] [Zero F]
    {K : Set E2} (hK : IsClosed K) {f : T × E2 → F} (h0 : ∀ p : T × E2, p.2 ∉ K → f p = 0)
    (h1 : ∀ p : T × E2, p.2 ∈ K → ContinuousAt f p) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : p.2 ∈ K
  · exact h1 p hp
  · refine (continuousAt_const (y := (0 : F))).congr ?_
    filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds hp] with q hq
    exact (h0 q hq).symm

/-- A continuous family of functions with support in a compact subset of a chart is continuous on the
surface. -/
theorem continuous_chartFn_param {T F : Type*} [TopologicalSpace T] [TopologicalSpace F] [Zero F]
    {x₀ : X} {K : Set E2} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target)
    {u : T → E2 → F} (hu : Continuous fun p : T × E2 ↦ u p.1 p.2)
    (h0 : ∀ t y, y ∉ K → u t y = 0) : Continuous fun p : T × X ↦ chartFn x₀ (u p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : p.2 ∈ (chartAt E2 x₀).source
  · have hs : IsOpen (chartAt E2 x₀).source := (chartAt E2 x₀).open_source
    have h1 : ContinuousAt (fun q : T × X ↦ u q.1 (extChartAt (𝓡 2) x₀ q.2)) p := by
      refine hu.continuousAt.comp (f := fun q : T × X ↦ (q.1, extChartAt (𝓡 2) x₀ q.2)) ?_
      refine continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) ?_ continuousAt_snd)
      exact continuousAt_extChartAt' (by rwa [extChartAt_source])
    refine h1.congr ?_
    filter_upwards [(hs.preimage continuous_snd).mem_nhds hp] with q hq
    have hq' : q.2 ∈ (chartAt E2 x₀).source := hq
    simp only [chartFn, indicator_of_mem hq', Function.comp_apply]
  · set S := (extChartAt (𝓡 2) x₀).symm '' K
    have hS : IsClosed S := (hK.image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hKt)).isClosed
    have hpS : p.2 ∉ S := by
      rintro ⟨y, hy, hyp⟩
      exact hp (hyp ▸ by simpa [extChartAt_source] using (extChartAt (𝓡 2) x₀).map_target (hKt hy))
    refine (continuousAt_const (y := (0 : F))).congr ?_
    filter_upwards [(hS.isOpen_compl.preimage continuous_snd).mem_nhds hpS] with q hq
    by_cases hqs : q.2 ∈ (chartAt E2 x₀).source
    · have h2 : extChartAt (𝓡 2) x₀ q.2 ∉ K := fun h ↦ hq ⟨_, h,
        (extChartAt (𝓡 2) x₀).left_inv (by rwa [extChartAt_source])⟩
      simp only [chartFn, indicator_of_mem hqs, Function.comp_apply, h0 _ _ h2]
    · exact (indicator_of_notMem hqs _).symm

/-- **Differentiation under the integral** over a compact space. -/
theorem hasDerivAt_integral_of_continuous {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F F' : ℝ → α → ℂ} (hF : Continuous fun p : ℝ × α ↦ F p.1 p.2)
    (hF' : Continuous fun p : ℝ × α ↦ F' p.1 p.2)
    (hd : ∀ t x, HasDerivAt (fun t ↦ F t x) (F' t x) t) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, F t x ∂μ) (∫ x, F' t x ∂μ) t := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod (isCompact_univ (X := α))).exists_bound_of_continuousOn
    hF'.continuousOn
  have hc : ∀ {G : ℝ → α → ℂ}, (Continuous fun p : ℝ × α ↦ G p.1 p.2) → ∀ s, Continuous (G s) :=
    fun hG s ↦ hG.comp (continuous_const.prodMk continuous_id)
  have hi : ∀ {f : α → ℂ}, Continuous f → AEStronglyMeasurable f μ := fun hf ↦
    (hf.stronglyMeasurable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  have hi' : ∀ {f : α → ℂ}, Continuous f → Integrable f μ := fun {f} hf ↦ by
    obtain ⟨D, hD⟩ := (isCompact_univ (X := α)).exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound (hi hf) D (Eventually.of_forall fun x ↦ hD x (mem_univ x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds t one_pos) (Eventually.of_forall fun s ↦ hi (hc hF s)) (hi' (hc hF t))
    (hi (hc hF' t)) (Eventually.of_forall fun x s hs ↦
      hC (s, x) ⟨Metric.ball_subset_closedBall hs, mem_univ x⟩) (integrable_const C)
    (Eventually.of_forall fun x s _ ↦ hd s x)).2

/-- The plane wave `e^{iy·θ/h} e^{-zΦ(y)} q(y)` in the chart at `x₀`. -/
def heatWaveFn (x₀ : X) (h : ℝ) (θ : E2) (z : ℂ) (Φ : E2 → ℝ) (q : E2 → ℂ) : X → ℂ :=
  chartFn x₀ fun y ↦ phase h θ y * (Complex.exp (-(z * Φ y)) * q y)

/-- A uniform bound of the rows of the heat kernels of a family. -/
def HeatRows {ι : Type} (β : ι → Metric X) (h : ι → ℝ) (B : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, z.re = 1 / 2 → ∀ x : X,
    ∫ y : WithMetric (β i), ‖kerP (β i) (h i) (heatFn z s) x y.ofWithMetric‖ ∂(vol (β i)) ≤
      C * (1 + ‖z‖) ^ B

/-- The symbols with support in `K`. -/
def SymS {κ : Type*} (lam : κ → ℝ) (K : Set E2) (A : ℕ) (q : κ → ℂ → E2 → ℝ → E2 → ℂ) : Prop :=
  Sym lam K 0 A q ∧ (∀ k z ξ τ y, y ∉ K → q k z ξ τ y = 0) ∧ ∀ k z ξ τ y, q k z ξ τ y = q k z ξ 0 y

section Edge

variable {ι κ : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ} {x₀ : X} {K : Set E2}

/-- **The heat semigroup on a plane wave.** -/
theorem exists_edge (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hβ : IsBackground σ β h)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {B : ℕ} {CR : ℝ}
    (hrow : HeatRows β h B CR) (i : κ → ι) {η : κ → E2} {M : ℝ}
    (hη : ∀ k, ‖η k‖ ≤ M) {Φ : κ → E2 → E2 → ℝ}
    (hΦ : Sym (lamOf h σ i) K (-2) 0 fun p _ ξ _ y ↦ (Φ p ξ y : ℂ))
    (hΦ0 : ∀ p ξ, ∀ y ∈ K, 0 ≤ Φ p ξ y) {s : κ → ℝ} (hs : ∀ p, s p ∈ Ioc 0 1) {A : ℕ}
    {Q₀ : κ → ℂ → E2 → ℝ → E2 → ℂ} (hQ : SymS (lamOf h σ i) K A Q₀) (N : ℕ) :
    ∃ Q Q₁, SymS (lamOf h σ i) K (A + 3 * N) Q ∧ SymS (lamOf h σ i) K (A + 3 * N) Q₁ ∧
      (∀ k z ξ τ y, Q k z ξ τ y = Q₀ k z ξ τ y + (h (i k) ^ (1 - σ) : ℝ) * Q₁ k z ξ τ y) ∧
      ∃ C, 0 ≤ C ∧ ∀ p z ξ, z.re = 1 / 2 → ∀ x,
        ‖heatWaveFn x₀ (h (i p)) (ξ + η p) z
            (fun y ↦ Φ p ξ y + s p * covSq (β (i p)) x₀ (ξ + η p) y) (Q p z ξ 0) x -
          heatU (β (i p)) (h (i p)) z (s p) (heatWaveFn x₀ (h (i p)) (ξ + η p) z (Φ p ξ)
            (Q₀ p z ξ 0)) x‖ ≤
          C * (h (i p) ^ (1 - σ)) ^ (N + 1) * (1 + ‖z‖) ^ (A + 3 * N + 3 + B) *
            (1 + ‖ξ‖) ^ (2 * (A + 3 * N + 3)) := by
  have hl := one_le_lamOf hσ hβ i
  have hKc : IsClosed K := hK.isClosed
  set Ψ : κ → ℂ → E2 → ℝ → E2 → ℂ := fun p _ ξ τ y ↦
    ((Φ p ξ y + τ * covSq (β (i p)) x₀ (ξ + η p) y : ℝ) : ℂ) with hΨdef
  have hcov := sym_covSq hσ hβ hK hKt i hη
  have hΨ : Sym (lamOf h σ i) K (-2) 0 Ψ :=
    (hΦ.add (((Sym.tau_mem hl).mul hl hcov).weaken (by simp) (by simp))).congr'
      fun p z ξ τ y ↦ by simp only [hΨdef]; push_cast; rfl
  obtain ⟨Q, Q₁, R, ⟨hQ', hQs⟩, ⟨hQ₁, hQ₁s⟩, ⟨hR, hRs⟩, he, h0, hd⟩ :=
    exists_edge_symbol hσ hσ1 hβ hK hKt i hη hΨ hQ.1 hQ.2.1 hQ.2.2 N
  obtain ⟨r, hr, hrs, hre⟩ := exists_conjWaveOp_symbol hσ hσ1 hβ hK hKt i hη hΨ hQ' hQs
  obtain ⟨CB, hCB0, hCB⟩ := hR.exists_bound
  have hcov0 : ∀ p ξ, ∀ y ∈ K, 0 ≤ covSq (β (i p)) x₀ (ξ + η p) y := fun p ξ y hy ↦ by
    rw [← (covNorm_sq _ x₀ (hKt hy) _).1]; exact sq_nonneg _
  refine ⟨fun k z ξ _ y ↦ Q k z ξ (s k) y, fun k z ξ _ y ↦ Q₁ k z ξ (s k) y,
    ⟨hQ'.freeze hl fun k ↦ ⟨(hs k).1.le, (hs k).2⟩, fun k z ξ τ y hy ↦ hQs _ _ _ _ _ hy,
      fun _ _ _ _ _ ↦ rfl⟩,
    ⟨hQ₁.freeze hl fun k ↦ ⟨(hs k).1.le, (hs k).2⟩, fun k z ξ τ y hy ↦ hQ₁s _ _ _ _ _ hy,
      fun _ _ _ _ _ ↦ rfl⟩,
    fun k z ξ τ y ↦ by beta_reduce; rw [he, hQ.2.2 k z ξ (s k), hQ.2.2 k z ξ τ],
    CB * CR, mul_nonneg hCB0 hrow.1, fun p z ξ hz x ↦ ?_⟩
  set g := β (i p)
  set t := h (i p)
  set ζ := ξ + η p
  have ht : 0 < t ∧ t ≤ 1 := hβ.1 (i p)
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  set ρ : ℝ := t ^ (1 - σ) with hρdef
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg ht.1.le _
  -- continuity of the functions of the time and the point
  have hcts : ∀ {e : ℤ} {A : ℕ} {q : κ → ℂ → E2 → ℝ → E2 → ℂ}, Sym (lamOf h σ i) K e A q →
      ∀ P : ℝ × E2, P.2 ∈ K → ContinuousAt (fun P : ℝ × E2 ↦ q p z ξ P.1 P.2) P :=
    fun {e A q} hq P hP ↦ (hq.continuousAt p (z, ξ, P.1, P.2) hP).comp
      (f := fun P : ℝ × E2 ↦ (z, ξ, P.1, P.2)) (by fun_prop)
  have hexp : ∀ P : ℝ × E2, P.2 ∈ K → ContinuousAt (fun P : ℝ × E2 ↦
      phase t ζ P.2 * Complex.exp (-(z * Ψ p z ξ P.1 P.2))) P := fun P hP ↦ by
    have h1 := hcts hΨ P hP
    have h2 : Continuous fun P : ℝ × E2 ↦ phase t ζ P.2 :=
      (contDiff_phase t ζ).continuous.comp continuous_snd
    exact h2.continuousAt.mul (h1.const_mul z).neg.cexp
  have hmk : ∀ {q : ℝ → E2 → ℂ}, (∀ P : ℝ × E2, P.2 ∈ K → ContinuousAt (fun P : ℝ × E2 ↦ q P.1 P.2) P) →
      (∀ τ y, y ∉ K → q τ y = 0) → Continuous fun P : ℝ × X ↦ chartFn x₀ (fun y ↦
        phase t ζ y * (Complex.exp (-(z * Ψ p z ξ P.1 y)) * q P.1 y)) P.2 := fun {q} hq hq0 ↦ by
    refine continuous_chartFn_param hK hKt (u := fun τ y ↦
      phase t ζ y * (Complex.exp (-(z * Ψ p z ξ τ y)) * q τ y)) ?_ fun τ y hy ↦ by
        rw [hq0 τ y hy]; ring
    refine continuous_of_zero_off hKc (fun P hP ↦ by rw [hq0 P.1 P.2 hP]; ring) fun P hP ↦ ?_
    refine ((hexp P hP).mul (hq P hP)).congr (Eventually.of_forall fun P ↦ ?_)
    simp only [Pi.mul_apply, mul_assoc]
  set W : ℝ → X → ℂ := fun τ ↦ chartFn x₀ fun y ↦
    phase t ζ y * (Complex.exp (-(z * Ψ p z ξ τ y)) * Q p z ξ τ y) with hWdef
  set Rf : ℝ → X → ℂ := fun τ ↦ chartFn x₀ fun y ↦
    phase t ζ y * (Complex.exp (-(z * Ψ p z ξ τ y)) * ((ρ : ℂ) ^ (N + 1) * R p z ξ τ y)) with hRfdef
  set W' : ℝ → X → ℂ := fun τ ↦ chartFn x₀ fun y ↦
    phase t ζ y * (Complex.exp (-(z * Ψ p z ξ τ y)) * (-(z * covSq g x₀ ζ y * Q p z ξ τ y) +
      (-(ρ * r p z ξ τ y) + (ρ : ℂ) ^ (N + 1) * R p z ξ τ y))) with hW'def
  have hWc : Continuous fun P : ℝ × X ↦ W P.1 P.2 := hmk (hcts hQ') fun τ y hy ↦ hQs _ _ _ _ _ hy
  have hRc : Continuous fun P : ℝ × X ↦ Rf P.1 P.2 :=
    hmk (q := fun τ y ↦ (ρ : ℂ) ^ (N + 1) * R p z ξ τ y) (fun P hP ↦ (hcts hR P hP).const_mul _) fun τ y hy ↦ by rw [hRs _ _ _ _ _ hy, mul_zero]
  have hW'c : Continuous fun P : ℝ × X ↦ W' P.1 P.2 :=
    hmk (q := fun τ y ↦ -(z * covSq g x₀ ζ y * Q p z ξ τ y) +
      (-(ρ * r p z ξ τ y) + (ρ : ℂ) ^ (N + 1) * R p z ξ τ y))
      (fun P hP ↦ ((((hcts hcov P hP).const_mul z).mul (hcts hQ' P hP)).neg.add
        (((hcts hr P hP).const_mul _).neg.add ((hcts hR P hP).const_mul _))))
      fun τ y hy ↦ by rw [hRs _ _ _ _ _ hy, hrs _ _ _ _ _ hy, hQs _ _ _ _ _ hy]; ring
  -- the time derivative
  have hWd : ∀ τ x, HasDerivAt (fun τ ↦ W τ x) (W' τ x) τ := by
    intro τ x
    by_cases hx : x ∈ (chartAt E2 x₀).source
    · simp only [hWdef, hW'def, chartFn, indicator_of_mem hx, Function.comp_apply]
      set y := extChartAt (𝓡 2) x₀ x
      have h1 : HasDerivAt (fun τ ↦ Ψ p z ξ τ y) (covSq g x₀ ζ y : ℂ) τ := by
        have : HasDerivAt (fun τ : ℝ ↦ Φ p ξ y + τ * covSq g x₀ ζ y) (covSq g x₀ ζ y) τ := by
          simpa using ((hasDerivAt_id τ).mul_const (covSq g x₀ ζ y)).const_add (Φ p ξ y)
        exact this.ofReal_comp
      have h2 := (((h1.const_mul z).neg.cexp).mul (hd p z ξ τ y)).const_mul (phase t ζ y)
      convert h2 using 1
      rw [hre]
      have hρ' : h (i p) ^ (1 - σ) = ρ := rfl
      simp only [hρ', Pi.neg_apply]
      ring
    · simp only [hWdef, hW'def, chartFn, indicator_of_notMem hx]
      exact hasDerivAt_const _ _
  -- the smooth weighted symbol
  have hus : ∀ τ, ContDiff ℝ ∞ fun y ↦ Complex.exp (-(z * Ψ p z ξ τ y)) * Q p z ξ τ y := fun τ ↦ by
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ K
    · exact ((contDiffAt_const.mul (hΨ.contDiffAt p z ξ τ hy)).neg.cexp).mul
        (hQ'.contDiffAt p z ξ τ hy)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hy] with y' hy'
      rw [hQs _ _ _ _ _ hy', mul_zero]
  have hut : ∀ τ, tsupport (fun y ↦ Complex.exp (-(z * Ψ p z ξ τ y)) * Q p z ξ τ y) ⊆ K := fun τ ↦
    closure_minimal (fun y hy ↦ by
      by_contra h
      exact hy (by simp only; rw [hQs _ _ _ _ _ h, mul_zero])) hKc
  have huc : ∀ τ, HasCompactSupport fun y ↦ Complex.exp (-(z * Ψ p z ξ τ y)) * Q p z ξ τ y :=
    fun τ ↦ hK.of_isClosed_subset (isClosed_tsupport _) (hut τ)
  -- the equation of the coefficients
  have hcoef : ∀ k τ, HasDerivAt (fun τ ↦ eigCoeff g (W τ) k)
      (eigCoeff g (Rf τ) k - z * (t ^ 2 * eigenvalue g k : ℝ) * eigCoeff g (W τ) k) τ := by
    intro k τ
    have hec := (continuous_eigenfunctionC g k).withMetric g
    have hlift : ∀ {G : ℝ → X → ℂ}, (Continuous fun P : ℝ × X ↦ G P.1 P.2) →
        Continuous fun P : ℝ × WithMetric g ↦
          G P.1 P.2.ofWithMetric * (eigenfunction g k P.2 : ℂ) := fun {G} hG ↦
      (hG.comp (f := fun P : ℝ × WithMetric g ↦ (P.1, P.2.ofWithMetric)) (continuous_fst.prodMk
        (WithMetric.continuous_ofWithMetric.comp continuous_snd))).mul (hec.comp continuous_snd)
    have h1 := hasDerivAt_integral_of_continuous (μ := vol g)
      (F := fun τ (y : WithMetric g) ↦ W τ y.ofWithMetric * (eigenfunction g k y : ℂ))
      (F' := fun τ (y : WithMetric g) ↦ W' τ y.ofWithMetric * (eigenfunction g k y : ℂ))
      (hlift hWc) (hlift hW'c) (fun τ y ↦ (hWd τ y.ofWithMetric).mul_const _) τ
    refine h1.congr_deriv ?_
    have key := eigCoeff_wave_eq g x₀ ht.1.ne' ζ (hus τ) (huc τ) ((hut τ).trans hKt) k
    set V : X → ℂ := chartFn x₀ fun y ↦ phase t ζ y *
      (((covSq g x₀ ζ y - t ^ 2 * eigenvalue g k : ℝ) : ℂ) *
        (Complex.exp (-(z * Ψ p z ξ τ y)) * Q p z ξ τ y) +
        waveOp g x₀ t ζ (fun y ↦ Complex.exp (-(z * Ψ p z ξ τ y)) * Q p z ξ τ y) y) with hV
    have hVe : ∀ x, W' τ x = Rf τ x - z * (t ^ 2 * eigenvalue g k : ℝ) * W τ x - z * V x := by
      intro x
      by_cases hx : x ∈ (chartAt E2 x₀).source
      · simp only [hWdef, hW'def, hRfdef, hV, chartFn, indicator_of_mem hx, Function.comp_apply]
        set y := extChartAt (𝓡 2) x₀ x
        by_cases hy : y ∈ K
        · rw [waveOp_exp_mul _ _ _ _ _ (hΨ.contDiffAt p z ξ τ hy) (hQ'.contDiffAt p z ξ τ hy),
            ← hre p z ξ τ y]
          push_cast
          ring
        · rw [waveOp_eq_zero, hRs _ _ _ _ _ hy, hrs _ _ _ _ _ hy, hQs _ _ _ _ _ hy]
          · ring
          · filter_upwards [hKc.isOpen_compl.mem_nhds hy] with y' hy'
            rw [hQs _ _ _ _ _ hy', mul_zero]
      · simp only [hWdef, hW'def, hRfdef, hV, chartFn, indicator_of_notMem hx]; ring
    have hsl : ∀ {G : ℝ → X → ℂ}, (Continuous fun P : ℝ × X ↦ G P.1 P.2) → Continuous (G τ) :=
      fun hG ↦ hG.comp (continuous_const.prodMk continuous_id)
    have hVc : Continuous V := by
      have : V = fun x ↦ z⁻¹ * (Rf τ x - z * (t ^ 2 * eigenvalue g k : ℝ) * W τ x - W' τ x) := by
        funext x; rw [hVe]; field_simp; ring
      rw [this]
      exact continuous_const.mul (((hsl hRc).sub (continuous_const.mul (hsl hWc))).sub (hsl hW'c))
    have i1 := integrable_mul_eigenfunction g (hsl hRc) k
    have i2 := integrable_mul_eigenfunction g (hsl hWc) k
    have i3 := integrable_mul_eigenfunction g hVc k
    calc ∫ y : WithMetric g, W' τ y.ofWithMetric * (eigenfunction g k y : ℂ) ∂(vol g)
        = ∫ y : WithMetric g, (Rf τ y.ofWithMetric * (eigenfunction g k y : ℂ) -
            z * (t ^ 2 * eigenvalue g k : ℝ) * (W τ y.ofWithMetric * (eigenfunction g k y : ℂ)) -
            z * (V y.ofWithMetric * (eigenfunction g k y : ℂ))) ∂(vol g) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp only
          rw [hVe]; ring
      _ = eigCoeff g (Rf τ) k - z * (t ^ 2 * eigenvalue g k : ℝ) * eigCoeff g (W τ) k -
            z * eigCoeff g V k := by
          have i12 : Integrable (fun y : WithMetric g ↦ Rf τ y.ofWithMetric * (eigenfunction g k y : ℂ) -
            z * (t ^ 2 * eigenvalue g k : ℝ) * (W τ y.ofWithMetric * (eigenfunction g k y : ℂ)))
              (vol g) := i1.sub (i2.const_mul _)
          rw [integral_sub i12 (i3.const_mul _), integral_sub i1 (i2.const_mul _), integral_const_mul, integral_const_mul]
          rfl
      _ = _ := by rw [key, mul_zero, sub_zero]
  -- the bound of the source
  have hsrc : ∀ τ ∈ Icc 0 (s p), ∀ x, ‖Rf τ x‖ ≤
      CB * ρ ^ (N + 1) * (1 + ‖z‖) ^ (A + 3 * N + 3) * (1 + ‖ξ‖) ^ (2 * (A + 3 * N + 3)) := by
    intro τ hτ x
    refine norm_chartFn_le (by positivity) (fun y ↦ ?_) x
    by_cases hy : y ∈ K
    · have h1 : ‖Complex.exp (-(z * Ψ p z ξ τ y))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp only [hΨdef, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz]
        have := hΦ0 p ξ y hy
        have := mul_nonneg hτ.1 (hcov0 p ξ y hy)
        linarith
      rw [norm_mul, norm_phase, one_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hρ0]
      calc _ ≤ 1 * (ρ ^ (N + 1) * (CB * (1 + ‖z‖) ^ (A + 3 * N + 3) *
            (1 + ‖ξ‖) ^ (2 * (A + 3 * N + 3)))) := by
            gcongr
            exact hCB p z ξ τ ⟨hτ.1, hτ.2.trans (hs p).2⟩ y hy
        _ = _ := by ring
    · rw [hRs _ _ _ _ _ hy]; simp only [mul_zero, norm_zero]; positivity
  have hWs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : WithMetric g ↦ W (s p) x.ofWithMetric := by
    have h1 := tsupport_phase_mul_subset t ζ fun y ↦
      Complex.exp (-(z * Ψ p z ξ (s p) y)) * Q p z ξ (s p) y
    exact (contMDiff_chartFn (x₀ := x₀) ((contDiff_phase t ζ).mul (hus (s p)))
      ((huc _).of_isClosed_subset (isClosed_tsupport _) h1)
      ((h1.trans (hut _)).trans hKt)).comp WithMetric.contMDiff_ofWithMetric
  have hfin := norm_sub_heatU_le (hβ.eigSummable (i p)) ht.1 hz (hs p) hWc hRc hWs
    (fun k τ _ ↦ hcoef k τ) (by positivity) hsrc
    (fun τ hτ y ↦ hrow.2 (i p) τ hτ z hz y) x
  have e0 : W 0 = heatWaveFn x₀ t ζ z (Φ p ξ) (Q₀ p z ξ 0) := by
    simp only [hWdef, hΨdef, heatWaveFn, h0]
    simp
  rw [e0] at hfin
  refine hfin.trans (le_of_eq ?_)
  rw [pow_add (1 + ‖z‖) _ B]
  ring

end Edge

end HearSurface
