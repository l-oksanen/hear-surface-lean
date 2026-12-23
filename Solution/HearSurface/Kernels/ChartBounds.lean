module

public import Solution.HearSurface.Kernels.WeightedBounds
public import Solution.HearSurface.Kernels.Defs
public import Solution.HearSurface.LaplaceChart
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Topology

/-!
# The bounds (16) in an arbitrary chart

`HasBounds16` states the bounds (16) in one finite atlas. This file transfers the bounds to every
chart and every compact subset of the target of the chart, by the change of charts formula.

* `ChartFamily lam N β x₀ K`: on `K`, the chart metrics `G_i` of `β i` are uniformly elliptic, and
  `G_i` and `DG_i` are in the class `WMap` with the weight `lam`.
* `HasBounds16.chartFamily`: the bounds (16) give `ChartFamily` with the weight `h^{-σ}`.
* `HasBounds16.chartFamily_one`: the bounds (16) give `ChartFamily` with the weight `1` and `N = 3`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance instNACGDualCB : NormedAddCommGroup (E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSDualCB : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNACGBilinCB : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinCB : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNACGTriCB : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSTriCB : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ### Two additions to the classes -/

section Classes

variable {κ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {lam : κ → ℝ} {N : ℕ}

theorem WMap.union {D D' : κ → Set E} (hl : ∀ k, 1 ≤ lam k) {f : κ → E → F}
    (h : WMap lam N D f) (h' : WMap lam N D' f) : WMap lam N (fun k ↦ D k ∪ D' k) f := by
  refine ⟨fun k x hx ↦ hx.elim (h.1 k x) (h'.1 k x), fun a ha ↦ ?_⟩
  obtain ⟨C, hC⟩ := h.2 a ha
  obtain ⟨C', hC'⟩ := h'.2 a ha
  refine ⟨max C C', fun k x hx ↦ ?_⟩
  have h0 : 0 ≤ lam k ^ (a - 1) := pow_nonneg (zero_le_one.trans (hl k)) _
  rcases hx with hx | hx
  · exact (hC k x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
  · exact (hC' k x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)

theorem WMap.add {D : κ → Set E} (hl : ∀ k, 1 ≤ lam k) {f g : κ → E → F}
    (hf : WMap lam N D f) (hg : WMap lam N D g) : WMap lam N D fun k x ↦ f k x + g k x :=
  (hf.prodMk hl hg).clm (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem WMap.zero {D : κ → Set E} : WMap lam N D fun _ _ ↦ (0 : F) :=
  ⟨fun _ _ _ ↦ contDiffAt_const, fun a _ ↦ ⟨0, fun k x _ ↦ by simp⟩⟩

theorem WMap.sum {D : κ → Set E} (hl : ∀ k, 1 ≤ lam k) {ι : Type*} (s : Finset ι)
    {f : ι → κ → E → F} (hf : ∀ i, WMap lam N D (f i)) :
    WMap lam N D fun k x ↦ ∑ i ∈ s, f i k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WMap.zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add hl ih

end Classes

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### The change of charts formula -/

/-- The transition map from the chart at `x₀` to the chart at `p`. -/
def transMap (x₀ p : X) : E2 → E2 := extChartAt (𝓡 2) p ∘ (extChartAt (𝓡 2) x₀).symm

/-- The domain of the transition map. -/
def transDom (x₀ p : X) : Set E2 :=
  (extChartAt (𝓡 2) x₀).target ∩ (extChartAt (𝓡 2) x₀).symm ⁻¹' (extChartAt (𝓡 2) p).source

omit [IsClosedSurface X] in
theorem isOpen_transDom (x₀ p : X) : IsOpen (transDom x₀ p) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
    (isOpen_extChartAt_source p)

theorem contDiffOn_transMap (x₀ p : X) : ContDiffOn ℝ ∞ (transMap x₀ p) (transDom x₀ p) := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact (contMDiffOn_extChartAt (I := 𝓡 2) (x := p) (n := ∞)).comp
    ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left)
    fun z hz ↦ by simpa using hz.2

/-- The pullback `B(L·, L·)` of a bilinear form. -/
def pullBilin (L : E2 →L[ℝ] E2) (B : E2 →L[ℝ] E2 →L[ℝ] ℝ) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ L).comp (B.comp L)

theorem contDiff_pullBilin : ContDiff ℝ ∞
    fun p : (E2 →L[ℝ] E2) × (E2 →L[ℝ] E2 →L[ℝ] ℝ) ↦ pullBilin p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : (E2 →L[ℝ] E2) × (E2 →L[ℝ] E2 →L[ℝ] ℝ) ↦
      (ContinuousLinearMap.precomp ℝ p.1 : (E2 →L[ℝ] ℝ) →L[ℝ] (E2 →L[ℝ] ℝ)) :=
    ((ContinuousLinearMap.compL ℝ E2 E2 ℝ).flip).contDiff.comp
      (contDiff_fst (E := E2 →L[ℝ] E2) (F := E2 →L[ℝ] E2 →L[ℝ] ℝ))
  exact h1.clm_comp (contDiff_snd.clm_comp contDiff_fst)

/-- **The change of charts formula** for the metric. -/
theorem chartG_eq_pullBilin (g : Metric X) (x₀ p : X) {z : E2} (hz : z ∈ transDom x₀ p) :
    chartG g x₀ z = pullBilin (fderiv ℝ (transMap x₀ p) z) (chartG g p (transMap x₀ p z)) := by
  have hinj : ∀ x : X, Function.Injective (mfderiv (𝓡 2) (𝓡 2) (id : X → X) x) := fun x ↦ by
    rw [mfderiv_id]; exact Function.injective_id
  have hg : g.pullback id contMDiff_id hinj = g := by
    ext x v w
    rw [ContMDiffRiemannianMetric.pullback_inner, mfderiv_id]
    rfl
  have h := ContMDiffRiemannianMetric.chartMetric_pullback (I := 𝓡 2) (J := 𝓡 2) g (f := id)
    contMDiff_id hinj (x' := x₀) (x := p) hz.1 hz.2
  rw [hg] at h
  have hr : range (𝓡 2) = univ := by simp
  rw [hr, fderivWithin_univ] at h
  exact h

/-! ### Families of metrics in a chart -/

variable {ι : Type}

/-- **Bounds of a family of metrics in one chart.** On the set `K` of coordinates of the chart at
`x₀`, the chart metrics `G_i` of `β i` are uniformly elliptic, and `G_i` and `DG_i` are bounded with
derivatives of order `1 ≤ a ≤ N` of size `O(λ_i^{a-1})`. -/
structure ChartFamily (lam : ι → ℝ) (N : ℕ) (β : ι → Metric X) (x₀ : X) (K : Set E2) : Prop where
  one_le : ∀ i, 1 ≤ lam i
  elliptic : ∃ c > 0, ∀ i, ∀ z ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ chartG (β i) x₀ z v v
  metric : WMap lam N (fun _ ↦ K) fun i ↦ chartG (β i) x₀
  deriv : WMap lam N (fun _ ↦ K) fun i ↦ fderiv ℝ (chartG (β i) x₀)

theorem ChartFamily.mono {lam : ι → ℝ} {N N' : ℕ} {β : ι → Metric X} {x₀ : X} {K K' : Set E2}
    (h : ChartFamily lam N β x₀ K) (hN : N' ≤ N) (hK : K' ⊆ K) :
    ChartFamily lam N' β x₀ K' :=
  ⟨h.1, h.2.imp fun _ hc ↦ ⟨hc.1, fun i z hz ↦ hc.2 i z (hK hz)⟩, h.3.mono hN fun _ ↦ hK,
    h.4.mono hN fun _ ↦ hK⟩

/-- The bilinear form `e_k* ⊗ e_l*`. -/
def dyad (k l : Fin 2) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj k : E2 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj l : E2 →L[ℝ] ℝ)

theorem chartG_eq_sum (g : Metric X) (x₀ : X) :
    chartG g x₀ = fun z ↦ ∑ k, ∑ l, metricCoeff g x₀ k l z • dyad k l := by
  funext z
  ext v w
  have hv : ∀ v : E2, v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    intro v; ext i; fin_cases i <;> simp
  conv_lhs => rw [hv v, hv w]
  simp [metricCoeff, dyad, Fin.sum_univ_two, chartG, chartMetric]
  ring

/-- Bounds of the metric coefficients give the bounds of the family on an open set. -/
theorem chartFamily_of_metricCoeff {lam : ι → ℝ} (hl : ∀ i, 1 ≤ lam i) {N : ℕ} {β : ι → Metric X}
    {p : X} {D : Set E2} (hDt : D ⊆ (extChartAt (𝓡 2) p).target)
    (hell : ∃ c > 0, ∀ i, ∀ z ∈ D, ∀ v, c * ‖v‖ ^ 2 ≤ chartG (β i) p z v v)
    (hC : ∀ j ≤ N + 1, ∃ C : ℝ, ∀ i, ∀ z ∈ D, ∀ k l : Fin 2,
      ‖iteratedFDeriv ℝ j (metricCoeff (β i) p k l) z‖ ≤ C * lam i ^ (j - 2)) :
    ChartFamily lam N β p D := by
  have hs : ∀ i k l, ∀ z ∈ D, ContDiffAt ℝ ∞ (metricCoeff (β i) p k l) z := fun i k l z hz ↦
    (contDiffOn_metricCoeff (β i) p k l).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hDt hz))
  -- one coefficient
  have h1 : ∀ k l, WMap lam N (fun _ ↦ D) fun i ↦ metricCoeff (β i) p k l := fun k l ↦
    ⟨fun i z hz ↦ hs i k l z hz, fun a ha ↦ by
      obtain ⟨C, hC⟩ := hC a (by omega)
      refine ⟨|C|, fun i z hz ↦ (hC i z hz k l).trans ?_⟩
      exact mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (hl i) (by omega))
        (pow_nonneg (zero_le_one.trans (hl i)) _) (abs_nonneg C)⟩
  have h2 : ∀ k l, WMap lam N (fun _ ↦ D) fun i ↦ fderiv ℝ (metricCoeff (β i) p k l) := fun k l ↦
    ⟨fun i z hz ↦ (hs i k l z hz).fderiv_right (by simp), fun a ha ↦ by
      obtain ⟨C, hC⟩ := hC (a + 1) (by omega)
      refine ⟨C, fun i z hz ↦ ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact hC i z hz k l⟩
  refine ⟨hl, hell, ?_, ?_⟩
  · simp only [chartG_eq_sum]
    exact WMap.sum hl _ fun k ↦ WMap.sum hl _ fun l ↦
      (h1 k l).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (dyad k l))
  · have h3 := WMap.sum hl Finset.univ fun k ↦ WMap.sum hl Finset.univ fun l ↦
      (h2 k l).clm (ContinuousLinearMap.compL ℝ E2 ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (dyad k l)))
    refine h3.congr fun i z hz ↦ ?_
    have hev : ∀ᶠ y in 𝓝 z, y ∈ (extChartAt (𝓡 2) p).target :=
      (isOpen_extChartAt_target p).mem_nhds (hDt hz)
    filter_upwards [hev] with y hy
    rw [chartG_eq_sum]
    have hd : ∀ k l, HasFDerivAt (metricCoeff (β i) p k l) (fderiv ℝ (metricCoeff (β i) p k l) y) y :=
      fun k l ↦ (((contDiffOn_metricCoeff (β i) p k l).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    exact (HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun l _ ↦
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (dyad k l)).hasFDerivAt.comp y (hd k l)).fderiv

/-- The bounds of a family pass from an open subset of one chart to the compact sets that the
transition map sends into it. -/
theorem ChartFamily.transfer {lam : ι → ℝ} {N : ℕ} {β : ι → Metric X} {p : X} {D : Set E2}
    (h : ChartFamily lam N β p D) (x₀ : X) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ transDom x₀ p) (hKD : MapsTo (transMap x₀ p) K D) :
    ChartFamily lam N β x₀ K := by
  have hl := h.one_le
  set τ := transMap x₀ p
  have hτ : ∀ z ∈ transDom x₀ p, ContDiffAt ℝ ∞ τ z := fun z hz ↦
    (contDiffOn_transMap x₀ p).contDiffAt ((isOpen_transDom x₀ p).mem_nhds hz)
  have hid : WMap lam N (fun _ ↦ K) fun _ (z : E2) ↦ z :=
    WMap.of_compact hl isOpen_univ contDiffOn_id hK (subset_univ _) N
  have hτW : WMap lam N (fun _ ↦ K) fun _ ↦ τ :=
    WMap.of_compact hl (isOpen_transDom x₀ p) (contDiffOn_transMap x₀ p) hK hKt N
  have hGτ := h.metric.comp hl hτW fun _ ↦ hKD
  have hDτ := h.deriv.comp hl hτW fun _ ↦ hKD
  obtain ⟨R₀, hR₀⟩ := hGτ.exists_bound
  obtain ⟨R₁, hR₁⟩ := hDτ.exists_bound
  -- the fixed maps of the jet
  set Ψ : E2 × (E2 →L[ℝ] E2 →L[ℝ] ℝ) → (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
    fun q ↦ pullBilin (fderiv ℝ τ q.1) q.2 with hΨ
  have hΨs : ∀ q : E2 × (E2 →L[ℝ] E2 →L[ℝ] ℝ), q.1 ∈ transDom x₀ p → ContDiffAt ℝ ∞ Ψ q :=
    fun q hq ↦ contDiff_pullBilin.contDiffAt.comp q
      ((((hτ _ hq).fderiv_right (m := ∞) (by simp)).comp q contDiffAt_fst).prodMk contDiffAt_snd)
  set Ψ' : E2 × (E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) →
      (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
    fun q ↦ (fderiv ℝ Ψ (q.1, q.2.1)).comp ((ContinuousLinearMap.id ℝ E2).prod
      (q.2.2.comp (fderiv ℝ τ q.1))) with hΨ'
  have hΨ's : ∀ q : E2 × (E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ),
      q.1 ∈ transDom x₀ p → ContDiffAt ℝ ∞ Ψ' q := fun q hq ↦ by
    have h1 : ContDiffAt ℝ ∞ (fun q : E2 × (E2 →L[ℝ] E2 →L[ℝ] ℝ) ×
        (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) ↦ fderiv ℝ Ψ (q.1, q.2.1)) q :=
      ContDiffAt.comp (g := fderiv ℝ Ψ) q ((hΨs (q.1, q.2.1) hq).fderiv_right (m := ∞) (by simp))
        (contDiffAt_fst.prodMk (contDiffAt_fst.comp q contDiffAt_snd))
    have h2 : ContDiffAt ℝ ∞ (fun q : E2 × (E2 →L[ℝ] E2 →L[ℝ] ℝ) ×
        (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) ↦ fderiv ℝ τ q.1) q :=
      ((hτ _ hq).fderiv_right (m := ∞) (by simp)).comp q contDiffAt_fst
    have h3 : ContDiffAt ℝ ∞ (fun q : E2 × (E2 →L[ℝ] E2 →L[ℝ] ℝ) ×
        (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) ↦ q.2.2) q := contDiffAt_snd.comp q contDiffAt_snd
    have h4 : ContDiffAt ℝ ∞ (fun q : E2 × (E2 →L[ℝ] E2 →L[ℝ] ℝ) ×
        (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) ↦ (ContinuousLinearMap.id ℝ E2).prod
          (q.2.2.comp (fderiv ℝ τ q.1))) q :=
      (ContinuousLinearMap.prodₗᵢ ℝ : ((E2 →L[ℝ] E2) × (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ)) ≃ₗᵢ[ℝ] _
        ).contDiff.contDiffAt.comp q (contDiffAt_const.prodMk (h3.clm_comp h2))
    exact h1.clm_comp h4
  have hloc : ∀ i, ∀ z ∈ transDom x₀ p, chartG (β i) x₀ =ᶠ[𝓝 z]
      fun z ↦ Ψ (z, chartG (β i) p (τ z)) := fun i z hz ↦
    mem_of_superset ((isOpen_transDom x₀ p).mem_nhds hz) fun y hy ↦ chartG_eq_pullBilin (β i) x₀ p hy
  have hGp : ∀ i, ∀ z ∈ transDom x₀ p, DifferentiableAt ℝ (chartG (β i) p) (τ z) := fun i z hz ↦
    ((contDiffOn_chartG (β i) p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds
      ((extChartAt (𝓡 2) p).map_source hz.2))).differentiableAt (by simp)
  refine ⟨hl, ?_, ?_, ?_⟩
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
    obtain ⟨c, hc, hcell⟩ := h.elliptic
    obtain ⟨c₀, hc₀, hc₀ell⟩ := exists_elliptic_chartMetric (β i₀) x₀ hK (hKt.trans inter_subset_left)
    refine ⟨c * (c₀ / (|R₀| + 1)), by positivity, fun i z hz v ↦ ?_⟩
    have h1 : ∀ i, chartG (β i) x₀ z v v = chartG (β i) p (τ z) (fderiv ℝ τ z v) (fderiv ℝ τ z v) :=
      fun i ↦ by rw [chartG_eq_pullBilin (β i) x₀ p (hKt hz)]; rfl
    have h2 : c₀ * ‖v‖ ^ 2 ≤ (|R₀| + 1) * ‖fderiv ℝ τ z v‖ ^ 2 := by
      refine (hc₀ell z hz v).trans ((h1 i₀).le.trans ((Real.le_norm_self _).trans
        ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_)))
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (((hR₀ i₀ z hz).trans (le_abs_self _)).trans
        (by linarith)) (sq_nonneg _)
    rw [h1 i]
    refine le_trans ?_ (hcell i _ (hKD hz) _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · refine ((hid.prodMk hl hGτ).fixed_comp hl (Φ := Ψ) (U := transDom x₀ p ×ˢ univ)
      ((isOpen_transDom x₀ p).prod isOpen_univ) (fun q hq ↦ (hΨs q hq.1).contDiffWithinAt)
      (hK.prod (isCompact_closedBall (0 : E2 →L[ℝ] E2 →L[ℝ] ℝ) R₀))
      (prod_mono hKt (subset_univ _)) fun i z hz ↦
        ⟨hz, mem_closedBall_zero_iff.2 (hR₀ i z hz)⟩).congr fun i z hz ↦ hloc i z (hKt hz)
  · refine ((hid.prodMk hl (hGτ.prodMk hl hDτ)).fixed_comp hl (Φ := Ψ')
      (U := transDom x₀ p ×ˢ univ)
      ((isOpen_transDom x₀ p).prod isOpen_univ) (fun q hq ↦ (hΨ's q hq.1).contDiffWithinAt)
      (hK.prod ((isCompact_closedBall (0 : E2 →L[ℝ] E2 →L[ℝ] ℝ) R₀).prod
        (isCompact_closedBall (0 : E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) R₁)))
      (prod_mono hKt (subset_univ _)) fun i z hz ↦
        ⟨hz, mem_closedBall_zero_iff.2 (hR₀ i z hz), mem_closedBall_zero_iff.2 (hR₁ i z hz)⟩).congr
        fun i z hz ↦ ?_
    filter_upwards [(isOpen_transDom x₀ p).mem_nhds (hKt hz)] with y hy
    rw [(hloc i y hy).fderiv_eq]
    have h1 := ((hτ y hy).differentiableAt (by simp)).hasFDerivAt
    have h2 := (hGp i y hy).hasFDerivAt.comp y h1
    exact (((hΨs (y, chartG (β i) p (τ y)) hy).differentiableAt (by simp)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).prodMk h2)).fderiv

/-- The bounds on the compact sets of one chart follow from the bounds in a finite atlas. -/
theorem ChartFamily.of_atlas {lam : ι → ℝ} (hl : ∀ i, 1 ≤ lam i) {N : ℕ} {β : ι → Metric X}
    (A : ChartPieces X) (h : ∀ p, ChartFamily lam N β (A.pt p) (interior (A.K p))) (x₀ : X)
    {K : Set E2} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ChartFamily lam N β x₀ K := by
  refine hK.induction_on (p := fun s ↦ ChartFamily lam N β x₀ s) ?_ (fun s t hst ht ↦
    ht.mono le_rfl hst) (fun s t hs ht ↦ ?_) fun z hz ↦ ?_
  · exact ⟨hl, ⟨1, one_pos, by simp⟩, ⟨by simp, fun _ _ ↦ ⟨0, by simp⟩⟩,
      ⟨by simp, fun _ _ ↦ ⟨0, by simp⟩⟩⟩
  · obtain ⟨c, hc, h1⟩ := hs.elliptic
    obtain ⟨c', hc', h2⟩ := ht.elliptic
    refine ⟨hl, ⟨min c c', lt_min hc hc', fun i z hz v ↦ ?_⟩, hs.3.union hl ht.3,
      hs.4.union hl ht.4⟩
    rcases hz with hz | hz
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (h1 i z hz v)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (h2 i z hz v)
  · obtain ⟨p, hp1, hp2⟩ := A.covers ((extChartAt (𝓡 2) x₀).symm z)
    have hzt : z ∈ transDom x₀ (A.pt p) := ⟨hKt hz, hp1⟩
    have hO : transDom x₀ (A.pt p) ∩ transMap x₀ (A.pt p) ⁻¹' interior (A.K p) ∈ 𝓝 z :=
      ((contDiffOn_transMap x₀ (A.pt p)).continuousOn.isOpen_inter_preimage
        (isOpen_transDom _ _) isOpen_interior).mem_nhds ⟨hzt, hp2⟩
    obtain ⟨K', hK'n, hK's, hK'c⟩ := local_compact_nhds hO
    exact ⟨K', mem_nhdsWithin_of_mem_nhds hK'n, (h p).transfer x₀ hK'c
      (fun y hy ↦ (hK's hy).1) fun y hy ↦ (hK's hy).2⟩

/-- **The bounds (16) in an arbitrary chart**, with the weight `h^{-σ}`. -/
theorem HasBounds16.chartFamily {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ∞} {β : ι → Metric X} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) {N : ℕ} (hN : ((N + 1 : ℕ) : ℕ∞) ≤ n) (x₀ : X) {K : Set E2}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ChartFamily (fun i ↦ h i ^ (-σ)) N β x₀ K := by
  obtain ⟨hh, A, c, hc, hell, hC⟩ := hb
  have hl : ∀ i, 1 ≤ h i ^ (-σ) := fun i ↦
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hh i).1 (hh i).2 (by linarith)
  refine ChartFamily.of_atlas hl A (fun p ↦ chartFamily_of_metricCoeff hl
    (interior_subset.trans (A.K_subset p)) ⟨c, hc, fun i z hz v ↦ hell i p z (interior_subset hz) v⟩
    fun j hj ↦ ?_) x₀ hK hKt
  obtain ⟨C, hC⟩ := hC j ((by exact_mod_cast hj : ((j : ℕ) : ℕ∞) ≤ (N + 1 : ℕ)).trans hN)
  refine ⟨|C|, fun i z hz k l ↦ (hC i p z (interior_subset hz) k l).trans ?_⟩
  refine mul_le_mul (le_abs_self C) ?_ (Real.rpow_nonneg (hh i).1.le _) (abs_nonneg C)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hh i).1.le]
  refine Real.rpow_le_rpow_of_exponent_ge (hh i).1 (hh i).2 ?_
  have : max ((j : ℝ) - 4) 0 ≤ ((j - 2 : ℕ) : ℝ) := by
    refine max_le ?_ (Nat.cast_nonneg _)
    have : (j : ℝ) ≤ ((j - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : j ≤ j - 2 + 2)
    linarith
  nlinarith

/-- **The bounds (16) in an arbitrary chart**, with the weight `1`: the derivatives of order at most
`4` are bounded uniformly in `h`. -/
theorem HasBounds16.chartFamily_one {σ : ℝ} {n : ℕ∞} {β : ι → Metric X} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) (hN : ((4 : ℕ) : ℕ∞) ≤ n) (x₀ : X) {K : Set E2}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ChartFamily (fun _ ↦ 1) 3 β x₀ K := by
  obtain ⟨hh, A, c, hc, hell, hC⟩ := hb
  refine ChartFamily.of_atlas (fun _ ↦ le_rfl) A (fun p ↦ chartFamily_of_metricCoeff (fun _ ↦ le_rfl)
    (interior_subset.trans (A.K_subset p)) ⟨c, hc, fun i z hz v ↦ hell i p z (interior_subset hz) v⟩
    fun j hj ↦ ?_) x₀ hK hKt
  obtain ⟨C, hC⟩ := hC j ((by exact_mod_cast hj : ((j : ℕ) : ℕ∞) ≤ (4 : ℕ)).trans hN)
  refine ⟨C, fun i z hz k l ↦ (hC i p z (interior_subset hz) k l).trans ?_⟩
  have h4 : (j : ℝ) - 4 ≤ 0 := by
    have : (j : ℝ) ≤ 4 := by exact_mod_cast hj
    linarith
  rw [max_eq_right h4]
  simp

end HearSurface
