module

public import Solution.HearSurface.Kernels.TransportGlobal
public import Solution.HearSurface.Spectral
public import Solution.HearSurface.Reduction.Topology

/-!
# Continuity of the transport coefficients in the metric

Let the metrics `β n` converge to `β 0` in `C^∞` as `n → ∞`.

* `ConvTo D f`: the functions `f n` converge continuously to `f 0` on `D 0`.
* `ConvTo.fderiv_apply`: if second derivatives are uniformly bounded, then continuous convergence
  passes to the first derivatives.
* `LogChart.convTo_uC`: the transport coefficients converge continuously, by induction along the
  recursion (17).
* `tendsto_integral_vol`: the integrals of uniformly converging functions for converging metrics
  converge.
* `tendsto_integral_transportX_diag`: the diagonal integrals of the transport coefficients
  converge.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set MeasureTheory
open scoped Manifold ContDiff TauCeti.MetricCInfty

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Continuous convergence -/

section ConvTo

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The operator norm on the bilinear maps. -/
local instance instNACGBilinTL : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup
/-- The operator norm on the bilinear maps. -/
local instance instNSBilinTL : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace

/-- **Continuous convergence**: `f n (y) → f 0 (x)` as `n → ∞` and `y → x`, for `x ∈ D 0`. -/
def ConvTo (D : ℕ → Set E) (f : ℕ → E → F) : Prop :=
  ∀ x ∈ D 0, Tendsto (fun p : ℕ × E ↦ f p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f 0 x))

/-- The domains `D n` contain a neighborhood of each point of `D 0` for large `n`. -/
def StableDom (D : ℕ → Set E) : Prop :=
  ∀ x ∈ D 0, ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝 x, p.2 ∈ D p.1

variable {D : ℕ → Set E}

omit [NormedSpace ℝ E] in
theorem StableDom.exists_ball (hD : StableDom D) (h0 : IsOpen (D 0)) {x : E} (hx : x ∈ D 0) :
    ∃ δ > 0, Metric.ball x δ ⊆ D 0 ∧ ∀ᶠ n in atTop, Metric.ball x δ ⊆ D n := by
  obtain ⟨pa, hpa, pb, hpb, h⟩ := eventually_prod_iff.1 (hD x hx)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 (hpb.and (h0.mem_nhds hx))
  exact ⟨δ, hδ, fun y hy ↦ (hδ' y hy).2, hpa.mono fun n hn y hy ↦ h hn (hδ' y hy).1⟩

/-- A first order Taylor estimate from a bound of the second derivative on a ball. -/
theorem norm_taylor_le {f : E → F} {x : E} {δ B : ℝ}
    (hf : ∀ y ∈ Metric.ball x δ, ContDiffAt ℝ ∞ f y)
    (hB : ∀ y ∈ Metric.ball x δ, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B) {y v : E}
    (hy : y ∈ Metric.ball x δ) (hyv : y + v ∈ Metric.ball x δ) :
    ‖f (y + v) - f y - fderiv ℝ f y v‖ ≤ B * ‖v‖ * ‖v‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y hy)
  have hd : ∀ z ∈ Metric.ball x δ, HasFDerivAt f (fderiv ℝ f z) z := fun z hz ↦
    ((hf z hz).differentiableAt (by simp)).hasFDerivAt
  have hdd : ∀ z ∈ Metric.ball x δ, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    fun z hz ↦ (((hf z hz).fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero).hasFDerivAt
  -- the points of the ball that are as near to `y` as `y + v`
  set S := Metric.ball x δ ∩ Metric.closedBall y ‖v‖
  have hS : Convex ℝ S := (convex_ball x δ).inter (convex_closedBall y ‖v‖)
  have h1 := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f) (φ := fderiv ℝ f y)
    (C := B * ‖v‖) (x := y) (y := y + v) (fun z (hz : z ∈ S) ↦ (hd z hz.1).hasFDerivWithinAt)
    (fun z (hz : z ∈ S) ↦ ((convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw ↦ (hdd w hw).hasFDerivWithinAt) hB hy hz.1).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz.2) hB0))
    ⟨hy, Metric.mem_closedBall_self (norm_nonneg _)⟩ ⟨hyv, by simp⟩
  simpa using h1

/-- **Continuous convergence of the first derivatives** from uniform bounds of the second ones. -/
theorem ConvTo.fderiv_apply {f : ℕ → E → F} (hf : ConvTo D f) (hD : StableDom D)
    (h0 : IsOpen (D 0)) {N m : ℕ} (hb : WBd (fun _ ↦ 1) (N + 2) m D f) (v : E) :
    ConvTo D fun n x ↦ fderiv ℝ (f n) x v := by
  intro x hx
  obtain ⟨B, hB⟩ := hb.fderiv_wBd.fderiv_wBd.2 0 (Nat.zero_le _)
  have hB' : ∀ n, ∀ y ∈ D n, ‖fderiv ℝ (fderiv ℝ (f n)) y‖ ≤ |B| := fun n y hy ↦ by
    have := hB n y hy
    rw [norm_iteratedFDeriv_zero, one_pow, mul_one] at this
    exact this.trans (le_abs_self B)
  obtain ⟨δ, hδ, hδ0, hδn⟩ := hD.exists_ball h0 hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the step of the difference quotient
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s > 0, s * ‖v‖ < δ / 2 ∧ |B| * (s * ‖v‖ * ‖v‖) < ε / 4 := by
    have h1 : Tendsto (fun s : ℝ ↦ s * ‖v‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun s : ℝ ↦ s * ‖v‖ := by fun_prop
      simpa using this.tendsto 0
    have h2 : Tendsto (fun s : ℝ ↦ |B| * (s * ‖v‖ * ‖v‖)) (𝓝 0) (𝓝 0) := by
      simpa using (h1.mul_const ‖v‖).const_mul |B|
    have h3 := (h1.eventually (gt_mem_nhds (half_pos hδ))).and
      (h2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))
    obtain ⟨s, hs, hs'⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨s, hs', hs.1, hs.2⟩
  have hsv : ‖s • v‖ = s * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
  -- the quotient is near the derivative
  have hquot : ∀ n, Metric.ball x δ ⊆ D n → ∀ y ∈ Metric.ball x (δ / 2),
      ‖s⁻¹ • (f n (y + s • v) - f n y) - fderiv ℝ (f n) y v‖ < ε / 4 := fun n hn y hy ↦ by
    have hy1 : y ∈ Metric.ball x δ := Metric.ball_subset_ball (by linarith) hy
    have hy2 : y + s • v ∈ Metric.ball x δ := by
      have k1 := mem_ball_iff_norm.1 hy
      have k2 := norm_add_le (y - x) (s • v)
      rw [mem_ball_iff_norm, show y + s • v - x = y - x + s • v by abel]
      linarith
    have h1 := norm_taylor_le (fun z hz ↦ hb.1 n z (hn hz)) (fun z hz ↦ hB' n z (hn hz)) hy1 hy2
    have h2 : s⁻¹ • (f n (y + s • v) - f n y) - fderiv ℝ (f n) y v =
        s⁻¹ • (f n (y + s • v) - f n y - fderiv ℝ (f n) y (s • v)) := by
      rw [map_smul, smul_sub s⁻¹ (_ - _), smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [h2, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
    refine lt_of_le_of_lt ?_ hs2
    rw [inv_mul_le_iff₀ hs]
    refine h1.trans (le_of_eq ?_)
    rw [hsv]; ring
  -- the quotients converge
  have hxs : x + s • v ∈ D 0 := hδ0 (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, hsv]; linarith)
  have hq : Tendsto (fun p : ℕ × E ↦ s⁻¹ • (f p.1 (p.2 + s • v) - f p.1 p.2)) (atTop ×ˢ 𝓝 x)
      (𝓝 (s⁻¹ • (f 0 (x + s • v) - f 0 x))) := by
    refine (Tendsto.sub ?_ (hf x hx)).const_smul _
    have k1 : Continuous fun y : E ↦ y + s • v := by fun_prop
    exact (hf _ hxs).comp (tendsto_fst.prodMk ((k1.tendsto x).comp tendsto_snd) :
      Tendsto (fun p : ℕ × E ↦ (p.1, p.2 + s • v)) (atTop ×ˢ 𝓝 x) _)
  filter_upwards [(Metric.tendsto_nhds.1 hq) (ε / 4) (by positivity),
    (hδn.prod_mk (Metric.ball_mem_nhds x (half_pos hδ)) :
      ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝 x, Metric.ball x δ ⊆ D p.1 ∧ p.2 ∈ Metric.ball x (δ / 2))]
    with p hp1 hp2
  have k1 := hquot p.1 hp2.1 p.2 hp2.2
  have k2 := hquot 0 hδ0 x (Metric.mem_ball_self (half_pos hδ))
  rw [dist_eq_norm] at hp1 ⊢
  have k3 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (f p.1) p.2 v)
    (s⁻¹ • (f p.1 (p.2 + s • v) - f p.1 p.2)) (fderiv ℝ (f 0) x v)
  have k4 := norm_sub_le_norm_sub_add_norm_sub (s⁻¹ • (f p.1 (p.2 + s • v) - f p.1 p.2))
    (s⁻¹ • (f 0 (x + s • v) - f 0 x)) (fderiv ℝ (f 0) x v)
  rw [norm_sub_rev] at k1
  linarith

/-- **Continuous convergence of the second derivatives** from uniform bounds of the third ones. -/
theorem ConvTo.fderiv_fderiv_apply {f : ℕ → E → F} (hf : ConvTo D f) (hD : StableDom D)
    (h0 : IsOpen (D 0)) {N m : ℕ} (hb : WBd (fun _ ↦ 1) (N + 3) m D f) (v w : E) :
    ConvTo D fun n x ↦ fderiv ℝ (fderiv ℝ (f n)) x v w := by
  have h1 := hf.fderiv_apply hD h0 (N := N + 1) hb w
  have hb' : WBd (fun _ ↦ 1) (N + 2) (m + 1) D fun n x ↦ fderiv ℝ (f n) x w :=
    (WBd.fderiv_wBd (N := N + 2) hb).clm (ContinuousLinearMap.apply ℝ F w)
  have h3 := h1.fderiv_apply hD h0 hb' v
  have h4 : ∀ n, ∀ x ∈ D n,
      fderiv ℝ (fun x ↦ fderiv ℝ (f n) x w) x v = fderiv ℝ (fderiv ℝ (f n)) x v w := fun n x hx ↦ by
    have hd : HasFDerivAt (fderiv ℝ (f n)) (fderiv ℝ (fderiv ℝ (f n)) x) x :=
      (((hb.1 n x hx).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    rw [(hd.clm_apply (hasFDerivAt_const w x)).fderiv]
    simp
  intro x hx
  have h7 := h3 x hx
  simp only [h4 0 x hx] at h7
  refine h7.congr' ?_
  filter_upwards [hD x hx] with p hp
  exact h4 p.1 p.2 hp

omit [NormedSpace ℝ E] in
/-- **Continuous convergence of integrals** over the unit interval. -/
theorem ConvTo.integral {f : ℕ → ℝ → E → ℝ} (hD : StableDom D)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ConvTo D fun n ↦ f n t) {C : ℝ}
    (hC : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D n, ‖f n t x‖ ≤ C)
    (hc : ∀ n, ∀ x ∈ D n, ContinuousOn (fun t ↦ f n t x) (Icc 0 1)) :
    ConvTo D fun n x ↦ ∫ t in (0 : ℝ)..1, f n t x := by
  intro x hx
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hD x hx] with p hp
    rw [uIoc_of_le zero_le_one]
    exact ((hc p.1 p.2 hp).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hD x hx] with p hp
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact hC p.1 t (Ioc_subset_Icc_self ht) p.2 hp
  · refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact hf t (Ioc_subset_Icc_self ht) x hx

end ConvTo

/-! ### The transport coefficients -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X] {β : ℕ → Metric X} {x₀ : X} {K₁ U : Set E2} {ρ r₀ : ℝ}

/-- Continuous convergence of functions of `z` that converge uniformly on compact sets. -/
theorem tendsto_prod_of_tendstoUniformlyOn {a : Metric X → E2 → ℝ} (hβ : Tendsto β atTop (𝓝 (β 0)))
    {T : Set E2} (hT : IsOpen T) (hc : ContinuousOn (a (β 0)) T)
    (ha : ∀ K, IsCompact K → K ⊆ T →
      TendstoUniformlyOn (fun b ↦ iteratedFDeriv ℝ 0 (a b)) (iteratedFDeriv ℝ 0 (a (β 0)))
        (𝓝 (β 0)) K) {z : E2} (hz : z ∈ T) :
    Tendsto (fun p : ℕ × E2 ↦ a (β p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (a (β 0) z)) := by
  obtain ⟨K, hK, hKT, hKc⟩ := local_compact_nhds (hT.mem_nhds hz)
  have h1 := ha K hKc hKT
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2 := hβ.eventually (Metric.tendstoUniformlyOn_iff.1 h1 (ε / 2) (half_pos hε))
  have h3 := (Metric.tendsto_nhds.1 (hc.continuousAt (hT.mem_nhds hz))) (ε / 2) (half_pos hε)
  filter_upwards [h2.prod_mk (h3.and hK)] with p hp
  have h4 := hp.1 p.2 hp.2.2
  rw [dist_eq_norm, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at h4
  simp only [Function.comp_apply] at h4
  rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm] at h4
  have h5 := dist_triangle (a (β p.1) p.2) (a (β 0) p.2) (a (β 0) z)
  rw [dist_comm] at h4
  linarith [hp.2.1]

namespace LogChart

variable (L : LogChart β x₀ K₁ U ρ r₀) (hβ : Tendsto β atTop (𝓝 (β 0)))
include L hβ

omit L in
theorem tendsto_distC {q : E2 × E2} (h1 : q.1 ∈ (extChartAt (𝓡 2) x₀).target)
    (h2 : q.2 ∈ (extChartAt (𝓡 2) x₀).target) :
    Tendsto (fun p : ℕ × (E2 × E2) ↦ distC (β p.1) x₀ p.2) (atTop ×ˢ 𝓝 q)
      (𝓝 (distC (β 0) x₀ q)) := by
  have hc : Tendsto (fun q : E2 × E2 ↦ ((extChartAt (𝓡 2) x₀).symm q.1,
      (extChartAt (𝓡 2) x₀).symm q.2)) (𝓝 q) (𝓝 ((extChartAt (𝓡 2) x₀).symm q.1,
      (extChartAt (𝓡 2) x₀).symm q.2)) :=
    ((continuousAt_extChartAt_symm'' h1).comp continuousAt_fst).prodMk
      ((continuousAt_extChartAt_symm'' h2).comp continuousAt_snd)
  have h3 := (tendstoUniformly_gdist hβ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h4 := Metric.tendstoUniformly_iff.1 h3 (ε / 2) (half_pos hε)
  have h5 := (Metric.tendsto_nhds.1 (((continuous_gdist (β 0)).tendsto _).comp hc)) (ε / 2)
    (half_pos hε)
  filter_upwards [h4.prod_mk h5] with p hp
  have h6 := hp.1 ((extChartAt (𝓡 2) x₀).symm p.2.1, (extChartAt (𝓡 2) x₀).symm p.2.2)
  have h7 := hp.2
  simp only [Function.comp_apply] at h7
  rw [dist_comm] at h6
  have h8 := dist_triangle (distC (β p.1) x₀ p.2) (distC (β 0) x₀ p.2) (distC (β 0) x₀ q)
  unfold distC at h8 ⊢
  linarith

theorem stableDom : StableDom fun n ↦ logDom (β n) x₀ U r₀ := fun q hq ↦ by
  have h1 := (tendsto_distC hβ (L.target hq.1) hq.2.1).eventually (gt_mem_nhds hq.2.2)
  have h2 : ∀ᶠ q' : E2 × E2 in 𝓝 q, q'.1 ∈ U ∧ q'.2 ∈ (extChartAt (𝓡 2) x₀).target :=
    (continuousAt_fst.eventually (L.isOpen.mem_nhds hq.1)).and
      (continuousAt_snd.eventually ((isOpen_extChartAt_target x₀).mem_nhds hq.2.1))
  filter_upwards [h1, (tendsto_snd (f := atTop (α := ℕ))).eventually h2] with p hp1 hp2
  exact ⟨hp2.1, hp2.2, hp1⟩

omit hβ in
/-- The point of the segment in the chart. -/
theorem expC_smul_logC {n : ℕ} {q : E2 × E2} (hq : q ∈ logDom (β n) x₀ U r₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    expC (β n) x₀ (q.1, t • logC (β n) x₀ q) = extChartAt (𝓡 2) x₀
      (segPoint (β n) ((extChartAt (𝓡 2) x₀).symm q.2) ((extChartAt (𝓡 2) x₀).symm q.1) t) := by
  have hz := L.target hq.1
  have hm := (L.segment_mem hq ht).1
  have h1 := riemannianExp_vecC (L.inDom (i := n) hq.1 hm)
  rw [vecC_smul hz, ← normalLog_eq_vecC hz, ptC_eq, ptC_eq, ptC_eq] at h1
  unfold segPoint
  rw [h1]
  exact ((extChartAt (𝓡 2) x₀).right_inv (L.subset_target (L.expC_mem hq.1 hm))).symm

/-- **The segments converge** in the chart. -/
theorem convTo_segment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ConvTo (fun n ↦ logDom (β n) x₀ U r₀)
      fun n q ↦ (q.1, expC (β n) x₀ (q.1, t • logC (β n) x₀ q)) := by
  intro q hq
  refine ((continuous_fst.tendsto q).comp tendsto_snd).prodMk_nhds ?_
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hu1 : Tendsto (fun k ↦ (u k).1) atTop atTop := tendsto_fst.comp hu
  have hu2 : Tendsto (fun k ↦ (u k).2) atTop (𝓝 q) := tendsto_snd.comp hu
  have hx := (continuousAt_extChartAt_symm'' hq.2.1).tendsto.comp
    ((continuous_snd.tendsto q).comp hu2)
  have hy := (continuousAt_extChartAt_symm'' (L.target hq.1)).tendsto.comp
    ((continuous_fst.tendsto q).comp hu2)
  have hd : gdist (β 0) ((extChartAt (𝓡 2) x₀).symm q.2) ((extChartAt (𝓡 2) x₀).symm q.1) < r₀ := by
    rw [gdist_comm]; exact hq.2.2
  have hseg := tendsto_segment (hβ.comp hu1) (fun k ↦ L.le_injRad _) (L.le_injRad 0) hx hy hd
    (ts := fun _ ↦ t) (fun _ ↦ ht) tendsto_const_nhds
  have hm := L.segment_mem hq ht
  have hsrc : segPoint (β 0) ((extChartAt (𝓡 2) x₀).symm q.2) ((extChartAt (𝓡 2) x₀).symm q.1) t ∈
      (extChartAt (𝓡 2) x₀).source := by
    have h1 := riemannianExp_vecC (L.inDom (i := 0) hq.1 hm.1)
    rw [vecC_smul (L.target hq.1), ← normalLog_eq_vecC (L.target hq.1), ptC_eq, ptC_eq,
      ptC_eq] at h1
    unfold segPoint
    rw [h1]
    exact (extChartAt (𝓡 2) x₀).map_target hm.2.1.2.1
  have h2 := (continuousAt_extChartAt' hsrc).tendsto.comp hseg
  rw [L.expC_smul_logC hq ht]
  refine h2.congr' ?_
  filter_upwards [hu.eventually (L.stableDom hβ q hq)] with k hk
  exact (L.expC_smul_logC hk ht).symm

/-- The coefficient `U₀` converges. -/
theorem convTo_uC_zero : ConvTo (fun n ↦ logDom (β n) x₀ U r₀) fun n ↦ uC (β n) x₀ 0 := by
  intro q hq
  have hd : gdist (β 0) ((extChartAt (𝓡 2) x₀).symm q.2) ((extChartAt (𝓡 2) x₀).symm q.1) < r₀ := by
    rw [gdist_comm]; exact hq.2.2
  have h1 := tendsto_transportX_zero_of_tendsto hβ L.le_injRad (L.le_injRad 0)
    (p := ((extChartAt (𝓡 2) x₀).symm q.2, (extChartAt (𝓡 2) x₀).symm q.1)) hd
  have hc : Tendsto (fun q : E2 × E2 ↦ ((extChartAt (𝓡 2) x₀).symm q.2,
      (extChartAt (𝓡 2) x₀).symm q.1)) (𝓝 q) (𝓝 ((extChartAt (𝓡 2) x₀).symm q.2,
      (extChartAt (𝓡 2) x₀).symm q.1)) :=
    ((continuousAt_extChartAt_symm'' hq.2.1).comp continuousAt_snd).prodMk
      ((continuousAt_extChartAt_symm'' (L.target hq.1)).comp continuousAt_fst)
  have h2 := h1.comp (tendsto_fst.prodMk (hc.comp tendsto_snd) :
    Tendsto (fun p : ℕ × (E2 × E2) ↦ (p.1, ((extChartAt (𝓡 2) x₀).symm p.2.2,
      (extChartAt (𝓡 2) x₀).symm p.2.1))) (atTop ×ˢ 𝓝 q) _)
  have h3 : ∀ (n : ℕ) (q : E2 × E2), uC (β n) x₀ 0 q = transportX (β n) 0
      ((extChartAt (𝓡 2) x₀).symm q.2) ((extChartAt (𝓡 2) x₀).symm q.1) := fun n q ↦ by
    simp only [uC, transportX, ptC_eq]
  simp only [h3]
  exact h2

omit hβ in
/-- The density along the segment is the inverse of `U₀` at the point of the segment. -/
theorem powC_segment {n : ℕ} {q : E2 × E2} (hq : q ∈ logDom (β n) x₀ U r₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    powC (β n) x₀ (1 / 2) (q.1, t • logC (β n) x₀ q) =
      (uC (β n) x₀ 0 (q.1, expC (β n) x₀ (q.1, t • logC (β n) x₀ q)))⁻¹ ∧
    uC (β n) x₀ 0 (q.1, expC (β n) x₀ (q.1, t • logC (β n) x₀ q)) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := L.segment_mem hq ht
  have hv : ‖vecC (β n) x₀ (q.1, t • logC (β n) x₀ q)‖ < injRad (β n) := by
    refine lt_of_pow_lt_pow_left₀ 2 (injRad_pos (β n)).le ?_
    rw [norm_vecC_sq (L.target hq.1), ← h3,
      chartG_logC (q := (q.1, expC (β n) x₀ (q.1, t • logC (β n) x₀ q))) (L.target hq.1)
        (h2.2.2.trans_le (L.le_injRad n))]
    exact pow_lt_pow_left₀ (h2.2.2.trans_le (L.le_injRad n)) (gdist_nonneg _ _ _) two_ne_zero
  have hpos := normalDensity_pos (β n) (ptC (β n) x₀ q.1) hv
  rw [L.uC_zero h2, h3]
  unfold powC
  simp only
  exact ⟨by rw [Real.rpow_neg hpos.le, inv_inv], (Real.rpow_pos_of_pos hpos _).ne'⟩

omit L in
theorem convTo_lapCoeff2 (a b : Fin 2) {q : E2 × E2} (hq : q.2 ∈ (extChartAt (𝓡 2) x₀).target) :
    Tendsto (fun p : ℕ × (E2 × E2) ↦ lapCoeff2 (β p.1) x₀ a b p.2.2)
      (atTop ×ˢ 𝓝 q) (𝓝 (lapCoeff2 (β 0) x₀ a b q.2)) :=
  (tendsto_prod_of_tendstoUniformlyOn (a := fun g ↦ lapCoeff2 g x₀ a b) hβ
    (isOpen_extChartAt_target x₀) (contDiffOn_lapCoeff2 (β 0) x₀ a b).continuousOn
    (fun _ hK hKT ↦ tendstoUniformlyOn_iteratedFDeriv_lapCoeff2 (β 0) x₀ a b hK hKT 0) hq).comp
    (tendsto_fst.prodMk ((continuous_snd.tendsto q).comp tendsto_snd) :
      Tendsto (fun p : ℕ × (E2 × E2) ↦ (p.1, p.2.2)) (atTop ×ˢ 𝓝 q) _)

omit L in
theorem convTo_lapCoeff1 (k : Fin 2) {q : E2 × E2} (hq : q.2 ∈ (extChartAt (𝓡 2) x₀).target) :
    Tendsto (fun p : ℕ × (E2 × E2) ↦ lapCoeff1 (β p.1) x₀ k p.2.2)
      (atTop ×ˢ 𝓝 q) (𝓝 (lapCoeff1 (β 0) x₀ k q.2)) := by
  have h0 := (contDiffOn_lapCoeff1 (β 0) x₀ k).continuousOn
  have h1 : ∀ K, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
      TendstoUniformlyOn (fun b ↦ iteratedFDeriv ℝ 0 (lapCoeff1 b x₀ k))
        (iteratedFDeriv ℝ 0 (lapCoeff1 (β 0) x₀ k)) (𝓝 (β 0)) K := fun K hK hKT ↦
    tendstoUniformlyOn_iteratedFDeriv_lapCoeff1 (β 0) x₀ k hK hKT 0
  have h2 : Tendsto (fun p : ℕ × (E2 × E2) ↦ (p.1, p.2.2)) (atTop ×ˢ 𝓝 q) (atTop ×ˢ 𝓝 q.2) :=
    tendsto_fst.prodMk ((continuous_snd.tendsto q).comp tendsto_snd)
  have key : ∀ a : Metric X → E2 → ℝ, ContinuousOn (a (β 0)) (extChartAt (𝓡 2) x₀).target →
      (∀ K, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
        TendstoUniformlyOn (fun b ↦ iteratedFDeriv ℝ 0 (a b)) (iteratedFDeriv ℝ 0 (a (β 0)))
          (𝓝 (β 0)) K) →
      Tendsto (fun p : ℕ × (E2 × E2) ↦ a (β p.1) p.2.2) (atTop ×ˢ 𝓝 q) (𝓝 (a (β 0) q.2)) :=
    fun a h0 h1 ↦ (tendsto_prod_of_tendstoUniformlyOn hβ (isOpen_extChartAt_target x₀)
      h0 h1 hq).comp h2
  exact key (fun b ↦ lapCoeff1 b x₀ k) h0 h1

/-- **The Laplacian preserves continuous convergence** with uniform bounds. -/
theorem convTo_lapSnd {u : ℕ → E2 × E2 → ℝ} (hu : ConvTo (fun n ↦ logDom (β n) x₀ U r₀) u)
    {N m : ℕ} (hb : WBd (fun _ ↦ 1) (N + 3) m (fun n ↦ logDom (β n) x₀ U r₀) u) :
    ConvTo (fun n ↦ logDom (β n) x₀ U r₀) fun n ↦ lapSnd (β n) x₀ (u n) := by
  have hS := L.stableDom hβ
  have hO := L.isOpen_logDom 0
  intro q hq
  have h1 : ∀ v, Tendsto (fun p : ℕ × (E2 × E2) ↦ fderiv ℝ (u p.1) p.2 v) (atTop ×ˢ 𝓝 q)
      (𝓝 (fderiv ℝ (u 0) q v)) := fun v ↦ hu.fderiv_apply hS hO (N := N + 1) hb v q hq
  have h2 : ∀ v w, Tendsto (fun p : ℕ × (E2 × E2) ↦ fderiv ℝ (fderiv ℝ (u p.1)) p.2 v w)
      (atTop ×ˢ 𝓝 q) (𝓝 (fderiv ℝ (fderiv ℝ (u 0)) q v w)) :=
    fun v w ↦ hu.fderiv_fderiv_apply hS hO hb v w q hq
  exact (tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦
    (convTo_lapCoeff2 hβ a b hq.2.1).mul (h2 _ _)).add
      (tendsto_finsetSum _ fun k _ ↦ (convTo_lapCoeff1 hβ k hq.2.1).mul (h1 _))

/-- **The transport coefficients converge continuously.** -/
theorem convTo_uC (hF : ∀ N, ChartFamily (fun _ ↦ 1) N β x₀ K₁) (j : ℕ) :
    ConvTo (fun n ↦ logDom (β n) x₀ U r₀) fun n ↦ uC (β n) x₀ j := by
  have hS := L.stableDom hβ
  induction j with
  | zero => exact L.convTo_uC_zero hβ
  | succ j ih =>
    have hub := L.wBd_uC j (N := 3) (hF _)
    have hlap := L.convTo_lapSnd hβ ih (N := 0) hub
    have hlapb := L.wBd_lapSnd (hF 1) (u := fun n ↦ uC (β n) x₀ j) (m := 2 * j) hub
    obtain ⟨C₁, hC₁⟩ := hlapb.2 0 (Nat.zero_le _)
    have hP := L.wBd_powC (N := 0) (hF _) (1 / 2)
    obtain ⟨C₂, hC₂⟩ := hP.2 0 le_rfl
    have hE := L.isOpen
    have hint : ConvTo (fun n ↦ logDom (β n) x₀ U r₀) fun n q ↦ ∫ t in (0 : ℝ)..1,
        t ^ j * (powC (β n) x₀ (1 / 2) (q.1, t • logC (β n) x₀ q) *
          -lapSnd (β n) x₀ (uC (β n) x₀ j)
            (q.1, expC (β n) x₀ (q.1, t • logC (β n) x₀ q))) := by
      refine ConvTo.integral (C := |C₂| * |C₁|) hS (fun t ht q hq ↦ ?_) (fun n t ht q hq ↦ ?_)
        fun n q hq ↦ ?_
      · have hseg := L.convTo_segment hβ ht q hq
        have hm := (L.segment_mem hq ht).2.1
        have hseg' : Tendsto (fun p : ℕ × (E2 × E2) ↦ (p.1, (p.2.1,
            expC (β p.1) x₀ (p.2.1, t • logC (β p.1) x₀ p.2)))) (atTop ×ˢ 𝓝 q)
            (atTop ×ˢ 𝓝 (q.1, expC (β 0) x₀ (q.1, t • logC (β 0) x₀ q))) :=
          tendsto_fst.prodMk hseg
        have k1 := ((L.convTo_uC_zero hβ _ hm).comp hseg').inv₀ (L.powC_segment hq ht).2
        have k2 := (hlap _ hm).comp hseg'
        have k3 := (k1.mul k2.neg).const_mul (t ^ j)
        rw [← (L.powC_segment hq ht).1] at k3
        refine k3.congr' ?_
        filter_upwards [hS q hq] with p hp
        simp only [Function.comp_apply]
        rw [(L.powC_segment hp ht).1]
      · obtain ⟨h1, h2, -⟩ := L.segment_mem hq ht
        have k1 := hC₁ n _ h2
        have k2 := hC₂ n _ (show (q.1, t • logC (β n) x₀ q) ∈ U ×ˢ Metric.ball (0 : E2) ρ from
          ⟨hq.1, h1⟩)
        rw [norm_iteratedFDeriv_zero, one_pow, mul_one] at k1 k2
        rw [norm_mul, norm_mul, norm_neg, norm_pow, Real.norm_of_nonneg ht.1]
        refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.1 ht.2)).trans ?_
        exact mul_le_mul (k2.trans (le_abs_self _)) (k1.trans (le_abs_self _)) (norm_nonneg _)
          (abs_nonneg _)
      · intro t ht
        obtain ⟨h1, h2, -⟩ := L.segment_mem hq ht
        have k0 : Continuous fun t : ℝ ↦ (q.1, t • logC (β n) x₀ q) := by fun_prop
        have k1 : ContinuousAt (fun t : ℝ ↦ powC (β n) x₀ (1 / 2) (q.1, t • logC (β n) x₀ q)) t :=
          ContinuousAt.comp (f := fun t : ℝ ↦ (q.1, t • logC (β n) x₀ q))
            (g := powC (β n) x₀ (1 / 2)) (hP.1 n (q.1, t • logC (β n) x₀ q) ⟨hq.1, h1⟩).continuousAt k0.continuousAt
        have k2 : ContinuousAt (fun t : ℝ ↦
            (q.1, expC (β n) x₀ (q.1, t • logC (β n) x₀ q))) t :=
          continuousAt_const.prodMk (ContinuousAt.comp
            (g := expC (β n) x₀) (f := fun t : ℝ ↦ (q.1, t • logC (β n) x₀ q))
            (contDiffAt_expC (L.target hq.1) (L.inDom hq.1 h1)).continuousAt k0.continuousAt)
        have k3 : ContinuousAt (fun t : ℝ ↦ lapSnd (β n) x₀ (uC (β n) x₀ j)
            (q.1, expC (β n) x₀ (q.1, t • logC (β n) x₀ q))) t :=
          ContinuousAt.comp (g := lapSnd (β n) x₀ (uC (β n) x₀ j)) (f := fun t : ℝ ↦ (q.1, expC (β n) x₀ (q.1, t • logC (β n) x₀ q)))
            (hlapb.1 n _ h2).continuousAt k2
        exact ((continuousAt_id.pow j).mul (k1.mul k3.neg)).continuousWithinAt
    intro q hq
    have k1 := ((L.convTo_uC_zero hβ q hq).neg).mul (hint q hq)
    have hs : ∀ n, ∀ q ∈ logDom (β n) x₀ U r₀, uC (β n) x₀ (j + 1) q =
        -uC (β n) x₀ 0 q * ∫ t in (0 : ℝ)..1,
        t ^ j * (powC (β n) x₀ (1 / 2) (q.1, t • logC (β n) x₀ q) *
          -lapSnd (β n) x₀ (uC (β n) x₀ j)
            (q.1, expC (β n) x₀ (q.1, t • logC (β n) x₀ q))) := fun n q hq ↦ by
      rw [L.uC_succ hq j, L.uC_zero hq]
    simp only [hs 0 q hq]
    refine k1.congr' ?_
    filter_upwards [hS q hq] with p hp
    exact (hs p.1 p.2 hp).symm

end LogChart

/-! ### Integrals for converging metrics -/

/-- Integrals of a fixed nonnegative continuous function for converging metrics. -/
theorem tendsto_integral_vol_nonneg {g : Metric X} (hβ : Tendsto β atTop (𝓝 g)) {f : X → ℝ}
    (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun n ↦ ∫ x : WithMetric (β n), f x.ofWithMetric ∂vol (β n)) atTop
      (𝓝 (∫ x : WithMetric g, f x.ofWithMetric ∂vol g)) := by
  set I : Metric X → ℝ := fun g ↦ ∫ x : WithMetric g, f x.ofWithMetric ∂vol g
  have hI : ∀ g : Metric X, I g = ∫ x : WithMetric g, (√(f x.ofWithMetric)) ^ 2 ∂vol g := fun g ↦
    integral_congr_ae (Eventually.of_forall fun x ↦ (Real.sq_sqrt (h0 _)).symm)
  have hle : ∀ c : ℝ, 1 < c → ∀ᶠ n in atTop, I (β n) ≤ c ^ 2 * I g ∧ I g ≤ c ^ 2 * I (β n) :=
    fun c hc ↦ by
    filter_upwards [hβ.eventually (eventually_inner_le g hc)] with n hn
    simp only [hI]
    exact ⟨integral_sq_le_of_inner_le (φ := fun x ↦ √(f x)) (by linarith)
      (fun x v ↦ (hn x v).1) hf.sqrt, integral_sq_le_of_inner_le (φ := fun x ↦ √(f x))
        (by linarith) (fun x v ↦ (hn x v).2) hf.sqrt⟩
  have hex : ∀ b : ℝ → ℝ, ContinuousAt b 1 → ∀ {s : Set ℝ}, s ∈ 𝓝 (b 1) →
      ∃ c > 1, b c ∈ s := fun b hb s hs ↦ by
    obtain ⟨c, hc1, hc2⟩ := (((hb.eventually hs).filter_mono (nhdsWithin_le_nhds
      (s := Ioi 1))).and self_mem_nhdsWithin).exists
    exact ⟨c, hc2, hc1⟩
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨c, hc, hca⟩ := hex (fun c ↦ (c ^ 2)⁻¹ * I g) (by
      refine ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) (by norm_num)) continuousAt_const)
      (s := Ioi a) (Ioi_mem_nhds (by simpa using ha))
    filter_upwards [hle c hc] with n hn
    exact (show a < (c ^ 2)⁻¹ * I g from hca).trans_le ((inv_mul_le_iff₀ (by positivity)).2 hn.2)
  · obtain ⟨c, hc, hca⟩ := hex (fun c ↦ c ^ 2 * I g) (by fun_prop)
      (s := Iio a) (Iio_mem_nhds (by simpa using ha))
    filter_upwards [hle c hc] with n hn
    exact hn.1.trans_lt hca

/-- **Integrals of uniformly converging functions for converging metrics converge.** -/
theorem tendsto_integral_vol {g : Metric X} (hβ : Tendsto β atTop (𝓝 g)) {F : ℕ → X → ℝ}
    {F₀ : X → ℝ} (hF₀ : Continuous F₀) (hFc : ∀ n, Continuous (F n))
    (hF : TendstoUniformly F F₀ atTop) :
    Tendsto (fun n ↦ ∫ x : WithMetric (β n), F n x.ofWithMetric ∂vol (β n)) atTop
      (𝓝 (∫ x : WithMetric g, F₀ x.ofWithMetric ∂vol g)) := by
  have hint : ∀ (g : Metric X) {f : X → ℝ}, Continuous f →
      Integrable (fun x : WithMetric g ↦ f x.ofWithMetric) (vol g) := fun g f hf ↦
    (hf.comp WithMetric.continuous_ofWithMetric).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨M, hM⟩ := (isCompact_univ.image hF₀).isBounded.exists_norm_le
  have hM' : ∀ x, 0 ≤ F₀ x + |M| := fun x ↦ by
    have h1 := hM _ ⟨x, mem_univ _, rfl⟩
    have h2 := neg_abs_le (F₀ x)
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self M]
  -- the fixed function
  have h1 := tendsto_integral_vol_nonneg hβ (hF₀.add continuous_const) hM'
  have h2 := tendsto_integral_vol_nonneg hβ (f := fun _ ↦ |M|) continuous_const
    fun _ ↦ abs_nonneg M
  have h3 : ∀ g : Metric X, ∫ x : WithMetric g, F₀ x.ofWithMetric ∂vol g =
      (∫ x : WithMetric g, (F₀ x.ofWithMetric + |M|) ∂vol g) -
        ∫ _x : WithMetric g, |M| ∂vol g := fun g ↦ by
    rw [integral_add (hint g hF₀) (hint g continuous_const), add_sub_cancel_right]
  have h4 : Tendsto (fun n ↦ ∫ x : WithMetric (β n), F₀ x.ofWithMetric ∂vol (β n)) atTop
      (𝓝 (∫ x : WithMetric g, F₀ x.ofWithMetric ∂vol g)) := by
    rw [h3 g]
    exact (h1.sub h2).congr fun n ↦ (h3 (β n)).symm
  -- the area
  have h5 := tendsto_integral_vol_nonneg hβ (f := fun _ ↦ 1) continuous_const
    fun _ ↦ zero_le_one
  set V := ∫ _x : WithMetric g, (1 : ℝ) ∂vol g
  have hV : 0 ≤ V := integral_nonneg fun _ ↦ zero_le_one
  have h6 : Tendsto (fun n ↦ (∫ x : WithMetric (β n), F n x.ofWithMetric ∂vol (β n)) -
      ∫ x : WithMetric (β n), F₀ x.ofWithMetric ∂vol (β n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hη : 0 < ε / (2 * (V + 1)) := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.1 hF _ hη,
      h5.eventually (gt_mem_nhds (lt_add_one V))] with n hn hVn
    rw [dist_zero_right, ← integral_sub (hint _ (hFc n)) (hint _ hF₀)]
    calc _ ≤ ∫ x : WithMetric (β n), ε / (2 * (V + 1)) * (1 : ℝ) ∂vol (β n) := by
          refine norm_integral_le_of_norm_le (hint _ continuous_const)
            (Eventually.of_forall fun x ↦ ?_)
          have := hn x.ofWithMetric
          rw [dist_comm, dist_eq_norm] at this
          rw [mul_one]
          exact this.le
      _ = ε / (2 * (V + 1)) * ∫ x : WithMetric (β n), (1 : ℝ) ∂vol (β n) := integral_const_mul _ _
      _ ≤ ε / (2 * (V + 1)) * (V + 1) := by gcongr
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  simpa using h6.add h4

/-- **The diagonal integrals of the transport coefficients converge.** -/
theorem tendsto_integral_transportX_diag (hβ : Tendsto β atTop (𝓝 (β 0))) (j : ℕ) :
    Tendsto (fun n ↦ ∫ x : WithMetric (β n), transportX (β n) j x.ofWithMetric x.ofWithMetric
      ∂vol (β n)) atTop
      (𝓝 (∫ x : WithMetric (β 0), transportX (β 0) j x.ofWithMetric x.ofWithMetric ∂vol (β 0))) := by
  have hb : HasBounds16 0 ⊤ β fun _ ↦ 1 := isBackground_of_tendsto' hβ (fun n ↦ n) (fun _ ↦ 1)
    fun _ ↦ ⟨one_pos, le_rfl⟩
  obtain ⟨r₀, hr₀, hinj, t, K₁, U, ρ, hL, hcov⟩ := hb.exists_logAtlas le_top
  -- continuity of each coefficient on the diagonal
  have hcont : ∀ n, Continuous fun x : X ↦ transportX (β n) j x x := fun n ↦ by
    have h1 : ContMDiffOn _ 𝓘(ℝ) ∞ _ (nearDiag (β n)) := contMDiffOn_transportCoeff (β n) j
    have h2 : Continuous fun x : X ↦ (toW (β n) x, toW (β n) x) :=
      (WithMetric.continuous_toWithMetric).prodMk (WithMetric.continuous_toWithMetric)
    refine h1.continuousOn.comp_continuous h2 fun x ↦ ?_
    show gdist (β n) x x < injRad (β n)
    rw [gdist_self]
    exact injRad_pos (β n)
  refine tendsto_integral_vol hβ (F := fun n x ↦ transportX (β n) j x x) (hcont 0) hcont ?_
  rw [← tendstoUniformlyOn_univ]
  refine tendstoUniformlyOn_of_forall_tendsto_prod isCompact_univ (hcont 0).continuousOn
    fun x _ ↦ ?_
  rw [nhdsWithin_univ]
  obtain ⟨p, hp, hx, hxU⟩ := hcov x
  have L := hL p hp
  have hF : ∀ N, ChartFamily (fun _ ↦ 1) N β p (K₁ p) := fun N ↦ by
    have := hb.chartFamily le_rfl (N := N) le_top p L.isCompact L.subset_target
    simpa using this
  obtain ⟨-, hdom⟩ := L.mem_logDom_of_gdist_lt (i := 0) hx hxU (x := x) (by rwa [gdist_self])
  have h1 := L.convTo_uC hβ hF j _ hdom
  have hc : Tendsto (fun y : X ↦ (extChartAt (𝓡 2) p y, extChartAt (𝓡 2) p y)) (𝓝 x)
      (𝓝 (extChartAt (𝓡 2) p x, extChartAt (𝓡 2) p x)) :=
    (continuousAt_extChartAt' hx).prodMk (continuousAt_extChartAt' hx)
  have h2 := h1.comp (tendsto_fst.prodMk (hc.comp tendsto_snd) :
    Tendsto (fun q : ℕ × X ↦ (q.1, (extChartAt (𝓡 2) p q.2, extChartAt (𝓡 2) p q.2)))
      (atTop ×ˢ 𝓝 x) _)
  simp only [uC_extChartAt (β 0) hx hx] at h2
  refine h2.congr' ?_
  filter_upwards [tendsto_snd.eventually (extChartAt_source_mem_nhds' hx)] with q hq
  exact uC_extChartAt (β q.1) hq hq j

/-- **Continuity in the metric** of the diagonal integrals of the transport coefficients. -/
theorem continuous_integral_transportX_diag (j : ℕ) : Continuous fun g : Metric X ↦
    ∫ x : WithMetric g, transportX g j x.ofWithMetric x.ofWithMetric ∂vol g := by
  have : TopologicalSpace.MetrizableSpace (Metric X) := metrizableSpace_metric
  refine continuous_iff_seqContinuous.2 fun ηs g hη ↦ ?_
  let β : ℕ → Metric X := fun n ↦ Nat.casesOn n g ηs
  have h1 : Tendsto β atTop (𝓝 (β 0)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hη
  exact (tendsto_add_atTop_iff_nat 1).2 (tendsto_integral_transportX_diag h1 j)

end HearSurface
