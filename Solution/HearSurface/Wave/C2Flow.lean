module

public import Solution.HearSurface.Kernels.LogBounds
public import Solution.HearSurface.Wave.GeodesicLoopC2

/-!
# The exponential maps of metrics close in the chart `C²` topology

Let `β` be a metric close to `β₀` in the chart `C²` topology. On a compact set of coordinates of a
chart, the geodesic flow of `β` and its differential are uniformly close to the flow of `β₀` and to
its differential.

* `dist_le_of_near_field`: solutions of two close differential equations are close.
* `eventually_jet_close`: the derivatives of order at most two of the chart metrics are close.
* `exists_expC_close`: the exponential maps in a chart are close in `C¹`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricC2 NNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance instNACGDualC2 : NormedAddCommGroup (E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSDualC2 : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNACGBilinC2 : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinC2 : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNACGTriC2 : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSTriC2 : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ### Close differential equations -/

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem gronwallBound_zero_mul (K ε x : ℝ) :
    gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs <;> ring

/-- **Solutions of close differential equations are close.** The constant depends only on the
Lipschitz constant of one of the two fields. -/
theorem dist_le_of_near_field {X X₀ : E → E} {V : Set E} {K : ℝ≥0} (hL : LipschitzOnWith K X₀ V)
    {ε : ℝ} (hX : ∀ x ∈ V, ‖X x - X₀ x‖ ≤ ε) {f g : ℝ → E}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (X (f t)) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (X₀ (g t)) t)
    (hfV : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ V) (hgV : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ V)
    (h0 : f 0 = g 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f t - g t‖ ≤ ε * gronwallBound 0 K 1 1 := by
  have h := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ ↦ X₀) (s := fun _ ↦ V)
    (f := f) (g := g) (a := 0) (b := 1) (εf := ε) (εg := 0) (δ := 0) (fun t _ ↦ hL)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ by rw [dist_eq_norm]; exact hX _ (hfV t (Ico_subset_Icc_self ht)))
    (fun t ht ↦ hfV t (Ico_subset_Icc_self ht))
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ by simp) (fun t ht ↦ hgV t (Ico_subset_Icc_self ht)) (by simp [h0]) t ht
  rw [dist_eq_norm, add_zero, gronwallBound_zero_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact gronwallBound_mono le_rfl zero_le_one K.2 (by simpa using ht.2)
  · exact (norm_nonneg _).trans (hX _ (hfV 0 ⟨le_rfl, zero_le_one⟩))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- **Composition with a continuous function preserves uniform closeness** on a set with values
in a compact set. -/
theorem exists_close_comp {Ψ : E → F} {O C : Set E} (hO : IsOpen O)
    (hΨ : ContinuousOn Ψ O) (hC : IsCompact C) (hCO : C ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ C, ∀ y, ‖y - x‖ ≤ δ → y ∈ O ∧ ‖Ψ y - Ψ x‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := hC.exists_thickening_subset_open hO hCO
  obtain ⟨δ', hδ', h'⟩ := Metric.mem_uniformity_dist.1
    (hC.uniformContinuousAt_of_continuousAt Ψ (fun x hx ↦ hΨ.continuousAt (hO.mem_nhds (hCO hx)))
      (Metric.dist_mem_uniformity hε))
  refine ⟨min δ δ' / 2, half_pos (lt_min hδ hδ'), fun x hx y hy ↦ ?_⟩
  have h1 : dist y x < min δ δ' := by
    rw [dist_eq_norm]; exact hy.trans_lt (half_lt_self (lt_min hδ hδ'))
  refine ⟨h (Metric.mem_thickening_iff.2 ⟨x, hx, h1.trans_le (min_le_left _ _)⟩), ?_⟩
  have := h' (a := x) (b := y) (by rw [dist_comm]; exact h1.trans_le (min_le_right _ _)) hx
  rw [← dist_eq_norm, dist_comm]
  exact (show dist (Ψ x) (Ψ y) < ε from this).le

/-- The derivative of the difference is the derivative of order one of the difference. -/
theorem norm_fderiv_sub_le_of_iteratedFDeriv {f g : E → F} {x : E} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) {ε : ℝ}
    (h : ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k g x‖ ≤ ε) :
    ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun y ↦ f y - g y) x‖ ≤ ε := by
  intro k hk
  have h1 := iteratedFDeriv_sub_apply (i := k) (hf.of_le (by exact_mod_cast hk))
    (hg.of_le (by exact_mod_cast hk))
  have h2 : (fun y ↦ f y - g y) = f - g := rfl
  rw [h2, h1]
  exact h k hk

/-- The derivative of `Ψ (f x, v)` in `(x, v)` depends continuously on `(f x, v)` and on `Df`. -/
theorem continuousOn_fderiv_comp_prodMk {J V W : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ψ : J × V → F} {O : Set (J × V)} (hO : IsOpen O) (hΨ : ContDiffOn ℝ ∞ Ψ O) :
    ContinuousOn (fun p : (J × V) × (W →L[ℝ] J) ↦
      (fderiv ℝ Ψ p.1).comp ((p.2.comp (.fst ℝ W V)).prod (.snd ℝ W V))) (O ×ˢ univ) := by
  have h3 : ContinuousOn (fun p : (J × V) × (W →L[ℝ] J) ↦ fderiv ℝ Ψ p.1) (O ×ˢ univ) :=
    (hΨ.continuousOn_fderiv_of_isOpen hO (by simp)).comp continuousOn_fst fun p hp ↦ hp.1
  have h6 : ∀ A : W × V →L[ℝ] J, A.prod (.snd ℝ W V) = (ContinuousLinearMap.inl ℝ J V).comp A +
      (ContinuousLinearMap.inr ℝ J V).comp (.snd ℝ W V) := fun A ↦ by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp
  have h5 : Continuous fun p : (J × V) × (W →L[ℝ] J) ↦ p.2.comp (.fst ℝ W V) :=
    continuous_snd.clm_comp continuous_const
  simp only [h6]
  exact h3.clm_comp ((continuous_const.clm_comp h5).add continuous_const).continuousOn

/-- The maps `Φ_t`, `0 ≤ t ≤ 1`, are the flow of the field `X` with initial data in `D` and values
in `V`. -/
structure IsFlowOn (X : E → E) (V D : Set E) (Φ : ℝ → E → E) : Prop where
  smooth : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ D, ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ Φ p.1 p.2) (t, q)
  deriv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ D, HasDerivAt (fun s ↦ Φ s q) (X (Φ t q)) t
  init : ∀ q ∈ D, Φ 0 q = q
  mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ D, Φ t q ∈ V

/-- The field of the differential of the flow of `X`: `(p, w) ↦ (X(p), DX(p) w)`. -/
def tangentField (X : E → E) (q : E × E) : E × E := (X q.1, fderiv ℝ X q.1 q.2)

/-- The flow and its differential in the direction `w` solve the equation of `tangentField`. -/
theorem IsFlowOn.hasDerivAt {X : E → E} {V D : Set E} {Φ : ℝ → E → E} (h : IsFlowOn X V D Φ)
    (hD : IsOpen D) (hX : ∀ p ∈ V, ContDiffAt ℝ ∞ X p) {q : E} (hq : q ∈ D) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (w : E) :
    HasDerivAt (fun s ↦ (Φ s q, fderiv ℝ (Φ s) q w))
      (tangentField X (Φ t q, fderiv ℝ (Φ t) q w)) t :=
  (h.deriv t ht q hq).prodMk (hasDerivAt_fderiv_flow
    (G := fun p : ℝ × E ↦ Φ p.1 p.2) (h.smooth t ht q hq)
    ((hX _ (h.mem t ht q hq)).differentiableAt (by simp))
    (Filter.eventually_of_mem (hD.mem_nhds hq) (h.deriv t ht)) w)

theorem IsFlowOn.fderiv_zero {X : E → E} {V D : Set E} {Φ : ℝ → E → E} (h : IsFlowOn X V D Φ)
    (hD : IsOpen D) {q : E} (hq : q ∈ D) (w : E) : fderiv ℝ (Φ 0) q w = w := by
  have : Φ 0 =ᶠ[𝓝 q] id := by
    filter_upwards [hD.mem_nhds hq] with q' hq' using h.init q' hq'
  rw [this.fderiv_eq, fderiv_id]
  rfl

/-- The a priori bound of the differential of a flow. -/
theorem IsFlowOn.norm_fderiv_le {X : E → E} {V D : Set E} {Φ : ℝ → E → E} (h : IsFlowOn X V D Φ)
    (hD : IsOpen D) (hX : ∀ p ∈ V, ContDiffAt ℝ ∞ X p) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p ∈ V, ‖fderiv ℝ X p‖ ≤ B) {q : E} (hq : q ∈ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {w : E} (hw : ‖w‖ ≤ 1) : ‖fderiv ℝ (Φ t) q w‖ ≤ Real.exp B := by
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ fderiv ℝ (Φ s) q w)
      (fderiv ℝ X (Φ t q) (fderiv ℝ (Φ t) q w)) t := fun t ht ↦
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt hD hX hq ht w)
  have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := 1)
    (f := fun s ↦ fderiv ℝ (Φ s) q w) (δ := 1) (K := B) (ε := 0)
    (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by rw [h.fderiv_zero hD hq]; exact hw)
    (fun t ht ↦ by
      rw [add_zero]
      exact ((fderiv ℝ X _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hB _ (h.mem t (Ico_subset_Icc_self ht) q hq)) (norm_nonneg _)))
    t ht
  refine h1.trans ?_
  rw [gronwallBound_ε0, one_mul, sub_zero]
  exact Real.exp_le_exp.2 (mul_le_of_le_one_right hB0 ht.2)

/-- **The flows of fields close in `C¹` are close in `C¹`.** -/
theorem exists_flow_close [ProperSpace E] {X₀ : E → E} {V D : Set E} (hV : IsCompact V)
    (hD : IsOpen D) (hX₀ : ∀ p ∈ V, ContDiffAt ℝ ∞ X₀ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ X : E → E, (∀ p ∈ V, ContDiffAt ℝ ∞ X p) →
      (∀ p ∈ V, ‖X p - X₀ p‖ ≤ δ ∧ ‖fderiv ℝ X p - fderiv ℝ X₀ p‖ ≤ δ) →
      ∀ Φ Φ₀ : ℝ → E → E, IsFlowOn X V D Φ → IsFlowOn X₀ V D Φ₀ → ∀ q ∈ D, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖Φ t q - Φ₀ t q‖ ≤ ε ∧ ‖fderiv ℝ (Φ t) q - fderiv ℝ (Φ₀ t) q‖ ≤ ε := by
  obtain ⟨B, hB⟩ := hV.exists_bound_of_continuousOn (f := fderiv ℝ X₀) fun q hq ↦
    (((hX₀ q hq).fderiv_right (m := 1) (by simp)).continuousAt).continuousWithinAt
  set M := Real.exp (|B| + 1) with hM
  have hM0 : 0 < M := Real.exp_pos _
  set V' : Set (E × E) := V ×ˢ Metric.closedBall (0 : E) M with hV'def
  have hV' : IsCompact V' := hV.prod (isCompact_closedBall _ _)
  have hTs : ∀ p ∈ V', ContDiffAt ℝ 1 (tangentField X₀) p := fun p hp ↦ by
    have h1 := hX₀ _ hp.1
    exact ((h1.of_le (by simp)).comp p contDiffAt_fst).prodMk
      (((h1.fderiv_right (m := 1) (by simp)).comp p contDiffAt_fst).clm_apply contDiffAt_snd)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hV'
    (f := tangentField X₀) fun p hp ↦ by
      obtain ⟨K, t, ht, h⟩ := (hTs p hp).exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  set G := gronwallBound 0 L 1 1 with hG
  have hG0 : 0 ≤ G := by
    have h1 : gronwallBound 0 L 1 0 ≤ gronwallBound 0 (L : ℝ) 1 1 :=
      gronwallBound_mono le_rfl zero_le_one L.2 zero_le_one
    rwa [gronwallBound_x0] at h1
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ * (M + 1) * G ≤ ε := by
    refine ⟨min 1 (ε / ((M + 1) * (G + 1))), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ ε / ((M + 1) * (G + 1)) * (M + 1) * (G + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = ε := by field_simp
  refine ⟨δ, hδ, fun X hX hβ Φ Φ₀ hΦ hΦ₀ q hq t ht ↦ ?_⟩
  have hb₀ : ∀ p ∈ V, ‖fderiv ℝ X₀ p‖ ≤ |B| + 1 := fun p hp ↦
    (hB p hp).trans (by linarith [le_abs_self B])
  have hbβ : ∀ p ∈ V, ‖fderiv ℝ X p‖ ≤ |B| + 1 := fun p hp ↦ by
    have h1 := norm_le_norm_add_norm_sub' (fderiv ℝ X p) (fderiv ℝ X₀ p)
    linarith [(hβ p hp).2, hB p hp, le_abs_self B]
  have hT : ∀ p ∈ V', ‖tangentField X p - tangentField X₀ p‖ ≤ δ * (M + 1) := by
    intro p hp
    refine max_le ((hβ p.1 hp.1).1.trans (by nlinarith)) ?_
    have h1 : ‖(fderiv ℝ X p.1 - fderiv ℝ X₀ p.1) p.2‖ ≤ δ * M :=
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hβ p.1 hp.1).2
        (mem_closedBall_zero_iff.1 hp.2) (norm_nonneg _) hδ.le))
    exact h1.trans (by nlinarith)
  have key : ∀ w : E, ‖w‖ ≤ 1 → ‖(Φ t q, fderiv ℝ (Φ t) q w) -
      (Φ₀ t q, fderiv ℝ (Φ₀ t) q w)‖ ≤ ε := fun w hw ↦
    (dist_le_of_near_field hL hT
      (f := fun t ↦ (Φ t q, fderiv ℝ (Φ t) q w)) (g := fun t ↦ (Φ₀ t q, fderiv ℝ (Φ₀ t) q w))
      (fun t ht ↦ hΦ.hasDerivAt hD hX hq ht w) (fun t ht ↦ hΦ₀.hasDerivAt hD hX₀ hq ht w)
      (fun t ht ↦ ⟨hΦ.mem t ht q hq, mem_closedBall_zero_iff.2
        (hΦ.norm_fderiv_le hD hX (by positivity) hbβ hq ht hw)⟩)
      (fun t ht ↦ ⟨hΦ₀.mem t ht q hq, mem_closedBall_zero_iff.2
        (hΦ₀.norm_fderiv_le hD hX₀ (by positivity) hb₀ hq ht hw)⟩)
      (by simp only [hΦ.init q hq, hΦ₀.init q hq, hΦ.fderiv_zero hD hq, hΦ₀.fderiv_zero hD hq])
      ht).trans hδε
  refine ⟨(norm_fst_le _).trans (key 0 (by simp)), ?_⟩
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun w hw ↦ ?_
  exact (norm_snd_le ((Φ t q, fderiv ℝ (Φ t) q w) - (Φ₀ t q, fderiv ℝ (Φ₀ t) q w))).trans
    (key w hw.le)

end Abstract

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The chart metrics are close in `C²`.** -/
theorem eventually_jet_close (β₀ : Metric S) (x₀ : S) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝 β₀, ∀ z ∈ K, ‖chartJet β x₀ z - chartJet β₀ x₀ z‖ ≤ ε ∧
      ‖fderiv ℝ (chartJet β x₀) z - fderiv ℝ (chartJet β₀ x₀) z‖ ≤ ε := by
  have hu : ∀ j : ℕ, j ≤ 2 → ∀ᶠ β in 𝓝 β₀, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (chartG β x₀) z - iteratedFDeriv ℝ j (chartG β₀ x₀) z‖ ≤ ε :=
    fun j hj ↦ (Metric.tendstoUniformlyOn_iff.1
      ((ContMDiffRiemannianMetric.tendsto_chartCk_iff (I := 𝓡 2) (M := S) 2).1 tendsto_id x₀ j
        (by exact_mod_cast hj) K hKt hK) ε hε).mono fun β h z hz ↦ by
      have := (h z hz).le
      rwa [dist_comm, dist_eq_norm] at this
  filter_upwards [hu 0 (by norm_num), hu 1 (by norm_num), hu 2 le_rfl] with β h0 h1 h2 z hz
  have hnhds := (isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds (hKt hz)
  have hs : ∀ β : Metric S, ContDiffAt ℝ ∞ (chartG β x₀) z := fun β ↦
    (contDiffOn_chartG β x₀).contDiffAt hnhds
  have hd := norm_fderiv_sub_le_of_iteratedFDeriv (n := 2)
    ((hs β).of_le (by simp)) ((hs β₀).of_le (by simp))
    (ε := ε) (fun k hk ↦ by interval_cases k; exacts [h0 z hz, h1 z hz, h2 z hz])
  have hdiff : ∀ β : Metric S, ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (chartG β x₀) y := fun β ↦
    eventually_differentiableAt (hs β)
  have hdiff' : ∀ β : Metric S, DifferentiableAt ℝ (fderiv ℝ (chartG β x₀)) z := fun β ↦
    (((hs β).fderiv_right (m := 1) (by simp))).differentiableAt one_ne_zero
  have e1 : fderiv ℝ (fun y ↦ chartG β x₀ y - chartG β₀ x₀ y) =ᶠ[𝓝 z]
      fun y ↦ fderiv ℝ (chartG β x₀) y - fderiv ℝ (chartG β₀ x₀) y := by
    filter_upwards [hdiff β, hdiff β₀] with y hy hy'
    exact fderiv_fun_sub hy hy'
  have g0 : ‖chartG β x₀ z - chartG β₀ x₀ z‖ ≤ ε := by
    have := hd 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at this
  have g1 : ‖fderiv ℝ (chartG β x₀) z - fderiv ℝ (chartG β₀ x₀) z‖ ≤ ε := by
    have := hd 1 (by norm_num)
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, e1.self_of_nhds] at this
  have g2 : ‖fderiv ℝ (fderiv ℝ (chartG β x₀)) z - fderiv ℝ (fderiv ℝ (chartG β₀ x₀)) z‖ ≤ ε := by
    have := hd 2 le_rfl
    rwa [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero,
      e1.fderiv_eq, fderiv_fun_sub (hdiff' β) (hdiff' β₀)] at this
  refine ⟨max_le g0 g1, ?_⟩
  have e2 : ∀ β : Metric S, fderiv ℝ (chartJet β x₀) z =
      (fderiv ℝ (chartG β x₀) z).prod (fderiv ℝ (fderiv ℝ (chartG β x₀)) z) := fun β ↦
    (((hdiff β).self_of_nhds.hasFDerivAt).prodMk (hdiff' β).hasFDerivAt).fderiv
  rw [e2, e2]
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v ↦ ?_
  refine max_le ?_ ?_
  · exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (chartG β x₀) z - fderiv ℝ (chartG β₀ x₀) z)
      v).trans (mul_le_mul_of_nonneg_right g1 (norm_nonneg _))
  · exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ (chartG β x₀)) z -
      fderiv ℝ (fderiv ℝ (chartG β₀ x₀)) z) v).trans (mul_le_mul_of_nonneg_right g2 (norm_nonneg _))

/-! ### The geodesic flow -/

/-- The field of the geodesic flow in the chart at `x₀`. -/
def sprayC (β : Metric S) (x₀ : S) (q : E2 × E2) : E2 × E2 :=
  sprayJet (chartJet β x₀ q.1, q.2)

/-- The set of the bilinear forms that are invertible, as a condition on a jet and a velocity. -/
def jetDom : Set (((E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ)) × E2) :=
  {p | p.1.1.IsInvertible}

theorem isOpen_jetDom : IsOpen jetDom :=
  isOpen_setOf_isInvertible_bilin.preimage (continuous_fst.comp continuous_fst)

/-- The jet of the metric and the velocity, as a function of the point and the velocity. -/
def jetPt (β : Metric S) (x₀ : S) (q : E2 × E2) :
    ((E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ)) × E2 :=
  (chartJet β x₀ q.1, q.2)

theorem hasFDerivAt_jetPt (β : Metric S) (x₀ : S) {q : E2 × E2}
    (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) :
    HasFDerivAt (jetPt β x₀) (((fderiv ℝ (chartJet β x₀) q.1).comp (.fst ℝ E2 E2)).prod
      (.snd ℝ E2 E2)) q := by
  have h1 : DifferentiableAt ℝ (chartJet β x₀) q.1 :=
    ((contDiffOn_chartJet β x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hq)
      ).differentiableAt (by simp)
  exact (h1.hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd

theorem contDiffAt_sprayC (β : Metric S) (x₀ : S) {q : E2 × E2}
    (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) : ContDiffAt ℝ ∞ (sprayC β x₀) q := by
  have h1 : ContDiffAt ℝ ∞ (chartJet β x₀) q.1 :=
    (contDiffOn_chartJet β x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hq)
  exact (contDiffOn_sprayJet.contDiffAt (isOpen_jetDom.mem_nhds
    (isInvertible_chartG β x₀ hq))).comp q ((h1.comp q contDiffAt_fst).prodMk contDiffAt_snd)

theorem fderiv_sprayC (β : Metric S) (x₀ : S) {q : E2 × E2}
    (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) :
    fderiv ℝ (sprayC β x₀) q = (fderiv ℝ sprayJet (jetPt β x₀ q)).comp
      (((fderiv ℝ (chartJet β x₀) q.1).comp (.fst ℝ E2 E2)).prod (.snd ℝ E2 E2)) := by
  have h1 : DifferentiableAt ℝ sprayJet (jetPt β x₀ q) :=
    (contDiffOn_sprayJet.contDiffAt (isOpen_jetDom.mem_nhds
      (isInvertible_chartG β x₀ hq))).differentiableAt (by simp)
  exact (h1.hasFDerivAt.comp q (hasFDerivAt_jetPt β x₀ hq)).fderiv

/-- **The fields of the geodesic flows are close in `C¹`.** -/
theorem eventually_sprayC_close (β₀ : Metric S) (x₀ : S) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝 β₀, ∀ q ∈ K ×ˢ Metric.closedBall (0 : E2) 1,
      ‖sprayC β x₀ q - sprayC β₀ x₀ q‖ ≤ ε ∧
      ‖fderiv ℝ (sprayC β x₀) q - fderiv ℝ (sprayC β₀ x₀) q‖ ≤ ε := by
  have hV : IsCompact (K ×ˢ Metric.closedBall (0 : E2) 1) := hK.prod (isCompact_closedBall _ _)
  have ht := isOpen_extChartAt_target (I := 𝓡 2) x₀
  have hJc : ContinuousOn (jetPt β₀ x₀) (K ×ˢ Metric.closedBall (0 : E2) 1) := fun q hq ↦
    (hasFDerivAt_jetPt β₀ x₀ (hKt hq.1)).continuousAt.continuousWithinAt
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_close_comp isOpen_jetDom contDiffOn_sprayJet.continuousOn
    (hV.image_of_continuousOn hJc) (by
      rintro _ ⟨q, hq, rfl⟩
      exact isInvertible_chartG β₀ x₀ (hKt hq.1)) hε
  have hDc : ContinuousOn (fun q ↦ (jetPt β₀ x₀ q, fderiv ℝ (chartJet β₀ x₀) q.1))
      (K ×ˢ Metric.closedBall (0 : E2) 1) := by
    refine hJc.prodMk ?_
    refine ContinuousOn.comp (t := (extChartAt (𝓡 2) x₀).target)
      ((contDiffOn_chartJet β₀ x₀).continuousOn_fderiv_of_isOpen ht (by simp))
      continuousOn_fst fun q hq ↦ hKt hq.1
  have hΨ := continuousOn_fderiv_comp_prodMk (W := E2) isOpen_jetDom contDiffOn_sprayJet
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_close_comp (isOpen_jetDom.prod isOpen_univ) hΨ
    (hV.image_of_continuousOn hDc) (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨isInvertible_chartG β₀ x₀ (hKt hq.1), mem_univ _⟩) hε
  filter_upwards [eventually_jet_close β₀ x₀ hK hKt (lt_min hδ₁ hδ₂)] with β hβ q hq
  obtain ⟨g1, g2⟩ := hβ q.1 hq.1
  have g3 : ‖jetPt β x₀ q - jetPt β₀ x₀ q‖ ≤ min δ₁ δ₂ := by
    refine max_le g1 ?_
    simp only [jetPt, Prod.snd_sub, sub_self, norm_zero]
    exact (lt_min hδ₁ hδ₂).le
  refine ⟨(h1 _ (mem_image_of_mem _ hq) (jetPt β x₀ q) (g3.trans (min_le_left _ _))).2, ?_⟩
  rw [fderiv_sprayC β x₀ (hKt hq.1), fderiv_sprayC β₀ x₀ (hKt hq.1)]
  exact (h2 _ (mem_image_of_mem _ hq) (jetPt β x₀ q, fderiv ℝ (chartJet β x₀) q.1)
    ((max_le g3 g2).trans (min_le_right _ _))).2

/-- **Uniform ellipticity and bounds** of the chart metrics on a `C²` neighborhood. -/
theorem exists_nhds_chartFamily (β₀ : Metric S) (x₀ : S) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ 𝒰 ∈ 𝓝 β₀, ChartFamily (fun _ : 𝒰 ↦ 1) 0 (fun β ↦ (β : Metric S)) x₀ K := by
  obtain ⟨a, ha, Λ, B, -, hb⟩ := exists_chartMetric_bounds_C2 (l := 𝓝 β₀) (η := id) (η₀ := β₀)
    tendsto_id x₀ hK hKt
  have ht := isOpen_extChartAt_target (I := 𝓡 2) x₀
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_chartJet β₀ x₀).continuousOn.mono hKt)
  have hs : ∀ β : Metric S, ∀ z ∈ K, ContDiffAt ℝ ∞ (chartG β x₀) z := fun β z hz ↦
    (contDiffOn_chartG β x₀).contDiffAt (ht.mem_nhds (hKt hz))
  have hbd : ∀ β : Metric S, ∀ z ∈ K, ‖chartJet β x₀ z - chartJet β₀ x₀ z‖ ≤ 1 →
      ‖chartG β x₀ z‖ ≤ M + 1 ∧ ‖fderiv ℝ (chartG β x₀) z‖ ≤ M + 1 := fun β z hz h ↦ by
    have h1 := norm_le_norm_add_norm_sub' (chartJet β x₀ z) (chartJet β₀ x₀ z)
    have h3 := hM z hz
    have h4 : ‖chartJet β x₀ z‖ ≤ M + 1 := by linarith
    exact ⟨(le_max_left _ _).trans h4, (le_max_right _ _).trans h4⟩
  refine ⟨_, hb.and (eventually_jet_close β₀ x₀ hK hKt one_pos), fun _ ↦ le_rfl,
    ⟨a, ha, fun β z hz v ↦ (β.2.1 z hz).1 v⟩, ⟨fun β z hz ↦ hs _ z hz, fun k hk ↦ ⟨M + 1, ?_⟩⟩,
    ⟨fun β z hz ↦ (hs _ z hz).fderiv_right (by simp), fun k hk ↦ ⟨M + 1, ?_⟩⟩⟩
  · intro β z hz
    obtain rfl := Nat.le_zero.1 hk
    rw [norm_iteratedFDeriv_zero, one_pow, mul_one]
    exact (hbd β z hz (β.2.2 z hz).1).1
  · intro β z hz
    obtain rfl := Nat.le_zero.1 hk
    rw [norm_iteratedFDeriv_zero, one_pow, mul_one]
    exact (hbd β z hz (β.2.2 z hz).1).2

/-- The geodesic flow in the chart. -/
def flowC (β : Metric S) (x₀ : S) (t : ℝ) (q : E2 × E2) : E2 × E2 :=
  (geoC β x₀ t q, velC β x₀ t q)

/-- The confined geodesic flow is the flow of the field `sprayC`. -/
theorem isFlowOn_flowC (β : Metric S) (x₀ : S) {K₁ U : Set E2} {ρ : ℝ}
    (hK₁t : K₁ ⊆ (extChartAt (𝓡 2) x₀).target) (hUK : U ⊆ K₁)
    (hc : Confined (fun _ : Unit ↦ β) x₀ K₁ U ρ) :
    IsFlowOn (sprayC β x₀) (K₁ ×ˢ Metric.closedBall (0 : E2) 1) (U ×ˢ Metric.ball (0 : E2) ρ)
      (flowC β x₀) where
  smooth t ht q hq := (contDiffAt_geoC β x₀ (hK₁t (hUK hq.1)) (hc () q hq t ht).1).prodMk
    (contDiffAt_velC β x₀ (hK₁t (hUK hq.1)) (hc () q hq t ht).1)
  deriv t ht q hq := by
    obtain ⟨h1, h2⟩ := hasDerivAt_geoC β x₀ (hK₁t (hUK hq.1)) (hc () q hq t ht).1
      (hK₁t (hc () q hq t ht).2.1)
    exact h1.prodMk h2
  init q hq := by
    simp only [flowC, geoC_zero β x₀ (hK₁t (hUK hq.1)), velC_zero β x₀ (hK₁t (hUK hq.1))]
  mem t ht q hq := ⟨(hc () q hq t ht).2.1, mem_closedBall_zero_iff.2 (hc () q hq t ht).2.2⟩

/-- **The exponential maps are close in `C¹`.** Let the geodesic flows of the metrics of a `C²`
neighborhood of `β₀` be confined on `U × B(0, ρ)`. Then the exponential map of `β` in the chart
and its differential converge uniformly on `U × B(0, ρ)` to those of `β₀`. -/
theorem eventually_expC_close (β₀ : Metric S) (x₀ : S) {K₁ U : Set E2} {ρ : ℝ} (hU : IsOpen U)
    (hK₁ : IsCompact K₁) (hK₁t : K₁ ⊆ (extChartAt (𝓡 2) x₀).target) (hUK : U ⊆ K₁)
    (hc : ∀ᶠ β in 𝓝 β₀, Confined (fun _ : Unit ↦ β) x₀ K₁ U ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝 β₀, ∀ q ∈ U ×ˢ Metric.ball (0 : E2) ρ,
      ‖expC β x₀ q - expC β₀ x₀ q‖ ≤ ε ∧
      ‖fderiv ℝ (expC β x₀) q - fderiv ℝ (expC β₀ x₀) q‖ ≤ ε := by
  have hs : ∀ β : Metric S, ∀ p ∈ K₁ ×ˢ Metric.closedBall (0 : E2) 1,
      ContDiffAt ℝ ∞ (sprayC β x₀) p := fun β p hp ↦ contDiffAt_sprayC β x₀ (hK₁t hp.1)
  obtain ⟨δ, hδ, h⟩ := exists_flow_close (hK₁.prod (isCompact_closedBall (0 : E2) 1))
    (hU.prod (Metric.isOpen_ball (x := (0 : E2)) (ε := ρ))) (hs β₀) hε
  filter_upwards [hc, eventually_sprayC_close β₀ x₀ hK₁ hK₁t hδ] with β hcβ hβ q hq
  have hf := isFlowOn_flowC β x₀ hK₁t hUK hcβ
  have hf₀ := isFlowOn_flowC β₀ x₀ hK₁t hUK hc.self_of_nhds
  have h1t : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨h1, h2⟩ := h _ (hs β) hβ _ _ hf hf₀ q hq 1 h1t
  refine ⟨(norm_fst_le (flowC β x₀ 1 q - flowC β₀ x₀ 1 q)).trans h1, ?_⟩
  have e : ∀ β' : Metric S, Confined (fun _ : Unit ↦ β') x₀ K₁ U ρ →
      fderiv ℝ (expC β' x₀) q = (ContinuousLinearMap.fst ℝ E2 E2).comp
        (fderiv ℝ (flowC β' x₀ 1) q) := fun β' hc' ↦ by
    have h3 : DifferentiableAt ℝ (flowC β' x₀ 1) q :=
      ((((isFlowOn_flowC β' x₀ hK₁t hUK hc').smooth 1 h1t q hq).comp q
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
    exact ((ContinuousLinearMap.fst ℝ E2 E2).hasFDerivAt.comp q h3.hasFDerivAt).fderiv
  rw [e β hcβ, e β₀ hc.self_of_nhds, ← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E2 E2)).trans h2)

end HearSurface
