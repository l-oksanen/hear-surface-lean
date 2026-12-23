module

public import Solution.HearSurface.CubicProducts
public import Solution.HearSurface.SobolevLipschitz

/-!
# The bounds (16) for conformal backgrounds

This module proves the bounds (16) for a family of metrics `f_i b_i` (`hasBounds16_rescale`):

* the metrics `b_i` lie in a compact set `𝒦` of metrics;
* the factors `f_i` are bounded below by a positive constant;
* the Sobolev norms of the factors satisfy `‖f_i‖_{H^{l+2}} ≤ C_l h_i^{-σ (l-4)₊}` for every `l`.

The chart derivatives of the factors are bounded by Sobolev embedding, and the chart derivatives
of the metrics of `𝒦` are bounded by compactness. Leibniz's rule bounds the chart derivatives
of the products.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff NNReal ENNReal TauCeti.MetricCInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

local instance : NormedAddCommGroup (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- The chart metrics of a compact family of metrics are uniformly elliptic on a compact subset
of a chart target. -/
theorem exists_elliptic_chartMetric_of_isCompact {𝒦 : Set (Metric S)} (h𝒦 : IsCompact 𝒦)
    (x₀ : S) {K : Set E2} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ c > 0, ∀ η ∈ 𝒦, ∀ z ∈ K, ∀ v : E2, c * ‖v‖ ^ 2 ≤ chartMetric η x₀ z v v := by
  refine h𝒦.induction_on (p := fun s ↦ ∃ c > 0, ∀ η ∈ s, ∀ z ∈ K, ∀ v : E2,
      c * ‖v‖ ^ 2 ≤ chartMetric η x₀ z v v) ⟨1, one_pos, by simp⟩
    (fun s t hst ⟨c, hc, H⟩ ↦ ⟨c, hc, fun η hη ↦ H η (hst hη)⟩)
    (fun s t ⟨c, hc, H⟩ ⟨c', hc', H'⟩ ↦ ⟨min c c', lt_min hc hc', fun η hη z hz v ↦ hη.elim
      (fun h ↦ le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (H η h z hz v))
      (fun h ↦ le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
        (H' η h z hz v))⟩) fun η₀ _ ↦ ?_
  obtain ⟨c, hc, hev⟩ := eventually_elliptic_chartMetric η₀ x₀ hK hKt
  exact ⟨_, mem_nhdsWithin_of_mem_nhds hev, c, hc, fun η hη ↦ hη⟩

/-- The chart derivatives of the metric coefficients of a compact family of metrics are
uniformly bounded on a compact subset of a chart target. -/
theorem exists_norm_iteratedFDeriv_metricCoeff_le_of_isCompact {𝒦 : Set (Metric S)}
    (h𝒦 : IsCompact 𝒦) (x₀ : S) (j : ℕ) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ B : ℝ, ∀ η ∈ 𝒦, ∀ z ∈ K, ∀ k l : Fin 2,
      ‖iteratedFDeriv ℝ j (metricCoeff η x₀ k l) z‖ ≤ B := by
  have ho := isOpen_extChartAt_target (I := 𝓡 2) x₀
  obtain ⟨B, hB⟩ := exists_norm_iteratedFDeriv_chartMetric_le_of_isCompact h𝒦 x₀ j hK hKt
  let L : Fin 2 → Fin 2 → (E2 →L[ℝ] E2 →L[ℝ] ℝ) →L[ℝ] ℝ := fun k l ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).comp
      (ContinuousLinearMap.apply ℝ (E2 →L[ℝ] ℝ) (EuclideanSpace.single k 1))
  refine ⟨(∑ k, ∑ l, ‖L k l‖) * |B|, fun η hη z hz k l ↦ ?_⟩
  have hz' := hKt hz
  have hcomp : metricCoeff η x₀ k l = L k l ∘ chartMetric η x₀ := rfl
  have h1 : ‖iteratedFDeriv ℝ j (metricCoeff η x₀ k l) z‖ ≤
      ‖L k l‖ * ‖iteratedFDeriv ℝ j (chartMetric η x₀) z‖ := by
    rw [← iteratedFDerivWithin_of_isOpen j ho hz', ← iteratedFDerivWithin_of_isOpen j ho hz',
      hcomp]
    exact (L k l).norm_iteratedFDerivWithin_comp_left
      ((η.toNondegenerateMetric.contDiffOn_chartMetric x₀) _ hz') ho.uniqueDiffOn hz'
      (by exact_mod_cast le_top)
  have h3 : ‖L k l‖ ≤ ∑ k, ∑ l, ‖L k l‖ :=
    (Finset.single_le_sum (f := fun l ↦ ‖L k l‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun k ↦ ∑ l, ‖L k l‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k))
  calc _ ≤ ‖L k l‖ * ‖iteratedFDeriv ℝ j (chartMetric η x₀) z‖ := h1
    _ ≤ (∑ k, ∑ l, ‖L k l‖) * |B| := mul_le_mul h3 ((hB η hη z hz).trans (le_abs_self _))
        (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- The metric coefficients of `f b'` in a chart are those of `b'` times `f`. -/
theorem metricCoeff_rescale (b' : Metric S) {f : S → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    (hpos : ∀ y, 0 < f y) (x : S) (k l : Fin 2) :
    metricCoeff (b'.rescale f hf hpos) x k l =
      fun z ↦ f ((extChartAt (𝓡 2) x).symm z) * metricCoeff b' x k l z := by
  funext z
  simp only [metricCoeff, chartMetric, chartMetric_rescale b' hf hpos x]
  rfl

/-- The power `h^{-σ (i-4)₊}` increases with `i` for `0 < h ≤ 1`. -/
theorem rpow_neg_mono {h σ : ℝ} (hh : 0 < h ∧ h ≤ 1) (hσ : 0 ≤ σ) {i j : ℕ} (hij : i ≤ j) :
    h ^ (-(σ * max ((i : ℝ) - 4) 0)) ≤ h ^ (-(σ * max ((j : ℝ) - 4) 0)) := by
  refine Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 ?_
  have : max ((i : ℝ) - 4) 0 ≤ max ((j : ℝ) - 4) 0 :=
    max_le_max (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
                   linarith) le_rfl
  nlinarith

/-- **The bounds (16) for conformal backgrounds.** Let `b_i` lie in a compact set of metrics, let
the smooth factors `f_i` be bounded below by `c₀ > 0`, and let
`‖f_i‖_{H^{l+2}} ≤ C_l h_i^{-σ (l-4)₊}` for every `l`, `0 < h_i ≤ 1`. Then the metrics `f_i b_i`
satisfy the bounds (16) with the exponent `σ`. -/
theorem hasBounds16_rescale {𝒦 : Set (Metric S)} (h𝒦 : IsCompact 𝒦) {ι : Type*}
    (b' : ι → Metric S) (hb' : ∀ i, b' i ∈ 𝒦) (f : ι → C^∞⟮𝓡 2, S; ℝ⟯) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hpos : ∀ i y, c₀ ≤ f i y) (h : ι → ℝ) (hh : ∀ i, 0 < h i ∧ h i ≤ 1) {σ : ℝ} (hσ : 0 ≤ σ)
    (hf : ∀ l : ℕ, ∃ C : ℝ, ∀ i,
      sobolevNorm (l + 2) (f i) ≤ C * h i ^ (-(σ * max ((l : ℝ) - 4) 0))) :
    HasBounds16 σ ⊤ (fun i ↦ (b' i).rescale (f i) (f i).contMDiff
      (fun y ↦ hc₀.trans_le (hpos i y))) h := by
  obtain ⟨P⟩ := exists_chartPieces (X := S)
  have hc := fun p ↦ exists_elliptic_chartMetric_of_isCompact h𝒦 (P.pt p) (P.isCompact_K p)
    (P.K_subset p)
  choose c hc0 hc using hc
  have hB := fun (pm : P.ι × ℕ) ↦ exists_norm_iteratedFDeriv_metricCoeff_le_of_isCompact h𝒦
    (P.pt pm.1) pm.2 (P.isCompact_K pm.1) (P.K_subset pm.1)
  choose B hB using hB
  have hE := fun (pm : P.ι × ℕ) ↦ exists_norm_iteratedFDeriv_le_sobolevNorm (P.pt pm.1)
    (P.isCompact_K pm.1) (P.K_subset pm.1) pm.2
  choose E hE using hE
  choose Cf hCf using hf
  have hS : 0 < 1 + ∑ p, (c p)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun q _ ↦ (inv_pos.2 (hc0 q)).le)
  refine ⟨hh, P, c₀ * (1 + ∑ p, (c p)⁻¹)⁻¹, mul_pos hc₀ (inv_pos.2 hS),
    fun i p z hz v ↦ ?_, fun j _ ↦ ?_⟩
  · -- ellipticity
    have hcp : (1 + ∑ p, (c p)⁻¹)⁻¹ ≤ c p := by
      rw [inv_le_comm₀ hS (hc0 p)]
      have : (c p)⁻¹ ≤ ∑ p, (c p)⁻¹ :=
        Finset.single_le_sum (f := fun p ↦ (c p)⁻¹) (fun q _ ↦ (inv_pos.2 (hc0 q)).le)
          (Finset.mem_univ p)
      linarith
    have h1 := hc p (b' i) (hb' i) z hz v
    have h2 := hpos i ((extChartAt (𝓡 2) (P.pt p)).symm z)
    have e : chartMetric ((b' i).rescale (f i) (f i).contMDiff
        (fun y ↦ hc₀.trans_le (hpos i y))) (P.pt p) z v v =
        f i ((extChartAt (𝓡 2) (P.pt p)).symm z) * chartMetric (b' i) (P.pt p) z v v := by
      simp only [chartMetric, chartMetric_rescale (b' i) (f i).contMDiff
        (fun y ↦ hc₀.trans_le (hpos i y)) (P.pt p)]
      rfl
    rw [e]
    have h3 : 0 ≤ c p * ‖v‖ ^ 2 := by have := hc0 p; positivity
    calc c₀ * (1 + ∑ p, (c p)⁻¹)⁻¹ * ‖v‖ ^ 2 ≤ c₀ * (c p * ‖v‖ ^ 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcp (sq_nonneg _))
            hc₀.le
      _ ≤ f i ((extChartAt (𝓡 2) (P.pt p)).symm z) * chartMetric (b' i) (P.pt p) z v v :=
          mul_le_mul h2 h1 h3 (hc₀.le.trans h2)
  · -- the derivatives
    set K : ℝ := ∑ p, ∑ m ∈ Finset.range (j + 1),
      (j.choose m : ℝ) * (|E (p, m)| * |Cf m|) * |B (p, j - m)| with hK
    refine ⟨K, fun i p z hz k l ↦ ?_⟩
    set e := extChartAt (𝓡 2) (P.pt p)
    set T := e.target
    have ho : IsOpen T := isOpen_extChartAt_target (P.pt p)
    have hzT : z ∈ T := P.K_subset p hz
    have hF : ContDiffOn ℝ ∞ (fun z ↦ f i (e.symm z)) T := contMDiffOn_iff_contDiffOn.mp
      (((f i).contMDiff.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm (P.pt p))
        fun _ _ ↦ mem_univ _)
    have hG : ContDiffOn ℝ ∞ (metricCoeff (b' i) (P.pt p) k l) T :=
      contDiffOn_metricCoeff (b' i) (P.pt p) k l
    rw [metricCoeff_rescale, ← iteratedFDerivWithin_of_isOpen j ho hzT]
    have hL := norm_iteratedFDerivWithin_mul_le hF hG ho.uniqueDiffOn hzT (n := j)
      (by exact_mod_cast le_top)
    refine hL.trans ?_
    set w := h i ^ (-(σ * max ((j : ℝ) - 4) 0))
    have hw0 : 0 ≤ w := Real.rpow_nonneg (hh i).1.le _
    have hterm : ∀ m ∈ Finset.range (j + 1), (j.choose m : ℝ) *
        ‖iteratedFDerivWithin ℝ m (fun z ↦ f i (e.symm z)) T z‖ *
        ‖iteratedFDerivWithin ℝ (j - m) (metricCoeff (b' i) (P.pt p) k l) T z‖ ≤
        (j.choose m : ℝ) * (|E (p, m)| * |Cf m|) * |B (p, j - m)| * w := by
      intro m hm
      have hmj : m ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [iteratedFDerivWithin_of_isOpen m ho hzT,
        iteratedFDerivWithin_of_isOpen (j - m) ho hzT]
      have h1 : ‖iteratedFDeriv ℝ m (fun z ↦ f i (e.symm z)) z‖ ≤
          |E (p, m)| * |Cf m| * w := by
        have e1 := hE (p, m) (f i) z hz
        have e2 := hCf m i
        have e3 := rpow_neg_mono (hh i) hσ hmj
        have hn := sobolevNorm_nonneg (m + 2) (f i)
        calc ‖iteratedFDeriv ℝ m (fun z ↦ f i (e.symm z)) z‖ ≤
              E (p, m) * sobolevNorm (m + 2) (f i) := e1
          _ ≤ |E (p, m)| * sobolevNorm (m + 2) (f i) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hn
          _ ≤ |E (p, m)| * (|Cf m| * w) := by
              refine mul_le_mul_of_nonneg_left (e2.trans ?_) (abs_nonneg _)
              exact mul_le_mul (le_abs_self _) e3 (Real.rpow_nonneg (hh i).1.le _)
                (abs_nonneg _)
          _ = |E (p, m)| * |Cf m| * w := by ring
      have h2 : ‖iteratedFDeriv ℝ (j - m) (metricCoeff (b' i) (P.pt p) k l) z‖ ≤
          |B (p, j - m)| := (hB (p, j - m) (b' i) (hb' i) z hz k l).trans (le_abs_self _)
      calc (j.choose m : ℝ) * ‖iteratedFDeriv ℝ m (fun z ↦ f i (e.symm z)) z‖ *
            ‖iteratedFDeriv ℝ (j - m) (metricCoeff (b' i) (P.pt p) k l) z‖
          ≤ (j.choose m : ℝ) * (|E (p, m)| * |Cf m| * w) * |B (p, j - m)| := by
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hw0
    exact Finset.single_le_sum (f := fun p ↦ ∑ m ∈ Finset.range (j + 1),
      (j.choose m : ℝ) * (|E (p, m)| * |Cf m|) * |B (p, j - m)|)
      (fun q _ ↦ Finset.sum_nonneg fun m _ ↦ by positivity) (Finset.mem_univ p)

end HearSurface
