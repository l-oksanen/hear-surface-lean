module

public import Solution.HearSurface.Wave.TimeIterBound
public import Solution.HearSurface.Wave.EdgeKernel
public import Solution.HearSurface.Wave.KernelContinuity

/-!
# The amplitude of a closed path with positive times

The terms of the expansion of the propagator give the amplitude `edgeF` of an edge.

* `bddJets_edgeF`: the bounds of the amplitude of an edge.
* `bddJets_main`: the iterated integral of the terms of the expansion is its leading term plus `δ`
  times a family with bounded derivatives, where `δ` bounds the terms of positive index.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {κ P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : κ → Set P}

/-- The leading factor of an edge in families. -/
theorem bddJets_edgeLead (hD : ∀ k, IsOpen (D k)) {B : ℝ} (hB : ∀ k, ∀ p ∈ D k, ‖p‖ ≤ B)
    {r d : κ → P → ℝ} (hr : BddJets D r) (hd : BddJets D d) {r₀ r₁ d₀ d₁ : ℝ} (hr₀ : 0 < r₀)
    (hd₀ : 0 < d₀) (hrI : ∀ k, ∀ p ∈ D k, r k p ∈ Icc r₀ r₁) (hdI : ∀ k, ∀ p ∈ D k, d k p ∈ Icc d₀ d₁)
    {F : κ → P × (ℝ × E2) → ℂ} (hF : BddJets (fun k ↦ D k ×ˢ univ) F) :
    BddJets D fun k p ↦ edgeLead (r k p) (d k p) fun t ξ ↦ F k (p, (t, ξ)) := by
  set K : Set (ℝ × ℝ) := Icc r₀ r₁ ×ˢ Icc d₀ d₁
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  set Uo : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  have hUo : IsOpen Uo := isOpen_Ioi.prod isOpen_Ioi
  have hKU : K ⊆ Uo := fun q hq ↦ ⟨hr₀.trans_le hq.1.1, hd₀.trans_le hq.2.1⟩
  have hrd := hr.prodMk hd
  have hm : ∀ k, MapsTo (fun p ↦ (r k p, d k p)) (D k) K := fun k p hp ↦ ⟨hrI k p hp, hdI k p hp⟩
  have hq2 := BddJets.fixed_comp (Φ := fun q : ℝ × ℝ ↦ q.2 / (2 * q.1)) hUo
    (contDiff_snd.contDiffOn.div (contDiff_const.mul contDiff_fst).contDiffOn
      fun (q : ℝ × ℝ) (hq : q ∈ Uo) ↦ mul_ne_zero two_ne_zero (ne_of_gt hq.1)) hK hKU hrd hm
  have hq3 := (BddJets.fixed_comp (Φ := fun q : ℝ × ℝ ↦ (√(q.1 * q.2))⁻¹) hUo
    (((contDiff_fst.mul contDiff_snd).contDiffOn.sqrt fun (q : ℝ × ℝ) (hq : q ∈ Uo) ↦
      (mul_pos hq.1 hq.2).ne').inv fun (q : ℝ × ℝ) (hq : q ∈ Uo) ↦
        (Real.sqrt_pos.2 (mul_pos hq.1 hq.2)).ne') hK hKU hrd hm).ofReal
  have hq4 : BddJets D fun k p ↦ (EuclideanSpace.single 0 (r k p) : E2) :=
    BddJets.fixed_comp (K := Icc r₀ r₁) isOpen_univ contDiff_single_zero.contDiffOn isCompact_Icc
      (subset_univ _) hr hrI
  have hid : BddJets D fun _ p ↦ p := BddJets.linear (ContinuousLinearMap.id ℝ P) hB
  have h1 := hF.comp (hid.prodMk (hq2.prodMk hq4)) fun k p hp ↦ ⟨hp, mem_univ _⟩
  refine ((hq3.const_mul (c := fun _ ↦ edgeConst) (C := ‖edgeConst‖) fun _ ↦ le_rfl).mulC
    h1).congr_open hD fun k p hp ↦ ?_
  simp only [edgeLead, div_eq_mul_inv]
  push_cast
  rfl

/-- **A small change of the factors of a product.** -/
theorem bddJets_prod_sub {ι : Type*} (S : Finset ι) {δ : κ → ℝ} (hδ : ∀ k, 0 < δ k ∧ δ k ≤ 1)
    {f g : ι → κ → P → ℂ} (hg : ∀ i, BddJets D (g i))
    (hfg : ∀ i, BddJets D fun k p ↦ (δ k)⁻¹ • (f i k p - g i k p)) :
    BddJets D fun k p ↦ (δ k)⁻¹ • (∏ i ∈ S, f i k p - ∏ i ∈ S, g i k p) := by
  classical
  have hle : ∀ k, |δ k| ≤ 1 := fun k ↦ by rw [abs_of_pos (hδ k).1]; exact (hδ k).2
  have hf : ∀ i, BddJets D (f i) := fun i ↦ by
    have h1 := (hg i).add ((hfg i).const_smul hle)
    refine h1.congr fun k x _ ↦ Eventually.of_forall fun x ↦ ?_
    simp only
    rw [smul_inv_smul₀ (hδ k).1.ne']; ring
  induction S using Finset.induction_on with
  | empty => simpa using BddJets.const (D := D) (c := fun _ : κ ↦ (0 : ℂ)) (C := 0) (by simp)
  | insert i S hi ih =>
    have h1 := ((hf i).mulC ih).add ((hfg i).mulC (BddJets.prodC S hg))
    refine h1.congr fun k x _ ↦ Eventually.of_forall fun x ↦ ?_
    simp only
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    simp only [Complex.real_smul]
    ring

section Amplitude

variable {h δ : κ → ℝ} (hh : ∀ k, 0 < h k ∧ h k ≤ 1) (hδ : ∀ k, h k ≤ δ k ∧ δ k ≤ 1)
  {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν) {t₀ t₁ : ℝ}
  (ht₀ : 0 < t₀) (hν0 : ∀ t, ν t ≠ 0 → t ∈ Icc t₀ t₁)

/-- The amplitude of an edge: the time cutoff `ν` times the terms of the expansion of index at most
`J` with the spatial factors `s`. -/
def edgeF (h : ℝ) (Ξ : ℝ → ℂ) (ν : ℝ → ℝ) (J : ℕ) (s : ℕ → ℂ) (t : ℝ) (ξ : E2) : ℂ :=
  ν t * ∑ l ∈ Finset.range (J + 1), s l * propSymbol h Ξ l (t, ξ)

include hΞ in
theorem edgeF_support (hν0 : ∀ t, ν t ≠ 0 → t ∈ Icc t₀ t₁) {h : ℝ} {J : ℕ} {s : ℕ → ℂ} {t : ℝ} {ξ : E2}
    (h0 : edgeF h Ξ ν J s t ξ ≠ 0) : t ∈ Icc t₀ t₁ ∧ ‖ξ‖ ≤ √|R| := by
  refine ⟨hν0 t fun h1 ↦ h0 (by simp [edgeF, h1]), ?_⟩
  by_contra h1
  refine h0 ?_
  rw [edgeF, Finset.sum_eq_zero fun l _ ↦ ?_, mul_zero]
  rw [propSymbol_eq_zero hΞ, mul_zero]
  have h2 := Real.lt_sq_of_sqrt_lt (not_le.1 h1)
  exact (le_abs_self R).trans_lt h2

include hh hΞ hν hν0 ht₀ in
/-- One term of the amplitude. The factor `w` contains the power `h ^ l`. -/
theorem bddJets_edgeTerm (_hD : ∀ k, IsOpen (D k)) {B : ℝ} (hB : ∀ k, ∀ p ∈ D k, ‖p‖ ≤ B)
    {w : κ → P → ℂ} (hw : BddJets D w) (l : ℕ) :
    BddJets (fun k ↦ D k ×ˢ univ) fun k (q : P × (ℝ × E2)) ↦
      (ν q.2.1 : ℂ) * (w k q.1 * (((h k ^ l)⁻¹ : ℝ) • propSymbol (h k) Ξ l q.2)) := by
  set M := √|R|
  set D' : κ → Set (P × (ℝ × E2)) := fun k ↦
    D k ×ˢ (Metric.ball 0 (|t₁| + 1) ×ˢ Metric.ball 0 (M + 1))
  have hz : ∀ k (q : P × (ℝ × E2)), q ∉ (univ ×ˢ (Metric.closedBall 0 |t₁| ×ˢ Metric.closedBall 0 M) :
      Set (P × (ℝ × E2))) →
      (ν q.2.1 : ℂ) * (w k q.1 * (((h k ^ l)⁻¹ : ℝ) • propSymbol (h k) Ξ l q.2)) = 0 := by
    intro k q hq
    by_contra h0
    have h1 : ν q.2.1 ≠ 0 := fun h1 ↦ h0 (by simp [h1])
    have h2 := hν0 _ h1
    refine hq ⟨mem_univ _, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (ht₀.le.trans h2.1)]
      exact h2.2.trans (le_abs_self _)
    · rw [mem_closedBall_zero_iff]
      by_contra h4
      have h5 := Real.lt_sq_of_sqrt_lt (not_le.1 h4)
      exact h0 (by rw [propSymbol_eq_zero hΞ _ _ ((le_abs_self R).trans_lt h5)]; simp)
  refine BddJets.extend (D' := D') ?_ fun k q hq hq' ↦ ?_
  · have hbdd : ∀ k, ∀ q ∈ D' k, ‖q‖ ≤ max B (max (|t₁| + 1) (M + 1)) := fun k q hq ↦ by
      rw [Prod.norm_def, Prod.norm_def]
      exact max_le_max (hB k _ hq.1) (max_le_max (mem_ball_zero_iff.1 hq.2.1).le
        (mem_ball_zero_iff.1 hq.2.2).le)
    have hlin : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : P × (ℝ × E2) →L[ℝ] W),
        BddJets D' fun _ q ↦ L q := fun L ↦ BddJets.linear L
      (C := ‖L‖ * max B (max (|t₁| + 1) (M + 1))) fun k q hq ↦
        (L.le_opNorm q).trans (mul_le_mul_of_nonneg_left (hbdd k q hq) (norm_nonneg _))
    have hp := hlin (ContinuousLinearMap.fst ℝ P (ℝ × E2))
    have hτ := hlin (ContinuousLinearMap.snd ℝ P (ℝ × E2))
    have ht := hlin ((ContinuousLinearMap.fst ℝ ℝ E2).comp (ContinuousLinearMap.snd ℝ P (ℝ × E2)))
    have hsy : BddJets (fun _ : κ ↦ {τ : ℝ × E2 | |τ.1| ≤ |t₁| + 1})
        fun k τ ↦ ((h k ^ l)⁻¹ : ℝ) • propSymbol (h k) Ξ l τ := fun N ↦ by
      have h1 := wBd_propSymbol (σ := 0) le_rfl hh hΞ (|t₁| + 1) l N
      simpa using h1
    have h1 := BddJets.fixed_comp (Φ := fun t : ℝ ↦ (ν t : ℂ)) (K := Icc (-(|t₁| + 1)) (|t₁| + 1))
      isOpen_univ (Complex.ofRealCLM.contDiff.comp hν).contDiffOn isCompact_Icc (subset_univ _) ht
        fun k q hq ↦ by
          have := mem_ball_zero_iff.1 hq.2.1
          rw [Real.norm_eq_abs, abs_lt] at this
          exact ⟨this.1.le, this.2.le⟩
    exact h1.mulC ((hw.comp hp fun k q hq ↦ hq.1).mulC (hsy.comp hτ fun k q hq ↦ by
      have := mem_ball_zero_iff.1 hq.2.1
      exact this.le))
  · have hcl : IsClosed (univ ×ˢ (Metric.closedBall 0 |t₁| ×ˢ Metric.closedBall 0 M) :
        Set (P × (ℝ × E2))) :=
      isClosed_univ.prod (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
    have hq2 : q ∉ (univ ×ˢ (Metric.closedBall 0 |t₁| ×ˢ Metric.closedBall 0 M) :
        Set (P × (ℝ × E2))) := fun h1 ↦ hq' ⟨hq.1, Metric.closedBall_subset_ball (by linarith) h1.2.1,
          Metric.closedBall_subset_ball (by linarith) h1.2.2⟩
    filter_upwards [hcl.isOpen_compl.mem_nhds hq2] with q' h2 using hz k q' h2

variable {s : ℕ → κ → P → ℂ} (hs0 : BddJets D (s 0))
  (hsl : ∀ l, 1 ≤ l → BddJets D fun k p ↦ ((δ k)⁻¹ * h k ^ l) • s l k p)

include hh hΞ hν hν0 ht₀ hs0 in
/-- The amplitude of an edge for the index zero. -/
theorem bddJets_edgeF_zero (hD : ∀ k, IsOpen (D k)) {B : ℝ} (hB : ∀ k, ∀ p ∈ D k, ‖p‖ ≤ B) :
    BddJets (fun k ↦ D k ×ˢ univ) fun k (q : P × (ℝ × E2)) ↦
      edgeF (h k) Ξ ν 0 (fun l ↦ s l k q.1) q.2.1 q.2.2 := by
  have h1 := bddJets_edgeTerm hh hΞ hν ht₀ hν0 hD hB hs0 0
  simpa [edgeF] using h1

include hh hΞ hν hν0 ht₀ hsl in
/-- The terms of positive index are `O(δ)`. -/
theorem bddJets_edgeF_sub (hD : ∀ k, IsOpen (D k)) {B : ℝ} (hB : ∀ k, ∀ p ∈ D k, ‖p‖ ≤ B) (J : ℕ) :
    BddJets (fun k ↦ D k ×ˢ univ) fun k (q : P × (ℝ × E2)) ↦
      (δ k)⁻¹ • (edgeF (h k) Ξ ν J (fun l ↦ s l k q.1) q.2.1 q.2.2 -
        edgeF (h k) Ξ ν 0 (fun l ↦ s l k q.1) q.2.1 q.2.2) := by
  have h1 := BddJets.sum (Finset.range J) fun l : ℕ ↦ bddJets_edgeTerm hh hΞ hν ht₀ hν0 hD hB
    (hsl (l + 1) (by omega)) (l + 1)
  refine h1.congr fun k q _ ↦ Eventually.of_forall fun q ↦ ?_
  have hh0 := (hh k).1
  simp only [edgeF]
  rw [Finset.sum_range_succ', ← mul_sub]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, add_sub_cancel_right]
  rw [← mul_smul_comm, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Complex.real_smul]
  push_cast
  have h2 : (h k : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
  field_simp

end Amplitude

/-- **The iterated integral of the terms of the expansion.** -/
theorem bddJets_main {h δ : κ → ℝ} (hh : ∀ k, 0 < h k ∧ h k ≤ 1) (hδ : ∀ k, h k ≤ δ k ∧ δ k ≤ 1)
    {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν)
    {r₀ r₁ d₀ d₁ t₀ t₁ : ℝ} (hr₀ : 0 < r₀) (hd₀ : 0 < d₀) (ht₀ : 0 < t₀) (ht₁ : d₁ / (2 * r₀) ≤ t₁)
    (hν0 : ∀ t, ν t ≠ 0 → t ∈ Icc t₀ t₁) (hD : ∀ k, IsOpen (D k)) {B : ℝ}
    (hB : ∀ k, ∀ p ∈ D k, ‖p‖ ≤ B) {n : ℕ} {r : κ → P → ℝ} {d : Fin n → κ → P → ℝ}
    (hr : BddJets D r) (hd : ∀ j, BddJets D (d j)) (hrI : ∀ k, ∀ p ∈ D k, r k p ∈ Icc r₀ r₁)
    (hdI : ∀ j k, ∀ p ∈ D k, d j k p ∈ Icc d₀ d₁) {s : Fin n → ℕ → κ → P → ℂ}
    (hs0 : ∀ j, BddJets D (s j 0))
    (hsl : ∀ j l, 1 ≤ l → BddJets D fun k p ↦ ((δ k)⁻¹ * h k ^ l) • s j l k p) (J : ℕ)
    {A : κ → P × ℝ → ℂ} (hA : BddJets (fun k ↦ D k ×ˢ univ) A) :
    BddJets D fun k p ↦ (δ k)⁻¹ • (timeIter
      (fun j ↦ edgeW (h k) (r k p) (d j k p) (edgeF (h k) Ξ ν J fun l ↦ s j l k p))
        (fun s ↦ A k (p, s)) - A k (p, ∑ j, d j k p / (2 * r k p)) *
          ∏ j, edgeLead (r k p) (d j k p) (edgeF (h k) Ξ ν 0 fun l ↦ s j l k p)) := by
  have hδ0 : ∀ k, 0 < δ k := fun k ↦ (hh k).1.trans_le (hδ k).1
  have hle : ∀ k, |δ k| ≤ 1 := fun k ↦ by rw [abs_of_pos (hδ0 k)]; exact (hδ k).2
  have hF0 := fun j ↦ bddJets_edgeF_zero hh hΞ hν ht₀ hν0 (hs0 j) hD hB
  have hFs := fun j ↦ bddJets_edgeF_sub hh hΞ hν ht₀ hν0 (hsl j) hD hB J
  have hF : ∀ j, BddJets (fun k ↦ D k ×ˢ univ) fun k (q : P × (ℝ × E2)) ↦
      edgeF (h k) Ξ ν J (fun l ↦ s j l k q.1) q.2.1 q.2.2 := fun j ↦ by
    refine ((hF0 j).add ((hFs j).const_smul hle)).congr fun k q _ ↦ Eventually.of_forall fun q ↦ ?_
    simp only
    rw [smul_inv_smul₀ (hδ0 k).ne']; ring
  have h1 := bddJets_timeIter hh hr₀ hd₀ ht₀ ht₁ n hD ⟨B, hB⟩ hr hd hrI hdI hF
    (fun j k p _ t ξ h0 ↦ edgeF_support hΞ hν0 h0) hA
  have h2 : ∀ j, BddJets D fun k p ↦ (δ k)⁻¹ •
      (edgeLead (r k p) (d j k p) (edgeF (h k) Ξ ν J fun l ↦ s j l k p) -
        edgeLead (r k p) (d j k p) (edgeF (h k) Ξ ν 0 fun l ↦ s j l k p)) := fun j ↦ by
    refine (bddJets_edgeLead hD hB hr (hd j) hr₀ hd₀ hrI (hdI j) (hFs j)).congr fun k q _ ↦
      Eventually.of_forall fun q ↦ ?_
    simp only [edgeLead, Complex.real_smul]
    ring
  have h3 := bddJets_prod_sub Finset.univ (fun k ↦ ⟨hδ0 k, (hδ k).2⟩)
    (fun j ↦ bddJets_edgeLead hD hB hr (hd j) hr₀ hd₀ hrI (hdI j) (hF0 j)) h2
  -- the value of `A`
  have hid : BddJets D fun _ p ↦ p := BddJets.linear (ContinuousLinearMap.id ℝ P) hB
  have hq2 := fun j ↦ BddJets.fixed_comp (Φ := fun q : ℝ × ℝ ↦ q.2 / (2 * q.1))
    (U := Ioi 0 ×ˢ Ioi 0) (K := Icc r₀ r₁ ×ˢ Icc d₀ d₁) (isOpen_Ioi.prod isOpen_Ioi)
    (contDiff_snd.contDiffOn.div (contDiff_const.mul contDiff_fst).contDiffOn
      fun (q : ℝ × ℝ) (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ mul_ne_zero two_ne_zero (ne_of_gt hq.1))
    (isCompact_Icc.prod isCompact_Icc)
    (fun q hq ↦ ⟨hr₀.trans_le hq.1.1, hd₀.trans_le hq.2.1⟩) (hr.prodMk (hd j))
    fun k p hp ↦ ⟨hrI k p hp, hdI j k p hp⟩
  have h4 := hA.comp (hid.prodMk (BddJets.sum Finset.univ hq2)) fun k p hp ↦ ⟨hp, mem_univ _⟩
  have hr' : ∀ k, |(δ k)⁻¹ * h k| ≤ 1 := fun k ↦ by
    have := (hh k).1; have := hδ0 k
    rw [abs_of_pos (by positivity), inv_mul_le_iff₀ (hδ0 k), mul_one]
    exact (hδ k).1
  refine ((h1.const_smul hr').add (h4.mulC h3)).congr fun k p _ ↦ Eventually.of_forall fun p ↦ ?_
  have h5 : (h k : ℂ) ≠ 0 := by exact_mod_cast (hh k).1.ne'
  simp only [Complex.real_smul]
  push_cast
  field_simp
  ring

end HearSurface
