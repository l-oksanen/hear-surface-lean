module

public import Solution.HearSurface.Wave.EdgeIntegral

/-!
# Iterated integrals over the edges of a closed path

`edgeIter h r d F A` integrates the function `A` of the sum of the times against the integrals of
the edges, one edge after the other.

* `edgeIter_eq_integral`: the iterated integral is an integral over the orthant of the times.
* `bddJets_edgeIter`: the iterated integral is its leading term plus `h` times a family with bounded
  derivatives.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The integral over the momentum of an edge, as a function of the time. -/
def edgeW (h r d : ℝ) (F : ℝ → E2 → ℂ) (t : ℝ) : ℂ :=
  ((h ^ (1 / 2 : ℝ) * ((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) : ℂ) * ∫ ξ : E2,
    Complex.exp (((t * r ^ 2 - r * d + (⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ - t * ‖ξ‖ ^ 2)) / h : ℝ) *
      Complex.I) * F t ξ

theorem edgeInt_mul (h r d : ℝ) (F : ℝ → E2 → ℂ) (N : ℝ → ℂ) :
    edgeInt h r d (fun t ξ ↦ F t ξ * N t) = ∫ t in Ioi (0 : ℝ), edgeW h r d F t * N t := by
  rw [edgeInt, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [edgeW]
  refine (congrArg _ ?_).trans (mul_assoc _ _ _).symm
  rw [← integral_mul_const]
  congr 1
  funext ξ
  ring

/-- **The iterated integral** of `A(t₁ + ⋯ + t_k)` against functions `W_j(t_j)` of the times. -/
def timeIter : ∀ {k : ℕ}, (Fin k → ℝ → ℂ) → (ℝ → ℂ) → ℂ
  | 0, _, A => A 0
  | _ + 1, W, A => ∫ t in Ioi (0 : ℝ), W 0 t * timeIter (fun j ↦ W j.succ) fun s ↦ A (t + s)

/-- The iterated integral is the integral over the orthant. -/
theorem timeIter_eq_integral {k : ℕ} {W : Fin k → ℝ → ℂ} (hW : ∀ j, Continuous (W j))
    (hWc : ∀ j, HasCompactSupport (W j)) {A : ℝ → ℂ} (hA : Continuous A) :
    ∫ t in Set.pi univ fun _ : Fin k ↦ Ioi (0 : ℝ), A (∑ j, t j) * ∏ j, W j (t j) =
      timeIter W A := by
  induction k generalizing A with
  | zero =>
    have : (Set.pi univ fun _ : Fin 0 ↦ Ioi (0 : ℝ)) = univ := by ext; simp
    rw [this, setIntegral_univ, timeIter]
    simp [volume_pi, measureReal_def, Measure.pi_empty_univ]
  | succ k ih =>
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have he : ∀ q : ℝ × (Fin k → ℝ), e q = Fin.cons q.1 q.2 := fun q ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    have hpre : e ⁻¹' (Set.pi univ fun _ : Fin (k + 1) ↦ Ioi (0 : ℝ)) =
        Ioi (0 : ℝ) ×ˢ (Set.pi univ fun _ : Fin k ↦ Ioi (0 : ℝ)) := by
      ext q
      simp only [mem_preimage, he, Set.mem_pi, mem_univ, true_imp_iff, mem_prod, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre]
    simp only [he, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [timeIter, Measure.volume_eq_prod, setIntegral_prod]
    · refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only
      rw [← ih (fun j ↦ hW j.succ) (fun j ↦ hWc j.succ) (A := fun s ↦ A (t + s))
        (hA.comp (continuous_const.add continuous_id)),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      ring
    · refine (Continuous.integrable_of_hasCompactSupport ?_ ?_).integrableOn
      · refine (hA.comp (continuous_fst.add (continuous_finsetSum _ fun j _ ↦
          (continuous_apply j).comp continuous_snd))).mul (((hW 0).comp continuous_fst).mul
            (continuous_finsetProd _ fun j _ ↦ (hW j.succ).comp
              ((continuous_apply j).comp continuous_snd)))
      · refine HasCompactSupport.intro ((hWc 0).prod
          (isCompact_univ_pi fun j : Fin k ↦ hWc j.succ)) fun q hq ↦ ?_
        by_cases h0 : q.1 ∈ tsupport (W 0)
        · have h1 : ∃ j : Fin k, q.2 j ∉ tsupport (W j.succ) := by
            by_contra! h2
            exact hq ⟨h0, fun j _ ↦ h2 j⟩
          obtain ⟨j, hj⟩ := h1
          have h3 : ∏ j : Fin k, W j.succ (q.2 j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport hj)
          simp only [h3, mul_zero]
        · simp only [image_eq_zero_of_notMem_tsupport h0, zero_mul, mul_zero]

/-- The leading factor of an edge. -/
def edgeLead (r d : ℝ) (F : ℝ → E2 → ℂ) : ℂ :=
  edgeConst / √(r * d) * F (d / (2 * r)) (EuclideanSpace.single 0 r)

/-- **Iterated integrals of the edges in families.** -/
theorem bddJets_timeIter {κ : Type*} {h : κ → ℝ} (hh : ∀ k, 0 < h k ∧ h k ≤ 1)
    {r₀ r₁ d₀ d₁ t₀ t₁ M : ℝ} (hr₀ : 0 < r₀) (hd₀ : 0 < d₀) (ht₀ : 0 < t₀) (ht₁ : d₁ / (2 * r₀) ≤ t₁)
    (n : ℕ) : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : κ → Set P},
    (∀ k, IsOpen (D k)) → (∃ B, ∀ k, ∀ p ∈ D k, ‖p‖ ≤ B) → ∀ {r : κ → P → ℝ} {d : Fin n → κ → P → ℝ},
    BddJets D r → (∀ j, BddJets D (d j)) → (∀ k, ∀ p ∈ D k, r k p ∈ Icc r₀ r₁) →
    (∀ j k, ∀ p ∈ D k, d j k p ∈ Icc d₀ d₁) → ∀ {F : Fin n → κ → P × (ℝ × E2) → ℂ},
    (∀ j, BddJets (fun k ↦ D k ×ˢ univ) (F j)) →
    (∀ j k, ∀ p ∈ D k, ∀ t ξ, F j k (p, (t, ξ)) ≠ 0 → t ∈ Icc t₀ t₁ ∧ ‖ξ‖ ≤ M) →
    ∀ {A : κ → P × ℝ → ℂ}, BddJets (fun k ↦ D k ×ˢ univ) A →
    BddJets D fun k p ↦ (h k)⁻¹ • (timeIter
      (fun j ↦ edgeW (h k) (r k p) (d j k p) fun t ξ ↦ F j k (p, (t, ξ))) (fun s ↦ A k (p, s)) -
        A k (p, ∑ j, d j k p / (2 * r k p)) *
          ∏ j, edgeLead (r k p) (d j k p) fun t ξ ↦ F j k (p, (t, ξ))) := by
  induction n with
  | zero =>
    intro P _ _ D hD hB r d hr hd hrI hdI F hF hF0 A hA
    simp only [timeIter, Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, mul_one, sub_self,
      smul_zero]
    exact BddJets.const (c := fun _ ↦ (0 : ℂ)) (C := 0) fun _ ↦ by simp
  | succ n ih =>
    intro P _ _ D hD hB r d hr hd hrI hdI F hF hF0 A hA
    obtain ⟨B, hB⟩ := hB
    have hinv : ∀ k, |h k| ≤ 1 := fun k ↦ by rw [abs_of_pos (hh k).1]; exact (hh k).2
    -- the inner integrals
    set D' : κ → Set (P × ℝ) := fun k ↦ D k ×ˢ Metric.ball 0 (|t₁| + 1)
    have hD' : ∀ k, IsOpen (D' k) := fun k ↦ (hD k).prod Metric.isOpen_ball
    have hfst : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : κ → P → V}, BddJets D f →
        BddJets D' fun k q ↦ f k q.1 := fun {V _ _ f} hf ↦ by
      simpa using hf.comp_affine (ContinuousLinearMap.fst ℝ P ℝ) (fun _ ↦ 0) (D := D')
        (fun k q hq ↦ by simpa using hq.1)
    set L₁ : (P × ℝ) × (ℝ × E2) →L[ℝ] P × (ℝ × E2) :=
      ((ContinuousLinearMap.fst ℝ P ℝ).comp (ContinuousLinearMap.fst ℝ (P × ℝ) (ℝ × E2))).prod
        (ContinuousLinearMap.snd ℝ (P × ℝ) (ℝ × E2))
    set L₂ : (P × ℝ) × ℝ →L[ℝ] P × ℝ :=
      ((ContinuousLinearMap.fst ℝ P ℝ).comp (ContinuousLinearMap.fst ℝ (P × ℝ) ℝ)).prod
        ((ContinuousLinearMap.snd ℝ P ℝ).comp (ContinuousLinearMap.fst ℝ (P × ℝ) ℝ) +
          ContinuousLinearMap.snd ℝ (P × ℝ) ℝ)
    have hin := ih (P := P × ℝ) (D := D') hD' ⟨max B (|t₁| + 1), fun k q hq ↦ by
        rw [Prod.norm_def]
        exact max_le_max (hB k _ hq.1) (mem_ball_zero_iff.1 hq.2).le⟩
      (r := fun k q ↦ r k q.1) (d := fun j k q ↦ d j.succ k q.1) (hfst hr) (fun j ↦ hfst (hd j.succ))
      (fun k q hq ↦ hrI k _ hq.1) (fun j k q hq ↦ hdI j.succ k _ hq.1)
      (F := fun j k q ↦ F j.succ k (q.1.1, q.2)) (fun j ↦ by
        simpa [L₁] using (hF j.succ).comp_affine L₁ (fun _ ↦ 0) (D := fun k ↦ D' k ×ˢ univ)
          (fun k q hq ↦ by simpa [L₁] using hq.1.1))
      (fun j k q hq t ξ h0 ↦ hF0 j.succ k _ hq.1 t ξ h0)
      (A := fun k q ↦ A k (q.1.1, q.1.2 + q.2)) (by
        simpa [L₂] using hA.comp_affine L₂ (fun _ ↦ 0) (D := fun k ↦ D' k ×ˢ univ)
          (fun k q hq ↦ by simpa [L₂] using hq.1.1))
    set N : κ → P × ℝ → ℂ := fun k q ↦ timeIter
      (fun j : Fin n ↦ edgeW (h k) (r k q.1) (d j.succ k q.1) fun t ξ ↦ F j.succ k (q.1, (t, ξ)))
        (fun s ↦ A k (q.1, q.2 + s)) with hN
    set N₀ : κ → P × ℝ → ℂ := fun k q ↦
      A k (q.1, q.2 + ∑ j : Fin n, d j.succ k q.1 / (2 * r k q.1)) *
        ∏ j : Fin n, edgeLead (r k q.1) (d j.succ k q.1) fun t ξ ↦ F j.succ k (q.1, (t, ξ)) with hN₀
    set e₁ : κ → P × ℝ → ℂ := fun k q ↦ (h k)⁻¹ • (N k q - N₀ k q) with he₁
    have hin' : BddJets D' e₁ := hin
    have hNe : ∀ k q, N k q = N₀ k q + h k • e₁ k q := fun k q ↦ by
      rw [he₁]
      simp only
      rw [smul_inv_smul₀ (hh k).1.ne', add_sub_cancel]
    -- the leading terms
    set K : Set (ℝ × ℝ) := Icc r₀ r₁ ×ˢ Icc d₀ d₁
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    set Uo : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
    have hUo : IsOpen Uo := isOpen_Ioi.prod isOpen_Ioi
    have hKU : K ⊆ Uo := fun q hq ↦ ⟨hr₀.trans_le hq.1.1, hd₀.trans_le hq.2.1⟩
    have hrd := fun j ↦ hr.prodMk (hd j)
    have hm : ∀ j k, MapsTo (fun p ↦ (r k p, d j k p)) (D k) K := fun j k p hp ↦
      ⟨hrI k p hp, hdI j k p hp⟩
    have hq2 := fun j ↦ BddJets.fixed_comp (Φ := fun q : ℝ × ℝ ↦ q.2 / (2 * q.1)) hUo
      (contDiff_snd.contDiffOn.div (contDiff_const.mul contDiff_fst).contDiffOn
        fun (q : ℝ × ℝ) (hq : q ∈ Uo) ↦ mul_ne_zero two_ne_zero (ne_of_gt hq.1)) hK hKU (hrd j) (hm j)
    have hq3 := fun j ↦ (BddJets.fixed_comp (Φ := fun q : ℝ × ℝ ↦ (√(q.1 * q.2))⁻¹) hUo
      (((contDiff_fst.mul contDiff_snd).contDiffOn.sqrt fun (q : ℝ × ℝ) (hq : q ∈ Uo) ↦
        (mul_pos hq.1 hq.2).ne').inv fun (q : ℝ × ℝ) (hq : q ∈ Uo) ↦ (Real.sqrt_pos.2 (mul_pos hq.1 hq.2)).ne') hK hKU
          (hrd j) (hm j)).ofReal
    have hq4 : BddJets D fun k p ↦ (EuclideanSpace.single 0 (r k p) : E2) :=
      BddJets.fixed_comp (K := Icc r₀ r₁) isOpen_univ contDiff_single_zero.contDiffOn isCompact_Icc
        (subset_univ _) hr hrI
    have hid : BddJets D fun _ p ↦ p := BddJets.linear (ContinuousLinearMap.id ℝ P) hB
    have hlead : ∀ j, BddJets D fun k p ↦
        edgeLead (r k p) (d j k p) fun t ξ ↦ F j k (p, (t, ξ)) := fun j ↦ by
      have h1 := (hF j).comp (hid.prodMk ((hq2 j).prodMk hq4)) fun k p hp ↦ ⟨hp, mem_univ _⟩
      refine (((hq3 j).const_mul (c := fun _ ↦ edgeConst) (C := ‖edgeConst‖) fun _ ↦ le_rfl).mulC
        h1).congr_open hD fun k p hp ↦ ?_
      simp only [edgeLead, div_eq_mul_inv]
      push_cast
      rfl
    have hsnd : BddJets D' fun _ q ↦ q.2 := BddJets.linear (ContinuousLinearMap.snd ℝ P ℝ)
      (C := |t₁| + 1) fun k q hq ↦ (mem_ball_zero_iff.1 hq.2).le
    have hN₀b : BddJets D' N₀ := by
      have h1 := hA.comp ((hfst hid).prodMk (hsnd.add (BddJets.sum Finset.univ fun j : Fin n ↦
        hfst (hq2 j.succ)))) fun k q hq ↦ ⟨hq.1, mem_univ _⟩
      exact h1.mulC (BddJets.prodC Finset.univ fun j : Fin n ↦ hfst (hlead j.succ))
    have hNb : BddJets D' N := by
      refine (hN₀b.add (hin'.const_smul hinv)).congr_open hD' fun k q _ ↦ hNe k q
    -- the outer integral
    have ha : BddJets (fun k ↦ D k ×ˢ univ) fun k (q : P × (ℝ × E2)) ↦ F 0 k q * N k (q.1, q.2.1) := by
      refine BddJets.extend (D' := fun k ↦ D k ×ˢ (Metric.ball 0 (|t₁| + 1) ×ˢ univ)) ?_
        fun k q hq hq' ↦ ?_
      · refine ((hF 0).mono fun k ↦ prod_mono subset_rfl (subset_univ _)).mulC ?_
        simpa using hNb.comp_affine (D := fun k ↦ D k ×ˢ (Metric.ball (0 : ℝ) (|t₁| + 1) ×ˢ (univ : Set E2)))
          ((ContinuousLinearMap.fst ℝ P (ℝ × E2)).prod ((ContinuousLinearMap.fst ℝ ℝ E2).comp
            (ContinuousLinearMap.snd ℝ P (ℝ × E2)))) (fun _ ↦ 0)
          (fun k q hq ↦ by simpa using ⟨hq.1, by simpa using hq.2.1⟩)
      · have hcl : IsClosed (univ ×ˢ (Metric.closedBall 0 |t₁| ×ˢ univ) : Set (P × (ℝ × E2))) :=
          isClosed_univ.prod (Metric.isClosed_closedBall.prod isClosed_univ)
        have hq2 : q ∉ (univ ×ˢ (Metric.closedBall 0 |t₁| ×ˢ univ) : Set (P × (ℝ × E2))) := fun h1 ↦
          hq' ⟨hq.1, Metric.closedBall_subset_ball (by linarith) h1.2.1, mem_univ _⟩
        filter_upwards [((hD k).prod isOpen_univ).mem_nhds hq, hcl.isOpen_compl.mem_nhds hq2]
          with q' h1 h2
        by_contra h3
        obtain ⟨h4, -⟩ := hF0 0 k q'.1 h1.1 q'.2.1 q'.2.2 (left_ne_zero_of_mul h3)
        refine h2 ⟨mem_univ _, ?_, mem_univ _⟩
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (ht₀.le.trans h4.1)]
        exact h4.2.trans (le_abs_self _)
    have hout := bddJets_edgeInt hh hD hB hr (hd 0) hr₀ hd₀ hrI (hdI 0) ha ht₀ (t₁ := t₁) (M := M)
      fun k p hp t ξ h0 ↦ hF0 0 k p hp t ξ (left_ne_zero_of_mul h0)
    have hd2 : ∀ k, ∀ p ∈ D k, (p, d 0 k p / (2 * r k p)) ∈ D' k := fun k p hp ↦ by
      have h1 := hrI k p hp
      have h2 := hdI 0 k p hp
      have h3 : 0 < r k p := hr₀.trans_le h1.1
      have h4 : 0 < d 0 k p := hd₀.trans_le h2.1
      refine ⟨hp, mem_ball_zero_iff.2 ?_⟩
      rw [Real.norm_of_nonneg (by positivity)]
      have h5 : d 0 k p / (2 * r k p) ≤ d₁ / (2 * r₀) := by
        gcongr
        exacts [h4.le.trans h2.2, h2.2, h1.1]
      linarith [le_abs_self t₁]
    have h5 := (hlead 0).mulC (hin'.comp (hid.prodMk (hq2 0)) hd2)
    refine (hout.add h5).congr_open hD fun k p hp ↦ ?_
    have e1 : timeIter (fun j ↦ edgeW (h k) (r k p) (d j k p) fun t ξ ↦ F j k (p, (t, ξ)))
        (fun s ↦ A k (p, s)) =
        edgeInt (h k) (r k p) (d 0 k p) (fun t ξ ↦ F 0 k (p, (t, ξ)) * N k (p, t)) := by
      rw [edgeInt_mul, timeIter]
    have e2 : A k (p, ∑ j, d j k p / (2 * r k p)) *
        ∏ j, edgeLead (r k p) (d j k p) (fun t ξ ↦ F j k (p, (t, ξ))) =
        edgeLead (r k p) (d 0 k p) (fun t ξ ↦ F 0 k (p, (t, ξ))) * N₀ k (p, d 0 k p / (2 * r k p)) := by
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ, hN₀]; ring
    rw [e1, e2]
    have e3 : edgeConst / √(r k p * d 0 k p) * (F 0 k (p, (d 0 k p / (2 * r k p),
        EuclideanSpace.single 0 (r k p))) * N k (p, d 0 k p / (2 * r k p))) =
        edgeLead (r k p) (d 0 k p) (fun t ξ ↦ F 0 k (p, (t, ξ))) * (N₀ k (p, d 0 k p / (2 * r k p)) +
          h k • e₁ k (p, d 0 k p / (2 * r k p))) := by
      rw [← hNe, edgeLead]; ring
    simp only
    rw [e3, mul_add, mul_smul_comm, ← sub_sub, smul_sub _ _ (h k • _), inv_smul_smul₀ (hh k).1.ne',
      sub_add_cancel]

end HearSurface
