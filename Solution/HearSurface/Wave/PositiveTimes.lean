module

public import Solution.HearSurface.Wave.AmpDiff

/-!
# The contribution of the positive times

`WaveAtlas.exists_iteratedDeriv_ampDiff_le` and `WaveAtlas.unifChartBound_ampDiff` prove the two items
of **Lemma 39** for cutoffs with the properties of item 1 of Lemma 38.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The difference of the amplitudes vanishes near the points outside the support of `ω`. -/
theorem eventually_ampDiff_eq_zero (wt : WaveTest) {χT Ξ ν : ℝ → ℝ} (hχ : Continuous χT)
    (hΞ : IsInternalCutoff Ξ) (hν : Continuous ν) (hνc : HasCompactSupport ν) {k : ℕ}
    (ζ : (Fin k → S) → ℝ) (β : Metric S) {h : ℝ} (hh : 0 < h) {r : ℝ} (hr : r ∉ waveR) :
    ∀ᶠ r' in 𝓝 r, ∀ x, ampA wt χT Ξ ν ζ β h r' x - ampA0 wt χT ζ β r' x = 0 := by
  have h1 : r ∉ tsupport wt.weight := fun h ↦ hr (wt.tsupport_subset h)
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h1] with r' hr' x
  have h2 : wt.weight r' = 0 := image_eq_zero_of_notMem_tsupport hr'
  have h3 : deriv wt.weight r' = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hr' (tsupport_deriv_subset h)
  rw [ampA_eq wt hχ hΞ hν hνc ζ β hh, ampA0_eq]
  simp [h2, h3]

theorem ampDiff_eq_zero_of_notMem (wt : WaveTest) (χT Ξ ν : ℝ → ℝ) {k : ℕ}
    {ζ : (Fin k → S) → ℝ} (β : Metric S) (h r : ℝ) {x : Fin k → S} (hx : ζ x = 0) :
    ampA wt χT Ξ ν ζ β h r x - ampA0 wt χT ζ β r x = 0 := by
  simp [ampA, ampA0, locKernel, hx]

variable {β₀ : Metric S} (A : WaveAtlas β₀) {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ)
  (hψ1 : ∀ d ∈ Icc 0 (A.r₀ / 2), ψ d = 1) {t₀ : ℝ}
  (hexp : A.HasExpansion ψ 36 t₀) (wt : WaveTest) (hT : 2 * wt.T < min t₀ 1) {χT Ξ ν : ℝ → ℝ}
  (hχ : IsTimeCutoff wt.T χT) (hΞ : IsInternalCutoff Ξ) (hν : ContDiff ℝ ∞ ν)
  (hνI : ∀ s, ν s ∈ Icc (0 : ℝ) 1) (hνc : HasCompactSupport ν) (hνs : tsupport ν ⊆ Ioi 0)
  {ι : Type} {β : ι → Metric S} (hβ : ∀ i, β i ∈ A.𝒰) {h : ι → ℝ}
  {n : ℕ} {ζ : (Fin n → S) → ℝ} (hζI : ∀ x, ζ x ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
  (hmar : ∀ i, ∀ x ∈ tsupport ζ, ∀ j,
    δ ≤ edgeLen (β i) x j ∧ edgeLen (β i) x j + δ ≤ A.r₀ / 2)
  (hν1 : ∀ i, ∀ x ∈ tsupport ζ, ∀ j, ∀ r ∈ closure waveR,
    ∀ᶠ s in 𝓝 (edgeLen (β i) x j / (2 * r)), ν s = 1)
include hψ hψ1 hexp hT hχ hΞ hν hνI hνc hνs hβ hδ hmar hν1

include hζI in
/-- **Item 1 of Lemma 39.** -/
theorem WaveAtlas.exists_iteratedDeriv_ampDiff_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5)
    (hb : IsBackground σ β h) (m : ℕ) : ∃ C : ℝ, ∀ i r (x : Fin n → S),
      ‖iteratedDeriv m (fun r ↦ ampA wt χT Ξ ν ζ (β i) (h i) r x - ampA0 wt χT ζ (β i) r x) r‖ ≤
        C * h i ^ (1 - 2 * σ) := by
  classical
  obtain ⟨X⟩ := exists_chartPieces (X := S)
  have hwR : ∀ r ∈ waveR, ‖r‖ ≤ 1 := fun r hr ↦ by
    have := mem_Icc_of_mem_waveR hr
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  have key : ∀ q : Fin n → X.ι, ∃ C : ℝ, ∀ i, ∀ r ∈ waveR, ∀ x ∈ tsupport ζ,
      (∀ j, x j ∈ (extChartAt (𝓡 2) (X.pt (q j))).source ∧
        extChartAt (𝓡 2) (X.pt (q j)) (x j) ∈ X.K (q j)) →
      ‖iteratedDeriv m (fun r ↦ ampA wt χT Ξ ν ζ (β i) (h i) r x - ampA0 wt χT ζ (β i) r x) r‖ ≤
        C * h i ^ (1 - 2 * σ) := by
    intro q
    set κ : Type := {p : ι × (Fin n → S) // p.2 ∈ tsupport ζ ∧
      ∀ j, p.2 j ∈ (extChartAt (𝓡 2) (X.pt (q j))).source ∧
        extChartAt (𝓡 2) (X.pt (q j)) (p.2 j) ∈ X.K (q j)}
    have h1 := A.bddJets_ampDiff (κ := κ) (P := ℝ) (D := fun _ ↦ waveR) hψ hψ1 hexp wt hT hχ hΞ hν hνI
      hνc hνs (g := fun k ↦ β k.1.1) (fun k ↦ hβ _) hσ (h := fun k ↦ h k.1.1)
      (hb.comp fun k : κ ↦ k.1.1) hδ (fun _ ↦ isOpen_Ioo) (B := 1) (fun _ ↦ hwR) (ζ := ζ)
      (r := fun _ r ↦ r) (BddJets.linear (ContinuousLinearMap.id ℝ ℝ) (C := 1) fun _ ↦ hwR)
      (fun _ _ hr ↦ hr) (c := fun j ↦ X.pt (q j)) (K := fun j ↦ X.K (q j)) (fun j ↦ X.isCompact_K _)
      (fun j ↦ X.K_subset _) (u := fun j k _ ↦ extChartAt (𝓡 2) (X.pt (q j)) (k.1.2 j))
      (fun j ↦ by
        obtain ⟨C, hC⟩ := (X.isCompact_K (q j)).isBounded.exists_norm_le
        exact BddJets.const (C := C) fun k ↦ hC _ (k.2.2 j).2) (Or.inr fun _ _ _ _ ↦ rfl)
      (fun j k _ _ ↦ (k.2.2 j).2) (x := fun k _ ↦ k.1.2)
      (fun k _ j ↦ (PartialEquiv.left_inv _ (k.2.2 j).1).symm)
      (fun j k _ _ ↦ ⟨(hmar _ _ k.2.1 j).1, by linarith [(hmar k.1.1 _ k.2.1 j).2]⟩)
      (BddJets.const (C := 1) fun k ↦ by
        rw [Real.norm_of_nonneg (hζI _).1]; exact (hζI _).2)
      (fun k r hr hx j ↦ (hν1 _ _ hx j r (subset_closure hr)).self_of_nhds)
    obtain ⟨C, hC⟩ := (bddJets_iff.1 h1).2 m
    refine ⟨C, fun i r hr x hx hxq ↦ ?_⟩
    set k : κ := ⟨(i, x), hx, hxq⟩
    have hs := h1.contDiffAt k hr
    have hw : 0 < h i ^ (1 - 2 * σ) := Real.rpow_pos_of_pos (hb.1 i).1 _
    have h2 : (fun r ↦ ampA wt χT Ξ ν ζ (β i) (h i) r x - ampA0 wt χT ζ (β i) r x) =
        fun r ↦ h i ^ (1 - 2 * σ) • ((h i ^ (1 - 2 * σ))⁻¹ •
          (ampA wt χT Ξ ν ζ (β i) (h i) r x - ampA0 wt χT ζ (β i) r x)) := by
      funext r; rw [smul_inv_smul₀ hw.ne']
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h2,
      iteratedFDeriv_const_smul_apply' (hs.of_le (by exact_mod_cast le_top)), norm_smul,
      Real.norm_of_nonneg hw.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC k r hr) hw.le
  choose C hC using key
  refine ⟨∑ q, |C q|, fun i r x ↦ ?_⟩
  have hw : 0 < h i ^ (1 - 2 * σ) := Real.rpow_pos_of_pos (hb.1 i).1 _
  have hS : 0 ≤ ∑ q, |C q| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hr : r ∈ waveR
  swap
  · have h1 : (fun r ↦ ampA wt χT Ξ ν ζ (β i) (h i) r x - ampA0 wt χT ζ (β i) r x) =ᶠ[𝓝 r] fun _ ↦ 0 :=
      (eventually_ampDiff_eq_zero wt hχ.smooth.continuous hΞ hν.continuous hνc ζ (β i) (hb.1 i).1
        hr).mono fun r' h ↦ h x
    rw [(h1.iteratedDeriv m).eq_of_nhds]
    simp only [iteratedDeriv_const, ite_self, norm_zero]
    positivity
  by_cases hx : x ∈ tsupport ζ
  swap
  · have h1 : (fun r ↦ ampA wt χT Ξ ν ζ (β i) (h i) r x - ampA0 wt χT ζ (β i) r x) = fun _ ↦ 0 := by
      funext r
      exact ampDiff_eq_zero_of_notMem wt _ _ _ _ _ _ (image_eq_zero_of_notMem_tsupport hx)
    rw [h1]
    simp only [iteratedDeriv_const, ite_self, norm_zero]
    positivity
  choose q hq using fun j ↦ X.covers (x j)
  refine (hC q i r hr x hx fun j ↦ ⟨(hq j).1, interior_subset (hq j).2⟩).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hw.le
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun q ↦ |C q|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ q))

omit hν1 hmar in
/-- **Item 2 of Lemma 39.** -/
theorem WaveAtlas.unifChartBound_ampDiff {ζ : (Fin 3 → S) → ℝ} (hζs : ContMDiff (powModel 3) 𝓘(ℝ) ∞ ζ)
    (hmar : ∀ i, ∀ x ∈ tsupport ζ, ∀ j,
      δ ≤ edgeLen (β i) x j ∧ edgeLen (β i) x j + δ ≤ A.r₀ / 2)
    (hν1 : ∀ i, ∀ x ∈ tsupport ζ, ∀ j, ∀ r ∈ closure waveR,
      ∀ᶠ s in 𝓝 (edgeLen (β i) x j / (2 * r)), ν s = 1) (hb : IsBackground 0 β h) :
    UnifChartBound (fun i (q : ℝ × (Fin 3 → S)) ↦
      (ampA wt χT Ξ ν ζ (β i) (h i) q.1 q.2 - ampA0 wt χT ζ (β i) q.1 q.2) / h i) fun _ ↦ True := by
  intro m p K hK hKt
  -- the vertices in the charts
  set X : ℝ × (Fin 3 → E2) → Fin 3 → S := fun z j ↦ (extChartAt (𝓡 2) (p.2 j)).symm (z.2 j) with hX
  have hsymm : ∀ z, (extChartAt ampModel p).symm z = (z.1, X z) := fun z ↦ by
    simp only [extChartAt_prod, extChartAt_pi, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
      PartialEquiv.pi_symm]
    rfl
  have htar : ∀ z, z ∈ (extChartAt ampModel p).target ↔ ∀ j, z.2 j ∈ (extChartAt (𝓡 2) (p.2 j)).target :=
    fun z ↦ by
      simp only [extChartAt_prod, extChartAt_pi, PartialEquiv.prod_target, PartialEquiv.pi_target,
        mem_prod, mem_univ_pi]
      simp
  have hpr : ∀ j, Continuous fun z : ℝ × (Fin 3 → E2) ↦ z.2 j := fun j ↦
    (continuous_apply j).comp continuous_snd
  have hKj : ∀ j, ∃ K' : Set E2, IsCompact K' ∧ (fun z : ℝ × (Fin 3 → E2) ↦ z.2 j) '' K ⊆ interior K' ∧
      K' ⊆ (extChartAt (𝓡 2) (p.2 j)).target := fun j ↦
    exists_compact_between (hK.image (hpr j)) (isOpen_extChartAt_target _) (by
      rintro _ ⟨z, hz, rfl⟩
      exact (htar z).1 (hKt hz) j)
  choose K' hK' hKK' hK't using hKj
  set O : Set (ℝ × (Fin 3 → E2)) := {z | ∀ j, z.2 j ∈ interior (K' j)}
  have hO : IsOpen O := by
    have : O = ⋂ j, (fun z : ℝ × (Fin 3 → E2) ↦ z.2 j) ⁻¹' interior (K' j) := by ext; simp [O]
    rw [this]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_interior.preimage (hpr j)
  have hKO : K ⊆ O := fun z hz j ↦ hKK' j ⟨z, hz, rfl⟩
  have hXc : ContinuousOn X O := continuousOn_pi.2 fun j ↦
    (continuousOn_extChartAt_symm (p.2 j)).comp (hpr j).continuousOn
      fun z hz ↦ hK't j (interior_subset (hz j))
  have hedge : ∀ i j, ContinuousOn (fun z ↦ edgeLen (β i) (X z) j) O := fun i j ↦
    (continuous_gdist (β i)).comp_continuousOn
      (((continuous_apply j).comp_continuousOn hXc).prodMk
        ((continuous_apply (prevIdx j)).comp_continuousOn hXc))
  set D : ι → Set (ℝ × (Fin 3 → E2)) := fun i ↦
    ((O ∩ (fun z ↦ fun j ↦ edgeLen (β i) (X z) j) ⁻¹' (Set.pi univ fun _ ↦ Ioo (δ / 2) (A.r₀ / 2))) ∩
      Prod.fst ⁻¹' waveR) with hDdef
  have hD : ∀ i, IsOpen (D i) := fun i ↦
    ((continuousOn_pi.2 (hedge i)).isOpen_inter_preimage hO
      (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)).inter (isOpen_Ioo.preimage continuous_fst)
  set KK : Set (ℝ × (Fin 3 → E2)) := Icc 0.5 0.6 ×ˢ Set.pi univ K'
  have hKKc : IsCompact KK := isCompact_Icc.prod (isCompact_univ_pi hK')
  have hDK : ∀ i, D i ⊆ KK := fun i z hz ↦
    ⟨mem_Icc_of_mem_waveR hz.2, fun j _ ↦ interior_subset (hz.1.1 j)⟩
  obtain ⟨B, hB⟩ := hKKc.isBounded.exists_norm_le
  have hlin : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : (ℝ × (Fin 3 → E2)) →L[ℝ] W),
      BddJets D fun _ z ↦ L z := fun L ↦ BddJets.linear L (C := ‖L‖ * B) fun i z hz ↦
        (L.le_opNorm z).trans (mul_le_mul_of_nonneg_left (hB z (hDK i hz)) (norm_nonneg _))
  have hζc : ContDiffOn ℝ ∞ (fun z ↦ ζ (X z)) (extChartAt ampModel p).target := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiff ampModel 𝓘(ℝ) ∞ fun q : ℝ × (Fin 3 → S) ↦ ζ q.2 := hζs.comp contMDiff_snd
    refine (h1.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).congr fun z _ ↦ ?_
    simp only [Function.comp_apply, hsymm]
  have h1 := A.bddJets_ampDiff (κ := ι) (D := D) hψ hψ1 hexp wt hT hχ hΞ hν hνI
    hνc hνs hβ (Or.inl rfl) hb (half_pos hδ) hD (fun i z hz ↦ hB z (hDK i hz)) (ζ := ζ)
    (r := fun _ z ↦ z.1) (hlin (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → E2)))
    (fun _ _ hz ↦ hz.2) (c := p.2) (K := K') hK' hK't (u := fun j _ z ↦ z.2 j)
    (fun j ↦ hlin ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ E2) j).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → E2)))) (Or.inl rfl)
    (fun j i z hz ↦ interior_subset (hz.1.1 j)) (x := fun _ z ↦ X z)
    (fun _ _ _ ↦ rfl) (fun j i z hz ↦ Ioo_subset_Icc_self (hz.1.2 j (mem_univ j)))
    (BddJets.fixed_comp (isOpen_extChartAt_target p) hζc hKKc
      (fun z hz ↦ (htar z).2 fun j ↦ hK't j (hz.2 j (mem_univ j)))
        (hlin (ContinuousLinearMap.id ℝ (ℝ × (Fin 3 → E2)))) hDK)
    (fun i z hz hx j ↦ (hν1 i _ hx j z.1 (subset_closure hz.2)).self_of_nhds)
  have h2 := h1.extend (D := fun _ ↦ K) fun i z hz hz' ↦ ?_
  · obtain ⟨C, hC⟩ := (bddJets_iff.1 h2).2 m
    refine ⟨C, fun i _ z hz ↦ (le_of_eq ?_).trans (hC i z hz)⟩
    congr 2
    funext z
    simp only [Function.comp_apply, hsymm]
    rw [mul_zero, sub_zero, Real.rpow_one, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  · have hzO := hKO hz
    by_cases hr : z.1 ∈ waveR
    · have hx : X z ∉ tsupport ζ := fun hx ↦ hz' ⟨⟨hzO, fun j _ ↦ by
        have := hmar i _ hx j
        exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩, hr⟩
      have h3 : ∀ᶠ z' in 𝓝 z, X z' ∉ tsupport ζ :=
        (hXc.continuousAt (hO.mem_nhds hzO)).eventually
          ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hx)
      filter_upwards [h3] with z' hz3
      rw [ampDiff_eq_zero_of_notMem wt _ _ _ _ _ _ (image_eq_zero_of_notMem_tsupport hz3), smul_zero]
    · have h3 := (eventually_ampDiff_eq_zero wt hχ.smooth.continuous hΞ hν.continuous hνc ζ (β i)
        (hb.1 i).1 hr)
      filter_upwards [continuous_fst.continuousAt.eventually h3] with z' hz3
      rw [hz3, smul_zero]

end HearSurface
