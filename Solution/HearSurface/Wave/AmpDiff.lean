module

public import Solution.HearSurface.Wave.PathAmplitude
public import Solution.HearSurface.Wave.KernelContinuity

/-!
# The amplitude and the leading amplitude

* `ampA_eq`: the amplitude `A_{k,h}` is a multiple of the iterated integral `pathIter`.
* `ampA0_eq`: the leading amplitude is a multiple of the leading term of `pathIter`.
* `WaveAtlas.bddJets_ampDiff`: the difference of the amplitudes in charts.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The iterated integral depends only on the times below the end of the support of `A`. -/
theorem timeIter_congr {k : ℕ} {M : ℝ} : ∀ {W W' : Fin k → ℝ → ℂ} {A : ℝ → ℂ},
    (∀ j, ∀ t, 0 < t → t < M → W j t = W' j t) → (∀ s, M ≤ s → A s = 0) →
    timeIter W A = timeIter W' A := by
  induction k with
  | zero => intro W W' A _ _; rfl
  | succ k ih =>
    intro W W' A hW hA
    simp only [timeIter]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rcases lt_or_ge t M with htM | htM
    · rw [hW 0 t ht htM, ih (fun j s hs hsM ↦ hW j.succ s hs hsM) fun s hs ↦ hA _ (by linarith)]
    · rw [timeIter_eq_zero fun s hs ↦ hA _ (by linarith), timeIter_eq_zero fun s hs ↦ hA _ (by linarith)]
      simp

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The constant `2(-1)^k(-i)^{k-1}/k` of the density (38). -/
def densConst (k : ℕ) : ℂ :=
  2 * (-1) ^ k * (-Complex.I) ^ (k - 1) / k

/-- **The amplitude as an iterated integral.** -/
theorem ampA_eq (wt : WaveTest) {χT Ξ ν : ℝ → ℝ} (hχ : Continuous χT) (hΞ : IsInternalCutoff Ξ)
    (hν : Continuous ν) (hνc : HasCompactSupport ν) {k : ℕ} (ζ : (Fin k → S) → ℝ) (β : Metric S)
    {h : ℝ} (hh : 0 < h) (r : ℝ) (x : Fin k → S) :
    ampA wt χT Ξ ν ζ β h r x = densConst k * ζ x * (r : ℂ) ^ (2 * k) *
      (-Complex.I * wt.T * wt.weight r + h * deriv wt.weight r) *
        pathIter β h Ξ ν r x fun s ↦ (χT (2 * r * s) : ℂ) := by
  have hKc : ∀ j, Continuous fun t ↦ propKernel β h Ξ t (x j) (x (prevIdx j)) := fun j ↦
    (continuous_kerP_propFn β hh hΞ.eq_zero).comp (g := fun q : ℝ × S × S ↦
      kerP β h (propFn (fun μ ↦ (Ξ μ : ℂ)) h q.1) q.2.1 q.2.2) (f := fun t ↦ (t, x j, x (prevIdx j)))
      (continuous_id.prodMk continuous_const)
  have hWc : ∀ j, Continuous (edgeWK h r (edgeLen β x j) ν fun t ↦
      propKernel β h Ξ t (x j) (x (prevIdx j))) := fun j ↦ by
    have := hKc j
    unfold edgeWK
    fun_prop
  have hWs : ∀ j, HasCompactSupport (edgeWK h r (edgeLen β x j) ν fun t ↦
      propKernel β h Ξ t (x j) (x (prevIdx j))) := fun j ↦
    hνc.mono' fun t ht ↦ by
      refine subset_tsupport _ fun h0 ↦ ht ?_
      simp [edgeWK, h0]
  have hA : Continuous fun s ↦ (χT (2 * r * s) : ℂ) := by fun_prop
  rw [pathIter, ← timeIter_eq_integral hWc hWs hA, ampA, locKernel]
  have ho : (Set.pi univ fun _ : Fin k ↦ Ioi (0 : ℝ)) =ᵐ[volume] orthant k := by
    rw [orthant, volume_pi]
    exact Measure.ae_eq_set_pi fun _ _ ↦ Ioi_ae_eq_Ici
  rw [setIntegral_congr_set ho, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext t
  have hp : ∏ j, edgeWK h r (edgeLen β x j) ν (fun t ↦ propKernel β h Ξ t (x j) (x (prevIdx j))) (t j) =
      (((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ k *
        Complex.exp (((((∑ j, t j) * r ^ 2 - r * pathLen β x) / h : ℝ) : ℂ) * Complex.I)) *
          ∏ j, (ν (t j) * propKernel β h Ξ (t j) (x j) (x (prevIdx j))) := by
    simp only [edgeWK]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Complex.exp_sum, mul_assoc]
    congr 3
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, pathLen]
  rw [hp, waveDensity, densConst]
  have hpow : ((h ^ ((3 : ℝ) * (k - 1) / 2) : ℝ) : ℂ) * ((h ^ ((3 / 2 : ℝ) - k) : ℝ) : ℂ) =
      ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ k := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hh, ← Complex.ofReal_pow, ← Real.rpow_mul_natCast hh.le]
    congr 2
    ring
  have hexp : Complex.exp (-(Complex.I * r * (pathLen β x - wt.T) / h)) *
      Complex.exp (Complex.I * (((∑ j, t j : ℝ) : ℂ) * r ^ 2 - r * wt.T) / h) =
        Complex.exp (((((∑ j, t j) * r ^ 2 - r * pathLen β x) / h : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hpow, ← hexp]
  ring

/-- **The leading amplitude.** -/
theorem ampA0_eq (wt : WaveTest) (χT : ℝ → ℝ) {k : ℕ} (ζ : (Fin k → S) → ℝ) (β : Metric S) (r : ℝ)
    (x : Fin k → S) :
    ampA0 wt χT ζ β r x = densConst k * ζ x * (r : ℂ) ^ (2 * k) *
      (-Complex.I * wt.T * wt.weight r) * (χT (pathLen β x) *
        ∏ j, edgeConst * transportX β 0 (x j) (x (prevIdx j)) / Real.sqrt (r * edgeLen β x j)) := by
  rw [ampA0, densConst]
  ring

/-- The leading factor of an edge at a point where the cutoffs equal one. -/
theorem pathLead_eq {β : Metric S} (h : ℝ) {Ξ ν ψ : ℝ → ℝ} {n : ℕ} {r : ℝ} {x : Fin n → S} {j : Fin n}
    (hν : ν (edgeLen β x j / (2 * r)) = 1) (hΞ : Ξ (r ^ 2) = 1) (hψ : ψ (edgeLen β x j) = 1) :
    pathLead β h Ξ ν ψ r x j =
      edgeConst * transportX β 0 (x j) (x (prevIdx j)) / Real.sqrt (r * edgeLen β x j) := by
  have h1 : ‖(EuclideanSpace.single 0 r : E2)‖ ^ 2 = r ^ 2 := by simp
  have h2 : ψ (gdist β (x j) (x (prevIdx j))) = 1 := hψ
  simp only [pathLead, edgeLead, edgeF, hν, propSymbol, propSpatial, h1, h2, zero_add,
    Finset.range_one, Finset.sum_singleton]
  simp [hΞ]
  ring

section Difference

variable {β₀ : Metric S} (A : WaveAtlas β₀) {κ P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {D : κ → Set P}

theorem mem_Icc_of_mem_waveR {r : ℝ} (hr : r ∈ waveR) : r ∈ Icc (0.5 : ℝ) 0.6 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h1 : (1 : ℝ) / √3 < 0.578 := by
    rw [div_lt_iff₀ h3]
    have : (1.7318 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have h2 : (0.576 : ℝ) < 1 / √3 := by
    rw [lt_div_iff₀ h3]
    have : √3 < (1.7321 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  simp only [waveR, mem_Ioo] at hr
  constructor <;> linarith [hr.1, hr.2]

/-- **The leading term** of the iterated integral has bounded derivatives. -/
theorem WaveAtlas.bddJets_lead {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) {R : ℝ}
    {g : κ → Metric S} (hg : ∀ k, g k ∈ A.𝒰) {σ : ℝ}
    (hσ : σ = 0 ∨ σ = 2 / 5) {h : κ → ℝ} (hb : IsBackground σ g h) {Ξ : ℝ → ℝ}
    (hΞ : IsTestFnBelow R fun μ ↦ (Ξ μ : ℂ)) {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν)
    {r₀ r₁ d₀ d₁ t₁ t₂ : ℝ} (hr₀ : 0 < r₀) (hd₀ : 0 < d₀) (hd₁ : d₁ < A.r₀) (ht₁ : 0 < t₁)
    (hν0 : ∀ t, ν t ≠ 0 → t ∈ Icc t₁ t₂) (hD : ∀ k, IsOpen (D k)) {B : ℝ}
    (hB : ∀ k, ∀ p ∈ D k, ‖p‖ ≤ B) {n : ℕ} {r : κ → P → ℝ} (hr : BddJets D r)
    (hrI : ∀ k, ∀ p ∈ D k, r k p ∈ Icc r₀ r₁) {c : Fin n → S} {K : Fin n → Set E2}
    (hK : ∀ j, IsCompact (K j)) (hKt : ∀ j, K j ⊆ (extChartAt (𝓡 2) (c j)).target)
    {u : Fin n → κ → P → E2} (hu : ∀ j, BddJets D (u j)) (hc : σ = 0 ∨ ∀ j k p p', u j k p = u j k p')
    (huK : ∀ j k, MapsTo (u j k) (D k) (K j)) {x : κ → P → Fin n → S}
    (hx : ∀ k p j, x k p j = (extChartAt (𝓡 2) (c j)).symm (u j k p))
    (hd : ∀ j k, ∀ p ∈ D k, edgeLen (g k) (x k p) j ∈ Icc d₀ d₁)
    {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) :
    BddJets D fun k p ↦ a (pathLen (g k) (x k p)) *
        ∏ j, pathLead (g k) (h k) Ξ ν ψ (r k p) (x k p) j := by
  set z : Fin n → κ → P → E2 × E2 := fun j k p ↦ (u j k p, u (prevIdx j) k p)
  have hz : ∀ j, BddJets D (z j) := fun j ↦ (hu j).prodMk (hu (prevIdx j))
  have hcz : ∀ j, σ = 0 ∨ ∀ k p p', z j k p = z j k p' := fun j ↦ hc.imp id fun h k p p' ↦
    Prod.ext (h _ _ _ _) (h _ _ _ _)
  set KK : Fin n → Set (E2 × E2) := fun j ↦ K j ×ˢ K (prevIdx j)
  have hKK : ∀ j, IsCompact (KK j) := fun j ↦ (hK _).prod (hK _)
  have hKKt : ∀ j, KK j ⊆ (extChartAt (𝓡 2) (c j)).target ×ˢ (extChartAt (𝓡 2) (c (prevIdx j))).target :=
    fun j ↦ prod_mono (hKt _) (hKt _)
  have hzK : ∀ j k, MapsTo (z j k) (D k) (KK j) := fun j k p hp ↦ ⟨huK _ k hp, huK _ k hp⟩
  have hlen : ∀ j k p, edgeLen (g k) (x k p) j =
      inCharts₂ (c j) (c (prevIdx j)) (gdist (g k)) (z j k p) := fun j k p ↦ by
    rw [edgeLen, hx, hx]; rfl
  have hdj : ∀ j, BddJets D fun k p ↦ edgeLen (g k) (x k p) j := fun j ↦ by
    simp only [hlen]
    exact bddJets_edgeLen A hg hσ hb (hKK j) (hKKt j) (hz j) (hcz j) (hzK j) hd₀ hd₁
      fun k p hp ↦ by rw [← hlen]; exact hd j k p hp
  have hlead : ∀ j, BddJets D fun k p ↦ pathLead (g k) (h k) Ξ ν ψ (r k p) (x k p) j := fun j ↦ by
    have h0 := bddJets_edgeF_zero hb.1 hΞ hν ht₁ hν0
      (s := fun l k p ↦ inCharts₂ (c j) (c (prevIdx j)) (propSpatial (g k) ψ l) (z j k p))
      (bddJets_spatial_zero A hg hσ hb (hKK j) (hKKt j) (hz j) (hcz j) (hzK j) hψ) hD hB
    refine (bddJets_edgeLead hD hB hr (hdj j) hr₀ hd₀ hrI (hd j) h0).congr fun k p _ ↦
      Eventually.of_forall fun p ↦ ?_
    simp only [pathLead, hx]
    rfl
  have hL : BddJets D fun k p ↦ pathLen (g k) (x k p) := BddJets.sum Finset.univ hdj
  obtain ⟨C, hC⟩ := hL.exists_bound
  exact (BddJets.fixed_comp (K := Icc (-C) C) isOpen_univ ha.contDiffOn isCompact_Icc (subset_univ _) hL
    fun k p hp ↦ abs_le.1 (hC k p hp)).mulC (BddJets.prodC Finset.univ hlead)

/-- **The difference of the amplitudes in charts.** -/
theorem WaveAtlas.bddJets_ampDiff {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ)
    (hψ1 : ∀ d ∈ Icc 0 (A.r₀ / 2), ψ d = 1) {t₀ : ℝ}
    (hexp : A.HasExpansion ψ 36 t₀) (wt : WaveTest) (hT : 2 * wt.T < min t₀ 1) {χT Ξ ν : ℝ → ℝ}
    (hχ : IsTimeCutoff wt.T χT) (hΞ : IsInternalCutoff Ξ) (hν : ContDiff ℝ ∞ ν)
    (hνI : ∀ s, ν s ∈ Icc (0 : ℝ) 1) (hνc : HasCompactSupport ν) (hνs : tsupport ν ⊆ Ioi 0)
    {g : κ → Metric S} (hg : ∀ k, g k ∈ A.𝒰) {σ : ℝ}
    (hσ : σ = 0 ∨ σ = 2 / 5) {h : κ → ℝ} (hb : IsBackground σ g h)
    {δ : ℝ} (hδ : 0 < δ) (hD : ∀ k, IsOpen (D k)) {B : ℝ}
    (hB : ∀ k, ∀ p ∈ D k, ‖p‖ ≤ B) {n : ℕ} {ζ : (Fin n → S) → ℝ} {r : κ → P → ℝ} (hr : BddJets D r)
    (hrI : ∀ k, ∀ p ∈ D k, r k p ∈ waveR) {c : Fin n → S} {K : Fin n → Set E2}
    (hK : ∀ j, IsCompact (K j)) (hKt : ∀ j, K j ⊆ (extChartAt (𝓡 2) (c j)).target)
    {u : Fin n → κ → P → E2} (hu : ∀ j, BddJets D (u j)) (hc : σ = 0 ∨ ∀ j k p p', u j k p = u j k p')
    (huK : ∀ j k, MapsTo (u j k) (D k) (K j)) {x : κ → P → Fin n → S}
    (hx : ∀ k p j, x k p j = (extChartAt (𝓡 2) (c j)).symm (u j k p))
    (hd : ∀ j k, ∀ p ∈ D k, edgeLen (g k) (x k p) j ∈ Icc δ (A.r₀ / 2))
    (hζ : BddJets D fun k p ↦ ζ (x k p))
    (hν1 : ∀ k, ∀ p ∈ D k, x k p ∈ tsupport ζ → ∀ j, ν (edgeLen (g k) (x k p) j / (2 * r k p)) = 1) :
    BddJets D fun k p ↦ (h k ^ (1 - 2 * σ))⁻¹ •
      (ampA wt χT Ξ ν ζ (g k) (h k) (r k p) (x k p) - ampA0 wt χT ζ (g k) (r k p) (x k p)) := by
  have hA := A.pos
  have hT0 := wt.T_pos
  set τ := min t₀ 1 with hτ
  have hτ1 : τ ≤ 1 := min_le_right _ _
  -- the cutoff of the large times
  set ν' : ℝ → ℝ := fun t ↦ ν t * Real.smoothTransition ((τ - t) / (τ - 2 * wt.T)) with hν'
  have hτT : 0 < τ - 2 * wt.T := by linarith
  have hν's : ContDiff ℝ ∞ ν' := hν.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _))
  have hν'eq : ∀ t, t ≤ 2 * wt.T → ν' t = ν t := fun t ht ↦ by
    simp only [hν']
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hτT).2 (by linarith)), mul_one]
  have hν'0 : ∀ t, τ < t → ν' t = 0 := fun t ht ↦ by
    simp only [hν']
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hτT.le),
      mul_zero]
  have hν'b : ∀ t, |ν' t| ≤ 1 := fun t ↦ by
    simp only [hν']
    rw [abs_mul, abs_of_nonneg (hνI t).1, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    have h1 := mul_le_mul (hνI t).2 (Real.smoothTransition.le_one ((τ - t) / (τ - 2 * wt.T)))
      (Real.smoothTransition.nonneg _) zero_le_one
    rwa [one_mul] at h1
  obtain ⟨t₁, ht₁, ht₁'⟩ : ∃ t₁ > (0 : ℝ), ∀ t, ν t ≠ 0 → t₁ ≤ t := by
    rcases (tsupport ν).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun t ht ↦ (he.subset (subset_tsupport _ ht)).elim⟩
    · obtain ⟨m, hm, hmin⟩ := hνc.isCompact.exists_isLeast hne
      exact ⟨m, hνs hm, fun t ht ↦ hmin (subset_tsupport _ ht)⟩
  set t₂ := max τ (A.r₀ / 2 / (2 * 0.5))
  have hν'I : ∀ t, ν' t ≠ 0 → t ∈ Icc t₁ t₂ := fun t ht ↦ by
    refine ⟨ht₁' t fun h0 ↦ ht (by simp [hν', h0]), le_max_of_le_left ?_⟩
    by_contra h1
    exact ht (hν'0 t (not_le.1 h1))
  have hΞ' : IsTestFnBelow 36 fun μ ↦ (Ξ μ : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp hΞ.smooth, fun μ hμ ↦ by simp [hΞ.eq_zero μ hμ]⟩
  have hrI' : ∀ k, ∀ p ∈ D k, r k p ∈ Icc (0.5 : ℝ) 0.6 := fun k p hp ↦ mem_Icc_of_mem_waveR (hrI k p hp)
  have hχ0 : ∀ s, χT s ≠ 0 → s ∈ Ioo (wt.T / 2) (2 * wt.T) := fun s hs ↦
    hχ.tsupport_subset (subset_tsupport _ hs)
  -- the function of the sum of the times
  set a : κ → P × ℝ → ℂ := fun k q ↦ (χT (2 * r k q.1 * q.2) : ℂ) with ha
  have ha0' : ∀ k, ∀ p ∈ D k, ∀ s, 2 * wt.T ≤ s → a k (p, s) = 0 := fun k p hp s hs ↦ by
    by_contra h0
    have h1 := hχ0 (2 * r k p * s) fun h1 ↦ h0 (by simp [ha, h1])
    have h2 := (hrI' k p hp).1
    nlinarith [h1.2]
  have haneg : ∀ k, ∀ p ∈ D k, ∀ s ≤ 0, a k (p, s) = 0 := fun k p hp s hs ↦ by
    by_contra h0
    have h1 := hχ0 (2 * r k p * s) fun h1 ↦ h0 (by simp [ha, h1])
    have h2 := (hrI' k p hp).1
    nlinarith [h1.1]
  have hab : BddJets (fun k ↦ D k ×ˢ univ) a := by
    refine BddJets.extend (D' := fun k ↦ D k ×ˢ Ioo (-1) 2) ?_ fun k q hq hq' ↦ ?_
    · have h1 : BddJets (fun k ↦ D k ×ˢ Ioo (-1) 2) fun k (q : P × ℝ) ↦ r k q.1 := by
        simpa using hr.comp_affine (ContinuousLinearMap.fst ℝ P ℝ) (fun _ ↦ 0)
          (D := fun k ↦ D k ×ˢ Ioo (-1) 2) fun k q hq ↦ by simpa using hq.1
      have h2 : BddJets (fun k ↦ D k ×ˢ Ioo (-1) 2) fun _ (q : P × ℝ) ↦ q.2 :=
        BddJets.linear (ContinuousLinearMap.snd ℝ P ℝ) (C := 2) fun k q hq ↦ by
          rw [ContinuousLinearMap.coe_snd', Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hq.2.1, hq.2.2]
      have h3 := h1.mulR h2
      have hχs : ContDiff ℝ ∞ fun s ↦ (χT (2 * s) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (hχ.smooth.comp (contDiff_const.mul contDiff_id))
      obtain ⟨C, hC⟩ := h3.exists_bound
      refine (BddJets.fixed_comp (K := Icc (-C) C) isOpen_univ hχs.contDiffOn isCompact_Icc
        (subset_univ _) h3 fun k p hp ↦ abs_le.1 (hC k p hp)).congr fun k q _ ↦
          Eventually.of_forall fun q ↦ ?_
      simp only [ha, mul_assoc]
    · have h1 : q.2 ≤ -1 ∨ 2 ≤ q.2 := by
        by_contra h1
        push Not at h1
        exact hq' ⟨hq.1, h1.1, h1.2⟩
      have hn : ∀ᶠ q' in 𝓝 q, q'.1 ∈ D k := (hD k).preimage continuous_fst |>.mem_nhds hq.1
      rcases h1 with h1 | h1
      · filter_upwards [hn, (isOpen_Iio.preimage continuous_snd).mem_nhds
          (show q.2 ∈ Iio (0 : ℝ) by simp; linarith)] with q' h2 h3
        exact haneg k _ h2 _ (le_of_lt h3)
      · filter_upwards [hn, (isOpen_Ioi.preimage continuous_snd).mem_nhds
          (show q.2 ∈ Ioi (1 : ℝ) by simp; linarith)] with q' h2 h3
        exact ha0' k _ h2 _ (by have : (1 : ℝ) < q'.2 := h3; linarith)
  have hd₁ : A.r₀ / 2 < A.r₀ := by linarith
  have hX := A.bddJets_amp hψ hexp hg hσ hb hΞ' hν's hν'b
    (fun t ht ↦ hν'0 t ((min_le_left _ _).trans_lt ht)) (r₀ := 0.5) (r₁ := 0.6) (by norm_num) hδ hd₁ ht₁
    (t₂ := t₂) (le_max_right _ _) hν'I hD hB hr hrI' hK hKt hu hc huK hx hd hab
    fun k p hp s hs ↦ ha0' k p hp s (by linarith)
  have hY := A.bddJets_lead hψ hg hσ hb hΞ' hν's (r₀ := 0.5) (r₁ := 0.6) (by norm_num) hδ hd₁ ht₁
    hν'I hD hB hr hrI' hK hKt hu hc huK hx hd (a := fun s ↦ (χT s : ℂ))
    (Complex.ofRealCLM.contDiff.comp hχ.smooth)
  -- the smooth factors of `r`
  have hfr : ∀ {Φ : ℝ → ℂ}, ContDiff ℝ ∞ Φ → BddJets D fun k p ↦ Φ (r k p) := fun hΦ ↦
    BddJets.fixed_comp isOpen_univ hΦ.contDiffOn isCompact_Icc (subset_univ _) hr hrI'
  have hω := hfr (Complex.ofRealCLM.contDiff.comp wt.smooth)
  have hω' := hfr (Complex.ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.1 wt.smooth).2)
  have hpow := hfr (Φ := fun r ↦ (r : ℂ) ^ (2 * n)) (Complex.ofRealCLM.contDiff.pow _)
  have hh1 : ∀ k, ‖(h k : ℂ)‖ ≤ 1 := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hb.1 k).1.le]; exact (hb.1 k).2
  have hq : ∀ k, ‖(((h k ^ (1 - 2 * σ))⁻¹ * h k : ℝ) : ℂ)‖ ≤ 1 := fun k ↦ by
    have hh := hb.1 k
    have hh0 := hh.1
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hh0 _), mul_one]
    conv_lhs => rw [← Real.rpow_one (h k)]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by rcases hσ with rfl | rfl <;> norm_num)
  have hmain := ((hζ.ofReal.mulC hpow).const_mul (c := fun _ ↦ densConst n) (C := ‖densConst n‖)
    fun _ ↦ le_rfl).mulC ((((hω.const_mul (c := fun _ ↦ -Complex.I * wt.T) (C := ‖-Complex.I * wt.T‖)
      fun _ ↦ le_rfl).add (hω'.const_mul hh1)).mulC hX).add ((hω'.mulC hY).const_mul hq))
  refine hmain.congr_open hD fun k p hp ↦ ?_
  have hh0 := (hb.1 k).1
  have hr1 := hrI' k p hp
  have hr0 : 0 < r k p := by linarith [hr1.1]
  by_cases hxζ : x k p ∈ tsupport ζ
  swap
  · have h0 : ζ (x k p) = 0 := image_eq_zero_of_notMem_tsupport hxζ
    simp [ampA, ampA0, locKernel, h0]
  -- the change of the time cutoff
  have h1 : pathIter (g k) (h k) Ξ ν (r k p) (x k p) (fun s ↦ (χT (2 * r k p * s) : ℂ)) =
      pathIter (g k) (h k) Ξ ν' (r k p) (x k p) (fun s ↦ a k (p, s)) := by
    refine timeIter_congr (M := 2 * wt.T) (fun j t _ ht ↦ ?_) fun s hs ↦ ha0' k p hp s hs
    simp only [edgeWK, hν'eq t ht.le]
  have hsum : ∑ j, edgeLen (g k) (x k p) j / (2 * r k p) = pathLen (g k) (x k p) / (2 * r k p) := by
    rw [pathLen, Finset.sum_div]
  have h2 : a k (p, ∑ j, edgeLen (g k) (x k p) j / (2 * r k p)) = χT (pathLen (g k) (x k p)) := by
    simp only [ha, hsum]
    congr 2
    field_simp
  have h3 : (χT (pathLen (g k) (x k p)) : ℂ) *
      ∏ j, pathLead (g k) (h k) Ξ ν' ψ (r k p) (x k p) j = χT (pathLen (g k) (x k p)) *
        ∏ j, edgeConst * transportX (g k) 0 (x k p j) (x k p (prevIdx j)) /
          Real.sqrt (r k p * edgeLen (g k) (x k p) j) := by
    by_cases h0 : χT (pathLen (g k) (x k p)) = 0
    · simp [h0]
    have hP := (hχ0 _ h0).2
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdj := hd j k p hp
    have hle : edgeLen (g k) (x k p) j ≤ pathLen (g k) (x k p) :=
      Finset.single_le_sum (f := edgeLen (g k) (x k p)) (fun i _ ↦ hδ.le.trans (hd i k p hp).1)
        (Finset.mem_univ j)
    refine pathLead_eq _ ?_ (hΞ.eq_one _ ⟨sq_nonneg _, by nlinarith [hr1.1, hr1.2]⟩)
      (hψ1 _ ⟨hδ.le.trans hdj.1, hdj.2⟩)
    rw [hν'eq _ ?_, hν1 k p hp hxζ j]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hr1.1]
  rw [ampA_eq wt hχ.smooth.continuous hΞ hν.continuous hνc ζ _ hh0, ampA0_eq, ← h3, h1, h2]
  have h4 : ((h k ^ (1 - 2 * σ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hh0 _).ne'
  simp only [Complex.real_smul, Function.comp_apply, Complex.ofRealCLM_apply]
  push_cast
  field_simp
  ring

end Difference

end HearSurface
