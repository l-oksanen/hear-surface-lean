module

public import Solution.HearSurface.Wave.EdgeAmp

/-!
# The remainder of the amplitude of a closed path

* `wBd_osc`: the derivatives of `e^{i φ / h}` cost powers of `h⁻¹`.
* `edgeW_edgeF_eq`: the function of the time of an edge is a multiple of the approximate kernel.
* `wBd_amp`: if the kernels of the edges are approximated to a high order in `h`, then the iterated
  integral of the kernels is the leading term plus a term of size `δ`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {κ P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : κ → Set P}

/-- The derivatives of `θ ↦ e^{iθ}` have norm at most one. -/
theorem norm_iteratedFDeriv_cexp_le (i : ℕ) (θ : ℝ) :
    ‖iteratedFDeriv ℝ i (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) θ‖ ≤ 1 := by
  have h1 : ∀ i : ℕ, iteratedDeriv i (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) =
      fun θ : ℝ ↦ Complex.I ^ i * Complex.exp ((θ : ℂ) * Complex.I) := by
    intro i
    induction i with
    | zero => funext θ; simp
    | succ i ih =>
      rw [iteratedDeriv_succ, ih]
      funext θ
      have h2 : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) (1 * Complex.I) θ :=
        (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const _
      rw [(h2.cexp.const_mul _).deriv]
      ring
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h1, norm_mul, norm_pow, Complex.norm_I,
    Complex.norm_exp_ofReal_mul_I]
  simp

/-- **Oscillating factors.** -/
theorem wBd_osc {h : κ → ℝ} (hh : ∀ k, 0 < h k ∧ h k ≤ 1) {φ : κ → P → ℝ} (hφ : BddJets D φ) (N : ℕ) :
    WBd (fun k ↦ (h k)⁻¹) N 0 D fun k p ↦ Complex.exp ((φ k p / h k : ℝ) * Complex.I) := by
  obtain ⟨C, hC1, hC⟩ := (hφ N).exists_const fun _ ↦ le_rfl
  have hs : ∀ k, ∀ p ∈ D k, ContDiffAt ℝ ∞ (fun p ↦ φ k p / h k) p := fun k p hp ↦
    (hφ.contDiffAt k hp).div_const _
  have he : ContDiff ℝ ∞ fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  refine ⟨fun k p hp ↦ he.contDiffAt.comp p (hs k p hp), fun a ha ↦ ⟨a.factorial * 1 * C ^ a,
    fun k p hp ↦ ?_⟩⟩
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hi1 : 1 ≤ (h k)⁻¹ := (one_le_inv₀ (hh k).1).2 (hh k).2
  have h1 := norm_iteratedFDeriv_comp_le_at (g := fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
    (f := fun p ↦ φ k p / h k) (x := p) (n := a) (he.contDiffAt.of_le hle) ((hs k p hp).of_le hle)
    (C := 1) (D := C * (h k)⁻¹) (fun i _ ↦ norm_iteratedFDeriv_cexp_le i _) fun i hi1' hia ↦ by
      have h2 : (fun p ↦ φ k p / h k) = fun p ↦ (h k)⁻¹ • φ k p := by
        funext p; rw [smul_eq_mul, div_eq_inv_mul]
      rw [h2, iteratedFDeriv_const_smul_apply' ((hφ.contDiffAt k hp).of_le
        (by exact_mod_cast le_top)), norm_smul, Real.norm_of_nonneg (by linarith)]
      have h3 := hC i (hia.trans ha) k p hp
      rw [one_pow, mul_one] at h3
      calc (h k)⁻¹ * ‖iteratedFDeriv ℝ i (φ k) p‖ ≤ (h k)⁻¹ ^ i * C ^ i := by
            gcongr
            · exact le_self_pow₀ hi1 (by omega)
            · exact h3.trans (le_self_pow₀ hC1 (by omega))
        _ = _ := by rw [mul_pow, mul_comm]
  refine h1.trans (le_of_eq ?_)
  simp only [mul_one, add_zero]
  ring

/-- The approximate kernel of an edge of length `d` with the spatial factors `s`. -/
def edgeApprox (h d : ℝ) (Ξ : ℝ → ℂ) (J : ℕ) (s : ℕ → ℂ) (t : ℝ) : ℂ :=
  (((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) * ∑ l ∈ Finset.range (J + 1), ∫ ξ : E2,
    Complex.exp (Complex.I * ((⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ - t * ‖ξ‖ ^ 2 : ℝ) : ℂ) / h) *
      (s l * propSymbol h Ξ l (t, ξ))

/-- The function of the time of an edge with the kernel `K`. -/
def edgeWK (h r d : ℝ) (ν : ℝ → ℝ) (K : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((h ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (Complex.exp (((t * r ^ 2 - r * d) / h : ℝ) * Complex.I) * (ν t * K t))

theorem edgeW_edgeF_eq {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (h r d : ℝ) (ν : ℝ → ℝ) (J : ℕ)
    (s : ℕ → ℂ) (t : ℝ) :
    edgeW h r d (edgeF h Ξ ν J s) t = edgeWK h r d ν (edgeApprox h d Ξ J s) t := by
  have hint : ∀ l : ℕ, Integrable fun ξ : E2 ↦
      Complex.exp (Complex.I * ((⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ - t * ‖ξ‖ ^ 2 : ℝ) : ℂ) / h) *
        (s l * propSymbol h Ξ l (t, ξ)) := fun l ↦ by
    have hc1 : Continuous fun ξ : E2 ↦ ((t, ξ) : ℝ × E2) := by fun_prop
    have hc2 := (continuous_propSymbol hΞ.1 h l).comp hc1
    have hc : Continuous fun ξ : E2 ↦ propSymbol h Ξ l (t, ξ) := by
      simpa only [Function.comp_def] using hc2
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (by fun_prop : Continuous fun ξ : E2 ↦
        Complex.exp (Complex.I * ((⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ - t * ‖ξ‖ ^ 2 : ℝ) : ℂ) /
          h)).mul (continuous_const.mul hc)
    · refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) √|R|) fun ξ hξ ↦ ?_
      have h1 : √|R| < ‖ξ‖ := by simpa using hξ
      rw [propSymbol_eq_zero hΞ (τ := (t, ξ)) _ _ ((le_abs_self R).trans_lt (Real.lt_sq_of_sqrt_lt h1)), mul_zero,
        mul_zero]
  have h1 : ∀ ξ : E2, Complex.exp (((t * r ^ 2 - r * d +
      (⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ - t * ‖ξ‖ ^ 2)) / h : ℝ) * Complex.I) *
        edgeF h Ξ ν J s t ξ = (Complex.exp (((t * r ^ 2 - r * d) / h : ℝ) * Complex.I) * ν t) *
      ∑ l ∈ Finset.range (J + 1),
        Complex.exp (Complex.I * ((⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ - t * ‖ξ‖ ^ 2 : ℝ) : ℂ) / h) *
          (s l * propSymbol h Ξ l (t, ξ)) := fun ξ ↦ by
    rw [edgeF, ← Finset.mul_sum]
    have h2 : Complex.exp (((t * r ^ 2 - r * d +
        (⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ - t * ‖ξ‖ ^ 2)) / h : ℝ) * Complex.I) =
        Complex.exp (((t * r ^ 2 - r * d) / h : ℝ) * Complex.I) *
          Complex.exp (Complex.I * ((⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ - t * ‖ξ‖ ^ 2 : ℝ) : ℂ) /
            h) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h2]; ring
  rw [edgeW, edgeWK, edgeApprox]
  simp only [h1]
  rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hint l]
  push_cast
  ring

theorem edgeF_eq_zero {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (h : ℝ) (ν : ℝ → ℝ) (J : ℕ)
    (s : ℕ → ℂ) (t : ℝ) {ξ : E2} (hξ : √|R| < ‖ξ‖) : edgeF h Ξ ν J s t ξ = 0 := by
  rw [edgeF, Finset.sum_eq_zero fun l _ ↦ ?_, mul_zero]
  rw [propSymbol_eq_zero hΞ (τ := (t, ξ)) _ _ ((le_abs_self R).trans_lt (Real.lt_sq_of_sqrt_lt hξ)), mul_zero]

/-- The function of the time of an edge is smooth in the parameters and the time. -/
theorem contDiffOn_edgeW {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) {ν : ℝ → ℝ}
    (hν : ContDiff ℝ ∞ ν) (h : ℝ) (J : ℕ) {D : Set P} (hD : IsOpen D) {r d : P → ℝ}
    (hr : ContDiffOn ℝ ∞ r D) (hd : ContDiffOn ℝ ∞ d D) {s : ℕ → P → ℂ}
    (hs : ∀ l, ContDiffOn ℝ ∞ (s l) D) :
    ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ edgeW h (r q.1) (d q.1) (edgeF h Ξ ν J fun l ↦ s l q.1) q.2)
      (D ×ˢ univ) := by
  set G : (P × ℝ) × E2 → ℂ := fun x ↦ Complex.exp (((x.1.2 * r x.1.1 ^ 2 - r x.1.1 * d x.1.1 +
      (⟪(EuclideanSpace.single 0 (d x.1.1) : E2), x.2⟫_ℝ - x.1.2 * ‖x.2‖ ^ 2)) / h : ℝ) * Complex.I) *
        edgeF h Ξ ν J (fun l ↦ s l x.1.1) x.1.2 x.2 with hG
  have hW : IsOpen ((D ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set E2)) := (hD.prod isOpen_univ).prod isOpen_univ
  have hm : MapsTo (fun x : (P × ℝ) × E2 ↦ x.1.1) ((D ×ˢ univ) ×ˢ univ) D := fun x hx ↦ hx.1.1
  have hp : ContDiff ℝ ∞ fun x : (P × ℝ) × E2 ↦ x.1.1 := contDiff_fst.comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun x : (P × ℝ) × E2 ↦ x.1.2 := contDiff_snd.comp contDiff_fst
  have hr' := hr.comp hp.contDiffOn hm
  have hd' := hd.comp hp.contDiffOn hm
  have hGs : ContDiffOn ℝ ∞ G ((D ×ˢ univ) ×ˢ univ) := by
    refine ContDiffOn.mul (ContDiffOn.cexp (ContDiffOn.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (ContDiffOn.div_const ?_ _)) contDiffOn_const)) ?_
    · exact ((ht.contDiffOn.mul (hr'.pow 2)).sub (hr'.mul hd')).add
        (((contDiff_single_zero.comp_contDiffOn hd').inner ℝ contDiff_snd.contDiffOn).sub
          (ht.contDiffOn.mul ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn))
    · refine ((Complex.ofRealCLM.contDiff.comp (hν.comp ht)).contDiffOn).mul (ContDiffOn.sum fun l _ ↦
        ((hs l).comp hp.contDiffOn hm).mul (ContDiff.contDiffOn ?_))
      have h1 : ContDiff ℝ ∞ (propSymbol h Ξ l) := by
        rw [propSymbol_eq]
        refine ContDiff.sum fun i _ ↦ contDiff_const.mul (ContDiff.mul ?_ ?_)
        · have hg : ContDiff ℝ ∞ (iteratedDeriv (l - i) Ξ) := by
            rw [iteratedDeriv_eq_iterate]; exact hΞ.1.iterate_deriv _
          exact hg.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)
        · exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).pow i
      exact h1.comp (ht.prodMk contDiff_snd)
  set B := Metric.closedBall (0 : E2) √|R|
  have hB : IsCompact B := isCompact_closedBall _ _
  have hz : ∀ q : P × ℝ, ∫ ξ, G (q, ξ) = ∫ ξ in B, G (q, ξ) := fun q ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
      have h1 : √|R| < ‖ξ‖ := by simpa [B] using hξ
      simp only [hG]
      rw [edgeF_eq_zero hΞ _ _ _ _ _ h1, mul_zero]).symm
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  have hBm : MeasurableSet B := hB.isClosed.measurableSet
  have : IsFiniteMeasure ((volume : Measure E2).comap (Subtype.val : B → E2)) := by
    refine ⟨?_⟩
    rw [comap_subtypeVal_apply hBm, image_univ, Subtype.range_coe]
    exact hB.measure_lt_top
  have h2 := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (μ := (volume : Measure E2).comap (Subtype.val : B → E2)) (g := fun _ ↦ (1 : ℝ))
    (ι := (Subtype.val : B → E2)) (n := ⊤) (F := G) (U := D ×ˢ univ)
    (integrable_const _) continuous_subtypeVal hW hGs (fun q hq y ↦ ⟨hq, mem_univ _⟩)
  refine ((contDiffOn_const (c := ((h ^ (1 / 2 : ℝ) * ((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) : ℂ))).mul h2).congr fun q hq ↦ ?_
  rw [edgeW]
  congr 1
  simp only [one_smul]
  rw [integral_subtype_comap hBm fun ξ ↦ G (q, ξ)]
  exact hz q

/-- **The amplitude with approximated kernels.** Let the kernels `K j` of the edges have derivatives
of polynomial size in `h⁻¹`, and let their differences from the approximate kernels be
`O(h^L)` with `L = N + n m + 1`. Then the iterated integral of the kernels is its leading term plus
`δ` times a family with bounded derivatives of order at most `N`. -/
theorem wBd_amp {h δ : κ → ℝ} (hh : ∀ k, 0 < h k ∧ h k ≤ 1) (hδ : ∀ k, h k ≤ δ k ∧ δ k ≤ 1)
    {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν)
    {r₀ r₁ d₀ d₁ t₀ t₁ : ℝ} (hr₀ : 0 < r₀) (hd₀ : 0 < d₀) (ht₀ : 0 < t₀) (ht₁ : d₁ / (2 * r₀) ≤ t₁)
    (hν0 : ∀ t, ν t ≠ 0 → t ∈ Icc t₀ t₁) (hD : ∀ k, IsOpen (D k)) {B : ℝ}
    (hB : ∀ k, ∀ p ∈ D k, ‖p‖ ≤ B) {n : ℕ} {r : κ → P → ℝ} {d : Fin n → κ → P → ℝ}
    (hr : BddJets D r) (hd : ∀ j, BddJets D (d j)) (hrI : ∀ k, ∀ p ∈ D k, r k p ∈ Icc r₀ r₁)
    (hdI : ∀ j k, ∀ p ∈ D k, d j k p ∈ Icc d₀ d₁) {s : Fin n → ℕ → κ → P → ℂ}
    (hs0 : ∀ j, BddJets D (s j 0))
    (hsl : ∀ j l, 1 ≤ l → BddJets D fun k p ↦ ((δ k)⁻¹ * h k ^ l) • s j l k p) (J : ℕ)
    {A : κ → P × ℝ → ℂ} (hA : BddJets (fun k ↦ D k ×ˢ univ) A)
    (hA0 : ∀ k, ∀ p ∈ D k, ∀ s, 1 < s → A k (p, s) = 0)
    {N m : ℕ} {K : Fin n → κ → P → ℝ → ℂ}
    (hKs : ∀ j k, ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ K j k q.1 q.2) (D k ×ˢ univ))
    (hKb : ∀ j, WBd (fun q : κ × Icc (0 : ℝ) 1 ↦ (h q.1)⁻¹) N m (fun q ↦ D q.1)
      fun q p ↦ K j q.1 p q.2)
    (hKR : ∀ j, WBd (fun q : κ × Icc (0 : ℝ) 1 ↦ (h q.1)⁻¹) N m (fun q ↦ D q.1)
      fun q p ↦ (((h q.1 ^ (N + n * m + 1))⁻¹ : ℝ) : ℂ) *
        (ν q.2 * (K j q.1 p q.2 - edgeApprox (h q.1) (d j q.1 p) Ξ J (fun l ↦ s j l q.1 p) q.2))) :
    WBd (fun _ ↦ (1 : ℝ)) N 0 D fun k p ↦ (δ k)⁻¹ • (timeIter
      (fun j ↦ edgeWK (h k) (r k p) (d j k p) ν (K j k p)) (fun s ↦ A k (p, s)) -
        A k (p, ∑ j, d j k p / (2 * r k p)) *
          ∏ j, edgeLead (r k p) (d j k p) (edgeF (h k) Ξ ν 0 fun l ↦ s j l k p)) := by
  set L := N + n * m + 1
  have hl : ∀ k, 1 ≤ (h k)⁻¹ := fun k ↦ (one_le_inv₀ (hh k).1).2 (hh k).2
  have hlq : ∀ q : κ × Icc (0 : ℝ) 1, 1 ≤ (h q.1)⁻¹ := fun q ↦ hl _
  have hδ0 : ∀ k, 0 < δ k := fun k ↦ (hh k).1.trans_le (hδ k).1
  have hmain := bddJets_main hh hδ hΞ hν hr₀ hd₀ ht₀ ht₁ hν0 hD hB hr hd hrI hdI hs0 hsl J hA
  -- the functions of the times
  set W : Fin n → κ → P → ℝ → ℂ := fun j k p ↦ edgeWK (h k) (r k p) (d j k p) ν (K j k p) with hW
  set W' : Fin n → κ → P → ℝ → ℂ := fun j k p ↦
    edgeW (h k) (r k p) (d j k p) (edgeF (h k) Ξ ν J fun l ↦ s j l k p) with hW'
  have hro : ∀ k, ContDiffOn ℝ ∞ (r k) (D k) := fun k p hp ↦ (hr.contDiffAt k hp).contDiffWithinAt
  have hdo : ∀ j k, ContDiffOn ℝ ∞ (d j k) (D k) := fun j k p hp ↦
    ((hd j).contDiffAt k hp).contDiffWithinAt
  have hso : ∀ j l k, ContDiffOn ℝ ∞ (s j l k) (D k) := fun j l k p hp ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact ((hs0 j).contDiffAt k hp).contDiffWithinAt
    · have h1 := ((hsl j l hl0).contDiffAt k hp).const_smul ((δ k)⁻¹ * h k ^ l)⁻¹
      have h2 : (δ k)⁻¹ * h k ^ l ≠ 0 := by
        have := (hh k).1; have := hδ0 k; positivity
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).contDiffWithinAt
      simp only
      rw [inv_smul_smul₀ h2]
  have hW's : ∀ j k, ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ W' j k q.1 q.2) (D k ×ˢ univ) := fun j k ↦
    contDiffOn_edgeW hΞ hν (h k) J (hD k) (hro k) (hdo j k) fun l ↦ hso j l k
  have hfst : ∀ k, MapsTo (fun q : P × ℝ ↦ q.1) (D k ×ˢ univ) (D k) := fun k q hq ↦ hq.1
  have hWs : ∀ j k, ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ W j k q.1 q.2) (D k ×ˢ univ) := fun j k ↦ by
    have hr' := (hro k).comp contDiff_fst.contDiffOn (hfst k)
    have hd' := (hdo j k).comp contDiff_fst.contDiffOn (hfst k)
    refine contDiffOn_const.mul (ContDiffOn.mul (ContDiffOn.cexp (ContDiffOn.mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiffOn.div_const ?_ _)) contDiffOn_const))
        (((Complex.ofRealCLM.contDiff.comp (hν.comp contDiff_snd)).contDiffOn).mul (hKs j k)))
    exact (contDiff_snd.contDiffOn.mul (hr'.pow 2)).sub (hr'.mul hd')
  -- the common factor
  have hφ : ∀ j, BddJets (fun q : κ × Icc (0 : ℝ) 1 ↦ D q.1)
      fun q p ↦ (q.2 : ℝ) * r q.1 p ^ 2 - r q.1 p * d j q.1 p := fun j ↦ by
    have hr' := hr.comp_index (fun q : κ × Icc (0 : ℝ) 1 ↦ q.1)
    have hd' := (hd j).comp_index (fun q : κ × Icc (0 : ℝ) 1 ↦ q.1)
    have ht := BddJets.const (D := fun q : κ × Icc (0 : ℝ) 1 ↦ D q.1) (c := fun q ↦ (q.2 : ℝ)) (C := 1)
      fun q ↦ by rw [Real.norm_of_nonneg q.2.2.1]; exact q.2.2.2
    have hm1 := BddJets.const (D := fun q : κ × Icc (0 : ℝ) 1 ↦ D q.1) (c := fun _ ↦ (-1 : ℝ)) (C := 1)
      fun q ↦ by simp
    refine ((ht.mulR (hr'.mulR hr')).add (hm1.mulR (hr'.mulR hd'))).congr fun q p _ ↦
      Eventually.of_forall fun p ↦ ?_
    simp only [Function.comp_apply]
    ring
  set c : Fin n → κ × Icc (0 : ℝ) 1 → P → ℂ := fun j q p ↦ ((h q.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
    Complex.exp ((((q.2 : ℝ) * r q.1 p ^ 2 - r q.1 p * d j q.1 p) / h q.1 : ℝ) * Complex.I) with hc
  have hcb : ∀ j, WBd (fun q : κ × Icc (0 : ℝ) 1 ↦ (h q.1)⁻¹) N 0 (fun q ↦ D q.1) (c j) := fun j ↦ by
    have h1 := wBd_osc (h := fun q : κ × Icc (0 : ℝ) 1 ↦ h q.1) (fun q ↦ hh _) (hφ j) N
    have h2 := (WMap.const_family (D := fun q : κ × Icc (0 : ℝ) 1 ↦ D q.1) hlq N
      (c := fun q ↦ ((h q.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ)) (C := 1) fun q ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hh _).1.le _)]
        exact Real.rpow_le_one (hh _).1.le (hh _).2 (by norm_num)).wBd hlq
    exact h2.mulC hlq h1
  obtain ⟨Cν, hCν⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hν.continuous.continuousOn
  have hνb := (WMap.const_family (D := fun q : κ × Icc (0 : ℝ) 1 ↦ D q.1) hlq N
    (c := fun q ↦ ((ν q.2 : ℝ) : ℂ)) (C := Cν) fun q ↦ by
      rw [Complex.norm_real]; exact hCν _ q.2.2).wBd hlq
  have hWb : ∀ j, TimeBd (fun k ↦ (h k)⁻¹) N m D (W j) := fun j ↦ ⟨hWs j, by
    have h1 := (hcb j).mulC hlq (hνb.mulC hlq (hKb j))
    rw [show 0 + (0 + m) = m by ring] at h1
    refine h1.congr fun q p _ ↦ Eventually.of_forall fun p ↦ ?_
    simp only [hW, hc, edgeWK]
    ring⟩
  have hWW : ∀ j, WBd (fun q : κ × Icc (0 : ℝ) 1 ↦ (h q.1)⁻¹) N m (fun q ↦ D q.1)
      fun q p ↦ (((h q.1 ^ L)⁻¹ : ℝ) : ℂ) * (W j q.1 p q.2 - W' j q.1 p q.2) := fun j ↦ by
    have h1 := (hcb j).mulC hlq (hKR j)
    rw [zero_add] at h1
    refine h1.congr fun q p _ ↦ Eventually.of_forall fun p ↦ ?_
    simp only [hW, hW', hc]
    rw [edgeW_edgeF_eq hΞ, edgeWK, edgeWK]
    ring
  have hW'b : ∀ j, TimeBd (fun k ↦ (h k)⁻¹) N m D (W' j) := fun j ↦ ⟨hW's j, by
    have h2 := (WMap.const_family (D := fun q : κ × Icc (0 : ℝ) 1 ↦ D q.1) hlq N
      (c := fun q ↦ ((-(h q.1 ^ L) : ℝ) : ℂ)) (C := 1) fun q ↦ by
        rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (pow_nonneg (hh _).1.le _)]
        exact pow_le_one₀ (hh _).1.le (hh _).2).wBd hlq
    have h3 := h2.mulC hlq (hWW j)
    rw [zero_add] at h3
    refine ((hWb j).bound.add hlq h3).congr fun q p _ ↦ Eventually.of_forall fun p ↦ ?_
    have h4 : (h q.1 : ℂ) ≠ 0 := by exact_mod_cast (hh _).1.ne'
    simp only
    push_cast
    field_simp
    ring⟩
  have hAb : TimeBd (fun k ↦ (h k)⁻¹) N 0 D fun k p s ↦ A k (p, s) :=
    ⟨fun k q hq ↦ (hA.contDiffAt k hq).contDiffWithinAt, by
      have h1 : BddJets (fun q : κ × Icc (0 : ℝ) 1 ↦ D q.1) fun q p ↦ A q.1 (p, q.2) := by
        simpa using (hA.comp_index (fun q : κ × Icc (0 : ℝ) 1 ↦ q.1)).comp_affine
          (ContinuousLinearMap.inl ℝ P ℝ) (fun q ↦ (0, (q.2 : ℝ))) (D := fun q ↦ D q.1)
            (fun q p hp ↦ ⟨by simpa using hp, mem_univ _⟩)
      refine ⟨(h1 N).1, fun a ha ↦ (h1.wMap N |>.2 a ha).elim fun C hC ↦ ⟨|C|, fun q p hp ↦ ?_⟩⟩
      have h2 := hC q p hp
      rw [one_pow, mul_one] at h2
      exact h2.trans ((le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C)
        (one_le_pow₀ (hlq q))))⟩
  have hsub := wBd_timeIter_sub n (lam := fun k ↦ (h k)⁻¹) hl hD hWb hW'b
    (g := fun k ↦ (h k ^ L)⁻¹) hWW hAb hA0
  -- the difference is small
  have hsm : WBd (fun _ ↦ (1 : ℝ)) N 0 D fun k p ↦ (δ k)⁻¹ •
      (timeIter (fun j ↦ W j k p) (fun s ↦ A k (p, s)) -
        timeIter (fun j ↦ W' j k p) (fun s ↦ A k (p, s))) := by
    have he : ∀ k p, (δ k)⁻¹ • (timeIter (fun j ↦ W j k p) (fun s ↦ A k (p, s)) -
        timeIter (fun j ↦ W' j k p) (fun s ↦ A k (p, s))) = ((δ k)⁻¹ * h k ^ L) •
          ((((h k ^ L)⁻¹ : ℝ) : ℂ) * (timeIter (fun j ↦ W j k p) (fun s ↦ A k (p, s)) -
            timeIter (fun j ↦ W' j k p) (fun s ↦ A k (p, s)))) := fun k p ↦ by
      have h4 : (h k : ℂ) ≠ 0 := by exact_mod_cast (hh _).1.ne'
      simp only [Complex.real_smul]
      push_cast
      field_simp
    simp only [he]
    obtain ⟨C, hC1, hC⟩ := hsub.exists_const hl
    refine ⟨fun k p hp ↦ (hsub.1 k p hp).const_smul _, fun a ha ↦ ⟨C, fun k p hp ↦ ?_⟩⟩
    rw [iteratedFDeriv_const_smul_apply' ((hsub.1 k p hp).of_le (by exact_mod_cast le_top)), norm_smul]
    have hh0 := (hh k).1
    have hd0 := hδ0 k
    rw [Real.norm_of_nonneg (by positivity), one_pow, mul_one]
    have h5 := hC a ha k p hp
    calc _ ≤ (δ k)⁻¹ * h k ^ L * (C * (h k)⁻¹ ^ (a + n * m)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ (h k)⁻¹ * h k ^ L * (C * (h k)⁻¹ ^ (N + n * m)) := by
          gcongr
          · exact (hδ k).1
          · exact hl k
      _ = C := by
          simp only [L]
          rw [pow_succ, inv_pow]
          field_simp
  refine (hsm.add (fun _ ↦ le_rfl) (hmain N)).congr fun k p _ ↦ Eventually.of_forall fun p ↦ ?_
  simp only
  rw [← smul_add, sub_add_sub_cancel]

end HearSurface
