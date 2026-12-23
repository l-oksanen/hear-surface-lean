module

public import Solution.HearSurface.Kernels.WeightedFlow
public import Solution.HearSurface.Kernels.PlaneWave
public import Solution.HearSurface.Kernels.LaplaceCoeffBounds

/-!
# Decay of the coefficients of plane waves on eigenfunctions

Let `θ` be a covector and `λ_k` an eigenvalue such that `|θ|²_z` and `μ = h² λ_k` are separated on
the support of an amplitude `c`: `| |θ|²_z - μ | ≥ c₀ (1 + |θ|² + μ)`. Then the coefficient of the
plane wave `e^{iz·θ/h} c(z)` on the eigenfunction `e_k` is
`O(h^{(1-σ)n} (1 + |θ|² + μ)^{-n/2})` for every `n` (`exists_eigCoeff_wave_le`), uniformly in the
metric, `θ` and `k`. This is the integration by parts behind **Lemma 25**.

The amplitudes are in the class `Amp`: the derivatives of order `a` are `O(h^{-σa})` and the
supports are in a fixed compact set. One integration by parts maps an amplitude to another one and
gains the factor `h^{1-σ} (1 + |θ|² + μ)^{-1/2}` (`exists_waveStep`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### The class of amplitudes -/

section AmpClass

variable {κ : Type*} {lam : κ → ℝ} {K : Set E2}

/-- A **family of amplitudes**: complex functions on the plane with support in `K`, whose
derivatives of order `a` are `O(λ^a)`. -/
structure Amp (lam : κ → ℝ) (K : Set E2) (c : κ → E2 → ℂ) : Prop where
  bd : ∀ N, WBd lam N 0 (fun _ ↦ K) c
  supp : ∀ p, tsupport (c p) ⊆ K

variable {c d : κ → E2 → ℂ}

theorem Amp.contDiff (hc : Amp lam K c) (p : κ) : ContDiff ℝ ∞ (c p) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : z ∈ tsupport (c p)
  · exact (hc.bd 0).1 p z (hc.supp p hz)
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport (c p)).isOpen_compl.mem_nhds hz] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

theorem Amp.hasCompactSupport (hK : IsCompact K) (hc : Amp lam K c) (p : κ) :
    HasCompactSupport (c p) :=
  hK.of_isClosed_subset (isClosed_tsupport _) (hc.supp p)

theorem Amp.exists_bound (hc : Amp lam K c) : ∃ C, 0 ≤ C ∧ ∀ p z, ‖c p z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hc.bd 0).2 0 le_rfl
  refine ⟨|C|, abs_nonneg C, fun p z ↦ ?_⟩
  by_cases hz : z ∈ K
  · simpa using (hC p z hz).trans (by simpa using le_abs_self C)
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hc.supp p h), norm_zero]
    exact abs_nonneg C

/-- The product of an amplitude and a complex coefficient that is smooth on `K`. -/
theorem Amp.mulC (hl : ∀ p, 1 ≤ lam p) {b : κ → E2 → ℂ} (hb : ∀ N, WBd lam N 0 (fun _ ↦ K) b)
    (hc : Amp lam K c) : Amp lam K fun p z ↦ b p z * c p z :=
  ⟨fun N ↦ (hb N).bilinear hl (ContinuousLinearMap.mul ℝ ℂ) (hc.bd N), fun p ↦
    tsupport_mul_subset_right.trans (hc.supp p)⟩

/-- The product of an amplitude and a real coefficient that is smooth on `K`. -/
theorem Amp.mulR (hl : ∀ p, 1 ≤ lam p) {b : κ → E2 → ℝ} (hb : ∀ N, WBd lam N 0 (fun _ ↦ K) b)
    (hc : Amp lam K c) : Amp lam K fun p z ↦ (b p z : ℂ) * c p z :=
  hc.mulC hl fun N ↦ (hb N).clm Complex.ofRealCLM

/-- The product of an amplitude and bounded constants. -/
theorem Amp.const_mul (hl : ∀ p, 1 ≤ lam p) {s : κ → ℂ} {M : ℝ} (hs : ∀ p, ‖s p‖ ≤ M)
    (hc : Amp lam K c) : Amp lam K fun p z ↦ s p * c p z :=
  hc.mulC hl fun _ ↦ WBd.const hl _ hs

theorem Amp.add (hl : ∀ p, 1 ≤ lam p) (hc : Amp lam K c) (hd : Amp lam K d) :
    Amp lam K fun p z ↦ c p z + d p z :=
  ⟨fun N ↦ (hc.bd N).add hl (hd.bd N), fun p ↦
    (tsupport_add (c p) (d p)).trans (union_subset (hc.supp p) (hd.supp p))⟩

theorem Amp.sum (hl : ∀ p, 1 ≤ lam p) {c : Fin 2 → κ → E2 → ℂ} (hc : ∀ i, Amp lam K (c i)) :
    Amp lam K fun p z ↦ ∑ i, c i p z := by
  simp only [Fin.sum_univ_two]
  exact (hc 0).add hl (hc 1)

/-- The scaled partial derivative `λ^{-1} ∂_j` of an amplitude. -/
theorem Amp.pd (hl : ∀ p, 1 ≤ lam p) (hc : Amp lam K c) (j : Fin 2) :
    Amp lam K fun p z ↦ ((lam p)⁻¹ : ℝ) * pd j (c p) z := by
  refine ⟨fun N ↦ ?_, fun p ↦ tsupport_mul_subset_right.trans
    ((tsupport_pd_subset (c p) j).trans (hc.supp p))⟩
  have h1 := ((hc.bd (N + 1)).fderiv_wBd).clm
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1 : E2))
  refine ⟨fun p z hz ↦ contDiffAt_const.mul (h1.1 p z hz), fun a ha ↦ ?_⟩
  obtain ⟨C, hC⟩ := h1.2 a ha
  refine ⟨C, fun p z hz ↦ ?_⟩
  have hl0 : 0 < lam p := zero_lt_one.trans_le (hl p)
  have h2 : (fun z ↦ (((lam p)⁻¹ : ℝ) : ℂ) * HearSurface.pd j (c p) z) =
      fun z ↦ (lam p)⁻¹ • HearSurface.pd j (c p) z := by
    funext z; rw [Complex.real_smul]
  have h3 : ContDiffAt ℝ a (HearSurface.pd j (c p)) z :=
    (h1.1 p z hz).of_le (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ a (fun z ↦ (((lam p)⁻¹ : ℝ) : ℂ) * HearSurface.pd j (c p) z) z‖ ≤ _
  rw [h2, iteratedFDeriv_const_smul_apply' h3,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl0.le), inv_mul_le_iff₀ hl0]
  refine (hC p z hz).trans (le_of_eq ?_)
  ring

end AmpClass

/-! ### One integration by parts -/

section Step

variable {ι κ : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ} {x₀ : X} {K : Set E2}

/-- The weight `w = (1 + |θ|² + μ)^{1/2}`. -/
def waveWeight (θ : E2) (μ : ℝ) : ℝ :=
  √(1 + ‖θ‖ ^ 2 + μ)

theorem waveWeight_sq {μ : ℝ} (hμ : 0 ≤ μ) (θ : E2) : waveWeight θ μ ^ 2 = 1 + ‖θ‖ ^ 2 + μ :=
  Real.sq_sqrt (by positivity)

theorem one_le_waveWeight {μ : ℝ} (hμ : 0 ≤ μ) (θ : E2) : 1 ≤ waveWeight θ μ := by
  rw [waveWeight, Real.one_le_sqrt]
  linarith [sq_nonneg ‖θ‖]

/-- **One integration by parts.** If `| |θ|²_z - μ | ≥ c₀ (1 + |θ|² + μ)` on `K` with `μ = h² λ_k`,
then the coefficients of the plane waves with the amplitudes `c` are
`h^{1-σ} (1 + |θ|² + μ)^{-1/2}` times those of plane waves with other amplitudes. -/
theorem exists_waveStep (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hβ : IsBackground σ β h) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {i : κ → ι} {θ : κ → E2} {k : κ → ℕ} {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hsep : ∀ p, ∀ z ∈ K, c₀ * (1 + ‖θ p‖ ^ 2 + h (i p) ^ 2 * eigenvalue (β (i p)) (k p)) ≤
      |covSq (β (i p)) x₀ (θ p) z - h (i p) ^ 2 * eigenvalue (β (i p)) (k p)|)
    {c : κ → E2 → ℂ} (hc : Amp (fun p ↦ h (i p) ^ (-σ)) K c) :
    ∃ c' : κ → E2 → ℂ, Amp (fun p ↦ h (i p) ^ (-σ)) K c' ∧ ∀ p,
      eigCoeff (β (i p)) (chartFn x₀ fun z ↦ phase (h (i p)) (θ p) z * c p z) (k p) =
        (h (i p) ^ (1 - σ) /
          waveWeight (θ p) (h (i p) ^ 2 * eigenvalue (β (i p)) (k p)) : ℝ) *
        eigCoeff (β (i p)) (chartFn x₀ fun z ↦ phase (h (i p)) (θ p) z * c' p z) (k p) := by
  set lam : κ → ℝ := fun p ↦ h (i p) ^ (-σ) with hlam
  set μ : κ → ℝ := fun p ↦ h (i p) ^ 2 * eigenvalue (β (i p)) (k p)
  set w : κ → ℝ := fun p ↦ waveWeight (θ p) (μ p)
  have hh : ∀ p, 0 < h (i p) ∧ h (i p) ≤ 1 := fun p ↦ hβ.1 (i p)
  have hμ : ∀ p, 0 ≤ μ p := fun p ↦ mul_nonneg (sq_nonneg _) (eigenvalue_nonneg _ _)
  have hw1 : ∀ p, 1 ≤ w p := fun p ↦ one_le_waveWeight (hμ p) _
  have hw0 : ∀ p, 0 < w p := fun p ↦ zero_lt_one.trans_le (hw1 p)
  have hwsq : ∀ p, w p ^ 2 = 1 + ‖θ p‖ ^ 2 + μ p := fun p ↦ waveWeight_sq (hμ p) _
  have hl : ∀ p, 1 ≤ lam p := fun p ↦
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hh p).1 (hh p).2 (by linarith)
  have hl0 : ∀ p, 0 < lam p := fun p ↦ zero_lt_one.trans_le (hl p)
  have hCF : ∀ N, ChartFamily (fun i ↦ h i ^ (-σ)) N β x₀ K := fun N ↦
    hβ.chartFamily hσ (by exact_mod_cast le_top) x₀ hK hKt
  have hb2 : ∀ a b N, WBd lam N 0 (fun _ ↦ K) fun p ↦ lapCoeff2 (β (i p)) x₀ a b := fun a b N ↦
    ((hCF N).lapCoeff2_wBd a b).comp_index i
  have hb1 : ∀ a N, WBd lam N 0 (fun _ ↦ K) fun p ↦ lapCoeff1 (β (i p)) x₀ a := fun a N ↦
    ((hCF N).lapCoeff1_wBd a).comp_index i
  -- the bounded parameters
  set s : Fin 2 → κ → ℝ := fun a p ↦ θ p a / w p
  have hs : ∀ a p, ‖s a p‖ ≤ 1 := fun a p ↦ by
    simp only [s]
    rw [norm_div, Real.norm_of_nonneg (hw0 p).le, div_le_one (hw0 p)]
    refine (PiLp.norm_apply_le (θ p) a).trans ?_
    refine Real.le_sqrt_of_sq_le ?_
    linarith [hμ p]
  have hsC : ∀ a p, ‖(s a p : ℂ)‖ ≤ 1 := fun a p ↦ by rw [Complex.norm_real]; exact hs a p
  have hm : ∀ p, ‖μ p / w p ^ 2‖ ≤ 1 := fun p ↦ by
    rw [Real.norm_of_nonneg (div_nonneg (hμ p) (sq_nonneg _)), div_le_one (by have := hw0 p; positivity),
      hwsq]
    linarith [sq_nonneg ‖θ p‖]
  -- the normalized symbol and its inverse
  set r : κ → E2 → ℝ := fun p z ↦
    ∑ a, ∑ b, (s a p * s b p) * lapCoeff2 (β (i p)) x₀ a b z + -(μ p / w p ^ 2)
  have hrW : ∀ N, WBd lam N 0 (fun _ ↦ K) r := fun N ↦ by
    refine WBd.add hl (WBd.sum hl _ fun a ↦ WBd.sum hl _ fun b ↦ ?_)
      (WBd.const hl _ (C := 1) fun p ↦ by rw [norm_neg]; exact hm p)
    refine (WBd.const hl _ (C := 1) (c := fun p ↦ s a p * s b p) fun p ↦ ?_).bilinear hl
      (ContinuousLinearMap.mul ℝ ℝ) (hb2 a b N)
    rw [norm_mul]
    exact mul_le_one₀ (hs a p) (norm_nonneg _) (hs b p)
  have hreq : ∀ p z, covSq (β (i p)) x₀ (θ p) z - μ p = w p ^ 2 * r p z := fun p z ↦ by
    have := (hw0 p).ne'
    simp only [covSq, r, s, Fin.sum_univ_two]
    field_simp
    ring
  have hr0 : ∀ p, ∀ z ∈ K, c₀ ≤ |r p z| := fun p z hz ↦ by
    have h1 := hsep p z hz
    change c₀ * (1 + ‖θ p‖ ^ 2 + μ p) ≤ |covSq (β (i p)) x₀ (θ p) z - μ p| at h1
    have h2 : 0 < w p ^ 2 := pow_pos (hw0 p) 2
    rw [hreq, ← hwsq, abs_mul, abs_of_pos h2, mul_comm] at h1
    exact le_of_mul_le_mul_left h1 h2
  obtain ⟨M, hM⟩ : ∃ M, ∀ p, ∀ z ∈ K, |r p z| ≤ M := by
    obtain ⟨C, hC⟩ := (hrW 0).2 0 le_rfl
    exact ⟨C, fun p z hz ↦ by simpa using hC p z hz⟩
  have hqW : ∀ N, WBd lam N 0 (fun _ ↦ K) fun p z ↦ (r p z)⁻¹ := fun N ↦
    (hrW N).fixed_comp hl (Φ := fun t : ℝ ↦ t⁻¹) (U := {0}ᶜ) isOpen_compl_singleton
      (contDiffOn_inv ℝ) (K := Metric.closedBall 0 M ∩ {t | c₀ ≤ |t|})
      ((isCompact_closedBall 0 M).inter_right (isClosed_le continuous_const continuous_abs))
      (fun t ht h0 ↦ by
        have h1 : c₀ ≤ |t| := ht.2
        rw [mem_singleton_iff.1 h0, abs_zero] at h1
        linarith)
      fun p z hz ↦ ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hM p z hz, hr0 p z hz⟩
  -- the amplitude `u = c / r`
  set u : κ → E2 → ℂ := fun p z ↦ ((r p z)⁻¹ : ℝ) * c p z
  have hu : Amp lam K u := hc.mulR hl hqW
  set D : Fin 2 → κ → E2 → ℂ := fun j p z ↦ ((lam p)⁻¹ : ℝ) * pd j (u p) z
  have hD : ∀ j, Amp lam K (D j) := fun j ↦ hu.pd hl j
  set DD : Fin 2 → Fin 2 → κ → E2 → ℂ := fun a b p z ↦ ((lam p)⁻¹ : ℝ) * pd a (D b p) z
  have hDD : ∀ a b, Amp lam K (DD a b) := fun a b ↦ (hD b).pd hl a
  have hli : ∀ p, ‖(((lam p)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := fun p ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hl0 p).le)]
    exact inv_le_one_of_one_le₀ (hl p)
  have ht2 : ∀ p, ‖((h (i p) ^ (1 - σ) / w p : ℝ) : ℂ)‖ ≤ 1 := fun p ↦ by
    have h1 : h (i p) ^ (1 - σ) ≤ 1 := Real.rpow_le_one (hh p).1.le (hh p).2 (by linarith)
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (hh p).1.le _)
      (hw0 p).le), div_le_one (hw0 p)]
    exact h1.trans (hw1 p)
  have ht3 : ∀ p, ‖((h (i p) / w p : ℝ) : ℂ)‖ ≤ 1 := fun p ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hh p).1.le (hw0 p).le),
      div_le_one (hw0 p)]
    exact (hh p).2.trans (hw1 p)
  set c' : κ → E2 → ℂ := fun p z ↦
    Complex.I * (∑ a, ∑ b, (lapCoeff2 (β (i p)) x₀ a b z : ℂ) * (s a p * D b p z + s b p * D a p z)) +
      Complex.I * ((((lam p)⁻¹ : ℝ) : ℂ) *
        ∑ a, (lapCoeff1 (β (i p)) x₀ a z : ℂ) * (s a p * u p z)) +
      (((h (i p) ^ (1 - σ) / w p : ℝ) : ℂ) *
        (∑ a, ∑ b, (lapCoeff2 (β (i p)) x₀ a b z : ℂ) * DD a b p z) +
      ((h (i p) / w p : ℝ) : ℂ) * ∑ a, (lapCoeff1 (β (i p)) x₀ a z : ℂ) * D a p z)
  have hI : ∀ _ : κ, ‖Complex.I‖ ≤ 1 := fun _ ↦ by simp
  have hc' : Amp lam K c' := by
    refine Amp.add hl (Amp.add hl ?_ ?_) (Amp.add hl ?_ ?_)
    · exact (Amp.sum hl fun a ↦ Amp.sum hl fun b ↦ (((hD b).const_mul hl (hsC a)).add hl
        ((hD a).const_mul hl (hsC b))).mulR hl (hb2 a b)).const_mul hl hI
    · exact ((Amp.sum hl fun a ↦ (hu.const_mul hl (hsC a)).mulR hl (hb1 a)).const_mul hl
        hli).const_mul hl hI
    · exact (Amp.sum hl fun a ↦ Amp.sum hl fun b ↦ (hDD a b).mulR hl (hb2 a b)).const_mul hl ht2
    · exact (Amp.sum hl fun a ↦ (hD a).mulR hl (hb1 a)).const_mul hl ht3
  refine ⟨c', hc', fun p ↦ ?_⟩
  -- the identity at one parameter
  set g := β (i p)
  set η := h (i p)
  have hη : 0 < η := (hh p).1
  have hw := hw0 p
  have hL := hl0 p
  have hρ : η ^ (1 - σ) = η * lam p := by
    simp only [lam]
    rw [sub_eq_add_neg, Real.rpow_add hη, Real.rpow_one]
  set ρ : ℝ := η ^ (1 - σ) / w p with hρdef
  set v : E2 → ℂ := fun z ↦ (((w p ^ 2)⁻¹ : ℝ) : ℂ) * u p z
  have hus := hu.contDiff p
  have huc := hu.hasCompactSupport hK p
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul hus
  have hvs : tsupport v ⊆ tsupport (u p) := tsupport_mul_subset_right
  have hvc : HasCompactSupport v := huc.of_isClosed_subset (isClosed_tsupport _) hvs
  have key := eigCoeff_wave_eq g x₀ hη.ne' (θ p) hv hvc ((hvs.trans (hu.supp p)).trans hKt) (k p)
  have hpt : ∀ z, ((covSq g x₀ (θ p) z - η ^ 2 * eigenvalue g (k p) : ℝ) : ℂ) * v z +
      waveOp g x₀ η (θ p) v z = c p z + -(ρ : ℂ) * c' p z := by
    intro z
    have e1 : ((covSq g x₀ (θ p) z - η ^ 2 * eigenvalue g (k p) : ℝ) : ℂ) * v z = c p z := by
      by_cases hz : z ∈ K
      · have h1 : r p z ≠ 0 := fun h0 ↦ by
          have := hr0 p z hz
          rw [h0, abs_zero] at this; linarith
        have h2 : covSq g x₀ (θ p) z - η ^ 2 * eigenvalue g (k p) = w p ^ 2 * r p z := hreq p z
        rw [h2]
        simp only [v, u]
        rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have h3 : w p ^ 2 * r p z * (w p ^ 2)⁻¹ * (r p z)⁻¹ = 1 := by field_simp
        rw [h3, Complex.ofReal_one, one_mul]
      · have h0 : c p z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hc.supp p h)
        simp only [v, u, h0, mul_zero]
    have hLc : (lam p : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hwc : (w p : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    have hθ : ∀ a, (θ p a : ℂ) = w p * s a p := fun a ↦ by
      simp only [s]; push_cast; field_simp
    have hd1 : ∀ a, pd a v z = ((w p ^ 2)⁻¹ : ℝ) * (lam p * D a p z) := fun a ↦ by
      have h1 : pd a v z = (((w p ^ 2)⁻¹ : ℝ) : ℂ) * pd a (u p) z := by
        have := pd_const_mul_add (((w p ^ 2)⁻¹ : ℝ) : ℂ) hus
          (contDiff_const (c := (0 : ℂ))) a z
        simp only [add_zero] at this
        rw [this]; simp [pd]
      rw [h1]
      simp only [D]
      push_cast
      field_simp
    have hd2 : ∀ a b, pd a (pd b v) z = ((w p ^ 2)⁻¹ : ℝ) * (lam p ^ 2 * DD a b p z) := fun a b ↦ by
      have h0 : pd b v = fun z ↦ (((w p ^ 2)⁻¹ * lam p : ℝ) : ℂ) * D b p z + 0 := by
        funext y
        have h1 : pd b v y = (((w p ^ 2)⁻¹ : ℝ) : ℂ) * pd b (u p) y := by
          have := pd_const_mul_add (((w p ^ 2)⁻¹ : ℝ) : ℂ) hus
            (contDiff_const (c := (0 : ℂ))) b y
          simp only [add_zero] at this
          rw [this]; simp [pd]
        rw [h1]
        simp only [D]
        push_cast
        field_simp
        simp
      rw [h0, pd_const_mul_add _ ((hD b).contDiff p) contDiff_const]
      simp only [DD]
      push_cast
      field_simp
      simp [pd]
    rw [e1]
    congr 1
    have hg' : β (i p) = g := rfl
    have hη' : h (i p) = η := rfl
    simp only [waveOp, hd1, hd2, hθ, c', v, hρdef, hg', hη', hρ, Fin.sum_univ_two]
    push_cast
    field_simp
    ring
  simp only [hpt, mul_add] at key
  have hcont : ∀ {d : κ → E2 → ℂ}, Amp lam K d → Continuous fun x : WithMetric g ↦
      chartFn x₀ (fun z ↦ phase η (θ p) z * d p z) x.ofWithMetric * (eigenfunction g (k p) x : ℂ) :=
    fun {d} hd ↦ by
      have hs := tsupport_phase_mul_subset η (θ p) (d p)
      have h1 := contMDiff_chartFn (x₀ := x₀) ((contDiff_phase η (θ p)).mul (hd.contDiff p))
        ((hd.hasCompactSupport hK p).of_isClosed_subset (isClosed_tsupport _) hs)
        ((hs.trans (hd.supp p)).trans hKt)
      exact (h1.continuous.comp WithMetric.continuous_ofWithMetric).mul
        (Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn (k p)).contMDiff.continuous)
  have hint : ∀ {f : WithMetric g → ℂ}, Continuous f → Integrable f (vol g) := fun hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : ∀ x : WithMetric g, chartFn x₀ (fun z ↦ phase η (θ p) z * c p z +
      phase η (θ p) z * (-(ρ : ℂ) * c' p z)) x.ofWithMetric * (eigenfunction g (k p) x : ℂ) =
        chartFn x₀ (fun z ↦ phase η (θ p) z * c p z) x.ofWithMetric * (eigenfunction g (k p) x : ℂ) -
          ρ * (chartFn x₀ (fun z ↦ phase η (θ p) z * c' p z) x.ofWithMetric *
            (eigenfunction g (k p) x : ℂ)) := fun x ↦ by
    by_cases hx : x.ofWithMetric ∈ (chartAt E2 x₀).source
    · simp only [chartFn, indicator_of_mem hx, Function.comp_apply]; ring
    · simp only [chartFn, indicator_of_notMem hx]; ring
  rw [eigCoeff] at key
  simp only [h2] at key
  rw [integral_sub (hint (hcont hc)) ((hint (hcont hc')).const_mul _), integral_const_mul,
    sub_eq_zero] at key
  exact key

/-- **Decay of the coefficients of plane waves on eigenfunctions.** If
`| |θ|²_z - μ | ≥ c₀ (1 + |θ|² + μ)` on `K` with `μ = h² λ_k`, then the coefficient on `e_k` of the
plane wave with an amplitude supported in `K` is at most
`C (h^{1-σ} (1 + |θ|² + μ)^{-1/2})^n`, uniformly in the parameters. -/
theorem exists_eigCoeff_wave_le (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hβ : IsBackground σ β h)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {i : κ → ι} {θ : κ → E2}
    {k : κ → ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsep : ∀ p, ∀ z ∈ K, c₀ * (1 + ‖θ p‖ ^ 2 + h (i p) ^ 2 * eigenvalue (β (i p)) (k p)) ≤
      |covSq (β (i p)) x₀ (θ p) z - h (i p) ^ 2 * eigenvalue (β (i p)) (k p)|)
    {c : κ → E2 → ℂ} (hc : Amp (fun p ↦ h (i p) ^ (-σ)) K c) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ p,
      ‖eigCoeff (β (i p)) (chartFn x₀ fun z ↦ phase (h (i p)) (θ p) z * c p z) (k p)‖ ≤
        C * (h (i p) ^ (1 - σ) /
          waveWeight (θ p) (h (i p) ^ 2 * eigenvalue (β (i p)) (k p))) ^ n := by
  have hstep : ∃ c' : κ → E2 → ℂ, Amp (fun p ↦ h (i p) ^ (-σ)) K c' ∧ ∀ p,
      eigCoeff (β (i p)) (chartFn x₀ fun z ↦ phase (h (i p)) (θ p) z * c p z) (k p) =
        (((h (i p) ^ (1 - σ) /
          waveWeight (θ p) (h (i p) ^ 2 * eigenvalue (β (i p)) (k p))) ^ n : ℝ) : ℂ) *
        eigCoeff (β (i p)) (chartFn x₀ fun z ↦ phase (h (i p)) (θ p) z * c' p z) (k p) := by
    induction n with
    | zero => exact ⟨c, hc, fun p ↦ by simp⟩
    | succ n ih =>
      obtain ⟨c₁, hc₁, h1⟩ := ih
      obtain ⟨c₂, hc₂, h2⟩ := exists_waveStep hσ hσ1 hβ hK hKt hc₀ hsep hc₁
      refine ⟨c₂, hc₂, fun p ↦ ?_⟩
      rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, pow_succ (_ / _) n]
  obtain ⟨c', hc', h1⟩ := hstep
  obtain ⟨C, hC0, hC⟩ := hc'.exists_bound
  obtain ⟨V, hV⟩ := hβ.exists_area_le
  refine ⟨C * ((|V| + 1) / 2), by positivity, fun p ↦ ?_⟩
  set g := β (i p)
  have hw : 0 ≤ (h (i p) ^ (1 - σ) /
      waveWeight (θ p) (h (i p) ^ 2 * eigenvalue g (k p))) ^ n :=
    pow_nonneg (div_nonneg (Real.rpow_nonneg (hβ.1 (i p)).1.le _) (Real.sqrt_nonneg _)) _
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hw
  have he : Continuous fun x : WithMetric g ↦ eigenfunction g (k p) x :=
    ((eigenbasis g).eigenfn (k p)).contMDiff.continuous
  calc ‖eigCoeff g (chartFn x₀ fun z ↦ phase (h (i p)) (θ p) z * c' p z) (k p)‖
      ≤ ∫ x, C * |eigenfunction g (k p) x| ∂(vol g) := by
        refine norm_integral_le_of_norm_le ((he.abs.const_mul C).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right (norm_chartFn_le hC0 (fun z ↦ ?_) _) (abs_nonneg _)
        rw [norm_mul, norm_phase, one_mul]
        exact hC p z
    _ = C * ∫ x, |eigenfunction g (k p) x| ∂(vol g) := integral_const_mul _ _
    _ ≤ C * ((|V| + 1) / 2) := by
        gcongr
        refine (integral_abs_eigenfunction_le g (k p)).trans ?_
        have := (hV (i p)).trans (le_abs_self V)
        linarith

end Step

end HearSurface
