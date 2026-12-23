module

public import Solution.HearSurface.Kernels.PropODE

/-!
# Uniform bounds for the approximate propagator

* `exists_errorCoeff_bound`: the coefficients of the error in the heat equation are bounded by powers of
  `h^{-1}` along a family with the bounds (16).
* `exists_waveError_bound`: the error `waveError` of the approximate propagator is `O(h^P)` for small times,
  if the number `J` of terms is large.
* `exists_eigCoeff_decay`: `C^{2M}` bounds of a family of kernels give the decay `(1 + λ_l)^{-M}` of
  their coefficients on the eigenfunctions.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **The coefficients of the error in the heat equation along a family.** The Laplacian of
`ψ(d(x, y)) U_j(x, y)` and the coefficient `heatErrorCoeff` are `O(h^{-2σJ - 2})` for `j ≤ J`. -/
theorem exists_errorCoeff_bound {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (J : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∀ r₀, IsJetRadius σ n β h r₀ → ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
        ∀ j ≤ J, ∀ (y : X) (x : WithMetric (β i)),
          |negLapAt (β i) (cutTransportR (β i) ψ j y) x| ≤ C * (h i ^ (-(2 * σ * J)) * (h i)⁻¹ ^ 2) ∧
          |heatErrorCoeff (β i) ψ j y x| ≤ C * (h i ^ (-(2 * σ * J)) * (h i)⁻¹ ^ 2) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨2 + 2 * J + 4, fun {ι} β h hb r₀ hrad ψ hψ ↦ ?_⟩
  obtain ⟨hr₀, hinj, hjet⟩ := hrad
  replace hjet := hjet J 2 le_rfl
  obtain ⟨hh, A, c, hc, hell, hbd⟩ := hb
  obtain ⟨C, hC1, hC⟩ := exists_jetBound_lapCoeff_of_bounds hσ0 hσ1 hh hc hell hbd
    (a := 0) (by omega)
  obtain ⟨-, hψone, r, hr, hψ0⟩ := id hψ
  have hjet' : ∀ pq : A.ι × A.ι, ∃ C : ℝ, ∀ i, ∀ q ∈ A.K pq.1 ×ˢ A.K pq.2,
      inCharts₂ (A.pt pq.1) (A.pt pq.2) (gdist (β i)) q < r₀ →
      (∀ j ≤ J, JetBound 2 (inCharts₂ (A.pt pq.1) (A.pt pq.2) (transportX (β i) j)) q
        (C * h i ^ (-(2 * σ * j))) (h i ^ (-σ))) ∧
      JetBound 2 (inCharts₂ (A.pt pq.1) (A.pt pq.2) fun x y ↦ gdist (β i) x y ^ 2) q C
        (h i ^ (-σ)) := fun pq ↦
    hjet _ _ _ ((A.isCompact_K pq.1).prod (A.isCompact_K pq.2))
      (prod_mono (A.K_subset pq.1) (A.K_subset pq.2))
  choose D₀ hD₀ using hjet'
  set D₁ : ℝ := 1 + ∑ pq, |D₀ pq| with hD₁
  have hD₁1 : 1 ≤ D₁ := le_add_of_nonneg_right (by positivity)
  have hD₁0 : 0 ≤ D₁ := zero_le_one.trans hD₁1
  have hD₀1 : ∀ pq, D₀ pq ≤ D₁ := fun pq ↦ by
    have := Finset.single_le_sum (f := fun pq ↦ |D₀ pq|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ pq)
    exact (le_abs_self _).trans (this.trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_norm_iteratedFDeriv_le_of_isCompact isOpen_univ
    (contDiff_comp_sqrt hψ.1 hψone).contDiffOn (isCompact_Icc (a := (0 : ℝ)) (b := r₀ ^ 2))
    (subset_univ _) 2
  set E : ℝ := (2 : ℕ).factorial * Cψ * D₁ ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  set D : ℝ := 2 ^ 2 * (E * D₁) with hD
  have hD0 : 0 ≤ D := by positivity
  set B : ℝ := 6 * (2 ^ 0 * (C * D)) with hB
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hB0 : 0 ≤ B := by positivity
  set B' : ℝ := 6 * (2 ^ 0 * (C * (2 ^ 2 * (D * D₁)))) with hB'
  have hB'0 : 0 ≤ B' := by positivity
  refine ⟨B + ((J + 1) * D + (D₁ * B + B')), by positivity, fun i j hj y x ↦ ?_⟩
  have hhi := hh i
  set N := (h i)⁻¹ with hN
  have hN1 : 1 ≤ N := (one_le_inv₀ hhi.1).2 hhi.2
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hσN : h i ^ (-σ) ≤ N := by
    rw [hN, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hhi.1 hhi.2 (by linarith)
  have hσN0 : 0 ≤ h i ^ (-σ) := Real.rpow_nonneg hhi.1.le _
  set H := h i ^ (-(2 * σ * J)) with hH
  have hH0 : 0 ≤ H := Real.rpow_nonneg hhi.1.le _
  have hψi : IsCutoff (injRad (β i)) ψ := hψ.mono (hinj i)
  have hP : 0 ≤ H * N ^ 2 := by positivity
  obtain ⟨p, hxp, hxK⟩ := A.covers x.ofWithMetric
  obtain ⟨q, hyq, hyK⟩ := A.covers y
  set zx := extChartAt (𝓡 2) (A.pt p) x.ofWithMetric with hzx
  set wy := extChartAt (𝓡 2) (A.pt q) y with hwy
  have hzK : zx ∈ A.K p := interior_subset hxK
  have hzt := A.K_subset p hzK
  have hxz : WithMetric.toWithMetric (β i) ((extChartAt (𝓡 2) (A.pt p)).symm zx) = x := by
    rw [hzx, PartialEquiv.left_inv _ hxp]
  have hyw : (extChartAt (𝓡 2) (A.pt q)).symm wy = y := PartialEquiv.left_inv _ hyq
  obtain ⟨hC2, hC1'⟩ := hC i p zx hzK N le_rfl
  by_cases hdr : gdist (β i) x.ofWithMetric y ≤ r
  · have hdr' : inCharts₂ (A.pt p) (A.pt q) (gdist (β i)) (zx, wy) < r₀ := by
      simp only [inCharts₂]
      rw [hzx, PartialEquiv.left_inv _ hxp, hyw]
      exact hdr.trans_lt hr
    obtain ⟨hU, hd⟩ := hD₀ (p, q) i (zx, wy) ⟨hzK, interior_subset hyK⟩ hdr'
    have hd1 : JetBound 2 (inChartW (β i) (A.pt p) (distSq (β i) y)) zx D₁ N := by
      have h1 := hd.slice.mono le_rfl (hD₀1 (p, q)) hσN0 hσN
      simp only [inCharts₂] at h1
      rw [hyw] at h1
      exact h1
    have hψd : JetBound 2 (fun w ↦ ψ (gdist (β i)
        ((extChartAt (𝓡 2) (A.pt p)).symm w) y)) zx E N := by
      have hmem : inChartW (β i) (A.pt p) (distSq (β i) y) zx ∈ Icc (0 : ℝ) (r₀ ^ 2) := by
        have h0 := gdist_nonneg (β i) x.ofWithMetric y
        have h2 : inChartW (β i) (A.pt p) (distSq (β i) y) zx =
            gdist (β i) x.ofWithMetric y ^ 2 := by
          rw [inChartW, hxz]; rfl
        rw [h2]
        exact ⟨sq_nonneg _, pow_le_pow_left₀ h0 (hdr.trans hr.le) 2⟩
      have h1 := (JetBound.comp ((contDiff_infty.1 (contDiff_comp_sqrt hψ.1 hψone) _).contDiffAt)
        (fun k hk ↦ hCψ k hk _ hmem) hd1 hN0 hD₁1).absorb hD₁1 hN0
      refine h1.congr (Eventually.of_forall fun w ↦ ?_)
      change _ = ψ (Real.sqrt (gdist (β i) _ y ^ 2))
      rw [Real.sqrt_sq (gdist_nonneg _ _ _)]
    have hcj : JetBound 2 (inChartW (β i) (A.pt p) (cutTransportR (β i) ψ j y)) zx (D * H) N := by
      have h1 : JetBound 2 (fun w ↦ transportX (β i) j
          ((extChartAt (𝓡 2) (A.pt p)).symm w) y) zx (D₁ * H) N := by
        have h2 : D₀ (p, q) * h i ^ (-(2 * σ * j)) ≤ D₁ * H := by
          refine mul_le_mul (hD₀1 _) ?_ (Real.rpow_nonneg hhi.1.le _) hD₁0
          refine Real.rpow_le_rpow_of_exponent_ge hhi.1 hhi.2 ?_
          have : (j : ℝ) ≤ J := by exact_mod_cast hj
          have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * σ)
          linarith
        have h1 := (hU j hj).slice.mono le_rfl h2 hσN0 hσN
        simp only [inCharts₂] at h1
        rw [hyw] at h1
        exact h1
      exact (hψd.mul hN0 h1).mono le_rfl (le_of_eq (by rw [hD]; ring)) hN0 le_rfl
    have hval : ∀ F : WithMetric (β i) → ℝ, inChartW (β i) (A.pt p) F zx = F x := fun F ↦ by
      rw [inChartW, hxz]
    have k1 := (jetBound_laplaceBeltrami (contMDiff_cutTransportR (β i) hψi j y) hzt hN1 hC2 hC1'
      hcj).norm_le
    have k2 := (jetBound_laplaceBeltrami (contMDiff_cutTransportR_mul_distSq (β i) hψi j y) hzt hN1
      hC2 hC1' (hcj.mul hN0 hd1)).norm_le
    have k3 := hcj.norm_le
    have k4 := hd1.norm_le
    rw [hval, Real.norm_eq_abs] at k1 k2 k3 k4
    have e1 : |negLapAt (β i) (cutTransportR (β i) ψ j y) x| ≤ B * (H * N ^ 2) := by
      rw [negLapAt, abs_neg]
      exact k1.trans (le_of_eq (by rw [hB]; ring))
    have e2 : |negLapAt (β i) (fun x' ↦ cutTransportR (β i) ψ j y x' * distSq (β i) y x') x| ≤
        B' * (H * N ^ 2) := by
      rw [negLapAt, abs_neg]
      exact k2.trans (le_of_eq (by rw [hB']; ring))
    have e3 : |cutTransportR (β i) ψ j y x| ≤ D * (H * N ^ 2) :=
      k3.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hH0 (one_le_pow₀ hN1)) hD0)
    have hj1 : |(j : ℝ) - 1| ≤ J + 1 := by
      have : (j : ℝ) ≤ J := by exact_mod_cast hj
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      exact abs_le.2 ⟨by linarith, by linarith⟩
    constructor
    · refine e1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hP)
    · rw [heatErrorCoeff]
      have e4 : |distSq (β i) y x * negLapAt (β i) (cutTransportR (β i) ψ j y) x| ≤
          D₁ * (B * (H * N ^ 2)) := by
        rw [abs_mul]; gcongr
      have e5 : |((j : ℝ) - 1) * cutTransportR (β i) ψ j y x| ≤ (J + 1) * (D * (H * N ^ 2)) := by
        rw [abs_mul]; gcongr
      have e6 := abs_sub (distSq (β i) y x * negLapAt (β i) (cutTransportR (β i) ψ j y) x)
        (negLapAt (β i) (fun x' ↦ cutTransportR (β i) ψ j y x' * distSq (β i) y x') x)
      have e7 := abs_add_le (((j : ℝ) - 1) * cutTransportR (β i) ψ j y x)
        ((distSq (β i) y x * negLapAt (β i) (cutTransportR (β i) ψ j y) x -
          negLapAt (β i) (fun x' ↦ cutTransportR (β i) ψ j y x' * distSq (β i) y x') x) / 4)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at e7
      have e8 : 0 ≤ B * (H * N ^ 2) := by positivity
      have e9 := abs_nonneg (distSq (β i) y x * negLapAt (β i) (cutTransportR (β i) ψ j y) x -
          negLapAt (β i) (fun x' ↦ cutTransportR (β i) ψ j y x' * distSq (β i) y x') x)
      have e10 : (B + ((J + 1) * D + (D₁ * B + B'))) * (H * N ^ 2) = B * (H * N ^ 2) +
          (J + 1) * (D * (H * N ^ 2)) + D₁ * (B * (H * N ^ 2)) + B' * (H * N ^ 2) := by ring
      rw [e10]
      linarith
  · push Not at hdr
    have hdc : Continuous fun x : WithMetric (β i) ↦ gdist (β i) x.ofWithMetric y :=
      (continuous_gdist (β i)).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
    have hO : IsOpen {x : WithMetric (β i) | r < gdist (β i) x.ofWithMetric y} :=
      isOpen_lt continuous_const hdc
    have hev : cutTransportR (β i) ψ j y =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hO.mem_nhds hdr] with x'' hx''
      simp [cutTransportR, hψ0 _ (le_of_lt hx'')]
    have hL : ∀ {f : WithMetric (β i) → ℝ}, f =ᶠ[𝓝 x] (fun _ ↦ 0) →
        negLapAt (β i) f x = 0 := fun hf ↦ by
      rw [negLapAt, ← laplaceBeltrami_congr_of_eventuallyEq (𝓡 2) contMDiffAt_const hf.symm,
        laplaceBeltrami_const, neg_zero]
    have hL2 : negLapAt (β i) (fun x'' ↦ cutTransportR (β i) ψ j y x'' *
        distSq (β i) y x'') x = 0 := hL (hev.mono fun x'' h ↦ by
      change cutTransportR (β i) ψ j y x'' * distSq (β i) y x'' = 0
      rw [h, zero_mul])
    have hnn : 0 ≤ (B + ((J + 1) * D + (D₁ * B + B'))) * (H * N ^ 2) := by positivity
    constructor
    · rw [hL hev, abs_zero]; exact hnn
    · rw [heatErrorCoeff, hL hev, hL2, hev.self_of_nhds]
      simpa using hnn

/-- **The time of the propagator expansion** for multipliers supported in `[0, R]` and cutoffs that are one
on `[0, ε)`. For `|t| ≤ propTime R ε` the geodesic flow moves points by at most `2 |t| √R < ε`. -/
def propTime (R ε : ℝ) : ℝ := min 1 (ε / 2 / (4 * (1 + |R|)))

theorem propTime_pos (R : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < propTime R ε :=
  lt_min one_pos (by positivity)

/-- **The error of the approximate propagator** (Step 4 of the proof of Lemma 23). For `J ≥ J₀(P)` it is
`O(h^P)`, uniformly for `|s| ≤ propTime R ε₀`, if the cutoff is one on `[0, ε₀)`. -/
theorem exists_waveError_bound {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (P : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∀ r₀, IsJetRadius σ n β h r₀ → ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ →
        ∀ ε₀ > 0, (∀ d, |d| < ε₀ → ψ d = 1) → ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ Ξ w : ℝ → ℂ, IsTestFnBelow R Ξ →
          IsLaplaceWeight Ξ w → (Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ J * ‖w ξ‖) → ∀ B : ℝ,
          (∀ l ≤ b, ∀ x, 0 ≤ x → ‖iteratedDeriv l Ξ x‖ ≤ B) → ∫ ξ, ‖w ξ‖ ≤ B →
          ∀ s, |s| ≤ propTime R ε₀ → ∀ x y : X,
            ‖waveError (β i) ψ J (h i ^ 2) (fun ξ ↦ w (ξ + s / h i)) x y‖ ≤ C * (h i ^ P * B) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : 5 * σ ≤ 2 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨5 * (P + 4), fun J hJ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_errorCoeff_bound (X := X) hσ J
  set M : ℕ := P + J + 6 with hM
  refine ⟨4 * M + 22 + J, n, fun {ι} β h hb r₀ hrad ψ hψ ε₀ hε₀ hψ1 ↦ ?_⟩
  obtain ⟨A, hA0, hA⟩ := hn β h hb r₀ hrad ψ hψ
  have hinj := hrad.2.1
  set ε := ε₀ / 2 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_crude_euclidKr_propFn R J
  choose C₂ hC₂0 hC₂ using fun j ↦ exists_decay_euclidKr_propFn R hε M j
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_decay_lapG_one R hε M
  set S : ℝ := C₃ + ∑ j ∈ Finset.range (J + 1), C₂ j with hS
  have hSs : 0 ≤ ∑ j ∈ Finset.range (J + 1), C₂ j := Finset.sum_nonneg fun j _ ↦ hC₂0 j
  have hS0 : 0 ≤ S := by positivity
  refine ⟨A * C₁ + (J + 1) * (5 * (A * S)), by positivity,
    fun i Ξ w hΞ hw hint B hB hwB s hs x y ↦ ?_⟩
  have hs1 := hs.trans (min_le_left _ _)
  have hs2 := hs.trans (min_le_right _ _)
  have hh := hb.1 i
  have hh0 := hh.1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0 le_rfl)
  have hψi := hψ.mono (hinj i)
  have hw' := hw.propFn (h i) s
  have hint' := integrable_translate hw.1 hint (s / h i)
  have hPB : 0 ≤ h i ^ P * B := by positivity
  set H := h i ^ (-(2 * σ * J)) with hH
  have hH0 : 0 ≤ H := Real.rpow_nonneg hh0.le _
  by_cases hd : gdist (β i) x y < ε₀
  · rw [waveError_eq_of_gdist_lt (β i) hψi hψ1 hw' hint' hh0 hd, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    have k1 := (hA i J le_rfl y (toW (β i) x)).1
    have k2 := hC₁ Ξ hΞ B (fun l hl ↦ hB l (by omega)) (h i) s (gdist (β i) x y) hh hs1
    have k3 : H * h i ^ J ≤ h i ^ (P + 4) := by
      rw [hH, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hh0]
      refine Real.rpow_le_rpow_of_exponent_ge hh0 hh.2 ?_
      have h1 : (5 * (P + 4) : ℝ) ≤ J := by exact_mod_cast hJ
      have h2 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      push_cast
      nlinarith
    calc _ ≤ h i ^ 2 * (A * (H * (h i)⁻¹ ^ 2)) * (C₁ * (h i ^ J * (h i ^ 4)⁻¹ * B)) := by gcongr
      _ = A * C₁ * ((H * h i ^ J) * (h i ^ 4)⁻¹ * B) := by field_simp
      _ ≤ A * C₁ * (h i ^ (P + 4) * (h i ^ 4)⁻¹ * B) := by gcongr
      _ = A * C₁ * (h i ^ P * B) := by rw [pow_add]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hPB
  · push Not at hd
    have hd2 : 2 * ε ≤ gdist (β i) x y := by rw [hεdef]; linarith
    have hd1 : ε ≤ gdist (β i) x y := by linarith
    have hpM : h i ^ M * (h i ^ 4)⁻¹ = h i ^ (P + J + 2) := by
      rw [hM, show P + J + 6 = (P + J + 2) + 4 by ring, pow_add _ (P + J + 2)]
      field_simp
    have hpM2 : h i ^ M ≤ h i ^ (P + J + 2) := pow_le_pow_of_le_one hh0.le hh.2 (by omega)
    have k0 : H ≤ (h i ^ J)⁻¹ := by
      rw [hH, ← Real.rpow_natCast, ← Real.rpow_neg hh0.le]
      refine Real.rpow_le_rpow_of_exponent_ge hh0 hh.2 ?_
      have h2 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      nlinarith
    have k1 := norm_waveError_le (β i) hψi hw' hint' hh x y
      (A := A * (H * (h i)⁻¹ ^ 2)) (Q := S * (h i ^ (P + J + 2) * B))
      (fun j hj ↦ (hA i j hj y _).1) (fun j hj ↦ (hA i j hj y _).2)
      (fun j hj ↦ by
        refine (hC₂ j Ξ hΞ B (fun l hl ↦ hB l (by omega)) (h i) s _ hh hs1 hs2 hd1).trans ?_
        rw [hpM]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (Finset.single_le_sum (f := C₂) (fun j _ ↦ hC₂0 j)
          (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))).trans (le_add_of_nonneg_left hC₃0))
      (by
        refine (hC₃ Ξ w hΞ hw (integrable_of_pow hw.1 hint) B (fun l hl ↦ hB l (by omega)) hwB (h i) s
          _ hh hs1 hs2 hd2).trans ?_
        have : C₃ ≤ S := le_add_of_nonneg_right hSs
        gcongr)
    refine k1.trans ?_
    calc _ ≤ (J + 1) * (5 * (A * ((h i ^ J)⁻¹ * (h i)⁻¹ ^ 2) * (S * (h i ^ (P + J + 2) * B)))) := by
          gcongr
      _ = (J + 1) * (5 * (A * S)) * (h i ^ P * B) := by
          rw [pow_add, pow_add]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hPB

/-! ### The decay of the coefficients -/

/-- A kernel that is smooth in charts is smooth in the first variable. -/
theorem contMDiff_left_of_inCharts₂ (g : Metric X) {f : X → X → ℂ}
    (hf : ∀ x₀ y₀ : X, ContDiffOn ℝ ∞ (inCharts₂ x₀ y₀ f)
      ((extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target)) (y : X) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : WithMetric g ↦ f x.ofWithMetric y := by
  have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : X ↦ f x y := fun x ↦ by
    have hy := mem_extChartAt_target (I := 𝓡 2) y
    have hx := mem_extChartAt_target (I := 𝓡 2) x
    have h2 : ContDiffAt ℝ ∞ (fun z ↦ inCharts₂ x y f (z, extChartAt (𝓡 2) y y))
        (extChartAt (𝓡 2) x x) :=
      ((hf x y).contDiffAt (((isOpen_extChartAt_target x).prod (isOpen_extChartAt_target y)).mem_nhds
        ⟨hx, hy⟩)).comp (extChartAt (𝓡 2) x x) (contDiffAt_id.prodMk contDiffAt_const)
    have h3 := h2.contMDiffAt.comp x (contMDiffAt_extChartAt (I := 𝓡 2) (x := x) (n := ∞))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) x] with x' hx'
    simp only [Function.comp_apply, inCharts₂]
    rw [PartialEquiv.left_inv _ hx', extChartAt_to_inv]
  exact h1.comp WithMetric.contMDiff_ofWithMetric

/-- **The decay of the coefficients.** `C^{2M}` bounds of a family of kernels give the factor
`(1 + λ_l)^{-M}` in the coefficients on the eigenfunctions. -/
theorem exists_eigCoeff_decay {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (M : ℕ) {ι κ : Type}
    {β : ι → Metric X} {h : ι → ℝ} (hb : HasBounds16 σ (2 * M + 1 : ℕ) β h) (e : κ → ι)
    {f : κ → X → X → ℂ} {B : κ → ℝ} (hB : ∀ k, 0 ≤ B k)
    (hs : ∀ k (x₀ y₀ : X), ContDiffOn ℝ ∞ (inCharts₂ x₀ y₀ (f k))
      ((extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target))
    (hf : CkBound₂ (2 * M) f B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k (y : X) (l : ℕ), ‖eigCoeff (β (e k)) (fun x ↦ f k x y) l‖ ≤
      C * ((h (e k))⁻¹ ^ (2 * M) * B k) * (1 + eigenvalue (β (e k)) l)⁻¹ ^ M := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨V, hV⟩ := hb.exists_area_le
  obtain ⟨hh, A, c, hc, hell, hbd⟩ := hb
  obtain ⟨C, hC1, hC⟩ := exists_jetBound_lapCoeff_of_bounds hσ0 hσ1 hh hc hell hbd
    (a := 2 * M) le_rfl
  have hjet' : ∀ pq : A.ι × A.ι, ∃ C : ℝ, ∀ k, ∀ q ∈ A.K pq.1 ×ˢ A.K pq.2, ∀ j ≤ 2 * M,
      ‖iteratedFDeriv ℝ j (inCharts₂ (A.pt pq.1) (A.pt pq.2) (f k)) q‖ ≤ C * B k := fun pq ↦
    hf _ _ _ ((A.isCompact_K pq.1).prod (A.isCompact_K pq.2))
      (prod_mono (A.K_subset pq.1) (A.K_subset pq.2))
  choose D₀ hD₀ using hjet'
  set D₁ : ℝ := ∑ pq, |D₀ pq| with hD₁
  have hD₁0 : 0 ≤ D₁ := by positivity
  have hD₀1 : ∀ pq, D₀ pq ≤ D₁ := fun pq ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun pq ↦ |D₀ pq|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ pq))
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine ⟨(13 * 2 ^ (2 * M) * C) ^ M * D₁ * ((|V| + 1) / 2), by positivity, fun k y l ↦ ?_⟩
  set g := β (e k) with hg
  have hhi := hh (e k)
  set N := (h (e k))⁻¹ with hN
  have hN1 : 1 ≤ N := (one_le_inv₀ hhi.1).2 hhi.2
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hBk := hB k
  set F : WithMetric g → ℂ := fun x' ↦ f k x'.ofWithMetric y with hF_def
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ F := contMDiff_left_of_inCharts₂ g (hs k) y
  set Q : ℝ := (13 * 2 ^ (2 * M) * C) ^ M * D₁ * (N ^ (2 * M) * B k) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hsup : ∀ x, ‖(oneAddLapC g)^[M] F x‖ ≤ Q := fun x ↦ by
    obtain ⟨p, hxp, hxK⟩ := A.covers x.ofWithMetric
    obtain ⟨q, hyq, hyK⟩ := A.covers y
    set zx := extChartAt (𝓡 2) (A.pt p) x.ofWithMetric with hzx
    set wy := extChartAt (𝓡 2) (A.pt q) y with hwy
    have hzK : zx ∈ A.K p := interior_subset hxK
    have hwK : wy ∈ A.K q := interior_subset hyK
    have hzt := A.K_subset p hzK
    have hxz : WithMetric.toWithMetric g ((extChartAt (𝓡 2) (A.pt p)).symm zx) = x := by
      rw [hzx, PartialEquiv.left_inv _ hxp]
    have hyw : (extChartAt (𝓡 2) (A.pt q)).symm wy = y := PartialEquiv.left_inv _ hyq
    obtain ⟨hC2, hC1'⟩ := hC (e k) p zx hzK N le_rfl
    have hj : JetBound (2 * M) (inCharts₂ (A.pt p) (A.pt q) (f k)) (zx, wy) (D₁ * B k) N := by
      refine ⟨(((hs k _ _).contDiffAt (((isOpen_extChartAt_target _).prod
        (isOpen_extChartAt_target _)).mem_nhds ⟨hzt, A.K_subset q hwK⟩)).of_le
          (natCast_le_infty _)), fun j hj ↦ ?_⟩
      refine (hD₀ (p, q) k (zx, wy) ⟨hzK, hwK⟩ j hj).trans ?_
      calc _ ≤ D₁ * B k * 1 := by rw [mul_one]; gcongr; exact hD₀1 _
        _ ≤ _ := by gcongr; exact one_le_pow₀ hN1
    have hj' : JetBound (2 * M) (inChartW g (A.pt p) F) zx (D₁ * B k) N := by
      have h1 := hj.slice
      simp only [inCharts₂] at h1
      rw [hyw] at h1
      exact h1
    have hfin := norm_oneAddLapC_iterate_le hzt hN1 hC1 hC2 hC1' M le_rfl F _ hF hj'
    rw [inChartW, hxz] at hfin
    refine hfin.trans (le_of_eq ?_)
    rw [hQ, mul_pow _ (N ^ 2), ← pow_mul]; ring
  have hl := eigenvalue_nonneg g l
  have hl1 : (0 : ℝ) < 1 + eigenvalue g l := by linarith
  have hGreen := integral_oneAddLapC_iterate_mul_eigenfunction g hF M l
  have h0 : ((1 + eigenvalue g l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl1.ne'
  have hcoef : eigCoeff g (fun x ↦ f k x y) l = ((1 + eigenvalue g l : ℝ) : ℂ)⁻¹ ^ M *
      ∫ x, (oneAddLapC g)^[M] F x * (eigenfunction g l x : ℂ) ∂(vol g) := by
    rw [hGreen, ← mul_assoc, ← mul_pow]
    push_cast at h0 ⊢
    rw [inv_mul_cancel₀ h0, one_pow, one_mul]
    rfl
  have h2 := norm_eigCoeff_le_of_sup g l (F := fun x ↦ (oneAddLapC g)^[M] F (toW g x))
    fun x ↦ hsup _
  have h3 : ∫ x, |eigenfunction g l x| ∂(vol g) ≤ (|V| + 1) / 2 :=
    (integral_abs_eigenfunction_le g l).trans (by linarith [hV (e k), le_abs_self V])
  have h4 : ‖∫ x, (oneAddLapC g)^[M] F x * (eigenfunction g l x : ℂ) ∂(vol g)‖ ≤
      Q * ((|V| + 1) / 2) := h2.trans (mul_le_mul_of_nonneg_left h3 hQ0)
  rw [hcoef, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hl1.le]
  calc _ ≤ (1 + eigenvalue g l)⁻¹ ^ M * (Q * ((|V| + 1) / 2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [hQ]; ring

end HearSurface
