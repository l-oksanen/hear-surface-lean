module

public import Solution.HearSurface.Wave.Defs
public import Solution.HearSurface.Wave.Localization
public import Solution.HearSurface.Wave.PositiveTimes

/-!
# §8 A wave around a triangle

This module states the results of §8 of the paper: the wave measurement (36), **Proposition 35**
(wave measurement) and **Lemmas 36–39**, and derives from Proposition 35 the wave forms that
Proposition 10 requires (`exists_waveForms`).

* §8.1: the test function `F_h(μ) = h^{1/2} ω(√μ) e^{-iT√μ/h}` of (36) (`waveFn`), the wave
  measurement `𝒮(β) = 𝒯_{F_h}(β) = 4π h² Tr F_h(P)` (`waveMeas`), its polarized Taylor
  coefficients `𝒮^{[k]}` (`traceForm β h (waveFn t h) k`), the estimates of Proposition 35
  (`IsWaveMeasurement`) and **Proposition 35** (`prop35_wave_measurement`).
* §8.2: the internal cutoff `Ξ` (`IsInternalCutoff`), the time cutoff `χ_T` (`IsTimeCutoff`),
  the coefficients `𝒮_Ξ^{[k]}` with the internal cutoffs (`cutTraceForm`), the kernels `K_t` of
  `Ξ(P) e^{-itP/h}` (`propKernel`), the cyclic integrals (37) (`cycleIntegral`, `cycleJ`), the
  density (38) (`waveDensity`) and **Lemma 36** (`lemma36_integral_rep`).
* §8.3: the phase `Φ` in a chart (`pathPhase`), stationary configurations
  (`IsStationary`) and **Lemma 37** (`lemma37_stationary_paths`).
* §8.4: the localized kernels `𝒦_{k,h}` (`locKernel`), the forms `ℬ_{k,h}` (`locForm`), the
  properties of the cutoffs (`IsWaveCutoffs`) and **Lemma 38** (`lemma38_localization`).
* §8.5: the amplitudes `A_{k,h}`, `A_{k,0}` (`ampA`, `ampA0`) and **Lemma 39**
  (`lemma39_positive_times`).
* §8.6: the amplitudes (40) of the wave form (`ampB0`, `ampBh`, `waveAmp`) and the proof of
  Proposition 35 from Lemmas 36–39 (`prop35_wave_measurement`).

## Conventions

* `ofL2 η u` is the a.e. representative of `u ∈ L²(S, dA_η)`, read on `S` with complex values;
  the polarized coefficients `traceForm` act on functions, through multiplication operators, so
  they depend only on the a.e. class. The paper extends `𝒮^{[2]}` to `L²` arguments by density
  (Lemma 27); here the quadratic bound (item 2 of Proposition 35) is stated for essentially
  bounded arguments, which is the statement before the density argument.
* A family `β = β_h` is a function `β : ι → Metric S` with scales `h : ι → ℝ`, as in
  `Solution.HearSurface.Kernels`. A constant "independent of `M`, for `h` sufficiently small at
  each `M`" is formalized with a **stepped family** (`IsSteppedFamily`): the index type carries a
  step map `s : ι → κ` (the value of `M`), the whole family satisfies finitely many bounds (16)
  with `σ = 0`, and each step satisfies all of (16). The constant is chosen for the whole family;
  the bound on `h` is chosen at each step.
* A triangle (or a closed path of `k` edges) is a map `x : Fin k → S`; the vertex before `x j` is
  `x (prevIdx j)`, so that `x₀ = x_k` in the paper's indexing.
* Polarized forms with one bounded argument `w` first and further `L²` arguments `v` use
  `Fin.cons w (ofL2 β ∘ v)`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### §8.4 Localization and §8.5 Evaluation at fixed vertices -/

section Evaluation

/-- **Lemma 39** (contribution of the positive times). The cutoffs of Lemma 38 can be chosen so
that the amplitudes `A_{k,h}` satisfy in addition the estimates of Lemma 39
(`IsPositiveTimes`). The statement repeats the choice of Lemma 38, since Lemma 39 concerns its
cutoffs. -/
theorem lemma39_positive_times (β₀ : Metric S) :
    ∃ T₀ > 0, ∀ wt : WaveTest, wt.T < T₀ → ∀ Ξ χT : ℝ → ℝ, IsInternalCutoff Ξ →
      IsTimeCutoff wt.T χT → ∃ D : LocData S,
        IsLocalization β₀ wt Ξ χT D ∧ IsPositiveTimes wt Ξ χT D := by
  obtain ⟨A, -⟩ := exists_waveAtlas β₀ one_pos
  obtain ⟨T₁, hT₁, hloc⟩ := A.exists_localization
  have hA := A.pos
  -- the distance cutoff equals one up to half of the radius of the atlas
  obtain ⟨ψ, hψ, hψ1⟩ : ∃ ψ : ℝ → ℝ, IsCutoff A.r₀ ψ ∧ ∀ d ∈ Icc 0 (A.r₀ / 2), ψ d = 1 := by
    let f : ContDiffBump (0 : ℝ) := ⟨A.r₀ / 2, 3 * A.r₀ / 4, by positivity, by linarith⟩
    refine ⟨f, ⟨f.contDiff, f.eventuallyEq_one, 3 * A.r₀ / 4, by linarith, fun d hd ↦ ?_⟩,
      fun d hd ↦ f.one_of_mem_closedBall ?_⟩
    · have hd0 : 0 ≤ d := le_trans (by positivity) hd
      exact f.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg hd0] using hd)
    · simpa [Real.dist_eq, abs_of_nonneg hd.1] using hd.2
  obtain ⟨t₀, ht₀, hexp⟩ := A.propagator_expansion hψ 36
  refine ⟨min T₁ (min t₀ 1 / 2), lt_min hT₁ (half_pos (lt_min ht₀ one_pos)),
    fun wt hT Ξ χT hΞ hχ ↦ ?_⟩
  obtain ⟨D, -, hDA, hDρ, hD⟩ := hloc wt (hT.trans_le (min_le_left _ _)) Ξ χT hΞ hχ univ
    (@univ_mem _ (@nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀))
  have hT2 : 2 * wt.T < min t₀ 1 := by linarith [hT.trans_le (min_le_right _ _)]
  have hc := hD.cutoffs
  obtain ⟨δ₂, hδ₂, hm₂⟩ := hc.margin₂
  obtain ⟨δ₃, hδ₃, hm₃⟩ := hc.margin₃
  rw [hDρ] at hm₂ hm₃
  refine ⟨D, hD, fun σ hσ ι β h hβ hb m ↦ ?_, fun σ hσ ι β h hβ hb m ↦ ?_, fun β h hβ hb ↦ ?_⟩
  · exact A.exists_iteratedDeriv_ampDiff_le hψ hψ1 hexp wt hT2 hχ hΞ hc.smooth_ν hc.mem_Icc_ν
      hc.hasCompactSupport_ν hc.tsupport_ν (fun i ↦ hDA (hβ i)) hc.symm₂.mem_Icc hδ₂
      (fun i ↦ hm₂ _ (hβ i)) (fun i ↦ hc.nu_one₂ _ (hβ i)) hσ hb m
  · exact A.exists_iteratedDeriv_ampDiff_le hψ hψ1 hexp wt hT2 hχ hΞ hc.smooth_ν hc.mem_Icc_ν
      hc.hasCompactSupport_ν hc.tsupport_ν (fun i ↦ hDA (hβ i)) hc.symm₃.mem_Icc hδ₃
      (fun i ↦ hm₃ _ (hβ i)) (fun i ↦ hc.nu_one₃ _ (hβ i)) hσ hb m
  · exact A.unifChartBound_ampDiff hψ hψ1 hexp wt hT2 hχ hΞ hc.smooth_ν hc.mem_Icc_ν
      hc.hasCompactSupport_ν hc.tsupport_ν (fun i ↦ hDA (hβ i)) hδ₃ hc.symm₃.smooth
      (fun i ↦ hm₃ _ (hβ i)) (fun i ↦ hc.nu_one₃ _ (hβ i)) hb

/-- **Lemma 38** (localization of the wave coefficients). There is `T₀ > 0`, depending only on
`β₀` (§8.2), such that for every wave test with `T < T₀` and the cutoffs `Ξ, χ_T` of §8.2 one can
choose a `C²` neighborhood `𝒰`, a number `0 < ε ≤ 1/10` and cutoffs `ζ₂, ζ₃, ν` with the
properties of items 1–4 (`IsLocalization`). The cutoffs of `lemma39_positive_times` have these
properties. -/
theorem lemma38_localization (β₀ : Metric S) :
    ∃ T₀ > 0, ∀ wt : WaveTest, wt.T < T₀ → ∀ Ξ χT : ℝ → ℝ, IsInternalCutoff Ξ →
      IsTimeCutoff wt.T χT → ∃ D : LocData S, IsLocalization β₀ wt Ξ χT D := by
  obtain ⟨T₀, hT₀, h⟩ := lemma39_positive_times β₀
  exact ⟨T₀, hT₀, fun wt hT Ξ χT hΞ hχ ↦ (h wt hT Ξ χT hΞ hχ).imp fun _ hD ↦ hD.1⟩

end Evaluation

/-! ### §8.6 Proof of Proposition 35 -/

section Proof

/-- The factor `r^{9/2}` of (40), extended smoothly to all of `ℝ`: it is
`φ(r) r^{9/2}` with a smooth transition `φ` from `0` on `r ≤ 1/4` to `1` on `r ≥ 1/2`, so it equals
`r^{9/2}` near `closure ℛ ⊆ [1/2, ∞)` and vanishes for `r ≤ 1/4`. -/
def rPow92 (r : ℝ) : ℝ :=
  Real.smoothTransition (4 * r - 1) * r ^ (9 / 2 : ℝ)

/-- **The leading amplitude (40)** for one ordering of the vertices:
`B₀ = -(2iTc³/3) ζ χ_T(𝒫) r^{9/2} ∏_j U₀(x_j, x_{j-1}) / √d_j`, so that `A_{3,0} = ω(r) B₀`.
The factor `r^{9/2}` is extended smoothly from a neighborhood of `closure ℛ` (`rPow92`), since
the amplitudes are smooth on `ℝ × S³` (see `Solution.HearSurface.Comparison`). -/
def ampB0 (wt : WaveTest) (χT : ℝ → ℝ) (ζ : (Fin 3 → S) → ℝ) (β : Metric S) (r : ℝ)
    (x : Fin 3 → S) : ℂ :=
  -(2 * Complex.I * wt.T * edgeConst ^ 3 / 3) * ζ x * χT (pathLen β x) *
    (rPow92 r : ℂ) *
    ∏ j, (transportX β 0 (x j) (x (prevIdx j)) / Real.sqrt (edgeLen β x j) : ℂ)

/-- **The amplitude `B_h`** of §8.6 for one ordering:
`B_h = (h³ e^{-ir(𝒫-T)/h} 𝒦_{3,h} - ω(r) B₀) / h = (A_{3,h} - A_{3,0}) / h`. -/
def ampBh (wt : WaveTest) (χT Ξ ν : ℝ → ℝ) (ζ : (Fin 3 → S) → ℝ) (β : Metric S) (h r : ℝ)
    (x : Fin 3 → S) : ℂ :=
  ((h : ℂ) ^ 3 * Complex.exp (-(Complex.I * r * (pathLen β x - wt.T) / h)) *
      locKernel wt χT Ξ ν ζ β h r x - wt.weight r * ampB0 wt χT ζ β r x) / h

/-- **The amplitudes of the wave form** `𝒲^β_{T,ω} = ℬ_{3,h}`: the amplitudes `B₀, B_h` averaged
over the six orderings of the vertices. -/
def waveAmp (wt : WaveTest) (χT Ξ : ℝ → ℝ) (D : LocData S) (β : Metric S) : WaveAmplitude S where
  B0 q := (6 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 3), ampB0 wt χT D.ζ₃ β q.1 (q.2 ∘ σ)
  Bh h q := (6 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 3), ampBh wt χT Ξ D.ν D.ζ₃ β h q.1 (q.2 ∘ σ)

/-- The averaged amplitudes are symmetric. -/
theorem waveAmp_isSymm (wt : WaveTest) (χT Ξ : ℝ → ℝ) (D : LocData S) (β : Metric S) :
    (waveAmp wt χT Ξ D β).IsSymm := by
  intro σ r x
  refine ⟨?_, fun h ↦ ?_⟩ <;> simp only [waveAmp] <;> congr 1 <;>
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ ↦ by simp [Function.comp_assoc])


/-- The points of `ℛ` exceed `1/2`. -/
theorem half_lt_of_mem_waveR {r : ℝ} (hr : r ∈ waveR) : 1 / 2 < r := by
  have h3 : √3 < 1.9 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3' : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have : 1 / 1.9 < 1 / √3 := one_div_lt_one_div_of_lt h3' h3
  have := hr.1
  norm_num at *
  linarith

/-- The factor `r^{9/2}` of (40) is nonnegative. -/
theorem rPow92_nonneg (r : ℝ) : 0 ≤ rPow92 r := by
  rcases le_or_gt (4 * r - 1) 0 with h | h
  · simp [rPow92, Real.smoothTransition.zero_of_nonpos h]
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.rpow_nonneg (by linarith) _)

/-- The factor `r^{9/2}` of (40) is positive on `ℛ`. -/
theorem rPow92_pos {r : ℝ} (hr : r ∈ waveR) : 0 < rPow92 r := by
  have h := half_lt_of_mem_waveR hr
  rw [rPow92, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  exact Real.rpow_pos_of_pos (by linarith) _

/-- `r^{9/2} = r⁴ √r` on `[1/2, ∞)`. -/
theorem rPow92_eq {r : ℝ} (hr : 1 / 2 ≤ r) : rPow92 r = r ^ 4 * Real.sqrt r := by
  rw [rPow92, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    show (9 / 2 : ℝ) = (4 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by linarith),
    Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- The leading amplitude of Lemma 39 for `k = 3` is `ω(r) B₀`. -/
theorem weight_mul_ampB0 (wt : WaveTest) (χT : ℝ → ℝ) (ζ : (Fin 3 → S) → ℝ) (β : Metric S)
    (r : ℝ) (x : Fin 3 → S) :
    (wt.weight r : ℂ) * ampB0 wt χT ζ β r x = ampA0 wt χT ζ β r x := by
  by_cases hw : wt.weight r = 0
  · simp [ampA0, hw]
  have hr : r ∈ waveR := wt.tsupport_subset (subset_tsupport _ hw)
  have hr2 := half_lt_of_mem_waveR hr
  have hr0 : 0 ≤ r := by linarith
  have hsq : ∀ j, Real.sqrt (r * edgeLen β x j) = Real.sqrt r * Real.sqrt (edgeLen β x j) :=
    fun j ↦ Real.sqrt_mul hr0 _
  have hs0 : (Real.sqrt r : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by linarith : 0 < r)).ne'
  have hrs : (r : ℂ) = (Real.sqrt r : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr0]
  simp only [ampA0, ampB0, rPow92_eq hr2.le, hsq, Fin.prod_univ_three]
  push_cast
  rw [hrs]
  generalize (Real.sqrt r : ℂ) = s at hs0
  simp only [div_eq_mul_inv, mul_inv]
  generalize ((Real.sqrt (edgeLen β x 0) : ℝ) : ℂ)⁻¹ = d0
  generalize ((Real.sqrt (edgeLen β x 1) : ℝ) : ℂ)⁻¹ = d1
  generalize ((Real.sqrt (edgeLen β x 2) : ℝ) : ℂ)⁻¹ = d2
  simp only [neg_sq, Complex.I_sq]
  generalize ((wt.weight r : ℝ) : ℂ) = w
  generalize ((wt.T : ℝ) : ℂ) = T
  generalize ((ζ x : ℝ) : ℂ) = z
  generalize ((χT (pathLen β x) : ℝ) : ℂ) = χ
  generalize ((transportX β 0 (x 0) (x (prevIdx 0)) : ℝ) : ℂ) = U0
  generalize ((transportX β 0 (x 1) (x (prevIdx 1)) : ℝ) : ℂ) = U1
  generalize ((transportX β 0 (x 2) (x (prevIdx 2)) : ℝ) : ℂ) = U2
  generalize edgeConst = c
  have hs : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
  generalize s⁻¹ = t at hs
  linear_combination (2 / 3 * Complex.I * T * c ^ 3 * w * z * χ * U0 * U1 * U2 * d0 * d1 * d2 *
    s ^ 9 * (s ^ 2 * t ^ 2 + s * t + 1)) * hs

/-- **`B_h = (A_{3,h} - A_{3,0}) / h`** for one ordering. -/
theorem ampBh_eq (wt : WaveTest) (χT Ξ ν : ℝ → ℝ) (ζ : (Fin 3 → S) → ℝ) (β : Metric S)
    (h r : ℝ) (x : Fin 3 → S) :
    ampBh wt χT Ξ ν ζ β h r x =
      (ampA wt χT Ξ ν ζ β h r x - ampA0 wt χT ζ β r x) / h := by
  rw [ampBh, ampA, ← weight_mul_ampB0]
  norm_num


/-- `U₀ ≥ 0` everywhere. -/
theorem transportX_zero_nonneg (g : Metric S) (x y : S) : 0 ≤ transportX g 0 x y := by
  simp only [transportX, transportCoeff]
  exact Real.rpow_nonneg (Real.sqrt_nonneg _) _

/-- For a closed path of three edges, the total length is the perimeter. -/
theorem pathLen_eq_perim (η : Metric S) (x : Fin 3 → S) : pathLen η x = perim η x := by
  have h0 : prevIdx (0 : Fin 3) = 2 := rfl
  have h1 : prevIdx (1 : Fin 3) = 0 := rfl
  have h2 : prevIdx (2 : Fin 3) = 1 := rfl
  simp only [pathLen, edgeLen, Fin.sum_univ_three, h0, h1, h2, perim, perimeter]
  rw [gdist_comm η (x 0) (x 2), gdist_comm η (x 1) (x 0), gdist_comm η (x 2) (x 1)]
  ring

/-- The total length of a closed path is continuous in the vertices. -/
theorem continuous_pathLen (η : Metric S) {k : ℕ} : Continuous (pathLen η (k := k)) :=
  continuous_finsetSum _ fun j _ ↦ by
    have : Continuous ((fun p : S × S ↦ gdist η p.1 p.2) ∘
        fun a : Fin k → S ↦ (a j, a (prevIdx j))) :=
      (continuous_gdist (g := η)).comp ((continuous_apply j).prodMk (continuous_apply _))
    exact this

/-- The map `(r, x) ↦ (r, x ∘ σ)` of `ℝ × S³` is smooth. -/
theorem contMDiff_permAmp (σ : Equiv.Perm (Fin 3)) :
    ContMDiff ampModel ampModel ∞ (fun q : ℝ × (Fin 3 → S) ↦ (q.1, q.2 ∘ σ)) :=
  contMDiff_fst.prodMk (contMDiff_pi_iff.2 fun j ↦ (contMDiff_apply (i := σ j)).comp contMDiff_snd)

/-- An edge length is continuous in the vertices. -/
theorem continuous_edgeLen (η : Metric S) {k : ℕ} (j : Fin k) :
    Continuous fun x : Fin k → S ↦ edgeLen η x j := by
  have : Continuous ((fun p : S × S ↦ gdist η p.1 p.2) ∘
      fun a : Fin k → S ↦ (a j, a (prevIdx j))) :=
    (continuous_gdist (g := η)).comp ((continuous_apply j).prodMk (continuous_apply _))
  exact this

/-- An edge length is smooth at closed paths whose edge `j` has a length in `(0, inj)`. -/
theorem contMDiffAt_edgeLen (η : Metric S) {k : ℕ} (j : Fin k) {x : Fin k → S}
    (h0 : 0 < edgeLen η x j) (h1 : edgeLen η x j < injRad η) :
    ContMDiffAt (powModel k) 𝓘(ℝ) ∞ (fun x : Fin k → S ↦ edgeLen η x j) x := by
  have hne : x j ≠ x (prevIdx j) := by
    intro h
    simp [edgeLen, h] at h0
  have hp : ContMDiff (powModel k) ((𝓡 2).prod (𝓡 2)) ∞
      (fun x : Fin k → S ↦ (x j, x (prevIdx j))) :=
    (contMDiff_apply (i := j)).prodMk (contMDiff_apply (i := prevIdx j))
  have h := ContMDiffAt.comp (g := fun z : S × S ↦ gdist η z.1 z.2)
    (f := fun x : Fin k → S ↦ (x j, x (prevIdx j))) x (contMDiffAt_gdist η hne h1) hp.contMDiffAt
  exact h


/-- **Smoothness of the leading amplitude** (40) for one ordering. On a neighborhood of
`supp ζ₃` the sides have lengths in `(0, ρ) ⊆ (0, inj/2)`, where the distance and `U₀` are smooth
by the geodesic equation and (17); `rPow92` and `χ_T` are smooth, and the factor `ζ₃` vanishes
off its support. -/
theorem contMDiff_ampB0 (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hχ : IsTimeCutoff wt.T χT) {D : LocData S} (hD : IsLocalization β₀ wt Ξ χT D)
    {η : Metric S} (hη : η ∈ D.U) :
    ContMDiff ampModel 𝓘(ℝ, ℂ) ∞ fun q : ℝ × (Fin 3 → S) ↦ ampB0 wt χT D.ζ₃ η q.1 q.2 := by
  obtain ⟨δ, hδ, hm⟩ := hD.cutoffs.margin₃
  have hinj := hD.ρ_le_injRad η hη
  have hρ := hD.ρ_pos
  intro q
  by_cases hq : q.2 ∈ tsupport D.ζ₃
  · have he : ∀ j, 0 < edgeLen η q.2 j ∧ edgeLen η q.2 j < injRad η := fun j ↦ by
      have := hm η hη q.2 hq j
      constructor <;> linarith
    have hsnd : ContMDiff ampModel (powModel 3) ∞ (fun q : ℝ × (Fin 3 → S) ↦ q.2) :=
      contMDiff_snd
    have hE : ∀ j, ContMDiffAt ampModel 𝓘(ℝ) ∞ (fun q : ℝ × (Fin 3 → S) ↦ edgeLen η q.2 j) q :=
      fun j ↦ ContMDiffAt.comp (g := fun x : Fin 3 → S ↦ edgeLen η x j) q
        (contMDiffAt_edgeLen η j (he j).1 (he j).2) hsnd.contMDiffAt
    have hζ : ContMDiffAt ampModel 𝓘(ℝ) ∞ (fun q : ℝ × (Fin 3 → S) ↦ D.ζ₃ q.2) q :=
      (hD.cutoffs.symm₃.smooth.comp hsnd).contMDiffAt
    have hL : ContMDiffAt ampModel 𝓘(ℝ) ∞ (fun q : ℝ × (Fin 3 → S) ↦ pathLen η q.2) q := by
      have := contMDiffAt_finsetSum (t := Finset.univ) (fun j _ ↦ hE j)
      simpa [pathLen] using this
    have hχL : ContMDiffAt ampModel 𝓘(ℝ) ∞ (fun q : ℝ × (Fin 3 → S) ↦ χT (pathLen η q.2)) q :=
      hχ.smooth.contMDiff.contMDiffAt.comp q hL
    have hR : ContMDiffAt ampModel 𝓘(ℝ) ∞ (fun q : ℝ × (Fin 3 → S) ↦ rPow92 q.1) q :=
      (contDiff_smoothTransition_mul_rpow.contMDiff.comp contMDiff_fst).contMDiffAt
    have hU : ∀ j, ContMDiffAt ampModel 𝓘(ℝ) ∞ (fun q : ℝ × (Fin 3 → S) ↦
        transportX η 0 (q.2 j) (q.2 (prevIdx j)) * (Real.sqrt (edgeLen η q.2 j))⁻¹) q := by
      intro j
      have hp : ContMDiff ampModel ((𝓡 2).prod (𝓡 2)) ∞
          (fun q : ℝ × (Fin 3 → S) ↦ (q.2 j, q.2 (prevIdx j))) :=
        ((contMDiff_apply (i := j)).comp hsnd).prodMk ((contMDiff_apply (i := prevIdx j)).comp hsnd)
      have h1 : ContMDiffAt ampModel 𝓘(ℝ) ∞
          (fun q : ℝ × (Fin 3 → S) ↦ transportX η 0 (q.2 j) (q.2 (prevIdx j))) q :=
        ContMDiffAt.comp (g := fun z : S × S ↦ transportX η 0 z.1 z.2)
          (f := fun q : ℝ × (Fin 3 → S) ↦ (q.2 j, q.2 (prevIdx j))) q
          (contMDiffAt_transportX_zero η (he j).2) hp.contMDiffAt
      have hs : ContDiffAt ℝ ∞ (fun e : ℝ ↦ (Real.sqrt e)⁻¹) (edgeLen η q.2 j) :=
        (Real.contDiffAt_sqrt (he j).1.ne').inv (Real.sqrt_pos.2 (he j).1).ne'
      have h2 : ContMDiffAt ampModel 𝓘(ℝ) ∞
          (fun q : ℝ × (Fin 3 → S) ↦ (Real.sqrt (edgeLen η q.2 j))⁻¹) q :=
        ContDiffAt.comp_contMDiffAt (g := fun e : ℝ ↦ (Real.sqrt e)⁻¹)
          (f := fun q : ℝ × (Fin 3 → S) ↦ edgeLen η q.2 j) hs (hE j)
      exact h1.mul h2
    have hP := contMDiffAt_finsetProd (t := Finset.univ) (fun j _ ↦ hU j)
    have hreal := ((hζ.mul hχL).mul hR).mul hP
    have hall := ((ContinuousLinearMap.mul ℝ ℂ (-(2 * Complex.I * wt.T * edgeConst ^ 3 / 3))).comp
      Complex.ofRealCLM).contDiff.contMDiff.contMDiffAt.comp q hreal
    refine hall.congr_of_eventuallyEq (Eventually.of_forall fun q' ↦ ?_)
    simp only [ampB0, div_eq_mul_inv, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply, Pi.mul_apply]
    push_cast
    ring
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have ho : IsOpen {q : ℝ × (Fin 3 → S) | q.2 ∉ tsupport D.ζ₃} :=
      (isClosed_tsupport _).isOpen_compl.preimage continuous_snd
    filter_upwards [ho.mem_nhds hq] with q' hq'
    simp [ampB0, image_eq_zero_of_notMem_tsupport hq']

/-- **Smoothness of the amplitude `B_h`** for one ordering and every `h`. For `h ≠ 0` the kernel
`K_t(x, y)` of `Ξ(P) e^{-itP/h}` is a finite spectral sum (`Ξ` has compact support), smooth in
`(t, x, y)`; the integral over the compact support of `∏ ν(t_j)` is smooth in `(r, x)`; and the
phase `e^{-ir(𝒫-T)/h}` is smooth on a neighborhood of `supp ζ₃`, off which `𝒦_{3,h}` vanishes.
For `h = 0` the amplitude is `0` by the convention `z / 0 = 0`. -/
theorem contMDiff_ampBh (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hΞ : IsInternalCutoff Ξ) (hχ : IsTimeCutoff wt.T χT) {D : LocData S}
    (hD : IsLocalization β₀ wt Ξ χT D) {η : Metric S} (hη : η ∈ D.U) (h : ℝ) :
    ContMDiff ampModel 𝓘(ℝ, ℂ) ∞ fun q : ℝ × (Fin 3 → S) ↦
      ampBh wt χT Ξ D.ν D.ζ₃ η h q.1 q.2 := by
  by_cases h0 : h = 0
  · simp only [ampBh, h0, Complex.ofReal_zero, div_zero]
    exact contMDiff_const
  obtain ⟨δ, hδ, hm⟩ := hD.cutoffs.margin₃
  have hinj := hD.ρ_le_injRad η hη
  have hρ := hD.ρ_pos
  have hLk := contMDiff_locKernel (k := 3) wt hΞ hχ hD.cutoffs.smooth_ν
    hD.cutoffs.hasCompactSupport_ν hD.cutoffs.symm₃.smooth η h0
  -- the phase times the kernel
  have hEL : ContMDiff ampModel 𝓘(ℝ, ℂ) ∞ fun q : ℝ × (Fin 3 → S) ↦
      Complex.exp (-(Complex.I * q.1 * (pathLen η q.2 - wt.T) / h)) *
        locKernel wt χT Ξ D.ν D.ζ₃ η h q.1 q.2 := by
    intro q
    by_cases hq : q.2 ∈ tsupport D.ζ₃
    · have he : ∀ j, 0 < edgeLen η q.2 j ∧ edgeLen η q.2 j < injRad η := fun j ↦ by
        have := hm η hη q.2 hq j
        constructor <;> linarith
      have hsnd : ContMDiff ampModel (powModel 3) ∞ (fun q : ℝ × (Fin 3 → S) ↦ q.2) :=
        contMDiff_snd
      have hE : ∀ j, ContMDiffAt ampModel 𝓘(ℝ) ∞
          (fun q : ℝ × (Fin 3 → S) ↦ edgeLen η q.2 j) q :=
        fun j ↦ ContMDiffAt.comp (g := fun x : Fin 3 → S ↦ edgeLen η x j) q
          (contMDiffAt_edgeLen η j (he j).1 (he j).2) hsnd.contMDiffAt
      have hL : ContMDiffAt ampModel 𝓘(ℝ) ∞ (fun q : ℝ × (Fin 3 → S) ↦ pathLen η q.2) q := by
        have := contMDiffAt_finsetSum (t := Finset.univ) (fun j _ ↦ hE j)
        simpa [pathLen] using this
      have hr : ContMDiffAt ampModel 𝓘(ℝ) ∞ (fun q : ℝ × (Fin 3 → S) ↦ q.1) q :=
        contMDiff_fst.contMDiffAt
      have hphase : ContMDiffAt ampModel 𝓘(ℝ) ∞
          (fun q : ℝ × (Fin 3 → S) ↦ q.1 * (pathLen η q.2 - wt.T)) q :=
        hr.mul (hL.sub contMDiffAt_const)
      have hexp : ContDiff ℝ ∞ fun s : ℝ ↦ Complex.exp (-(Complex.I * s / h)) :=
        Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _).neg
      have h1 : ContMDiffAt ampModel 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × (Fin 3 → S) ↦
          Complex.exp (-(Complex.I * ((q.1 * (pathLen η q.2 - wt.T) : ℝ) : ℂ) / h))) q :=
        hexp.contMDiff.contMDiffAt.comp q hphase
      refine (h1.mulC (hLk q)).congr_of_eventuallyEq (Eventually.of_forall fun q' ↦ ?_)
      simp only
      push_cast
      ring_nf
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have ho : IsOpen {q : ℝ × (Fin 3 → S) | q.2 ∉ tsupport D.ζ₃} :=
        (isClosed_tsupport _).isOpen_compl.preimage continuous_snd
      filter_upwards [ho.mem_nhds hq] with q' hq'
      simp [locKernel, image_eq_zero_of_notMem_tsupport hq']
  have hw : ContMDiff ampModel 𝓘(ℝ, ℂ) ∞ fun q : ℝ × (Fin 3 → S) ↦ ((wt.weight q.1 : ℝ) : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp wt.smooth).contMDiff.comp contMDiff_fst
  have hB := contMDiff_ampB0 β₀ wt hχ hD hη
  have hall := ((contMDiff_const (c := (h : ℂ) ^ 3)).mulC hEL).sub (hw.mulC hB)
  have hdiv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ ↦ z / h :=
    contMDiff_iff_contDiff.2 (contDiff_id.div_const _)
  refine (hdiv.comp hall).congr fun q ↦ ?_
  simp only [ampBh, Function.comp_apply]
  ring

/-- The perimeter is half the sum of all the distances between the vertices. -/
theorem perim_eq_half_sum_wave (η : Metric S) (x : Fin 3 → S) :
    perim η x = (∑ i, ∑ j, gdist η (x i) (x j)) / 2 := by
  simp only [perim, perimeter, Fin.sum_univ_three, (gdist_eq_zero (g := η)).2 rfl]
  rw [gdist_comm η (x 1) (x 0), gdist_comm η (x 2) (x 0), gdist_comm η (x 2) (x 1)]
  ring

/-- The perimeter is invariant under permutations of the vertices. -/
theorem perim_comp_perm_wave (η : Metric S) (x : Fin 3 → S) (σ : Equiv.Perm (Fin 3)) :
    perim η (x ∘ σ) = perim η x := by
  rw [perim_eq_half_sum_wave, perim_eq_half_sum_wave]
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i ↦ ∑ j, gdist η (x i) (x (σ j)))]
  exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (fun j ↦ gdist η (x i) (x j))

/-- **The wave form is `ℬ_{3,h}`** (§8.6): the form with the amplitudes `waveAmp` is the localized
form `ℬ_{3,h}`. Indeed `ω B₀ + h B_h = h³ e^{-ir(𝒫-T)/h} 𝒦_{3,h}` for each ordering, so the kernel
(4) is the average over the orderings of `∫_ℛ 𝒦_{3,h}(r, x ∘ σ) dr`; the change of variables
`x ↦ x ∘ σ` in `S³` turns this average into the average over the orderings of the arguments.
Fubini's theorem and this change of variables use the integrability of the kernel against
`L²` arguments, which holds since the amplitudes of the metrics of `𝒰` are continuous. -/
theorem waveForm_waveAmp (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hΞ : IsInternalCutoff Ξ) (hχ : IsTimeCutoff wt.T χT) {D : LocData S}
    (hD : IsLocalization β₀ wt Ξ χT D) (β : Metric S) (hβ : β ∈ D.U) (h : ℝ)
    (hh : 0 < h) (v : Fin 3 → L2 β) :
    waveForm wt β (waveAmp wt χT Ξ D β) h v =
      locForm wt χT Ξ D.ν D.ζ₃ β h (fun j ↦ ofL2 β (v j)) := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set L : ℝ → (Fin 3 → S) → ℂ := fun r y ↦ locKernel wt χT Ξ D.ν D.ζ₃ β h r y with hLdef
  -- the localized kernel in terms of the amplitudes
  have hL : ∀ r y, L r y = ((h : ℂ) ^ 3)⁻¹ *
      Complex.exp (Complex.I * r * (pathLen β y - wt.T) / h) *
      (wt.weight r * ampB0 wt χT D.ζ₃ β r y + h * ampBh wt χT Ξ D.ν D.ζ₃ β h r y) := by
    intro r y
    have he : Complex.exp (Complex.I * r * (pathLen β y - wt.T) / h) *
        Complex.exp (-(Complex.I * r * (pathLen β y - wt.T) / h)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp only [ampBh, hLdef]
    field_simp
    linear_combination (-(L r y) * (h : ℂ) ^ 3) * he
  have hLc : Continuous fun q : ℝ × (Fin 3 → S) ↦ L q.1 q.2 := by
    have h1 := (contMDiff_ampB0 β₀ wt hχ hD hβ).continuous
    have h2 := (contMDiff_ampBh β₀ wt hΞ hχ hD hβ h).continuous
    have hw : Continuous wt.weight := wt.smooth.continuous
    have hpl := continuous_pathLen β (k := 3)
    simp only [hL]
    fun_prop
  set K : (Fin 3 → S) → ℂ := fun y ↦ ∫ r in waveR, L r y with hKdef
  have hKc : Continuous K := by
    have : K = fun y ↦ ∫ r in Icc (1 / √3 - 0.0025) (1 / √3 + 0.0025), L r y :=
      funext fun y ↦ integral_Icc_eq_integral_Ioo.symm
    rw [this]
    exact continuous_parametric_integral_of_continuous
      (f := fun (y : Fin 3 → S) (r : ℝ) ↦ L r y) (μ := volume)
      (show Continuous ((fun q : ℝ × (Fin 3 → S) ↦ L q.1 q.2) ∘ Prod.swap) from
        hLc.comp continuous_swap) isCompact_Icc
  have hLi : ∀ y, IntegrableOn (fun r ↦ L r y) waveR := fun y ↦
    ((hLc.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  -- the kernel (4) of the averaged amplitudes
  have hker : ∀ y : Fin 3 → S, waveKernel wt β (waveAmp wt χT Ξ D β) h y =
      (6 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 3), K (y ∘ σ) := by
    intro y
    have hint : ∀ r : ℝ, Complex.exp (Complex.I * r * (perim β y - wt.T) / h) *
        (wt.weight r * (waveAmp wt χT Ξ D β).B0 (r, y) +
          h * (waveAmp wt χT Ξ D β).Bh h (r, y)) =
        (h : ℂ) ^ 3 * ((6 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 3), L r (y ∘ σ)) := by
      intro r
      simp only [waveAmp, hL, pathLen_eq_perim, perim_comp_perm_wave, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      field_simp
    simp only [waveKernel, hint, MeasureTheory.integral_const_mul]
    rw [integral_finsetSum _ fun (σ : Equiv.Perm (Fin 3)) _ ↦ hLi (y ∘ σ)]
    field_simp
    rfl
  have : SecondCountableTopology (WithMetric β) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric β)
  set μ := Measure.pi fun _ : Fin 3 ↦ vol β with hμ
  set P : (Fin 3 → WithMetric β) → ℂ := fun x ↦ ∏ j, ((v j : WithMetric β → ℝ) (x j) : ℂ)
    with hPdef
  have hPi : Integrable P μ := by
    refine Integrable.fintype_prod (f := fun j (y : WithMetric β) ↦ ((v j : WithMetric β → ℝ) y : ℂ))
      fun j ↦ ?_
    exact ((Lp.memLp (v j)).integrable one_le_two).ofReal
  have hof : Continuous fun x : Fin 3 → WithMetric β ↦ fun j ↦ (x j).ofWithMetric :=
    continuous_pi fun j ↦ WithMetric.continuous_ofWithMetric.comp (continuous_apply j)
  obtain ⟨CK, hCK⟩ := (isCompact_univ.image hKc).isBounded.exists_norm_le
  have hKPi : ∀ σ : Equiv.Perm (Fin 3), Integrable (fun x : Fin 3 → WithMetric β ↦
      K ((fun j ↦ (x j).ofWithMetric) ∘ σ) * P x) μ := by
    intro σ
    refine hPi.bdd_mul (c := CK) ?_ (Eventually.of_forall fun x ↦ hCK _ ⟨_, mem_univ _, rfl⟩)
    have : Continuous fun x : Fin 3 → WithMetric β ↦ (fun j ↦ (x j).ofWithMetric) ∘ σ :=
      continuous_pi fun j ↦ (continuous_apply (σ j)).comp hof
    exact (hKc.comp this).aestronglyMeasurable
  -- the change of variables `x ↦ x ∘ σ` in `S³`
  have hsub : ∀ σ : Equiv.Perm (Fin 3), ∫ x, K ((fun j ↦ (x j).ofWithMetric) ∘ σ) * P x ∂μ =
      ∫ y, K (fun j ↦ (y j).ofWithMetric) *
        ∏ i, ((v (σ i) : WithMetric β → ℝ) (y i) : ℂ) ∂μ := by
    intro σ
    set e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ WithMetric β) σ.symm
    have he : ∀ x, e x = x ∘ σ := fun x ↦ funext fun j ↦ by
      have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 ↦ WithMetric β)
        σ.symm x (σ j)
      simpa using this
    have hmp : MeasurePreserving e μ μ :=
      measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ vol β) σ.symm
    rw [← hmp.integral_comp' (g := fun y ↦ K (fun j ↦ (y j).ofWithMetric) *
      ∏ i, ((v (σ i) : WithMetric β → ℝ) (y i) : ℂ))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [he, Function.comp_apply, hPdef]
    rw [Equiv.prod_comp σ (fun j ↦ ((v j : WithMetric β → ℝ) (x j) : ℂ))]
    rfl
  have hlhs : waveForm wt β (waveAmp wt χT Ξ D β) h v =
      ∫ x, (6 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 3),
        K ((fun j ↦ (x j).ofWithMetric) ∘ σ) * P x ∂μ := by
    simp only [waveForm, waveFormFn, hker, Finset.sum_mul, mul_assoc, hPdef]
    rfl
  rw [hlhs, integral_const_mul, integral_finsetSum _ fun σ _ ↦ hKPi σ]
  simp only [hsub, locForm, ofL2, WithMetric.toWithMetric_ofWithMetric, Nat.factorial]
  norm_num
  rfl

/-- The amplitudes of §8.6 vanish off `supp ζ₃`, since `ζ₃` is symmetric and both `B₀` and
`𝒦_{3,h}` carry the factor `ζ₃`. -/
theorem waveAmp_supportedIn (wt : WaveTest) (χT Ξ : ℝ → ℝ) (D : LocData S) (η : Metric S)
    (hζ : IsSymmCutoff D.ζ₃) : (waveAmp wt χT Ξ D η).SupportedIn (tsupport D.ζ₃) := by
  intro r x hx
  have hz : ∀ σ : Equiv.Perm (Fin 3), D.ζ₃ (x ∘ σ) = 0 := fun σ ↦ by
    rw [hζ.symm]
    exact image_eq_zero_of_notMem_tsupport hx
  refine ⟨?_, fun h ↦ ?_⟩ <;> simp [waveAmp, ampB0, ampBh, locKernel, hz]

/-- **Condition 1 following (4)** for the amplitudes of §8.6: they are smooth, supported in the
spatial region chosen in §8.4, and the `r`-support of `B_h` lies in `supp ω`. -/
theorem waveAmp_condition1 (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hΞ : IsInternalCutoff Ξ) (hχ : IsTimeCutoff wt.T χT) {D : LocData S}
    (hD : IsLocalization β₀ wt Ξ χT D) (hD' : IsPositiveTimes wt Ξ χT D) :
    (∀ η ∈ D.U, ContMDiff ampModel 𝓘(ℝ, ℂ) ∞ (waveAmp wt χT Ξ D η).B0 ∧
      ∀ h, ContMDiff ampModel 𝓘(ℝ, ℂ) ∞ ((waveAmp wt χT Ξ D η).Bh h)) ∧
    (∀ η ∈ D.U, ∃ K, IsCompact K ∧ ∃ c > 0, IsNondegCompact η K c ∧
      (waveAmp wt χT Ξ D η).SupportedIn K) ∧
    ∀ η ∈ D.U, ∀ h r x, r ∉ tsupport wt.weight → (waveAmp wt χT Ξ D η).Bh h (r, x) = 0 := by
  have hlin : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ ↦ (6 : ℂ)⁻¹ * z :=
    contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id)
  refine ⟨fun η hη ↦ ⟨?_, fun h ↦ ?_⟩, fun η hη ↦ ?_, fun η hη h r x hr ↦ ?_⟩
  · exact hlin.comp (contMDiff_finsetSum fun σ _ ↦
      (contMDiff_ampB0 β₀ wt hχ hD hη).comp (contMDiff_permAmp σ))
  · refine hlin.comp (contMDiff_finsetSum (t := Finset.univ)
      (f := fun (σ : Equiv.Perm (Fin 3)) (q : ℝ × (Fin 3 → S)) ↦ ampBh wt χT Ξ D.ν D.ζ₃ η h q.1 (q.2 ∘ σ)) fun σ _ ↦ ?_)
    have h1 := (contMDiff_ampBh β₀ wt hΞ hχ hD hη h).comp (contMDiff_permAmp σ)
    exact h1
  · obtain ⟨c, hc, hK⟩ := hD.cutoffs.nondeg
    exact ⟨tsupport D.ζ₃, (isClosed_tsupport _).isCompact, c, hc, hK η hη,
      waveAmp_supportedIn wt χT Ξ D η hD.cutoffs.symm₃⟩
  · have hw : wt.weight r = 0 := image_eq_zero_of_notMem_tsupport hr
    have hd : deriv wt.weight r = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hr (tsupport_deriv_subset h)
    simp [waveAmp, ampBh, locKernel, waveDensity, hw, hd]

/-- **Condition 2 following (4)** for the amplitudes of §8.6: `B₀` is the nonzero constant
`-2iTc³/3` times a nonnegative function, positive near every triangle of perimeter `T`
satisfying (5). -/
theorem waveAmp_condition2 (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hΞ : IsInternalCutoff Ξ) (hχ : IsTimeCutoff wt.T χT) {D : LocData S}
    (hD : IsLocalization β₀ wt Ξ χT D) :
    ∀ η ∈ D.U, ∃ c : ℂ, c ≠ 0 ∧ ∃ f : ℝ × (Fin 3 → S) → ℝ, (∀ q, 0 ≤ f q) ∧
      (∀ q, (waveAmp wt χT Ξ D η).B0 q = c * f q) ∧
      ∀ r ∈ waveR, ∀ x, IsShortNondeg η x → perim η x = wt.T →
        (∀ j, 2 * r * Real.cos (vertexAngle η x j / 2) ∈ Ioo (0.995 : ℝ) 1.005) →
        ∀ᶠ q in 𝓝 (r, x), 0 < f q := by
  intro η hη
  set c : ℂ := -(2 * Complex.I * wt.T * edgeConst ^ 3 / 3) with hc
  set f1 : ℝ → (Fin 3 → S) → ℝ := fun r x ↦ D.ζ₃ x * χT (pathLen η x) * rPow92 r *
    ∏ j, (transportX η 0 (x j) (x (prevIdx j)) / Real.sqrt (edgeLen η x j)) with hf1def
  have hf1 : ∀ r x, ampB0 wt χT D.ζ₃ η r x = c * f1 r x := by
    intro r x
    simp only [ampB0, hf1def, hc]
    push_cast
    ring
  have hf1_nonneg : ∀ r x, 0 ≤ f1 r x := fun r x ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hD.cutoffs.symm₃.mem_Icc x).1 (hχ.nonneg _))
      (rPow92_nonneg r)) (Finset.prod_nonneg fun j _ ↦
        div_nonneg (transportX_zero_nonneg η _ _) (Real.sqrt_nonneg _))
  refine ⟨c, ?_, fun q ↦ 6⁻¹ * ∑ σ : Equiv.Perm (Fin 3), f1 q.1 (q.2 ∘ σ),
    fun q ↦ mul_nonneg (by norm_num) (Finset.sum_nonneg fun σ _ ↦ hf1_nonneg _ _),
    fun q ↦ ?_, ?_⟩
  · have hT : (wt.T : ℂ) ≠ 0 := by exact_mod_cast wt.T_pos.ne'
    have he : edgeConst ≠ 0 := by
      have : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      simp [edgeConst, Complex.exp_ne_zero, this, Real.sqrt_ne_zero'.2 Real.pi_pos]
    simp [hc, hT, he, Complex.I_ne_zero]
  · simp only [waveAmp, hf1, ← Finset.mul_sum]
    push_cast
    ring
  · intro r hr x hx hper h5
    have hone := hD.cutoffs.one_near η hη x hx hper ⟨r, hr, h5⟩
    have hpl : pathLen η x = wt.T := (pathLen_eq_perim η x).trans hper
    have hχ1 : ∀ᶠ y in 𝓝 x, χT (pathLen η y) = 1 :=
      (continuous_pathLen η).continuousAt.tendsto.eventually (hpl ▸ hχ.eventually_eq_one)
    have hR : ∀ᶠ r' in 𝓝 r, r' ∈ waveR := isOpen_Ioo.mem_nhds hr
    obtain ⟨δ, hδ, hm⟩ := hD.cutoffs.margin₃
    have hinj := hD.ρ_le_injRad η hη
    have hρ := hD.ρ_pos
    rw [nhds_prod_eq]
    filter_upwards [hR.prod_mk (hone.and hχ1)] with q ⟨hq1, hq2, hq3⟩
    refine mul_pos (by norm_num) (Finset.sum_pos' (fun σ _ ↦ hf1_nonneg _ _)
      ⟨1, Finset.mem_univ _, ?_⟩)
    have hyt : q.2 ∈ tsupport D.ζ₃ :=
      subset_tsupport _ (by rw [Function.mem_support, hq2]; norm_num)
    simp only [Equiv.Perm.coe_one, Function.comp_id, hf1def, hq2, hq3, one_mul]
    refine mul_pos (rPow92_pos hq1) (Finset.prod_pos fun j _ ↦ div_pos ?_ ?_)
    · refine transportX_zero_pos η ?_
      have := hm η hη q.2 hyt j
      simp only [edgeLen] at this
      linarith
    · have := hm η hη q.2 hyt j
      exact Real.sqrt_pos.2 (by linarith)

/-- **Smoothly converging metrics satisfy the bounds (16) with `σ = 0`.** Along a sequence
`η_n → η₀` in the chart `C^∞` topology, the chart derivatives of each order of the metric
coefficients converge uniformly on compact chart sets, hence are bounded uniformly in `n`, and the
metrics are uniformly elliptic on compact chart sets (each `η_n` is positive definite and the
limit is). The scales `h` are arbitrary in `(0, 1]`. -/
theorem isBackground_of_tendsto {ηs : ℕ → Metric S} {η₀ : Metric S}
    (hlim : Tendsto ηs atTop (𝓝 η₀)) {ι : Type} (n : ι → ℕ) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i ∧ h i ≤ 1) : IsBackground 0 (fun i ↦ ηs (n i)) h :=
  isBackground_of_tendsto' hlim n h hh

/-- **Uniform bounds for `B_h`** (item 2 of Lemma 39, condition 3 following (4)): along a family
of metrics of `𝒰` satisfying (16) with `σ = 0`, the coordinate derivatives of each order of the
averaged amplitude `B_h` are bounded on compact chart sets, uniformly in the family. For each
ordering, `B_h = (A_{3,h} - A_{3,0}) / h` (since `A_{3,0} = ω B₀` and the factor of `𝒦_{3,h}` in
`A_{3,h}` is `h³ e^{-ir(𝒫-T)/h}`), which has these bounds by item 2 of Lemma 39
(`IsPositiveTimes.smooth`); the average over the orderings has them since permuting the vertices
is a linear isometry of chart coordinates and the amplitudes are smooth. -/
theorem unifChartBound_waveAmp_Bh (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hΞ : IsInternalCutoff Ξ) (hχ : IsTimeCutoff wt.T χT) {D : LocData S}
    (hD : IsLocalization β₀ wt Ξ χT D) (hD' : IsPositiveTimes wt Ξ χT D) {ι : Type}
    (β : ι → Metric S) (h : ι → ℝ) (hβ : ∀ i, β i ∈ D.U) (hb : IsBackground 0 β h) :
    UnifChartBound (fun i ↦ (waveAmp wt χT Ξ D (β i)).Bh (h i)) fun _ ↦ True := by
  have hG : ∀ σ : Equiv.Perm (Fin 3), UnifChartBound
      (fun i (q : ℝ × (Fin 3 → S)) ↦ ampBh wt χT Ξ D.ν D.ζ₃ (β i) (h i) q.1 (q.2 ∘ σ))
      fun _ ↦ True := fun σ ↦ by
    have h1 := (hD'.smooth β h hβ hb).comp_perm σ
    have e : (fun i (q : ℝ × (Fin 3 → S)) ↦ ampBh wt χT Ξ D.ν D.ζ₃ (β i) (h i) q.1 (q.2 ∘ σ)) =
        fun i q ↦ (ampA wt χT Ξ D.ν D.ζ₃ (β i) (h i) q.1 (q.2 ∘ σ) -
          ampA0 wt χT D.ζ₃ (β i) q.1 (q.2 ∘ σ)) / h i :=
      funext fun i ↦ funext fun q ↦ ampBh_eq _ _ _ _ _ _ _ _ _
    rw [e]
    exact h1
  have hsm : ∀ (σ : Equiv.Perm (Fin 3)) (i : ι), True →  ContMDiff ampModel 𝓘(ℝ, ℂ) ∞
      (fun (q : ℝ × (Fin 3 → S)) ↦ ampBh wt χT Ξ D.ν D.ζ₃ (β i) (h i) q.1 (q.2 ∘ σ)) := fun σ i _ ↦ by
    have h1 := (contMDiff_ampBh β₀ wt hΞ hχ hD (hβ i) (h i)).comp (contMDiff_permAmp σ)
    exact h1
  have h2 := UnifChartBound.const_mul_sum (6 : ℂ)⁻¹ hG hsm
  exact h2

/-- **Uniform bounds for `B₀` for one ordering** along smoothly converging metrics of `𝒰`. -/
theorem unifChartBound_ampB0 (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hχ : IsTimeCutoff wt.T χT) {D : LocData S} (hD : IsLocalization β₀ wt Ξ χT D)
    {η₀ : Metric S} (hη₀ : η₀ ∈ D.U) {ηs : ℕ → Metric S} (hηs : ∀ n, ηs n ∈ D.U)
    (hlim : Tendsto ηs atTop (𝓝 η₀)) :
    UnifChartBound (fun n (q : ℝ × (Fin 3 → S)) ↦ ampB0 wt χT D.ζ₃ (ηs n) q.1 q.2)
      fun _ ↦ True := by
  obtain ⟨δ, hδ, hm⟩ := hD.cutoffs.margin₃
  have hρ := hD.ρ_pos
  refine unifChartBound_of_curves fun u ↦ ?_
  obtain ⟨φ, hφ, c, hc, r, hr, hr0, hrc⟩ := exists_curve_of_tendsto hlim u
  have hrU : r 0 ∈ D.U := by
    rcases hr0 with h | ⟨m, h⟩ <;> rw [h]
    exacts [hη₀, hηs m]
  refine ⟨φ, hφ, c, hc, fun q ↦ ?_⟩
  by_cases hq : q.2 ∈ tsupport D.ζ₃
  · have he := fun j ↦ hm (r 0) hrU q.2 hq j
    obtain ⟨d, U, hd, hU, hd0, hdU⟩ := exists_contMDiffAt_edges hr 0 (fun j : Fin 3 ↦ j)
      (fun j ↦ prevIdx j) (x₀ := q.2) (ρ := D.ρ) (by linarith [hD.ρ_le_injRad _ hrU])
      (fun j ↦ by have := (he j).2; simp only [edgeLen] at this; linarith)
      (fun j ↦ hδ.trans_le (he j).1)
    set I := 𝓘(ℝ).prod ampModel
    set P := fun p : ℝ × (ℝ × (Fin 3 → S)) ↦ (p.1, p.2.2)
    have hP : ContMDiff I (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓡 2)) ∞ P :=
      contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
    have hd' : ∀ j, ContMDiffAt I 𝓘(ℝ) ∞ (fun p ↦ d j (P p)) (0, q) := fun j ↦
      (hd j).comp ((0 : ℝ), q) hP.contMDiffAt
    have hU' : ∀ j, ContMDiffAt I 𝓘(ℝ) ∞ (fun p ↦ U j (P p)) (0, q) := fun j ↦
      (hU j).comp ((0 : ℝ), q) hP.contMDiffAt
    have hζ : ContMDiffAt I 𝓘(ℝ) ∞ (fun p : ℝ × (ℝ × (Fin 3 → S)) ↦ D.ζ₃ p.2.2) (0, q) :=
      (hD.cutoffs.symm₃.smooth.comp (contMDiff_snd.comp contMDiff_snd)).contMDiffAt
    have hχL : ContMDiffAt I 𝓘(ℝ) ∞ (fun p ↦ χT (∑ j, d j (P p))) (0, q) :=
      hχ.smooth.contMDiff.contMDiffAt.comp ((0 : ℝ), q)
        (contMDiffAt_finsetSum (t := Finset.univ) (fun j _ ↦ hd' j))
    have hR : ContMDiffAt I 𝓘(ℝ) ∞ (fun p : ℝ × (ℝ × (Fin 3 → S)) ↦ rPow92 p.2.1) (0, q) :=
      (contDiff_smoothTransition_mul_rpow.contMDiff.comp
        (contMDiff_fst.comp contMDiff_snd)).contMDiffAt
    have hE : ∀ j, ContMDiffAt I 𝓘(ℝ) ∞ (fun p ↦ U j (P p) * (Real.sqrt (d j (P p)))⁻¹)
        (0, q) := fun j ↦ by
      have hs : ContDiffAt ℝ ∞ (fun e : ℝ ↦ (Real.sqrt e)⁻¹) (d j (P (0, q))) :=
        (Real.contDiffAt_sqrt (hd0 j).ne').inv (Real.sqrt_pos.2 (hd0 j)).ne'
      exact (hU' j).mul (ContDiffAt.comp_contMDiffAt (g := fun e : ℝ ↦ (Real.sqrt e)⁻¹)
        (f := fun p ↦ d j (P p)) hs (hd' j))
    have hprod := contMDiffAt_finsetProd (t := Finset.univ) (fun j _ ↦ hE j)
    have hreal := ((hζ.mul hχL).mul hR).mul hprod
    have hall := ((ContinuousLinearMap.mul ℝ ℂ (-(2 * Complex.I * wt.T * edgeConst ^ 3 / 3))).comp
      Complex.ofRealCLM).contDiff.contMDiff.contMDiffAt.comp ((0 : ℝ), q) hreal
    refine ⟨_, hall, ?_⟩
    have h1 := (hP.continuous.continuousAt (x := ((0 : ℝ), q))).eventually hdU
    filter_upwards [h1] with p hp j hj
    obtain ⟨s, t, x⟩ := p
    simp only at hj
    subst hj
    have h2 := hp (by
      change D.ρ ≤ injRad (r (c j))
      rw [hrc]; linarith [hD.ρ_le_injRad _ (hηs (u (φ j)))])
    have h3 : ∀ i, edgeLen (ηs (u (φ j))) x i = d i (c j, x) := fun i ↦ by
      rw [← hrc]; exact (h2 i).1
    have h4 : ∀ i, transportX (ηs (u (φ j))) 0 (x i) (x (prevIdx i)) = U i (c j, x) := fun i ↦ by
      rw [← hrc]; exact (h2 i).2
    simp only [ampB0, div_eq_mul_inv, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply, Pi.mul_apply, pathLen, h3, h4, P]
    push_cast
    ring
  · refine ⟨fun _ ↦ 0, contMDiffAt_const, ?_⟩
    have ho : IsOpen {p : ℝ × (ℝ × (Fin 3 → S)) | p.2.2 ∉ tsupport D.ζ₃} :=
      (isClosed_tsupport _).isOpen_compl.preimage (continuous_snd.comp continuous_snd)
    filter_upwards [ho.mem_nhds (x := ((0 : ℝ), q)) hq] with p hp j _
    simp [ampB0, image_eq_zero_of_notMem_tsupport hp]

/-- **Uniform bounds for `B₀`** along smoothly converging metrics of `𝒰` (condition 3 following
(4)): on a neighborhood of `supp ζ₃` the distances and `U₀` converge smoothly by the geodesic
equation and (17), so the coordinate derivatives of each order of `B₀` are bounded on compact
chart sets uniformly in `n`. -/
theorem unifChartBound_waveAmp_B0 (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hχ : IsTimeCutoff wt.T χT) {D : LocData S} (hD : IsLocalization β₀ wt Ξ χT D)
    {η₀ : Metric S} (hη₀ : η₀ ∈ D.U) {ηs : ℕ → Metric S} (hηs : ∀ n, ηs n ∈ D.U)
    (hlim : Tendsto ηs atTop (𝓝 η₀)) :
    UnifChartBound (fun n ↦ (waveAmp wt χT Ξ D (ηs n)).B0) fun _ ↦ True := by
  have hG := fun σ : Equiv.Perm (Fin 3) ↦
    (unifChartBound_ampB0 β₀ wt hχ hD hη₀ hηs hlim).comp_perm σ
  have hsm : ∀ (σ : Equiv.Perm (Fin 3)) (n : ℕ), True → ContMDiff ampModel 𝓘(ℝ, ℂ) ∞
      (fun (q : ℝ × (Fin 3 → S)) ↦ ampB0 wt χT D.ζ₃ (ηs n) q.1 (q.2 ∘ σ)) := fun σ n _ ↦
    (contMDiff_ampB0 β₀ wt hχ hD (hηs n)).comp (contMDiff_permAmp σ)
  exact UnifChartBound.const_mul_sum (6 : ℂ)⁻¹ hG hsm

/-- The real factor of the leading amplitude (40) that depends on the metric. -/
noncomputable def ampB0Real (χT : ℝ → ℝ) (η : Metric S) (x : Fin 3 → S) : ℝ :=
  χT (pathLen η x) * ∏ j, transportX η 0 (x j) (x (prevIdx j)) / Real.sqrt (edgeLen η x j)

/-- The leading amplitude (40) is a constant times `ζ₃ r^{9/2}` times its metric factor. -/
theorem ampB0_eq_mul (wt : WaveTest) (χT : ℝ → ℝ) (ζ : (Fin 3 → S) → ℝ) (η : Metric S)
    (r : ℝ) (x : Fin 3 → S) :
    ampB0 wt χT ζ η r x =
      (-(2 * Complex.I * wt.T * edgeConst ^ 3 / 3) * ζ x * (rPow92 r : ℂ)) *
        (ampB0Real χT η x : ℂ) := by
  simp only [ampB0, ampB0Real]
  push_cast
  ring

/-- **Uniform convergence of `B₀` for one ordering** along smoothly converging metrics of `𝒰`. -/
theorem tendstoUniformlyOn_ampB0 (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hχ : IsTimeCutoff wt.T χT) {D : LocData S} (hD : IsLocalization β₀ wt Ξ χT D)
    {η₀ : Metric S} (hη₀ : η₀ ∈ D.U) {ηs : ℕ → Metric S} (hηs : ∀ n, ηs n ∈ D.U)
    (hlim : Tendsto ηs atTop (𝓝 η₀)) :
    TendstoUniformlyOn (fun n (q : ℝ × (Fin 3 → S)) ↦ ampB0 wt χT D.ζ₃ (ηs n) q.1 q.2)
      (fun q ↦ ampB0 wt χT D.ζ₃ η₀ q.1 q.2) atTop (closure waveR ×ˢ univ) := by
  obtain ⟨δ, hδ, hm⟩ := hD.cutoffs.margin₃
  have hρ := hD.ρ_pos
  set K := tsupport D.ζ₃ with hKdef
  have hK : IsCompact K := (isClosed_tsupport _).isCompact
  have hedge : ∀ j : Fin 3, TendstoUniformly (fun n (x : Fin 3 → S) ↦ edgeLen (ηs n) x j)
      (fun x ↦ edgeLen η₀ x j) atTop := fun j ↦
    (tendstoUniformly_gdist hlim).comp fun x : Fin 3 → S ↦ (x j, x (prevIdx j))
  have hpath : TendstoUniformly (fun n (x : Fin 3 → S) ↦ pathLen (ηs n) x)
      (fun x ↦ pathLen η₀ x) atTop := by
    have := ((hedge 0).add (hedge 1)).add (hedge 2)
    have e1 : (fun n (x : Fin 3 → S) ↦ pathLen (ηs n) x) = ((fun n x => edgeLen (ηs n) x 0) +
        (fun n x => edgeLen (ηs n) x 1)) + fun n x => edgeLen (ηs n) x 2 := by
      funext n x; simp [pathLen, Fin.sum_univ_three]
    have e2 : (fun (x : Fin 3 → S) ↦ pathLen η₀ x) = ((fun x => edgeLen η₀ x 0) +
        (fun x => edgeLen η₀ x 1)) + fun x => edgeLen η₀ x 2 := by
      funext x; simp [pathLen, Fin.sum_univ_three]
    rw [e1, e2]
    exact this
  have hχc : HasCompactSupport χT :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (hχ.tsupport_subset.trans Ioo_subset_Icc_self)
  have hχu : UniformContinuous χT :=
    hχc.uniformContinuous_of_continuous hχ.smooth.continuous
  obtain ⟨Bχ, hBχ⟩ := hχ.smooth.continuous.bounded_above_of_compact_support hχc
  have hχL : TendstoUniformlyOn (fun n (x : Fin 3 → S) ↦ χT (pathLen (ηs n) x))
      (fun x ↦ χT (pathLen η₀ x)) atTop K :=
    (hχu.comp_tendstoUniformly hpath).tendstoUniformlyOn
  have hm0 : ∀ x ∈ K, ∀ j, δ ≤ edgeLen η₀ x j ∧ edgeLen η₀ x j + δ ≤ D.ρ := hm η₀ hη₀
  have hmn : ∀ n, ∀ x ∈ K, ∀ j, δ ≤ edgeLen (ηs n) x j := fun n x hx j ↦ (hm _ (hηs n) x hx j).1
  have hinj0 := hD.ρ_le_injRad η₀ hη₀
  have hU : ∀ j : Fin 3, TendstoUniformlyOn
      (fun n (x : Fin 3 → S) ↦ transportX (ηs n) 0 (x j) (x (prevIdx j)))
      (fun x ↦ transportX η₀ 0 (x j) (x (prevIdx j))) atTop K := by
    intro j
    have h := tendstoUniformlyOn_transportX_zero hlim
      (hK.image (show Continuous fun x : Fin 3 → S ↦ (x j, x (prevIdx j)) from
        (continuous_apply j).prodMk (continuous_apply _)))
      (r := 2 * D.ρ) (fun n ↦ hD.ρ_le_injRad _ (hηs n)) hinj0
      (by rintro _ ⟨x, hx, rfl⟩; have := hm0 x hx j; simp only [edgeLen] at this; linarith)
    exact (h.comp fun x : Fin 3 → S ↦ (x j, x (prevIdx j))).mono fun x hx ↦ ⟨x, hx, rfl⟩
  have hUb : ∀ j : Fin 3, ∃ B, ∀ x ∈ K, |transportX η₀ 0 (x j) (x (prevIdx j))| ≤ B := by
    intro j
    have hc : ContinuousOn (fun x : Fin 3 → S ↦ transportX η₀ 0 (x j) (x (prevIdx j))) K := by
      intro x hx
      have hlt : gdist η₀ (x j) (x (prevIdx j)) < injRad η₀ := by
        have := hm0 x hx j; simp only [edgeLen] at this; linarith
      have h1 := (contMDiffAt_transportX_zero η₀ hlt).continuousAt
      have h2 : ContinuousAt (fun x : Fin 3 → S ↦ (x j, x (prevIdx j))) x :=
        ((continuous_apply j).prodMk (continuous_apply _)).continuousAt
      exact (ContinuousAt.comp (g := fun z : S × S ↦ transportX η₀ 0 z.1 z.2)
        (f := fun x : Fin 3 → S ↦ (x j, x (prevIdx j))) h1 h2).continuousWithinAt
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨B, fun x hx ↦ by simpa [Real.norm_eq_abs] using hB x hx⟩
  choose BU hBU using hUb
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hS : ∀ j : Fin 3, TendstoUniformlyOn
      (fun n (x : Fin 3 → S) ↦ (Real.sqrt (edgeLen (ηs n) x j))⁻¹)
      (fun x ↦ (Real.sqrt (edgeLen η₀ x j))⁻¹) atTop K := by
    intro j
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h := Metric.tendstoUniformly_iff.1 (hedge j) (ε * (δ * Real.sqrt δ)) (by positivity)
    filter_upwards [h] with n hn x hx
    have ha := (hm0 x hx j).1
    have hb := hmn n x hx j
    have hab := hn x
    rw [Real.dist_eq] at hab ⊢
    generalize edgeLen η₀ x j = a at ha hab
    generalize edgeLen (ηs n) x j = b at hb hab
    have hsa : Real.sqrt δ ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
    have hsb : Real.sqrt δ ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
    have hsa0 : 0 < Real.sqrt a := hsδ.trans_le hsa
    have hsb0 : 0 < Real.sqrt b := hsδ.trans_le hsb
    have e : (Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹ =
        (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
      have h1 : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) := by
        have := Real.sq_sqrt (hδ.le.trans ha); have := Real.sq_sqrt (hδ.le.trans hb); nlinarith
      rw [h1]; field_simp
    have hd0 : 0 < Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) :=
      mul_pos (mul_pos hsa0 hsb0) (add_pos hsa0 hsb0)
    rw [e, abs_div, abs_of_pos hd0, div_lt_iff₀ hd0, abs_sub_comm]
    have hden : δ * Real.sqrt δ ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by
      have h1 : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
      calc δ * Real.sqrt δ = Real.sqrt δ * Real.sqrt δ * Real.sqrt δ := by rw [← h1]
        _ ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by
          have : Real.sqrt δ ≤ Real.sqrt a + Real.sqrt b := by linarith
          gcongr
    calc |a - b| < ε * (δ * Real.sqrt δ) := hab
      _ ≤ ε * (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by gcongr
  have hSb : ∀ j : Fin 3, ∀ x ∈ K, |(Real.sqrt (edgeLen η₀ x j))⁻¹| ≤ (Real.sqrt δ)⁻¹ := by
    intro j x hx
    rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact inv_anti₀ hsδ (Real.sqrt_le_sqrt (hm0 x hx j).1)
  have hE : ∀ j : Fin 3, TendstoUniformlyOn
      (fun n (x : Fin 3 → S) ↦ transportX (ηs n) 0 (x j) (x (prevIdx j)) *
        (Real.sqrt (edgeLen (ηs n) x j))⁻¹)
      (fun x ↦ transportX η₀ 0 (x j) (x (prevIdx j)) * (Real.sqrt (edgeLen η₀ x j))⁻¹) atTop K :=
    fun j ↦ tendstoUniformlyOn_mul_of_bounded' (hU j) (hS j) (hBU j) (hSb j)
  have hEb : ∀ j : Fin 3, ∀ x ∈ K, |transportX η₀ 0 (x j) (x (prevIdx j)) *
      (Real.sqrt (edgeLen η₀ x j))⁻¹| ≤ |BU j| * (Real.sqrt δ)⁻¹ := by
    intro j x hx
    rw [abs_mul]
    exact mul_le_mul ((hBU j x hx).trans (le_abs_self _)) (hSb j x hx) (abs_nonneg _)
      (abs_nonneg _)
  have hP01 := tendstoUniformlyOn_mul_of_bounded' (hE 0) (hE 1) (hEb 0) (hEb 1)
  have hP := tendstoUniformlyOn_mul_of_bounded' hP01 (hE 2)
    (Bf := (|BU 0| * (Real.sqrt δ)⁻¹) * (|BU 1| * (Real.sqrt δ)⁻¹)) (fun x hx ↦ by
      rw [abs_mul]; exact mul_le_mul (hEb 0 x hx) (hEb 1 x hx) (abs_nonneg _) (by positivity))
    (hEb 2)
  have hG := tendstoUniformlyOn_mul_of_bounded' hχL hP (Bf := Bχ)
    (Bg := (|BU 0| * (Real.sqrt δ)⁻¹) * (|BU 1| * (Real.sqrt δ)⁻¹) * (|BU 2| * (Real.sqrt δ)⁻¹))
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using hBχ (pathLen η₀ x))
    (fun x hx ↦ by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hEb 0 x hx) (hEb 1 x hx) (abs_nonneg _) (by positivity))
        (hEb 2 x hx) (abs_nonneg _) (by positivity))
  have hGK : TendstoUniformlyOn (fun n x ↦ ampB0Real χT (ηs n) x) (fun x ↦ ampB0Real χT η₀ x)
      atTop K := by
    have e : ∀ (η : Metric S) (x : Fin 3 → S), ampB0Real χT η x = χT (pathLen η x) *
        (transportX η 0 (x 0) (x (prevIdx 0)) * (Real.sqrt (edgeLen η x 0))⁻¹ *
          (transportX η 0 (x 1) (x (prevIdx 1)) * (Real.sqrt (edgeLen η x 1))⁻¹) *
          (transportX η 0 (x 2) (x (prevIdx 2)) * (Real.sqrt (edgeLen η x 2))⁻¹)) := by
      intro η x
      simp only [ampB0Real, Fin.prod_univ_three, div_eq_mul_inv]
    simp only [e]
    exact hG
  have hRc : IsCompact (closure waveR) := (Metric.isBounded_Ioo _ _).isCompact_closure
  obtain ⟨Mr, hMr⟩ := hRc.exists_bound_of_continuousOn
    contDiff_smoothTransition_mul_rpow.continuous.continuousOn
  set c : ℂ := -(2 * Complex.I * wt.T * edgeConst ^ 3 / 3)
  set M := ‖c‖ * |Mr| with hM
  have hM0 : 0 ≤ M := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hGK ⊢
  intro ε hε
  filter_upwards [hGK (ε / (M + 1)) (by positivity)] with n hn q hq
  by_cases hqK : q.2 ∈ K
  · rw [ampB0_eq_mul, ampB0_eq_mul, dist_eq_norm, ← mul_sub, norm_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖c * (D.ζ₃ q.2 : ℂ) * (rPow92 q.1 : ℂ)‖ ≤ M := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, hM]
      have hz := hD.cutoffs.symm₃.mem_Icc q.2
      have hz' : |D.ζ₃ q.2| ≤ 1 := by rw [abs_of_nonneg hz.1]; exact hz.2
      have hr : |rPow92 q.1| ≤ |Mr| := by
        have := hMr q.1 hq.1
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      calc ‖c‖ * |D.ζ₃ q.2| * |rPow92 q.1| ≤ ‖c‖ * 1 * |Mr| := by gcongr
        _ = ‖c‖ * |Mr| := by ring
    have h2 := hn q.2 hqK
    rw [Real.dist_eq] at h2
    calc ‖c * (D.ζ₃ q.2 : ℂ) * (rPow92 q.1 : ℂ)‖ *
          |ampB0Real χT η₀ q.2 - ampB0Real χT (ηs n) q.2|
        ≤ M * (ε / (M + 1)) := mul_le_mul h1 h2.le (abs_nonneg _) hM0
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  · have hz : D.ζ₃ q.2 = 0 := image_eq_zero_of_notMem_tsupport hqK
    simp [ampB0, hz, hε]

/-- **Uniform convergence of `B₀`** along smoothly converging metrics of `𝒰` (condition 3
following (4)): on `supp ζ₃` the distances and `U₀` converge uniformly, and `B₀` vanishes off
`supp ζ₃`; the factor `r^{9/2}` is bounded on `closure ℛ`. -/
theorem tendstoUniformlyOn_waveAmp_B0 (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hχ : IsTimeCutoff wt.T χT) {D : LocData S} (hD : IsLocalization β₀ wt Ξ χT D)
    {η₀ : Metric S} (hη₀ : η₀ ∈ D.U) {ηs : ℕ → Metric S} (hηs : ∀ n, ηs n ∈ D.U)
    (hlim : Tendsto ηs atTop (𝓝 η₀)) :
    TendstoUniformlyOn (fun n ↦ (waveAmp wt χT Ξ D (ηs n)).B0) (waveAmp wt χT Ξ D η₀).B0
      atTop (closure waveR ×ˢ univ) := by
  have h : ∀ σ : Equiv.Perm (Fin 3), TendstoUniformlyOn
      (fun n (q : ℝ × (Fin 3 → S)) ↦ ampB0 wt χT D.ζ₃ (ηs n) q.1 (q.2 ∘ σ))
      (fun q ↦ ampB0 wt χT D.ζ₃ η₀ q.1 (q.2 ∘ σ)) atTop (closure waveR ×ˢ univ) := fun σ ↦
    ((tendstoUniformlyOn_ampB0 β₀ wt hχ hD hη₀ hηs hlim).comp
      (fun q : ℝ × (Fin 3 → S) ↦ (q.1, q.2 ∘ σ))).mono fun q hq ↦ ⟨hq.1, mem_univ _⟩
  simp only [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [Filter.eventually_all.2 fun σ ↦ h σ ε hε] with n hn q hq
  simp only [waveAmp, dist_eq_norm, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [norm_mul]
  have hs : ‖∑ σ : Equiv.Perm (Fin 3), (ampB0 wt χT D.ζ₃ η₀ q.1 (q.2 ∘ σ) -
      ampB0 wt χT D.ζ₃ (ηs n) q.1 (q.2 ∘ σ))‖ < ∑ _σ : Equiv.Perm (Fin 3), ε := by
    refine (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun σ _ ↦ ?_)
    have := hn σ q hq
    rwa [dist_eq_norm] at this
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hs
  norm_num at hs ⊢
  linarith


/-- **Condition 3 following (4)** for the amplitudes of §8.6: along smoothly converging metrics
of `𝒰`, the supports and lower bounds are common, the amplitudes have uniform derivative bounds
(item 2 of Lemma 39), and `B₀` converges uniformly (the distances and `U₀` converge smoothly). -/
theorem waveAmp_condition3 (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hΞ : IsInternalCutoff Ξ) (hχ : IsTimeCutoff wt.T χT) {D : LocData S}
    (hD : IsLocalization β₀ wt Ξ χT D) (hD' : IsPositiveTimes wt Ξ χT D) :
    ∀ η₀ ∈ D.U, ∀ ηs : ℕ → Metric S, (∀ n, ηs n ∈ D.U) → Tendsto ηs atTop (𝓝 η₀) →
      ∃ n₀ : ℕ, ∃ h₀ > 0,
        (∃ K, IsCompact K ∧ ∃ c > 0, IsNondegCompact η₀ K c ∧
          (waveAmp wt χT Ξ D η₀).SupportedIn K ∧
          ∀ n ≥ n₀, IsNondegCompact (ηs n) K c ∧ (waveAmp wt χT Ξ D (ηs n)).SupportedIn K) ∧
        UnifChartBound (fun n ↦ (waveAmp wt χT Ξ D (ηs n)).B0) (fun n ↦ n₀ ≤ n) ∧
        UnifChartBound (fun q : ℕ × ℝ ↦ (waveAmp wt χT Ξ D (ηs q.1)).Bh q.2)
          (fun q ↦ n₀ ≤ q.1 ∧ q.2 ∈ Ioo 0 h₀) ∧
        UnifChartBound (fun h : ℝ ↦ (waveAmp wt χT Ξ D η₀).Bh h) (fun h ↦ h ∈ Ioo 0 h₀) ∧
        TendstoUniformlyOn (fun n ↦ (waveAmp wt χT Ξ D (ηs n)).B0) (waveAmp wt χT Ξ D η₀).B0
          atTop (closure waveR ×ˢ univ) := by
  intro η₀ hη₀ ηs hηs hlim
  obtain ⟨c, hc, hK⟩ := hD.cutoffs.nondeg
  have hsupp := fun η ↦ waveAmp_supportedIn wt χT Ξ D η hD.cutoffs.symm₃
  refine ⟨0, 1, one_pos, ⟨tsupport D.ζ₃, (isClosed_tsupport _).isCompact, c, hc, hK η₀ hη₀,
    hsupp η₀, fun n _ ↦ ⟨hK _ (hηs n), hsupp _⟩⟩, ?_, ?_, ?_,
    tendstoUniformlyOn_waveAmp_B0 β₀ wt hχ hD hη₀ hηs hlim⟩
  · intro k p K hK hKt
    obtain ⟨C, hC⟩ := unifChartBound_waveAmp_B0 β₀ wt hχ hD hη₀ hηs hlim k p K hK hKt
    exact ⟨C, fun n _ ↦ hC n trivial⟩
  · intro k p K hK hKt
    obtain ⟨C, hC⟩ := unifChartBound_waveAmp_Bh β₀ wt hΞ hχ hD hD'
      (fun q : {q : ℕ × ℝ // q.2 ∈ Ioo (0 : ℝ) 1} ↦ ηs q.1.1) (fun q ↦ q.1.2)
      (fun q ↦ hηs _) (isBackground_of_tendsto hlim
        (fun q : {q : ℕ × ℝ // q.2 ∈ Ioo (0 : ℝ) 1} ↦ q.1.1) (fun q ↦ q.1.2)
        fun q ↦ ⟨q.2.1, q.2.2.le⟩) k p K hK hKt
    exact ⟨C, fun q hq ↦ hC ⟨q, hq.2⟩ trivial⟩
  · intro k p K hK hKt
    obtain ⟨C, hC⟩ := unifChartBound_waveAmp_Bh β₀ wt hΞ hχ hD hD'
      (fun _ : Ioo (0 : ℝ) 1 ↦ η₀) (fun h ↦ h.1) (fun _ ↦ hη₀)
      (hasBounds16_const η₀ le_rfl _ (fun h ↦ ⟨h.2.1, h.2.2.le⟩) ⊤) k p K hK hKt
    exact ⟨C, fun h hh ↦ hC ⟨h, hh⟩ trivial⟩

/-- **Conditions 1–3 following (4)** for the wave forms of §8.6. -/
theorem waveAmp_isWaveFamily (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hΞ : IsInternalCutoff Ξ) (hχ : IsTimeCutoff wt.T χT) {D : LocData S}
    (hD : IsLocalization β₀ wt Ξ χT D) (hD' : IsPositiveTimes wt Ξ χT D) :
    IsWaveFamily wt D.U (waveAmp wt χT Ξ D) := by
  obtain ⟨h1, h2, h3⟩ := waveAmp_condition1 β₀ wt hΞ hχ hD hD'
  exact ⟨fun η _ ↦ waveAmp_isSymm wt χT Ξ D η, h1, h2, h3,
    waveAmp_condition2 β₀ wt hΞ hχ hD, waveAmp_condition3 β₀ wt hΞ hχ hD hD'⟩

/-- A stepped family with `m` bounds (16) has `n ≤ m` of them. -/
theorem IsSteppedFamily.mono {n m : ℕ} {ι κ : Type} {s : ι → κ} {β : ι → Metric S}
    {h : ι → ℝ} (hst : IsSteppedFamily m s β h) (hnm : n ≤ m) : IsSteppedFamily n s β h :=
  ⟨hst.1.mono (by exact_mod_cast hnm), hst.2⟩

/-- The kernel `∫_ℛ 𝒦_{2,h}(r, (x, y)) dr` of `ℬ_{2,h}` for one ordering. -/
def locKernel2 (wt : WaveTest) (χT Ξ ν : ℝ → ℝ) (ζ : (Fin 2 → S) → ℝ) (β : Metric S) (h : ℝ)
    (x y : S) : ℂ :=
  ∫ r in waveR, locKernel wt χT Ξ ν ζ β h r ![x, y]

/-- The kernel of `ℬ_{2,h}` vanishes off the support of `ζ₂`. -/
theorem locKernel2_eq_zero (wt : WaveTest) (χT Ξ ν : ℝ → ℝ) {ζ : (Fin 2 → S) → ℝ}
    (β : Metric S) (h : ℝ) {x y : S} (hxy : ![x, y] ∉ tsupport ζ) :
    locKernel2 wt χT Ξ ν ζ β h x y = 0 := by
  simp [locKernel2, locKernel, image_eq_zero_of_notMem_tsupport hxy]

/-- The support of a symmetric cutoff on `S²` is symmetric. -/
theorem IsSymmCutoff.mem_tsupport_swap {ζ : (Fin 2 → S) → ℝ} (hζ : IsSymmCutoff ζ) {x y : S}
    (h : ![x, y] ∈ tsupport ζ) : ![y, x] ∈ tsupport ζ := by
  set e : (Fin 2 → S) → (Fin 2 → S) := fun z ↦ z ∘ Equiv.swap 0 1
  have he : Continuous e := continuous_pi fun j ↦ continuous_apply _
  have hζe : ζ ∘ e = ζ := funext fun z ↦ hζ.symm _ z
  have h1 := tsupport_comp_subset_preimage ζ he
  rw [hζe] at h1
  have h2 := h1 h
  have : e ![x, y] = ![y, x] := funext fun j ↦ by fin_cases j <;> rfl
  rwa [mem_preimage, this] at h2

/-- The edge `0` of the closed path `(x, y)` has length `d(x, y)`. -/
theorem edgeLen_two_zero (β : Metric S) (x y : S) : edgeLen β ![x, y] 0 = gdist β x y := rfl

/-- **Continuity of the kernel of `ℬ_{2,h}`** for `h > 0`: `𝒦_{2,h}` is continuous in `(r, x)`
(`contMDiff_locKernel`) and `ℛ` is bounded. -/
theorem continuous_locKernel2 (wt : WaveTest) {Ξ χT ν : ℝ → ℝ} (hΞ : IsInternalCutoff Ξ)
    (hχ : IsTimeCutoff wt.T χT) (hν : ContDiff ℝ ∞ ν) (hνc : HasCompactSupport ν)
    {ζ : (Fin 2 → S) → ℝ} (hζ : ContMDiff (powModel 2) 𝓘(ℝ) ∞ ζ) (β : Metric S) {h : ℝ}
    (hh : 0 < h) : Continuous fun p : S × S ↦ locKernel2 wt χT Ξ ν ζ β h p.1 p.2 := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have hc := (contMDiff_locKernel (k := 2) wt hΞ hχ hν hνc hζ β hh.ne').continuous
  have hpair : Continuous fun p : S × S ↦ (![p.1, p.2] : Fin 2 → S) :=
    continuous_pi fun j ↦ by
      fin_cases j
      · exact continuous_fst
      · exact continuous_snd
  have e : (fun p : S × S ↦ locKernel2 wt χT Ξ ν ζ β h p.1 p.2) = fun p ↦
      ∫ r in Icc (1 / √3 - 0.0025) (1 / √3 + 0.0025), locKernel wt χT Ξ ν ζ β h r ![p.1, p.2] :=
    funext fun p ↦ integral_Icc_eq_integral_Ioo.symm
  rw [e]
  exact continuous_parametric_integral_of_continuous
    (f := fun (p : S × S) (r : ℝ) ↦ locKernel wt χT Ξ ν ζ β h r ![p.1, p.2]) (μ := volume)
    (show Continuous ((fun q : ℝ × (Fin 2 → S) ↦ locKernel wt χT Ξ ν ζ β h q.1 q.2) ∘
      fun q : (S × S) × ℝ ↦ (q.2, ![q.1.1, q.1.2])) from
      hc.comp (continuous_snd.prodMk (hpair.comp continuous_fst))) isCompact_Icc

/-- The factor of the leading amplitude `A_{2,0}` that does not depend on `r`. -/
def ampA0Const (wt : WaveTest) (χT : ℝ → ℝ) (ζ : (Fin 2 → S) → ℝ) (β : Metric S)
    (x : Fin 2 → S) : ℂ :=
  2 * (-1) ^ 2 * (-Complex.I) ^ (2 - 1) / (2 : ℕ) * (-Complex.I * wt.T) * ζ x * χT (pathLen β x) *
    ∏ j, edgeConst * transportX β 0 (x j) (x (prevIdx j)) / Real.sqrt (edgeLen β x j)

/-- The leading amplitude `A_{2,0}` is `ω(r) r³` times a factor that does not depend on `r`. -/
theorem ampA0_two_eq (wt : WaveTest) (χT : ℝ → ℝ) (ζ : (Fin 2 → S) → ℝ) (β : Metric S) (r : ℝ)
    (x : Fin 2 → S) :
    ampA0 wt χT ζ β r x = ((wt.weight r * r ^ 3 : ℝ) : ℂ) * ampA0Const wt χT ζ β x := by
  by_cases hw : wt.weight r = 0
  · simp [ampA0, hw]
  have hr : 0 < r := by
    have := half_lt_of_mem_waveR (wt.tsupport_subset (subset_tsupport _ hw)); linarith
  have hrs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hr).ne'
  have hrr : (r : ℂ) = (Real.sqrt r : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  simp only [ampA0, ampA0Const, Fin.prod_univ_two, Real.sqrt_mul hr.le]
  push_cast
  rw [hrr]
  by_cases h0 : ((Real.sqrt (edgeLen β x 0) : ℝ) : ℂ) = 0
  · simp [h0]
  by_cases h1 : ((Real.sqrt (edgeLen β x 1) : ℝ) : ℂ) = 0
  · simp [h1]
  field_simp

/-- The factor of `A_{2,0}` that does not depend on `r` is bounded on the support of `ζ₂`, uniformly
along a family of metrics of `𝒰` with the bounds (16) of order `2`. -/
theorem exists_norm_ampA0Const_le (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hχ : IsTimeCutoff wt.T χT) {D : LocData S} (hD : IsLocalization β₀ wt Ξ χT D)
    {ι : Type} {β : ι → Metric S} {h : ι → ℝ} (hβ : ∀ i, β i ∈ D.U) (hb : HasBounds16 0 2 β h) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ tsupport D.ζ₂, ‖ampA0Const wt χT D.ζ₂ (β i) x‖ ≤ C := by
  obtain ⟨δ, hδ, hm⟩ := hD.cutoffs.margin₂
  obtain ⟨κ, hκ⟩ := hb.exists_abs_scalarCurvature_le le_rfl
  obtain ⟨C, hC⟩ := exists_transportX_zero_le (S := S) (κ / 2) D.ρ
  have hχc : HasCompactSupport χT :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (hχ.tsupport_subset.trans Ioo_subset_Icc_self)
  obtain ⟨Bχ, hBχ⟩ := hχ.smooth.continuous.bounded_above_of_compact_support hχc
  set c₁ : ℂ := 2 * (-1) ^ 2 * (-Complex.I) ^ (2 - 1) / (2 : ℕ) * (-Complex.I * wt.T)
  refine ⟨‖c₁‖ * 1 * |Bχ| * ∏ _j : Fin 2, ‖edgeConst‖ * |C| / Real.sqrt δ, by positivity,
    fun i x hx ↦ ?_⟩
  have h1 : ‖(D.ζ₂ x : ℂ)‖ ≤ 1 := by
    have := hD.cutoffs.symm₂.mem_Icc x
    rw [Complex.norm_real, Real.norm_of_nonneg this.1]; exact this.2
  have h2 : ‖(χT (pathLen (β i) x) : ℂ)‖ ≤ |Bχ| := by
    rw [Complex.norm_real]; exact (hBχ _).trans (le_abs_self _)
  have h3 : ∀ j, ‖edgeConst * transportX (β i) 0 (x j) (x (prevIdx j)) /
      Real.sqrt (edgeLen (β i) x j)‖ ≤ ‖edgeConst‖ * |C| / Real.sqrt δ := fun j ↦ by
    have h4 := hm (β i) (hβ i) x hx j
    have h5 : |transportX (β i) 0 (x j) (x (prevIdx j))| ≤ C :=
      hC (β i) (fun y ↦ by linarith [hκ i y]) (hD.ρ_le_injRad _ (hβ i)) _ _ (by
        have := h4.2; simp only [edgeLen] at this; linarith)
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (h5.trans (le_abs_self _)) (norm_nonneg _))
      (Real.sqrt_pos.2 hδ) (Real.sqrt_le_sqrt h4.1)
  simp only [ampA0Const]
  rw [norm_mul, norm_mul, norm_mul, norm_prod]
  gcongr with j
  exact h3 j

/-- **The kernel bound of `ℬ_{2,h}`** (§8.6). For `k = 2`, `D = 2d(x, y)` in Lemma 39, so the
kernel is `h^{-3/2} ∫_ℛ e^{ir(2d(x,y)-T)/h} A_{2,h}(r, x, y) dr`. The amplitude `A_{2,h}` and its
first two `r` derivatives are bounded independently of `M` for `h` small at each `M`: the
leading term `A_{2,0}` by (39) and the uniform bounds for `U₀` and `d ≥ δ` on `supp ζ₂` (the
family has `n` uniform bounds (16)), the difference by item 1 of Lemma 39
(`IsPositiveTimes.quadratic`), which is `O_M(h^{1-2σ})`. Since `ω` vanishes near the ends of
`ℛ`, two integrations by parts in `r` and the direct estimate bound the kernel by
`C h^{-3/2} (1 + |2d(x, y) - T|/h)^{-2}`. -/
theorem norm_locKernel2_le (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hΞ : IsInternalCutoff Ξ) (hχ : IsTimeCutoff wt.T χT) {D : LocData S}
    (hD : IsLocalization β₀ wt Ξ χT D) (hD' : IsPositiveTimes wt Ξ χT D) :
    ∃ n : ℕ, ∀ {ι κ : Type} (s : ι → κ) (β : ι → Metric S) (h : ι → ℝ),
      (∀ i, β i ∈ D.U) → IsSteppedFamily n s β h → ∃ C : ℝ, EventuallyAtEachStep s h fun i ↦
        ∀ x y : S, ‖locKernel2 wt χT Ξ D.ν D.ζ₂ (β i) (h i) x y‖ ≤
          C * h i ^ (-(3 / 2 : ℝ)) * (1 + |2 * gdist (β i) x y - wt.T| / h i)⁻¹ ^ 2 := by
  refine ⟨2, fun {ι κ} s β h hβ hst ↦ ?_⟩
  obtain ⟨C₀, hC₀, hA0⟩ := exists_norm_ampA0Const_le β₀ wt hχ hD hβ hst.1
  -- the `r`-dependent factor of the leading amplitude
  set w : ℝ → ℂ := fun r ↦ ((wt.weight r * r ^ 3 : ℝ) : ℂ) with hw
  have hws : ContDiff ℝ ∞ w :=
    Complex.ofRealCLM.contDiff.comp (wt.smooth.mul (contDiff_id.pow 3))
  have hwc : HasCompactSupport w := by
    refine wt.hasCompactSupport.mono fun r hr hr' ↦ hr ?_
    simp [hw, hr']
  obtain ⟨W₀, hW₀⟩ := hws.continuous.bounded_above_of_compact_support hwc
  obtain ⟨W₂, hW₂⟩ : ∃ C, ∀ r, ‖iteratedDeriv 2 w r‖ ≤ C := by
    have h2 : iteratedDeriv 2 w = deriv (deriv w) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h3 := (contDiff_infty.1 hws 2).continuous_iteratedDeriv 2 le_rfl
    exact h3.bounded_above_of_compact_support (h2 ▸ hwc.deriv.deriv)
  set W := max W₀ W₂
  have hW : 0 ≤ W := (norm_nonneg _).trans ((hW₀ 0).trans (le_max_left _ _))
  refine ⟨4 * 0.005 * (1 + W * C₀), fun M ↦ ?_⟩
  obtain ⟨σ, hσ, hbM⟩ := hst.2 M
  obtain ⟨C₁, hC₁⟩ := hD'.quadratic σ hσ (fun i : {i // s i = M} ↦ β i) (fun i ↦ h i)
    (fun i ↦ hβ i) hbM 0
  obtain ⟨C₂, hC₂⟩ := hD'.quadratic σ hσ (fun i : {i // s i = M} ↦ β i) (fun i ↦ h i)
    (fun i ↦ hβ i) hbM 2
  have hσ' : 0 < 1 - 2 * σ := by rcases hσ with rfl | rfl <;> norm_num
  -- the scale below which the differences are at most `1`
  obtain ⟨h₀, hh₀, hsmall⟩ : ∃ h₀ > 0, ∀ t : ℝ, 0 < t → t < h₀ →
      max C₁ C₂ * t ^ (1 - 2 * σ) ≤ 1 := by
    have h1 : Tendsto (fun t : ℝ ↦ max C₁ C₂ * t ^ (1 - 2 * σ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (1 - 2 * σ) (.inr hσ'.le)).tendsto
      rw [Real.zero_rpow hσ'.ne'] at this
      simpa using! (this.const_mul (max C₁ C₂)).mono_left nhdsWithin_le_nhds
    obtain ⟨h₀, hh₀, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.eventually (ge_mem_nhds one_pos))
    exact ⟨h₀, hh₀, fun t ht ht' ↦ hs ⟨ht, ht'⟩⟩
  refine ⟨h₀, hh₀, fun i hiM hi x y ↦ ?_⟩
  have hh := (hst.1.1 i).1
  by_cases hxy : ![x, y] ∈ tsupport D.ζ₂
  swap
  · rw [locKernel2_eq_zero wt χT Ξ D.ν (β i) (h i) hxy, norm_zero]
    positivity
  set A : ℝ → ℂ := fun r ↦ ampA wt χT Ξ D.ν D.ζ₂ (β i) (h i) r ![x, y] with hAdef
  set d := gdist (β i) x y
  have hpl : pathLen (β i) ![x, y] = 2 * d := by
    simp only [pathLen, Fin.sum_univ_two]
    change gdist (β i) x y + gdist (β i) y x = _
    rw [gdist_comm (β i) y x]; ring
  have hAs : ContDiff ℝ ∞ A := by
    have h1 := (contMDiff_locKernel (k := 2) wt hΞ hχ hD.cutoffs.smooth_ν
      hD.cutoffs.hasCompactSupport_ν hD.cutoffs.symm₂.smooth (β i) hh.ne').comp
      (contMDiff_id.prodMk (contMDiff_const (c := (![x, y] : Fin 2 → S))))
    have h2 : ContDiff ℝ ∞ fun r : ℝ ↦
        locKernel wt χT Ξ D.ν D.ζ₂ (β i) (h i) r ![x, y] := contMDiff_iff_contDiff.1 h1
    have h3 : ContDiff ℝ ∞ fun r : ℝ ↦
        Complex.exp (-(Complex.I * r * (pathLen (β i) ![x, y] - wt.T) / h i)) := by
      have : ContDiff ℝ ∞ fun r : ℝ ↦ (r : ℂ) := Complex.ofRealCLM.contDiff
      fun_prop
    exact (contDiff_const.mul h3).mul h2
  have hsupp' : ∀ r ∉ waveR, A r = 0 := by
    intro r hr
    have hw0 : ∀ᶠ t in 𝓝 r, wt.weight t = 0 := by
      have h1 : r ∉ tsupport wt.weight := fun h ↦ hr (wt.tsupport_subset h)
      exact notMem_tsupport_iff_eventuallyEq.1 h1
    have hw1 : deriv wt.weight r = 0 := by
      have : wt.weight =ᶠ[𝓝 r] fun _ ↦ 0 := hw0
      rw [this.deriv_eq]; simp
    have h2 : ∀ t, waveDensity wt χT 2 (h i) r t = 0 := fun t ↦ by
      simp [waveDensity, hw0.self_of_nhds, hw1]
    simp [hAdef, ampA, locKernel, h2]
  have hsupp : ∀ r ∉ Icc (1 / √3 - 0.0025) (1 / √3 + 0.0025), A r = 0 := fun r hr ↦
    hsupp' r fun h ↦ hr (Ioo_subset_Icc_self h)
  have hker : locKernel2 wt χT Ξ D.ν D.ζ₂ (β i) (h i) x y =
      ((h i ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * ∫ r, oscExp ((2 * d - wt.T) / h i) r * A r := by
    have h1 : ∀ r, locKernel wt χT Ξ D.ν D.ζ₂ (β i) (h i) r ![x, y] =
        ((h i ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (oscExp ((2 * d - wt.T) / h i) r * A r) := fun r ↦ by
      have e1 : oscExp ((2 * d - wt.T) / h i) r *
          Complex.exp (-(Complex.I * r * (pathLen (β i) ![x, y] - wt.T) / h i)) = 1 := by
        rw [oscExp, ← Complex.exp_add, hpl]
        push_cast
        rw [← Complex.exp_zero]; congr 1; ring
      have e2 : ((h i ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          ((h i ^ ((3 : ℝ) * ((2 : ℕ) - 1) / 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add hh]; norm_num
      simp only [hAdef, ampA]
      linear_combination (-(locKernel wt χT Ξ D.ν D.ζ₂ (β i) (h i) r ![x, y])) * e1 * 1 -
        locKernel wt χT Ξ D.ν D.ζ₂ (β i) (h i) r ![x, y] * oscExp ((2 * d - wt.T) / h i) r *
          Complex.exp (-(Complex.I * r * (pathLen (β i) ![x, y] - wt.T) / h i)) * (e2)
    rw [locKernel2, ← integral_const_mul]
    simp only [← h1]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_
    rw [h1, hsupp' r hr, mul_zero, mul_zero]
  have hdiff : ∀ m ∈ ({0, 2} : Set ℕ), ∀ r, ‖iteratedDeriv m A r‖ ≤ 1 + W * C₀ := by
    intro m hm r
    set a := ampA0Const wt χT D.ζ₂ (β i) ![x, y]
    have h1 : ‖iteratedDeriv m (fun r ↦ ampA wt χT Ξ D.ν D.ζ₂ (β i) (h i) r ![x, y] -
        ampA0 wt χT D.ζ₂ (β i) r ![x, y]) r‖ ≤ 1 := by
      have hp : 0 ≤ h i ^ (1 - 2 * σ) := by positivity
      refine le_trans ?_ (hsmall (h i) hh hi)
      rcases hm with rfl | rfl
      · exact (hC₁ ⟨i, hiM⟩ r _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
      · exact (hC₂ ⟨i, hiM⟩ r _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
    have e1 : (fun r ↦ ampA0 wt χT D.ζ₂ (β i) r ![x, y]) = fun r ↦ w r * a :=
      funext fun r ↦ ampA0_two_eq wt χT D.ζ₂ (β i) r _
    have h2 : ‖iteratedDeriv m (fun r ↦ w r * a) r‖ ≤ W * C₀ := by
      have e3 : iteratedDeriv m (fun r ↦ w r * a) r = iteratedDeriv m w r * a :=
        iteratedDeriv_smul_const (contDiff_infty.1 hws m).contDiffAt a
      rw [e3, norm_mul]
      refine mul_le_mul ?_ (hA0 i _ hxy) (norm_nonneg _) hW
      rcases hm with rfl | rfl
      · rw [iteratedDeriv_zero]; exact (hW₀ r).trans (le_max_left _ _)
      · exact (hW₂ r).trans (le_max_right _ _)
    have e2 : A = (fun r ↦ ampA wt χT Ξ D.ν D.ζ₂ (β i) (h i) r ![x, y] -
        ampA0 wt χT D.ζ₂ (β i) r ![x, y]) + fun r ↦ w r * a := by
      rw [← e1]; funext r; simp [hAdef]
    have hwa : ContDiff ℝ ∞ fun r ↦ w r * a := hws.mul contDiff_const
    have hdA : ContDiff ℝ ∞ fun r ↦ ampA wt χT Ξ D.ν D.ζ₂ (β i) (h i) r ![x, y] -
        ampA0 wt χT D.ζ₂ (β i) r ![x, y] := by
      have : ContDiff ℝ ∞ fun r ↦ A r - w r * a := hAs.sub hwa
      rwa [← funext fun r ↦ congrArg (A r - ·) (congrFun e1 r)] at this
    rw [e2, iteratedDeriv_add (contDiff_infty.1 hdA m).contDiffAt
      (contDiff_infty.1 hwa m).contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hmain := norm_integral_exp_mul_le (contDiff_infty.1 hAs 2) (M := 1 + W * C₀)
    (by linarith) hsupp (fun r ↦ by simpa using hdiff 0 (by simp) r) (hdiff 2 (by simp))
    ((2 * d - wt.T) / h i)
  rw [hker, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [abs_div, abs_of_pos hh] at hmain
  refine (mul_le_mul_of_nonneg_left hmain (by positivity)).trans_eq ?_
  ring

/-- **Thin annuli have small area** on the support of `ζ₂` (§8.6): for a family with uniform
bounds (16) of order `n`, `{x : (y, x) ∈ supp ζ₂, a ≤ d(y, x) ≤ a + w}` has area at most `C w`.
On `supp ζ₂`, `d(y, x) ≤ ρ` and `2ρ` is at most the injectivity radius; in normal coordinates at
`y` the area is `∫_a^{a+w} ∫_0^{2π} Θ_y(s θ) s dθ ds`, and the densities `Θ_y` are bounded
uniformly by the bounds of the curvature (order two of (16)). -/
theorem vol_annulus_le (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ} {D : LocData S}
    (hD : IsLocalization β₀ wt Ξ χT D) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ), (∀ i, β i ∈ D.U) →
      HasBounds16 0 n β h → ∃ C : ℝ, ∀ i (y : S) (a w : ℝ), 0 < w →
        vol (β i) {x : WithMetric (β i) | ![y, x.ofWithMetric] ∈ tsupport D.ζ₂ ∧
          gdist (β i) y x.ofWithMetric ∈ Icc a (a + w)} ≤ ENNReal.ofReal (C * w) := by
  obtain ⟨δ, hδ, hm⟩ := hD.cutoffs.margin₂
  refine ⟨2, fun β h hβ hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb.exists_vol_annulus_le (by norm_num) (R := D.ρ)
    (fun i ↦ by linarith [hD.ρ_le_injRad _ (hβ i), hD.ρ_pos])
  refine ⟨C, fun i y a w hw ↦ (measure_mono ?_).trans (hC i y a w hw)⟩
  rintro x ⟨hx1, hx2⟩
  refine ⟨?_, hx2⟩
  have := (hm (β i) (hβ i) _ hx1 0).2
  change gdist (β i) y x.ofWithMetric + δ ≤ D.ρ at this
  linarith

/-- **The Schur test for kernels on `S²`**: if the rows and the columns of the continuous kernel
`K` have integrals at most `A`, then `|∫∫ K(x, y) u(x) v(y) dA dA| ≤ A ‖u‖₂ ‖v‖₂`. -/
theorem norm_integral_pi_two_le (β : Metric S) {K : S → S → ℂ}
    (hK : Continuous fun p : S × S ↦ K p.1 p.2) {A : ℝ} (hA0 : 0 ≤ A)
    (hrow : ∀ y, ∫⁻ x : WithMetric β, ‖K y x.ofWithMetric‖ₑ ∂vol β ≤ ENNReal.ofReal A)
    (hcol : ∀ y, ∫⁻ x : WithMetric β, ‖K x.ofWithMetric y‖ₑ ∂vol β ≤ ENNReal.ofReal A)
    {u v : S → ℂ} (hu : MemLp (fun x : WithMetric β ↦ u x.ofWithMetric) 2 (vol β))
    (hv : MemLp (fun x : WithMetric β ↦ v x.ofWithMetric) 2 (vol β)) :
    ‖∫ x : Fin 2 → WithMetric β, K (x 0).ofWithMetric (x 1).ofWithMetric *
        (u (x 0).ofWithMetric * v (x 1).ofWithMetric) ∂(Measure.pi fun _ ↦ vol β)‖ ≤
      A * lpNorm β 2 u * lpNorm β 2 v := by
  have : SecondCountableTopology (WithMetric β) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric β)
  set K' : WithMetric β × WithMetric β → ℂ := fun p ↦ K p.1.ofWithMetric p.2.ofWithMetric
  have hK' : Continuous K' := hK.comp
    ((WithMetric.continuous_ofWithMetric.comp continuous_fst).prodMk
      (WithMetric.continuous_ofWithMetric.comp continuous_snd))
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ vol β)
  have e : ∫ x : Fin 2 → WithMetric β, K (x 0).ofWithMetric (x 1).ofWithMetric *
        (u (x 0).ofWithMetric * v (x 1).ofWithMetric) ∂(Measure.pi fun _ ↦ vol β) =
      ∫ p : WithMetric β × WithMetric β, K' p * u p.1.ofWithMetric * v p.2.ofWithMetric
        ∂((vol β).prod (vol β)) := by
    rw [← hmp.integral_comp' (g := fun p : WithMetric β × WithMetric β ↦
      K' p * u p.1.ofWithMetric * v p.2.ofWithMetric)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [K', MeasurableEquiv.piFinTwo_apply]
    ring
  rw [e]
  have h := norm_integral_schur_le hK'.measurable hA0 hA0 (fun x ↦ hrow x.ofWithMetric)
    (fun y ↦ hcol y.ofWithMetric) hu hv
  refine h.trans_eq ?_
  rw [Real.mul_self_sqrt hA0]
  rfl

/-- The norms of the two arguments do not depend on their order. -/
theorem lpNorm_perm_two (β : Metric S) (u : Fin 2 → S → ℂ) (τ : Equiv.Perm (Fin 2)) :
    lpNorm β 2 (u (τ 0)) * lpNorm β 2 (u (τ 1)) = lpNorm β 2 (u 0) * lpNorm β 2 (u 1) := by
  have := Equiv.prod_comp τ (fun j ↦ lpNorm β 2 (u j))
  simpa only [Fin.prod_univ_two] using this

/-- **The bound of `ℬ_{2,h}`** (§8.6, item 2 of Proposition 35). For `k = 2` the kernel of
`ℬ_{2,h}` is `h^{-3/2} ∫_ℛ e^{ir(2d(x,y)-T)/h} C_h(r, x, y) dr` with `C_h` the symmetrization of
`A_{2,h}`; `C_h` and its first two `r` derivatives are bounded independently of `M` for `h` small
at each `M`, by (39), the uniform bounds for `U₀` on `𝒰` and item 1 of Lemma 39. Two integrations
by parts in `r` bound the kernel by `C h^{-3/2} (1 + |2d(x,y) - T|/h)^{-2}`; annuli of width `h`
have area `O(h)` on the support of `ζ₂`, so the rows and columns of the absolute kernel have
integrals `O(h^{-1/2})`, and the Schur test gives the bound. -/
theorem quadratic_locForm_bound (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hΞ : IsInternalCutoff Ξ) (hχ : IsTimeCutoff wt.T χT) {D : LocData S}
    (hD : IsLocalization β₀ wt Ξ χT D) (hD' : IsPositiveTimes wt Ξ χT D) :
    ∃ n : ℕ, ∀ {ι κ : Type} (s : ι → κ) (β : ι → Metric S) (h : ι → ℝ),
      (∀ i, β i ∈ D.U) → IsSteppedFamily n s β h → ∃ C : ℝ, EventuallyAtEachStep s h fun i ↦
        ∀ u : Fin 2 → S → ℂ,
          (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
          ‖locForm wt χT Ξ D.ν D.ζ₂ (β i) (h i) u‖ ≤
            C * h i ^ (-(1 / 2 : ℝ)) * lpNorm (β i) 2 (u 0) * lpNorm (β i) 2 (u 1) := by
  obtain ⟨n₁, hK⟩ := norm_locKernel2_le β₀ wt hΞ hχ hD hD'
  obtain ⟨n₂, hA⟩ := vol_annulus_le β₀ wt hD
  refine ⟨max n₁ n₂, fun s β h hβ hst ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := hK s β h hβ (hst.mono (le_max_left _ _))
  obtain ⟨C₂, hC₂⟩ := hA β h hβ (hst.mono (le_max_right _ _)).1
  refine ⟨2 * |C₁| * |C₂|, fun M ↦ ?_⟩
  obtain ⟨a, ha, hh⟩ := hC₁ M
  refine ⟨a, ha, fun i hi hhi u hu ↦ ?_⟩
  have hpos := (hst.1.1 i).1
  have : SecondCountableTopology (WithMetric (β i)) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric (β i))
  have hKi := hh i hi hhi
  set K := locKernel2 wt χT Ξ D.ν D.ζ₂ (β i) (h i) with hKdef
  have hζ := hD.cutoffs.symm₂
  set c : ℝ := |C₁| * h i ^ (-(3 / 2 : ℝ)) with hc
  have hc0 : 0 ≤ c := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hpos.le _)
  set A : ℝ := c * (2 * |C₂| * h i) with hAdef
  have hA0 : 0 ≤ A := mul_nonneg hc0 (by positivity)
  -- the set of the row `y`
  set E : S → Set (WithMetric (β i)) := fun y ↦ {x | ![y, x.ofWithMetric] ∈ tsupport D.ζ₂}
    with hE
  have hEm : ∀ y, MeasurableSet (E y) := fun y ↦ by
    have hc : Continuous fun x : WithMetric (β i) ↦ (![y, x.ofWithMetric] : Fin 2 → S) :=
      continuous_pi fun j ↦ by
        fin_cases j
        · exact continuous_const
        · exact WithMetric.continuous_ofWithMetric
    exact ((isClosed_tsupport _).preimage hc).measurableSet
  -- the row integrals
  have hrowE : ∀ y, ∫⁻ x in E y, ENNReal.ofReal
      ((1 + |2 * gdist (β i) y x.ofWithMetric - wt.T| / h i)⁻¹ ^ 2) ∂vol (β i) ≤
      ENNReal.ofReal (2 * |C₂| * h i) := by
    intro y
    refine lintegral_decay_le (d := fun x : WithMetric (β i) ↦ gdist (β i) y x.ofWithMetric)
      ?_ (hEm y) hpos (abs_nonneg _) fun a w hw ↦ ?_
    · exact ((continuous_gdist (g := β i)).comp
        (continuous_const.prodMk WithMetric.continuous_ofWithMetric)).measurable
    · refine le_trans (le_of_eq ?_) ((hC₂ i y a w hw).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hw.le)))
      rfl
  set φ : S → WithMetric (β i) → ℝ := fun y x ↦
    c * (1 + |2 * gdist (β i) y x.ofWithMetric - wt.T| / h i)⁻¹ ^ 2 with hφ
  have hbound : ∀ x y : S, ‖K x y‖ ≤ c * (1 + |2 * gdist (β i) x y - wt.T| / h i)⁻¹ ^ 2 := by
    intro x y
    refine (hKi _ _).trans ?_
    rw [hc, mul_assoc |C₁|, mul_assoc C₁]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (Real.rpow_nonneg hpos.le _)
      (by positivity))
  have hint : ∀ y : S, ∫⁻ x : WithMetric (β i),
      (E y).indicator (fun x ↦ ENNReal.ofReal (φ y x)) x ∂vol (β i) ≤ ENNReal.ofReal A := by
    intro y
    rw [lintegral_indicator (hEm y)]
    calc ∫⁻ x in E y, ENNReal.ofReal (φ y x) ∂vol (β i)
        = ENNReal.ofReal c * ∫⁻ x in E y, ENNReal.ofReal
            ((1 + |2 * gdist (β i) y x.ofWithMetric - wt.T| / h i)⁻¹ ^ 2) ∂vol (β i) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x ↦ ?_
          rw [hφ, ENNReal.ofReal_mul hc0]
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (2 * |C₂| * h i) := mul_le_mul_right (hrowE y) _
      _ = ENNReal.ofReal A := by rw [← ENNReal.ofReal_mul hc0]
  have hrow : ∀ y : S, ∫⁻ x : WithMetric (β i), ‖K y x.ofWithMetric‖ₑ ∂vol (β i) ≤
      ENNReal.ofReal A := by
    intro y
    refine le_trans (lintegral_mono fun x ↦ ?_) (hint y)
    by_cases hx : x ∈ E y
    · rw [indicator_of_mem hx, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbound _ _)
    · rw [hKdef, locKernel2_eq_zero _ _ _ _ _ _ hx]
      simp
  have hcol : ∀ y : S, ∫⁻ x : WithMetric (β i), ‖K x.ofWithMetric y‖ₑ ∂vol (β i) ≤
      ENNReal.ofReal A := by
    intro y
    refine le_trans (lintegral_mono fun x ↦ ?_) (hint y)
    by_cases hx : ![x.ofWithMetric, y] ∈ tsupport D.ζ₂
    · have hx' : x ∈ E y := hζ.mem_tsupport_swap hx
      rw [indicator_of_mem hx', ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((hbound _ _).trans_eq ?_)
      rw [hφ, gdist_comm]
    · rw [hKdef, locKernel2_eq_zero _ _ _ _ _ _ hx]
      simp
  have hKc : Continuous fun p : S × S ↦ K p.1 p.2 :=
    continuous_locKernel2 wt hΞ hχ hD.cutoffs.smooth_ν hD.cutoffs.hasCompactSupport_ν
      hζ.smooth (β i) hpos
  have hu2 : ∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) 2 (vol (β i)) :=
    fun j ↦ (hu j).mono_exponent (by norm_num)
  have hτ : ∀ τ : Equiv.Perm (Fin 2), ‖∫ x : Fin 2 → WithMetric (β i),
      (∫ r in waveR, locKernel wt χT Ξ D.ν D.ζ₂ (β i) (h i) r fun j ↦ (x j).ofWithMetric) *
        ∏ j, u (τ j) (x j).ofWithMetric ∂(Measure.pi fun _ ↦ vol (β i))‖ ≤
      A * (lpNorm (β i) 2 (u 0) * lpNorm (β i) 2 (u 1)) := by
    intro τ
    have e : ∀ x : Fin 2 → WithMetric (β i),
        (∫ r in waveR, locKernel wt χT Ξ D.ν D.ζ₂ (β i) (h i) r fun j ↦ (x j).ofWithMetric) *
          ∏ j, u (τ j) (x j).ofWithMetric = K (x 0).ofWithMetric (x 1).ofWithMetric *
            (u (τ 0) (x 0).ofWithMetric * u (τ 1) (x 1).ofWithMetric) := by
      intro x
      have : (fun j ↦ (x j).ofWithMetric) = ![(x 0).ofWithMetric, (x 1).ofWithMetric] :=
        funext fun j ↦ by fin_cases j <;> rfl
      rw [this, Fin.prod_univ_two]
      rfl
    simp_rw [e]
    refine (norm_integral_pi_two_le (β i) hKc hA0 hrow hcol (hu2 _) (hu2 _)).trans_eq ?_
    rw [mul_assoc, lpNorm_perm_two]
  have hA : A = 2 * |C₁| * |C₂| * h i ^ (-(1 / 2 : ℝ)) := by
    rw [hAdef, hc]
    have : h i ^ (-(3 / 2 : ℝ)) * h i = h i ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add_one hpos.ne']
      norm_num
    rw [← this]
    ring
  have hN : 0 ≤ lpNorm (β i) 2 (u 0) * lpNorm (β i) 2 (u 1) :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  calc ‖locForm wt χT Ξ D.ν D.ζ₂ (β i) (h i) u‖
      ≤ ‖((Nat.factorial 2 : ℕ) : ℂ)⁻¹‖ * ∑ τ : Equiv.Perm (Fin 2), ‖∫ x : Fin 2 → WithMetric (β i),
          (∫ r in waveR, locKernel wt χT Ξ D.ν D.ζ₂ (β i) (h i) r fun j ↦ (x j).ofWithMetric) *
            ∏ j, u (τ j) (x j).ofWithMetric ∂(Measure.pi fun _ ↦ vol (β i))‖ := by
        rw [locForm, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖((Nat.factorial 2 : ℕ) : ℂ)⁻¹‖ * ∑ _τ : Equiv.Perm (Fin 2),
          A * (lpNorm (β i) 2 (u 0) * lpNorm (β i) 2 (u 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ hτ τ) (norm_nonneg _)
    _ = A * (lpNorm (β i) 2 (u 0) * lpNorm (β i) 2 (u 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        norm_num
        ring
    _ = _ := by rw [hA]; ring

/-- **The part of `𝒮^{[2]}` omitted by the internal cutoffs** (§8.6). In a nonzero summand of
`𝒮^{[2]} - 𝒮_Ξ^{[2]}` one frequency lies in `ℛ` and the other is at least `5`, so
`|G₂[μ_i, μ_j]| = |G₂(μ_i)|/(μ_j - μ_i) ≤ C h^{-1/2}` for `G₂(μ) = μ² F_h'(μ)`. Cauchy–Schwarz and
Parseval in a real eigenbasis and `∑_{μ_i ≤ 1} ‖v e_i‖² ≤ C h^{-2} ‖v‖²` (item 3 of Lemma 24,
with a constant independent of `M` for `h` small at each `M`, since `4πh² e^{-P}(x, x) =
1 + O_M(h^{2-2σ})` by (18)–(19)) give `C h^{-1/2} ‖v₁‖₂ ‖v₂‖₂` after the factor `2πh²`. -/
theorem quadratic_omitted_bound (wt : WaveTest) {Ξ : ℝ → ℝ} (hΞ : IsInternalCutoff Ξ) :
    ∃ n : ℕ, ∀ {ι κ : Type} (s : ι → κ) (β : ι → Metric S) (h : ι → ℝ),
      IsSteppedFamily n s β h → ∃ C : ℝ, EventuallyAtEachStep s h fun i ↦
        ∀ u : Fin 2 → S → ℂ,
          (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
          ‖traceForm (β i) (h i) (waveFn wt (h i)) 2 u -
              cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ 2 u‖ ≤
            C * h i ^ (-(1 / 2 : ℝ)) * lpNorm (β i) 2 (u 0) * lpNorm (β i) 2 (u 1) := by
  obtain ⟨n, hn⟩ := lemma24_band_sum (X := S) (Or.inl rfl) 1
  obtain ⟨C₁, hC₁⟩ := cNorm_waveFn_le wt 1
  refine ⟨n, fun s β h hst ↦ ?_⟩
  obtain ⟨C₂, hC₂⟩ := hn β h (hst.1.mono (by exact_mod_cast le_rfl))
  refine ⟨Real.pi * |C₁| * |C₂| / 24, fun M ↦ ⟨1, one_pos, fun i _ _ u hu ↦ ?_⟩⟩
  have hh := hst.1.1 i
  set hi := h i
  have hpos : 0 < hi := hh.1
  set F := waveFn wt hi
  set G := Gk F 2 with hGdef
  have hF := waveFn_isTest wt hi
  -- the bounds of `G = μ² F'`
  have hR : waveRplus ^ 2 < 1 / 2 := by
    have h3 : (1.7 : ℝ) < √3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have : 1 / √3 < 0.6 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have h0 : 0 < 1 / √3 := by positivity
    simp only [waveRplus]
    nlinarith
  set a := (waveRplus ^ 2 + 1 / 2) / 2
  have ha : a ≤ 1 / 2 := by simp only [a]; linarith
  have hG0 : ∀ u, a ≤ u → G u = 0 := by
    intro u hu
    have hu' : waveRplus ^ 2 < u := by simp only [a] at hu; linarith
    have := iteratedDeriv_eq_zero_of_gt hF.2 1 hu'
    rw [iteratedDeriv_one] at this
    simp only [hGdef, Gk]
    rw [show deriv F u = 0 from this, mul_zero]
  have hGc : ContDiff ℝ 1 G := by
    have hd : ContDiff ℝ ∞ (deriv F) := hF.1.iterate_deriv 1
    exact ((Complex.ofRealCLM.contDiff.pow 2).mul hd).of_le (by exact_mod_cast le_top)
  set Mb := |C₁| * hi ^ (-(1 / 2 : ℝ)) / 4 with hMb
  have hM : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ‖G u‖ ≤ Mb := by
    intro u hu
    have h1 : ‖iteratedDeriv 1 F u‖ ≤ cNorm 1 F := hF.norm_iteratedDeriv_le_cNorm le_rfl hu.1
    rw [iteratedDeriv_one] at h1
    have h2 := hC₁ hi ⟨hpos, hh.2⟩
    have h3 : cNorm 1 F ≤ |C₁| * hi ^ (-(1 / 2 : ℝ)) := by
      refine h2.trans ?_
      norm_num
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hpos.le _)
    simp only [hGdef, Gk, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hu.1]
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
    calc u ^ 2 * ‖deriv F u‖ ≤ 1 / 4 * (|C₁| * hi ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hu2 (h1.trans h3) (norm_nonneg _) (by norm_num)
      _ = Mb := by rw [hMb]; ring
  -- the band sum
  have hband : ∀ x : WithMetric (β i), ∑' j, (if hi ^ 2 * eigenvalue (β i) j ≤ 1 then
      eigenfunction (β i) j x ^ 2 else 0) ≤ |C₂| * hi ^ (-2 : ℤ) := by
    intro x
    have := hC₂ i x.ofWithMetric
    simp only [one_pow, toW, WithMetric.toWithMetric_ofWithMetric] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (zpow_nonneg hpos.le _))
  have hτ : ∀ τ : Equiv.Perm (Fin 2), ‖cyclicSum (β i) hi G (fun j ↦ mulOp (β i) (u (τ j))) -
      cyclicSum (β i) hi G (fun j ↦ opP (β i) hi (fun μ ↦ (Ξ μ : ℂ)) * mulOp (β i) (u (τ j)))‖ ≤
      2 * (Mb / 24) * (|C₂| * hi ^ (-2 : ℤ)) *
        (lpNorm (β i) 2 (u 0) * lpNorm (β i) 2 (u 1)) := by
    intro τ
    have := norm_cyclicSum_two_sub_cut_le (β i) hpos hGc ha hG0 hM hΞ.mem_Icc hΞ.eq_one
      hΞ.eq_zero (u := u ∘ τ) (fun j ↦ hu (τ j)) hband
    refine this.trans_eq ?_
    simp only [Function.comp_apply]
    rw [mul_assoc _ (lpNorm (β i) 2 (u (τ 0))), lpNorm_perm_two]
  have hdiff : traceForm (β i) hi F 2 u - cutTraceForm (β i) hi F Ξ 2 u =
      (-1) ^ 2 / 2 * (4 * Real.pi * hi ^ 2) * ((Nat.factorial 2 : ℕ) : ℂ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin 2), (cyclicSum (β i) hi G (fun j ↦ mulOp (β i) (u (τ j))) -
          cyclicSum (β i) hi G (fun j ↦ opP (β i) hi (fun μ ↦ (Ξ μ : ℂ)) *
            mulOp (β i) (u (τ j)))) := by
    rw [traceForm, cutTraceForm, Finset.sum_sub_distrib, mul_sub]
    norm_num
    rfl
  have hN : 0 ≤ lpNorm (β i) 2 (u 0) * lpNorm (β i) 2 (u 1) :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [hdiff, norm_mul]
  have hc : ‖(-1) ^ 2 / 2 * (4 * Real.pi * hi ^ 2) * ((Nat.factorial 2 : ℕ) : ℂ)⁻¹‖ =
      Real.pi * hi ^ 2 := by
    have : (-1) ^ 2 / 2 * (4 * Real.pi * hi ^ 2) * ((Nat.factorial 2 : ℕ) : ℂ)⁻¹ =
        ((Real.pi * hi ^ 2 : ℝ) : ℂ) := by
      push_cast; norm_num; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hc]
  calc Real.pi * hi ^ 2 * ‖∑ τ : Equiv.Perm (Fin 2), (cyclicSum (β i) hi G
        (fun j ↦ mulOp (β i) (u (τ j))) - cyclicSum (β i) hi G
          (fun j ↦ opP (β i) hi (fun μ ↦ (Ξ μ : ℂ)) * mulOp (β i) (u (τ j))))‖
      ≤ Real.pi * hi ^ 2 * ∑ _τ : Equiv.Perm (Fin 2), 2 * (Mb / 24) *
          (|C₂| * hi ^ (-2 : ℤ)) * (lpNorm (β i) 2 (u 0) * lpNorm (β i) 2 (u 1)) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ hτ τ))
          (by positivity)
    _ = Real.pi * |C₁| * |C₂| / 24 * hi ^ (-(1 / 2 : ℝ)) * lpNorm (β i) 2 (u 0) *
          lpNorm (β i) 2 (u 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hMb]
        have : hi ^ 2 * hi ^ (-2 : ℤ) = 1 := by
          rw [zpow_neg, zpow_ofNat, mul_inv_cancel₀ (by positivity)]
        simp only [Nat.factorial, nsmul_eq_mul]
        push_cast
        linear_combination (Real.pi * |C₁| * |C₂| / 24 * hi ^ (-(1 / 2 : ℝ)) *
          lpNorm (β i) 2 (u 0) * lpNorm (β i) 2 (u 1)) * this

/-- **The quadratic coefficient (item 2 of Proposition 35).** The kernel of `ℬ_{2,h}` is
`h^{-3/2} ∫_ℛ e^{ir(2d(x,y)-T)/h} C_h(r, x, y) dr` with `C_h` and two `r` derivatives bounded
independently of `M` for small `h` (item 1 of Lemma 39 and the uniform bounds for `U₀`); two
integrations by parts in `r` and the Schur test bound `ℬ_{2,h}` by `C h^{-1/2}`. Item 3 of
Lemma 38 gives the same bound for `𝒮_Ξ^{[2]}`, and the part omitted by the internal cutoffs is
bounded through the divided differences `|G₂[μ_i, μ_j]| ≤ C h^{-1/2}` and item 3 of Lemma 24. -/
theorem prop35_quadratic (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hΞ : IsInternalCutoff Ξ) (hχ : IsTimeCutoff wt.T χT) {D : LocData S}
    (hD : IsLocalization β₀ wt Ξ χT D) (hD' : IsPositiveTimes wt Ξ χT D) :
    ∃ n : ℕ, ∀ {ι κ : Type} (s : ι → κ) (β : ι → Metric S) (h : ι → ℝ),
      (∀ i, β i ∈ D.U) → IsSteppedFamily n s β h → ∃ C : ℝ, EventuallyAtEachStep s h fun i ↦
        ∀ v : Fin 2 → S → ℂ,
          (∀ j, MemLp (fun x : WithMetric (β i) ↦ v j x.ofWithMetric) ∞ (vol (β i))) →
          ‖traceForm (β i) (h i) (waveFn wt (h i)) 2 v‖ ≤
            C * h i ^ (-(1 / 2 : ℝ)) * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) := by
  obtain ⟨n₁, h₁⟩ := quadratic_locForm_bound β₀ wt hΞ hχ hD hD'
  obtain ⟨n₂, h₂⟩ := quadratic_omitted_bound (S := S) wt hΞ
  refine ⟨max n₁ n₂, fun s β h hβ hst ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := h₁ s β h hβ (hst.mono (le_max_left _ _))
  obtain ⟨C₂, hC₂⟩ := h₂ s β h (hst.mono (le_max_right _ _))
  refine ⟨C₁ + C₂ + 1, fun M ↦ ?_⟩
  obtain ⟨σ, hσ, hbM⟩ := hst.2 M
  obtain ⟨C₃, hC₃⟩ := hD.quadratic σ hσ (fun i : {i // s i = M} ↦ β i) (fun i ↦ h i)
    (fun i ↦ hβ i) hbM 0
  obtain ⟨a₁, ha₁, hh₁⟩ := hC₁ M
  obtain ⟨a₂, ha₂, hh₂⟩ := hC₂ M
  set B := max C₃ 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  refine ⟨min (min a₁ a₂) (B⁻¹ ^ 2), by positivity, fun i hi hhi v hv ↦ ?_⟩
  have hpos := (hst.1.1 i).1
  have hlt1 : h i < a₁ := hhi.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt2 : h i < a₂ := hhi.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlt3 : h i < B⁻¹ ^ 2 := hhi.trans_le (min_le_right _ _)
  have e1 := hh₁ i hi hlt1 v hv
  have e2 := hh₂ i hi hlt2 v hv
  have e3 := hC₃ ⟨i, hi⟩ v hv
  simp only [pow_zero, mul_one] at e3
  -- `C₃ ≤ h^{-1/2}` for `h < B⁻²`
  have hC₃le : C₃ ≤ h i ^ (-(1 / 2 : ℝ)) := by
    have hsq : Real.sqrt (h i) < B⁻¹ := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hlt3
    have : B ≤ (Real.sqrt (h i))⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (Real.sqrt_pos.2 hpos)]
      exact hsq.le
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    exact (le_max_left _ _).trans this
  set N := lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) with hN
  have hN0 : 0 ≤ N := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hX : 0 ≤ h i ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hpos.le _
  have e3' : ‖cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ 2 v -
      locForm wt χT Ξ D.ν D.ζ₂ (β i) (h i) v‖ ≤ h i ^ (-(1 / 2 : ℝ)) * N := by
    calc _ ≤ C₃ * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) := e3
      _ = C₃ * N := by rw [hN]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₃le hN0
  calc ‖traceForm (β i) (h i) (waveFn wt (h i)) 2 v‖
      ≤ ‖traceForm (β i) (h i) (waveFn wt (h i)) 2 v -
            cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ 2 v‖ +
          ‖cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ 2 v -
            locForm wt χT Ξ D.ν D.ζ₂ (β i) (h i) v‖ +
          ‖locForm wt χT Ξ D.ν D.ζ₂ (β i) (h i) v‖ := by
        refine (norm_le_norm_add_norm_sub' _ (locForm wt χT Ξ D.ν D.ζ₂ (β i) (h i) v)).trans ?_
        rw [add_comm]
        gcongr
        refine (norm_sub_le_norm_sub_add_norm_sub _
          (cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ 2 v) _)
    _ ≤ C₂ * h i ^ (-(1 / 2 : ℝ)) * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) +
          h i ^ (-(1 / 2 : ℝ)) * N +
          C₁ * h i ^ (-(1 / 2 : ℝ)) * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) := by
        gcongr
    _ = (C₁ + C₂ + 1) * h i ^ (-(1 / 2 : ℝ)) * lpNorm (β i) 2 (v 0) *
          lpNorm (β i) 2 (v 1) := by
        rw [hN]
        ring

/-- **Item 3 of Proposition 35, the case of one argument of frequencies at most `ε`.** Take that
argument as `v₂` in the exclusion (item 1) and one of the others as `w`; item 3 of Lemma 24 gives
`‖w‖_∞ ≤ C_M h^{-1} ‖w‖₂`, absorbed by one more power of `h`. The wave form then has the same
bound by item 3. -/
theorem prop35_cubic_small (β₀ : Metric S) (wt : WaveTest) {Ξ χT : ℝ → ℝ}
    (hΞ : IsInternalCutoff Ξ) (hχ : IsTimeCutoff wt.T χT) {D : LocData S}
    (hD : IsLocalization β₀ wt Ξ χT D) :
    ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
      (∀ i, β i ∈ D.U) → IsBackground σ β h → ∀ L : ℕ, ∃ C : ℝ, ∀ i (v : Fin 3 → L2 (β i)),
        (∀ j, HasFreqIn (β i) (h i) (Icc 0 1.02) (v j)) →
        (∃ j, HasFreqIn (β i) (h i) (Icc 0 D.ε) (v j)) →
        ‖waveCoeff wt (β i) (h i) v‖ ≤ C * h i ^ L * ∏ j, ‖v j‖ ∧
          ‖waveForm wt (β i) (waveAmp wt χT Ξ D (β i)) (h i) v‖ ≤ C * h i ^ L * ∏ j, ‖v j‖ := by
  intro σ hσ ι β h hβ hb L
  obtain ⟨Cx, hCx⟩ := hD.exclusion σ hσ β h hβ hb 2 (by norm_num) (L + 1)
  obtain ⟨Cb, hCb⟩ := lpNorm_top_le_of_hasFreqIn hσ 1.02 β h hb
  obtain ⟨Cc, hCc⟩ := hD.cubic σ hσ β h hβ hb L
  have hcoeff : ∀ i (v : Fin 3 → L2 (β i)), (∀ j, HasFreqIn (β i) (h i) (Icc 0 1.02) (v j)) →
      (∃ j, HasFreqIn (β i) (h i) (Icc 0 D.ε) (v j)) →
      ‖waveCoeff wt (β i) (h i) v‖ ≤ |Cx| * |Cb| * h i ^ L * ∏ j, ‖v j‖ := by
    intro i v hv ⟨j₀, hj₀⟩
    have hh := hb.1 i
    obtain ⟨hw, hwn⟩ := hCb i (v (j₀ + 1)) (hv _)
    set v' : Fin 2 → L2 (β i) := ![v (j₀ + 2), v j₀]
    have hperm : (Fin.cons (ofL2 (β i) (v (j₀ + 1))) fun j ↦ ofL2 (β i) (v' j) :
        Fin 3 → S → ℂ) = (fun j ↦ ofL2 (β i) (v j)) ∘ Equiv.addRight (j₀ + 1) := by
      funext k
      fin_cases j₀ <;> fin_cases k <;> rfl
    have hx := hCx i (ofL2 (β i) (v (j₀ + 1))) v' hw
      (fun j hj ↦ by
        have : j = 0 := Fin.ext hj
        subst this
        exact hasFreqIn_of_subset (hv _) (Icc_subset_Icc le_rfl (by norm_num)))
      (fun j hj ↦ by
        have : j = 1 := by fin_cases j <;> simp_all
        subst this
        exact hj₀)
    rw [hperm, traceForm_perm] at hx
    have hprod : ‖v (j₀ + 1)‖ * ∏ j, ‖v' j‖ = ∏ j, ‖v j‖ := by
      simp only [Fin.prod_univ_two, Fin.prod_univ_three, v', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      fin_cases j₀ <;> simp <;> ring
    have hP : 0 ≤ ∏ j, ‖v' j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hhL : 0 ≤ h i ^ (L + 1) := pow_nonneg hh.1.le _
    have hN0 : 0 ≤ lpNorm (β i) ∞ (ofL2 (β i) (v (j₀ + 1))) := ENNReal.toReal_nonneg
    have hN : lpNorm (β i) ∞ (ofL2 (β i) (v (j₀ + 1))) ≤ |Cb| * (h i)⁻¹ * ‖v (j₀ + 1)‖ :=
      hwn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
        (inv_nonneg.2 hh.1.le)) (norm_nonneg _))
    calc ‖waveCoeff wt (β i) (h i) v‖
        ≤ Cx * h i ^ (L + 1) * lpNorm (β i) ∞ (ofL2 (β i) (v (j₀ + 1))) * ∏ j, ‖v' j‖ := hx
      _ = Cx * (h i ^ (L + 1) * lpNorm (β i) ∞ (ofL2 (β i) (v (j₀ + 1))) * ∏ j, ‖v' j‖) := by
          ring
      _ ≤ |Cx| * (h i ^ (L + 1) * lpNorm (β i) ∞ (ofL2 (β i) (v (j₀ + 1))) * ∏ j, ‖v' j‖) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (mul_nonneg hhL hN0) hP)
      _ ≤ |Cx| * (h i ^ (L + 1) * (|Cb| * (h i)⁻¹ * ‖v (j₀ + 1)‖) * ∏ j, ‖v' j‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN hhL) hP) (abs_nonneg _)
      _ = |Cx| * |Cb| * h i ^ L * (‖v (j₀ + 1)‖ * ∏ j, ‖v' j‖) := by
          rw [pow_succ]
          field_simp [hh.1.ne']
      _ = |Cx| * |Cb| * h i ^ L * ∏ j, ‖v j‖ := by rw [hprod]
  refine ⟨|Cx| * |Cb| + |Cc|, fun i v hv hsmall ↦ ?_⟩
  have hh := hb.1 i
  have hP : 0 ≤ h i ^ L * ∏ j, ‖v j‖ :=
    mul_nonneg (pow_nonneg hh.1.le _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have h1 := hcoeff i v hv hsmall
  have h2 := hCc i v hv
  rw [← waveForm_waveAmp β₀ wt hΞ hχ hD (β i) (hβ i) (h i) hh.1 v] at h2
  constructor
  · calc _ ≤ |Cx| * |Cb| * h i ^ L * ∏ j, ‖v j‖ := h1
      _ ≤ _ := by nlinarith [abs_nonneg Cc]
  · calc ‖waveForm wt (β i) (waveAmp wt χT Ξ D (β i)) (h i) v‖
        ≤ ‖waveCoeff wt (β i) (h i) v‖ +
          ‖waveCoeff wt (β i) (h i) v - waveForm wt (β i) (waveAmp wt χT Ξ D (β i)) (h i) v‖ := by
          rw [← norm_neg (waveCoeff _ _ _ _ - _), neg_sub]
          exact norm_le_norm_add_norm_sub' _ _ |>.trans_eq (by rw [add_comm]) |>.trans
            (by rw [add_comm])
      _ ≤ |Cx| * |Cb| * h i ^ L * ∏ j, ‖v j‖ + Cc * h i ^ L * ∏ j, ‖v j‖ := add_le_add h1 h2
      _ ≤ _ := by nlinarith [le_abs_self Cc]

/-- An internal cutoff `Ξ` exists. -/
theorem exists_internalCutoff : ∃ Ξ : ℝ → ℝ, IsInternalCutoff Ξ := by
  refine ⟨fun μ ↦ 1 - Real.smoothTransition ((μ - 25) / 11), ⟨?_, fun μ ↦ ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact contDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_id.sub contDiff_const).div_const _))
  · linarith [Real.smoothTransition.le_one ((μ - 25) / 11)]
  · linarith [Real.smoothTransition.nonneg ((μ - 25) / 11)]
  · intro μ hμ
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith [hμ.2]) (by norm_num)), sub_zero]
  · intro μ hμ
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith),
      sub_self]

/-- A time cutoff `χ_T` exists for every `T > 0`. -/
theorem exists_timeCutoff {T : ℝ} (hT : 0 < T) : ∃ χ : ℝ → ℝ, IsTimeCutoff T χ := by
  have hT5 : 0 < T / 5 := by positivity
  refine ⟨fun s ↦ Real.smoothTransition ((s - 3 * T / 5) / (T / 5)) *
    Real.smoothTransition ((9 * T / 5 - s) / (T / 5)), ⟨?_, fun s ↦ ?_, ?_, ?_⟩⟩
  · exact ((Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul
      ((Real.smoothTransition.contDiff (n := ⊤)).comp
        ((contDiff_const.sub contDiff_id).div_const _))
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · refine (closure_minimal (fun s hs ↦ ?_) isClosed_Icc).trans
      (Icc_subset_Ioo (show T / 2 < 3 * T / 5 by linarith) (show 9 * T / 5 < 2 * T by linarith))
    rw [Function.mem_support] at hs
    constructor
    · by_contra h
      apply hs
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith) hT5.le), zero_mul]
    · by_contra h
      apply hs
      rw [Real.smoothTransition.zero_of_nonpos (x := (9 * T / 5 - s) / (T / 5))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hT5.le), mul_zero]
  · filter_upwards [Ioo_mem_nhds (show 4 * T / 5 < T by linarith)
      (show T < 8 * T / 5 by linarith)] with s hs
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hT5]; linarith [hs.1]),
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hT5]; linarith [hs.2]), mul_one]

/-- **Proposition 35** (wave measurement). Let `(S, β₀)` be a closed connected surface. There is
`T₀ > 0`, depending only on `(S, β₀)`, such that for every wave test `(T, ω)` with `T < T₀` one
can choose a `C²` neighborhood `𝒰` of `β₀`, a number `ε > 0` and wave forms `𝒲^β_{T,ω}`,
`β ∈ 𝒰`, whose kernels satisfy (4) and conditions 1–3 following it (`IsWaveFamily`), with the
three estimates of the proposition (`IsWaveMeasurement`): frequency exclusions, the quadratic
bound and the cubic comparison. The choices do not depend on `M`. -/
theorem prop35_wave_measurement (β₀ : Metric S) :
    ∃ T₀ > 0, ∀ wt : WaveTest, wt.T < T₀ →
      ∃ (𝒰 : Set (Metric S)) (ε : ℝ) (B : Metric S → WaveAmplitude S),
        𝒰 ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀ ∧ 0 < ε ∧
        IsWaveFamily wt 𝒰 B ∧ IsWaveMeasurement wt 𝒰 ε B := by
  obtain ⟨T₀, hT₀, hL⟩ := lemma39_positive_times β₀
  obtain ⟨Ξ, hΞ⟩ := exists_internalCutoff
  refine ⟨T₀, hT₀, fun wt hT ↦ ?_⟩
  obtain ⟨χT, hχ⟩ := exists_timeCutoff wt.T_pos
  obtain ⟨D, hD, hD'⟩ := hL wt hT Ξ χT hΞ hχ
  refine ⟨D.U, D.ε, waveAmp wt χT Ξ D, hD.nhds, hD.ε_pos,
    waveAmp_isWaveFamily β₀ wt hΞ hχ hD hD', ⟨hD.trace, hD.exclusion,
    prop35_quadratic β₀ wt hΞ hχ hD hD', ?_, prop35_cubic_small β₀ wt hΞ hχ hD⟩⟩
  intro σ hσ ι β h hβ hb L
  obtain ⟨C, hC⟩ := hD.cubic σ hσ β h hβ hb L
  refine ⟨C, fun i v hv ↦ ?_⟩
  rw [waveForm_waveAmp β₀ wt hΞ hχ hD (β i) (hβ i) (h i) (hb.1 i).1 v]
  exact hC i v hv

end Proof

/-! ### The wave forms of Proposition 10 -/

section Forms

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- **The wave forms of Proposition 10** (beginning of §9). By Proposition 35 applied at `g` and
at `b`, with the smaller of the two time bounds: for every finite list of wave tests with
`T < T₀` there are `C²` neighborhoods `𝒰_X` of `g` and `𝒰` of `b` and wave forms on both, with
conditions 1–3 following (4) and the estimates of Proposition 35, for every test of the list; the
neighborhood `𝒰` is the intersection of the neighborhoods of the tests. -/
theorem exists_waveForms (g : Metric X) (b : Metric Y) :
    ∃ T₀ > 0, ∀ (ι : Type) [Finite ι] (test : ι → WaveTest), (∀ l, (test l).T < T₀) →
      ∃ (𝒰X : Set (Metric X)) (𝒰 : Set (Metric Y)) (εX εY : ι → ℝ)
        (BX : ι → Metric X → WaveAmplitude X) (BY : ι → Metric Y → WaveAmplitude Y),
        𝒰X ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology g ∧
        𝒰 ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology b ∧
        (∀ l, 0 < εX l ∧ IsWaveFamily (test l) 𝒰X (BX l) ∧
          IsWaveMeasurement (test l) 𝒰X (εX l) (BX l)) ∧
        (∀ l, 0 < εY l ∧ IsWaveFamily (test l) 𝒰 (BY l) ∧
          IsWaveMeasurement (test l) 𝒰 (εY l) (BY l)) := by
  obtain ⟨TX, hTX, hX⟩ := prop35_wave_measurement g
  obtain ⟨TY, hTY, hY⟩ := prop35_wave_measurement b
  refine ⟨min TX TY, lt_min hTX hTY, fun ι _ test hT ↦ ?_⟩
  have hX' := fun l ↦ hX (test l) ((hT l).trans_le (min_le_left _ _))
  have hY' := fun l ↦ hY (test l) ((hT l).trans_le (min_le_right _ _))
  choose UX εX BX hUX hεX hBX hMX using hX'
  choose UY εY BY hUY hεY hBY hMY using hY'
  refine ⟨⋂ l, UX l, ⋂ l, UY l, εX, εY, BX, BY, ?_, ?_, fun l ↦ ⟨hεX l, ?_, ?_⟩,
    fun l ↦ ⟨hεY l, ?_, ?_⟩⟩
  · let := ContMDiffRiemannianMetric.chartC2Topology (I := 𝓡 2) (M := X)
    exact Filter.iInter_mem.2 hUX
  · let := ContMDiffRiemannianMetric.chartC2Topology (I := 𝓡 2) (M := Y)
    exact Filter.iInter_mem.2 hUY
  · exact (hBX l).mono (iInter_subset _ l)
  · exact (hMX l).mono (iInter_subset _ l)
  · exact (hBY l).mono (iInter_subset _ l)
  · exact (hMY l).mono (iInter_subset _ l)

end Forms

end HearSurface
