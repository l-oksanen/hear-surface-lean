module

public import Solution.HearSurface.Wave
public import Solution.HearSurface.LocalTests

/-!
# Relations between the notions of §3–§5 and of §6–§7

The modules of §3–§5 (`Solution.HearSurface.Filters`, `Solution.HearSurface.Comparison`) and of
§6–§7 (`Solution.HearSurface.Kernels`, `Solution.HearSurface.LocalTests`) do not import each
other. This module relates their notions:

* a real field has frequencies in `I` (`HasFreqIn`) if and only if its complexification has
  frequencies in `I` (`HasFreqInC`): `hasFreqIn_iff_hasFreqInC`;
* the real test functions on `(0, ∞)` (`IsTestFn`) are the local tests (`IsLocalTest a b`) with
  `0 < a`: `isTestFn_iff_exists_isLocalTest`; a test function on `(0, ∞)` is a test function of
  compact support in some `[0, R]` (`IsTestFnBelow`): `IsTestFn.exists_isTestFnBelow`;
* the squared circumradius of §3.2 (`circumSq`) is the squared circumradius of §7.3
  (`cubicCircumSq`): `cubicCircumSq_eq_circumSq`;
* the perturbed metric `(1 + τ V) g` of (3) (`perturbedMetric`) is the conformal metric of §6.5
  (`conformal`): `perturbedMetric_eq_conformal`;
* the plane wave with a real amplitude (`planeWave`) is the plane wave with the complexified
  amplitude (`planeWaveC`): `planeWave_eq_planeWaveC`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The inclusion of the real `L²` into the complex `L²` is injective. -/
theorem ofRealL2_injective (η : Metric S) : Function.Injective (ofRealL2 η) := by
  intro u v huv
  have h : ⟪ofRealL2 η (u - v), ofRealL2 η (u - v)⟫_ℂ = 0 := by
    rw [map_sub, huv, sub_self, inner_zero_left]
  rw [inner_ofRealLp, Complex.ofReal_eq_zero, real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))

/-- The complex frequency filter of a real filter extends the real one. -/
theorem filterOpC_ofRealL2 (η : Metric S) (h : ℝ) {A : ℝ → ℝ}
    (hA : ∃ C, ∀ p, |A p| ≤ C) (u : L2 η) :
    filterOpC η h (fun p ↦ (A p : ℂ)) (ofRealL2 η u) = ofRealL2 η (filterOp η h A u) := by
  obtain ⟨C, hC⟩ := hA
  exact funCalcC_ofRealL2 η (f := fun lam ↦ A (h * √lam))
    ⟨C, fun lam _ ↦ by simpa [Real.norm_eq_abs] using hC _⟩ u

/-- A real field has frequencies in `I` if and only if its complexification has frequencies
in `I`. -/
theorem hasFreqIn_iff_hasFreqInC (η : Metric S) (h : ℝ) (I : Set ℝ) (u : L2 η) :
    HasFreqIn η h I u ↔ HasFreqInC η h I (ofRealL2 η u) := by
  have hI : (I.indicator 1 : ℝ → ℂ) = fun p ↦ ((I.indicator (fun _ ↦ (1 : ℝ)) p : ℝ) : ℂ) := by
    funext p
    by_cases hp : p ∈ I <;> simp [hp]
  have hb : ∃ C, ∀ p, |I.indicator (fun _ ↦ (1 : ℝ)) p| ≤ C :=
    ⟨1, fun p ↦ by by_cases hp : p ∈ I <;> simp [hp]⟩
  rw [HasFreqIn, HasFreqInC, hI, filterOpC_ofRealL2 η h hb]
  exact (ofRealL2_injective η).eq_iff.symm

/-- The real test functions on `(0, ∞)` are the local tests with support in an interval
`[a, b]` with `0 < a`. -/
theorem isTestFn_iff_exists_isLocalTest (χ : ℝ → ℝ) :
    IsTestFn χ ↔ ∃ a b : ℝ, 0 < a ∧ IsLocalTest a b χ := by
  constructor
  · intro hχ
    have hK : IsCompact (tsupport χ) := hχ.hasCompactSupport
    rcases (tsupport χ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, 1, one_pos, hχ.smooth, by simp [he]⟩
    · refine ⟨sInf (tsupport χ), sSup (tsupport χ), hχ.tsupport_subset (hK.sInf_mem hne),
        hχ.smooth, ?_⟩
      exact fun x hx ↦ ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩
  · rintro ⟨a, b, ha, hs, hsupp⟩
    exact ⟨hs, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupp,
      hsupp.trans fun x hx ↦ ha.trans_le hx.1⟩

/-- A real test function on `(0, ∞)` is, as a complex function, a test function of compact
support in some `[0, R]`. -/
theorem IsTestFn.exists_isTestFnBelow {χ : ℝ → ℝ} (hχ : IsTestFn χ) :
    ∃ R, IsTestFnBelow R fun x ↦ (χ x : ℂ) := by
  obtain ⟨a, b, -, hs, hsupp⟩ := (isTestFn_iff_exists_isLocalTest χ).1 hχ
  refine ⟨b + 1, Complex.ofRealCLM.contDiff.comp hs, fun lam hlam ↦ ?_⟩
  have : χ lam = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
    linarith [(hsupp h).2]
  simp [this]

/-- The squared circumradius of §7.3 is the squared circumradius of §3.2. -/
theorem cubicCircumSq_eq_circumSq (q₁ q₂ q₃ : ℝ) :
    cubicCircumSq q₁ q₂ q₃ = circumSq q₁ q₂ q₃ := by
  rw [cubicCircumSq, circumSq, heron16]
  congr 1
  · ring
  · ring

/-- The perturbed metric `(1 + τ V) g` of (3) is the conformal metric with the factor
`1 + τ V`. -/
theorem perturbedMetric_eq_conformal (η : Metric S) (τ : ℝ) (V : S → ℝ) :
    perturbedMetric η τ V = conformal η fun x ↦ 1 + τ * V x :=
  rfl

/-- The plane wave with a real amplitude is the plane wave with the complexified amplitude. -/
theorem planeWave_eq_planeWaveC (x₀ : S) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    planeWave x₀ φ h θ = planeWaveC x₀ (fun z ↦ (φ z : ℂ)) h θ :=
  rfl

end HearSurface
