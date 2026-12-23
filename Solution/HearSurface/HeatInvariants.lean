module

public import Solution.HearSurface.HeatBound
public import Solution.HearSurface.HeatInvariants.Basic
public import Solution.HearSurface.HeatInvariants.LeadingTerm
public import Solution.HearSurface.Kernels

/-!
# §1.3 The heat invariants

Lemmas 3 and 4 for surfaces. The heat invariants are defined in
`Solution.HearSurface.HeatInvariants.Basic`. Lemma 3 is proved in §6.3 from Lemma 23, with the
diagonal formula `heatInvariant_eq_diagTransport` of `Solution.HearSurface.Kernels`.

Deviations from the paper:

* Lemma 3 is stated for surfaces only, since every partner of the challenge is a surface.
  The heat invariants `heatInvariant m g` are the coefficients of the asymptotic expansion of the
  heat trace, so they are determined by the spectrum by definition.
* Lemma 4 is stated in the Sobolev form (2) as `lemma4_heat_bound`, with the Sobolev norm
  `sobolevNorm` of `Solution.HearSurface.HeatBound`, and in the form in which the proof of Lemma 5
  uses it as `lemma4_compactness`: a sequence in a comparison class whose heat invariants are
  bounded has a subsequence converging in `C^∞` inside the class. The compactness form follows
  from the Sobolev form, the compactness of `𝒦`, the Sobolev embedding and the closedness of (1).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-! ### §1.3 The heat invariants -/

/-- **Lemma 3** (heat trace expansion), for surfaces.
1. `4πt Tr e^{-tΔ} → area` as `t ↓ 0`;
2. the expansion exists, with `I₀ = area`;
3. each `I_m` is continuous on `Met(Y)` in the `C^∞` topology. -/
theorem lemma3_heat_expansion :
    (∀ g : Metric X,
      Tendsto (fun t ↦ 4 * Real.pi * t * heatTrace g t) (𝓝[>] 0) (𝓝 (area g))) ∧
    (∀ g : Metric X, HasHeatExpansion (heatTrace g) (fun m ↦ heatInvariant m g) ∧
      heatInvariant 0 g = area g) ∧
    ∀ m, Continuous (heatInvariant m : Metric X → ℝ) := by
  have hI : ∀ m, (heatInvariant m : Metric X → ℝ) = fun g ↦ diagTransport g m :=
    fun m ↦ funext fun g ↦ heatInvariant_eq_diagTransport g m
  refine ⟨fun g ↦ ?_, fun g ↦ ⟨?_, ?_⟩, fun m ↦ ?_⟩
  · have h0 := hasHeatExpansion_diagTransport g 0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
      diagTransport_zero] at h0
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto' 0 0 rfl)
    have := (h0.trans_tendsto ht).add_const (area g)
    simpa using this
  · simpa only [hI] using hasHeatExpansion_diagTransport g
  · rw [heatInvariant_eq_diagTransport, diagTransport_zero]
  · rw [hI]; exact continuous_diagTransport m

/-- Isospectral surfaces have the same area. -/
theorem Isospectral.area_eq {g : Metric X} {b : Metric Y} (h : Isospectral g b) :
    area g = area b := by
  have hg := (lemma3_heat_expansion (X := X)).1 g
  have hb := (lemma3_heat_expansion (X := Y)).1 b
  simp only [h.heatTrace_eq] at hg
  exact tendsto_nhds_unique hg hb

/-- **Steps 1 and 3 of the proof of Lemma 4** (the leading term of the heat invariant). There is
`d > 0` such that on a comparison class `(-1)^m I_m(ρ b_*) = d Q_m(ρ) + R_m` with
`|R_m| ≤ ε ‖ρ‖²_{H^m} + C_ε` for every `ε > 0`, where `Q_m` is `leadingTerm m b_* ρ`.

Step 1 is Gilkey's formula in Zhou's form (P. Gilkey, *Invariance theory, the heat equation and
the Atiyah–Singer index theorem*; C. Zhou, *Compactness of isospectral compact manifolds with
bounded curvatures*, Pacific J. Math. 181 (1997), Theorem 2.1): the two leading terms of
`(-1)^m I_m(γ)` are positive multiples of `∫ |∇^{m-2} R|²` and `∫ |∇^{m-2} τ|²`, so on a surface
`(-1)^m I_m(γ) = d_m ∫ |∇_γ^{m-2} κ_γ|²_γ dA_γ + ∫ E_m(γ) dA_γ`. With the normalization
`4πt Tr e^{-tΔ} = ∑ I_m t^m` of `heatInvariant`, Zhou's `a_m` is `I_m`. The conformal change
`κ_γ = ρ^{-1} (κ_* - ½ Δ_* log ρ)`, with `Δ_* = div grad`, then shows that the remainder
`(-1)^m I_m(γ) - d Q_m(ρ)` consists of integrals of products of derivatives of `ρ` of total order at most `2m`, with at most one factor
of order `m`. Step 3 bounds these by `ε ‖ρ‖²_{H^m} + C_ε`, with the Gagliardo–Nirenberg
inequality `gagliardoNirenberg` and the bound `|ρ| + |dρ| ≤ C` of (1). See `leadingTerm` for the
form of `Q_m`. The proof in `Solution.HearSurface.HeatInvariants.LeadingTerm` uses the conformal
variation of the heat trace in the place of Gilkey's formula. -/
theorem heatInvariant_sub_leadingTerm_le (G : ComparisonData Y) (m : ℕ) (hm : 3 ≤ m) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ b ∈ G.K, ∀ (ρ : Y → ℝ) (h : G.IsFactor ρ),
      |(-1) ^ m * heatInvariant m (b.rescale ρ h.1 h.pos) - d * leadingTerm m b ⟨ρ, h.1⟩| ≤
        ε * sobolevNorm m ⟨ρ, h.1⟩ ^ 2 + C :=
  abs_heatInvariant_sub_leadingTerm_le G m hm

/-- **Lemma 4** (heat bound). For a comparison class (1) and `m ≥ 3` there are constants
`c_m, C_m > 0` such that for every representation `γ = ρ b_*` allowed by (1),
`c_m ‖ρ‖²_{H^m} - C_m ≤ (-1)^m I_m(γ) ≤ C_m (1 + ‖ρ‖²_{H^m})`. -/
theorem lemma4_heat_bound (G : ComparisonData Y) (m : ℕ) (hm : 3 ≤ m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b ∈ G.K, ∀ (ρ : Y → ℝ) (h : G.IsFactor ρ),
      c * sobolevNorm m ⟨ρ, h.1⟩ ^ 2 - C ≤
          (-1) ^ m * heatInvariant m (b.rescale ρ h.1 h.pos) ∧
        (-1) ^ m * heatInvariant m (b.rescale ρ h.1 h.pos) ≤
          C * (1 + sobolevNorm m ⟨ρ, h.1⟩ ^ 2) := by
  obtain ⟨d, hd, h13⟩ := heatInvariant_sub_leadingTerm_le G m hm
  obtain ⟨c, C, hc, hC, h2⟩ := exists_leadingTerm_bounds G m hm
  obtain ⟨C', hC'⟩ := h13 (d * c / 2) (by positivity)
  refine ⟨d * c / 2, d * C + d * c / 2 + |C'| + 1, by positivity, by positivity,
    fun b hb ρ h ↦ ?_⟩
  have hR := abs_le.mp (hC' b hb ρ h)
  have hQ := h2 b hb ρ h
  have hs := sq_nonneg (sobolevNorm m ⟨ρ, h.1⟩)
  have hC'abs := le_abs_self C'
  have hdQ1 := mul_le_mul_of_nonneg_left hQ.1 hd.le
  have hdQ2 := mul_le_mul_of_nonneg_left hQ.2 hd.le
  have hdcs : 0 ≤ d * c / 2 * sobolevNorm m ⟨ρ, h.1⟩ ^ 2 := by positivity
  have ha : 0 ≤ (|C'| + 1) * sobolevNorm m ⟨ρ, h.1⟩ ^ 2 := by positivity
  have hdC : 0 ≤ d * C := by positivity
  constructor <;> nlinarith

/-- The heat bound gives uniform Sobolev bounds on the conformal factors of comparison metrics
with bounded heat invariants. -/
theorem exists_sobolevNorm_le_of_bddAbove (G : ComparisonData Y) {b : ℕ → Metric Y}
    (hb : ∀ i, b i ∈ G.K) {ρ : ℕ → Y → ℝ} (hρ : ∀ i, G.IsFactor (ρ i))
    (hbdd : ∀ m, BddAbove (range fun i ↦
      |heatInvariant m ((b i).rescale (ρ i) (hρ i).1 (hρ i).pos)|)) (m : ℕ) :
    ∃ R, ∀ i, sobolevNorm m ⟨ρ i, (hρ i).1⟩ ≤ R := by
  obtain ⟨c, C, hc, -, hbd⟩ := lemma4_heat_bound G (m + 3) (by omega)
  obtain ⟨B, hB⟩ := hbdd (m + 3)
  refine ⟨Real.sqrt ((B + C) / c), fun i ↦ ?_⟩
  have h1 := (hbd (b i) (hb i) (ρ i) (hρ i)).1
  have h2 : (-1) ^ (m + 3) * heatInvariant (m + 3) ((b i).rescale (ρ i) (hρ i).1 (hρ i).pos)
      ≤ B := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hB (mem_range_self i)
  calc sobolevNorm m ⟨ρ i, (hρ i).1⟩ ≤ sobolevNorm (m + 3) ⟨ρ i, (hρ i).1⟩ :=
        sobolevNorm_mono (by omega) _
    _ ≤ Real.sqrt ((B + C) / c) := by
        apply Real.le_sqrt_of_sq_le
        rw [le_div_iff₀ hc]
        nlinarith

/-- **Lemma 4** (heat bound), in the form used by Lemma 5: a sequence in a comparison class whose
heat invariants are bounded for each `m` has a subsequence that converges in `C^∞` to a metric of
the class. -/
theorem lemma4_compactness (G : ComparisonData Y) (γ : ℕ → Metric Y)
    (hγ : ∀ i, γ i ∈ G.carrier)
    (hbdd : ∀ m, BddAbove (range fun i ↦ |heatInvariant m (γ i)|)) :
    ∃ γl ∈ G.carrier, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (γ ∘ φ) atTop (𝓝 γl) := by
  choose b hbK ρ hρ hγeq using hγ
  have := secondCountableTopology_metric (Y := Y)
  obtain ⟨bl, hbl, φ₁, hφ₁, hbφ⟩ := G.isCompact_K.tendsto_subseq hbK
  have hS := exists_sobolevNorm_le_of_bddAbove G hbK hρ (by simpa only [← hγeq] using hbdd)
  obtain ⟨φ₂, hφ₂, ρl, hρl⟩ := exists_strictMono_tendsto_of_sobolevNorm_le
    (fun i ↦ (⟨ρ (φ₁ i), (hρ (φ₁ i)).1⟩ : C^∞⟮𝓡 2, Y; ℝ⟯)) fun m ↦ by
      obtain ⟨R, hR⟩ := hS m
      exact ⟨R, fun i ↦ hR (φ₁ i)⟩
  have hfac : G.IsFactor ρl := G.isFactor_of_tendsto (fun i ↦ hρ (φ₁ (φ₂ i))) hρl
  refine ⟨bl.rescale ρl ρl.contMDiff hfac.pos, ⟨bl, hbl, ρl, hfac, rfl⟩, φ₁ ∘ φ₂,
    hφ₁.comp hφ₂, ?_⟩
  have := tendsto_rescale (hbφ.comp hφ₂.tendsto_atTop) hρl (fun i ↦ (hρ (φ₁ (φ₂ i))).pos)
    hfac.pos
  convert this using 1
  funext i
  exact hγeq _

end

end HearSurface
