module

public import Solution.HearSurface.HeatInvariants.ConformalVariation
public import Solution.HearSurface.HeatInvariants.LocalEstimate

/-!
# The leading term of the heat invariants on a comparison class

This module and the modules in `HeatInvariants/` prove that
`(-1)^m I_m(ρ b) = d Q_m(ρ) + R` with `|R| ≤ ε ‖ρ‖²_{H^m} + C_ε`, for the metrics `ρ b` of a
comparison class and `m ≥ 3`. The proof uses no result of Gilkey or Zhou. Notation: `L` is
`div grad` for `b`, so `ρ⁻¹ L` is `div grad` for `ρ b`. This identity holds because the dimension
is two. `U_j` are the transport coefficients of `ρ b`, and `u_m(x) = U_m(x, x)`, so
`I_m(ρ b) = ∫ u_m dA_{ρ b}`.

**Step 1. The conformal variation.** Let `ρ₀, ρ₁` be factors, `f = ρ₁ - ρ₀` and `ρ_s = ρ₀ + s f`.
The derivative of the heat trace is
`∂_s Tr e^{-tΔ_s} = Tr((f/ρ_s) t Δ_s e^{-tΔ_s}) = -t ∂_t Tr((f/ρ_s) e^{-tΔ_s})`.
The coefficients of the expansions in `t` give
`I_m(ρ₁ b) - I_m(ρ₀ b) = (1 - m) ∫₀¹ ∫ f u_m[ρ_s] dA_b ds`.

**Step 2. The structure of `u_m`.** In a chart, let `𝒩` be the span of the products
`a(x, ρ) ∏_{i ≤ n} ∂^{α_i} ρ`, `|α_i| ≥ 1`, with `n ≥ 2` and `∑ |α_i| ≤ 2m`, or with
`∑ |α_i| ≤ 2m - 1`. Then
`u_m = -c_m ρ^{-m-1} L^m ρ` modulo `𝒩`, with `c_m = m · m! / (2m+1)!`.
For the proof, let `Φ(z) = d(w, z)²`. It solves `|∇Φ|² = 4Φ`, and
`(j - 1) U_j + ¼ (ΔΦ) U_j + ½ ⟨∇Φ, ∇U_j⟩ = Δ U_{j-1}` with `Δ = ρ⁻¹ L`. Let `h = z - w` and let `E` be
the Euler operator `h · ∂`. Write `q(h) = |h|²_{b(w)}`, `D = ∑ b^{ij}(w) ∂_i ∂_j`, `Φ = ρ(w) q + R`.
The derivatives at `z = w` satisfy, by induction on the order, modulo products of two factors with
derivatives and modulo terms of lower order,
* `(E - 1) R = (ρ(z) - ρ(w)) q`, so `(2n - 1) D^n R = 4 n² D^{n-1} ρ`;
* `E U_0 = ρ⁻¹ (ρ(z) - ρ(w)) - ¼ ρ⁻¹ D R`, so `D^n U_0 = -n / (2 (2n+1)) ρ⁻¹ D^n ρ`;
* `(j + E) U_j = ρ⁻¹ D U_{j-1}`, so `(j + 2n) D^n U_j = ρ⁻¹ D^{n+1} U_{j-1}`.
The last two items give `u_m = ρ^{-m} ((m-1)! / (2m-1)!) D^m U_0 = -c_m ρ^{-m-1} D^m ρ`.
Check: `κ = -Δ log ρ / 2` for flat `b`, so `u_1 = κ/3`, and the linear part of `u_2` is `Δκ/15`, as
in the literature.

**Step 3. The remainder.** Integrate by parts, so that no factor has more than `m` derivatives. By
Gagliardo–Nirenberg with `|dρ| ≤ C`, a product of factors of orders `l_i ≤ m` has integral at most
`C (1 + ‖ρ‖_{H^m})^θ`, `θ = ∑ (l_i - 1)/(m - 1)`. In `∫ f 𝒩` this exponent is less than two, except
for the terms `f a(x, ρ) ∂^α ρ ∂^β ρ`, `|α| = |β| = m`. These are at most `C ‖f‖_∞ ‖ρ‖²_{H^m}`.

**Step 4. The main term.** For even `m = 2q`, integration by parts gives, modulo the same errors,
`-c_m ∫ f ρ_s^{-m-1} L^m ρ_s = -c_m ∫ ρ_s^{-m-1} L^q f · L^q ρ_s`, and `L^q ρ_s = L^q ρ₀ + s L^q f`.
The factor `1 - m` and `∫₀¹ s ds = 1/2` give `d = (m - 1) c_m / 2 > 0`. For odd `m = 2q + 1` the
integration by parts gives `+c_m ∫ ρ_s^{-m-1} ⟨∇L^q f, ∇L^q ρ_s⟩`, which has the sign `(-1)^m`.
Check: `I_2 = ∫ κ²/15`, whose part of highest order is `(1/60) ∫ ρ⁻³ (Lρ)²`, and `d = 1/60` for
`m = 2`.

**Step 5. Compactness.** The factors of a comparison class are bounded and equicontinuous. So for
`δ > 0` finitely many factors `ρ₀` suffice for `‖ρ₁ - ρ₀‖_∞ ≤ δ`. The norms of these `ρ₀` and the
invariants `I_m(ρ₀ b)`, `b ∈ 𝒦`, are bounded by a constant that depends on `δ`. This makes the terms
with `‖f‖_∞` small.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty TauCeti.ManifoldWeakWhitney

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- **The factors of a comparison class are totally bounded in `C⁰`**, by the theorem of Arzelà
and Ascoli. -/
theorem ComparisonData.exists_finite_net (G : ComparisonData Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Set C^∞⟮𝓡 2, Y; ℝ⟯, F.Finite ∧ (∀ ρ ∈ F, G.IsFactor ρ) ∧
      ∀ ρ : C^∞⟮𝓡 2, Y; ℝ⟯, G.IsFactor ρ → ∃ ρ₀ ∈ F, ∀ y, |ρ y - ρ₀ y| ≤ δ := by
  let ι : C^∞⟮𝓡 2, Y; ℝ⟯ → BoundedContinuousFunction Y ℝ := fun ρ ↦
    BoundedContinuousFunction.mkOfCompact ⟨ρ, ρ.contMDiff.continuous⟩
  let A : Set (BoundedContinuousFunction Y ℝ) := ι '' {ρ | G.IsFactor ρ}
  have hA : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-(G.j : ℝ)) G.j) isCompact_Icc A ?_ ?_
    · rintro _ y ⟨ρ, hρ, rfl⟩
      exact ⟨by have := hρ.pos y; have : (0 : ℝ) ≤ G.j := Nat.cast_nonneg _
                change -(G.j : ℝ) ≤ ρ y; linarith [hρ.pos y], (hρ.2.1 y).2⟩
    · intro y
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      have hj : (0 : ℝ) < G.j := by exact_mod_cast G.j_pos
      filter_upwards [ball_mem_nhds (g := G.background) y (div_pos hε hj)] with y' hy'
      rintro ⟨_, ρ, hρ, rfl⟩
      change dist (ρ y) (ρ y') < ε
      rw [Real.dist_eq]
      refine (hρ.2.2 y y').trans_lt ?_
      have h1 : gdist G.background y y' < ε / G.j := hy'
      calc (G.j : ℝ) * gdist G.background y y' < G.j * (ε / G.j) := by gcongr
        _ = ε := by field_simp
  have htb : TotallyBounded A := hA.totallyBounded.subset subset_closure
  obtain ⟨t, htA, htf, ht⟩ := Metric.finite_approx_of_totallyBounded htb δ hδ
  choose! r hr hrt using fun u (hu : u ∈ t) ↦ htA hu
  refine ⟨r '' t, htf.image r, ?_, fun ρ hρ ↦ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact hr u hu
  · have := ht (mem_image_of_mem ι hρ)
    simp only [mem_iUnion, Metric.mem_ball] at this
    obtain ⟨u, hu, hd⟩ := this
    refine ⟨r u, mem_image_of_mem r hu, fun y ↦ ?_⟩
    have h1 := (BoundedContinuousFunction.dist_coe_le_dist (f := ι ρ) (g := u) y).trans hd.le
    rw [← hrt u hu] at h1
    rwa [Real.dist_eq] at h1

/-- The heat invariants of the metrics `ρ b`, for one `ρ` and `b` in a compact set. -/
theorem exists_abs_heatInvariant_conformal_le {K : Set (Metric Y)} (hK : IsCompact K) (m : ℕ)
    (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) (hρ : ∀ y, 0 < ρ y) :
    ∃ C, ∀ b ∈ K, |heatInvariant m (conformal b ρ)| ≤ C := by
  have := secondCountableTopology_metric (Y := Y)
  have h1 : Continuous fun b : Metric Y ↦ b.rescale ρ ρ.contMDiff hρ :=
    continuous_iff_seqContinuous.2 fun b bl hb ↦
      tendsto_rescale hb (ρ := fun _ ↦ ρ) tendsto_const_nhds (fun _ ↦ hρ) hρ
  have h2 : Continuous fun b : Metric Y ↦ heatInvariant m (conformal b ρ) := by
    simp only [conformal_of_pos _ ρ hρ, heatInvariant_eq_diagTransport]
    exact (continuous_diagTransport m).comp h1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h2.continuousOn
  exact ⟨C, hC⟩

/-- **The leading term of the heat invariants** on a comparison class (Steps 1 and 3 of the proof
of Lemma 4). -/
theorem abs_heatInvariant_sub_leadingTerm_le (G : ComparisonData Y) (m : ℕ) (hm : 3 ≤ m) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ b ∈ G.K, ∀ (ρ : Y → ℝ) (h : G.IsFactor ρ),
      |(-1) ^ m * heatInvariant m (b.rescale ρ h.1 h.pos) - d * leadingTerm m b ⟨ρ, h.1⟩| ≤
        ε * sobolevNorm m ⟨ρ, h.1⟩ ^ 2 + C := by
  obtain ⟨d, hd, H⟩ := varTerm_sub_leadingTerm_le G m hm
  refine ⟨d, hd, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, C, hC⟩ := H ε hε
  obtain ⟨F, hF, hFG, hnet⟩ := G.exists_finite_net hδ
  choose! A hA using fun ρ₀ (h : ρ₀ ∈ F) ↦
    exists_abs_heatInvariant_conformal_le G.isCompact_K m ρ₀ (hFG ρ₀ h).pos
  obtain ⟨B, hB⟩ := (hF.image fun ρ₀ ↦ |C| * (1 + sobolevNorm m ρ₀ ^ 2) + A ρ₀).bddAbove
  refine ⟨B, fun b hb ρ h ↦ ?_⟩
  set ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯ := ⟨ρ, h.1⟩
  have h₁ : G.IsFactor ρ₁ := h
  obtain ⟨ρ₀, hρ₀, hclose⟩ := hnet ρ₁ h₁
  have h₀ := hFG ρ₀ hρ₀
  obtain ⟨hint, hvar⟩ := heatInvariant_conformal_sub b ρ₀ ρ₁ h₀.pos h₁.pos m
  have hB' := hB (mem_image_of_mem _ hρ₀)
  have hA' := hA ρ₀ hρ₀ b hb
  rw [conformal_of_pos b ρ₁ h₁.pos] at hvar
  have hvar' : heatInvariant m (b.rescale ρ h.1 h.pos) = heatInvariant m (conformal b ρ₀) +
      (1 - m) * ∫ s in (0 : ℝ)..1, varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) m := by
    rw [← hvar]; exact (add_sub_cancel _ _).symm
  set q := d * leadingTerm m b ρ₁
  have hi1 := (hint.const_mul (1 - (m : ℝ))).const_mul ((-1) ^ m)
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ 2 * s * q) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ 2 * s * q).intervalIntegrable _ _
  have e2 : ∫ s in (0 : ℝ)..1, 2 * s * q = q := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have e1 := intervalIntegral.integral_sub hi1 hi2
  rw [e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at e1
  have hb1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ (-1) ^ m * ((1 - m) * varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) m) - 2 * s * q)
    (C := ε * sobolevNorm m ρ₁ ^ 2 + C * (1 + sobolevNorm m ρ₀ ^ 2)) fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      exact hC b hb ρ₀ ρ₁ h₀ h₁ hclose s ⟨hs.1.le, hs.2⟩
  rw [e1, sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hb1
  rw [hvar']
  have e3 : ((-1 : ℝ)) ^ m * (heatInvariant m (conformal b ρ₀) + (1 - m) *
      ∫ s in (0 : ℝ)..1, varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) m) - q =
      ((-1) ^ m * ((1 - m) * ∫ s in (0 : ℝ)..1, varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) m) - q) +
        (-1) ^ m * heatInvariant m (conformal b ρ₀) := by ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  have e4 : |(-1 : ℝ) ^ m * heatInvariant m (conformal b ρ₀)| =
      |heatInvariant m (conformal b ρ₀)| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [e4]
  have e5 : C * (1 + sobolevNorm m ρ₀ ^ 2) ≤ |C| * (1 + sobolevNorm m ρ₀ ^ 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hB'' : |C| * (1 + sobolevNorm m ρ₀ ^ 2) + A ρ₀ ≤ B := hB'
  linarith

end HearSurface
