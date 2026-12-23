module

public import Solution.HearSurface.Bridges
public import Solution.HearSurface.CubicProducts
public import Solution.HearSurface.Perturbation

/-!
# Bounds for the trace coefficients on the fields of §9

Tools for the smaller estimates of §9 (`Solution.HearSurface.ComparisonProof`).

* `ofL2_ae_eq`: the representative `ofL2` of a real field is its class.
* `norm_traceForm3_band_le`: (25) with Bernstein's inequality (item 3 of Lemma 24) for a field
  with bounded frequencies: `|𝒯_F^{[3]}(v, v, v)| ≤ C ‖F‖_{C^5} h⁻¹ ‖v‖₂³`, under the bounds (16)
  of a finite order.
* `hasFreqIn_perturbation_Icc`: the perturbation `V_h` has frequencies in `[0, R]` for every `R`
  above the labels.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The representative `ofL2` of a real field is its class. -/
theorem ofL2_ae_eq (η : Metric S) (v : L2 η) :
    (fun x : WithMetric η ↦ ofL2 η v x.ofWithMetric) =ᵐ[vol η] fun x ↦ ((v x : ℝ) : ℂ) :=
  Eventually.of_forall fun _ ↦ rfl

/-- **The cubic coefficient of a field with bounded frequencies** ((25) and item 3 of Lemma 24):
under the bounds (16) of an order depending on `σ`, `R` and `b`,
`|𝒯_F^{[3]}(v, v, v)| ≤ C ‖F‖_{C^5} h⁻¹ ‖v‖₂³` for every test `F` of support in `[0, b]` and
every real field `v` with frequencies in `[0, R]`. -/
theorem norm_traceForm3_band_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R b : ℝ) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric S} {h : ι → ℝ}, HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ F : ℝ → ℂ, IsTestFnBelow b F → ∀ i, ∀ v : L2 (β i),
        HasFreqIn (β i) (h i) (Icc 0 R) v →
        ‖traceForm (β i) (h i) F 3 (fun _ ↦ ofL2 (β i) v)‖ ≤
          C * cNorm 5 F * (h i)⁻¹ * ‖v‖ ^ 3 := by
  obtain ⟨n₁, h27⟩ := lemma27_trace_bound_test_order (X := S) hσ b 1
  obtain ⟨n₂, h24⟩ := lemma24_sup_le (X := S) hσ R
  refine ⟨max n₁ n₂, fun {ι} {β} {h} hb ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := h27 (hb.mono (by exact_mod_cast le_max_left n₁ n₂))
  obtain ⟨C₂, hC₂⟩ := h24 β h (hb.mono (by exact_mod_cast le_max_right n₁ n₂))
  refine ⟨|C₁| * |C₂|, fun F hF i v hv ↦ ?_⟩
  have hh := hb.1 i
  obtain ⟨w, hw, hwae, hwinf, -, hwn⟩ :=
    exists_isBandFn_of_hasFreqIn (β i) hh.1 isCompact_Icc v hv
  have hT : traceForm (β i) (h i) F 3 (fun _ ↦ ofL2 (β i) v) =
      traceForm (β i) (h i) F (1 + 2) (fun _ ↦ w) :=
    traceForm_congr_ae _ _ _ fun _ ↦ (ofL2_ae_eq _ v).trans hwae.symm
  rw [hT]
  have h1 := hC₁ F hF i (fun _ ↦ w) fun _ ↦ hwinf
  simp only [Fin.prod_univ_one] at h1
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hhi : 0 ≤ (h i)⁻¹ := inv_nonneg.2 hh.1.le
  have hinf : lpNorm (β i) ∞ w ≤ |C₂| * (h i)⁻¹ * ‖v‖ := by
    refine lpNorm_top_le hwinf.aestronglyMeasurable (by positivity) fun x ↦ ?_
    refine (hC₂ i w hw x).trans ?_
    rw [hwn]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hhi) hv0
  rw [hwn] at h1
  have hcF := cNorm_nonneg 5 F
  have hli := lpNorm_nonneg (β i) ∞ w
  calc ‖traceForm (β i) (h i) F (1 + 2) (fun _ ↦ w)‖
      ≤ C₁ * cNorm (1 + 4) F * ‖v‖ * ‖v‖ * lpNorm (β i) ∞ w := h1
    _ ≤ |C₁| * cNorm 5 F * ‖v‖ * ‖v‖ * lpNorm (β i) ∞ w := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hcF) hv0)
          hv0) hli
    _ ≤ |C₁| * cNorm 5 F * ‖v‖ * ‖v‖ * (|C₂| * (h i)⁻¹ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hinf (by positivity)
    _ = |C₁| * |C₂| * cNorm 5 F * (h i)⁻¹ * ‖v‖ ^ 3 := by ring

/-- The perturbation `V_h` has frequencies in `[0, R]` for every `R` at least the upper ends of
the labels. -/
theorem hasFreqIn_perturbation_Icc (g : Metric S) {N : ℕ} {lab : Labels N}
    {A : Fin N → ℝ → ℝ} (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) {R : ℝ}
    (hR : 1.005 ≤ R) (h : ℝ) (u : Fin N → L2 g) :
    HasFreqIn g h (Icc 0 R) (perturbation g h A u) := by
  obtain ⟨hsupp, B, hB⟩ := labelFilter_bounds hA
  unfold HasFreqIn perturbation
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ filterOp_indicator_filterOp g h (C := B)
    (show Function.support (A i) ⊆ Icc 0 R from
      fun p hp ↦ ⟨(hsupp i hp).1, (hsupp i hp).2.trans hR⟩) (hB i) (u i)

/-- The perturbations `V_h` are bounded in `L²`: `|A_i| ≤ 1` and `‖u_{i,h}‖² ≤ 1 + C h²`. -/
theorem norm_perturbation_le (g : Metric S) {N : ℕ} {lab : Labels N} {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) {u : ℝ → Fin N → L2 g}
    (hu : IsTrialFamily g u) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖perturbation g h A (u h)‖ ≤ C := by
  obtain ⟨-, B, hB⟩ := labelFilter_bounds hA
  obtain ⟨D, h₀, hh₀, -, hD⟩ := hu.exists_sqrt_sum_le
  refine ⟨N * (|B| * D), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
  unfold perturbation
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖filterOp g h (A i) (u h i)‖ ≤ ∑ _i : Fin N, |B| * D := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine ((filterOp g h (A i)).le_opNorm _).trans ?_
        refine mul_le_mul (norm_filterOp_le g h fun p ↦ (hB i p).trans (le_abs_self B)) ?_
          (norm_nonneg _) (abs_nonneg _)
        refine le_trans ?_ (hD h hh)
        refine Real.le_sqrt_of_sq_le ?_
        exact Finset.single_le_sum (f := fun j ↦ ‖u h j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)
    _ = N * (|B| * D) := by simp

/-- The bounds (16) with `σ = 0` do not depend on the scales: they hold with every scale
replaced by `1`. -/
theorem HasBounds16.zero_one {n : ℕ∞} {ι : Type*} {β : ι → Metric S} {h : ι → ℝ}
    (hb : HasBounds16 0 n β h) : HasBounds16 0 n β fun _ ↦ 1 := by
  obtain ⟨-, P, c, hc, hell, hC⟩ := hb
  refine ⟨fun _ ↦ ⟨one_pos, le_rfl⟩, P, c, hc, hell, fun j hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := hC j hj
  refine ⟨C, fun i p z hz k l ↦ ?_⟩
  have := hC i p z hz k l
  simpa using this

/-- A continuous function bounded almost everywhere for the volume of a metric is bounded
everywhere. -/
theorem abs_le_of_ae_abs_le (η : Metric S) {f : S → ℝ} (hf : Continuous f) {B : ℝ}
    (hae : ∀ᵐ x ∂(vol η), |f x.ofWithMetric| ≤ B) (y : S) : |f y| ≤ B := by
  have hc : Continuous fun x : WithMetric η ↦ |f x.ofWithMetric| :=
    (hf.comp WithMetric.continuous_ofWithMetric).abs
  have heq : (fun x : WithMetric η ↦ |f x.ofWithMetric|) = fun x ↦ min |f x.ofWithMetric| B := by
    refine (Continuous.ae_eq_iff_eq (vol η) hc (hc.min continuous_const)).1 ?_
    filter_upwards [hae] with x hx
    exact (min_eq_left hx).symm
  have := congrFun heq (WithMetric.toWithMetric η y)
  simp only at this
  change |f y| = min |f y| B at this
  rw [this]
  exact min_le_right _ _

/-- The semiclassical Sobolev embedding for finite sums of eigenfunctions, uniformly along a
family with the bounds (16) of order `2`. -/
theorem HasBounds16.exists_abs_eigenSum_le {σ : ℝ} {n : ℕ∞} {ι : Type*} {β : ι → Metric S}
    {h : ι → ℝ} (hb : HasBounds16 σ n β h) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (F : Finset ℕ) (d : ℕ → ℝ) (x : WithMetric (β i)),
      |∑ k ∈ F, d k * eigenfunction (β i) k x| ≤ C * (h i)⁻¹ *
        √(∑ k ∈ F, (1 + h i ^ 2 * eigenvalue (β i) k) ^ 2 * d k ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := hb.exists_abs_le_laplace_scaled hn
  refine ⟨2 * C, by positivity, fun i F d x ↦ ?_⟩
  obtain ⟨hh, hh1⟩ := hb.1 i
  set E := eigenbasis (β i)
  set u : C^∞⟮𝓡 2, WithMetric (β i); ℝ⟯ := ∑ k ∈ F, d k • E.eigenfn k with hu
  have hux : u x = ∑ k ∈ F, d k * eigenfunction (β i) k x := by
    rw [hu, ← ContMDiffMap.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have hn : ∀ a : ℕ → ℝ, ‖∑ k ∈ F, a k • E.basis k‖ = √(∑ k ∈ F, a k ^ 2) := fun a ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      E.basis.orthonormal.inner_sum]
    simp [sq]
  have h0 : SobolevH1.toLp (SobolevH1.ofSmooth u) = ∑ k ∈ F, d k • E.basis k := by
    rw [hu, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul, E.toLp_fn]
  have h1 : SobolevH1.toLp (SobolevH1.ofSmooth
      (smoothLaplaceBeltrami (𝓡 2) (WithMetric (β i)) u)) =
        ∑ k ∈ F, (d k * -eigenvalue (β i) k) • E.basis k := by
    rw [hu, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, E.laplace_fn k, map_smul, map_smul, map_smul, map_smul, E.toLp_fn, smul_smul]
    rfl
  have hle := hC i (h i) hh hh1 u x
  rw [hux, h0, h1, hn, hn] at hle
  set Q := ∑ k ∈ F, (1 + h i ^ 2 * eigenvalue (β i) k) ^ 2 * d k ^ 2
  have hl : ∀ k, 0 ≤ h i ^ 2 * eigenvalue (β i) k := fun k ↦
    mul_nonneg (sq_nonneg _) (eigenvalue_nonneg _ k)
  have b0 : √(∑ k ∈ F, d k ^ 2) ≤ √Q := Real.sqrt_le_sqrt <| Finset.sum_le_sum fun k _ ↦ by
    refine le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [hl k]))
  have b1 : h i ^ 2 * √(∑ k ∈ F, (d k * -eigenvalue (β i) k) ^ 2) ≤ √Q := by
    have e : h i ^ 2 = √((h i ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg (h i))).symm
    conv_lhs => rw [e]
    rw [← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
    calc (h i ^ 2) ^ 2 * (d k * -eigenvalue (β i) k) ^ 2
        = (h i ^ 2 * eigenvalue (β i) k) ^ 2 * d k ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hl k) (by linarith) 2) (sq_nonneg _)
  have hhi : 0 ≤ (h i)⁻¹ := inv_nonneg.2 hh.le
  calc _ ≤ _ := hle
    _ ≤ C * (h i)⁻¹ * (√Q + √Q) := by gcongr
    _ = _ := by ring

/-- **The semiclassical Sobolev embedding.** Under the bounds (16) of order `2`, every real
field `f` with `‖(1 + P) f‖₂ < ∞`, `P = h² Δ`, satisfies `‖f‖_∞ ≤ C h⁻¹ ‖(1 + P) f‖₂`.

The uniform elliptic sup bound at the scale `h` (`HasBounds16.exists_abs_le_laplace_scaled`)
gives this for the partial sums of the eigenfunction expansion. The partial sums converge to `f`
in `L²`, so a subsequence converges almost everywhere. -/
theorem ae_abs_le_scaledSobolev {σ : ℝ} (_hσ : σ = 0 ∨ σ = 2 / 5) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric S} {h : ι → ℝ}, HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ i, ∀ f : L2 (β i),
        Summable (fun j ↦ (1 + h i ^ 2 * eigenvalue (β i) j) ^ 2 *
          ⟪eigenvector (β i) j, f⟫_ℝ ^ 2) →
        ∀ᵐ x ∂(vol (β i)), |f x| ≤ C * (h i)⁻¹ *
          √(∑' j, (1 + h i ^ 2 * eigenvalue (β i) j) ^ 2 * ⟪eigenvector (β i) j, f⟫_ℝ ^ 2) := by
  refine ⟨2, fun {ι} {β} {h} hb ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hb.exists_abs_eigenSum_le (by norm_num)
  refine ⟨C, fun i f hs ↦ ?_⟩
  have hhi : 0 ≤ (h i)⁻¹ := inv_nonneg.2 (hb.1 i).1.le
  set d : ℕ → ℝ := fun j ↦ ⟪eigenvector (β i) j, f⟫_ℝ
  have hsum : HasSum (fun j ↦ d j • eigenvector (β i) j) f := by
    have := (eigenbasis (β i)).basis.hasSum_repr f
    simp only [HilbertBasis.repr_apply_apply] at this
    exact this
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hsum.tendsto_sum_nat).exists_seq_tendsto_ae
  have hae := ae_all_iff.2 fun m : ℕ ↦
    sum_smul_eigenvector_ae_eq' (β i) (Finset.range (φ m)) d
  filter_upwards [hφ, hae] with x hx hx'
  refine le_of_tendsto hx.abs (Eventually.of_forall fun m ↦ ?_)
  rw [hx' m]
  refine (hC i _ d x).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  exact hs.sum_le_tsum _ fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The semiclassical Sobolev embedding for the representative `ofL2`: it is essentially
bounded, with `‖f‖_∞ ≤ C h⁻¹ ‖(1 + P) f‖₂`. -/
theorem lpNorm_top_ofL2_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric S} {h : ι → ℝ}, HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ i, ∀ f : L2 (β i),
        Summable (fun j ↦ (1 + h i ^ 2 * eigenvalue (β i) j) ^ 2 *
          ⟪eigenvector (β i) j, f⟫_ℝ ^ 2) →
        MemLp (fun x : WithMetric (β i) ↦ ofL2 (β i) f x.ofWithMetric) ∞ (vol (β i)) ∧
        lpNorm (β i) ∞ (ofL2 (β i) f) ≤ |C| * (h i)⁻¹ *
          √(∑' j, (1 + h i ^ 2 * eigenvalue (β i) j) ^ 2 * ⟪eigenvector (β i) j, f⟫_ℝ ^ 2) := by
  obtain ⟨n, hn⟩ := ae_abs_le_scaledSobolev (S := S) hσ
  refine ⟨n, fun {ι} {β} {h} hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := hn hb
  refine ⟨C, fun i f hs ↦ ?_⟩
  have hh := hb.1 i
  set B := |C| * (h i)⁻¹ *
    √(∑' j, (1 + h i ^ 2 * eigenvalue (β i) j) ^ 2 * ⟪eigenvector (β i) j, f⟫_ℝ ^ 2)
  have hB : 0 ≤ B := by
    have := inv_nonneg.2 hh.1.le
    positivity
  have hbd : ∀ᵐ x ∂(vol (β i)), ‖ofL2 (β i) f x.ofWithMetric‖ ≤ B := by
    filter_upwards [hC i f hs] with x hx
    change ‖(((f : WithMetric (β i) → ℝ) x : ℝ) : ℂ)‖ ≤ B
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
      (inv_nonneg.2 hh.1.le)) (Real.sqrt_nonneg _))
  have hmeas : AEStronglyMeasurable (fun x : WithMetric (β i) ↦ ofL2 (β i) f x.ofWithMetric)
      (vol (β i)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  refine ⟨memLp_top_of_bound hmeas _ hbd, ?_⟩
  rw [lpNorm]
  exact ENNReal.toReal_le_of_le_ofReal hB (by
    rw [eLpNorm_exponent_top hmeas]; exact eLpNormEssSup_le_of_ae_bound hbd)

/-- **The cubic coefficient of a field of finite weighted norm** ((25) and the semiclassical
Sobolev embedding): `|𝒯_F^{[3]}(v, v, v)| ≤ C ‖F‖_{C^5} h⁻¹ ‖v‖₂² ‖(1 + P) v‖₂`. -/
theorem norm_traceForm3_scaledSobolev_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (b : ℝ) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric S} {h : ι → ℝ}, HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ F : ℝ → ℂ, IsTestFnBelow b F → ∀ i, ∀ v : L2 (β i),
        Summable (fun j ↦ (1 + h i ^ 2 * eigenvalue (β i) j) ^ 2 *
          ⟪eigenvector (β i) j, v⟫_ℝ ^ 2) →
        ‖traceForm (β i) (h i) F 3 (fun _ ↦ ofL2 (β i) v)‖ ≤
          C * cNorm 5 F * (h i)⁻¹ * ‖v‖ ^ 2 *
            √(∑' j, (1 + h i ^ 2 * eigenvalue (β i) j) ^ 2 * ⟪eigenvector (β i) j, v⟫_ℝ ^ 2) := by
  obtain ⟨n₁, h27⟩ := lemma27_trace_bound_test_order (X := S) hσ b 1
  obtain ⟨n₂, hS⟩ := lpNorm_top_ofL2_le (S := S) hσ
  refine ⟨max n₁ n₂, fun {ι} {β} {h} hb ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := h27 (hb.mono (by exact_mod_cast le_max_left n₁ n₂))
  obtain ⟨C₂, hC₂⟩ := hS (hb.mono (by exact_mod_cast le_max_right n₁ n₂))
  refine ⟨|C₁| * |C₂|, fun F hF i v hs ↦ ?_⟩
  have hh := hb.1 i
  obtain ⟨hinf, hle⟩ := hC₂ i v hs
  have h1 := hC₁ F hF i (fun _ ↦ ofL2 (β i) v) fun _ ↦ hinf
  simp only [Fin.prod_univ_one] at h1
  have hn : lpNorm (β i) 2 (ofL2 (β i) v) = ‖v‖ := by
    rw [lpNorm, eLpNorm_congr_ae (ofL2_ae_eq _ v), ← norm_ofRealL2 (β i) v, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (ofRealLp_ae_eq v).symm)
  change ‖traceForm (β i) (h i) F (1 + 2) fun _ ↦ ofL2 (β i) v‖ ≤ _
  rw [hn] at h1
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hcF := cNorm_nonneg 5 F
  have hli := lpNorm_nonneg (β i) ∞ (ofL2 (β i) v)
  calc ‖traceForm (β i) (h i) F (1 + 2) (fun _ ↦ ofL2 (β i) v)‖
      ≤ C₁ * cNorm (1 + 4) F * ‖v‖ * ‖v‖ * lpNorm (β i) ∞ (ofL2 (β i) v) := h1
    _ ≤ |C₁| * cNorm 5 F * ‖v‖ * ‖v‖ * lpNorm (β i) ∞ (ofL2 (β i) v) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hcF) hv0)
          hv0) hli
    _ ≤ |C₁| * cNorm 5 F * ‖v‖ * ‖v‖ * (|C₂| * (h i)⁻¹ *
          √(∑' j, (1 + h i ^ 2 * eigenvalue (β i) j) ^ 2 * ⟪eigenvector (β i) j, v⟫_ℝ ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by ring

/-- The `L²` norm of the representative `ofL2` is the norm of the field. -/
theorem lpNorm_two_ofL2 (η : Metric S) (v : L2 η) : lpNorm η 2 (ofL2 η v) = ‖v‖ := by
  rw [lpNorm, eLpNorm_congr_ae (ofL2_ae_eq _ v), ← norm_ofRealL2 η v, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (ofRealLp_ae_eq v).symm)

/-- **Hölder on a surface**: `‖v‖₁ ≤ √(area) ‖v‖₂`. -/
theorem lpNorm_one_le_sqrt_area (g : Metric S) {v : S → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) 2 (vol g)) :
    lpNorm g 1 v ≤ √(area g) * lpNorm g 2 v := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := vol g)
    (by norm_num) hv.aestronglyMeasurable
  have hfin : vol g univ ≠ ⊤ := measure_ne_top _ _
  have e : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [e] at h
  rw [lpNorm, lpNorm]
  calc (eLpNorm (fun x : WithMetric g ↦ v x.ofWithMetric) 1 (vol g)).toReal
      ≤ (eLpNorm (fun x : WithMetric g ↦ v x.ofWithMetric) 2 (vol g) *
          vol g univ ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hv.eLpNorm_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)) h
    _ = _ := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, area_eq_measureReal, Real.sqrt_eq_rpow,
          Measure.real]
        ring

/-- **Monotonicity of filtered norms**: `‖B(Q) W‖ ≤ ‖B'(Q) W‖` if `|B| ≤ |B'|`. -/
theorem norm_filterOp_le_norm_filterOp (η : Metric S) (h : ℝ) {B B' : ℝ → ℝ}
    (hB : ∃ C, ∀ p, |B p| ≤ C) (hB' : ∃ C, ∀ p, |B' p| ≤ C) (hle : ∀ p, |B p| ≤ |B' p|)
    (W : L2 η) : ‖filterOp η h B W‖ ≤ ‖filterOp η h B' W‖ := by
  have h1 := hasSum_inner_filterOp η h hB hB W W
  have h2 := hasSum_inner_filterOp η h hB' hB' W W
  rw [real_inner_self_eq_norm_sq] at h1 h2
  have hsq : ‖filterOp η h B W‖ ^ 2 ≤ ‖filterOp η h B' W‖ ^ 2 := by
    refine hasSum_le (fun i ↦ ?_) h1 h2
    set c := (eigenbasis η).basis.repr W i
    set p := h * √(eigenvalue η i)
    have e1 : B p * B p = |B p| * |B p| := (abs_mul_abs_self _).symm
    have e2 : B' p * B' p = |B' p| * |B' p| := (abs_mul_abs_self _).symm
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hle p) (hle p) (abs_nonneg _)
      ((abs_nonneg _).trans (hle p))) (mul_self_nonneg c)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- **A partition of the frequencies**: three bounded filters with sum one on `[0, ∞)` split
every field, at a scale `h ≥ 0`. -/
theorem filterOp_add_add_eq (η : Metric S) {h : ℝ} (hh : 0 ≤ h) {B₁ B₂ B₃ : ℝ → ℝ}
    (hB₁ : ∃ C, ∀ p, |B₁ p| ≤ C) (hB₂ : ∃ C, ∀ p, |B₂ p| ≤ C) (hB₃ : ∃ C, ∀ p, |B₃ p| ≤ C)
    (hsum : ∀ p, 0 ≤ p → B₁ p + B₂ p + B₃ p = 1) (W : L2 η) :
    filterOp η h B₁ W + filterOp η h B₂ W + filterOp η h B₃ W = W := by
  apply (eigenbasis η).basis.repr.injective
  ext i
  simp only [map_add, FunLike.coe_add, Pi.add_apply]
  rw [repr_filterOp η h hB₁, repr_filterOp η h hB₂, repr_filterOp η h hB₃, ← add_mul,
    ← add_mul, hsum _ (by positivity), one_mul]

/-- **Splitting a filter**: two bounded filters with sum `B` on `[0, ∞)` split `B(Q) W`, at a
scale `h ≥ 0`. -/
theorem filterOp_add_eq (η : Metric S) {h : ℝ} (hh : 0 ≤ h) {B₁ B₂ B : ℝ → ℝ}
    (hB₁ : ∃ C, ∀ p, |B₁ p| ≤ C) (hB₂ : ∃ C, ∀ p, |B₂ p| ≤ C) (hB : ∃ C, ∀ p, |B p| ≤ C)
    (hsum : ∀ p, 0 ≤ p → B₁ p + B₂ p = B p) (W : L2 η) :
    filterOp η h B₁ W + filterOp η h B₂ W = filterOp η h B W := by
  apply (eigenbasis η).basis.repr.injective
  ext i
  simp only [map_add, FunLike.coe_add, Pi.add_apply]
  rw [repr_filterOp η h hB₁, repr_filterOp η h hB₂, repr_filterOp η h hB, ← add_mul,
    hsum _ (by positivity)]

/-- A test for `[A, B]` has threshold above `A`. -/
theorem IsTestFor.lt_threshold {A B : ℝ} {χ : ℝ → ℝ} (hχ : IsTestFor A B χ) (hA : 0 ≤ A) :
    A < threshold χ := by
  obtain ⟨-, hne, -, hcs, hsupp⟩ := hχ
  have hnon : (tsupport χ).Nonempty := by
    obtain ⟨u, hu⟩ : ∃ u, χ u ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    exact ⟨u, subset_tsupport _ hu⟩
  have hmem := hsupp (hcs.isCompact.sInf_mem hnon)
  have h1 : A ^ 2 / 4 < sInf (tsupport χ) := hmem.1
  unfold threshold
  have h2 : A / 2 < √(sInf (tsupport χ)) := by
    rw [show A / 2 = √((A / 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

/-- **The quadratic coefficient of a field with bounded frequencies** ((25)): under the bounds
(16) of an order depending on `σ` and `b`, `|𝒯_F^{[2]}(v, v)| ≤ C ‖F‖_{C^4} ‖v‖₂²` for every
test `F` of support in `[0, b]` and every real field `v` with frequencies in `[0, R]`. -/
theorem norm_traceForm2_band_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R b : ℝ) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric S} {h : ι → ℝ}, HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ F : ℝ → ℂ, IsTestFnBelow b F → ∀ i, ∀ v : L2 (β i),
        HasFreqIn (β i) (h i) (Icc 0 R) v →
        ‖traceForm (β i) (h i) F 2 (fun _ ↦ ofL2 (β i) v)‖ ≤ C * cNorm 4 F * ‖v‖ ^ 2 := by
  obtain ⟨n, h27⟩ := lemma27_trace_bound_test_order (X := S) hσ b 0
  refine ⟨n, fun {ι} {β} {h} hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := h27 hb
  refine ⟨C, fun F hF i v hv ↦ ?_⟩
  have hh := hb.1 i
  obtain ⟨w, -, hwae, hwinf, -, hwn⟩ :=
    exists_isBandFn_of_hasFreqIn (β i) hh.1 isCompact_Icc v hv
  have hT : traceForm (β i) (h i) F 2 (fun _ ↦ ofL2 (β i) v) =
      traceForm (β i) (h i) F (0 + 2) (fun _ ↦ w) :=
    traceForm_congr_ae _ _ _ fun _ ↦ (ofL2_ae_eq _ v).trans hwae.symm
  rw [hT]
  have h1 := hC F hF i (fun _ ↦ w) fun _ ↦ hwinf
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
  rw [hwn] at h1
  refine h1.trans (le_of_eq ?_)
  ring

end HearSurface
