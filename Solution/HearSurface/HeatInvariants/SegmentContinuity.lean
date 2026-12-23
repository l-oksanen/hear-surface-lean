module

public import Solution.HearSurface.HeatInvariants.Variation
public import Solution.HearSurface.Kernels.TransportLimit
public import Solution.HearSurface.Kernels.Galerkin
public import Solution.HearSurface.BackgroundBounds

/-!
# Continuity along the segments of conformal factors

* `sobolevNorm_segFactor_le`: the Sobolev norms of `ρ_s` are bounded.
* `tendsto_conformal_segFactor`: the metrics `ρ_s b` depend continuously on `s`.
* `continuousOn_varTerm`: the integral `∫ f U_m[ρ_s b](x, x) dA_b` depends continuously on `s`.
* `hasBounds16_segFactor`: the metrics `ρ_s b` satisfy the bounds (16) with `σ = 0`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty TauCeti.ManifoldWeakWhitney

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

theorem sobolevNorm_smul (m : ℕ) (c : ℝ) (f : C^∞⟮𝓡 2, Y; ℝ⟯) :
    sobolevNorm m (c • f) = |c| * sobolevNorm m f := by
  have h : complexify (c • f) = (c : ℂ) • complexify f := by
    ext x
    refine (Complex.ofReal_mul c (f x)).trans ?_
    rw [Algebra.smul_def, algebraMap_eq_complexSmoothConstants, ContMDiffMap.coe_mul, Pi.mul_apply,
      complexSmoothConstants_apply]
    rfl
  simp only [sobolevNorm, h, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]

theorem sobolevNorm_segFactor_le (m : ℕ) (ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sobolevNorm m (segFactor ρ₀ ρ₁ s) ≤ sobolevNorm m ρ₀ + sobolevNorm m ρ₁ := by
  have h : segFactor ρ₀ ρ₁ s = (1 - s) • ρ₀ + s • ρ₁ := by
    ext y
    change ρ₀ y + s * (ρ₁ y - ρ₀ y) = (1 - s) * ρ₀ y + s * ρ₁ y
    ring
  rw [h]
  refine (sobolevNorm_add_le _ _ _).trans ?_
  rw [sobolevNorm_smul, sobolevNorm_smul, abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.2 hs.2)]
  have h0 := sobolevNorm_nonneg m ρ₀
  have h1 := sobolevNorm_nonneg m ρ₁
  nlinarith [hs.1, hs.2]

/-- A sequence with bounded Sobolev norms that converges pointwise converges in `C^∞`. -/
theorem tendsto_of_sobolevNorm_le {u : ℕ → C^∞⟮𝓡 2, Y; ℝ⟯} {ul : C^∞⟮𝓡 2, Y; ℝ⟯}
    (hu : ∀ m, ∃ R, ∀ i, sobolevNorm m (u i) ≤ R) (hp : ∀ y, Tendsto (fun i ↦ u i y) atTop (𝓝 (ul y))) :
    Tendsto u atTop (𝓝 ul) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨φ, hφ, w, hw⟩ := exists_strictMono_tendsto_of_sobolevNorm_le (fun i ↦ u (ns i))
    fun m ↦ (hu m).imp fun R hR i ↦ hR _
  refine ⟨φ, ?_⟩
  have : w = ul := by
    ext y
    have h1 := ((ContMDiffMap.continuous_eval_const_manifoldWeakWhitney y).tendsto w).comp hw
    exact tendsto_nhds_unique h1 ((hp y).comp (hns.comp hφ.tendsto_atTop))
  rw [← this]
  exact hw

theorem tendsto_segFactor (ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯) {s : ℕ → ℝ} {sl : ℝ}
    (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (hl : Tendsto s atTop (𝓝 sl)) :
    Tendsto (fun i ↦ segFactor ρ₀ ρ₁ (s i)) atTop (𝓝 (segFactor ρ₀ ρ₁ sl)) := by
  refine tendsto_of_sobolevNorm_le (fun m ↦ ⟨_, fun i ↦ sobolevNorm_segFactor_le m ρ₀ ρ₁ (hs i)⟩)
    fun y ↦ ?_
  simp only [segFactor_apply]
  exact tendsto_const_nhds.add (hl.mul_const _)

/-- The metrics `ρ_s b` depend continuously on `s`. -/
theorem tendsto_conformal_segFactor (b : Metric Y) {ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯} (h₀ : ∀ y, 0 < ρ₀ y)
    (h₁ : ∀ y, 0 < ρ₁ y) {s : ℕ → ℝ} {sl : ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    (hsl : sl ∈ Icc (0 : ℝ) 1) (hl : Tendsto s atTop (𝓝 sl)) :
    Tendsto (fun i ↦ conformal b (segFactor ρ₀ ρ₁ (s i))) atTop
      (𝓝 (conformal b (segFactor ρ₀ ρ₁ sl))) := by
  simp only [conformal_of_pos b _ (segFactor_pos h₀ h₁ (hs _)),
    conformal_of_pos b _ (segFactor_pos h₀ h₁ hsl)]
  exact tendsto_rescale (b := fun _ ↦ b) tendsto_const_nhds (tendsto_segFactor ρ₀ ρ₁ hs hl) _ _

/-- The transport coefficients are continuous on the diagonal. -/
theorem continuous_transportX_diag (g : Metric Y) (j : ℕ) :
    Continuous fun x : Y ↦ transportX g j x x := by
  have h1 : ContMDiffOn _ 𝓘(ℝ) ∞ _ (nearDiag g) := contMDiffOn_transportCoeff g j
  have h2 : Continuous fun x : Y ↦ (toW g x, toW g x) :=
    (WithMetric.continuous_toWithMetric).prodMk (WithMetric.continuous_toWithMetric)
  refine h1.continuousOn.comp_continuous h2 fun x ↦ ?_
  show gdist g x x < injRad g
  rw [gdist_self]
  exact injRad_pos g

/-- **The transport coefficients of converging metrics converge uniformly on the diagonal.** -/
theorem tendstoUniformly_transportX_diag' {β : ℕ → Metric Y} (hβ : Tendsto β atTop (𝓝 (β 0)))
    (j : ℕ) : TendstoUniformly (fun n x ↦ transportX (β n) j x x) (fun x ↦ transportX (β 0) j x x)
      atTop := by
  have hb : HasBounds16 0 ⊤ β fun _ ↦ 1 := isBackground_of_tendsto' hβ (fun n ↦ n) (fun _ ↦ 1)
    fun _ ↦ ⟨one_pos, le_rfl⟩
  obtain ⟨r₀, hr₀, hinj, t, K₁, U, ρ, hL, hcov⟩ := hb.exists_logAtlas le_top
  rw [← tendstoUniformlyOn_univ]
  refine tendstoUniformlyOn_of_forall_tendsto_prod isCompact_univ
    (continuous_transportX_diag (β 0) j).continuousOn fun x _ ↦ ?_
  rw [nhdsWithin_univ]
  obtain ⟨p, hp, hx, hxU⟩ := hcov x
  have L := hL p hp
  have hF : ∀ N, ChartFamily (fun _ ↦ 1) N β p (K₁ p) := fun N ↦ by
    have := hb.chartFamily le_rfl (N := N) le_top p L.isCompact L.subset_target
    simpa using this
  obtain ⟨-, hdom⟩ := L.mem_logDom_of_gdist_lt (i := 0) hx hxU (x := x) (by rwa [gdist_self])
  have h1 := L.convTo_uC hβ hF j _ hdom
  have hc : Tendsto (fun y : Y ↦ (extChartAt (𝓡 2) p y, extChartAt (𝓡 2) p y)) (𝓝 x)
      (𝓝 (extChartAt (𝓡 2) p x, extChartAt (𝓡 2) p x)) :=
    (continuousAt_extChartAt' hx).prodMk (continuousAt_extChartAt' hx)
  have h2 := h1.comp (tendsto_fst.prodMk (hc.comp tendsto_snd) :
    Tendsto (fun q : ℕ × Y ↦ (q.1, (extChartAt (𝓡 2) p q.2, extChartAt (𝓡 2) p q.2)))
      (atTop ×ˢ 𝓝 x) _)
  simp only [uC_extChartAt (β 0) hx hx] at h2
  refine h2.congr' ?_
  filter_upwards [tendsto_snd.eventually (extChartAt_source_mem_nhds' hx)] with q hq
  exact uC_extChartAt (β q.1) hq hq j

theorem tendstoUniformly_transportX_diag {β : ℕ → Metric Y} {g : Metric Y}
    (hβ : Tendsto β atTop (𝓝 g)) (j : ℕ) :
    TendstoUniformly (fun n x ↦ transportX (β n) j x x) (fun x ↦ transportX g j x x) atTop := by
  let β' : ℕ → Metric Y := fun n ↦ Nat.casesOn n g β
  have h1 : Tendsto β' atTop (𝓝 (β' 0)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hβ
  have h2 := tendstoUniformly_transportX_diag' h1 j
  exact fun u hu ↦ (tendsto_add_atTop_nat 1).eventually (h2 u hu)

/-- **The variation integral is continuous along a segment of factors.** -/
theorem continuousOn_varTerm (b : Metric Y) {ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯} (h₀ : ∀ y, 0 < ρ₀ y)
    (h₁ : ∀ y, 0 < ρ₁ y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (m : ℕ) :
    ContinuousOn (fun s ↦ varTerm b (segFactor ρ₀ ρ₁ s) f m) (Icc 0 1) := by
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_iff_seqContinuous.2 fun s sl hs ↦ ?_
  have h1 := tendstoUniformly_transportX_diag (tendsto_conformal_segFactor b h₀ h₁
    (fun i ↦ (s i).2) sl.2 ((continuous_subtype_val.tendsto sl).comp hs)) m
  obtain ⟨M, hM⟩ := (isCompact_univ.image f.contMDiff.continuous).isBounded.exists_norm_le
  have hM' : ∀ y, ‖f y‖ ≤ |M| := fun y ↦ (hM _ ⟨y, trivial, rfl⟩).trans (le_abs_self M)
  have hf : Continuous (f : Y → ℝ) := f.contMDiff.continuous
  refine tendsto_integral_vol (β := fun _ ↦ b) (g := b) tendsto_const_nhds
    (F := fun i y ↦ f y * transportX (conformal b (segFactor ρ₀ ρ₁ (s i))) m y y)
    (F₀ := fun y ↦ f y * transportX (conformal b (segFactor ρ₀ ρ₁ sl)) m y y)
    (hf.mul (continuous_transportX_diag _ m)) (fun i ↦ hf.mul (continuous_transportX_diag _ m)) ?_
  rw [Metric.tendstoUniformly_iff] at h1 ⊢
  intro ε hε
  filter_upwards [h1 (ε / (|M| + 1)) (by positivity)] with i hi y
  have h2 := hi y
  rw [dist_eq_norm] at h2 ⊢
  rw [← mul_sub, norm_mul]
  calc ‖f y‖ * _ ≤ (|M| + 1) * ‖transportX (conformal b (segFactor ρ₀ ρ₁ sl)) m y y -
        transportX (conformal b (segFactor ρ₀ ρ₁ (s i))) m y y‖ := by
          gcongr; linarith [hM' y]
    _ < (|M| + 1) * (ε / (|M| + 1)) := by gcongr
    _ = ε := by field_simp

/-- The factors of a segment have a positive lower bound. -/
theorem exists_le_segFactor {ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯} (h₀ : ∀ y, 0 < ρ₀ y) (h₁ : ∀ y, 0 < ρ₁ y) :
    ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, c ≤ segFactor ρ₀ ρ₁ s y := by
  have key : ∀ ρ : C^∞⟮𝓡 2, Y; ℝ⟯, (∀ y, 0 < ρ y) → ∃ c > 0, ∀ y, c ≤ ρ y := fun ρ hρ ↦ by
    obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      ρ.contMDiff.continuous.continuousOn
    exact ⟨ρ y₀, hρ y₀, fun y ↦ hy₀ (mem_univ y)⟩
  obtain ⟨c₀, hc₀, H₀⟩ := key ρ₀ h₀
  obtain ⟨c₁, hc₁, H₁⟩ := key ρ₁ h₁
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, fun s hs y ↦ ?_⟩
  have e : segFactor ρ₀ ρ₁ s y = (1 - s) * ρ₀ y + s * ρ₁ y := by rw [segFactor_apply]; ring
  rw [e]
  have a := mul_le_mul_of_nonneg_left ((min_le_left c₀ c₁).trans (H₀ y)) (sub_nonneg.2 hs.2)
  have b := mul_le_mul_of_nonneg_left ((min_le_right c₀ c₁).trans (H₁ y)) hs.1
  linarith

/-- **The metrics `ρ_s b` satisfy the bounds (16)** with `σ = 0`. -/
theorem hasBounds16_segFactor (b : Metric Y) {ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯} (h₀ : ∀ y, 0 < ρ₀ y)
    (h₁ : ∀ y, 0 < ρ₁ y) {ι : Type*} (s : ι → ℝ) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i ∧ h i ≤ 1) :
    HasBounds16 0 ⊤ (fun i ↦ conformal b (segFactor ρ₀ ρ₁ (s i))) h := by
  obtain ⟨c, hc, hle⟩ := exists_le_segFactor h₀ h₁
  have := hasBounds16_rescale (𝒦 := {b}) isCompact_singleton (fun _ : ι ↦ b) (fun _ ↦ rfl)
    (fun i ↦ segFactor ρ₀ ρ₁ (s i)) hc (fun i ↦ hle _ (hs i)) h hh le_rfl fun l ↦
      ⟨sobolevNorm (l + 2) ρ₀ + sobolevNorm (l + 2) ρ₁, fun i ↦ by
        simpa using sobolevNorm_segFactor_le (l + 2) ρ₀ ρ₁ (hs i)⟩
  convert this using 2 with i
  exact conformal_of_pos b _ _

end HearSurface
