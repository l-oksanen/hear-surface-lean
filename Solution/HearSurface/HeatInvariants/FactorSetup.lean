module

public import TauCeti.Analysis.Calculus.DerivativeTest
public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Schwartz
public import Solution.HearSurface.HeatInvariants.ChartTransport
public import Solution.HearSurface.HeatInvariants.MainTerm
public import Solution.HearSurface.HeatInvariants.SegmentContinuity
public import Solution.HearSurface.Kernels.ChartVolume
public import Solution.HearSurface.Kernels.DensityLimit

/-!
# The factors of a comparison class in a chart

The segments `ρ_s = ρ₀ + s (ρ₁ - ρ₀)` of factors of a comparison class, with the metrics `b` of
the compact family, form a `JetSetup` in the chart at a point `x₀`: the unknown functions are `ρ_s`
and `ρ₁ - ρ₀`. The coefficients of the metrics `b` have uniform bounds. The Lipschitz bound of the
factors gives the bound of the first derivatives, and the Sobolev norms of `ρ₀` and `ρ₁` bound the
local `H^m` norms.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open TauCeti.Manifold
open scoped Manifold ContDiff TauCeti.MetricCInfty ENNReal Distributions

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance instNACGBilinFS : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinFS : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-! ### The first derivatives of Lipschitz functions -/

/-- **A Lipschitz function has bounded partial derivatives in a chart.** -/
theorem sq_pd1_rd_le (b : Metric Y) (x₀ : Y) {u : C^∞⟮𝓡 2, Y; ℝ⟯} {L : ℝ}
    (hu : ∀ y y', |u y - u y'| ≤ L * gdist b y y') {w : E2}
    (hw : w ∈ (extChartAt (𝓡 2) x₀).target) (i : Fin 2) :
    pdl [i] (rd x₀ u) w ^ 2 ≤ L ^ 2 * metricCoeff b x₀ i i w := by
  set one : C^∞⟮𝓡 2, Y; ℝ⟯ := ⟨fun _ ↦ 1, contMDiff_const⟩
  have h1 : ∀ y, 0 < one y := fun _ ↦ one_pos
  have hg : b = b.rescale one one.contMDiff h1 := (ContMDiffRiemannianMetric.rescale_one b).symm
  have hO := isOpen_extChartAt_target (I := 𝓡 2) x₀
  have hsu : Sm (rd x₀ u) w := by
    filter_upwards [hO.mem_nhds hw] with z hz using contDiffAt_rd x₀ u hz
  have hsv : Sm (fun z ↦ rd x₀ u z - rd x₀ u w) w := hsu.sub (Sm.const _)
  have hsp := sm_phC hw b
  set q : E2 → ℝ := fun z ↦ L ^ 2 * phC b x₀ w z -
    (rd x₀ u z - rd x₀ u w) * (rd x₀ u z - rd x₀ u w) with hq
  have hsq : Sm q w := ((Sm.const _).mul hsp).sub (hsv.mul hsv)
  have hmin : IsLocalMin q w := by
    have h0 : q w = 0 := by simp [hq, phC_self hg hw]
    filter_upwards [eventually_nearDiag hw b] with z hz
    rw [h0]
    have h2 : phC b x₀ w z = gdist b (ptC b x₀ z).ofWithMetric (ptC b x₀ w).ofWithMetric ^ 2 := by
      rw [gdist_eq_norm_normalLog hz.2]; rfl
    have h3 := hu ((extChartAt (𝓡 2) x₀).symm z) ((extChartAt (𝓡 2) x₀).symm w)
    rw [ptC_eq, ptC_eq] at h2
    change phC b x₀ w z = gdist b ((extChartAt (𝓡 2) x₀).symm z) ((extChartAt (𝓡 2) x₀).symm w) ^ 2
      at h2
    simp only [hq, h2]
    have h4 := sq_le_sq' (by linarith [abs_nonneg (u ((extChartAt (𝓡 2) x₀).symm z) -
      u ((extChartAt (𝓡 2) x₀).symm w))]) h3
    rw [sq_abs, mul_pow] at h4
    simp only [rd]
    nlinarith
  have hpos := (hmin.isPosSemidef_fderiv_fderiv (hsq.mono fun z hz ↦
    hz.differentiableAt (by simp))).nonneg (eb i)
  have h5 : pdl [i, i] q w = fderiv ℝ (fderiv ℝ q) w (eb i) (eb i) := by
    have h3 : DifferentiableAt ℝ (fderiv ℝ q) w :=
      (hsq.at.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    change fderiv ℝ (fun x ↦ fderiv ℝ q x (eb i)) w (eb i) = _
    rw [fderiv_clm_apply h3 (differentiableAt_const _)]
    simp
  have h6 : 0 ≤ pdl [i, i] q w := by rw [h5]; exact hpos
  have h7 := (pd_sub ((Sm.const (L ^ 2)).mul hsp) (hsv.mul hsv) [i, i]).self_of_nhds
  have h8 := (pd_const_mul hsp (L ^ 2) [i, i]).self_of_nhds
  have h9 := (pd_mul_eventually hsv hsv [i, i]).self_of_nhds
  have h10 : pdl [i] (fun z ↦ rd x₀ u z - rd x₀ u w) w = pdl [i] (rd x₀ u) w := by
    rw [pd1_sub i hsu.at contDiffAt_const, pd1_const, sub_zero]
  simp only [splits, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
    List.nil_append, List.sum_cons, List.sum_nil, pd_nil, h10, sub_self] at h9
  have h11 := pd2_phC hg hw i i
  have h12 : rd x₀ one w = 1 := rfl
  rw [h12, one_mul] at h11
  simp only [hq] at h6
  rw [h7, h8, h9, h11] at h6
  nlinarith

/-- A uniform bound of the differential on compact sets. -/
theorem exists_norm_fderiv_rd_le (b : Metric Y) (x₀ : Y) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (L : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : C^∞⟮𝓡 2, Y; ℝ⟯, (∀ y y', |u y - u y'| ≤ L * gdist b y y') →
      ∀ z ∈ K, ‖fderiv ℝ (rd x₀ u) z‖ ≤ C := by
  obtain ⟨B, hB⟩ := exists_norm_iteratedFDeriv_metricCoeff_le_of_isCompact
    (isCompact_singleton (x := b)) x₀ 0 hK hKt
  refine ⟨2 * √(L ^ 2 * |B|), by positivity, fun u hu z hz ↦ ?_⟩
  have h1 : ∀ i, |fderiv ℝ (rd x₀ u) z (eb i)| ≤ √(L ^ 2 * |B|) := fun i ↦ by
    refine Real.abs_le_sqrt ((sq_pd1_rd_le b x₀ hu (hKt hz) i).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
    have h2 := hB b rfl z hz i i
    rw [norm_iteratedFDeriv_zero] at h2
    exact (le_abs_self _).trans (h2.trans (le_abs_self B))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h3 : v = ∑ i, v i • (eb i : E2) := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_two]
  have h4 : fderiv ℝ (rd x₀ u) z v = v 0 * fderiv ℝ (rd x₀ u) z (eb 0) +
      v 1 * fderiv ℝ (rd x₀ u) z (eb 1) := by
    conv_lhs => rw [h3]
    simp [Fin.sum_univ_two]
  have h5 : ∀ i, |v i| ≤ ‖v‖ := fun i ↦ by simpa using PiLp.norm_apply_le v i
  rw [h4, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := mul_le_mul (h5 0) (h1 0) (abs_nonneg _) (norm_nonneg _)
  have := mul_le_mul (h5 1) (h1 1) (abs_nonneg _) (norm_nonneg _)
  linarith

/-! ### The local Sobolev norms -/

/-- **The local `H^m` norm is bounded by the Sobolev norm.** -/
theorem exists_eLpNorm_iteratedFDeriv_cut_le (x₀ : Y) (m : ℕ) {θ : E2 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ C, 0 ≤ C ∧ ∀ u : C^∞⟮𝓡 2, Y; ℝ⟯,
      eLpNorm (iteratedFDeriv ℝ m fun z ↦ θ z * rd x₀ u z) 2 volume ≤
        ENNReal.ofReal (C * sobolevNorm m u) := by
  set e := chartAt E2 x₀ with he
  have hs' : tsupport θ ⊆ e.target := by simpa [extChartAt_target] using hs
  let χ : 𝓓(⟨e.target, e.open_target⟩, ℝ) := ⟨θ, hθ, hc, hs'⟩
  obtain ⟨C1, hC1⟩ := exists_norm_chartReading_le
    (fun i ↦ IsManifold.chart_mem_maximalAtlas ((chartPartition Y).c i)) (chartPartition Y).ψ
    (fun _ : Unit ↦ IsManifold.chart_mem_maximalAtlas x₀) (fun _ ↦ χ)
    (chartPartition Y).sum_eq_one (m : ℝ)
  obtain ⟨C2, hC2⟩ := SchwartzMap.exists_lpNorm_iteratedFDeriv_le_norm_toBesselPotentialSpaceCLM
    (E := E2) (p := 2) (by norm_num) (by norm_num) m
  refine ⟨|C2| * |C1|, by positivity, fun u ↦ ?_⟩
  set φ := e.cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas x₀) χ (complexify u)
  have hφ : (φ : E2 → ℂ) = Complex.ofRealLI ∘ fun z ↦ θ z * rd x₀ u z := by
    funext z
    rw [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply]
    simp only [Function.comp_apply, Complex.ofRealLI_apply, Complex.ofReal_mul, rd, extChartAt_coe_symm]
    rfl
  have hsm : ContDiff ℝ ∞ fun z ↦ θ z * rd x₀ u z := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ tsupport θ
    · exact hθ.contDiffAt.mul (contDiffAt_rd x₀ u (hs hx))
    · have h1 : (fun x ↦ θ x * rd x₀ u x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have hn : ∀ z, ‖iteratedFDeriv ℝ m (fun z ↦ θ z * rd x₀ u z) z‖ =
      ‖iteratedFDeriv ℝ m (φ : E2 → ℂ) z‖ := fun z ↦ by
    rw [hφ, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (hsm.contDiffAt.of_le (by simp : (m : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))) le_rfl]
  have hcs : HasCompactSupport (iteratedFDeriv ℝ m fun z ↦ θ z * rd x₀ u z) :=
    (hc.mul_right (f' := rd x₀ u)).iteratedFDeriv m
  have hcont : Continuous (iteratedFDeriv ℝ m fun z ↦ θ z * rd x₀ u z) :=
    hsm.continuous_iteratedFDeriv (by simp)
  have hmem : MemLp (iteratedFDeriv ℝ m fun z ↦ θ z * rd x₀ u z) 2 volume :=
    hcont.memLp_of_hasCompactSupport hcs
  have h1 := hC2 φ m le_rfl
  have h2 : MeasureTheory.lpNorm (iteratedFDeriv ℝ m (φ : E2 → ℂ)) 2 volume =
      (eLpNorm (iteratedFDeriv ℝ m fun z ↦ θ z * rd x₀ u z) 2 volume).toReal := by
    rw [← toReal_eLpNorm]
    refine congrArg ENNReal.toReal (le_antisymm (eLpNorm_mono ?_ fun z ↦ (hn z).ge)
      (eLpNorm_mono hcont.aestronglyMeasurable fun z ↦ (hn z).le))
    exact (φ.smooth'.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
  have h3 : ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 φ‖ ≤ C1 * sobolevNorm m u := by
    refine le_trans ?_ (hC1 (complexify u))
    rw [← chartReading_apply (fun _ : Unit ↦ IsManifold.chart_mem_maximalAtlas x₀) (fun _ ↦ χ)
      _ (complexify u) ()]
    exact PiLp.norm_apply_le _ ()
  rw [h2] at h1
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]
  refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
  have h4 := sobolevNorm_nonneg m u
  calc C2 * _ ≤ |C2| * ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 φ‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ ≤ |C2| * (|C1| * sobolevNorm m u) := by
        gcongr
        exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h4)
    _ = _ := by ring

/-! ### The coefficients of the metrics of a compact family -/

/-- **The bounds of a compact family of metrics in a chart.** -/
theorem chartFamily_of_isCompact {𝒦 : Set (Metric Y)} (h𝒦 : IsCompact 𝒦) {ι : Type}
    {b : ι → Metric Y} (hb : ∀ i, b i ∈ 𝒦) (x₀ : Y) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (N : ℕ) :
    ChartFamily (fun _ : ι ↦ (1 : ℝ)) N b x₀ K := by
  obtain ⟨c, hc, hell⟩ := exists_elliptic_chartMetric_of_isCompact h𝒦 x₀ hK hKt
  have hO := isOpen_extChartAt_target (I := 𝓡 2) x₀
  have hsm : ∀ i, ∀ z ∈ K, ContDiffAt ℝ ∞ (chartG (b i) x₀) z := fun i z hz ↦
    (contDiffOn_chartG (b i) x₀).contDiffAt (hO.mem_nhds (hKt hz))
  have hbd := fun j ↦ exists_norm_iteratedFDeriv_chartMetric_le_of_isCompact h𝒦 x₀ j hK hKt
  have hmet : ∀ N, WMap (fun _ : ι ↦ (1 : ℝ)) N (fun _ ↦ K) fun i ↦ chartG (b i) x₀ := fun N ↦
    ⟨hsm, fun a _ ↦ (hbd a).imp fun B hB i z hz ↦ by simpa using hB (b i) (hb i) z hz⟩
  exact ⟨fun _ ↦ le_rfl, ⟨c, hc, fun i z hz v ↦ hell (b i) (hb i) z hz v⟩, hmet N,
    ⟨fun i z hz ↦ (hsm i z hz).fderiv_right (by simp), fun a _ ↦
      (hbd (a + 1)).imp fun B hB i z hz ↦ by
        rw [norm_iteratedFDeriv_fderiv]; simpa using hB (b i) (hb i) z hz⟩⟩

namespace JetSetup

variable {κ : Type} {σ : Type*} [Fintype σ] {S : JetSetup κ σ} {x₀ : Y} {b : κ → Metric Y}

/-- The coefficients of the metrics of a compact family are coefficients of the setup. -/
theorem coef_metrics (hΩ : S.Ω = (extChartAt (𝓡 2) x₀).target) {𝒦 : Set (Metric Y)}
    (h𝒦 : IsCompact 𝒦) (hb : ∀ k, b k ∈ 𝒦) :
    (∀ i j, S.Coef fun k ↦ lapCoeff2 (b k) x₀ i j) ∧
    (∀ i j a, S.Coef fun k ↦ pdl [a] (lapCoeff2 (b k) x₀ i j)) ∧
    (∀ i j, S.Coef fun k ↦ metricCoeff (b k) x₀ i j) ∧
    (∀ i, S.Coef fun k ↦ lapCoeff1 (b k) x₀ i) ∧
    S.Coef fun k ↦ chartDensity (b k) x₀ := by
  have hF : ∀ Kc : Set E2, IsCompact Kc → Kc ⊆ S.Ω → ∀ N,
      ChartFamily (fun _ : κ ↦ (1 : ℝ)) N b x₀ Kc := fun Kc hK hKt N ↦
    chartFamily_of_isCompact h𝒦 hb x₀ hK (hΩ ▸ hKt) N
  have h1 : ∀ _ : κ, (1 : ℝ) ≤ 1 := fun _ ↦ le_rfl
  refine ⟨fun i j ↦ Coef.of_base fun Kc hK hKt N ↦ (hF Kc hK hKt N).lapCoeff2_wBd i j,
    fun i j a ↦ Coef.of_base fun Kc hK hKt N ↦ ?_, fun i j ↦ Coef.of_base fun Kc hK hKt N ↦ ?_,
    fun i ↦ Coef.of_base fun Kc hK hKt N ↦ (hF Kc hK hKt N).lapCoeff1_wBd i,
    Coef.of_base fun Kc hK hKt N ↦ ?_⟩
  · have h2 := ((hF Kc hK hKt (N + 1)).lapCoeff2_wBd i j).fderiv_wBd.clm
      (ContinuousLinearMap.apply ℝ ℝ (eb a : E2))
    exact ⟨h2.1, fun a ha ↦ (h2.2 a ha).imp fun C hC k x hx ↦ (hC k x hx).trans (by simp)⟩
  · exact ((hF Kc hK hKt N).metric.wBd h1).clm
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (E2 →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))))
  · obtain ⟨c, hc, hell⟩ := (hF Kc hK hKt N).elliptic
    obtain ⟨B, hB⟩ := (hF Kc hK hKt N).metric.exists_bound
    have hKt' : Kc ⊆ (extChartAt (𝓡 2) x₀).target := hΩ ▸ hKt
    exact ((hF Kc hK hKt N).metric.wBd h1).fixed_comp h1 (Φ := fun A ↦ √(detForm A))
      (U := {A | 0 < detForm A}) (isOpen_lt continuous_const contDiff_detForm.continuous)
      (fun A hA ↦ (contDiff_detForm.contDiffAt.sqrt (ne_of_gt hA)).contDiffWithinAt)
      (K := ellForms c B ∩ {A | c ^ 2 ≤ detForm A})
      ((isCompact_ellForms c B).inter_right (isClosed_le continuous_const
        contDiff_detForm.continuous))
      (fun A hA ↦ (by positivity : 0 < c ^ 2).trans_le hA.2)
      fun p z hz ↦ ⟨⟨hB p z hz, hell p z hz⟩,
        sq_le_detForm hc.le (chartG_symm (b p) x₀ (hKt' hz)) (hell p z hz)⟩

end JetSetup

/-! ### The family of the segments of factors -/

/-- A metric of the compact family with a segment of factors, a point of the segment, and a bound of
the difference of the factors. -/
structure FactorIdx (G : ComparisonData Y) where
  /-- The metric. -/
  b : Metric Y
  mem_K : b ∈ G.K
  /-- The factor at the start of the segment. -/
  ρ₀ : C^∞⟮𝓡 2, Y; ℝ⟯
  /-- The factor at the end of the segment. -/
  ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯
  h₀ : G.IsFactor ρ₀
  h₁ : G.IsFactor ρ₁
  /-- The parameter of the point of the segment. -/
  s : ℝ
  hs : s ∈ Icc (0 : ℝ) 1
  /-- The bound of the difference. -/
  A : ℝ
  hA0 : 0 ≤ A
  hA : ∀ y, |ρ₁ y - ρ₀ y| ≤ A

namespace FactorIdx

variable {G : ComparisonData Y} (k : FactorIdx G)

/-- The factor `ρ_s`. -/
def ρ : C^∞⟮𝓡 2, Y; ℝ⟯ := segFactor k.ρ₀ k.ρ₁ k.s

/-- The difference `ρ₁ - ρ₀`. -/
def f : C^∞⟮𝓡 2, Y; ℝ⟯ := k.ρ₁ - k.ρ₀

/-- The functions `ρ_s` and `ρ₁ - ρ₀`. -/
def u (i : Fin 2) : C^∞⟮𝓡 2, Y; ℝ⟯ := if i = 0 then k.ρ else k.f

/-- The number `1 + ‖ρ₀‖_{H^m} + ‖ρ₁‖_{H^m}`. -/
def M (m : ℕ) (k : FactorIdx G) : ℝ := 1 + sobolevNorm m k.ρ₀ + sobolevNorm m k.ρ₁

theorem isFactor : G.IsFactor k.ρ := k.h₀.segFactor k.h₁ k.hs

theorem f_apply (y : Y) : k.f y = k.ρ₁ y - k.ρ₀ y := rfl

end FactorIdx

open FactorIdx

/-- The setup of the segments of factors in the chart at `x₀`. The unknown functions are `ρ_s` and
`ρ₁ - ρ₀`. -/
def factorSetup (G : ComparisonData Y) (x₀ : Y) : JetSetup (FactorIdx G) (Fin 2) where
  Ω := (extChartAt (𝓡 2) x₀).target
  isOpen := isOpen_extChartAt_target x₀
  v k i := rd x₀ (k.u i)
  smooth k i z hz := contDiffAt_rd x₀ _ hz
  Q := Icc (fun i ↦ if i = 0 then (G.j : ℝ)⁻¹ else -(2 * G.j)) fun i ↦ if i = 0 then (G.j : ℝ) else
    2 * G.j
  isCompact_Q := isCompact_Icc
  mem_Q k z _ := by
    have h := k.isFactor.2.1 ((extChartAt (𝓡 2) x₀).symm z)
    have h0 := k.h₀.2.1 ((extChartAt (𝓡 2) x₀).symm z)
    have h1 := k.h₁.2.1 ((extChartAt (𝓡 2) x₀).symm z)
    have hj : (0 : ℝ) ≤ (G.j : ℝ)⁻¹ := by positivity
    have hj' : (0 : ℝ) ≤ (G.j : ℝ) := by positivity
    have hf := k.f_apply ((extChartAt (𝓡 2) x₀).symm z)
    constructor <;> intro i <;> fin_cases i
    · exact h.1
    · change -(2 * (G.j : ℝ)) ≤ k.f _; rw [hf]; linarith [h0.2, h1.1]
    · exact h.2
    · change k.f _ ≤ 2 * (G.j : ℝ); rw [hf]; linarith [h0.1, h1.2]

variable (G : ComparisonData Y) (x₀ : Y)

theorem factorSetup_v0 (k : FactorIdx G) : (factorSetup G x₀).v k 0 = rd x₀ k.ρ := rfl
theorem factorSetup_v1 (k : FactorIdx G) : (factorSetup G x₀).v k 1 = rd x₀ k.f := rfl

/-- The transport data of the segments of factors. -/
def factorTransport : TransportData (factorSetup G x₀) 0 :=
  have h := JetSetup.coef_metrics (S := factorSetup G x₀) (x₀ := x₀) rfl G.isCompact_K
    fun k ↦ k.mem_K
  transportDataOf (factorSetup G x₀) 0 x₀ (fun k ↦ k.b) (fun k ↦ k.ρ) (fun k ↦ k.isFactor.pos) rfl
    (factorSetup_v0 G x₀) h.1 h.2.1 h.2.2.1 h.2.2.2.1
    (JetSetup.Coef.of_value (S := factorSetup G x₀) (Φ := fun q : Fin 2 → ℝ ↦ (q 0)⁻¹)
      (U := {q | 0 < q 0}) (isOpen_lt continuous_const (continuous_apply 0))
      (fun q hq ↦ ((show ContDiff ℝ ∞ fun q : Fin 2 → ℝ ↦ q 0 by fun_prop).contDiffAt.inv
        (ne_of_gt hq)).contDiffWithinAt)
      fun q (hq : q ∈ Icc _ _) ↦ lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast G.j_pos) : (0 : ℝ) < (G.j : ℝ)⁻¹)
        (hq.1 0))

/-- **The energy bounds of the segments of factors.** -/
theorem energyBound_factorSetup {m : ℕ} (hm : 2 ≤ m) : (factorSetup G x₀).EnergyBound m (M m) where
  two_le := hm
  one_le k := by
    have := sobolevNorm_nonneg m k.ρ₀
    have := sobolevNorm_nonneg m k.ρ₁
    simp only [M]; linarith
  bound θ hθ := by
    have hsub : tsupport θ ⊆ (extChartAt (𝓡 2) x₀).target := hθ.sub
    obtain ⟨C, hC, h1⟩ := exists_norm_fderiv_rd_le G.background x₀ hθ.compact.isCompact hsub
      (2 * G.j)
    obtain ⟨C', hC', h2⟩ := exists_eLpNorm_iteratedFDeriv_cut_le x₀ m hθ.smooth hθ.compact hsub
    obtain ⟨B, hB⟩ := hθ.compact.exists_bound_of_continuous hθ.smooth.continuous
    obtain ⟨B', hB'⟩ := (hθ.compact.fderiv ℝ).exists_bound_of_continuous
      (hθ.smooth.continuous_fderiv (by simp))
    have hj : (0 : ℝ) ≤ (G.j : ℝ) := by positivity
    have hd : ∀ y y', 0 ≤ gdist G.background y y' := gdist_nonneg G.background
    refine ⟨max (|B| * C + (2 * G.j) * |B'|) C', by positivity, fun k i ↦ ?_⟩
    -- the function number `i`
    set u : C^∞⟮𝓡 2, Y; ℝ⟯ := k.u i with hu
    unfold FactorIdx.u at hu
    have hv : (factorSetup G x₀).v k i = rd x₀ u := rfl
    have hlip : ∀ y y', |u y - u y'| ≤ 2 * G.j * gdist G.background y y' := fun y y' ↦ by
      have := mul_nonneg hj (hd y y')
      rcases eq_or_ne i 0 with h | h
      · rw [hu, if_pos h]; linarith [k.isFactor.2.2 y y']
      · rw [hu, if_neg h, f_apply, f_apply]
        have e1 := k.h₀.2.2 y y'
        have e2 := k.h₁.2.2 y y'
        rw [abs_le] at e1 e2 ⊢
        constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    have hval : ∀ y, |u y| ≤ 2 * G.j := fun y ↦ by
      have hinv : (0 : ℝ) ≤ (G.j : ℝ)⁻¹ := by positivity
      rcases eq_or_ne i 0 with h | h
      · rw [hu, if_pos h, abs_le]
        have := k.isFactor.2.1 y
        constructor <;> linarith [this.1, this.2]
      · rw [hu, if_neg h, f_apply, abs_le]
        have e1 := k.h₀.2.1 y
        have e2 := k.h₁.2.1 y
        constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    have hnorm : sobolevNorm m u ≤ M m k := by
      have e1 := sobolevNorm_nonneg m k.ρ₀
      have e2 := sobolevNorm_nonneg m k.ρ₁
      rcases eq_or_ne i 0 with h | h
      · rw [hu, if_pos h]
        have := sobolevNorm_segFactor_le m k.ρ₀ k.ρ₁ k.hs
        simp only [M, FactorIdx.ρ]; linarith
      · rw [hu, if_neg h]
        have := sobolevNorm_sub_le m k.ρ₁ k.ρ₀
        simp only [M, FactorIdx.f]; linarith
    rw [hv]
    constructor
    · intro x
      refine le_trans ?_ (le_max_left _ _)
      by_cases hx : x ∈ tsupport θ
      · have hu' := (contDiffAt_rd x₀ u (hsub hx)).differentiableAt (by simp)
        have hθ' := (hθ.smooth.differentiable (by simp)) x
        rw [fderiv_fun_mul hθ' hu']
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
        have e1 := h1 u hlip x hx
        have e2 := (hB x).trans (le_abs_self B)
        have e3 := (hB' x).trans (le_abs_self B')
        have e4 : ‖rd x₀ u x‖ ≤ 2 * G.j := hval _
        exact add_le_add (mul_le_mul e2 e1 (norm_nonneg _) (abs_nonneg _))
          (mul_le_mul e4 e3 (norm_nonneg _) (by positivity))
      · have e1 : (fun x ↦ θ x * rd x₀ u x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
          simp [hy]
        rw [e1.fderiv_eq]; simp; positivity
    · refine (h2 u).trans (ENNReal.ofReal_le_ofReal ?_)
      have := sobolevNorm_nonneg m u
      calc C' * sobolevNorm m u ≤ C' * M m k := mul_le_mul_of_nonneg_left hnorm hC'
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (this.trans hnorm)

end HearSurface
