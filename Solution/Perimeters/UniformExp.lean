module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Topology.VectorBundle.Radius
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Uniform distortion of the exponential map on a compact manifold

On a compact Riemannian manifold, the differential of the exponential map at a short tangent
vector distorts norms by a factor close to one, uniformly in the base point.

* `mfderiv_riemannianExp_chart`: the differential of `exp` read in a chart of the base and a
  trivialization of the tangent bundle.
* `mem_nhds_zeroSection_norm_mfderiv_riemannianExp`: near a zero vector of the tangent bundle the
  differential of `exp` distorts norms by at most a factor `c > 1`.
* `exists_pos_norm_mfderiv_riemannianExp_bounds`: a radius for this bound, uniform in the base
  point.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold Set Filter Function TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology NNReal ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The exponential map `(x, v) ↦ exp_x v` as a function on the tangent bundle. -/
def bundleExp (z : TangentBundle I M) : M :=
  riemannianExp I M z.proj z.snd

variable (I) in
/-- The exponential map read in the chart of `M` at `p` and the trivialization of the tangent
bundle at `p`: `(y, ξ) ↦ exp_q (e_q⁻¹ ξ)` with `q = φ⁻¹ y`. -/
def chartExp (p : M) (Y : E × E) : M :=
  bundleExp I M ((trivializationAt E (TangentSpace I) p).toOpenPartialHomeomorph.symm
    ((extChartAt I p).symm Y.1, Y.2))

theorem contMDiffOn_chartExp (p : M) :
    ContMDiffOn 𝓘(ℝ, E × E) I ∞ (chartExp I p) ((extChartAt I p).target ×ˢ univ) := by
  set e := trivializationAt E (TangentSpace I) p
  have hexp : ContMDiff I.tangent I ∞ (bundleExp I M) := by
    have h := contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)
    simp only [expDomain_eq_univ_of_compactSpace, mem_univ, ofPred_true] at h
    exact contMDiffOn_univ.1 h
  have hsymm : ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞ e.toOpenPartialHomeomorph.symm
      e.target := e.contMDiffOn_symm
  have hchart : ContMDiffOn 𝓘(ℝ, E × E) (I.prod 𝓘(ℝ, E)) ∞
      (fun Y : E × E ↦ ((extChartAt I p).symm Y.1, Y.2)) ((extChartAt I p).target ×ˢ univ) :=
    ((contMDiffOn_extChartAt_symm p).comp (contDiff_fst.contMDiff.contMDiffOn)
      fun (Y : E × E) (hY : Y ∈ (extChartAt I p).target ×ˢ univ) ↦ hY.1).prodMk
      contDiff_snd.contMDiff.contMDiffOn
  refine hexp.comp_contMDiffOn (hsymm.comp hchart fun Y hY ↦ ?_)
  rw [e.target_eq]
  refine ⟨?_, mem_univ _⟩
  rw [TangentBundle.trivializationAt_baseSet]
  exact (extChartAt I p).map_target hY.1 |> fun h ↦ by simpa using h

/-- The differential of `chartExp` in the fibre direction is the differential of `exp_q`. -/
theorem mfderiv_chartExp (p : M) {q : M} (hq : q ∈ (chartAt H p).source) (ξ u : E) :
    mfderiv 𝓘(ℝ, E × E) I (chartExp I p) (extChartAt I p q, ξ) (0, u) =
      mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q)
        ((trivializationAt E (TangentSpace I) p).symmL ℝ q ξ)
        ((trivializationAt E (TangentSpace I) p).symmL ℝ q u) := by
  set e := trivializationAt E (TangentSpace I) p
  set φ := extChartAt I p
  have hqs : q ∈ φ.source := by simpa [φ] using hq
  have hqb : q ∈ e.baseSet := by simpa [e] using hq
  have hφq : φ.symm (φ q) = q := φ.left_inv hqs
  have hfun : chartExp I p ∘ (fun ξ : E ↦ (φ q, ξ)) =
      riemannianExp I M q ∘ (e.symmL ℝ q) := by
    funext ξ
    show bundleExp I M (e.toOpenPartialHomeomorph.symm (φ.symm (φ q), ξ)) = _
    rw [hφq, ← e.mk_symm hqb, comp_apply, e.symmL_apply hqb]
    rfl
  have hY : (φ q, ξ) ∈ φ.target ×ˢ (univ : Set E) := ⟨φ.map_source hqs, mem_univ _⟩
  have hd : MDifferentiableAt 𝓘(ℝ, E × E) I (chartExp I p) (φ q, ξ) :=
    ((contMDiffOn_chartExp p).contMDiffAt
      ((isOpen_extChartAt_target p).prod isOpen_univ |>.mem_nhds hY)).mdifferentiableAt
      (by simp)
  have hι : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E × E) (fun ξ : E ↦ (φ q, ξ)) ξ
      ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) :=
    ((hasFDerivAt_const (φ q) ξ).prodMk (hasFDerivAt_id ξ)).hasMFDerivAt
  have h1 : mfderiv 𝓘(ℝ, E) I (chartExp I p ∘ (fun ξ : E ↦ (φ q, ξ))) ξ u =
      mfderiv 𝓘(ℝ, E × E) I (chartExp I p) (φ q, ξ) (0, u) := by
    refine (mfderiv_comp_apply ξ hd hι.mdifferentiableAt u).trans ?_
    rw [hι.mfderiv]
    rfl
  rw [← h1, hfun]
  have hexp : MDifferentiableAt 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q)
      (e.symmL ℝ q ξ) :=
    (contMDiffAt_riemannianExp (by simp [expDomain_eq_univ_of_compactSpace])).mdifferentiableAt
      (by simp)
  refine (mfderiv_comp_apply ξ hexp (e.symmL ℝ q).mdifferentiableAt u).trans ?_
  rw [(e.symmL ℝ q).hasMFDerivAt.mfderiv]
  rfl

set_option linter.unusedSectionVars false in
/-- The norms of a tangent vector at two equal points agree. -/
theorem norm_tangentSpace_congr {x y : M} (h : x = y) (v : E) :
    @norm (TangentSpace I x) _ v = @norm (TangentSpace I y) _ v := by
  subst h; rfl

/-- The norm of the differential of `chartExp` in the fibre direction is the norm of the
differential of `exp_q`. -/
theorem norm_mfderiv_chartExp (p : M) {q : M} (hq : q ∈ (chartAt H p).source) (ξ u : E) :
    ‖(mfderiv 𝓘(ℝ, E × E) I (chartExp I p) (extChartAt I p q, ξ)).comp
        (ContinuousLinearMap.inr ℝ E E) u‖ =
      ‖mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q)
        ((trivializationAt E (TangentSpace I) p).symmL ℝ q ξ)
        ((trivializationAt E (TangentSpace I) p).symmL ℝ q u)‖ := by
  set e := trivializationAt E (TangentSpace I) p
  have hqs : q ∈ (extChartAt I p).source := by simpa using hq
  have hqb : q ∈ e.baseSet := by simpa [e] using hq
  have hpt : chartExp I p (extChartAt I p q, ξ) = riemannianExp I M q (e.symmL ℝ q ξ) := by
    show bundleExp I M (e.toOpenPartialHomeomorph.symm
      ((extChartAt I p).symm (extChartAt I p q), ξ)) = _
    rw [(extChartAt I p).left_inv hqs, ← e.mk_symm hqb, e.symmL_apply hqb]
    rfl
  have h := mfderiv_chartExp (I := I) p hq ξ u
  calc ‖(mfderiv 𝓘(ℝ, E × E) I (chartExp I p) (extChartAt I p q, ξ)).comp
          (ContinuousLinearMap.inr ℝ E E) u‖
      = ‖mfderiv 𝓘(ℝ, E × E) I (chartExp I p) (extChartAt I p q, ξ) (0, u)‖ := rfl
    _ = @norm (TangentSpace I (chartExp I p (extChartAt I p q, ξ))) _
          (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) (e.symmL ℝ q ξ)
            (e.symmL ℝ q u)) := by rw [h]
    _ = _ := norm_tangentSpace_congr (I := I) hpt _

/-- Near a zero vector of the tangent bundle, the differential of `exp` distorts norms by at most
a factor `c > 1`. -/
theorem mem_nhds_zeroSection_norm_mfderiv_riemannianExp (p : M) {c : ℝ} (hc : 1 < c) :
    {z : TangentBundle I M | ∀ w : TangentSpace I z.proj,
      c⁻¹ * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I M z.proj) z.snd w‖ ∧
      ‖mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I M z.proj) z.snd w‖ ≤ c * ‖w‖} ∈
    𝓝 (zeroSection E (TangentSpace I) p) := by
  set e := trivializationAt E (TangentSpace I) p
  set φ := extChartAt I p
  have hpb : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  have hpc : p ∈ (chartAt H p).source := mem_chart_source H p
  -- The norm of `e_q⁻¹ u`, continuous in `(q, u)`.
  let D : M × E → ℝ := fun a ↦ ‖(e.symmL ℝ a.1 a.2 : TangentSpace I a.1)‖
  have hD : ∀ a ∈ e.baseSet ×ˢ (univ : Set E), ContinuousAt D a := by
    intro a ha
    have h1 : ContinuousAt (fun a : M × E ↦ ‖(e.toOpenPartialHomeomorph.symm a).snd‖) a :=
      (TauCeti.continuous_norm_bundle E (TangentSpace I : M → Type _)).continuousAt.comp
        (e.toOpenPartialHomeomorph.continuousOn_symm.continuousAt (e.open_target.mem_nhds (by rwa [e.target_eq])))
    refine h1.congr ?_
    filter_upwards [(e.open_baseSet.prod isOpen_univ).mem_nhds ha] with b hb
    obtain ⟨b1, b2⟩ := b
    simp only [D]
    rw [← e.mk_symm hb.1, e.symmL_apply hb.1]
  -- The norm of the fibre differential of `exp`, through the chart.
  let N : (M × E) × E → ℝ := fun x ↦
    ‖(mfderiv 𝓘(ℝ, E × E) I (chartExp I p) (φ x.1.1, x.1.2)).comp
      (ContinuousLinearMap.inr ℝ E E) x.2‖
  have hN : ∀ u : E, ContinuousAt N ((p, 0), u) := by
    intro u
    have hcont := (contMDiffOn_chartExp (I := I) p).continuousOn_norm_mfderiv_apply (by simp)
      ((isOpen_extChartAt_target p).prod isOpen_univ)
    have hmem : ((φ p, (0 : E)), ((0 : E), u)) ∈
        (φ.target ×ˢ (univ : Set E)) ×ˢ (univ : Set (E × E)) :=
      ⟨⟨mem_extChartAt_target p, mem_univ _⟩, mem_univ _⟩
    have hopen : IsOpen ((φ.target ×ˢ (univ : Set E)) ×ˢ (univ : Set (E × E))) :=
      ((isOpen_extChartAt_target p).prod isOpen_univ).prod isOpen_univ
    have hφ : ContinuousAt (fun x : (M × E) × E ↦ φ x.1.1) ((p, 0), u) :=
      ContinuousAt.comp (g := φ) (f := fun x : (M × E) × E ↦ x.1.1) (continuousAt_extChartAt p)
        (continuous_fst.comp continuous_fst).continuousAt
    have hmap : ContinuousAt (fun x : (M × E) × E ↦ ((φ x.1.1, x.1.2), ((0 : E), x.2)))
        ((p, 0), u) :=
      (hφ.prodMk (continuous_snd.comp continuous_fst).continuousAt).prodMk
        (continuousAt_const.prodMk continuous_snd.continuousAt)
    exact (hcont.continuousAt (hopen.mem_nhds hmem)).comp
      (f := fun x : (M × E) × E ↦ ((φ x.1.1, x.1.2), ((0 : E), x.2))) hmap
  have hval : ∀ u : E, N ((p, 0), u) = D (p, u) := by
    intro u
    simp only [N, D, φ]
    rw [norm_mfderiv_chartExp p hpc, map_zero, mfderiv_riemannianExp_apply_zero]
    exact norm_tangentSpace_congr (I := I) (riemannianExp_zero p) _
  have hDpos : ∀ u : E, u ≠ 0 → 0 < D (p, u) := by
    intro u hu
    refine norm_pos_iff.2 fun h ↦ hu ?_
    have := e.continuousLinearMapAt_symmL (R := ℝ) hpb u
    rw [show e.symmL ℝ p u = 0 from h, map_zero] at this
    exact this.symm
  -- Strict bounds for unit vectors near `(p, 0)`, by compactness of the unit sphere.
  have hev : ∀ᶠ a in 𝓝 (p, (0 : E)), ∀ u ∈ Metric.sphere (0 : E) 1,
      c⁻¹ * D (a.1, u) < N (a, u) ∧ N (a, u) < c * D (a.1, u) := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun u hu ↦ ?_
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have hDc : ContinuousAt (fun x : (M × E) × E ↦ D (x.1.1, x.2)) ((p, 0), u) :=
      ContinuousAt.comp (g := D) (f := fun x : (M × E) × E ↦ (x.1.1, x.2)) (x := ((p, 0), u))
        (hD (p, u) ⟨hpb, mem_univ _⟩)
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
    have h0 := hDpos u hu0
    have hci : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
    exact ((continuousAt_const.mul hDc).eventually_lt (hN u) (by
        show c⁻¹ * D (p, u) < N ((p, 0), u)
        rw [hval]; nlinarith)).and
      ((hN u).eventually_lt (continuousAt_const.mul hDc) (by
        show N ((p, 0), u) < c * D (p, u)
        rw [hval]; nlinarith))
  -- Bounds for all vectors, by homogeneity.
  have hev' : ∀ᶠ a in 𝓝 (p, (0 : E)), a.1 ∈ (chartAt H p).source ∧ ∀ u : E,
      c⁻¹ * D (a.1, u) ≤ N (a, u) ∧ N (a, u) ≤ c * D (a.1, u) := by
    have hsrc : ∀ᶠ a : M × E in 𝓝 (p, 0), a.1 ∈ (chartAt H p).source :=
      continuous_fst.continuousAt.preimage_mem_nhds ((chartAt H p).open_source.mem_nhds hpc)
    filter_upwards [hev, hsrc] with a ha hs
    refine ⟨hs, fun u ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu
    · simp [N, D]
    · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
      have hu : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E) 1 := by simp [norm_smul, hn.ne']
      obtain ⟨h1, h2⟩ := ha _ hu
      have hN' : N (a, ‖u‖⁻¹ • u) = ‖u‖⁻¹ * N (a, u) := by
        simp only [N]
        rw [map_smul, norm_smul, norm_inv, norm_norm]
      have hD' : D (a.1, ‖u‖⁻¹ • u) = ‖u‖⁻¹ * D (a.1, u) := by
        simp only [D]
        rw [map_smul, norm_smul, norm_inv, norm_norm]
      rw [hN', hD'] at h1 h2
      have hi : 0 < ‖u‖⁻¹ := inv_pos.2 hn
      constructor <;> nlinarith
  -- Back to the tangent bundle through the trivialization.
  have hzs : e.source ∈ 𝓝 (zeroSection E (TangentSpace I) p) :=
    e.open_source.mem_nhds (e.mem_source.2 (by simpa using hpb))
  have he : ContinuousAt (fun z : TangentBundle I M ↦ e z) (zeroSection E (TangentSpace I) p) :=
    e.continuousOn.continuousAt hzs
  rw [← e.zeroSection ℝ hpb] at hev'
  filter_upwards [he.tendsto.eventually hev', hzs] with z hz hzsrc
  have hfst : (e z).1 = z.proj := e.coe_fst hzsrc
  have hqb : z.proj ∈ e.baseSet := e.mem_source.1 hzsrc
  obtain ⟨hq, hb⟩ := hz
  intro w
  obtain ⟨h1, h2⟩ := hb (e.continuousLinearMapAt ℝ z.proj w)
  have hez : e z = (z.proj, (e z).2) := Prod.ext hfst rfl
  rw [hez] at h1 h2
  rw [hfst] at hq
  simp only [N, D] at h1 h2
  rw [norm_mfderiv_chartExp p hq] at h1 h2
  have hzsnd : e.symmL ℝ z.proj (e z).2 = z.snd := by
    rw [e.symmL_apply hqb]; exact e.symm_proj_apply z hqb
  rw [hzsnd, e.symmL_continuousLinearMapAt hqb w] at h1 h2
  exact ⟨h1, h2⟩

/-- **Uniform distortion of the differential of `exp`.** On a compact manifold, for every `c > 1`
there is `δ > 0` such that at every point `p` and every `v ∈ T_p M` with `‖v‖ ≤ δ` the differential
of `exp_p` at `v` changes norms by at most the factor `c` in either direction. -/
theorem exists_pos_norm_mfderiv_riemannianExp_bounds {c : ℝ} (hc : 1 < c) :
    ∃ δ > 0, ∀ p : M, ∀ v w : TangentSpace I p, ‖v‖ ≤ δ →
      c⁻¹ * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ∧
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ c * ‖w‖ := by
  obtain ⟨δ, hδ, h⟩ := isCompact_univ.exists_pos_forall_norm_le_subset_bundle isOpen_interior
    (fun p _ ↦ mem_interior_iff_mem_nhds.2
      (mem_nhds_zeroSection_norm_mfderiv_riemannianExp (I := I) (M := M) p hc))
  exact ⟨δ, hδ, fun p v w hv ↦ interior_subset (h p (mem_univ p) v hv) w⟩

end Differential

section EMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A `C¹` curve which starts at `exp_p v` for `v` in the tangent ball of radius `R / 3` and leaves
the normal neighbourhood `exp_p '' ball 0 R` is at least as long as the distance from `v` to any
`w` in the ball of radius `R / 3`. (A copy of a private lemma of Tau Ceti.) -/
theorem edist_le_pathELength_of_not_mapsTo_normal {p : M} {R : ℝ}
    (hn : IsNormalDomain I M p (Metric.ball 0 R)) {v w : TangentSpace I p}
    (hv : v ∈ Metric.ball 0 (R / 3)) (hw : w ∈ Metric.ball 0 (R / 3)) {γ : ℝ → M}
    (hγ : CMDiff[Icc 0 1] 1 γ) (hγ0 : γ 0 = riemannianExp I M p v)
    (hmaps : ¬MapsTo γ (Icc 0 1) (riemannianExp I M p '' Metric.ball 0 R)) :
    edist v w ≤ pathELength I γ 0 1 := by
  have hr : 0 < R / 3 := Metric.pos_of_mem_ball hv
  simp only [MapsTo, not_forall] at hmaps
  obtain ⟨t, ht, hγt⟩ := hmaps
  rw [hn.image_riemannianExp_ball subset_rfl, Metric.mem_eball', not_lt] at hγt
  have hp0 : edist p (γ 0) < ENNReal.ofReal (R / 3) := by
    rw [hγ0, hn.edist_riemannianExp_eq_of_mem_ball subset_rfl
      (Metric.ball_subset_ball (by linarith) hv), ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).2 (mem_ball_zero_iff.1 hv)
  have hvw : edist v w ≤ ENNReal.ofReal (2 * (R / 3)) := by
    rw [eDist_eq_eNorm_sub, ← ofReal_norm, two_mul]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le v w).trans
      (add_le_add (mem_ball_zero_iff.1 hv).le (mem_ball_zero_iff.1 hw).le))
  have hR3 : ENNReal.ofReal R = ENNReal.ofReal (R / 3) + ENNReal.ofReal (2 * (R / 3)) := by
    rw [← ENNReal.ofReal_add hr.le (by positivity)]
    ring_nf
  calc edist v w ≤ ENNReal.ofReal (2 * (R / 3)) := hvw
    _ ≤ edist (γ 0) (γ t) := by
      have htri := hγt.trans (edist_triangle p (γ 0) (γ t))
      rw [hR3] at htri
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 (htri.trans (by gcongr))
    _ ≤ pathELength I γ 0 t :=
      IsRiemannianManifold.edist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) ht.1
    _ ≤ pathELength I γ 0 1 := by
      rw [← pathELength_add ht.1 ht.2]
      exact le_self_add

/-- If the differential of `exp_p` shrinks norms by at most the factor `c` on a normal ball of
radius `R`, then the logarithm is `c`-Lipschitz on the image of the ball of radius `R / 3`. -/
theorem lipschitzOnWith_riemannianLog_of_le_norm_mfderiv {p : M} {R : ℝ}
    {c : ℝ≥0} (hc : 1 ≤ c) (hn : IsNormalDomain I M p (Metric.ball 0 R))
    (hb : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      (c : ℝ)⁻¹ * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖) :
    LipschitzOnWith c (riemannianLog I M p (Metric.ball 0 (R / 3)))
      (riemannianExp I M p '' Metric.ball 0 (R / 3)) := by
  have hpos : (0 : ℝ) < c := zero_lt_one.trans_le (by exact_mod_cast hc)
  have hlog : ∀ q ∈ riemannianExp I M p '' Metric.ball 0 R, ∀ w : TangentSpace I q,
      ‖mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 R)) q w‖ ≤
        c * ‖w‖ := by
    rintro q ⟨v, hv, rfl⟩ w
    have hcomp : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
        (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 R))
          (riemannianExp I M p v) w) = w :=
      DFunLike.congr_fun (hn.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv) w
    have hw := hb v hv (mfderiv I 𝓘(ℝ, TangentSpace I p)
      (riemannianLog I M p (Metric.ball 0 R)) (riemannianExp I M p v) w)
    rw [hcomp] at hw
    have hh := mul_le_mul_of_nonneg_left hw hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hh
    exact hh
  rcases le_or_gt R 0 with hR | hR
  · intro x hx
    obtain ⟨v, hv, -⟩ := hx
    have : ‖v‖ < R / 3 := mem_ball_zero_iff.1 hv
    linarith [norm_nonneg v]
  have hr : 0 < R / 3 := by positivity
  have hsub : Metric.ball (0 : TangentSpace I p) (R / 3) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have hnr := hn.ball hsub hr
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [hnr.riemannianLog_riemannianExp hv, hnr.riemannianLog_riemannianExp hw,
    IsRiemannianManifold.out (I := I) (riemannianExp I M p v)]
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  suffices key : edist v w / c ≤ riemannianEDist I (riemannianExp I M p v)
      (riemannianExp I M p w) by
    calc edist v w = c * (edist v w / c) := (ENNReal.mul_div_cancel hc0 ENNReal.coe_ne_top).symm
      _ ≤ _ := by gcongr
  refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦
    ENNReal.div_le_of_le_mul' ?_
  by_cases hmaps : MapsTo γ (Icc 0 1) (riemannianExp I M p '' Metric.ball 0 R)
  · have h := enorm_sub_le_mul_pathELength (f := riemannianLog I M p (Metric.ball 0 R))
      zero_le_one (hγ.mdifferentiableOn one_ne_zero)
      ((hn.contMDiffOn_riemannianLog.of_le (by simp)).comp hγ hmaps)
      (fun t ht ↦ hn.mdifferentiableAt_riemannianLog (hmaps ht))
      (C := c) fun t ht ↦ by
        have hb := hlog (γ t) (hmaps ht) (mfderiv[Icc 0 1] γ t 1)
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hb
    rwa [hγ0, hγ1, hn.riemannianLog_riemannianExp (hsub hv),
      hn.riemannianLog_riemannianExp (hsub hw), ← eDist_eq_eNorm_sub, edist_comm] at h
  · exact (edist_le_pathELength_of_not_mapsTo_normal hn hv hw hγ hγ0 hmaps).trans
      (le_mul_of_one_le_left' (by exact_mod_cast hc))

/-- **Uniform bi-Lipschitz bounds for `exp`.** On a compact manifold, for every `c > 1` there is
`r > 0` such that at every point `p` the exponential map changes the distances of vectors of the
tangent ball of radius `r` by at most the factor `c` in either direction. -/
theorem exists_pos_edist_riemannianExp_bounds [CompactSpace M] {c : ℝ≥0} (hc : 1 < c) :
    ∃ r > 0, ∀ p : M, IsNormalDomain I M p (Metric.ball 0 r) ∧
      ∀ v ∈ Metric.ball (0 : TangentSpace I p) r, ∀ w ∈ Metric.ball (0 : TangentSpace I p) r,
        edist v w ≤ c * edist (riemannianExp I M p v) (riemannianExp I M p w) ∧
          edist (riemannianExp I M p v) (riemannianExp I M p w) ≤ c * edist v w := by
  obtain ⟨δ, hδ, hb⟩ := exists_pos_norm_mfderiv_riemannianExp_bounds (I := I) (M := M)
    (c := c) (by exact_mod_cast hc)
  obtain ⟨ρ, hρ, U, -, hUuniv, hU⟩ :=
    isCompact_univ.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I) (M := M)
  set R := min ρ δ
  have hR : 0 < R := lt_min hρ hδ
  have hRsub : ∀ p : M, Metric.ball (0 : TangentSpace I p) R ⊆ Metric.ball 0 ρ :=
    fun p ↦ Metric.ball_subset_ball (min_le_left _ _)
  have hn : ∀ p : M, IsNormalDomain I M p (Metric.ball 0 R) :=
    fun p ↦ (hU p (hUuniv (mem_univ p))).ball (hRsub p) hR
  have hbR : ∀ p : M, ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      (c : ℝ)⁻¹ * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ∧
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ c * ‖w‖ :=
    fun p v hv w ↦ hb p v w ((mem_ball_zero_iff.1 hv).le.trans (min_le_right _ _))
  have hr : 0 < R / 3 := by positivity
  refine ⟨R / 3, hr, fun p ↦ ?_⟩
  have hsub : Metric.ball (0 : TangentSpace I p) (R / 3) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have hnr := (hn p).ball hsub hr
  have hexp := (hn p).lipschitzOnWith_riemannianExp_of_norm_mfderiv_le
    (fun v hv w ↦ (hbR p v hv w).2)
  have hlog := lipschitzOnWith_riemannianLog_of_le_norm_mfderiv hc.le (hn p)
    (fun v hv w ↦ (hbR p v hv w).1)
  refine ⟨hnr, fun v hv w hw ↦ ⟨?_, hexp.edist_le_mul_of_le (hsub hv) (hsub hw) le_rfl⟩⟩
  have h := hlog (mem_image_of_mem _ hv) (mem_image_of_mem _ hw)
  rwa [hnr.riemannianLog_riemannianExp hv, hnr.riemannianLog_riemannianExp hw] at h

end EMetric

end HearSurface
