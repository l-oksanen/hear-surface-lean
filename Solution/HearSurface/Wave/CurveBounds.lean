module

public import Solution.HearSurface.Wave.DensityFamily
public import Solution.HearSurface.Wave.MetricCurve
public import Solution.HearSurface.Comparison

/-!
# Uniform bounds along smooth curves of metrics

Let `r` be a smooth family of metrics on a closed surface `S`. This module proves that the squared
distance and the function `U₀` of the metric `r s` are smooth jointly in the parameter and in the
pair of points, below the injectivity radius. It also proves that bounds for the derivatives of a
family of functions follow from smooth dependence along curves.

## Main results

* `HearSurface.exists_contMDiffAt_gdist_transportX`: the squared distance and `U₀` of a smooth
  family of metrics.
* `HearSurface.exists_contMDiffAt_edges`: the distances and the functions `U₀` of finitely many
  pairs of vertices.
* `HearSurface.exists_curve_of_tendsto`: each sequence of members of a converging sequence of
  metrics has a subsequence on a smooth curve of metrics.
* `HearSurface.exists_norm_iteratedFDeriv_le_of_curves`: uniform bounds for derivatives.
* `HearSurface.unifChartBound_of_curves`: uniform bounds for the chart derivatives on `ℝ × S³`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function Module
open scoped Manifold ContDiff

local notation "E²" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A tangent vector `w` at `y`, shorter than the injectivity radius of `g`, is the logarithm of
`x = exp_y w`, and its square length is the square of the distance of `x` and `y`. -/
theorem gdist_transportX_of_expField (g : Metric S) {x y : S} {w : E²}
    (hw : g.inner y w w < injRad g ^ 2)
    (hx : expField g (⟨y, w⟩ : TangentBundle (𝓡 2) S) = x) :
    gdist g x y ^ 2 = g.inner y w w ∧
      transportX g 0 x y = Real.sqrt (expGram (𝓡 2) (toW g y) w).det ^ (-(1 / 2 : ℝ)) := by
  let w' : TangentSpace (𝓡 2) (toW g y) := w
  have hn : ‖w'‖ ^ 2 = g.inner y w w := norm_sq_toW g y w'
  have hlt : ‖w'‖ < injRad g := by
    refine lt_of_pow_lt_pow_left₀ 2 (injRad_pos g).le ?_
    rw [hn]; exact hw
  have hxW : riemannianExp (𝓡 2) (WithMetric g) (toW g y) w' = toW g x := by
    have h1 := (ofWithMetric_riemannianExp_eq_expField g y w).trans hx
    exact WithMetric.ofWithMetric_injective (h1.trans (WithMetric.ofWithMetric_toWithMetric (g := g) x).symm)
  have hlog : normalLog g (toW g y) (toW g x) = w' := by
    rw [← hxW]
    exact (isNormalDomain_injRad g _).riemannianLog_riemannianExp (mem_ball_zero_iff.2 hlt)
  have hdist : gdist g x y = ‖w'‖ := by
    let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
    have he : riemannianEDist (𝓡 2) (toW g y)
        (riemannianExp (𝓡 2) (WithMetric g) (toW g y) w') = ‖w'‖ₑ :=
      (isNormalDomain_injRad g (toW g y)).edist_riemannianExp_eq_of_mem_ball subset_rfl
        (mem_ball_zero_iff.2 hlt)
    rw [hxW] at he
    change (riemannianEDist (𝓡 2) (toW g x) (toW g y)).toReal = _
    rw [riemannianEDist_comm, he, toReal_eNorm]
  refine ⟨by rw [hdist, hn], ?_⟩
  change normalDensity g (toW g y) (normalLog g (toW g y) (toW g x)) ^ (-(1 / 2 : ℝ)) = _
  rw [hlog]
  rfl

/-- The statement of `gdist_transportX_of_expField` for a vector of the tangent bundle. -/
theorem gdist_transportX_of_expField' (g : Metric S) {x y : S} {z : TangentBundle (𝓡 2) S}
    (hz : z.proj = y) (hw : g.inner z.proj z.snd z.snd < injRad g ^ 2) (hx : expField g z = x) :
    gdist g x y ^ 2 = g.inner z.proj z.snd z.snd ∧
      transportX g 0 x y =
        Real.sqrt (expGram (𝓡 2) (toW g z.proj) z.snd).det ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨y', w⟩ := z
  subst hz
  exact gdist_transportX_of_expField g hw hx

/-- The square length of the logarithm is the square of the distance. -/
theorem inner_logField (g : Metric S) {x y : S} (h : gdist g x y < injRad g) :
    g.inner (logField g x y).proj (logField g x y).snd (logField g x y).snd = gdist g x y ^ 2 := by
  have h3 := gdist_eq_norm_normalLog (g := g) (p := (toW g x, toW g y)) h
  have h4 := norm_sq_toW g y (normalLog g (toW g y) (toW g x))
  exact h4.symm.trans (congrArg (· ^ 2) h3).symm

variable {r : ℝ → Metric S}

/-- **The squared distance and `U₀` of a smooth family of metrics.** Near a pair `(x₀, y₀)` closer
than `ρ` for the metric `r s₀`, the functions `d(x, y)²` and `U₀(x, y)` of the metric `r s` agree
with smooth functions of `(s, x, y)` at those parameters `s` at which the injectivity radius is at
least `ρ`. -/
theorem exists_contMDiffAt_gdist_transportX (hr : IsSmoothMetricFamilyOn r univ) (s₀ : ℝ)
    {x₀ y₀ : S} {ρ : ℝ} (hρ : ρ ≤ injRad (r s₀)) (h : gdist (r s₀) x₀ y₀ < ρ) :
    ∃ N U : ℝ × S × S → ℝ,
      ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) 𝓘(ℝ) ∞ N (s₀, x₀, y₀) ∧
      ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) 𝓘(ℝ) ∞ U (s₀, x₀, y₀) ∧
      ∀ᶠ q in 𝓝 (s₀, x₀, y₀), ρ ≤ injRad (r q.1) →
        gdist (r q.1) q.2.1 q.2.2 ^ 2 = N q ∧ transportX (r q.1) 0 q.2.1 q.2.2 = U q := by
  obtain ⟨L, hL, hL₀, hLe⟩ := exists_contMDiffAt_logField hr s₀ (h.trans_le hρ)
  have hd0 : 0 ≤ gdist (r s₀) x₀ y₀ := ENNReal.toReal_nonneg
  have hρ0 : 0 < ρ := hd0.trans_lt h
  have hmem : (toW (r s₀) x₀, toW (r s₀) y₀) ∈ nearDiag (r s₀) := h.trans_le hρ
  have hLt : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) ((𝓡 2).prod 𝓘(ℝ, E²)) ∞
      (fun q ↦ (TotalSpace.mk' E² (L q).proj (L q).snd : TangentBundle (𝓡 2) S)) (s₀, x₀, y₀) := hL
  set N : ℝ × S × S → ℝ := fun q ↦ (r q.1).inner (L q).proj (L q).snd (L q).snd with hN
  have hNs : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) 𝓘(ℝ) ∞ N (s₀, x₀, y₀) :=
    hr.contMDiffAt_inner_comp le_rfl contMDiffAt_fst (Eventually.of_forall fun _ ↦ mem_univ _)
      hLt hLt
  set D : ℝ × S × S → ℝ := fun q ↦
    (expGram (𝓡 2) (toW (r q.1) (L q).proj) (L q).snd).det with hD
  have hDs : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) 𝓘(ℝ) ∞ D (s₀, x₀, y₀) :=
    (contMDiff_det_expGram_family hr).contMDiffAt.comp (s₀, x₀, y₀) (contMDiffAt_fst.prodMk hL)
  have hD₀ : 0 < D (s₀, x₀, y₀) := by
    have h1 := Real.sqrt_pos.1 (normalDensity_pos (r s₀) (toW (r s₀) y₀) (norm_normalLog_lt hmem))
    have h2 : D (s₀, x₀, y₀) = (expGram (𝓡 2) (toW (r s₀) (logField (r s₀) x₀ y₀).proj)
      (logField (r s₀) x₀ y₀).snd).det := congrArg (fun z : TangentBundle (𝓡 2) S ↦
        (expGram (𝓡 2) (toW (r s₀) z.proj) z.snd).det) hL₀
    rw [h2]
    exact h1
  have hN₀ : N (s₀, x₀, y₀) < ρ ^ 2 := by
    have h2 : N (s₀, x₀, y₀) = (r s₀).inner (logField (r s₀) x₀ y₀).proj
      (logField (r s₀) x₀ y₀).snd (logField (r s₀) x₀ y₀).snd :=
        congrArg (fun z : TangentBundle (𝓡 2) S ↦ (r s₀).inner z.proj z.snd z.snd) hL₀
    rw [h2, inner_logField (r s₀) (h.trans_le hρ)]
    exact pow_lt_pow_left₀ h hd0 two_ne_zero
  refine ⟨N, fun q ↦ Real.sqrt (D q) ^ (-(1 / 2 : ℝ)), hNs, ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.sqrt t ^ (-(1 / 2 : ℝ))) (D (s₀, x₀, y₀)) :=
      (Real.contDiffAt_sqrt hD₀.ne').rpow_const_of_ne (Real.sqrt_pos.2 hD₀).ne'
    exact h1.contMDiffAt.comp (s₀, x₀, y₀) hDs
  · filter_upwards [hLe, hNs.continuousAt.eventually (gt_mem_nhds hN₀)] with q hq hqN hinj
    obtain ⟨s, x, y⟩ := q
    simp only at hq hinj hqN ⊢
    have h5 : N (s, x, y) < injRad (r s) ^ 2 :=
      hqN.trans_le (pow_le_pow_left₀ hρ0.le hinj 2)
    simp only [hN, hD] at h5 ⊢
    exact gdist_transportX_of_expField' (r s) hq.1 h5 hq.2

/-- **The edges of a path for a smooth family of metrics.** Let the distances of the pairs
`(x₀ (a j), x₀ (b j))` for the metric `r s₀` be positive and less than `ρ`. Near `(s₀, x₀)` the
distances and the functions `U₀` of the pairs `(x (a j), x (b j))` for the metric `r s` agree with
smooth functions of `(s, x)` at those parameters `s` at which the injectivity radius is at least
`ρ`. -/
theorem exists_contMDiffAt_edges (hr : IsSmoothMetricFamilyOn r univ) (s₀ : ℝ) {m n : ℕ}
    (a b : Fin m → Fin n) {x₀ : Fin n → S} {ρ : ℝ} (hρ : ρ ≤ injRad (r s₀))
    (h : ∀ j, gdist (r s₀) (x₀ (a j)) (x₀ (b j)) < ρ)
    (h0 : ∀ j, 0 < gdist (r s₀) (x₀ (a j)) (x₀ (b j))) :
    ∃ d U : Fin m → ℝ × (Fin n → S) → ℝ,
      (∀ j, ContMDiffAt (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin n ↦ 𝓡 2)) 𝓘(ℝ) ∞ (d j) (s₀, x₀)) ∧
      (∀ j, ContMDiffAt (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin n ↦ 𝓡 2)) 𝓘(ℝ) ∞ (U j) (s₀, x₀)) ∧
      (∀ j, 0 < d j (s₀, x₀)) ∧
      ∀ᶠ q in 𝓝 (s₀, x₀), ρ ≤ injRad (r q.1) → ∀ j,
        gdist (r q.1) (q.2 (a j)) (q.2 (b j)) = d j q ∧
          transportX (r q.1) 0 (q.2 (a j)) (q.2 (b j)) = U j q := by
  choose N U hN hU hNU using fun j ↦ exists_contMDiffAt_gdist_transportX hr s₀ hρ (h j)
  set e : Fin m → ℝ × (Fin n → S) → ℝ × S × S := fun j q ↦ (q.1, q.2 (a j), q.2 (b j)) with he
  have hes : ∀ j, ContMDiff (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin n ↦ 𝓡 2))
      (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) ∞ (e j) := fun j ↦
    contMDiff_fst.prodMk (((contMDiff_apply (i := a j)).comp contMDiff_snd).prodMk
      ((contMDiff_apply (i := b j)).comp contMDiff_snd))
  have hpos : ∀ j, 0 < N j (e j (s₀, x₀)) := fun j ↦ by
    have h1 := ((hNU j).self_of_nhds hρ).1
    change 0 < N j (s₀, x₀ (a j), x₀ (b j))
    rw [← h1]
    exact pow_pos (h0 j) 2
  refine ⟨fun j q ↦ Real.sqrt (N j (e j q)), fun j q ↦ U j (e j q), fun j ↦ ?_, fun j ↦ ?_,
    fun j ↦ Real.sqrt_pos.2 (hpos j), ?_⟩
  · have h1 : ContDiffAt ℝ ∞ Real.sqrt (N j (e j (s₀, x₀))) := Real.contDiffAt_sqrt (hpos j).ne'
    exact h1.contMDiffAt.comp (s₀, x₀) ((hN j).comp (s₀, x₀) (hes j).contMDiffAt)
  · exact (hU j).comp (s₀, x₀) (hes j).contMDiffAt
  · have h1 : ∀ j, ∀ᶠ q in 𝓝 (s₀, x₀), ρ ≤ injRad (r q.1) →
        gdist (r q.1) (q.2 (a j)) (q.2 (b j)) ^ 2 = N j (e j q) ∧
          transportX (r q.1) 0 (q.2 (a j)) (q.2 (b j)) = U j (e j q) := fun j ↦
      Tendsto.eventually (f := e j) (l₂ := 𝓝 (s₀, x₀ (a j), x₀ (b j)))
        ((hes j).continuous.continuousAt (x := (s₀, x₀))) (hNU j)
    filter_upwards [eventually_all.2 h1] with q hq hinj j
    obtain ⟨h2, h3⟩ := hq j hinj
    exact ⟨by rw [← h2]; exact (Real.sqrt_sq ENNReal.toReal_nonneg).symm, h3⟩

open scoped TauCeti.MetricCInfty in
/-- **Smooth curves through converging metrics.** Each sequence of members of a converging sequence
of metrics has a subsequence on a smooth curve of metrics, at parameters that converge to `0`. The
metric at the parameter `0` is the limit or a member of the sequence. -/
theorem exists_curve_of_tendsto {ηs : ℕ → Metric S} {η₀ : Metric S}
    (hlim : Tendsto ηs atTop (𝓝 η₀)) (u : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∃ r : ℝ → Metric S,
      IsSmoothMetricFamilyOn r univ ∧ (r 0 = η₀ ∨ ∃ m, r 0 = ηs m) ∧
        ∀ j, r (c j) = ηs (u (φ j)) := by
  by_cases hu : Tendsto u atTop atTop
  · obtain ⟨φ, hφ, c, hc, r, hr, h0, h1⟩ := exists_isSmoothMetricFamilyOn_of_tendsto (hlim.comp hu)
    exact ⟨φ, hφ, c, hc, r, hr, .inl h0, h1⟩
  · have h1 : ∃ m, ∃ᶠ j in atTop, u j = m := by
      by_contra hcon
      push Not at hcon
      refine hu (tendsto_atTop.2 fun N ↦ ?_)
      have h2 : ∀ᶠ j in atTop, ∀ m ∈ Finset.range N, u j ≠ m :=
        (Filter.eventually_all_finset _).2 fun m _ ↦ hcon m
      filter_upwards [h2] with j hj
      by_contra hlt
      exact hj (u j) (Finset.mem_range.2 (not_le.1 hlt)) rfl
    obtain ⟨m, hm⟩ := h1
    obtain ⟨φ, hφ, hφm⟩ := extraction_of_frequently_atTop hm
    obtain ⟨φ', hφ', c, hc, r, hr, h0, h1⟩ :=
      exists_isSmoothMetricFamilyOn_of_tendsto (tendsto_const_nhds (x := ηs m) (f := atTop (α := ℕ)))
    exact ⟨φ, hφ, c, hc, r, hr, .inr ⟨m, h0⟩, fun j ↦ by rw [h1, hφm]⟩

/-! ### Uniform bounds for derivatives -/

section Bounds

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The derivatives of order `k` in the second variable of a function smooth at a point are bounded
near the point. -/
theorem exists_eventually_norm_iteratedFDeriv_slice_le {f : ℝ × V → G} {s₀ : ℝ} {z₀ : V}
    (hf : ContDiffAt ℝ ∞ f (s₀, z₀)) (k : ℕ) :
    ∃ C, ∀ᶠ q in 𝓝 (s₀, z₀), ‖iteratedFDeriv ℝ k (fun z ↦ f (q.1, z)) q.2‖ ≤ C := by
  obtain ⟨u, hu, hzu, hfu⟩ : ∃ u, IsOpen u ∧ (s₀, z₀) ∈ u ∧ ContDiffOn ℝ k f u := by
    obtain ⟨u, hu, hfu⟩ := (hf.of_le (m := k) (by exact_mod_cast le_top)).eventually (by simp)
      |>.exists_mem
    obtain ⟨v, hv, hvo, hzv⟩ := mem_nhds_iff.1 hu
    exact ⟨v, hvo, hzv, fun q hq ↦ (hfu q (hv hq)).contDiffWithinAt⟩
  set J : V →L[ℝ] ℝ × V := ContinuousLinearMap.inr ℝ ℝ V
  have hslice : ∀ q ∈ u, ‖iteratedFDeriv ℝ k (fun z ↦ f (q.1, z)) q.2‖ ≤
      ‖iteratedFDeriv ℝ k f q‖ * ∏ _i : Fin k, ‖J‖ := by
    intro q hq
    set a : ℝ × V := (q.1, 0)
    set s : Set (ℝ × V) := (fun w ↦ w + a) ⁻¹' u
    have hs : IsOpen s := hu.preimage (by fun_prop)
    have hfs : ContDiffOn ℝ k (fun w ↦ f (w + a)) s :=
      hfu.comp (contDiff_id.add contDiff_const).contDiffOn fun w hw ↦ hw
    have hJq : J q.2 + a = q := by simp [J, a]
    have hx : J q.2 ∈ s := by change J q.2 + a ∈ u; rwa [hJq]
    have hJs : IsOpen (J ⁻¹' s) := hs.preimage J.continuous
    have h1 := J.iteratedFDerivWithin_comp_right hfs hs.uniqueDiffOn hJs.uniqueDiffOn hx
      (i := k) le_rfl
    rw [iteratedFDerivWithin_of_isOpen k hJs hx, iteratedFDerivWithin_of_isOpen k hs hx,
      iteratedFDeriv_comp_add_right, hJq] at h1
    have h2 : (fun w ↦ f (w + a)) ∘ J = fun z ↦ f (q.1, z) := by
      funext z; simp [J, a]
    rw [← h2, h1]
    exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  have hc : ContinuousAt (fun q ↦ ‖iteratedFDeriv ℝ k f q‖ * ∏ _i : Fin k, ‖J‖) (s₀, z₀) := by
    have h1 : ContinuousAt (iteratedFDeriv ℝ k f) (s₀, z₀) :=
      ((hfu.continuousOn_iteratedFDerivWithin le_rfl hu.uniqueDiffOn).congr
        fun q hq ↦ (iteratedFDerivWithin_of_isOpen k hu hq).symm).continuousAt (hu.mem_nhds hzu)
    exact h1.norm.mul continuousAt_const
  refine ⟨‖iteratedFDeriv ℝ k f (s₀, z₀)‖ * ∏ _i : Fin k, ‖J‖ + 1, ?_⟩
  filter_upwards [hu.mem_nhds hzu, hc.eventually (gt_mem_nhds (lt_add_one _))] with q hq h
  exact (hslice q hq).trans h.le

/-- **Uniform bounds for derivatives from smooth curves of functions.** Let `F i` be a family of
functions. If each sequence of indices has a subsequence along which the functions are, near each
point of the compact set `K`, the slices at parameters `c j → 0` of a function smooth in the
parameter and the point, then the derivatives of order `k` of the functions `F i` are bounded on
`K`, uniformly in `i`. -/
theorem exists_norm_iteratedFDeriv_le_of_curves {ι : Type*} {F : ι → V → G} {K : Set V}
    (hK : IsCompact K) (k : ℕ)
    (H : ∀ u : ℕ → ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
      ∀ z₀ ∈ K, ∃ f : ℝ × V → G, ContDiffAt ℝ ∞ f (0, z₀) ∧ ∃ W ∈ 𝓝 z₀,
        ∀ᶠ j in atTop, ∀ z ∈ W, F (u (φ j)) z = f (c j, z)) :
    ∃ C, ∀ i, ∀ z ∈ K, ‖iteratedFDeriv ℝ k (F i) z‖ ≤ C := by
  by_contra hcon
  push Not at hcon
  choose u z hzK hz using fun m : ℕ ↦ hcon m
  obtain ⟨φ, hφ, c, hc, hf⟩ := H u
  obtain ⟨z₀, hz₀, θ, hθ, hzθ⟩ := hK.tendsto_subseq (x := fun j ↦ z (φ j)) fun j ↦ hzK _
  obtain ⟨f, hfs, W, hW, hFf⟩ := hf z₀ hz₀
  obtain ⟨C, hC⟩ := exists_eventually_norm_iteratedFDeriv_slice_le hfs k
  have h1 : Tendsto (fun j ↦ (c (θ j), z (φ (θ j)))) atTop (𝓝 (0, z₀)) :=
    (hc.comp hθ.tendsto_atTop).prodMk_nhds hzθ
  obtain ⟨m, hm⟩ := exists_nat_gt C
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := ((h1.eventually hC).and ((hzθ.eventually
    (interior_mem_nhds.2 hW)).and ((hθ.tendsto_atTop.eventually hFf).and
      (eventually_ge_atTop m)))).exists
  have h2 : F (u (φ (θ j))) =ᶠ[𝓝 (z (φ (θ j)))] fun z ↦ f (c (θ j), z) := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hj2] with w hw using hj3 w hw
  have h3 := hz (φ (θ j))
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h2 k).eq_of_nhds] at h3
  have h4 : (m : ℝ) ≤ (φ (θ j) : ℕ) := by
    exact_mod_cast hj4.trans ((hθ.le_apply).trans hφ.le_apply)
  linarith

end Bounds

/-- **Uniform chart bounds from smooth curves of functions.** If each sequence of indices has a
subsequence along which the functions `F i` are, near each point, the slices at parameters
`c j → 0` of a function smooth in the parameter and the point, then the chart derivatives of the
functions `F i` are bounded on compact chart sets, uniformly in `i`. -/
theorem unifChartBound_of_curves {ι : Type*} {F : ι → ℝ × (Fin 3 → S) → ℂ}
    (H : ∀ u : ℕ → ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
      ∀ q₀ : ℝ × (Fin 3 → S), ∃ f : ℝ × (ℝ × (Fin 3 → S)) → ℂ,
        ContMDiffAt (𝓘(ℝ).prod ampModel) 𝓘(ℝ, ℂ) ∞ f (0, q₀) ∧
          ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), ∀ j, p.1 = c j → F (u (φ j)) p.2 = f p) :
    UnifChartBound F fun _ ↦ True := by
  intro k p K hK hKt
  have ho : IsOpen (extChartAt ampModel p).target := isOpen_extChartAt_target p
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_of_curves
    (F := fun i ↦ F i ∘ (extChartAt ampModel p).symm) hK k (fun u ↦ by
      obtain ⟨φ, hφ, c, hc, hf⟩ := H u
      refine ⟨φ, hφ, c, hc, fun z₀ hz₀ ↦ ?_⟩
      obtain ⟨f, hfs, hfe⟩ := hf ((extChartAt ampModel p).symm z₀)
      have hsym : ContMDiffAt 𝓘(ℝ, ℝ × (Fin 3 → E²)) ampModel ∞ (extChartAt ampModel p).symm z₀ :=
        (contMDiffOn_extChartAt_symm p).contMDiffAt (ho.mem_nhds (hKt hz₀))
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × (Fin 3 → E²))) (𝓘(ℝ).prod ampModel) ∞
          (fun w : ℝ × (ℝ × (Fin 3 → E²)) ↦ (w.1, (extChartAt ampModel p).symm w.2)) (0, z₀) :=
        (contDiff_fst.contMDiff.contMDiffAt).prodMk
          (hsym.comp ((0 : ℝ), z₀) contDiff_snd.contMDiff.contMDiffAt)
      refine ⟨fun w ↦ f (w.1, (extChartAt ampModel p).symm w.2),
        contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp ((0 : ℝ), z₀) hfs h1), ?_⟩
      have h2 := h1.continuousAt.eventually hfe
      rw [nhds_prod_eq] at h2
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 h2
      refine ⟨{z | pb z}, hpb, ?_⟩
      filter_upwards [hc.eventually hpa] with j hj z hz
      exact hab hj hz j rfl)
  exact ⟨C, fun i _ z hz ↦ hC i z hz⟩

end HearSurface
