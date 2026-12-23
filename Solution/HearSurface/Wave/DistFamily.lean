module

public import Solution.HearSurface.Wave.LogFamily
public import Solution.HearSurface.Wave.Background
public import Solution.HearSurface.Marks.Geometry
public import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# The distance of converging metrics on a smooth curve

Let `r` be a smooth family of metrics on a closed surface, and let `r (c j) → r 0` in `C^∞` with
`c j → 0`. This module proves that near a pair of points closer than the injectivity radius at one
of them the squared distances of the metrics `r (c j)` are the slices of one smooth function.

## Main results

* `HearSurface.exists_contMDiffAt_gdist_sq`: the squared distances.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function Module
open scoped Manifold ContDiff TauCeti.MetricCInfty

local notation "E²" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S] {r : ℝ → Metric S}

/-- **The local inverse of the exponential maps of a smooth family of metrics.** -/
theorem exists_inverse_expPair (hr : IsSmoothMetricFamilyOn r univ) (s₀ : ℝ)
    (z₀ : TangentBundle (𝓡 2) S)
    (hz : IsLocalDiffeomorphAt (𝓡 2).tangent ((𝓡 2).prod (𝓡 2)) ∞
      (fun z : TangentBundle (𝓡 2) S ↦ (z.proj, expField (r s₀) z)) z₀) :
    ∃ L : ℝ × S × S → TangentBundle (𝓡 2) S,
      ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) (𝓡 2).tangent ∞ L
        (s₀, expField (r s₀) z₀, z₀.proj) ∧
      ∀ᶠ p in 𝓝 (s₀, z₀), L (p.1, expField (r p.1) p.2, p.2.proj) = p.2 := by
  have hloc := isLocalDiffeomorphAt_expPair hr s₀ z₀ hz
  set sw : ℝ × S × S → ℝ × S × S := fun q ↦ (q.1, q.2.2, q.2.1) with hsw
  have hsws : ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) ∞ sw :=
    contMDiff_fst.prodMk ((contMDiff_snd.comp contMDiff_snd).prodMk
      (contMDiff_fst.comp contMDiff_snd))
  refine ⟨fun q ↦ (hloc.localInverse (sw q)).2, ?_, ?_⟩
  · exact contMDiffAt_snd.comp _ (ContMDiffAt.comp (s₀, expField (r s₀) z₀, z₀.proj)
      (hloc.contMDiffAt_localInverse) hsws.contMDiffAt)
  · filter_upwards [hloc.localInverse_eventuallyEq_left] with p hp
    exact congrArg Prod.snd hp

/-- A minimizing vector: a tangent vector `z` at `y` with `exp_y z = x` whose square length for `g` is
`d(x, y)²`. -/
theorem exists_expField_eq_and_inner_eq (g : Metric S) (x y : S) :
    ∃ z : TangentBundle (𝓡 2) S, z.proj = y ∧ expField g z = x ∧
      g.inner z.proj z.snd z.snd = gdist g x y ^ 2 := by
  obtain ⟨v, hv, hn⟩ := exists_riemannianExp_eq_and_enorm_eq_riemannianEDist_of_compactSpace
    (I := 𝓡 2) (M := WithMetric g) (toW g y) (toW g x)
  refine ⟨⟨y, v⟩, rfl, ?_, ?_⟩
  · exact (ofWithMetric_riemannianExp_eq_expField g y v).symm.trans
      (congrArg WithMetric.ofWithMetric hv)
  · refine (norm_sq_toW g y v).symm.trans ?_
    rw [gdist_comm, gdist, ← hn, toReal_eNorm]

/-- Two tangent vectors at `y` with the same endpoint and with square lengths less than the square
of the injectivity radius at `y` are equal. -/
theorem eq_of_expField_eq (g : Metric S) {z z' : TangentBundle (𝓡 2) S} (hp : z'.proj = z.proj)
    (he : expField g z' = expField g z) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ENNReal.ofReal d < injRadiusAt g z.proj)
    (hz : g.inner z.proj z.snd z.snd = d ^ 2) (hz' : g.inner z'.proj z'.snd z'.snd = d ^ 2) :
    z' = z := by
  obtain ⟨y, v⟩ := z
  obtain ⟨y', v'⟩ := z'
  obtain rfl : y' = y := hp
  have hN := isNormalDomain_eball_injectivityRadiusAt (I := 𝓡 2) (M := WithMetric g)
    (p := toW g y') (lt_of_le_of_lt bot_le hd)
  have hmem : ∀ w : TangentSpace (𝓡 2) (toW g y'), g.inner y' w w = d ^ 2 →
      w ∈ Metric.eball (0 : TangentSpace (𝓡 2) (toW g y')) (injRadiusAt g y') := by
    intro w hw
    have h1 : ‖w‖ = d := by
      have := (norm_sq_toW g y' w).trans hw
      exact (pow_left_inj₀ (norm_nonneg _) hd0 two_ne_zero).1 this
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, h1]
    exact hd
  have hv : (v' : E²) = v := hN.injOn (hmem v' hz') (hmem v hz)
    (WithMetric.ofWithMetric_injective
      (((ofWithMetric_riemannianExp_eq_expField g y' v').trans he).trans
        (ofWithMetric_riemannianExp_eq_expField g y' v).symm))
  exact congrArg (TotalSpace.mk (F := E²) (E := TangentSpace (𝓡 2)) y') hv

/-- The tangent vectors of bounded length for `g` form a compact set. -/
theorem isCompact_setOf_inner_le (g : Metric S) (R : ℝ) :
    IsCompact {z : TangentBundle (𝓡 2) S | g.inner z.proj z.snd z.snd ≤ R} := by
  let : RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 2) ∞ E² (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle E² (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)
  have h1 := (isCompact_univ (X := S)).norm_le_bundle (F := E²)
    (E := fun x : S ↦ TangentSpace (𝓡 2) x) (Real.sqrt R)
  have hn : ∀ z : TangentBundle (𝓡 2) S, ‖z.snd‖ ^ 2 = g.inner z.proj z.snd z.snd := fun z ↦
    (real_inner_self_eq_norm_sq z.snd).symm
  by_cases hR : 0 ≤ R
  · convert h1 using 1
    ext z
    simp only [mem_ofPred_eq, mem_univ, true_and]
    rw [Real.le_sqrt (norm_nonneg _) hR, hn]
  · have h2 : {z : TangentBundle (𝓡 2) S | g.inner z.proj z.snd z.snd ≤ R} = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦ hR (le_trans (by rw [← hn]; positivity) hz)
    rw [h2]
    exact isCompact_empty

/-- **The squared distances along a smooth curve of metrics.** Let `r (c j) → r 0` in `C^∞` with
`c j → 0`, and let the distance of `x₀` and `y₀` for `r 0` be less than the injectivity radius of `r 0`
at `y₀`. Near `(x₀, y₀)` and for large `j` the squared distance `d(x, y)²` of the metric `r (c j)` is
`N (c j, x, y)` for one function `N` smooth at `(0, x₀, y₀)`. -/
theorem exists_contMDiffAt_gdist_sq (hr : IsSmoothMetricFamilyOn r univ) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hrc : Tendsto (fun j ↦ r (c j)) atTop (𝓝 (r 0))) {x₀ y₀ : S}
    (h : riemannianEDist (𝓡 2) (pt (r 0) y₀) (pt (r 0) x₀) < injRadiusAt (r 0) y₀) :
    ∃ N : ℝ × S × S → ℝ,
      ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) 𝓘(ℝ) ∞ N (0, x₀, y₀) ∧
      ∀ᶠ p : ℕ × S × S in atTop ×ˢ 𝓝 (x₀, y₀),
        gdist (r (c p.1)) p.2.1 p.2.2 ^ 2 = N (c p.1, p.2) := by
  set d := gdist (r 0) x₀ y₀ with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdlt : ENNReal.ofReal d < injRadiusAt (r 0) y₀ := by
    rw [hd, gdist_comm, gdist, ENNReal.ofReal_toReal (ne_top_of_lt h)]
    exact h
  obtain ⟨z₀, hz₀p, hz₀e, hz₀n⟩ := exists_expField_eq_and_inner_eq (r 0) x₀ y₀
  have hz₀d : ENNReal.ofReal d < injRadiusAt (r 0) z₀.proj := hz₀p ▸ hdlt
  have hloc : IsLocalDiffeomorphAt (𝓡 2).tangent ((𝓡 2).prod (𝓡 2)) ∞
      (fun z : TangentBundle (𝓡 2) S ↦ (z.proj, expField (r 0) z)) z₀ := by
    obtain ⟨y, v⟩ := z₀
    refine isLocalDiffeomorphAt_expField_of_isNormalDomain (r 0) y (v := v)
      (isNormalDomain_eball_injectivityRadiusAt (lt_of_le_of_lt bot_le hz₀d)) ?_
    let v' : TangentSpace (𝓡 2) (toW (r 0) y) := v
    have h1 : ‖v'‖ = d := by
      have := (norm_sq_toW (r 0) y v').trans hz₀n
      exact (pow_left_inj₀ (norm_nonneg _) hd0 two_ne_zero).1 this
    change v' ∈ _
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, h1]
    exact hz₀d
  obtain ⟨L, hL, hLe⟩ := exists_inverse_expPair hr 0 z₀ hloc
  rw [hz₀e, hz₀p] at hL
  have hLt : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) ((𝓡 2).prod 𝓘(ℝ, E²)) ∞
      (fun q ↦ (TotalSpace.mk' E² (L q).proj (L q).snd : TangentBundle (𝓡 2) S)) (0, x₀, y₀) := hL
  refine ⟨fun q ↦ (r q.1).inner (L q).proj (L q).snd (L q).snd,
    hr.contMDiffAt_inner_comp le_rfl contMDiffAt_fst (Eventually.of_forall fun _ ↦ mem_univ _)
      hLt hLt, ?_⟩
  by_contra hcon
  have : TopologicalSpace.MetrizableSpace S := Manifold.metrizableSpace (𝓡 2) S
  obtain ⟨p, hp, hpne⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  have hp1 : Tendsto (fun k ↦ (p k).1) atTop atTop := tendsto_fst.comp hp
  have hp2 : Tendsto (fun k ↦ (p k).2) atTop (𝓝 (x₀, y₀)) := tendsto_snd.comp hp
  have hpx : Tendsto (fun k ↦ (p k).2.1) atTop (𝓝 x₀) := (continuous_fst.tendsto _).comp hp2
  have hpy : Tendsto (fun k ↦ (p k).2.2) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hp2
  have hck : Tendsto (fun k ↦ c (p k).1) atTop (𝓝 0) := hc.comp hp1
  have hdk : Tendsto (fun k ↦ gdist (r (c (p k).1)) (p k).2.1 (p k).2.2) atTop (𝓝 d) :=
    tendsto_gdist_of_tendsto (hrc.comp hp1) hpx hpy
  choose z hzp hze hzn using fun k ↦
    exists_expField_eq_and_inner_eq (r (c (p k).1)) (p k).2.1 (p k).2.2
  -- the minimizing vectors stay in a compact set
  obtain ⟨M, hM⟩ := (hdk.pow 2).bddAbove_range
  obtain ⟨K, hK0, hK⟩ := (isBackground_of_tendsto' (ηs := fun j ↦ r (c j)) hrc
    (fun k : ℕ ↦ k) (fun _ ↦ 1) (by simp)).exists_inner_le
  have : FirstCountableTopology (ModelProd (EuclideanSpace ℝ (Fin 2)) E²) :=
    inferInstanceAs (FirstCountableTopology (E² × E²))
  have : FirstCountableTopology (TangentBundle (𝓡 2) S) :=
    ChartedSpace.firstCountableTopology (H := ModelProd (EuclideanSpace ℝ (Fin 2)) E²)
  obtain ⟨z', -, ψ, hψ, hψz⟩ := (isCompact_setOf_inner_le (r (c 0)) (K * M)).tendsto_subseq
    (x := z) fun k ↦ by
      refine (hK 0 (p k).1 _ _).trans (mul_le_mul_of_nonneg_left ?_ hK0.le)
      rw [hzn]
      exact hM ⟨k, rfl⟩
  have hpair : Tendsto (fun k ↦ (c (p (ψ k)).1, z (ψ k))) atTop (𝓝 ((0 : ℝ), z')) :=
    (hck.comp hψ.tendsto_atTop).prodMk_nhds hψz
  -- the limit is the minimizing vector `z₀`
  have hz'p : z'.proj = y₀ := by
    have h1 := ((FiberBundle.continuous_proj E² (TangentSpace (𝓡 2) : S → Type)).tendsto z').comp hψz
    refine tendsto_nhds_unique h1 ((hpy.comp hψ.tendsto_atTop).congr fun k ↦ ?_)
    exact (hzp (ψ k)).symm
  have hz'e : expField (r 0) z' = x₀ := by
    have h1 := ((contMDiff_expField hr).continuous.tendsto ((0 : ℝ), z')).comp hpair
    refine tendsto_nhds_unique h1 ((hpx.comp hψ.tendsto_atTop).congr fun k ↦ ?_)
    exact (hze (ψ k)).symm
  have hz'n : (r 0).inner z'.proj z'.snd z'.snd = d ^ 2 := by
    have hsm : ContMDiff (𝓘(ℝ).prod (𝓡 2).tangent) 𝓘(ℝ) ∞
        (fun q : ℝ × TangentBundle (𝓡 2) S ↦ (r q.1).inner q.2.proj q.2.snd q.2.snd) := fun q ↦
      hr.contMDiffAt_inner_comp le_rfl contMDiffAt_fst (Eventually.of_forall fun _ ↦ mem_univ _)
        (contMDiffAt_snd (I := 𝓘(ℝ)) (J := (𝓡 2).tangent))
        (contMDiffAt_snd (I := 𝓘(ℝ)) (J := (𝓡 2).tangent))
    have h1 := (hsm.continuous.tendsto ((0 : ℝ), z')).comp hpair
    refine tendsto_nhds_unique h1 (((hdk.pow 2).comp hψ.tendsto_atTop).congr fun k ↦ ?_)
    exact (hzn (ψ k)).symm
  have hzz : z' = z₀ := eq_of_expField_eq (r 0) (hz'p.trans hz₀p.symm) (hz'e.trans hz₀e.symm)
    hd0 hz₀d hz₀n hz'n
  rw [hzz] at hpair
  obtain ⟨k, hk⟩ := (hpair.eventually hLe).exists
  refine hpne (ψ k) ?_
  simp only at hk
  rw [hze, hzp] at hk
  have hk' : L (c (p (ψ k)).1, (p (ψ k)).2) = z (ψ k) := hk
  rw [← hzn (ψ k)]
  exact congrArg (fun w : TangentBundle (𝓡 2) S ↦
    (r (c (p (ψ k)).1)).inner w.proj w.snd w.snd) hk'.symm

end HearSurface
