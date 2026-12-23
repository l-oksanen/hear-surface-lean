module

public import Solution.HearSurface.Wave.DistFamily
public import Solution.HearSurface.Wave.ShellArea
public import Solution.HearSurface.Wave.MetricCurve
public import Solution.HearSurface.Marks.WaveForm
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Image.Bound

/-!
# The perimeter along converging metrics, and areas in charts

## Main results

* `HearSurface.exists_contMDiffAt_perim`: along a smooth curve of metrics the perimeters near a short
  nondegenerate triangle are the slices of one smooth function.
* `HearSurface.exists_vol_chart_le_of_tendsto`: along converging metrics the areas in a chart are at
  most a constant times the Lebesgue measure.
* `HearSurface.exists_vol_perim_shell_le`: the area of a thin shell of the perimeter.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function Module MeasureTheory
open scoped Manifold ContDiff TauCeti.MetricCInfty

local notation "E²" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S] {r : ℝ → Metric S}

/-- **The perimeters along a smooth curve of metrics.** Let `r (c j) → r 0` in `C^∞` with
`c j → 0`, and let `z₀` be a short nondegenerate triangle of `r 0`. Near `z₀` the perimeters of the
metrics `r (c j)`, for large `j`, and of `r 0` are the slices of one function smooth at `(0, z₀)`. -/
theorem exists_contMDiffAt_perim (hr : IsSmoothMetricFamilyOn r univ) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hrc : Tendsto (fun j ↦ r (c j)) atTop (𝓝 (r 0)))
    {z₀ : Fin 3 → S} (hz₀ : IsShortNondeg (r 0) z₀) :
    ∃ F : ℝ × (Fin 3 → S) → ℝ,
      ContMDiffAt (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓡 2)) 𝓘(ℝ) ∞ F (0, z₀) ∧
      (∀ᶠ z in 𝓝 z₀, perim (r 0) z = F (0, z)) ∧
      ∀ᶠ p : ℕ × (Fin 3 → S) in atTop ×ˢ 𝓝 z₀, perim (r (c p.1)) p.2 = F (c p.1, p.2) := by
  obtain ⟨hinj, ⟨W, hW, hzW⟩, -⟩ := hz₀
  have hedge : ∀ j : Fin 3, ∃ D : ℝ × (Fin 3 → S) → ℝ,
      ContMDiffAt (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓡 2)) 𝓘(ℝ) ∞ D (0, z₀) ∧
      ∀ᶠ p : ℕ × (Fin 3 → S) in atTop ×ˢ 𝓝 z₀,
        gdist (r (c p.1)) (p.2 j) (p.2 (j + 1)) = D (c p.1, p.2) := by
    intro j
    have hne : z₀ j ≠ z₀ (j + 1) := hinj.ne (by fin_cases j <;> decide)
    obtain ⟨N, hN, hNe⟩ := exists_contMDiffAt_gdist_sq hr hc hrc (x₀ := z₀ j) (y₀ := z₀ (j + 1))
      (hW.lt_injRadiusAt _ (hzW _) _ (hzW _))
    set e : ℝ × (Fin 3 → S) → ℝ × S × S := fun q ↦ (q.1, q.2 j, q.2 (j + 1))
    have hes : ContMDiff (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓡 2))
        (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) ∞ e :=
      contMDiff_fst.prodMk (((contMDiff_apply (i := j)).comp contMDiff_snd).prodMk
        ((contMDiff_apply (i := j + 1)).comp contMDiff_snd))
    have hpair : Tendsto (fun z : Fin 3 → S ↦ (z j, z (j + 1))) (𝓝 z₀)
        (𝓝 (z₀ j, z₀ (j + 1))) :=
      ((continuous_apply j).prodMk (continuous_apply (j + 1))).tendsto z₀
    have hNe' : ∀ᶠ p : ℕ × (Fin 3 → S) in atTop ×ˢ 𝓝 z₀,
        gdist (r (c p.1)) (p.2 j) (p.2 (j + 1)) ^ 2 = N (e (c p.1, p.2)) :=
      (tendsto_id.prodMap hpair).eventually hNe
    have hpos : 0 < N (e (0, z₀)) := by
      have h1 : ∀ᶠ k in atTop, gdist (r (c k)) (z₀ j) (z₀ (j + 1)) ^ 2 = N (e (c k, z₀)) :=
        (tendsto_id.prodMk tendsto_const_nhds).eventually hNe'
      have h2 : Tendsto (fun k ↦ N (e (c k, z₀))) atTop (𝓝 (N (e (0, z₀)))) :=
        (hN.continuousAt.comp_of_eq hes.continuous.continuousAt rfl).tendsto.comp
          (hc.prodMk_nhds tendsto_const_nhds)
      have h3 := (tendsto_gdist_of_tendsto hrc (tendsto_const_nhds (x := z₀ j))
        (tendsto_const_nhds (x := z₀ (j + 1)))).pow 2
      rw [← tendsto_nhds_unique (h3.congr' h1) h2]
      exact pow_pos ((gdist_pos (g := r 0)).2 hne) 2
    refine ⟨fun q ↦ Real.sqrt (N (e q)), ?_, ?_⟩
    · have h1 : ContDiffAt ℝ ∞ Real.sqrt (N (e (0, z₀))) := Real.contDiffAt_sqrt hpos.ne'
      exact h1.contMDiffAt.comp ((0 : ℝ), z₀) (ContMDiffAt.comp ((0 : ℝ), z₀) hN hes.contMDiffAt)
    · filter_upwards [hNe'] with p hp
      rw [← hp]
      exact (Real.sqrt_sq ENNReal.toReal_nonneg).symm
  choose D hD hDe using hedge
  have hper : ∀ (η : Metric S) (z : Fin 3 → S), perim η z = ∑ j, gdist η (z j) (z (j + 1)) := by
    intro η z
    simp only [perim, perimeter, Fin.sum_univ_three]
    rfl
  have hFs : ContMDiffAt (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓡 2)) 𝓘(ℝ) ∞
      (fun q ↦ ∑ j, D j q) (0, z₀) := contMDiffAt_finsetSum (t := Finset.univ) fun j _ ↦ hD j
  have hFe : ∀ᶠ p : ℕ × (Fin 3 → S) in atTop ×ˢ 𝓝 z₀,
      perim (r (c p.1)) p.2 = ∑ j, D j (c p.1, p.2) := by
    filter_upwards [eventually_all.2 hDe] with p hp
    rw [hper]
    exact Finset.sum_congr rfl fun j _ ↦ hp j
  refine ⟨fun q ↦ ∑ j, D j q, hFs, ?_, hFe⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, ∀ᶠ k in atTop, perim (r (c k)) z = ∑ j, D j (c k, z) := by
    exact (Filter.eventually_swap_iff.1 hFe).curry
  have h2 : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun q ↦ ∑ j, D j q) ((0 : ℝ), z) := by
    have h3 : ∀ᶠ q in 𝓝 ((0 : ℝ), z₀), ContinuousAt (fun q ↦ ∑ j, D j q) q := by
      have h4 := (contMDiffAt_iff_contMDiffAt_nhds (n := 0) (by simp)).1 (hFs.of_le (by simp))
      exact h4.mono fun q hq ↦ hq.continuousAt
    exact (Continuous.tendsto (by fun_prop : Continuous fun z : Fin 3 → S ↦ ((0 : ℝ), z)) z₀).eventually h3
  filter_upwards [h1, h2] with z hz hz'
  have h5 : Tendsto (fun k ↦ ∑ j, D j (c k, z)) atTop (𝓝 (∑ j, D j (0, z))) :=
    hz'.tendsto.comp (hc.prodMk_nhds tendsto_const_nhds)
  have h6 : Tendsto (fun k ↦ perim (r (c k)) z) atTop (𝓝 (perim (r 0) z)) := by
    simp only [hper]
    exact tendsto_finsetSum _ fun j _ ↦
      tendsto_gdist_of_tendsto hrc tendsto_const_nhds tendsto_const_nhds
  exact tendsto_nhds_unique (h6.congr' hz) h5

/-- **Areas in a chart.** On a compact subset of the target of a chart, the area of `g` is at most a
constant times the Lebesgue measure of the chart coordinates. -/
theorem exists_vol_chart_le (g : Metric S) (y₀ : S) {K : Set E²} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) y₀).target) :
    ∃ C, 0 ≤ C ∧ ∀ A ⊆ K, MeasurableSet A →
      vol g (WithMetric.ofWithMetric ⁻¹' ((extChartAt (𝓡 2) y₀).symm '' A)) ≤
        ENNReal.ofReal C * volume A := by
  set φ := extChartAt (𝓡 2) y₀
  have ho : IsOpen φ.target := isOpen_extChartAt_target y₀
  set σ : E² → WithMetric g := fun ξ ↦ toW g (φ.symm ξ)
  have hσ : ContMDiffOn 𝓘(ℝ, E²) (𝓡 2) ∞ σ φ.target :=
    WithMetric.contMDiff_toWithMetric.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀)
  have hcont := hσ.continuousOn_norm_mfderiv_apply (by simp) ho
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : E²) 1)).exists_bound_of_continuousOn
    (hcont.mono (prod_mono hKt (subset_univ _)))
  have hCb : ∀ ξ ∈ K, ∀ v : E², ‖mfderiv 𝓘(ℝ, E²) (𝓡 2) σ ξ v‖ ≤ |C| * ‖v‖ := by
    intro ξ hξ v
    have h1 : ∀ u : E², ‖u‖ ≤ 1 → ‖mfderiv 𝓘(ℝ, E²) (𝓡 2) σ ξ u‖ ≤ |C| := fun u hu ↦ by
      have := hC (ξ, u) ⟨hξ, by simpa using hu⟩
      rw [norm_norm] at this
      exact this.trans (le_abs_self C)
    let T : E² →L[ℝ] TangentSpace (𝓡 2) (σ ξ) := mfderiv 𝓘(ℝ, E²) (𝓡 2) σ ξ
    exact ContinuousLinearMap.le_of_opNorm_le T
      (ContinuousLinearMap.opNorm_le_of_unit_norm (𝕜 := ℝ) (abs_nonneg _) fun u hu ↦ h1 u hu.le) v
  refine ⟨|C| ^ 2, by positivity, fun A hAK hA ↦ ?_⟩
  have himg : (WithMetric.ofWithMetric ⁻¹' (φ.symm '' A) : Set (WithMetric g)) = σ '' A := by
    ext x
    constructor
    · rintro ⟨ξ, hξ, hx⟩
      exact ⟨ξ, hξ, by simp only [σ, hx, WithMetric.toWithMetric_ofWithMetric]⟩
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨ξ, hξ, rfl⟩
  rw [himg]
  have hinj : InjOn σ A := fun ξ hξ ξ' hξ' h ↦
    φ.symm.injOn (hKt (hAK hξ)) (hKt (hAK hξ')) (WithMetric.toWithMetric_injective (g := g) h)
  have := riemannianVolume_image_le_of_norm_mfderiv_le (I := 𝓡 2) (M := WithMetric g) rfl
    hA.nullMeasurableSet hinj
    (fun ξ hξ ↦ ((hσ ξ (hKt (hAK hξ))).contMDiffAt
      (ho.mem_nhds (hKt (hAK hξ)))).mdifferentiableAt (by simp))
    (C := |C|) fun ξ hξ v ↦ hCb ξ (hAK hξ) v
  simpa using! this

/-- **Areas in a chart along converging metrics.** The constant serves for all metrics of a converging
sequence. -/
theorem exists_vol_chart_le_of_tendsto {ηs : ℕ → Metric S} {η₀ : Metric S}
    (hlim : Tendsto ηs atTop (𝓝 η₀)) (y₀ : S) {K : Set E²} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) y₀).target) :
    ∃ C, 0 ≤ C ∧ ∀ n, ∀ A ⊆ K, MeasurableSet A → IsLocallyClosed ((extChartAt (𝓡 2) y₀).symm '' A) →
      vol (ηs n) (WithMetric.ofWithMetric ⁻¹' ((extChartAt (𝓡 2) y₀).symm '' A)) ≤
        ENNReal.ofReal C * volume A := by
  borelize S
  obtain ⟨C, hC0, hC⟩ := exists_vol_chart_le (ηs 0) y₀ hK hKt
  obtain ⟨L, hL0, hL⟩ := (isBackground_of_tendsto' (ηs := ηs) hlim
    (fun k : ℕ ↦ k) (fun _ ↦ 1) (by simp)).exists_inner_le
  refine ⟨L * C, by positivity, fun n A hAK hA hAm ↦ ?_⟩
  have hsL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  have hAm' : MeasurableSet ((extChartAt (𝓡 2) y₀).symm '' A) := by
    obtain ⟨U, Z, hU, hZ, e⟩ := hAm
    rw [e]
    exact hU.measurableSet.inter hZ.measurableSet
  have hvol := (ηs 0).riemannianVolume_preimage_ofWithMetric_le_pow_mul_of_inner_le (ηs n)
    hAm' (Real.sqrt_nonneg L) (fun x _ v ↦ by rw [hsL]; exact hL n 0 x v)
  simp only [finrank_euclideanSpace_fin] at hvol
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg L), hsL] at hvol
  refine hvol.trans ((mul_le_mul_right (hC A hAK hA) _).trans_eq ?_)
  rw [ENNReal.ofReal_mul hL0.le, mul_assoc]

/-- A covector that vanishes in a chart vanishes: if the partial differential of the perimeter at
`z₀` in the vertex `i` is not zero, then some coordinate derivative of the perimeter in the chart at
`z₀ i` is not zero. -/
theorem exists_fderiv_perim_ne_zero (g : Metric S) {z₀ : Fin 3 → S} {i : Fin 3}
    (hd : 0 < ‖perimDiff g z₀ i‖) {f : E² → ℝ}
    (hf : DifferentiableAt ℝ f (extChartAt (𝓡 2) (z₀ i) (z₀ i)))
    (hfe : ∀ᶠ y in 𝓝 (z₀ i), perim g (update z₀ i y) = f (extChartAt (𝓡 2) (z₀ i) y)) :
    ∃ i₀ : Fin 2, fderiv ℝ f (extChartAt (𝓡 2) (z₀ i) (z₀ i)) (EuclideanSpace.single i₀ 1) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 : fderiv ℝ f (extChartAt (𝓡 2) (z₀ i) (z₀ i)) = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have : v = ∑ k, v k • EuclideanSpace.single k (1 : ℝ) := by
      ext j; simp [Fin.sum_univ_two]; fin_cases j <;> simp
    rw [this, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [map_smul, hcon, smul_zero]
  have hφ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E²)
      (fun y : WithMetric g ↦ extChartAt (𝓡 2) (z₀ i) y.ofWithMetric) (pt g (z₀ i)) :=
    (ContMDiffAt.comp (pt g (z₀ i)) (g := extChartAt (𝓡 2) (z₀ i)) (n := ∞)
      (contMDiffAt_extChartAt) (WithMetric.contMDiff_ofWithMetric (g := g)).contMDiffAt).mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ)
      (f ∘ fun y : WithMetric g ↦ extChartAt (𝓡 2) (z₀ i) y.ofWithMetric) (pt g (z₀ i))
      ((fderiv ℝ f (extChartAt (𝓡 2) (z₀ i) (z₀ i))).comp
        (mfderiv (𝓡 2) 𝓘(ℝ, E²)
          (fun y : WithMetric g ↦ extChartAt (𝓡 2) (z₀ i) y.ofWithMetric) (pt g (z₀ i)))) :=
    HasMFDerivAt.comp (pt g (z₀ i)) (hf.hasFDerivAt.hasMFDerivAt) hφ.hasMFDerivAt
  have h2 : (fun y : WithMetric g ↦ perim g (update z₀ i y.ofWithMetric)) =ᶠ[𝓝 (pt g (z₀ i))]
      (f ∘ fun y : WithMetric g ↦ extChartAt (𝓡 2) (z₀ i) y.ofWithMetric) :=
    (WithMetric.continuous_ofWithMetric (g := g)).continuousAt.eventually hfe
  have h3 : perimDiff g z₀ i = 0 := by
    refine (h1.congr_of_eventuallyEq h2).mfderiv.trans ?_
    rw [h0]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  rw [h3] at hd
  exact lt_irrefl _ (hd.trans_eq
    (norm_zero (E := TangentSpace (𝓡 2) (pt g (z₀ i)) →L[ℝ] ℝ)))

/-- **The area of a thin shell of the perimeter, locally.** Let `r (c k) → r 0` along a smooth curve
of metrics, let `z₀` be a short nondegenerate triangle of `r 0` with nonzero partial differential of the
perimeter in the vertex `i`, and let `x k → z₀`. Near `z₀ i` the set of the points `y` such that the
perimeter of `x k` with the vertex `i` replaced by `y` lies in an interval of length `w` has area at
most `C w`. -/
theorem exists_vol_perim_shell_local (hr : IsSmoothMetricFamilyOn r univ) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hrc : Tendsto (fun j ↦ r (c j)) atTop (𝓝 (r 0)))
    {z₀ : Fin 3 → S} (hz₀ : IsShortNondeg (r 0) z₀) {i : Fin 3}
    (hd : 0 < ‖perimDiff (r 0) z₀ i‖) {x : ℕ → Fin 3 → S} (hx : Tendsto x atTop (𝓝 z₀)) :
    ∃ V ∈ 𝓝 (z₀ i), ∃ C, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ a w, 0 ≤ w →
      vol (r (c k)) (WithMetric.ofWithMetric ⁻¹'
        {y | y ∈ V ∧ perim (r (c k)) (update (x k) i y) ∈ Icc a (a + w)}) ≤
        ENNReal.ofReal (C * w) := by
  obtain ⟨F, hF, hF0, hFe⟩ := exists_contMDiffAt_perim hr hc hrc hz₀
  set φ : ∀ j : Fin 3, PartialEquiv S E² := fun j ↦ extChartAt (𝓡 2) (z₀ j) with hφ
  set P : (Fin 3 → E²) → Fin 3 → S := fun χ j ↦ (φ j).symm (χ j) with hP
  set χ₀ : Fin 3 → E² := fun j ↦ φ j (z₀ j) with hχ₀
  have hPχ : P χ₀ = z₀ := funext fun j ↦ extChartAt_to_inv (I := 𝓡 2) (z₀ j)
  have hPs : ContMDiffAt 𝓘(ℝ, Fin 3 → E²) (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓡 2) ∞ P χ₀ := by
    refine contMDiffAt_pi_iff.2 fun j ↦ ?_
    have h1 : ContMDiffAt 𝓘(ℝ, E²) (𝓡 2) ∞ (φ j).symm (χ₀ j) :=
      (contMDiffOn_extChartAt_symm (z₀ j) _ (mem_extChartAt_target (z₀ j))).contMDiffAt
        ((isOpen_extChartAt_target (z₀ j)).mem_nhds (mem_extChartAt_target (z₀ j)))
    exact h1.comp χ₀ ((contDiff_apply (n := ∞) ℝ (fun _ : Fin 3 ↦ E²) j).contMDiff.contMDiffAt)
  set G : ℝ × (Fin 3 → E²) → ℝ := fun q ↦ F (q.1, P q.2) with hG
  have hGs : ContDiffAt ℝ ∞ G (0, χ₀) := by
    have h1 : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → E²)) 𝓘(ℝ) ∞ G (0, χ₀) := by
      refine ContMDiffAt.comp (0, χ₀) (g := F)
        (f := fun q : ℝ × (Fin 3 → E²) ↦ (q.1, P q.2)) ?_
        (contMDiffAt_fst.prodMk (ContMDiffAt.comp (0, χ₀) (g := P) hPs contMDiffAt_snd))
      simp only [hPχ]
      exact hF
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    exact h1.contDiffAt
  have hPu : ∀ (χ : Fin 3 → E²) (ξ : E²), P (update χ i ξ) = update (P χ) i ((φ i).symm ξ) := by
    intro χ ξ
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [hP]
    · simp [hP, hj]
  -- the derivative in the vertex `i`
  have hder : ∀ (s : ℝ) (χ : Fin 3 → E²) (ξ : E²), DifferentiableAt ℝ G (s, update χ i ξ) →
      DifferentiableAt ℝ (fun ξ ↦ G (s, update χ i ξ)) ξ ∧ ∀ v, fderiv ℝ
        (fun ξ ↦ G (s, update χ i ξ)) ξ v = fderiv ℝ G (s, update χ i ξ) (0, Pi.single i v) := by
    intro s χ ξ h
    have h1 : HasFDerivAt (fun ξ : E² ↦ (s, update χ i ξ))
        ((0 : E² →L[ℝ] ℝ).prod (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ E²) i)) ξ := by
      refine (hasFDerivAt_const s ξ).prodMk ?_
      refine hasFDerivAt_pi'.2 fun j ↦ ?_
      rcases eq_or_ne j i with rfl | hj
      · simp only [update_self]
        exact (hasFDerivAt_id ξ).congr_fderiv (by ext; simp)
      · simp only [update_of_ne hj]
        exact (hasFDerivAt_const (χ j) ξ).congr_fderiv (by ext; simp [hj])
    have h2 := HasFDerivAt.comp ξ h.hasFDerivAt h1
    exact ⟨h2.differentiableAt, fun v ↦ by
      rw [show (fun ξ ↦ G (s, update χ i ξ)) = G ∘ fun ξ : E² ↦ (s, update χ i ξ) from rfl,
        h2.fderiv]; rfl⟩
  have hGd : ∀ᶠ q in 𝓝 ((0 : ℝ), χ₀), DifferentiableAt ℝ G q := by
    have h1 := (hGs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    exact h1.mono fun q hq ↦ hq.differentiableAt (by simp)
  have hup : update χ₀ i (χ₀ i) = χ₀ := update_eq_self i χ₀
  obtain ⟨i₀, hi₀⟩ := exists_fderiv_perim_ne_zero (r 0) hd (f := fun ξ ↦ G (0, update χ₀ i ξ))
    (hder 0 χ₀ (χ₀ i) (by rw [hup]; exact hGd.self_of_nhds)).1 (by
      have h1 : Tendsto (fun y ↦ update z₀ i y) (𝓝 (z₀ i)) (𝓝 z₀) := by
        have := (continuous_const.update i continuous_id : Continuous fun y : S ↦ update z₀ i y).tendsto
          (z₀ i)
        simpa only [id_eq, update_eq_self] using this
      filter_upwards [h1.eventually hF0, extChartAt_source_mem_nhds (I := 𝓡 2) (z₀ i)] with y hy hys
      rw [hy]
      simp only [hG]
      rw [hPu, hPχ]
      congr 3
      exact ((φ i).left_inv hys).symm)
  set D : ℝ × (Fin 3 → E²) → ℝ := fun q ↦
    fderiv ℝ G q (0, Pi.single i (EuclideanSpace.single i₀ 1)) with hD
  have hD0 : D (0, χ₀) ≠ 0 := by
    have := hi₀
    rw [(hder 0 χ₀ (φ i (z₀ i)) (by
      change DifferentiableAt ℝ G (0, update χ₀ i (χ₀ i)); rw [hup]; exact hGd.self_of_nhds)).2] at this
    change fderiv ℝ G (0, update χ₀ i (χ₀ i)) _ ≠ 0 at this
    rwa [hup] at this
  have hDc : ContinuousAt D (0, χ₀) :=
    ((hGs.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
  set δ := |D (0, χ₀)| / 2 with hδ
  have hδ0 : 0 < δ := by have := abs_pos.2 hD0; positivity
  have hDe : ∀ᶠ q in 𝓝 ((0 : ℝ), χ₀), δ ≤ |D q| :=
    (hDc.abs.eventually (lt_mem_nhds (by have := abs_pos.2 hD0; rw [hδ]; linarith :
      δ < |D (0, χ₀)|))).mono fun q hq ↦ hq.le
  -- the chart coordinates of `x k`
  set χs : ℕ → Fin 3 → E² := fun k j ↦ φ j (x k j) with hχs
  have hχl : Tendsto χs atTop (𝓝 χ₀) := tendsto_pi_nhds.2 fun j ↦
    (continuousAt_extChartAt (I := 𝓡 2) (z₀ j)).tendsto.comp ((tendsto_pi_nhds.1 hx) j)
  have hm0 : Tendsto (fun p : ℕ × E² ↦ update (χs p.1) i p.2) (atTop ×ˢ 𝓝 (χ₀ i)) (𝓝 χ₀) := by
    have h1 : Tendsto (fun p : (Fin 3 → E²) × E² ↦ update p.1 i p.2) (𝓝 (χ₀, χ₀ i))
        (𝓝 (update χ₀ i (χ₀ i))) := (continuous_fst.update i continuous_snd).tendsto (χ₀, χ₀ i)
    rw [hup, nhds_prod_eq] at h1
    exact h1.comp (hχl.prodMap tendsto_id)
  have hm1 : Tendsto (fun p : ℕ × E² ↦ (c p.1, update (χs p.1) i p.2)) (atTop ×ˢ 𝓝 (χ₀ i))
      (𝓝 (0, χ₀)) := (hc.comp tendsto_fst).prodMk_nhds hm0
  have hm2 : Tendsto (fun p : ℕ × E² ↦ (p.1, P (update (χs p.1) i p.2))) (atTop ×ˢ 𝓝 (χ₀ i))
      (atTop ×ˢ 𝓝 z₀) := by
    refine tendsto_fst.prodMk ?_
    have := hPs.continuousAt.tendsto.comp hm0
    rwa [hPχ] at this
  have hev := (hm1.eventually hGd).and ((hm1.eventually hDe).and (hm2.eventually hFe))
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
  obtain ⟨ρ', hρ', hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hpb (extChartAt_target_mem_nhds (I := 𝓡 2) (z₀ i)))
  obtain ⟨C, hC0, hC⟩ := exists_vol_chart_le_of_tendsto hrc (z₀ i)
    (isCompact_closedBall (χ₀ i) ρ') (fun ξ hξ ↦ (hball hξ).2)
  set ρ := ρ' / 2
  have hρ : 0 < ρ := by positivity
  set Q : Set E² := {ξ | ∀ l, |ξ l - χ₀ i l| < ρ} with hQ
  have hQo : IsOpen Q := by
    have : Q = ⋂ l, {ξ | |ξ l - χ₀ i l| < ρ} := by ext; simp [hQ]
    rw [this]
    exact isOpen_iInter_of_finite fun l ↦ isOpen_lt (by fun_prop) continuous_const
  have hQb : Q ⊆ Metric.closedBall (χ₀ i) ρ' := by
    intro ξ hξ
    rw [mem_closedBall_iff_norm]
    have h1 := EuclideanSpace.norm_sq_eq (ξ - χ₀ i)
    rw [Fin.sum_univ_two] at h1
    have h2 : ∀ l, ‖(ξ - χ₀ i) l‖ ^ 2 ≤ ρ ^ 2 := fun l ↦
      pow_le_pow_left₀ (norm_nonneg _) (hξ l).le 2
    refine (abs_le_of_sq_le_sq' (?_ : _ ^ 2 ≤ ρ' ^ 2) hρ'.le).2
    have : ρ' = 2 * ρ := by simp only [ρ]; ring
    rw [this]
    nlinarith [h2 0, h2 1, sq_nonneg ρ]
  refine ⟨(φ i).source ∩ φ i ⁻¹' Q, inter_mem (extChartAt_source_mem_nhds (I := 𝓡 2) (z₀ i))
    ((continuousAt_extChartAt (I := 𝓡 2) (z₀ i)).preimage_mem_nhds
      (hQo.mem_nhds fun l ↦ by
        change |χ₀ i l - χ₀ i l| < ρ
        rwa [sub_self, abs_zero])), C * (2 * ρ * δ⁻¹), by positivity, ?_⟩
  have hsrc : ∀ᶠ k in atTop, ∀ j, x k j ∈ (φ j).source := eventually_all.2 fun j ↦
    ((tendsto_pi_nhds.1 hx) j).eventually (extChartAt_source_mem_nhds (I := 𝓡 2) (z₀ j))
  filter_upwards [hpa, hsrc] with k hk hks a w hw
  have hPk : ∀ ξ, P (update (χs k) i ξ) = update (x k) i ((φ i).symm ξ) := fun ξ ↦ by
    rw [hPu]
    congr 1
    exact funext fun j ↦ (φ j).left_inv (hks j)
  have hgood : ∀ ξ ∈ Q, DifferentiableAt ℝ (fun ξ ↦ G (c k, update (χs k) i ξ)) ξ ∧
      δ ≤ |fderiv ℝ (fun ξ ↦ G (c k, update (χs k) i ξ)) ξ (EuclideanSpace.single i₀ 1)| ∧
      perim (r (c k)) (update (x k) i ((φ i).symm ξ)) = G (c k, update (χs k) i ξ) := by
    intro ξ hξ
    obtain ⟨h1, h2, h3⟩ := hab hk (hball (hQb hξ)).1
    obtain ⟨h4, h5⟩ := hder _ _ _ h1
    exact ⟨h4, by rw [h5]; exact h2, by rw [← hPk]; exact h3⟩
  set g : E² → ℝ := fun ξ ↦ G (c k, update (χs k) i ξ)
  set A : Set E² := {ξ | (∀ l, |ξ l - χ₀ i l| < ρ) ∧ g ξ ∈ Icc a (a + w)} with hA
  have hAQ : A ⊆ Q := fun ξ hξ ↦ hξ.1
  have hAm : MeasurableSet A := by
    have hcont : ContinuousOn g Q := fun ξ hξ ↦ (hgood ξ hξ).1.continuousAt.continuousWithinAt
    obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hcont _ (isClosed_Icc (a := a) (b := a + w))
    have : A = u ∩ Q := by rw [← hu']; ext ξ; exact and_comm
    rw [this]
    exact hu.measurableSet.inter hQo.measurableSet
  have hset : {y | y ∈ (φ i).source ∩ φ i ⁻¹' Q ∧
      perim (r (c k)) (update (x k) i y) ∈ Icc a (a + w)} = (φ i).symm '' A := by
    ext y
    constructor
    · rintro ⟨⟨hy, hyQ⟩, hyp⟩
      refine ⟨φ i y, ⟨hyQ, ?_⟩, (φ i).left_inv hy⟩
      rw [← (φ i).left_inv hy, (hgood _ hyQ).2.2] at hyp
      exact hyp
    · rintro ⟨ξ, hξ, rfl⟩
      have ht : ξ ∈ (φ i).target := (hball (hQb hξ.1)).2
      refine ⟨⟨(φ i).map_target ht, ?_⟩, ?_⟩
      · rw [mem_preimage, (φ i).right_inv ht]; exact hξ.1
      · rw [(hgood ξ hξ.1).2.2]; exact hξ.2
  have hlc : IsLocallyClosed ((φ i).symm '' A) := by
    rw [← hset]
    refine IsLocallyClosed.inter
      (IsOpen.isLocallyClosed ((continuousOn_extChartAt (I := 𝓡 2) (z₀ i)).isOpen_inter_preimage
        (isOpen_extChartAt_source (z₀ i)) hQo))
      (IsClosed.isLocallyClosed (s := {y | perim (r (c k)) (update (x k) i y) ∈ Icc a (a + w)}) ?_)
    exact isClosed_Icc.preimage ((continuous_perim _).comp
      (continuous_const.update i continuous_id))
  rw [hset]
  refine (hC k A (hAQ.trans hQb) hAm hlc).trans ?_
  refine (mul_le_mul_right (volume_shell_le hρ hδ0 i₀
    (fun ξ hξ ↦ ⟨(hgood ξ hξ).1, (hgood ξ hξ).2.1⟩) a hw) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hC0]
  congr 1
  rw [div_eq_mul_inv]; ring

/-- **The area of a thin shell of the perimeter.** Let `ηs n → η₀` in `C^∞`, and let `K` be a compact set
of short nondegenerate triangles of `η₀` on which the partial differentials of the perimeter have norm
at least `c₀ > 0`. For all large `n`, every triangle `x`, and every vertex `i`, the set of the points `y`
such that `x` with the vertex `i` replaced by `y` lies in `K` and has perimeter in an interval of
length `w` has area at most `C w`. -/
theorem exists_vol_perim_shell_le {ηs : ℕ → Metric S} {η₀ : Metric S}
    (hlim : Tendsto ηs atTop (𝓝 η₀)) {K : Set (Fin 3 → S)} (hK : IsCompact K) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hnd : IsNondegCompact η₀ K c₀) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (x : Fin 3 → S) (i : Fin 3) (a w : ℝ), 0 ≤ w →
      vol (ηs n) (WithMetric.ofWithMetric ⁻¹'
        {y | update x i y ∈ K ∧ perim (ηs n) (update x i y) ∈ Icc a (a + w)}) ≤
        ENNReal.ofReal (C * w) := by
  by_contra! hcon
  have : TopologicalSpace.MetrizableSpace S := Manifold.metrizableSpace (𝓡 2) S
  obtain ⟨u, hu, hbad⟩ := extraction_forall_of_frequently fun m : ℕ ↦ hcon m (Nat.cast_nonneg m)
  choose x i a w hw hbad using hbad
  obtain ⟨φ, hφ, c, hc, r, hr, h0, h1⟩ :=
    exists_isSmoothMetricFamilyOn_of_tendsto (hlim.comp hu.tendsto_atTop)
  obtain ⟨⟨x₀, i₀⟩, -, ψ, hψ, hlimx⟩ := (isCompact_univ (X := (Fin 3 → S) × Fin 3)).tendsto_subseq
    (x := fun k ↦ (x (φ k), i (φ k))) fun _ ↦ mem_univ _
  have hxl : Tendsto (fun k ↦ x (φ (ψ k))) atTop (𝓝 x₀) := (continuous_fst.tendsto _).comp hlimx
  have hil : ∀ᶠ k in atTop, i (φ (ψ k)) = i₀ := by
    have h2 : Tendsto (fun k ↦ i (φ (ψ k))) atTop (𝓝 i₀) := (continuous_snd.tendsto _).comp hlimx
    rwa [nhds_discrete, tendsto_pure] at h2
  have hck : Tendsto (fun k ↦ c (ψ k)) atTop (𝓝 0) := hc.comp hψ.tendsto_atTop
  have hrη : ∀ k, r (c (ψ k)) = ηs (u (φ (ψ k))) := fun k ↦ h1 (ψ k)
  have hrc : Tendsto (fun k ↦ r (c (ψ k))) atTop (𝓝 (r 0)) := by
    rw [h0]
    refine Tendsto.congr (fun k ↦ (hrη k).symm) ?_
    exact hlim.comp (hu.tendsto_atTop.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
  have hloc : ∀ y₀ : S, ∃ V ∈ 𝓝 y₀, ∃ C, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ a w, 0 ≤ w →
      vol (r (c (ψ k))) (WithMetric.ofWithMetric ⁻¹' {y | y ∈ V ∧ update (x (φ (ψ k))) i₀ y ∈ K ∧
        perim (r (c (ψ k))) (update (x (φ (ψ k))) i₀ y) ∈ Icc a (a + w)}) ≤
        ENNReal.ofReal (C * w) := by
    intro y₀
    by_cases hz : update x₀ i₀ y₀ ∈ K
    · have hx' : Tendsto (fun k ↦ update (x (φ (ψ k))) i₀ y₀) atTop (𝓝 (update x₀ i₀ y₀)) :=
        hxl.update i₀ tendsto_const_nhds
      obtain ⟨hs, hd⟩ := hnd _ hz
      rw [← h0] at hs hd
      obtain ⟨V, hV, C, hC0, hC⟩ := exists_vol_perim_shell_local hr hck hrc hs
        (hc₀.trans_le (hd i₀)) hx'
      rw [update_self] at hV
      refine ⟨V, hV, C, hC0, hC.mono fun k hk a w hw ↦ le_trans (measure_mono ?_) (hk a w hw)⟩
      refine preimage_mono fun y hy ↦ ⟨hy.1, ?_⟩
      rw [update_idem]
      exact hy.2.2
    · have h2 : Tendsto (fun p : ℕ × S ↦ update (x (φ (ψ p.1))) i₀ p.2) (atTop ×ˢ 𝓝 y₀)
          (𝓝 (update x₀ i₀ y₀)) := (hxl.comp tendsto_fst).update i₀ tendsto_snd
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
        (h2.eventually (hK.isClosed.isOpen_compl.mem_nhds hz))
      refine ⟨{y | pb y}, hpb, 0, le_rfl, hpa.mono fun k hk a w hw ↦ ?_⟩
      refine (measure_mono_null ?_ measure_empty).trans_le bot_le
      exact fun y hy ↦ hab hk hy.1 hy.2.1
  choose V hV C hC0 hC using hloc
  obtain ⟨t, ht⟩ := (isCompact_univ (X := S)).elim_nhds_subcover V fun y _ ↦ hV y
  obtain ⟨m, hm⟩ := exists_nat_ge (∑ y ∈ t, C y)
  have hbig : ∀ᶠ k in atTop, m ≤ φ (ψ k) :=
    (hφ.tendsto_atTop.comp hψ.tendsto_atTop).eventually_ge_atTop m
  obtain ⟨k, hk1, hk2, hk3⟩ :=
    (hbig.and (hil.and ((Finset.eventually_all t).2 fun y _ ↦ hC y))).exists
  refine absurd (hbad (φ (ψ k))) (not_lt.2 ?_)
  rw [hk2, ← hrη k]
  have hw' := hw (φ (ψ k))
  set w' := w (φ (ψ k))
  set a' := a (φ (ψ k))
  calc _ ≤ vol (r (c (ψ k))) (⋃ y₀ ∈ t, WithMetric.ofWithMetric ⁻¹' {y | y ∈ V y₀ ∧
          update (x (φ (ψ k))) i₀ y ∈ K ∧
          perim (r (c (ψ k))) (update (x (φ (ψ k))) i₀ y) ∈ Icc a' (a' + w')}) := by
        refine measure_mono fun y hy ↦ ?_
        obtain ⟨y₀, hy₀, hy₁⟩ := mem_iUnion₂.1 (ht.2 (mem_univ y.ofWithMetric))
        exact mem_iUnion₂.2 ⟨y₀, hy₀, hy₁, hy⟩
    _ ≤ ∑ y₀ ∈ t, ENNReal.ofReal (C y₀ * w') :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y₀ hy₀ ↦ hk3 y₀ hy₀ a' w' hw')
    _ = ENNReal.ofReal ((∑ y₀ ∈ t, C y₀) * w') := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (hC0 y) hw']
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (hm.trans (by exact_mod_cast hk1)) hw')

end HearSurface
