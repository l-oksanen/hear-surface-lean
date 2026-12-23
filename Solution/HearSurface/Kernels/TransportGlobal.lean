module

public import Solution.HearSurface.Kernels.TransportBounds
public import Solution.HearSurface.Kernels.JetBound
public import Solution.HearSurface.Kernels.DensityLimit

/-!
# Uniform bounds of the transport coefficients on the surface

A family of metrics with the bounds (16) has a finite atlas of uniform charts with one radius `r₀`
(`HasBounds16.exists_logAtlas`). Two points at distance less than `r₀` lie in one of these charts
(`LogChart.mem_logDom_of_gdist_lt`). Therefore the bounds of a uniform chart give:

* `HasBounds16.exists_jetBound_transportX`: the bounds of the derivatives of `U_j` and of `d²` in an
  arbitrary pair of charts;
* `HasBounds16.exists_transportX_le`: the bounds of the values of `U_j`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X] {ι : Type} {β : ι → Metric X}

/-- **Two near points lie in one uniform chart.** -/
theorem LogChart.mem_logDom_of_gdist_lt {p : X} {K₁ U : Set E2} {ρ r₀ : ℝ}
    (L : LogChart β p K₁ U ρ r₀) {i : ι} {x y : X} (hy : y ∈ (extChartAt (𝓡 2) p).source)
    (hyU : extChartAt (𝓡 2) p y ∈ U) (h : gdist (β i) x y < r₀) :
    x ∈ (extChartAt (𝓡 2) p).source ∧
      (extChartAt (𝓡 2) p y, extChartAt (𝓡 2) p x) ∈ logDom (β i) p U r₀ := by
  set e := extChartAt (𝓡 2) p
  set w := e y
  have hwt : w ∈ e.target := L.target hyU
  have hyw : ptC (β i) p w = toW (β i) y := by rw [ptC_eq]; exact congrArg _ (e.left_inv hy)
  have hinj := h.trans_le (L.le_injRad i)
  have key : ∀ P : WithMetric (β i), P = toW (β i) y →
      ∃ V : TangentSpace (𝓡 2) P, ‖V‖ < r₀ ∧
        riemannianExp (𝓡 2) (WithMetric (β i)) P V = toW (β i) x := by
    rintro P rfl
    exact ⟨_, (norm_normalLog_eq (β i) hinj).trans_lt h, riemannianExp_normalLog (β i) hinj⟩
  obtain ⟨V, hV, hexp⟩ := key _ hyw
  set v := tangentCoord (β i) p (ptC (β i) p w) V
  have hvV : vecC (β i) p (w, v) = V := vecC_tangentCoord hwt V
  have hv : v ∈ Metric.ball (0 : E2) ρ := by
    refine mem_ball_zero_iff.2 (L.small i w hyU v ?_)
    rw [← norm_vecC_sq hwt, hvV]
    exact pow_lt_pow_left₀ hV (norm_nonneg _) two_ne_zero
  have hx := riemannianExp_vecC (L.inDom (i := i) hyU hv)
  rw [hvV, hexp, ptC_eq] at hx
  have hx' : x = e.symm (expC (β i) p (w, v)) := congrArg WithMetric.ofWithMetric hx
  have hK := L.subset_target (L.expC_mem hyU hv (i := i))
  have hxs : x ∈ e.source := hx' ▸ e.map_target hK
  refine ⟨hxs, hyU, e.map_source hxs, ?_⟩
  show gdist (β i) (e.symm (e y)) (e.symm (e x)) < r₀
  rw [e.left_inv hy, e.left_inv hxs, gdist_comm]
  exact h

/-- **A finite atlas of uniform charts** with one radius. -/
theorem HasBounds16.exists_logAtlas {σ : ℝ} {n : ℕ∞} {h : ι → ℝ} (hb : HasBounds16 σ n β h)
    (hn : ((4 : ℕ) : ℕ∞) ≤ n) :
    ∃ r₀ > 0, (∀ i, r₀ ≤ injRad (β i)) ∧ ∃ (t : Finset X) (K₁ U : X → Set E2) (ρ : X → ℝ),
      (∀ p ∈ t, LogChart β p (K₁ p) (U p) (ρ p) r₀) ∧
      ∀ y : X, ∃ p ∈ t, y ∈ (extChartAt (𝓡 2) p).source ∧ extChartAt (𝓡 2) p y ∈ U p := by
  have hloc := fun p : X ↦ hb.exists_logChart hn p (K := {extChartAt (𝓡 2) p p})
    isCompact_singleton (by simp)
  choose K₁ U hKU ρ hρ R hR hL using hloc
  have hUo : ∀ p, IsOpen (U p) := fun p ↦ (hL p (R p) (hR p) le_rfl).isOpen
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p ↦ (extChartAt (𝓡 2) p).source ∩ extChartAt (𝓡 2) p ⁻¹' U p)
    (fun p ↦ (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) (hUo p))
    fun p _ ↦ mem_iUnion.2 ⟨p, mem_extChartAt_source p, hKU p rfl⟩
  obtain ⟨r₁, hr₁, hinj⟩ := hb.exists_le_injRad hn
  obtain ⟨r₂, hr₂, hle⟩ : ∃ r₂ > 0, ∀ p ∈ t, r₂ ≤ R p := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨t.inf' hne R, (Finset.lt_inf'_iff hne).2 fun p _ ↦ hR p,
        fun p hp ↦ Finset.inf'_le _ hp⟩
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun i ↦ (min_le_left _ _).trans (hinj i), t, K₁, U, ρ,
    fun p hp ↦ hL p _ (lt_min hr₁ hr₂) ((min_le_right _ _).trans (hle p hp)), fun y ↦ ?_⟩
  obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact ⟨p, hp, hy⟩

theorem uC_extChartAt (g : Metric X) {p x y : X} (hx : x ∈ (extChartAt (𝓡 2) p).source)
    (hy : y ∈ (extChartAt (𝓡 2) p).source) (j : ℕ) :
    uC g p j (extChartAt (𝓡 2) p y, extChartAt (𝓡 2) p x) = transportX g j x y := by
  unfold uC transportX
  simp only [ptC_eq, (extChartAt (𝓡 2) p).left_inv hx, (extChartAt (𝓡 2) p).left_inv hy]

theorem rpow_weight {h σ : ℝ} (hh : 0 < h) (j k : ℕ) :
    (h ^ (-σ)) ^ (k + 2 * j) = h ^ (-(2 * σ * j)) * (h ^ (-σ)) ^ k := by
  rw [pow_add, mul_comm, ← Real.rpow_mul_natCast hh.le (-σ) (2 * j)]
  congr 2
  push_cast; ring

/-- **Uniform bounds of the values of the transport coefficients.** -/
theorem HasBounds16.exists_transportX_le {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ∞} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) (J : ℕ) (hn : ((2 * J + 4 : ℕ) : ℕ∞) ≤ n) :
    ∃ r₀ > 0, (∀ i, r₀ ≤ injRad (β i)) ∧ ∃ C : ℝ, ∀ i, ∀ j ≤ J, ∀ x y : X,
      gdist (β i) x y < r₀ → |transportX (β i) j x y| ≤ C * h i ^ (-(2 * σ * j)) := by
  have hn4 : ((4 : ℕ) : ℕ∞) ≤ n := le_trans (by exact_mod_cast (by omega)) hn
  obtain ⟨r₀, hr₀, hinj, t, K₁, U, ρ, hL, hcov⟩ := hb.exists_logAtlas hn4
  have hC : ∀ j ≤ J, ∀ p ∈ t, ∃ C, ∀ i, ∀ q ∈ logDom (β i) p (U p) r₀,
      |uC (β i) p j q| ≤ C * h i ^ (-(2 * σ * j)) := fun j hj p hp ↦ by
    have hF := hb.chartFamily hσ (N := 0 + 2 * j + 2)
      (le_trans (by exact_mod_cast (by omega)) hn) p (hL p hp).isCompact (hL p hp).subset_target
    refine (((hL p hp).wBd_uC j hF).2 0 le_rfl).imp fun C hC i q hq ↦ ?_
    have := hC i q hq
    rwa [norm_iteratedFDeriv_zero, rpow_weight (hb.1 i).1, pow_zero, mul_one] at this
  choose! C hC using hC
  refine ⟨r₀, hr₀, hinj, ∑ j ∈ Finset.range (J + 1), ∑ p ∈ t, |C j p|, fun i j hj x y hxy ↦ ?_⟩
  obtain ⟨p, hp, hy, hyU⟩ := hcov y
  obtain ⟨hx, hq⟩ := (hL p hp).mem_logDom_of_gdist_lt hy hyU hxy
  have h1 := hC j hj p hp i _ hq
  rw [uC_extChartAt _ hx hy] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hb.1 i).1.le _))
  calc C j p ≤ |C j p| := le_abs_self _
    _ ≤ ∑ p ∈ t, |C j p| := Finset.single_le_sum (f := fun p ↦ |C j p|)
        (fun _ _ ↦ abs_nonneg _) hp
    _ ≤ _ := Finset.single_le_sum (f := fun j ↦ ∑ p ∈ t, |C j p|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 (by omega))

/-- **Uniform bounds in a pair of charts**, for pairs of points in one uniform chart. -/
theorem LogChart.exists_jetBound {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ∞} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) {J a : ℕ} (hn : ((a + 2 * J + 4 : ℕ) : ℕ∞) ≤ n) {p : X}
    {K₁ U : Set E2} {ρ r₀ : ℝ} (L : LogChart β p K₁ U ρ r₀) (x₀ y₀ : X) {K : Set (E2 × E2)}
    (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target) :
    ∃ C : ℝ, ∀ i, ∀ q ∈ K, inCharts₂ x₀ y₀ (gdist (β i)) q < r₀ →
      (extChartAt (𝓡 2) y₀).symm q.2 ∈ (extChartAt (𝓡 2) p).source →
      extChartAt (𝓡 2) p ((extChartAt (𝓡 2) y₀).symm q.2) ∈ U →
      (∀ j ≤ J, JetBound a (inCharts₂ x₀ y₀ (transportX (β i) j)) q
        (C * h i ^ (-(2 * σ * j))) (h i ^ (-σ))) ∧
      JetBound a (inCharts₂ x₀ y₀ fun x y ↦ gdist (β i) x y ^ 2) q C (h i ^ (-σ)) := by
  set ex := extChartAt (𝓡 2) x₀
  set ey := extChartAt (𝓡 2) y₀
  set e := extChartAt (𝓡 2) p
  have hF : ∀ N, N ≤ a + 2 * J + 2 → ChartFamily (fun i ↦ h i ^ (-σ)) N β p K₁ := fun N hN ↦
    hb.chartFamily hσ (le_trans (by exact_mod_cast (by omega)) hn) p L.isCompact L.subset_target
  have hl := (hF 0 (Nat.zero_le _)).one_le
  -- the compact set of pairs in the chart at `p`
  have hKe : IsCompact (e.symm '' K₁) :=
    L.isCompact.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono L.subset_target)
  have hKs : e.symm '' K₁ ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩; exact e.map_target (L.subset_target hz)
  have hcont : ContinuousOn (fun q : E2 × E2 ↦ (ex.symm q.1, ey.symm q.2)) K :=
    ((continuousOn_extChartAt_symm x₀).comp continuousOn_fst fun q hq ↦ (hKt hq).1).prodMk
      ((continuousOn_extChartAt_symm y₀).comp continuousOn_snd fun q hq ↦ (hKt hq).2)
  set Q : Set (E2 × E2) := K ∩ (fun q : E2 × E2 ↦ (ex.symm q.1, ey.symm q.2)) ⁻¹'
    ((e.symm '' K₁) ×ˢ (e.symm '' K₁)) with hQdef
  have hQ : IsCompact Q := hK.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hK.isClosed (hKe.prod hKe).isClosed) inter_subset_left
  -- the transition map
  set Φ : E2 × E2 → E2 × E2 := fun q ↦ (transMap y₀ p q.2, transMap x₀ p q.1)
  set O : Set (E2 × E2) := transDom x₀ p ×ˢ transDom y₀ p
  have hO : IsOpen O := (isOpen_transDom x₀ p).prod (isOpen_transDom y₀ p)
  have hΦ : ContDiffOn ℝ ∞ Φ O :=
    ((contDiffOn_transMap y₀ p).comp contDiffOn_snd fun q (hq : q ∈ O) ↦ hq.2).prodMk
      ((contDiffOn_transMap x₀ p).comp contDiffOn_fst fun q (hq : q ∈ O) ↦ hq.1)
  have hQO : Q ⊆ O := fun q hq ↦
    ⟨⟨(hKt hq.1).1, hKs hq.2.1⟩, ⟨(hKt hq.1).2, hKs hq.2.2⟩⟩
  have hΦW := (WMap.of_compact hl hO hΦ hQ hQO a).mono (D' := fun i ↦
    Q ∩ Φ ⁻¹' logDom (β i) p U r₀) le_rfl fun _ ↦ inter_subset_left
  -- the functions near a point of the domain
  have hu : ∀ j ≤ J, WBd (fun i ↦ h i ^ (-σ)) a (2 * j) (fun i ↦ Q ∩ Φ ⁻¹' logDom (β i) p U r₀)
      fun i ↦ inCharts₂ x₀ y₀ (transportX (β i) j) := fun j hj ↦ by
    refine ((L.wBd_uC j (hF (a + 2 * j + 2) (by omega))).comp hl hΦW fun i q hq ↦ hq.2).congr
      fun i q hq ↦ ?_
    filter_upwards [hO.mem_nhds (hQO hq.1)] with q' hq'
    exact (uC_extChartAt (β i) hq'.1.2 hq'.2.2 j).symm
  have hd : WBd (fun i ↦ h i ^ (-σ)) a 0 (fun i ↦ Q ∩ Φ ⁻¹' logDom (β i) p U r₀)
      fun i ↦ inCharts₂ x₀ y₀ fun x y ↦ gdist (β i) x y ^ 2 := by
    refine ((L.wBd_distC_sq (hF (a + 2) (by omega))).comp hl hΦW fun i q hq ↦ hq.2).congr
      fun i q hq ↦ ?_
    filter_upwards [hO.mem_nhds (hQO hq.1)] with q' hq'
    show gdist (β i) (ex.symm q'.1) (ey.symm q'.2) ^ 2 =
      gdist (β i) (e.symm (e (ey.symm q'.2))) (e.symm (e (ex.symm q'.1))) ^ 2
    rw [e.left_inv hq'.1.2, e.left_inv hq'.2.2, gdist_comm]
  have hC := fun j (hj : j ≤ J) ↦ (hu j hj).exists_const hl
  choose! C hC1 hC using hC
  obtain ⟨C', hC'1, hC'⟩ := hd.exists_const hl
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hs0 : 0 ≤ ∑ j ∈ Finset.range (J + 1), |C j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨|C'| + ∑ j ∈ Finset.range (J + 1), |C j|, fun i q hq hlt hys hyU ↦ ?_⟩
  obtain ⟨hxs, hdom⟩ := L.mem_logDom_of_gdist_lt hys hyU hlt
  have hqD : q ∈ Q ∩ Φ ⁻¹' logDom (β i) p U r₀ :=
    ⟨⟨hq, ⟨_, L.snd_mem hdom, e.left_inv hxs⟩, ⟨_, L.subset hyU, e.left_inv hys⟩⟩, hdom⟩
  have hl0 : 0 ≤ h i ^ (-σ) := zero_le_one.trans (hl i)
  refine ⟨fun j hj ↦ ⟨((hu j hj).1 i q hqD).of_le hle, fun k hk ↦ ?_⟩,
    ⟨(hd.1 i q hqD).of_le hle, fun k hk ↦ ?_⟩⟩
  · refine (hC j hj k hk i q hqD).trans ?_
    rw [rpow_weight (hb.1 i).1]
    refine le_trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (Real.rpow_nonneg (hb.1 i).1.le _) (pow_nonneg hl0 _))) (mul_assoc _ _ _).ge
    have h1 := Finset.single_le_sum (f := fun j ↦ |C j|) (fun j _ ↦ abs_nonneg (C j))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    have h2 := le_abs_self (C j)
    have h3 := abs_nonneg C'
    linarith
  · refine (hC' k hk i q hqD).trans ?_
    rw [add_zero]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hl0 _)
    have := le_abs_self C'
    linarith

/-- **Uniform bounds of the derivatives of the transport coefficients and of the squared
distance**, with one radius for all orders. -/
theorem HasBounds16.exists_jetBound_transportX_all {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ∞} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) (hn4 : ((4 : ℕ) : ℕ∞) ≤ n) :
    ∃ r₀ > 0, (∀ i, r₀ ≤ injRad (β i)) ∧ ∀ J a : ℕ, ((a + 2 * J + 4 : ℕ) : ℕ∞) ≤ n →
      ∀ (x₀ y₀ : X) (K : Set (E2 × E2)), IsCompact K →
      K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target →
      ∃ C : ℝ, ∀ i, ∀ q ∈ K, inCharts₂ x₀ y₀ (gdist (β i)) q < r₀ →
        (∀ j ≤ J, JetBound a (inCharts₂ x₀ y₀ (transportX (β i) j)) q
          (C * h i ^ (-(2 * σ * j))) (h i ^ (-σ))) ∧
        JetBound a (inCharts₂ x₀ y₀ fun x y ↦ gdist (β i) x y ^ 2) q C (h i ^ (-σ)) := by
  obtain ⟨r₀, hr₀, hinj, t, K₁, U, ρ, hL, hcov⟩ := hb.exists_logAtlas hn4
  refine ⟨r₀, hr₀, hinj, fun J a hn x₀ y₀ K hK hKt ↦ ?_⟩
  have hC := fun p (hp : p ∈ t) ↦ (hL p hp).exists_jetBound hσ hb hn x₀ y₀ hK hKt
  choose! C hC using hC
  refine ⟨∑ p ∈ t, |C p|, fun i q hq hlt ↦ ?_⟩
  obtain ⟨p, hp, hy, hyU⟩ := hcov ((extChartAt (𝓡 2) y₀).symm q.2)
  obtain ⟨h1, h2⟩ := hC p hp i q hq hlt hy hyU
  have hle : C p ≤ ∑ p ∈ t, |C p| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun p ↦ |C p|) (fun _ _ ↦ abs_nonneg _) hp)
  have hl0 : 0 ≤ h i ^ (-σ) := Real.rpow_nonneg (hb.1 i).1.le _
  exact ⟨fun j hj ↦ (h1 j hj).mono le_rfl
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (hb.1 i).1.le _)) hl0 le_rfl,
    h2.mono le_rfl hle hl0 le_rfl⟩

/-- **Uniform bounds of the derivatives of the transport coefficients and of the squared
distance.** -/
theorem HasBounds16.exists_jetBound_transportX {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ∞} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) (J a : ℕ) (hn : ((a + 2 * J + 4 : ℕ) : ℕ∞) ≤ n) :
    ∃ r₀ > 0, (∀ i, r₀ ≤ injRad (β i)) ∧ ∀ (x₀ y₀ : X) (K : Set (E2 × E2)), IsCompact K →
      K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target →
      ∃ C : ℝ, ∀ i, ∀ q ∈ K, inCharts₂ x₀ y₀ (gdist (β i)) q < r₀ →
        (∀ j ≤ J, JetBound a (inCharts₂ x₀ y₀ (transportX (β i) j)) q
          (C * h i ^ (-(2 * σ * j))) (h i ^ (-σ))) ∧
        JetBound a (inCharts₂ x₀ y₀ fun x y ↦ gdist (β i) x y ^ 2) q C (h i ^ (-σ)) := by
  obtain ⟨r₀, hr₀, hinj, H⟩ := hb.exists_jetBound_transportX_all hσ
    (le_trans (by exact_mod_cast (by omega)) hn)
  exact ⟨r₀, hr₀, hinj, H J a hn⟩

end HearSurface
