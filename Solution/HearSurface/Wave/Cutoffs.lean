module

public import Solution.HearSurface.Wave.Angles

/-!
# The cutoffs of Lemma 38

* `exists_symmCutoff`: symmetric cutoffs on `S^k`, equal to one near a compact symmetric set and
  supported in an open symmetric set.
* `exists_timeCutoff_pos`: a cutoff on `(0, ∞)` that equals one near a compact interval.
* `WaveAtlas.exists_cubic_margins`, `exists_quadratic_margins`: near a compact set of short
  nondegenerate triangles, or of pairs of distinct points, the conditions of item 1 of Lemma 38 hold
  with uniform margins for all metrics of a `C²` neighborhood.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### Cutoffs on `S^k` -/

/-- **Smooth cutoffs on `S^k`** between a compact set and an open set. -/
theorem exists_cutoff_pi {k : ℕ} {K O : Set (Fin k → S)} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) : ∃ f : (Fin k → S) → ℝ, ContMDiff (powModel k) 𝓘(ℝ) ∞ f ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ tsupport f ⊆ O ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 1 := by
  classical
  have hloc : ∀ x ∈ K, ∃ f : (Fin k → S) → ℝ, ContMDiff (powModel k) 𝓘(ℝ) ∞ f ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ tsupport f ⊆ O ∧ ∀ᶠ y in 𝓝 x, f y = 1 := fun x hx ↦ by
    obtain ⟨V, hV, hVO⟩ := isOpen_pi_iff'.1 hO x (hKO hx)
    choose V' hV'n hV'c hV' using fun j ↦
      exists_mem_nhds_isClosed_subset ((hV j).1.mem_nhds (hV j).2)
    choose b hb1 hb0 hb01 using fun j ↦ exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
      (𝓡 2) (s := {x j}) (t := V' j) isClosed_singleton
      (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 (hV'n j)))
    refine ⟨fun y ↦ ∏ j, b j (y j), ?_, fun y ↦ ⟨Finset.prod_nonneg fun j _ ↦ (hb01 j _).1,
      Finset.prod_le_one₀ (fun j _ ↦ (hb01 j _).1) fun j _ ↦ (hb01 j _).2⟩, ?_, ?_⟩
    · exact contMDiff_finsetProd fun j _ ↦ (b j).contMDiff.comp (contMDiff_apply (i := j))
    · refine (closure_minimal (t := Set.pi univ V') (fun y hy j _ ↦ ?_)
        (isClosed_set_pi fun j _ ↦ hV'c j)).trans ((Set.pi_mono fun j _ ↦ hV' j).trans hVO)
      by_contra h
      exact hy (Finset.prod_eq_zero (Finset.mem_univ j) (hb0 j _ h))
    · have h1 : ∀ᶠ y in 𝓝 x, ∀ j, b j (y j) = 1 := eventually_all.2 fun j ↦
        ((continuous_apply j).tendsto x).eventually (by simpa using hb1 j)
      filter_upwards [h1] with y hy
      simp [hy]
  choose! f hfs hf01 hfO hf1 using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x _ ↦ {y | ∀ᶠ z in 𝓝 y, f x z = 1})
    fun x hx ↦ (hf1 x hx).eventually_nhds
  refine ⟨fun y ↦ 1 - ∏ x ∈ t, (1 - f x y), ?_, fun y ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · exact contMDiff_const.sub (contMDiff_finsetProd fun x _ ↦
      contMDiff_const.sub (hfs x x.2))
  · have h0 : ∀ x ∈ t, 0 ≤ 1 - f x y := fun x _ ↦ by linarith [(hf01 x x.2 y).2]
    have h1 := Finset.prod_nonneg h0
    have h2 := Finset.prod_le_one₀ h0 fun x _ ↦ by linarith [(hf01 x x.2 y).1]
    constructor <;> linarith
  · refine (closure_minimal (t := ⋃ x ∈ t, tsupport (f x)) (fun y hy ↦ ?_)
      (t.finite_toSet.isClosed_biUnion fun x _ ↦ isClosed_tsupport _)).trans
        (iUnion₂_subset fun x _ ↦ hfO x x.2)
    by_contra h
    simp only [mem_iUnion, not_exists] at h
    refine hy ?_
    have : ∏ x ∈ t, (1 - f x y) = 1 := Finset.prod_eq_one fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (h x hx), sub_zero]
    simp [this]
  · obtain ⟨x', hx', h⟩ := mem_iUnion₂.1 (ht hx)
    filter_upwards [h] with y hy
    rw [Finset.prod_eq_zero hx' (by rw [hy, sub_self]), sub_zero]

/-- **Symmetric cutoffs on `S^k`.** -/
theorem exists_symmCutoff {k : ℕ} {K O : Set (Fin k → S)} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hKs : ∀ σ : Equiv.Perm (Fin k), ∀ x ∈ K, x ∘ σ ∈ K)
    (hOs : ∀ σ : Equiv.Perm (Fin k), ∀ x ∈ O, x ∘ σ ∈ O) :
    ∃ ζ : (Fin k → S) → ℝ, IsSymmCutoff ζ ∧ tsupport ζ ⊆ O ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ζ y = 1 := by
  obtain ⟨f, hf, hf01, hfO, hf1⟩ := exists_cutoff_pi hK hO hKO
  have hN : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : ∀ σ : Equiv.Perm (Fin k), Continuous fun x : Fin k → S ↦ x ∘ σ := fun σ ↦ by fun_prop
  refine ⟨fun x ↦ (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), f (x ∘ σ),
    ⟨?_, fun x ↦ ⟨?_, ?_⟩, fun σ x ↦ ?_⟩, ?_, fun x hx ↦ ?_⟩
  · exact contMDiff_const.mul (contMDiff_finsetSum fun σ _ ↦
      hf.comp (contMDiff_pi_iff.2 fun j ↦ contMDiff_apply (i := σ j)))
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ ↦ (hf01 _).1)
  · rw [inv_mul_le_iff₀ hN, mul_one]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun σ _ ↦ (hf01 _).2).trans (le_of_eq ?_)
    simp
  · congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ rfl
  · refine (closure_minimal (t := ⋃ σ : Equiv.Perm (Fin k), (fun x ↦ x ∘ σ) ⁻¹' tsupport f)
      (fun x hx ↦ ?_) (isClosed_iUnion_of_finite fun σ ↦ (isClosed_tsupport f).preimage (hc σ))).trans
        (iUnion_subset fun σ x hx ↦ ?_)
    · by_contra h
      simp only [mem_iUnion, not_exists] at h
      refine hx ?_
      simp only
      rw [Finset.sum_eq_zero fun σ _ ↦ image_eq_zero_of_notMem_tsupport (h σ), mul_zero]
    · have h := hOs σ⁻¹ _ (hfO hx)
      have e : (x ∘ σ) ∘ (σ⁻¹ : Equiv.Perm (Fin k)) = x := by ext j; simp
      rwa [e] at h
  · have h1 : ∀ᶠ y in 𝓝 x, ∀ σ : Equiv.Perm (Fin k), f (y ∘ σ) = 1 := eventually_all.2 fun σ ↦
      ((hc σ).tendsto x).eventually (hf1 _ (hKs σ x hx))
    filter_upwards [h1] with y hy
    simp only [hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hN.ne'

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] in
/-- The largest symmetric subset of an open set is open. -/
theorem exists_symm_open {k : ℕ} {K O : Set (Fin k → S)} (hO : IsOpen O) (hKO : K ⊆ O)
    (hKs : ∀ σ : Equiv.Perm (Fin k), ∀ x ∈ K, x ∘ σ ∈ K) : ∃ O' ⊆ O, IsOpen O' ∧ K ⊆ O' ∧
      ∀ σ : Equiv.Perm (Fin k), ∀ x ∈ O', x ∘ σ ∈ O' := by
  refine ⟨⋂ σ : Equiv.Perm (Fin k), (fun x ↦ x ∘ σ) ⁻¹' O, fun x hx ↦ ?_,
    isOpen_iInter_of_finite fun σ ↦ hO.preimage (by fun_prop), fun x hx ↦
      mem_iInter.2 fun σ ↦ hKO (hKs σ x hx), fun σ x hx ↦ mem_iInter.2 fun τ ↦ ?_⟩
  · exact mem_iInter.1 hx 1
  · exact mem_iInter.1 hx (σ * τ)

/-- **A smooth function of the vertices and the times in a chart.** -/
theorem contDiffOn_chart_cutoff {k : ℕ} {ζ : (Fin k → S) → ℝ}
    (hζ : ContMDiff (powModel k) 𝓘(ℝ) ∞ ζ) (p : S) :
    ContDiffOn ℝ ∞ (fun q : (Fin k → E2) × (Fin k → ℝ) ↦
      ζ fun j ↦ (extChartAt (𝓡 2) p).symm (q.1 j))
      ((Set.pi univ fun _ ↦ (extChartAt (𝓡 2) p).target) ×ˢ univ) := by
  rw [← contMDiffOn_iff_contDiffOn]
  refine hζ.comp_contMDiffOn ?_
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_pi_iff.2 fun j ↦ ?_)
  have h1 : ContMDiffAt 𝓘(ℝ, E2) (𝓡 2) ∞ (extChartAt (𝓡 2) p).symm (q.1 j) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hq.1 j (mem_univ j)))
  exact ContMDiffAt.comp (g := (extChartAt (𝓡 2) p).symm)
    (f := fun q : (Fin k → E2) × (Fin k → ℝ) ↦ q.1 j) q h1
      (by fun_prop : ContDiff ℝ ∞ fun q : (Fin k → E2) × (Fin k → ℝ) ↦ q.1 j).contMDiff.contMDiffAt

/-! ### The time cutoff -/

/-- **A cutoff on `(0, ∞)`** that equals one near `[a, b]`. -/
theorem exists_timeCutoff_pos {a b : ℝ} (ha : 0 < a) :
    ∃ ν : ℝ → ℝ, ContDiff ℝ ∞ ν ∧ (∀ s, ν s ∈ Icc (0 : ℝ) 1) ∧ HasCompactSupport ν ∧
      tsupport ν ⊆ Ioi 0 ∧ ∀ s ∈ Icc a b, ∀ᶠ s' in 𝓝 s, ν s' = 1 := by
  obtain ⟨f, h1, h0, h01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ)
    (s := Icc a b) (t := Icc (a / 2) (b + 1)) isClosed_Icc (by
      rw [interior_Icc]; exact fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hs : tsupport f ⊆ Icc (a / 2) (b + 1) :=
    closure_minimal (fun s hs ↦ by by_contra h; exact hs (h0 s h)) isClosed_Icc
  exact ⟨f, f.contMDiff.contDiff, h01,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,
    fun s h ↦ lt_of_lt_of_le (by positivity) (hs h).1,
    fun s h ↦ (eventually_nhdsSet_iff_forall.1 h1) s h⟩

/-! ### Uniform margins -/

/-- A condition with a margin `δ` that holds near every point of a compact set holds with one margin
on a neighborhood of the set and of the metric `β₀`. -/
theorem exists_open_uniform (β₀ : Metric S) {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (Q : ℝ → Metric S → X → Prop)
    (hmono : ∀ δ δ' β x, δ' ≤ δ → Q δ β x → Q δ' β x)
    (h : ∀ x ∈ K, ∃ δ > (0 : ℝ), ∀ᶠ w : Metric S × X in 𝓝 β₀ ×ˢ 𝓝 x, Q δ w.1 w.2) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ ∃ 𝒱 ∈ 𝓝 β₀, ∃ δ > (0 : ℝ), ∀ β ∈ 𝒱, ∀ x ∈ O, Q δ β x := by
  refine hK.induction_on (p := fun K ↦ ∃ O, IsOpen O ∧ K ⊆ O ∧ ∃ 𝒱 ∈ 𝓝 β₀, ∃ δ > (0 : ℝ),
    ∀ β ∈ 𝒱, ∀ x ∈ O, Q δ β x) ?_ ?_ ?_ ?_
  · exact ⟨∅, isOpen_empty, Subset.rfl, univ, univ_mem, 1, one_pos, fun _ _ x hx ↦ hx.elim⟩
  · rintro s t hst ⟨O, hO, hKO, H⟩
    exact ⟨O, hO, hst.trans hKO, H⟩
  · rintro s t ⟨O, hO, hsO, 𝒱, h𝒱, δ, hδ, H⟩ ⟨O', hO', hsO', 𝒱', h𝒱', δ', hδ', H'⟩
    refine ⟨O ∪ O', hO.union hO', union_subset_union hsO hsO', 𝒱 ∩ 𝒱', inter_mem h𝒱 h𝒱',
      min δ δ', lt_min hδ hδ', ?_⟩
    rintro β ⟨hβ, hβ'⟩ x (hx | hx)
    · exact hmono _ _ β x (min_le_left _ _) (H β hβ x hx)
    · exact hmono _ _ β x (min_le_right _ _) (H' β hβ' x hx)
  · intro x hx
    obtain ⟨δ, hδ, h1⟩ := h x hx
    obtain ⟨pa, hpa, pb, hpb, h2⟩ := eventually_prod_iff.1 h1
    obtain ⟨O, hOs, hO, hxO⟩ := mem_nhds_iff.1 hpb
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), O, hO, Subset.rfl, {β | pa β}, hpa, δ, hδ,
      fun β hβ y hy ↦ h2 hβ (hOs hy)⟩

theorem eventually_pair {β₀ : Metric S} {k : ℕ} (x : Fin k → S) (i j : Fin k) :
    Tendsto (fun w : Metric S × (Fin k → S) ↦ gdist w.1 (w.2 i) (w.2 j)) (𝓝 β₀ ×ˢ 𝓝 x)
      (𝓝 (gdist β₀ (x i) (x j))) :=
  (tendsto_gdist_C2 β₀ (x i) (x j)).comp (tendsto_fst.prodMk
    (((by fun_prop : Continuous fun x : Fin k → S ↦ (x i, x j)).tendsto x).comp tendsto_snd))

/-- **Uniform margins near pairs of distinct points.** -/
theorem exists_quadratic_margins (β₀ : Metric S) {ρ : ℝ} {K : Set (Fin 2 → S)} (hK : IsCompact K)
    (h : ∀ x ∈ K, 0 < gdist β₀ (x 0) (x 1) ∧ gdist β₀ (x 0) (x 1) < ρ) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ ∃ 𝒱 ∈ 𝓝 β₀, ∃ δ > (0 : ℝ), ∀ β ∈ 𝒱, ∀ x ∈ O,
      ∀ j, δ ≤ edgeLen β x j ∧ edgeLen β x j + δ ≤ ρ := by
  refine exists_open_uniform β₀ hK (fun δ β x ↦ ∀ j, δ ≤ edgeLen β x j ∧ edgeLen β x j + δ ≤ ρ)
    (fun δ δ' β x hδ h j ↦ ⟨hδ.trans (h j).1, by linarith [(h j).2]⟩) fun x hx ↦ ?_
  obtain ⟨h0, h1⟩ := h x hx
  set d := gdist β₀ (x 0) (x 1)
  refine ⟨min (d / 2) ((ρ - d) / 2), lt_min (by linarith) (by linarith), ?_⟩
  have h2 := eventually_pair (β₀ := β₀) x 0 1
  filter_upwards [h2.eventually_const_lt (show d / 2 < d by linarith),
    h2.eventually_lt_const (show d < (ρ + d) / 2 by linarith)] with w hw1 hw2
  have h3 : ∀ j, edgeLen w.1 w.2 j = gdist w.1 (w.2 0) (w.2 1) := fun j ↦ by
    fin_cases j
    · rfl
    · exact gdist_comm _ _ _
  intro j
  rw [h3 j]
  exact ⟨(min_le_left _ _).trans hw1.le, by linarith [min_le_right (d / 2) ((ρ - d) / 2)]⟩

theorem prevIdx_three : ∀ j : Fin 3, prevIdx (j + 1) = j ∧ prevIdx j = j + 2 ∧ prevIdx j ≠ j ∧
    j ≠ j + 1 ∧ j ≠ j + 2 := by decide

theorem eq_prevIdx_or : ∀ i j : Fin 3, i ≠ j → j = prevIdx i ∨ i = prevIdx j := by decide

/-- The angles of a triangle are continuous in the metric and in the vertices. -/
theorem WaveAtlas.tendsto_vertexAngle {β₀ : Metric S} (A : WaveAtlas β₀) {x : Fin 3 → S}
    (hx : Function.Injective x) (hlt : ∀ j, edgeLen β₀ x j < A.r₀) (j : Fin 3) :
    Tendsto (fun w : Metric S × (Fin 3 → S) ↦ vertexAngle w.1 w.2 j)
      (𝓝 β₀ ×ˢ 𝓝 x) (𝓝 (vertexAngle β₀ x j)) := by
  obtain ⟨e1, e2, -, e3, e4⟩ := prevIdx_three j
  have h1 := A.tendsto_angleAt (a := x j) (b := x (j + 1)) (c := x (j + 2))
    (fun h ↦ e3 (hx h)) (fun h ↦ e4 (hx h)) (by
      have := hlt (j + 1)
      rwa [edgeLen, e1, gdist_comm] at this) (by
      have := hlt j
      rwa [edgeLen, e2] at this)
  have hc : Continuous fun x : Fin 3 → S ↦ (x j, x (j + 1), x (j + 2)) := by fun_prop
  have h2 : Tendsto (fun w : Metric S × (Fin 3 → S) ↦ (w.1, w.2 j, w.2 (j + 1), w.2 (j + 2)))
      (𝓝 β₀ ×ˢ 𝓝 x) (𝓝 β₀ ×ˢ 𝓝 (x j, x (j + 1), x (j + 2))) :=
    tendsto_fst.prodMk ((hc.tendsto x).comp tendsto_snd)
  have h3 := h1.comp h2
  simpa only [Function.comp_def, vertexAngle] using h3

/-- An edge has a margin near a path where its length lies in `(0, ρ)`. -/
theorem exists_edge_margin {β₀ : Metric S} {k : ℕ} {x : Fin k → S} {ρ : ℝ} (j : Fin k)
    (h0 : 0 < edgeLen β₀ x j) (h1 : edgeLen β₀ x j < ρ) :
    ∃ δ > (0 : ℝ), ∀ᶠ w : Metric S × (Fin k → S) in 𝓝 β₀ ×ˢ 𝓝 x,
      δ ≤ edgeLen w.1 w.2 j ∧ edgeLen w.1 w.2 j + δ ≤ ρ := by
  have h2 := eventually_pair (β₀ := β₀) x j (prevIdx j)
  rw [edgeLen] at h0 h1
  set d := gdist β₀ (x j) (x (prevIdx j))
  refine ⟨min (d / 2) ((ρ - d) / 2), lt_min (by linarith) (by linarith), ?_⟩
  filter_upwards [h2.eventually_const_lt (show d / 2 < d by linarith),
    h2.eventually_lt_const (show d < (ρ + d) / 2 by linarith)] with w hw1 hw2
  rw [edgeLen]
  exact ⟨(min_le_left _ _).trans hw1.le, by linarith [min_le_right (d / 2) ((ρ - d) / 2)]⟩

/-- A triangle with short edges of positive length and with angles in `(0, π)` is short and
nondegenerate. -/
theorem WaveAtlas.isShortNondeg_of {β₀ : Metric S} (A : WaveAtlas β₀) {β : Metric S} (hβ : β ∈ A.𝒰)
    {x : Fin 3 → S} (h0 : ∀ j, 0 < edgeLen β x j) (h1 : ∀ j, edgeLen β x j < A.r₀)
    (h2 : ∀ j, vertexAngle β x j ∈ Ioo 0 Real.pi) : IsShortNondeg β x := by
  have hA := A.pos
  refine ⟨fun i j hij ↦ ?_, ⟨{y | gdist β (x 0) y < A.r₀}, (A.convex β hβ A.r₀ hA le_rfl).2 _,
    fun j ↦ ?_⟩, h2⟩
  · by_contra hne
    rcases eq_prevIdx_or i j hne with h | h
    · have := h0 i
      rw [edgeLen, ← h, hij, (gdist_eq_zero β).2 rfl] at this
      exact lt_irrefl _ this
    · have := h0 j
      rw [edgeLen, ← h, hij, (gdist_eq_zero β).2 rfl] at this
      exact lt_irrefl _ this
  · change gdist β (x 0) (x j) < A.r₀
    by_cases hj : (0 : Fin 3) = j
    · rw [← hj, (gdist_eq_zero β).2 rfl]; exact hA
    · rcases eq_prevIdx_or 0 j hj with h | h
      · have := h1 0
        rwa [edgeLen, ← h] at this
      · have := h1 j
        rwa [edgeLen, ← h, gdist_comm] at this

/-- **Uniform margins near short nondegenerate triangles.** -/
theorem WaveAtlas.exists_cubic_margins {β₀ : Metric S} (A : WaveAtlas β₀) {K : Set (Fin 3 → S)}
    (hK : IsCompact K) (h : ∀ x ∈ K, IsShortNondeg β₀ x ∧ ∀ j, edgeLen β₀ x j < A.r₀ / 2) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ ∃ 𝒱 ∈ 𝓝 β₀, ∃ δ > (0 : ℝ), ∀ β ∈ 𝒱, ∀ x ∈ O,
      (∀ j, δ ≤ edgeLen β x j ∧ edgeLen β x j + δ ≤ A.r₀ / 2) ∧ IsShortNondeg β x ∧
        ∀ j, δ ≤ ‖perimDiff β x j‖ := by
  have hA := A.pos
  refine exists_open_uniform β₀ hK (fun δ β x ↦
    (∀ j, δ ≤ edgeLen β x j ∧ edgeLen β x j + δ ≤ A.r₀ / 2) ∧ IsShortNondeg β x ∧
        ∀ j, δ ≤ ‖perimDiff β x j‖)
    (fun δ δ' β x hδ h ↦ ⟨fun j ↦ ⟨hδ.trans (h.1 j).1, by linarith [(h.1 j).2]⟩, h.2.1,
      fun j ↦ hδ.trans (h.2.2 j)⟩) fun x hx ↦ ?_
  obtain ⟨hnd, hlt⟩ := h x hx
  have hpos : ∀ j, 0 < edgeLen β₀ x j := fun j ↦
    (gdist_pos β₀).2 fun h ↦ (prevIdx_three j).2.2.1 (hnd.1 h).symm
  have hang := A.tendsto_vertexAngle hnd.1 fun j ↦ (hlt j).trans (by linarith)
  choose δ₁ hδ₁ hev₁ using fun j ↦ exists_edge_margin j (hpos j) (hlt j)
  have hcos : ∀ j, 0 < Real.cos (vertexAngle β₀ x j / 2) := fun j ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hnd.2.2 j).1, Real.pi_pos], by linarith [(hnd.2.2 j).2]⟩
  have hev₂ : ∀ j, ∀ᶠ w : Metric S × (Fin 3 → S) in 𝓝 β₀ ×ˢ 𝓝 x,
      vertexAngle w.1 w.2 j ∈ Ioo 0 Real.pi ∧
        Real.cos (vertexAngle β₀ x j / 2) / 2 < Real.cos (vertexAngle w.1 w.2 j / 2) := fun j ↦ by
    have h2 := (Real.continuous_cos.tendsto _).comp ((hang j).div_const 2)
    exact ((hang j).eventually (isOpen_Ioo.eventually_mem (hnd.2.2 j))).and
      (h2.eventually_const_lt (by have := hcos j; linarith))
  obtain ⟨m₁, hm₁, hm₁'⟩ := exists_pos_le_of_finset Finset.univ fun j _ ↦ hδ₁ j
  obtain ⟨m₂, hm₂, hm₂'⟩ := exists_pos_le_of_finset Finset.univ fun j _ ↦ hcos j
  have h𝒰 : ∀ᶠ w : Metric S × (Fin 3 → S) in 𝓝 β₀ ×ˢ 𝓝 x, w.1 ∈ A.𝒰 :=
    Eventually.prod_inl (p := fun β ↦ β ∈ A.𝒰) A.nhds _
  refine ⟨min m₁ m₂, lt_min hm₁ hm₂, ?_⟩
  filter_upwards [eventually_all.2 hev₁, eventually_all.2 hev₂, h𝒰] with w g1 g2 g3
  have hsnd : IsShortNondeg w.1 w.2 := A.isShortNondeg_of g3 (fun j ↦ (hδ₁ j).trans_le (g1 j).1)
    (fun j ↦ by linarith [(g1 j).2, hδ₁ j]) fun j ↦ (g2 j).1
  refine ⟨fun j ↦ ⟨?_, ?_⟩, hsnd, fun j ↦ ?_⟩
  · exact ((min_le_left _ _).trans (hm₁' j (Finset.mem_univ j))).trans (g1 j).1
  · have := (min_le_left m₁ m₂).trans (hm₁' j (Finset.mem_univ j))
    linarith [(g1 j).2]
  · rw [norm_perimDiff w.1 hsnd j]
    have h1 := (g2 j).2
    have h2 := (min_le_right m₁ m₂).trans (hm₂' j (Finset.mem_univ j))
    linarith

/-- A permutation of the vertices of a short nondegenerate triangle gives a short nondegenerate
triangle. -/
theorem IsShortNondeg.comp_perm {β : Metric S} {x : Fin 3 → S} (h : IsShortNondeg β x)
    (σ : Equiv.Perm (Fin 3)) : IsShortNondeg β (x ∘ σ) := by
  obtain ⟨h1, ⟨W, hW, hxW⟩, h2⟩ := h
  refine ⟨h1.comp σ.injective, ⟨W, hW, fun j ↦ hxW _⟩, fun j ↦ ?_⟩
  have h3 : ∀ (σ : Equiv.Perm (Fin 3)) (j : Fin 3), (σ (j + 1) = σ j + 1 ∧ σ (j + 2) = σ j + 2) ∨
      (σ (j + 1) = σ j + 2 ∧ σ (j + 2) = σ j + 1) := by decide
  have h4 := h2 (σ j)
  rcases h3 σ j with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · simpa only [vertexAngle, Function.comp_apply, e1, e2] using h4
  · rw [vertexAngle, angleAt, InnerProductGeometry.angle_comm] at h4
    simpa only [vertexAngle, angleAt, Function.comp_apply, e1, e2] using h4

/-- The edges of a permuted triangle are edges of the triangle. -/
theorem edgeLen_comp_perm (β : Metric S) (x : Fin 3 → S) (σ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    ∃ i, edgeLen β (x ∘ σ) j = edgeLen β x i := by
  have h3 : ∀ (σ : Equiv.Perm (Fin 3)) (j : Fin 3), σ (prevIdx j) = prevIdx (σ j) ∨
      σ j = prevIdx (σ (prevIdx j)) := by decide
  rcases h3 σ j with h | h
  · exact ⟨σ j, by simp [edgeLen, h]⟩
  · exact ⟨σ (prevIdx j), by rw [edgeLen, edgeLen, ← h, gdist_comm]; rfl⟩

end HearSurface
