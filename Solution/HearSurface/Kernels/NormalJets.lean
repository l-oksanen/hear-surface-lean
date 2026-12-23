module

public import Solution.HearSurface.Kernels
public import Solution.HearSurface.Kernels.ChartBounds
public import Solution.HearSurface.Kernels.EuclidDecay

/-!
# Normal coordinates near the diagonal, in two charts

Item 5 of Lemma 23 bounds the normal coordinates `Z(x, y)` and the transport coefficients `U_j(x, y)`
near the diagonal, in one chart. `lemma23_coordinates_order` is the form of item 5 that uses finitely
many of the bounds (16). `exists_normalCoords₂` reads these bounds in an arbitrary pair of charts.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **Lemma 23, item 5, with finitely many bounds.** For each truncation order `J` and each order `N`
of derivatives, finitely many of the bounds (16) give item 5 of Lemma 23 near the diagonal of every
compact set of chart coordinates:
* `|Z(x, y)| = d(x, y)`;
* `Z` is smooth, bounded, and `|∂^a Z| ≤ C h^{-σ(a-1)}` for `1 ≤ a ≤ N`;
* `U_j` is smooth and `|∂^a U_j| ≤ C h^{-σ(2j+a)}` for `a ≤ N` and `j ≤ J`. -/
theorem lemma23_coordinates_order {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (J N : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∀ (x₀ : X) (K : Set E2), IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
        ∃ r > 0,
          (∀ i, ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ < r →
            gdist (β i) ((extChartAt (𝓡 2) x₀).symm z) ((extChartAt (𝓡 2) x₀).symm w) =
              ‖normalCoordChart (β i) x₀ (z, w)‖) ∧
          WMap (fun i ↦ h i ^ (-σ)) N
            (fun _ ↦ {q : E2 × E2 | q.1 ∈ K ∧ q.2 ∈ K ∧ ‖q.1 - q.2‖ < r})
            (fun i ↦ normalCoordChart (β i) x₀) ∧
          ∀ j ≤ J, WBd (fun i ↦ h i ^ (-σ)) N (2 * j)
            (fun _ ↦ {q : E2 × E2 | q.1 ∈ K ∧ q.2 ∈ K ∧ ‖q.1 - q.2‖ < r})
            (fun i ↦ inCharts₂ x₀ x₀ (transportX (β i) j)) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨N + 2 * J + 4, fun {ι} β h hb x₀ K hK hKt ↦ ?_⟩
  have h4 : ((4 : ℕ) : ℕ∞) ≤ ((N + 2 * J + 4 : ℕ) : ℕ∞) := by exact_mod_cast (by omega)
  obtain ⟨K₁, U, hKU, ρ, -, R', hR', hL⟩ := hb.exists_logChart h4 x₀ hK hKt
  have L := hL R' hR' le_rfl
  have hF : ∀ M, M ≤ N + 2 * J + 2 → ChartFamily (fun i ↦ h i ^ (-σ)) M β x₀ K₁ := fun M hM ↦
    hb.chartFamily hσ0 (by exact_mod_cast (by omega)) x₀ L.isCompact L.subset_target
  have hF1 := hb.chartFamily_one h4 x₀ L.isCompact L.subset_target
  have hl := (hF 0 (Nat.zero_le _)).one_le
  obtain ⟨c, hc, R, hR, hell⟩ := hF1.exists_ellSet
  obtain ⟨r, hr0, hr⟩ := L.exists_near hF1
  have hsub : {q : E2 × E2 | q.1 ∈ K ∧ q.2 ∈ K ∧ ‖q.1 - q.2‖ < r} ⊆ nearC U r :=
    fun q hq ↦ ⟨hKU hq.2.1, hq.2.2⟩
  refine ⟨r, hr0, fun i z hz w hw hzw ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · have hq : (z, w) ∈ nearC U r := ⟨hKU hw, hzw⟩
    exact (L.norm_normalCoord (hr i _ hq) hc (hell i _ (L.subset hq.1))).symm
  · exact (L.wMap_normalCoord (N := N) (hF _ (by omega)) hr).mono (Nat.le_succ N) fun _ ↦ hsub
  · have hu := (L.wBd_uC j (N := N) (hF _ (by omega))).comp hl (L.wMap_swap (r := r) hl N) hr
    refine (hu.mono hl le_rfl le_rfl fun _ ↦ hsub).congr fun i q _ ↦
      Eventually.of_forall fun q' ↦ ?_
    simp only [inCharts₂, transportX, uC, Function.comp_apply, ptC_eq]

section Fintype

variable {κ P : Type*} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bounds of the second class for finitely many subfamilies give the bounds of the family. -/
theorem WMap.of_fintype [Fintype P] {lam : κ → ℝ} (hl : ∀ k, 1 ≤ lam k) {N : ℕ} {D : κ → Set E}
    {f : κ → E → F} (p : κ → P)
    (h : ∀ q, WMap (fun k : {k // p k = q} ↦ lam k) N (fun k ↦ D k) (fun k ↦ f k)) :
    WMap lam N D f := by
  refine ⟨fun k ↦ (h (p k)).1 ⟨k, rfl⟩, fun a ha ↦ ?_⟩
  choose C hC using fun q ↦ (h q).2 a ha
  refine ⟨∑ q, |C q|, fun k x hx ↦ (hC (p k) ⟨k, rfl⟩ x hx).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_)
    (pow_nonneg (zero_le_one.trans (hl k)) _)
  exact Finset.single_le_sum (f := fun q ↦ |C q|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

/-- The bounds of the first class for finitely many subfamilies give the bounds of the family. -/
theorem WBd.of_fintype [Fintype P] {lam : κ → ℝ} (hl : ∀ k, 1 ≤ lam k) {N m : ℕ} {D : κ → Set E}
    {f : κ → E → F} (p : κ → P)
    (h : ∀ q, WBd (fun k : {k // p k = q} ↦ lam k) N m (fun k ↦ D k) (fun k ↦ f k)) :
    WBd lam N m D f := by
  refine ⟨fun k ↦ (h (p k)).1 ⟨k, rfl⟩, fun a ha ↦ ?_⟩
  choose C hC using fun q ↦ (h q).2 a ha
  refine ⟨∑ q, |C q|, fun k x hx ↦ (hC (p k) ⟨k, rfl⟩ x hx).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_)
    (pow_nonneg (zero_le_one.trans (hl k)) _)
  exact Finset.single_le_sum (f := fun q ↦ |C q|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

end Fintype

/-- **Pairs of close points lie in one chart piece.** For radii `r p > 0` there is `ρ > 0` such that
two points with `d_i(x, y) < ρ`, for some metric of the family, lie in the interior of one chart
piece `K p`, at a coordinate distance less than `r p`. -/
theorem HasBounds16.exists_piece_of_gdist_lt {σ : ℝ} {n : ℕ∞} {ι : Type*} {β : ι → Metric X}
    {h : ι → ℝ} (hb : HasBounds16 σ n β h) (A : ChartPieces X) {r : A.ι → ℝ} (hr : ∀ p, 0 < r p) :
    ∃ ρ > 0, ∀ i (x y : X), gdist (β i) x y < ρ → ∃ p,
      x ∈ (extChartAt (𝓡 2) (A.pt p)).source ∧ y ∈ (extChartAt (𝓡 2) (A.pt p)).source ∧
      extChartAt (𝓡 2) (A.pt p) x ∈ interior (A.K p) ∧
      extChartAt (𝓡 2) (A.pt p) y ∈ interior (A.K p) ∧
      ‖extChartAt (𝓡 2) (A.pt p) x - extChartAt (𝓡 2) (A.pt p) y‖ < r p := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨1, one_pos, fun i ↦ (IsEmpty.false i).elim⟩
  obtain ⟨M, hM0, hM⟩ := hb.exists_inner_le
  set W : Set (X × X) := {q | ∃ p, (q.1 ∈ (extChartAt (𝓡 2) (A.pt p)).source ∧
      q.2 ∈ (extChartAt (𝓡 2) (A.pt p)).source) ∧
      extChartAt (𝓡 2) (A.pt p) q.1 ∈ interior (A.K p) ∧
      extChartAt (𝓡 2) (A.pt p) q.2 ∈ interior (A.K p) ∧
      ‖extChartAt (𝓡 2) (A.pt p) q.1 - extChartAt (𝓡 2) (A.pt p) q.2‖ < r p} with hW
  have hWo : IsOpen W := by
    rw [hW, ofPred_exists]
    refine isOpen_iUnion fun p ↦ ?_
    set e := extChartAt (𝓡 2) (A.pt p)
    have hc : ContinuousOn (fun q : X × X ↦ (e q.1, e q.2)) (e.source ×ˢ e.source) :=
      (continuousOn_extChartAt _).prodMap (continuousOn_extChartAt _)
    have ho : IsOpen {v : E2 × E2 | v.1 ∈ interior (A.K p) ∧ v.2 ∈ interior (A.K p) ∧
        ‖v.1 - v.2‖ < r p} :=
      (isOpen_interior.preimage continuous_fst).inter ((isOpen_interior.preimage continuous_snd).inter
        (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const))
    exact hc.isOpen_inter_preimage
      ((isOpen_extChartAt_source _).prod (isOpen_extChartAt_source _)) ho
  have hdiag : ∀ x : X, (x, x) ∈ W := fun x ↦ by
    obtain ⟨p, hp1, hp2⟩ := A.covers x
    exact ⟨p, ⟨hp1, hp1⟩, hp2, hp2, by simpa using hr p⟩
  obtain ⟨ρ, hρ, hρW⟩ : ∃ ρ > 0, ∀ q : X × X, gdist (β i₀) q.1 q.2 < ρ → q ∈ W := by
    rcases (Wᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun q _ ↦ by
        by_contra hq; exact (Set.eq_empty_iff_forall_notMem.1 he) q hq⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hWo.isClosed_compl.isCompact.exists_isMinOn hne
        (continuous_gdist (β i₀)).continuousOn
      refine ⟨gdist (β i₀) q₀.1 q₀.2, ?_, fun q hq ↦ ?_⟩
      · refine lt_of_le_of_ne (gdist_nonneg _ _ _) fun h0 ↦ hq₀ ?_
        have : q₀.1 = q₀.2 := (gdist_eq_zero _).1 h0.symm
        rw [show q₀ = (q₀.1, q₀.1) from Prod.ext rfl this.symm]
        exact hdiag _
      · by_contra hq'
        exact absurd (hmin hq') (not_le.2 hq)
  have hsM : 0 < √M := Real.sqrt_pos.2 hM0
  refine ⟨ρ / √M, by positivity, fun i x y hxy ↦ ?_⟩
  have hd : gdist (β i₀) x y ≤ √M * gdist (β i) x y :=
    gdist_le_of_inner_le hsM (fun x v ↦ by rw [Real.sq_sqrt hM0.le]; exact hM i₀ i x v) _ _
  obtain ⟨p, h1, h2, h3, h4⟩ := hρW (x, y) (hd.trans_lt (by
    rw [lt_div_iff₀ hsM] at hxy; linarith))
  exact ⟨p, h1.1, h1.2, h2, h3, h4⟩

/-- The pairs `(i, q)` of a metric of a family and a point `q` of a set of pairs of chart coordinates
with `d(x, y) < r₀`. -/
abbrev NearIdx {ι : Type} (β : ι → Metric X) (x₀ y₀ : X) (K : Set (E2 × E2)) (r₀ : ℝ) : Type :=
  {k : ι × (E2 × E2) // k.2 ∈ K ∧ inCharts₂ x₀ y₀ (gdist (β k.1)) k.2 < r₀}

/-- **Normal coordinates near the diagonal, in two charts.** For each `J` and `N`, finitely many of
the bounds (16) give a radius `r₀` such that, in every pair of charts and on a compact set of chart
coordinates, near each point with `d(x, y) < r₀` the distance is `|Z|` for a smooth function `Z` with
`|∂^a Z| ≤ C h^{-σ(a-1)}`, and `|∂^a U_j| ≤ C h^{-σ(2j+a)}`. The constants do not depend on the
point. -/
theorem exists_normalCoords₂ {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (J N : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ r₀ > 0, ∀ (x₀ y₀ : X) (K : Set (E2 × E2)), IsCompact K →
        K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target →
        ∃ Z : NearIdx β x₀ y₀ K r₀ → E2 × E2 → E2,
          (∀ k, ∀ᶠ q in 𝓝 k.1.2, inCharts₂ x₀ y₀ (gdist (β k.1.1)) q = ‖Z k q‖) ∧
          WMap (fun k ↦ h k.1.1 ^ (-σ)) N (fun k ↦ {k.1.2}) Z ∧
          ∀ j ≤ J, WBd (fun k : NearIdx β x₀ y₀ K r₀ ↦ h k.1.1 ^ (-σ)) N (2 * j)
            (fun k ↦ {k.1.2}) fun k ↦ inCharts₂ x₀ y₀ (transportX (β k.1.1) j) := by
  obtain ⟨n, hn⟩ := lemma23_coordinates_order (X := X) hσ J N
  refine ⟨n, fun {ι} β h hb ↦ ?_⟩
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hl : ∀ i, 1 ≤ h i ^ (-σ) := fun i ↦
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hb.1 i).1 (hb.1 i).2 (by linarith)
  obtain ⟨A⟩ := exists_chartPieces (X := X)
  choose r hr hd hZ hU using fun p ↦ hn β h hb (A.pt p) (A.K p) (A.isCompact_K p) (A.K_subset p)
  obtain ⟨r₀, hr₀, hpc⟩ := hb.exists_piece_of_gdist_lt A hr
  refine ⟨r₀, hr₀, fun x₀ y₀ K hK hKt ↦ ?_⟩
  set e := extChartAt (𝓡 2) x₀
  set e' := extChartAt (𝓡 2) y₀
  choose p h1 h2 h3 h4 h5 using fun k : NearIdx β x₀ y₀ K r₀ ↦
    hpc k.1.1 (e.symm k.1.2.1) (e'.symm k.1.2.2) k.2.2
  -- the change of charts
  set Φ : A.ι → E2 × E2 → E2 × E2 := fun p q ↦ (transMap x₀ (A.pt p) q.1, transMap y₀ (A.pt p) q.2)
  set U : A.ι → Set (E2 × E2) := fun p ↦ transDom x₀ (A.pt p) ×ˢ transDom y₀ (A.pt p)
  have hUo : ∀ p, IsOpen (U p) := fun p ↦ (isOpen_transDom _ _).prod (isOpen_transDom _ _)
  have hΦ : ∀ p, ContDiffOn ℝ ∞ (Φ p) (U p) := fun p ↦
    ((contDiffOn_transMap x₀ (A.pt p)).comp contDiff_fst.contDiffOn
      fun q (hq : q ∈ U p) ↦ hq.1).prodMk
      ((contDiffOn_transMap y₀ (A.pt p)).comp contDiff_snd.contDiffOn
        fun q (hq : q ∈ U p) ↦ hq.2)
  -- the compact sets of the points in one piece
  set S : A.ι → Set X := fun p ↦ (extChartAt (𝓡 2) (A.pt p)).symm '' A.K p
  have hS : ∀ p, IsClosed (S p) := fun p ↦ ((A.isCompact_K p).image_of_continuousOn
    ((continuousOn_extChartAt_symm _).mono (A.K_subset p))).isClosed
  set K' : A.ι → Set (E2 × E2) := fun p ↦ K ∩ (fun q ↦ (e.symm q.1, e'.symm q.2)) ⁻¹' (S p ×ˢ S p)
  have hK' : ∀ p, IsCompact (K' p) := fun p ↦ by
    have hc : ContinuousOn (fun q : E2 × E2 ↦ (e.symm q.1, e'.symm q.2)) K :=
      ((continuousOn_extChartAt_symm x₀).prodMap (continuousOn_extChartAt_symm y₀)).mono hKt
    exact hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hK.isClosed
      ((hS p).prod (hS p))) inter_subset_left
  have hSs : ∀ p, S p ⊆ (extChartAt (𝓡 2) (A.pt p)).source := by
    rintro p _ ⟨z, hz, rfl⟩
    exact (extChartAt (𝓡 2) (A.pt p)).map_target (A.K_subset p hz)
  have hK'U : ∀ p, K' p ⊆ U p := fun p q hq ↦
    ⟨⟨(hKt hq.1).1, hSs p hq.2.1⟩, ⟨(hKt hq.1).2, hSs p hq.2.2⟩⟩
  have hmem : ∀ k : NearIdx β x₀ y₀ K r₀, k.1.2 ∈ K' (p k) := fun k ↦
    ⟨k.2.1, ⟨_, interior_subset (h3 k), (extChartAt (𝓡 2) (A.pt (p k))).left_inv (h1 k)⟩,
      ⟨_, interior_subset (h4 k), (extChartAt (𝓡 2) (A.pt (p k))).left_inv (h2 k)⟩⟩
  -- the bounds of the change of charts along the subfamily of one piece
  have hΦW : ∀ q : A.ι, WMap (fun k : {k // p k = q} ↦ h k.1.1.1 ^ (-σ)) N (fun k ↦ {k.1.1.2})
      fun _ ↦ Φ q := fun q ↦
    (WMap.of_compact (fun k ↦ hl _) (hUo q) (hΦ q) (hK' q) (hK'U q) N).mono le_rfl fun k ↦ by
      obtain ⟨k, rfl⟩ := k; exact singleton_subset_iff.2 (hmem k)
  have hmaps : ∀ (q : A.ι) (k : {k // p k = q}), MapsTo (Φ q) {k.1.1.2}
      {v : E2 × E2 | v.1 ∈ A.K q ∧ v.2 ∈ A.K q ∧ ‖v.1 - v.2‖ < r q} := by
    rintro q ⟨k, rfl⟩ v hv
    rw [mem_singleton_iff] at hv
    subst hv
    exact ⟨interior_subset (h3 k), interior_subset (h4 k), h5 k⟩
  have hloc : ∀ k : NearIdx β x₀ y₀ K r₀, ∀ᶠ q in 𝓝 k.1.2,
      (extChartAt (𝓡 2) (A.pt (p k))).symm (Φ (p k) q).1 = e.symm q.1 ∧
      (extChartAt (𝓡 2) (A.pt (p k))).symm (Φ (p k) q).2 = e'.symm q.2 ∧
      (Φ (p k) q).1 ∈ A.K (p k) ∧ (Φ (p k) q).2 ∈ A.K (p k) ∧
      ‖(Φ (p k) q).1 - (Φ (p k) q).2‖ < r (p k) := by
    intro k
    have hkU := hK'U _ (hmem k)
    have hct : ContinuousAt (Φ (p k)) k.1.2 :=
      ((hΦ (p k)).contDiffAt ((hUo _).mem_nhds hkU)).continuousAt
    have ho : IsOpen {v : E2 × E2 | v.1 ∈ interior (A.K (p k)) ∧ v.2 ∈ interior (A.K (p k)) ∧
        ‖v.1 - v.2‖ < r (p k)} :=
      (isOpen_interior.preimage continuous_fst).inter ((isOpen_interior.preimage continuous_snd).inter
        (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const))
    filter_upwards [(hUo _).mem_nhds hkU, hct (ho.mem_nhds ⟨h3 k, h4 k, h5 k⟩)] with q hq hq'
    exact ⟨(extChartAt (𝓡 2) (A.pt (p k))).left_inv hq.1.2,
      (extChartAt (𝓡 2) (A.pt (p k))).left_inv hq.2.2, interior_subset hq'.1,
      interior_subset hq'.2.1, hq'.2.2⟩
  refine ⟨fun k ↦ normalCoordChart (β k.1.1) (A.pt (p k)) ∘ Φ (p k), fun k ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · filter_upwards [hloc k] with q hq
    have := hd (p k) k.1.1 _ hq.2.2.1 _ hq.2.2.2.1 hq.2.2.2.2
    rw [hq.1, hq.2.1] at this
    exact this
  · refine WMap.of_fintype (fun k ↦ hl _) p fun q ↦ ?_
    have hg := (hZ q).comp_index fun k : {k // p k = q} ↦ k.1.1.1
    have := hg.comp (fun k ↦ hl _) (hΦW q) (hmaps q)
    refine this.congr fun k v _ ↦ Eventually.of_forall fun v' ↦ ?_
    simp only [Function.comp_apply]
    rw [k.2]
  · refine WBd.of_fintype (fun k ↦ hl _) p fun q ↦ ?_
    have hg := (hU q j hj).comp_index fun k : {k // p k = q} ↦ k.1.1.1
    have := hg.comp (fun k ↦ hl _) (hΦW q) (hmaps q)
    refine this.congr fun k v hv ↦ ?_
    rw [mem_singleton_iff] at hv
    subst hv
    filter_upwards [hloc k.1] with v' hv'
    have h' := hv'.1
    have h'' := hv'.2.1
    rw [k.2] at h' h''
    simp only [Function.comp_apply, inCharts₂]
    rw [h', h'']

end HearSurface
