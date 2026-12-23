module

public import Solution.HearSurface.Perimeters
public import Solution.HearSurface.CountableCover
public import Solution.HearSurface.Reduction.Topology
public import Solution.HearSurface.Reduction.Spectrum
public import Solution.HearSurface.Reduction.Conformal

/-!
# §1 Reduction to an isometry criterion

Lemma 2 (countable cover), Lemma 5 (closed exceptional sets), Lemma 6 (selection of an
isospectral pair) and the proof of items 1 and 2 of the main theorem (§1.6). Proposition 1 is in
`Solution.HearSurface.Perimeters`, Lemmas 3 and 4 in `Solution.HearSurface.HeatInvariants`.

Deviations from the paper:

* The continuity of the eigenvalues (min–max) used in item 1 of Lemma 5 is stated separately as
  `isospectral_of_tendsto`. It is proved in `Solution.HearSurface.Reduction.Spectrum` from the
  continuity of each eigenvalue in the metric.
* `k`-separation is defined for every natural number `k`; the results that need `0 < k` assume
  it (`not_isometric_of_isSeparated`).
* Isometric partners are isospectral (`Isometric.isospectral`, Myers–Steenrod): item 3 of Lemma 5
  uses this to transport an isospectral partner to its isometric copy in a comparison class.

Helper modules: `Reduction.Topology` (metrizability and second countability of `Met(Y)`),
`Reduction.Distance` (the Riemannian distance and `Isometric`), `Reduction.Comparison` (uniform
comparison of nearby metrics), `Reduction.Conformal` (the Baire property of a conformal class),
`Reduction.Spectrum` (continuity of the spectrum).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-! ### §1.2 A countable cover -/

/-- **Lemma 2** (countable cover). -/
theorem lemma2_countable_cover :
    ∃ cover : ℕ → Σ S : Surf, ComparisonData S,
      ∀ (Z : Type) [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z]
        [IsClosedSurface Z] (b : Metric Z),
        ∃ (n : ℕ) (γ : Metric (cover n).1), γ ∈ (cover n).2.carrier ∧ Isometric b γ := by
  exact lemma2_countable_cover'

/-! ### §1.4 Closed exceptional sets -/

/-- Continuity of the spectrum (min–max): limits of isospectral pairs are isospectral. -/
theorem isospectral_of_tendsto {g : ℕ → Metric X} {γ : ℕ → Metric Y} {gl : Metric X}
    {γl : Metric Y} (hg : Tendsto g atTop (𝓝 gl)) (hγ : Tendsto γ atTop (𝓝 γl))
    (h : ∀ i, Isospectral (g i) (γ i)) : Isospectral gl γl :=
  isospectral_of_tendsto' hg hγ h

/-- Separation is closed: limits of `k`-separated pairs are `k`-separated. -/
theorem isSeparated_of_tendsto {k : ℕ} {g : ℕ → Metric X} {γ : ℕ → Metric Y} {gl : Metric X}
    {γl : Metric Y} (hg : Tendsto g atTop (𝓝 gl)) (hγ : Tendsto γ atTop (𝓝 γl))
    (h : ∀ i, IsSeparated k (g i) (γ i)) : IsSeparated k gl γl := by
  rintro ⟨f, L, hL, hf, hf'⟩
  set L' := max L 0
  have hL' : L' < 1 + 1 / (k : ℝ) := max_lt hL (by positivity)
  -- A factor `c > 1` with `c * c * L'` still below `1 + 1/k`.
  have hlim : Tendsto (fun c : ℝ ↦ c * c * L') (𝓝[>] 1) (𝓝 (1 * 1 * L')) :=
    ((continuous_id.mul continuous_id).mul continuous_const).tendsto 1 |>.mono_left
      nhdsWithin_le_nhds
  rw [one_mul, one_mul] at hlim
  obtain ⟨c, hcL, hc⟩ := ((hlim.eventually (gt_mem_nhds hL')).and self_mem_nhdsWithin).exists
  have hc0 : 0 ≤ c := zero_le_one.trans (le_of_lt hc)
  obtain ⟨i, hgi, hγi⟩ := ((eventually_gdist_le hg hc).and (eventually_gdist_le hγ hc)).exists
  refine h i ⟨f, c * c * L', hcL, fun x x' ↦ ?_, fun y y' ↦ ?_⟩
  · calc gdist (γ i) (f x) (f x') ≤ c * gdist γl (f x) (f x') := (hγi _ _).1
      _ ≤ c * (L' * gdist gl x x') := by
        gcongr
        exact (hf x x').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (gdist_nonneg _ _ _))
      _ ≤ c * (L' * (c * gdist (g i) x x')) := by
        gcongr
        exact (hgi _ _).2
      _ = c * c * L' * gdist (g i) x x' := by ring
  · calc gdist (g i) (f.symm y) (f.symm y') ≤ c * gdist gl (f.symm y) (f.symm y') := (hgi _ _).1
      _ ≤ c * (L' * gdist γl y y') := by
        gcongr
        exact (hf' y y').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (gdist_nonneg _ _ _))
      _ ≤ c * (L' * (c * gdist (γ i) y y')) := by
        gcongr
        exact (hγi _ _).2
      _ = c * c * L' * gdist (γ i) y y' := by ring

/-- A limit of maps whose distortion of distances tends to `1` does not increase distances. -/
private theorem gdist_le_of_approx {g : Metric X} {γ : Metric Y} {F : X → Y} {x x' : X}
    (h : ∀ ε > 0, ∃ (y y' : Y) (L : ℝ), L ≤ 1 + ε ∧ gdist γ y y' ≤ L * gdist g x x' ∧
      gdist γ y (F x) < ε ∧ gdist γ y' (F x') < ε) :
    gdist γ (F x) (F x') ≤ gdist g x x' := by
  set d := gdist g x x'
  have hd : 0 ≤ d := gdist_nonneg _ _ _
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨y, y', L, hL, hyy, hy, hy'⟩ := h (δ / (2 + d)) (by positivity)
  have hLd : L * d ≤ (1 + δ / (2 + d)) * d := mul_le_mul_of_nonneg_right hL hd
  have he : d + δ / (2 + d) * (2 + d) = d + δ := by field_simp
  calc gdist γ (F x) (F x') ≤ gdist γ (F x) y + gdist γ y y' + gdist γ y' (F x') :=
        (gdist_triangle _ _ y' _).trans (add_le_add_left (gdist_triangle _ _ _ _) _)
    _ ≤ δ / (2 + d) + (1 + δ / (2 + d)) * d + δ / (2 + d) := by
        rw [gdist_comm γ (F x)]
        gcongr
        exact hyy.trans hLd
    _ = d + δ / (2 + d) * (2 + d) := by ring
    _ = d + δ := he

/-- Two points at distance at most `3 ε` for every `ε > 0` are equal. -/
private theorem eq_of_gdist_le {g : Metric X} {x x' : X} (h : ∀ ε > 0, gdist g x x' ≤ 3 * ε) :
    x = x' := by
  refine (gdist_eq_zero (g := g)).1
    (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (gdist_nonneg _ _ _))
  have := h (δ / 3) (by positivity)
  linarith

/-- Nonisometric closed connected surfaces are `k`-separated for some `k`. -/
theorem exists_isSeparated_of_not_isometric {g : Metric X} {γ : Metric Y}
    (h : ¬ Isometric g γ) : ∃ k, 0 < k ∧ IsSeparated k g γ := by
  by_contra hns
  push Not at hns
  have hex (k : ℕ) := not_not.1 (hns (k + 1) k.succ_pos)
  choose f L hL hf hf' using hex
  -- A cluster point `(F, G)` of the maps and their inverses, for pointwise convergence.
  let u : ℕ → (X → Y) × (Y → X) := fun k ↦ (f k, (f k).symm)
  obtain ⟨⟨F, G⟩, -, hFG⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := u)
    (by simp)
  have hfr {S : Set ((X → Y) × (Y → X))} (hS : S ∈ 𝓝 (F, G)) {ε : ℝ} (hε : 0 < ε) :
      ∃ k, u k ∈ S ∧ L k ≤ 1 + ε := by
    have h2 : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ε :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
    obtain ⟨k, hk, hk'⟩ := ((hFG.frequently hS).and_eventually h2).exists
    refine ⟨k, hk, (hL k).le.trans ?_⟩
    push_cast at hk' ⊢
    linarith
  have hL2 (k : ℕ) : L k ≤ 2 := by
    have := hL k
    have : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_pos k
    linarith
  have hn1 (x : X) {ε : ℝ} (hε : 0 < ε) :
      {p : (X → Y) × (Y → X) | gdist γ (p.1 x) (F x) < ε} ∈ 𝓝 (F, G) := by
    refine (isOpen_lt ?_ continuous_const).mem_nhds (by simpa [gdist_self] using hε)
    have hc : Continuous fun p : (X → Y) × (Y → X) ↦ (p.1 x, F x) :=
      ((continuous_apply x).comp continuous_fst).prodMk continuous_const
    exact (continuous_gdist γ).comp hc
  have hn2 (y : Y) {ε : ℝ} (hε : 0 < ε) :
      {p : (X → Y) × (Y → X) | gdist g (p.2 y) (G y) < ε} ∈ 𝓝 (F, G) := by
    refine (isOpen_lt ?_ continuous_const).mem_nhds (by simpa [gdist_self] using hε)
    have hc : Continuous fun p : (X → Y) × (Y → X) ↦ (p.2 y, G y) :=
      ((continuous_apply y).comp continuous_snd).prodMk continuous_const
    exact (continuous_gdist g).comp hc
  -- `F` and `G` do not increase distances.
  have hF (x x' : X) : gdist γ (F x) (F x') ≤ gdist g x x' := by
    refine gdist_le_of_approx fun ε hε ↦ ?_
    obtain ⟨k, hk, hLk⟩ := hfr (inter_mem (hn1 x hε) (hn1 x' hε)) hε
    exact ⟨f k x, f k x', L k, hLk, hf k x x', hk.1, hk.2⟩
  have hG (y y' : Y) : gdist g (G y) (G y') ≤ gdist γ y y' := by
    refine gdist_le_of_approx fun ε hε ↦ ?_
    obtain ⟨k, hk, hLk⟩ := hfr (inter_mem (hn2 y hε) (hn2 y' hε)) hε
    exact ⟨(f k).symm y, (f k).symm y', L k, hLk, hf' k y y', hk.1, hk.2⟩
  -- `F` and `G` are mutually inverse.
  have hGF (x : X) : G (F x) = x := by
    refine (eq_of_gdist_le (g := g) fun ε hε ↦ ?_)
    obtain ⟨k, hk, -⟩ := hfr (inter_mem (hn1 x hε) (hn2 (F x) hε)) hε
    have h1 := hf' k (F x) (f k x)
    rw [Homeomorph.symm_apply_apply] at h1
    have h2 : L k * gdist γ (F x) (f k x) ≤ 2 * ε := by
      rw [gdist_comm]
      have hd : gdist γ (f k x) (F x) < ε := hk.1
      calc L k * gdist γ (f k x) (F x) ≤ max (L k) 0 * gdist γ (f k x) (F x) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (gdist_nonneg _ _ _)
        _ ≤ 2 * ε := mul_le_mul (max_le (hL2 k) zero_le_two) hd.le (gdist_nonneg _ _ _)
            zero_le_two
    calc gdist g (G (F x)) x ≤ gdist g (G (F x)) ((f k).symm (F x)) +
          gdist g ((f k).symm (F x)) x := gdist_triangle _ _ _ _
      _ ≤ ε + 2 * ε := by
          rw [gdist_comm g (G (F x))]
          exact add_le_add hk.2.le (h1.trans h2)
      _ = 3 * ε := by ring
  have hFG' (y : Y) : F (G y) = y := by
    refine (eq_of_gdist_le (g := γ) fun ε hε ↦ ?_)
    obtain ⟨k, hk, -⟩ := hfr (inter_mem (hn2 y hε) (hn1 (G y) hε)) hε
    have h1 := hf k (G y) ((f k).symm y)
    rw [Homeomorph.apply_symm_apply] at h1
    have h2 : L k * gdist g (G y) ((f k).symm y) ≤ 2 * ε := by
      rw [gdist_comm]
      have hd : gdist g ((f k).symm y) (G y) < ε := hk.1
      calc L k * gdist g ((f k).symm y) (G y) ≤ max (L k) 0 * gdist g ((f k).symm y) (G y) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (gdist_nonneg _ _ _)
        _ ≤ 2 * ε := mul_le_mul (max_le (hL2 k) zero_le_two) hd.le (gdist_nonneg _ _ _)
            zero_le_two
    calc gdist γ (F (G y)) y ≤ gdist γ (F (G y)) (f k (G y)) + gdist γ (f k (G y)) y :=
          gdist_triangle _ _ _ _
      _ ≤ ε + 2 * ε := by
          rw [gdist_comm γ (F (G y))]
          exact add_le_add hk.2.le (h1.trans h2)
      _ = 3 * ε := by ring
  refine h (isometric_iff_gdist.2 ⟨⟨F, G, hGF, hFG'⟩, fun x x' ↦ le_antisymm (hF x x') ?_⟩)
  calc gdist g x x' = gdist g (G (F x)) (G (F x')) := by rw [hGF, hGF]
    _ ≤ gdist γ (F x) (F x') := hG _ _

/-- `k`-separated surfaces are not isometric, for `0 < k`. -/
theorem not_isometric_of_isSeparated {k : ℕ} (hk : 0 < k) {g : Metric X} {γ : Metric Y}
    (h : IsSeparated k g γ) : ¬ Isometric g γ := by
  intro hi
  obtain ⟨e, he⟩ := isometric_iff_gdist.1 hi
  have hc : Continuous e := continuous_of_gdist_le (L := 1) fun x x' ↦ by rw [he, one_mul]
  have hc' : Continuous e.symm := continuous_of_gdist_le (g := γ) (b := g) (L := 1)
    fun y y' ↦ by rw [← he, e.apply_symm_apply, e.apply_symm_apply, one_mul]
  refine h ⟨⟨e, hc, hc'⟩, 1, ?_, fun x x' ↦ ?_, fun y y' ↦ ?_⟩
  · have : (0 : ℝ) < 1 / k := by positivity
    linarith
  · simp only [Homeomorph.homeomorph_mk_coe, he, one_mul, le_refl]
  · simp only [Homeomorph.homeomorph_mk_coe_symm, one_mul]
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]

/-- **Lemma 5**, item 1: `E(B)` is closed for closed `B`. -/
theorem lemma5_isClosed (G : ComparisonData Y) (k : ℕ) {B : Set (Metric Y)}
    (hB : IsClosed B) : IsClosed (exceptional X G k B) := by
  have := metrizableSpace_metric (Y := X)
  refine IsSeqClosed.isClosed fun g gl hgE hg ↦ ?_
  choose γ hγ hiso hsep using hgE
  -- The heat invariants of the partners are those of `g i`, which converge.
  have hbdd (m : ℕ) : BddAbove (range fun i ↦ |heatInvariant m (γ i)|) := by
    have hc := ((lemma3_heat_expansion (X := X)).2.2 m).abs.tendsto gl |>.comp hg
    refine (hc.bddAbove_range).mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i, by simp [(hiso i).heatInvariant_eq]⟩
  obtain ⟨γl, hγl, φ, hφ, hγφ⟩ := lemma4_compactness G γ (fun i ↦ (hγ i).2) hbdd
  have hgφ : Tendsto (g ∘ φ) atTop (𝓝 gl) := hg.comp hφ.tendsto_atTop
  refine ⟨γl, ⟨hB.mem_of_tendsto hγφ (Eventually.of_forall fun i ↦ (hγ (φ i)).1), hγl⟩,
    isospectral_of_tendsto hgφ hγφ fun i ↦ hiso (φ i),
    isSeparated_of_tendsto hgφ hγφ fun i ↦ hsep (φ i)⟩

/-- **Lemma 5**, item 3: for a countable cover, the undetermined metrics are the union of the
exceptional sets. -/
theorem lemma5_undetermined_eq (cover : ℕ → Σ S : Surf, ComparisonData S)
    (hcover : ∀ (Z : Type) [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z]
        [IsClosedSurface Z] (b : Metric Z),
        ∃ (n : ℕ) (γ : Metric (cover n).1), γ ∈ (cover n).2.carrier ∧ Isometric b γ) :
    {g : Metric X | IsDetermined g}ᶜ =
      ⋃ n, ⋃ k ∈ {k : ℕ | 0 < k}, exceptional X (cover n).2 k univ := by
  ext g
  simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · intro hg
    simp only [IsDetermined, not_forall] at hg
    obtain ⟨Z, _, _, _, b, hiso, hni⟩ := hg
    obtain ⟨n, γ, hγ, hbγ⟩ := hcover Z b
    obtain ⟨k, hk, hsep⟩ := exists_isSeparated_of_not_isometric
      fun h : Isometric g γ ↦ hni (h.trans hbγ.symm)
    exact ⟨n, k, hk, γ, ⟨mem_univ _, hγ⟩, fun lam ↦ (hiso lam).trans (hbγ.isospectral lam), hsep⟩
  · rintro ⟨n, k, hk, γ, ⟨-, -⟩, hiso, hsep⟩ hdet
    exact not_isometric_of_isSeparated hk hsep (hdet _ γ hiso)

/-! ### §1.5 Choosing one limiting partner -/

/-- The conformal class is a Baire space. -/
theorem baireSpace_conformalClass (g₀ : Metric X) : BaireSpace g₀.conformalClass :=
  baireSpace_conformalClass' g₀

/-- The `C^∞` topology on `Met(Y)` is second countable. -/
theorem secondCountable_metric : SecondCountableTopology (Metric Y) :=
  secondCountable_regular_metric.1

/-- The `C^∞` topology on `Met(Y)` is metrizable. -/
theorem metrizable_metric : TopologicalSpace.MetrizableSpace (Metric Y) :=
  metrizableSpace_metric

/-- **Lemma 6** (selection of an isospectral pair). -/
theorem lemma6_selection (g₀ : Metric X) (G : ComparisonData Y) {k : ℕ}
    {O : Set (Metric X)} (hO : IsOpen ((↑) ⁻¹' O : Set g₀.conformalClass))
    (hOsub : O ⊆ g₀.conformalClass) (hne : O.Nonempty)
    (hE : O ⊆ exceptional X G k univ) :
    ∃ g ∈ O, ∃ b ∈ G.carrier, Isospectral g b ∧ IsSeparated k g b ∧
      ∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝[g₀.conformalClass] g, U ∩ g₀.conformalClass ⊆ O ∧
        ∀ g' ∈ U ∩ g₀.conformalClass, ∃ γ ∈ V ∩ G.carrier,
          Isospectral g' γ ∧ IsSeparated k g' γ := by
  set C := g₀.conformalClass
  have : BaireSpace C := baireSpace_conformalClass g₀
  have : TopologicalSpace.MetrizableSpace (Metric Y) := metrizable_metric
  have : SecondCountableTopology (Metric Y) := secondCountable_metric
  -- The closures of the sets of a countable basis.
  obtain ⟨bs, hbsc, -, hbs⟩ := TopologicalSpace.exists_countable_basis (Metric Y)
  let E' : Set (Metric Y) → Set C := fun B ↦ (↑) ⁻¹' exceptional X G k B
  have hE'c : ∀ B ∈ closure '' bs, IsClosed (E' B) := by
    rintro _ ⟨t, -, rfl⟩
    exact (lemma5_isClosed G k isClosed_closure).preimage continuous_subtypeVal
  -- A metric of `O` outside the frontiers of all the sets `E' B`.
  have hd : Dense (⋂ B ∈ closure '' bs, (frontier (E' B))ᶜ) :=
    dense_biInter_of_isOpen (fun B _ ↦ isClosed_frontier.isOpen_compl) (hbsc.image _)
      fun B hB ↦ by
        rw [← interior_eq_empty_iff_dense_compl]
        exact interior_frontier (hE'c B hB)
  obtain ⟨g, hgO, hgF⟩ := hd.inter_open_nonempty _ hO (by
    obtain ⟨g, hg⟩ := hne
    exact ⟨⟨g, hOsub hg⟩, hg⟩)
  obtain ⟨b, ⟨-, hb⟩, hiso, hsep⟩ := hE hgO
  refine ⟨g, hgO, b, hb, hiso, hsep, fun V hV ↦ ?_⟩
  obtain ⟨W, hW, hWc, hWV⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨t, ht, hbt, htW⟩ := hbs.mem_nhds_iff.1 hW
  have hB : closure t ∈ closure '' bs := ⟨t, ht, rfl⟩
  have hgB : g ∈ E' (closure t) := ⟨b, ⟨subset_closure hbt, hb⟩, hiso, hsep⟩
  have hgi : g ∈ interior (E' (closure t)) := by
    have := mem_iInter₂.1 hgF _ hB
    rw [frontier, (hE'c _ hB).closure_eq] at this
    by_contra h
    exact this ⟨hgB, h⟩
  obtain ⟨U, hUo, hU⟩ := isOpen_induced_iff.1 (isOpen_interior.inter hO)
  have hgU : (g : Metric X) ∈ U := by
    have : g ∈ (↑) ⁻¹' U := hU ▸ ⟨hgi, hgO⟩
    exact this
  have hmem {g' : Metric X} (hg' : g' ∈ U ∩ C) :
      g' ∈ O ∧ (⟨g', hg'.2⟩ : C) ∈ E' (closure t) := by
    have : (⟨g', hg'.2⟩ : C) ∈ (↑) ⁻¹' U := hg'.1
    rw [hU] at this
    exact ⟨this.2, interior_subset this.1⟩
  refine ⟨U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hgU), fun g' hg' ↦ (hmem hg').1,
    fun g' hg' ↦ ?_⟩
  obtain ⟨γ, ⟨hγt, hγ⟩, hγiso, hγsep⟩ := (hmem hg').2
  exact ⟨γ, ⟨hWV (hWc.closure_subset_iff.2 htW hγt), hγ⟩, hγiso, hγsep⟩

/-! ### §1.6 Proof of the main theorem -/

/-- The `G_δ` assertion of item 1. -/
theorem isGδ_determined : IsGδ {g : Metric X | IsDetermined g} := by
  obtain ⟨cover, hcover⟩ := lemma2_countable_cover
  have h := lemma5_undetermined_eq (X := X) cover hcover
  rw [← compl_compl {g : Metric X | IsDetermined g}, h, compl_iUnion]
  refine IsGδ.iInter fun n ↦ ?_
  simp only [compl_iUnion]
  refine IsGδ.iInter fun k ↦ IsGδ.iInter fun _ ↦ ?_
  exact (lemma5_isClosed (cover n).2 k isClosed_univ).isOpen_compl.isGδ

/-- Density in a conformal class, item 2. -/
theorem conformalClass_subset_closure_determined (g₀ : Metric X) :
    g₀.conformalClass ⊆ closure (g₀.conformalClass ∩ {g : Metric X | IsDetermined g}) := by
  obtain ⟨cover, hcover⟩ := lemma2_countable_cover
  have hund := lemma5_undetermined_eq (X := X) cover hcover
  set C := g₀.conformalClass
  have := baireSpace_conformalClass g₀
  -- The exceptional sets, as subsets of the conformal class.
  let F : ℕ → ℕ → Set C := fun n k ↦ (↑) ⁻¹' exceptional X (cover n).2 k univ
  have hFc (n k) : IsClosed (F n k) :=
    (lemma5_isClosed (cover n).2 k isClosed_univ).preimage continuous_subtypeVal
  -- Each of them has empty interior, by Lemma 6 and Proposition 1.
  have hFi (n k) (hk : 0 < k) : interior (F n k) = ∅ := by
    by_contra hne
    obtain ⟨g₁, hg₁⟩ := ne_empty_iff_nonempty.1 hne
    have hO : IsOpen ((↑) ⁻¹' ((↑) '' interior (F n k) : Set (Metric X)) : Set C) := by
      rw [Subtype.val_injective.preimage_image]
      exact isOpen_interior
    obtain ⟨g, hgO, b, hb, hiso, hsep, hV⟩ := lemma6_selection g₀ (cover n).2 hO
      (by rintro _ ⟨g', -, rfl⟩; exact g'.2) ⟨g₁, g₁, hg₁, rfl⟩
      (by rintro _ ⟨g', hg', rfl⟩; exact interior_subset (s := F n k) hg')
    obtain ⟨g', -, rfl⟩ := hgO
    have hC : (g' : Metric X).conformalClass = C :=
      (ContMDiffRiemannianMetric.conformalClass_eq_conformalClass_iff).2
        (ContMDiffRiemannianMetric.mem_conformalClass_comm.1 g'.2)
    refine not_isometric_of_isSeparated hk hsep
      (prop1_isometry_criterion hiso (cover n).2 hb fun V hVb ↦ ?_)
    obtain ⟨U, hU, -, hU'⟩ := hV V hVb
    rw [hC]
    exact ⟨U, hU, fun g'' hg'' ↦ (hU' g'' hg'').imp fun γ hγ ↦ ⟨hγ.1, hγ.2.1⟩⟩
  -- The determined metrics of the class are the intersection of the complements.
  have hD : ((↑) ⁻¹' {g : Metric X | IsDetermined g} : Set C) =
      ⋂ p ∈ {p : ℕ × ℕ | 0 < p.2}, (F p.1 p.2)ᶜ := by
    ext g
    have := congrArg (fun s : Set (Metric X) ↦ (g : Metric X) ∈ s) hund
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop, eq_iff_iff] at this
    simp only [mem_preimage, mem_ofPred_eq, mem_iInter, mem_compl_iff, F]
    constructor
    · intro h p hp hE
      exact (this.2 ⟨p.1, p.2, hp, hE⟩) h
    · intro h
      by_contra hnd
      obtain ⟨n, k, hk, hE⟩ := this.1 hnd
      exact h (n, k) hk hE
  have hdense : Dense ((↑) ⁻¹' {g : Metric X | IsDetermined g} : Set C) := by
    rw [hD]
    refine dense_biInter_of_isOpen (fun (p : ℕ × ℕ) _ ↦ (hFc p.1 p.2).isOpen_compl)
      (to_countable _) fun p hp ↦ ?_
    rw [← interior_eq_empty_iff_dense_compl]
    exact hFi p.1 p.2 hp
  intro g hg
  have h := hdense.closure_eq ▸ mem_univ (⟨g, hg⟩ : C)
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe] at h
  exact h

/-- Density in the full space, item 1. -/
theorem dense_determined : Dense {g : Metric X | IsDetermined g} := fun g ↦
  closure_mono inter_subset_right
    (conformalClass_subset_closure_determined g g.self_mem_conformalClass)

end

end HearSurface
