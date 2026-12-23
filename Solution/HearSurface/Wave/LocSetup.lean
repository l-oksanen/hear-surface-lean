module

public import Solution.HearSurface.Wave.Cutoffs

/-!
# The choice of the cutoffs in Lemma 38

* `wavePathData`: the data of the integral of a closed path with the factor `1 - ζ(x) ∏ ν(t_j)`.
* `WaveAtlas.exists_waveCutoffs`: the cutoffs `ζ₂, ζ₃, ν` with item 1 of Lemma 38. The integrals with the
  factors `1 - ζ₂ ∏ ν` and `1 - ζ₃ ∏ ν` have no stationary points for the metrics of a `C²`
  neighborhood.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The factor `1 - ζ(x) ∏ ν(t_j)`. -/
def offCut {n : ℕ} (ζ : (Fin n → S) → ℝ) (ν : ℝ → ℝ) (x : Fin n → S) (t : Fin n → ℝ) : ℝ :=
  1 - ζ x * ∏ j, ν (t j)

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] in
theorem offCut_mem_Icc {n : ℕ} {ζ : (Fin n → S) → ℝ} {ν : ℝ → ℝ} (hζ : ∀ x, ζ x ∈ Icc (0 : ℝ) 1)
    (hν : ∀ s, ν s ∈ Icc (0 : ℝ) 1) (x : Fin n → S) (t : Fin n → ℝ) :
    offCut ζ ν x t ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ ∏ j, ν (t j) := Finset.prod_nonneg fun j _ ↦ (hν _).1
  have h2 : ∏ j, ν (t j) ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ (hν _).1) fun j _ ↦ (hν _).2
  have h3 := mul_nonneg (hζ x).1 h1
  have h4 : ζ x * ∏ j, ν (t j) ≤ 1 := by nlinarith [(hζ x).1, (hζ x).2]
  rw [offCut]
  constructor <;> linarith

/-- The vertices of a closed path of at most seven short edges lie near the first vertex. -/
theorem gdist_lt_of_edges {n : ℕ} [NeZero n] (hn : n ≤ 7) {r₀ : ℝ} (hr₀ : 0 < r₀) (g : Metric S)
    (x : Fin n → S) (h : ∀ j, gdist g (x j) (x (prevIdx j)) < r₀) (j : Fin n) :
    gdist g (x 0) (x j) < 7 * r₀ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  have key : ∀ k : ℕ, ∀ hk : k < m + 1, gdist g (x 0) (x ⟨k, hk⟩) ≤ k * r₀ := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := h ⟨k + 1, hk⟩
      have h3 : prevIdx (⟨k + 1, hk⟩ : Fin (m + 1)) = ⟨k, by omega⟩ := by
        rw [prevIdx_eq_sub]
        ext
        rw [Fin.val_sub_one_of_ne_zero (by simp [Fin.ext_iff])]
        simp
      rw [h3, gdist_comm] at h2
      have h4 := gdist_triangle g (x 0) (x ⟨k, by omega⟩) (x ⟨k + 1, hk⟩)
      push_cast
      linarith
  have h1 := key j.1 j.2
  have h2 : ((j : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (by omega : (j : ℕ) ≤ 6)
  nlinarith

section Data

variable {β₀ : Metric S} (A : WaveAtlas β₀) {n : ℕ} [NeZero n] (hn : n ≤ 7) (J : Finset (Fin n))
  (b : Fin n → ℝ) {T : ℝ} (hT : 0 < T) (hT1 : 2 * T ≤ 1) {χ : ℝ → ℝ} (hχ : IsTimeCutoff T χ)
  {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) {Ξ : ℝ → ℝ} (hΞ : IsInternalCutoff Ξ)
  {ζ : (Fin n → S) → ℝ} (hζ : ContMDiff (powModel n) 𝓘(ℝ) ∞ ζ) (hζ1 : ∀ x, ζ x ∈ Icc (0 : ℝ) 1)
  {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν) (hν1 : ∀ s, ν s ∈ Icc (0 : ℝ) 1)

/-- **The data of the integral of a closed path** with the factor `1 - ζ(x) ∏ ν(t_j)`. -/
def wavePathData : PathData A n where
  pr := prevIdx
  J := J
  T := T
  M := 7
  r₁ := (max hψ.2.2.choose (A.r₀ / 2) + A.r₀) / 2
  χ := χ
  G x t := (offCut ζ ν x t : ℂ)
  W := (interior {q : (Fin n → S) × (Fin n → ℝ) | offCut ζ ν q.1 q.2 = 0})ᶜ
  ψ := ψ
  Ξ := Ξ
  b := b
  pr_near := fun g x h ↦ gdist_lt_of_edges hn A.pos g x h
  T_pos := hT
  M_pos := by norm_num
  M_ge := by norm_num
  T_lt := by linarith
  r₁_lt := by
    have h1 := hψ.2.2.choose_spec.1
    have h2 : max hψ.2.2.choose (A.r₀ / 2) < A.r₀ := max_lt h1 (by linarith [A.pos])
    linarith
  smooth_χ := hχ.smooth
  tsupport_χ := hχ.tsupport_subset.trans Ioo_subset_Icc_self
  continuous_G := by
    have h1 := hζ.continuous
    have h2 := hν.continuous
    unfold offCut
    fun_prop
  smooth_G := fun p ↦ by
    have h1 := contDiffOn_chart_cutoff hζ p
    have h2 : ContDiff ℝ ∞ fun q : (Fin n → E2) × (Fin n → ℝ) ↦ ∏ j, ν (q.2 j) :=
      contDiff_prod fun j _ ↦ hν.comp (by fun_prop)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.sub (h1.mul h2.contDiffOn))
  norm_G := fun x t ↦ by
    obtain ⟨h1, h2⟩ := offCut_mem_Icc hζ1 hν1 x t
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
    exact h2
  isClosed_W := isOpen_interior.isClosed_compl
  G_eq_zero := fun x t h ↦ by
    have h1 := interior_subset (not_not.1 h)
    simp only [mem_ofPred_eq] at h1
    rw [h1, Complex.ofReal_zero]
  cutoff_ψ := hψ
  ψ_eq_zero := by
    refine ⟨hψ.2.2.choose, ?_, hψ.2.2.choose_spec.2⟩
    have h1 := hψ.2.2.choose_spec.1
    have h2 := le_max_left hψ.2.2.choose (A.r₀ / 2)
    linarith
  smooth_Ξ := hΞ.smooth
  Ξ_eq_zero := hΞ.eq_zero

/-- The further factor vanishes near the paths where `ζ` and `ν` equal one. -/
theorem notMem_W {x : Fin n → S} {t : Fin n → ℝ} (h1 : ∀ᶠ y in 𝓝 x, ζ y = 1)
    (h2 : ∀ j, ∀ᶠ s in 𝓝 (t j), ν s = 1) :
    (x, t) ∉ (wavePathData A hn J b hT hT1 hχ hψ hΞ hζ hζ1 hν hν1).W := by
  refine not_not.2 (mem_interior_iff_mem_nhds.2 ?_)
  have h3 : ∀ᶠ q : (Fin n → S) × (Fin n → ℝ) in 𝓝 (x, t), ζ q.1 = 1 :=
    (continuous_fst.tendsto (x, t)).eventually h1
  have h4 : ∀ᶠ q : (Fin n → S) × (Fin n → ℝ) in 𝓝 (x, t), ∀ j, ν (q.2 j) = 1 :=
    eventually_all.2 fun j ↦ ((by fun_prop : Continuous fun q : (Fin n → S) × (Fin n → ℝ) ↦
      q.2 j).tendsto (x, t)).eventually (h2 j)
  filter_upwards [h3, h4] with q g3 g4
  simp [offCut, g3, g4]

/-- The cutoff `ζ` equals one near the paths where the further factor vanishes. -/
theorem eventually_eq_one_of_notMem_W {x : Fin n → S} {t : Fin n → ℝ}
    (h : (x, t) ∉ (wavePathData A hn J b hT hT1 hχ hψ hΞ hζ hζ1 hν hν1).W) :
    ∀ᶠ y in 𝓝 x, ζ y = 1 := by
  have h1 : ∀ᶠ q : (Fin n → S) × (Fin n → ℝ) in 𝓝 (x, t), offCut ζ ν q.1 q.2 = 0 :=
    mem_interior_iff_mem_nhds.1 (not_not.1 h)
  have h2 : ∀ᶠ y in 𝓝 x, offCut ζ ν y t = 0 :=
    ((by fun_prop : Continuous fun y : Fin n → S ↦ (y, t)).tendsto x).eventually h1
  filter_upwards [h2] with y hy
  have h3 : ∏ j, ν (t j) ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ (hν1 _).1) fun j _ ↦ (hν1 _).2
  have h4 : 0 ≤ ∏ j, ν (t j) := Finset.prod_nonneg fun j _ ↦ (hν1 _).1
  rw [offCut] at hy
  refine le_antisymm (hζ1 y).2 ?_
  nlinarith [(hζ1 y).1, (hζ1 y).2]

end Data

set_option maxHeartbeats 800000 in
/-- **The cutoffs of Lemma 38** (item 1), with integrals without stationary points off the
cutoffs. -/
theorem WaveAtlas.exists_waveCutoffs {β₀ : Metric S} (A : WaveAtlas β₀) (wt : WaveTest)
    (hT : 2 * wt.T < A.r₀ / 2) (hT1 : 2 * wt.T ≤ 1) {χ : ℝ → ℝ} (hχ : IsTimeCutoff wt.T χ)
    {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) {Ξ : ℝ → ℝ} (hΞ : IsInternalCutoff Ξ) :
    ∃ (ζ₂ : (Fin 2 → S) → ℝ) (ζ₃ : (Fin 3 → S) → ℝ) (ν : ℝ → ℝ)
      (h₂ : IsSymmCutoff ζ₂) (h₃ : IsSymmCutoff ζ₃) (hν : ContDiff ℝ ∞ ν)
      (hν1 : ∀ s, ν s ∈ Icc (0 : ℝ) 1), ∃ 𝒱 ∈ 𝓝 β₀, 𝒱 ⊆ A.𝒰 ∧
        IsWaveCutoffs wt (A.r₀ / 2) 𝒱 ζ₂ ζ₃ ν ∧
        (∃ s > (0 : ℝ), ((wavePathData A (by norm_num) ∅ (fun _ ↦ 0) wt.T_pos hT1 hχ hψ hΞ
          h₂.smooth h₂.mem_Icc hν hν1).addB s).IsNonstat 𝒱) ∧
        ∃ s > (0 : ℝ), ((wavePathData A (by norm_num) Finset.univ (fun _ ↦ 1.03) wt.T_pos hT1 hχ hψ
          hΞ h₃.smooth h₃.mem_Icc hν hν1).addB s).IsNonstat 𝒱 := by
  have hA := A.pos
  have hT0 := wt.T_pos
  -- the pairs of points
  set K₂ : Set (Fin 2 → S) := {x | gdist β₀ (x 0) (x 1) ∈ Icc (wt.T / 4) wt.T} with hK₂
  have hK₂c : IsCompact K₂ := by
    have h1 : Continuous fun x : Fin 2 → S ↦ gdist β₀ (x 0) (x 1) :=
      (continuous_gdist β₀).comp (f := fun x : Fin 2 → S ↦ (x 0, x 1)) (by fun_prop)
    exact (isClosed_Icc.preimage h1).isCompact
  have hK₂s : ∀ σ : Equiv.Perm (Fin 2), ∀ x ∈ K₂, x ∘ σ ∈ K₂ := fun σ x hx ↦ by
    have h1 : ∀ σ : Equiv.Perm (Fin 2), (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by decide
    rcases h1 σ with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · simpa [hK₂, e0, e1] using hx
    · simpa [hK₂, e0, e1, gdist_comm β₀ (x 1)] using hx
  obtain ⟨O₂, hO₂, hKO₂, 𝒱₂, h𝒱₂, δ₂, hδ₂, H₂⟩ := exists_quadratic_margins β₀ (ρ := A.r₀ / 2) hK₂c
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨O₂', hOO₂, hO₂', hKO₂', hO₂s⟩ := exists_symm_open hO₂ hKO₂ hK₂s
  obtain ⟨ζ₂, hζ₂, hζ₂O, hζ₂1⟩ := exists_symmCutoff hK₂c hO₂' hKO₂' hK₂s hO₂s
  -- the triangles
  set P₀ : PathData A 3 := wavePathData A (by norm_num) Finset.univ (fun _ ↦ 1.03) hT0 hT1 hχ hψ hΞ
    (ζ := fun _ ↦ 0) contMDiff_const (fun _ ↦ by simp) (ν := fun _ ↦ 0) contDiff_const
    (fun _ ↦ by simp) with hP₀
  have hP₀W : P₀.W = univ := by
    change (interior {q : (Fin 3 → S) × (Fin 3 → ℝ) | offCut (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) q.1 q.2 = 0})ᶜ
      = univ
    have : {q : (Fin 3 → S) × (Fin 3 → ℝ) | offCut (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) q.1 q.2 = 0} = ∅ := by
      ext q; simp [offCut]
    rw [this, interior_empty, compl_empty]
  have hst := P₀.isCompact_statSet rfl rfl hT (fun _ ↦ le_rfl) hP₀W
  set K₃ : Set (Fin 3 → S) := ⋃ σ : Equiv.Perm (Fin 3), (fun x ↦ x ∘ σ) '' P₀.statSet with hK₃
  have hK₃c : IsCompact K₃ := isCompact_iUnion fun σ ↦ hst.image (by fun_prop)
  have hK₃s : ∀ σ : Equiv.Perm (Fin 3), ∀ x ∈ K₃, x ∘ σ ∈ K₃ := fun σ x hx ↦ by
    obtain ⟨τ, y, hy, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨τ * σ, y, hy, rfl⟩
  have hsub : P₀.statSet ⊆ K₃ := fun x hx ↦ mem_iUnion.2 ⟨1, x, hx, rfl⟩
  have hK₃f : ∀ x ∈ K₃, IsShortNondeg β₀ x ∧ ∀ j, edgeLen β₀ x j < A.r₀ / 2 := fun x hx ↦ by
    obtain ⟨τ, y, hy, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨h1, h2, h3⟩ := P₀.statSet_facts rfl rfl hT (fun _ ↦ le_rfl) hy
    refine ⟨h1.comp_perm τ, fun j ↦ ?_⟩
    obtain ⟨i, hi⟩ := edgeLen_comp_perm β₀ y τ j
    change edgeLen β₀ (y ∘ τ) j < _
    rw [hi]
    have h4 : edgeLen β₀ y i ≤ pathLen β₀ y :=
      Finset.single_le_sum (f := fun j ↦ edgeLen β₀ y j) (fun j _ ↦ (h2 j).le) (Finset.mem_univ i)
    change pathLen β₀ y ≤ 2 * wt.T at h3
    linarith
  obtain ⟨O₃, hO₃, hKO₃, 𝒱₃, h𝒱₃, δ₃, hδ₃, H₃⟩ := A.exists_cubic_margins hK₃c hK₃f
  obtain ⟨O₃', hOO₃, hO₃', hKO₃', hO₃s⟩ := exists_symm_open hO₃ hKO₃ hK₃s
  obtain ⟨ζ₃, hζ₃, hζ₃O, hζ₃1⟩ := exists_symmCutoff hK₃c hO₃' hKO₃' hK₃s hO₃s
  -- the time cutoff
  obtain ⟨ν, hν, hν01, hνc, hν0, hν1⟩ := exists_timeCutoff_pos (a := min δ₂ δ₃ / 2) (b := A.r₀ / 2)
    (half_pos (lt_min hδ₂ hδ₃))
  have hνe : ∀ d r : ℝ, r ∈ closure waveR → min δ₂ δ₃ ≤ d → d ≤ A.r₀ / 2 →
      ∀ᶠ s in 𝓝 (d / (2 * r)), ν s = 1 := fun d r hr h1 h2 ↦ by
    have hr0 := half_lt_of_mem_closure_waveR hr
    have hr1 : r ≤ 1 := closure_minimal (fun r hr ↦ (waveR_bounds hr).2.le) isClosed_Iic hr
    have hd : 0 < d := (lt_min hδ₂ hδ₃).trans_le h1
    refine hν1 _ ⟨?_, (div_le_self hd.le (by linarith)).trans h2⟩
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hβ₂ := mem_of_mem_nhds h𝒱₂
  have hβ₃ := mem_of_mem_nhds h𝒱₃
  -- no stationary points
  set P₂ := wavePathData A (by norm_num) ∅ (fun _ ↦ 0) wt.T_pos hT1 hχ hψ hΞ
    hζ₂.smooth hζ₂.mem_Icc hν hν01 with hP₂
  set P₃ := wavePathData A (by norm_num) Finset.univ (fun _ ↦ 1.03) wt.T_pos hT1 hχ hψ hΞ
    hζ₃.smooth hζ₃.mem_Icc hν hν01 with hP₃
  have hN₂ : P₂.IsNonstatAt := P₂.isNonstatAt_quadratic rfl rfl fun x t r hr hx ht ↦ by
    have hxK : x ∈ K₂ := hx
    have h1 := H₂ β₀ hβ₂ x (hKO₂ hxK) 0
    refine notMem_W A _ _ _ _ _ _ _ _ _ _ _ _ (hζ₂1 x hxK) fun j ↦ ?_
    rw [ht j]
    exact hνe _ r hr ((min_le_left _ _).trans h1.1) (by
      have := h1.2
      change gdist β₀ (x 0) (x 1) + δ₂ ≤ _ at this
      linarith)
  have hN₃ : P₃.IsNonstatAt := P₃.isNonstatAt_cubic rfl rfl hT (fun _ ↦ le_rfl) fun x hx r hr t ht ↦ by
    have hxK : x ∈ K₃ := hsub hx
    have h1 := (H₃ β₀ hβ₃ x (hKO₃ hxK)).1
    refine notMem_W A _ _ _ _ _ _ _ _ _ _ _ _ (hζ₃1 x hxK) fun j ↦ ?_
    rw [ht j]
    exact hνe _ r hr ((min_le_right _ _).trans (h1 j).1) (by linarith [(h1 j).2])
  obtain ⟨s₂, hs₂, 𝒲₂, h𝒲₂, h𝒲₂A, hNS₂⟩ := P₂.exists_isNonstat hN₂
  obtain ⟨s₃, hs₃, 𝒲₃, h𝒲₃, h𝒲₃A, hNS₃⟩ := P₃.exists_isNonstat hN₃
  refine ⟨ζ₂, ζ₃, ν, hζ₂, hζ₃, hν, hν01, 𝒱₂ ∩ 𝒱₃ ∩ (𝒲₂ ∩ 𝒲₃),
    inter_mem (inter_mem h𝒱₂ h𝒱₃) (inter_mem h𝒲₂ h𝒲₃), fun β hβ ↦ h𝒲₂A hβ.2.1, ?_,
    ⟨s₂, hs₂, hNS₂.mono fun β hβ ↦ hβ.2.1⟩, ⟨s₃, hs₃, hNS₃.mono fun β hβ ↦ hβ.2.2⟩⟩
  have hm₂ : ∀ β ∈ 𝒱₂ ∩ 𝒱₃ ∩ (𝒲₂ ∩ 𝒲₃), ∀ x ∈ tsupport ζ₂, ∀ j,
      δ₂ ≤ edgeLen β x j ∧ edgeLen β x j + δ₂ ≤ A.r₀ / 2 := fun β hβ x hx ↦
    H₂ β hβ.1.1 x (hOO₂ (hζ₂O hx))
  have hm₃ := fun (β : Metric S) (hβ : β ∈ 𝒱₂ ∩ 𝒱₃ ∩ (𝒲₂ ∩ 𝒲₃)) x (hx : x ∈ tsupport ζ₃) ↦
    H₃ β hβ.1.2 x (hOO₃ (hζ₃O hx))
  refine ⟨hζ₂, hζ₃, hν, hν01, hνc, hν0, ⟨δ₂, hδ₂, hm₂⟩, ⟨δ₃, hδ₃, fun β hβ x hx ↦ (hm₃ β hβ x hx).1⟩,
    fun β hβ x hx j r hr ↦ ?_, fun β hβ x hx j r hr ↦ ?_, ⟨δ₃, hδ₃, fun β hβ x hx ↦
      (hm₃ β hβ x hx).2⟩, fun β hβ x hx hper ⟨r, hr, hcos⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hm₂ β hβ x hx j
    exact hνe _ r hr ((min_le_left _ _).trans h1) (by linarith)
  · obtain ⟨h1, h2⟩ := (hm₃ β hβ x hx).1 j
    exact hνe _ r hr ((min_le_right _ _).trans h1) (by linarith)
  · have hlen : pathLen β x = wt.T := by
      rw [← hper, pathLen, perim, perimeter]
      simp only [edgeLen, Fin.sum_univ_three]
      rw [show prevIdx (0 : Fin 3) = 2 by decide, show prevIdx (1 : Fin 3) = 0 by decide,
        show prevIdx (2 : Fin 3) = 1 by decide, gdist_comm β (x 0) (x 2), gdist_comm β (x 1) (x 0),
        gdist_comm β (x 2) (x 1)]
      ring_nf
    have h1 := (P₃.addB s₃).notMem_of_isNonstat rfl rfl hNS₃ (h𝒲₂A hβ.2.1) hβ.2.2 (by
        change 2 * wt.T ≤ (max hψ.2.2.choose (A.r₀ / 2) + A.r₀) / 2
        have := le_max_right hψ.2.2.choose (A.r₀ / 2)
        linarith) hT hx.1 (by
        rw [hlen]
        change wt.T ∈ Icc (wt.T / 2) (2 * wt.T)
        constructor <;> linarith) hr fun j ↦ by
      rw [norm_perimDiff β hx j]
      have h2 := (hcos j).2
      change r * (2 * Real.cos (vertexAngle β x j / 2)) ≤ 1.03 + s₃
      norm_num at h2 ⊢
      linarith
    exact eventually_eq_one_of_notMem_W A (by norm_num) Finset.univ (fun _ ↦ 1.03) wt.T_pos hT1 hχ
      hψ hΞ hζ₃.smooth hζ₃.mem_Icc hν hν01 h1

end HearSurface
