module

public import Solution.HearSurface.Wave.EdgeKernel
public import Solution.HearSurface.Wave.ChartPi
public import Solution.HearSurface.Wave.NonstatFamily

/-!
# The oscillatory integral of a closed path in one chart

The variables of the integral are the coordinates `z_j` of the vertices, the momenta `ξ_j` of the
edges and vectors `v_j` with the times `t_j = |v_j|²`.

* `chartPhase`: the phase `∑_j (Z_j · ξ_j + t_j (r² - |ξ_j|²)) + ∑_{j ∈ J} z_j · θ_j`.
* `chartAmp`: the amplitude, a product of the amplitudes of the edges, of cutoffs at the vertices
  and of a further cutoff.
* `exists_pathIntegral_le`: if the phase is not stationary in the varied variables on the support
  of the amplitude, then the integral is `O(h^L)`, also with rough factors at the fixed vertices.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance instNACGDualPI : NormedAddCommGroup (E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSDualPI : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNACGBilinPI : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinPI : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNACGEndPI : NormedAddCommGroup (E2 →L[ℝ] E2) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSEndPI : NormedSpace ℝ (E2 →L[ℝ] E2) := ContinuousLinearMap.toNormedSpace

/-! ### General facts on the classes of families -/

section Classes

variable {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {lam : κ → ℝ} {N : ℕ} {D : κ → Set E}

/-- Bounded constants. -/
theorem WMap.const_family (hl : ∀ k, 1 ≤ lam k) (N : ℕ) {c : κ → F} {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) :
    WMap lam N D fun k _ ↦ c k := by
  simpa using WMap.affine (D := D) hl N (0 : E →L[ℝ] F) c (C := C) (by simpa using fun k _ _ ↦ hc k)

/-- A small factor compensates a loss of powers of `λ`. -/
theorem WBd.gain (hl : ∀ k, 1 ≤ lam k) {m : ℕ} {f : κ → E → F} (hf : WBd lam N m D f) {c : κ → ℝ}
    (hc : ∀ k, |c k| * lam k ^ m ≤ 1) : WBd lam N 0 D fun k x ↦ c k • f k x := by
  obtain ⟨C, hC1, hC⟩ := hf.exists_const hl
  refine ⟨fun k x hx ↦ (hf.1 k x hx).const_smul _, fun a ha ↦ ⟨C, fun k x hx ↦ ?_⟩⟩
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hl0 := zero_le_one.trans (hl k)
  rw [iteratedFDeriv_const_smul_apply' ((hf.1 k x hx).of_le hle), norm_smul, Real.norm_eq_abs]
  calc |c k| * ‖iteratedFDeriv ℝ a (f k) x‖ ≤ |c k| * (C * lam k ^ (a + m)) :=
        mul_le_mul_of_nonneg_left (hC a ha k x hx) (abs_nonneg _)
    _ = C * lam k ^ a * (|c k| * lam k ^ m) := by rw [pow_add]; ring
    _ ≤ C * lam k ^ a * 1 := mul_le_mul_of_nonneg_left (hc k) (by positivity)
    _ = _ := by rw [mul_one, add_zero]

/-- Products of complex functions. -/
theorem WBd.mulC (hl : ∀ k, 1 ≤ lam k) {m m' : ℕ} {f g : κ → E → ℂ} (hf : WBd lam N m D f)
    (hg : WBd lam N m' D g) : WBd lam N (m + m') D fun k x ↦ f k x * g k x :=
  hf.bilinear hl (ContinuousLinearMap.mul ℝ ℂ) hg

theorem WBd.prodC (hl : ∀ k, 1 ≤ lam k) {ι : Type*} (s : Finset ι) {f : ι → κ → E → ℂ}
    (hf : ∀ i, WBd lam N 0 D (f i)) : WBd lam N 0 D fun k x ↦ ∏ i ∈ s, f i k x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (WMap.const_family (D := D) hl N (c := fun _ ↦ (1 : ℂ)) (C := 1) (by simp)).wBd hl
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf i).mulC hl ih

end Classes

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### The phase and the amplitude -/

/-- The variables: coordinates of the vertices, momenta, and vectors `v_j` with `t_j = |v_j|²`. -/
abbrev PathVar (n : ℕ) := (Fin n → E2) × (Fin n → E2) × (Fin n → E2)

/-- **The phase of a closed path in the chart at `p`**. The vertex before `j` is `pr j`. -/
def chartPhase (g : Metric S) (p : S) {n : ℕ} (pr : Fin n → Fin n) (J : Finset (Fin n)) (r : ℝ)
    (θ : Fin n → E2) (y : PathVar n) : ℝ :=
  ∑ j, (⟪normalCoordChart g p (y.1 j, y.1 (pr j)), y.2.1 j⟫_ℝ +
    ‖y.2.2 j‖ ^ 2 * (r ^ 2 - ‖y.2.1 j‖ ^ 2)) + ∑ j ∈ J, ⟪y.1 j, θ j⟫_ℝ

/-- **The amplitude of a closed path in the chart at `p`**, for the indices `l_j` of the terms of the
expansion, cutoffs `φ_j` at the vertices and a further cutoff `cut`. -/
def chartAmp (g : Metric S) (h : ℝ) (Ξ : ℝ → ℂ) (ψ : ℝ → ℝ) (p : S) {n : ℕ} (pr : Fin n → Fin n)
    (l : Fin n → ℕ) (φ : Fin n → E2 → ℝ) (cut : PathVar n → ℂ) (y : PathVar n) : ℂ :=
  cut y * ∏ j, (((chartDensity g p (y.1 j) : ℂ) * (φ j (y.1 j) : ℂ)) *
    (inCharts₂ p p (propSpatial g ψ (l j)) (y.1 j, y.1 (pr j)) *
      propSymbol h Ξ (l j) (‖y.2.2 j‖ ^ 2, y.2.1 j)))

/-- The set that contains the support of the amplitude: the vertices lie in `K`, the edges have
length at most `r₁`, and the momenta and the vectors `v_j` have length at most `M`. -/
def pathDom (g : Metric S) (p : S) {n : ℕ} (pr : Fin n → Fin n) (K : Set E2) (r₁ M : ℝ) :
    Set (PathVar n) :=
  {y | (∀ j, y.1 j ∈ K) ∧ (∀ j, inCharts₂ p p (gdist g) (y.1 j, y.1 (pr j)) ≤ r₁) ∧
    (∀ j, ‖y.2.1 j‖ ≤ M) ∧ ∀ j, ‖y.2.2 j‖ ≤ M}

/-- The basis directions of the variables: `0` for the vertices, `1` for the momenta, `2` for the
vectors `v_j`. -/
def pathDir {n : ℕ} (b : Fin 3 × Fin n × Fin 2) : PathVar n :=
  match b.1 with
  | 0 => (Pi.single b.2.1 (EuclideanSpace.single b.2.2 1), 0, 0)
  | 1 => (0, Pi.single b.2.1 (EuclideanSpace.single b.2.2 1), 0)
  | 2 => (0, 0, Pi.single b.2.1 (EuclideanSpace.single b.2.2 1))

open Classical in
/-- The weights of the directions: the vertices outside `J` are not varied. -/
def pathWeight {n : ℕ} (J : Finset (Fin n)) (b : Fin 3 × Fin n × Fin 2) : ℝ :=
  if b.1 = 0 ∧ b.2.1 ∉ J then 0 else 1

namespace WaveAtlas

variable {β₀ : Metric S} (A : WaveAtlas β₀)

section Bounds

variable {ι : Type} {β : ι → Metric S} (hβ : ∀ i, β i ∈ A.𝒰) {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5)
  {h : ι → ℝ} (hb : IsBackground σ β h) {p : S} (hp : p ∈ A.t)
include hβ hσ hb hp

omit hβ hp A in
theorem one_le_freq (i : ι) : 1 ≤ h i ^ (-σ) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hb.1 i).1 (hb.1 i).2
    (by rcases hσ with rfl | rfl <;> norm_num)

/-- **The bounds of the normal coordinates** at the pairs of near points. -/
theorem wMap_normalCoord {K : Set E2} (hK : K ⊆ A.U p) {r₁ : ℝ} (hr₁ : r₁ < A.r₀) (N : ℕ) :
    WMap (fun i ↦ h i ^ (-σ)) N
      (fun i ↦ {q : E2 × E2 | q.1 ∈ K ∧ q.2 ∈ K ∧ inCharts₂ p p (gdist (β i)) q ≤ r₁})
      fun i ↦ normalCoordChart (β i) p := by
  have L := A.logChart hβ hp
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hl := one_le_freq hσ hb
  have hF : ChartFamily (fun i ↦ h i ^ (-σ)) (N + 2) β p (A.K₁ p) :=
    hb.chartFamily hσ0 (by exact_mod_cast le_top) p L.isCompact L.subset_target
  obtain ⟨c, hc, R, hR, hell⟩ := hF.exists_ellSet
  obtain ⟨R₁, hR₁⟩ := L.isCompact.isBounded.exists_norm_le
  set D : ι → Set (E2 × E2) :=
    fun i ↦ {q | q.1 ∈ K ∧ q.2 ∈ K ∧ inCharts₂ p p (gdist (β i)) q ≤ r₁} with hD
  have hlog : ∀ i, ∀ q ∈ D i, (q.2, q.1) ∈ logDom (β i) p (A.U p) A.r₀ := fun i q hq ↦
    ⟨hK hq.2.1, L.target (hK hq.1), by
      rw [distC, gdist_comm]; exact lt_of_le_of_lt hq.2.2 hr₁⟩
  have hsnd : WMap (fun i ↦ h i ^ (-σ)) (N + 1) D fun _ q ↦ q.2 :=
    WMap.linear hl _ (.snd ℝ E2 E2) fun k q hq ↦ hR₁ _ (L.subset (hK hq.2.1))
  have hfst : WMap (fun i ↦ h i ^ (-σ)) (N + 1) D fun _ q ↦ q.1 :=
    WMap.linear hl _ (.fst ℝ E2 E2) fun k q hq ↦ hR₁ _ (L.subset (hK hq.1))
  have hS : WMap (fun i ↦ h i ^ (-σ)) (N + 1) D
      fun i ↦ frameMap ∘ (chartG (β i) p ∘ fun q : E2 × E2 ↦ q.2) :=
    ((hF.metric.mono (Nat.le_succ _) fun _ ↦ subset_rfl).comp hl hsnd
      fun i q hq ↦ L.subset (hK hq.2.1)).fixed_comp hl isOpen_frameDom contDiffOn_frameMap
      (isCompact_ellSet c R) (fun A hA ↦ mem_frameDom_of_mem_ellSet hc hA)
      fun i q hq ↦ hell i _ (L.subset (hK hq.2.1))
  have hlog' : WMap (fun i ↦ h i ^ (-σ)) (N + 1) D
      fun i ↦ logC (β i) p ∘ fun q : E2 × E2 ↦ (q.2, q.1) :=
    (L.wMap_logC hF).comp hl (hsnd.prodMk hl hfst) hlog
  obtain ⟨R₂, hR₂⟩ := hS.exists_bound
  obtain ⟨R₃, hR₃⟩ := hlog'.exists_bound
  have h := (hS.prodMk hl hlog').fixed_comp hl (Φ := fun p : (E2 →L[ℝ] E2) × E2 ↦ p.1 p.2)
    isOpen_univ (contDiff_fst.clm_apply contDiff_snd).contDiffOn
    ((isCompact_closedBall (0 : E2 →L[ℝ] E2) R₂).prod (isCompact_closedBall (0 : E2) R₃))
    (subset_univ _) fun i q hq ↦
      ⟨mem_closedBall_zero_iff.2 (hR₂ i q hq), mem_closedBall_zero_iff.2 (hR₃ i q hq)⟩
  exact (h.congr fun i q _ ↦ Eventually.of_forall fun q' ↦ normalCoordChart_eq (β i) p q').mono
    (Nat.le_succ N) fun _ ↦ subset_rfl

variable {n : ℕ} (pr : Fin n → Fin n) {K : Set E2} (hKc : IsCompact K) (hK : K ⊆ A.U p) {r₁ : ℝ}
  (hr₁ : r₁ < A.r₀) (M : ℝ) {κ : Type} (e : κ → ι)
include hK

omit hβ hp hK A in
/-- The coordinates on `pathDom` are in the class `WMap`. -/
theorem wMap_coord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hKc : IsCompact K)
    (L : PathVar n →L[ℝ] F) (N : ℕ) :
    WMap (fun k ↦ h (e k) ^ (-σ)) N (fun k ↦ pathDom (β (e k)) p pr K r₁ M) fun _ y ↦ L y := by
  obtain ⟨R₁, hR₁⟩ := hKc.isBounded.exists_norm_le
  set R := max (max R₁ M) 0
  have hR : ∀ k, ∀ y ∈ pathDom (β (e k)) p pr K r₁ M, ‖y‖ ≤ R := fun k y hy ↦ by
    have h0 : 0 ≤ R := le_max_right _ _
    refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun j ↦ ?_)
      (max_le ((pi_norm_le_iff_of_nonneg h0).2 fun j ↦ ?_)
        ((pi_norm_le_iff_of_nonneg h0).2 fun j ↦ ?_))
    · exact (hR₁ _ (hy.1 j)).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hy.2.2.1 j).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hy.2.2.2 j).trans ((le_max_right _ _).trans (le_max_left _ _))
  exact WMap.linear (fun k ↦ one_le_freq hσ hb (e k)) N L (C := ‖L‖ * R) fun k y hy ↦
    (L.le_opNorm y).trans (mul_le_mul_of_nonneg_left (hR k y hy) (norm_nonneg _))

/-- The normal coordinates of the edge `j`. -/
theorem wMap_edgeCoord (hKc : IsCompact K) (hr₁ : r₁ < A.r₀) (j : Fin n) (N : ℕ) :
    WMap (fun k ↦ h (e k) ^ (-σ)) N (fun k ↦ pathDom (β (e k)) p pr K r₁ M)
      fun k y ↦ normalCoordChart (β (e k)) p (y.1 j, y.1 (pr j)) := by
  let L : PathVar n →L[ℝ] E2 × E2 := (((ContinuousLinearMap.proj j).prod
    (ContinuousLinearMap.proj (pr j))) ∘L ContinuousLinearMap.fst ℝ (Fin n → E2) _)
  exact ((A.wMap_normalCoord hβ hσ hb hp hK hr₁ N).comp_index e).comp
    (fun k ↦ one_le_freq hσ hb (e k)) (wMap_coord hσ hb pr M e hKc L N)
    fun k y hy ↦ ⟨hy.1 j, hy.1 (pr j), hy.2.1 j⟩

/-- **The bounds of the phase.** -/
theorem wMap_chartPhase (hKc : IsCompact K) (hr₁ : r₁ < A.r₀) (J : Finset (Fin n)) {r : κ → ℝ}
    {θ : κ → Fin n → E2} {Θ : ℝ} (hr : ∀ k, |r k| ≤ Θ) (hθ : ∀ k j, ‖θ k j‖ ≤ Θ) (N : ℕ) :
    WMap (fun k ↦ h (e k) ^ (-σ)) N (fun k ↦ pathDom (β (e k)) p pr K r₁ M)
      fun k ↦ chartPhase (β (e k)) p pr J (r k) (θ k) := by
  have hl : ∀ k, 1 ≤ h (e k) ^ (-σ) := fun k ↦ one_le_freq hσ hb (e k)
  refine WMap.add hl (WMap.sum hl _ fun j ↦ ?_) (WMap.sum hl _ fun j ↦ ?_)
  · let L : PathVar n →L[ℝ] E2 × E2 :=
      ((ContinuousLinearMap.proj j) ∘L (ContinuousLinearMap.fst ℝ (Fin n → E2) (Fin n → E2)) ∘L
        ContinuousLinearMap.snd ℝ (Fin n → E2) _).prod
      ((ContinuousLinearMap.proj j) ∘L (ContinuousLinearMap.snd ℝ (Fin n → E2) (Fin n → E2)) ∘L
        ContinuousLinearMap.snd ℝ (Fin n → E2) _)
    have h1 := (A.wMap_edgeCoord hβ hσ hb hp pr hK M e hKc hr₁ j N).prodMk hl
      ((wMap_coord hσ hb (β := β) (p := p) pr (r₁ := r₁) M e hKc L N).prodMk hl
        (WMap.const_family hl N (c := r) (C := Θ) hr))
    obtain ⟨C, hC⟩ := h1.exists_bound
    refine h1.fixed_comp hl (Φ := fun w : E2 × (E2 × E2) × ℝ ↦
      ⟪w.1, w.2.1.1⟫_ℝ + ‖w.2.1.2‖ ^ 2 * (w.2.2 ^ 2 - ‖w.2.1.1‖ ^ 2)) isOpen_univ ?_
      (isCompact_closedBall 0 C) (subset_univ _) fun k y hy ↦ mem_closedBall_zero_iff.2 (hC k y hy)
    refine ContDiff.contDiffOn ?_
    exact (contDiff_fst.inner ℝ contDiff_snd.fst.fst).add
      ((contDiff_snd.fst.snd.norm_sq ℝ).mul
        ((contDiff_snd.snd.pow 2).sub (contDiff_snd.fst.fst.norm_sq ℝ)))
  · let L : PathVar n →L[ℝ] E2 :=
      (ContinuousLinearMap.proj j) ∘L (ContinuousLinearMap.fst ℝ (Fin n → E2) _)
    have h1 := (wMap_coord hσ hb (β := β) (p := p) pr (r₁ := r₁) M e hKc L N).prodMk hl
        (WMap.const_family hl N (c := fun k ↦ θ k j) (C := Θ) fun k ↦ hθ k j)
    obtain ⟨C, hC⟩ := h1.exists_bound
    exact h1.fixed_comp hl (Φ := fun w : E2 × E2 ↦ ⟪w.1, w.2⟫_ℝ) isOpen_univ
      (contDiff_fst.inner ℝ contDiff_snd).contDiffOn (isCompact_closedBall 0 C) (subset_univ _)
      fun k y hy ↦ mem_closedBall_zero_iff.2 (hC k y hy)

omit hK in
/-- The bounds of the density of the area. -/
theorem wBd_chartDensity (N : ℕ) :
    WBd (fun i ↦ h i ^ (-σ)) N 0 (fun _ ↦ A.K₁ p) fun i ↦ chartDensity (β i) p := by
  have L := A.logChart hβ hp
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hF : ChartFamily (fun i ↦ h i ^ (-σ)) N β p (A.K₁ p) :=
    hb.chartFamily hσ0 (by exact_mod_cast le_top) p L.isCompact L.subset_target
  obtain ⟨c, hc, hell⟩ := hF.elliptic
  obtain ⟨M, hM⟩ := hF.metric.exists_bound
  exact (hF.metric.wBd hF.one_le).fixed_comp hF.one_le (Φ := fun A ↦ √(detForm A))
    (U := {A | 0 < detForm A}) (isOpen_lt continuous_const contDiff_detForm.continuous)
    (fun A hA ↦ (contDiff_detForm.contDiffAt.sqrt (ne_of_gt hA)).contDiffWithinAt)
    (K := ellForms c M ∩ {A | c ^ 2 ≤ detForm A})
    ((isCompact_ellForms c M).inter_right (isClosed_le continuous_const
      contDiff_detForm.continuous))
    (fun A hA ↦ (by positivity : 0 < c ^ 2).trans_le hA.2)
    fun p z hz ↦ ⟨⟨hM p z hz, hell p z hz⟩,
      sq_le_detForm hc.le (chartG_symm (β p) _ (L.subset_target hz)) (hell p z hz)⟩

/-- **The bounds of the amplitude.** -/
theorem wBd_chartAmp (hKc : IsCompact K) {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ)
    {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (l : Fin n → ℕ) {φ : Fin n → E2 → ℝ}
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) {cut : κ → PathVar n → ℂ} {D : κ → Set (PathVar n)}
    (hD : ∀ k, D k ⊆ pathDom (β (e k)) p pr K r₁ M) {N : ℕ}
    (hcut : WBd (fun k ↦ h (e k) ^ (-σ)) N 0 D cut) :
    WBd (fun k ↦ h (e k) ^ (-σ)) N 0 D
      fun k ↦ chartAmp (β (e k)) (h (e k)) Ξ ψ p pr l φ (cut k) := by
  have hl : ∀ k, 1 ≤ h (e k) ^ (-σ) := fun k ↦ one_le_freq hσ hb (e k)
  have hKt : K ⊆ (extChartAt (𝓡 2) p).target := fun z hz ↦ (A.logChart hβ hp).target (hK hz)
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  refine hcut.mulC (m := 0) (m' := 0) hl (WBd.prodC hl _ fun j ↦ ?_)
  let L₁ : PathVar n →L[ℝ] E2 :=
    (ContinuousLinearMap.proj j) ∘L (ContinuousLinearMap.fst ℝ (Fin n → E2) _)
  let L₂ : PathVar n →L[ℝ] E2 × E2 := (((ContinuousLinearMap.proj j).prod
    (ContinuousLinearMap.proj (pr j))) ∘L ContinuousLinearMap.fst ℝ (Fin n → E2) _)
  let L₃ : PathVar n →L[ℝ] E2 × E2 :=
    ((ContinuousLinearMap.proj j) ∘L (ContinuousLinearMap.fst ℝ (Fin n → E2) (Fin n → E2)) ∘L
      ContinuousLinearMap.snd ℝ (Fin n → E2) _).prod
    ((ContinuousLinearMap.proj j) ∘L (ContinuousLinearMap.snd ℝ (Fin n → E2) (Fin n → E2)) ∘L
      ContinuousLinearMap.snd ℝ (Fin n → E2) _)
  have hc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : PathVar n →L[ℝ] F),
      WMap (fun k ↦ h (e k) ^ (-σ)) N D fun _ y ↦ L y := fun L ↦
    (wMap_coord hσ hb pr (r₁ := r₁) M e hKc L N).mono le_rfl hD
  have h1 : WBd (fun k ↦ h (e k) ^ (-σ)) N 0 D fun k y ↦ (chartDensity (β (e k)) p (y.1 j) : ℂ) :=
    (((A.wBd_chartDensity hβ hσ hb hp N).comp_index e).comp hl (hc L₁) fun k y hy ↦
      (A.logChart hβ hp).subset (hK ((hD k hy).1 j))).clm Complex.ofRealCLM
  have h2 : WBd (fun k ↦ h (e k) ^ (-σ)) N 0 D fun k y ↦ (φ j (y.1 j) : ℂ) :=
    (((hc L₁).fixed_comp hl isOpen_univ (hφ j).contDiffOn hKc (subset_univ _)
      fun k y hy ↦ (hD k hy).1 j).wBd hl).clm Complex.ofRealCLM
  have h3 : WBd (fun k ↦ h (e k) ^ (-σ)) N (2 * l j) D
      fun k y ↦ inCharts₂ p p (propSpatial (β (e k)) ψ (l j)) (y.1 j, y.1 (pr j)) :=
    ((A.wBd_propSpatial hβ hσ hb hψ p p (hKc.prod hKc) (prod_mono hKt hKt) (l j) N).comp_index e
      ).comp hl (hc L₂) fun k y hy ↦ ⟨(hD k hy).1 j, (hD k hy).1 (pr j)⟩
  have hsq : WMap (fun k ↦ h (e k) ^ (-σ)) N D fun _ y ↦ ((‖y.2.2 j‖ ^ 2, y.2.1 j) : ℝ × E2) := by
    obtain ⟨C, hC⟩ := (hc L₃).exists_bound
    exact (hc L₃).fixed_comp hl (Φ := fun w : E2 × E2 ↦ ((‖w.2‖ ^ 2, w.1) : ℝ × E2)) isOpen_univ
      ((contDiff_snd.norm_sq ℝ).prodMk contDiff_fst).contDiffOn (isCompact_closedBall 0 C)
      (subset_univ _) fun k y hy ↦ mem_closedBall_zero_iff.2 (hC k y hy)
  have h4 := ((wBd_propSymbol hσ0 hb.1 hΞ (M ^ 2) (l j) N).comp_index e).comp hl hsq
    fun k y hy ↦ by
      show |‖y.2.2 j‖ ^ 2| ≤ M ^ 2
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hD k hy).2.2.2 j) 2
  have h5 := (h3.mulC hl h4).gain hl (c := fun k ↦ h (e k) ^ (l j)) fun k ↦ by
    have hh := hb.1 (e k)
    rw [abs_of_nonneg (pow_nonneg hh.1.le _), add_zero, ← Real.rpow_mul_natCast hh.1.le,
      ← Real.rpow_natCast, ← Real.rpow_add hh.1]
    refine Real.rpow_le_one hh.1.le hh.2 ?_
    push_cast
    have : 0 ≤ (1 - 2 * σ) * (l j : ℝ) := mul_nonneg (by rcases hσ with rfl | rfl <;> norm_num)
      (Nat.cast_nonneg _)
    linarith
  refine ((h1.mulC hl h2).mulC hl h5).congr fun k y hy ↦ Eventually.of_forall fun y' ↦ ?_
  have hh := (hb.1 (e k)).1
  have hne : ((h (e k) : ℂ) ^ l j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
  simp only [Function.comp_apply, Complex.real_smul]
  push_cast
  field_simp

end Bounds

end WaveAtlas

end HearSurface
