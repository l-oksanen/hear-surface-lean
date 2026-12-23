module

public import Solution.HearSurface.Kernels.LogBounds

/-!
# Uniform bounds of the transport coefficients in a uniform chart

In the data `LogChart` of a uniform chart, the transport coefficients `U_j` of a family of metrics
have derivatives of order `a` of size `O(λ^{2j + a})` (`LogChart.wBd_uC`). The proof reads the
recursion (17) in the chart:

* the density along a segment is a fixed smooth function of the chart metrics at the end points and
  of the differential of the exponential map (`LogChart.wBd_powC`);
* the Laplacian is a second order operator with coefficients in the class `WMap`
  (`LogChart.wBd_lapC`);
* the integral over the segment preserves the class (`WBd.integral`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

local instance instNACGDualTB : NormedAddCommGroup (E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSDualTB : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNACGBilinTB : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinTB : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance instNACGDual2TB : NormedAddCommGroup (E2 × E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSDual2TB : NormedSpace ℝ (E2 × E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNACGBilin2TB : NormedAddCommGroup (E2 × E2 →L[ℝ] E2 × E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilin2TB : NormedSpace ℝ (E2 × E2 →L[ℝ] E2 × E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ### Additions to the classes -/

section Classes

variable {κ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {lam : κ → ℝ} {N : ℕ} {D : κ → Set E}

/-- Multiplication by constants of modulus at most `1`. -/
theorem WMap.smul_bdd (hl : ∀ k, 1 ≤ lam k) {c : κ → ℝ} (hc : ∀ k, |c k| ≤ 1) {f : κ → E → F}
    (hf : WMap lam N D f) : WMap lam N D fun k x ↦ c k • f k x := by
  obtain ⟨C, hC1, hC⟩ := hf.exists_const hl
  refine ⟨fun k x hx ↦ (hf.1 k x hx).const_smul _, fun a ha ↦ ⟨C, fun k x hx ↦ ?_⟩⟩
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have he := iteratedFDeriv_const_smul_apply' (a := c k) ((hf.1 k x hx).of_le hle)
  rw [he, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc k)).trans (hC a ha k x hx)

/-- Products of real families. -/
theorem WBd.mul {m m' : ℕ} (hl : ∀ k, 1 ≤ lam k) {f g : κ → E → ℝ} (hf : WBd lam N m D f)
    (hg : WBd lam N m' D g) : WBd lam N (m + m') D fun k x ↦ f k x * g k x :=
  hf.bilinear hl (ContinuousLinearMap.mul ℝ ℝ) hg

end Classes

/-! ### Determinants of elliptic forms -/

theorem detBil_eq (A : E2 →L[ℝ] E2 →L[ℝ] ℝ) : detBil A =
    A (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
      A (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) -
    A (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) *
      A (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
  simp [detBil, Matrix.det_fin_two]

theorem contDiff_detBil : ContDiff ℝ ∞ detBil := by
  have h : ∀ i j : Fin 2, ContDiff ℝ ∞ fun A : E2 →L[ℝ] E2 →L[ℝ] ℝ ↦
      A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i j ↦
    (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
  rw [show detBil = fun A ↦ _ from funext detBil_eq]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

/-- The determinant of a positive form is positive. -/
theorem detBil_pos {A : E2 →L[ℝ] E2 →L[ℝ] ℝ} (hA : ∀ v ≠ 0, 0 < A v v) : 0 < detBil A := by
  rw [detBil_eq]
  set e₀ : E2 := EuclideanSpace.single 0 1
  set e₁ : E2 := EuclideanSpace.single 1 1
  have h1 : 0 < A e₁ e₁ := hA e₁ fun h ↦ by
    have := congrArg (fun v : E2 ↦ v 1) h
    simp [e₁] at this
  have h2 : ∀ t : ℝ, 0 < A (e₀ + t • e₁) (e₀ + t • e₁) := fun t ↦ hA _ fun h ↦ by
    have := congrArg (fun v : E2 ↦ v 0) h
    simp [e₀, e₁] at this
  have h3 := h2 (-(A e₀ e₁ + A e₁ e₀) / (2 * A e₁ e₁))
  have h4 : ∀ t : ℝ, A (e₀ + t • e₁) (e₀ + t • e₁) =
      A e₀ e₀ + t * (A e₀ e₁ + A e₁ e₀) + t ^ 2 * A e₁ e₁ := fun t ↦ by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [h4] at h3
  have h5 : A e₀ e₀ + -(A e₀ e₁ + A e₁ e₀) / (2 * A e₁ e₁) * (A e₀ e₁ + A e₁ e₀) +
      (-(A e₀ e₁ + A e₁ e₀) / (2 * A e₁ e₁)) ^ 2 * A e₁ e₁ =
      (A e₀ e₀ * A e₁ e₁ - (A e₀ e₁ + A e₁ e₀) ^ 2 / 4) / A e₁ e₁ := by
    field_simp
    ring
  rw [h5] at h3
  have h6 := (div_pos_iff_of_pos_right h1).1 h3
  nlinarith [sq_nonneg (A e₀ e₁ - A e₁ e₀)]

theorem detBil_pos_of_mem_ellSet {c R : ℝ} (hc : 0 < c) {A : E2 →L[ℝ] E2 →L[ℝ] ℝ}
    (hA : A ∈ ellSet c R) : 0 < detBil A :=
  detBil_pos fun v hv ↦ lt_of_lt_of_le (by have := norm_pos_iff.2 hv; positivity) (hA.2 v)

/-- The jet function of the powers of the density: `(B, A', A) ↦ √(det(B* A') / det A)^s`. -/
def densJet (s : ℝ) (p : (E2 →L[ℝ] E2) × (E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2 →L[ℝ] ℝ)) : ℝ :=
  √(detBil (pullBilin p.1 p.2.1) / detBil p.2.2) ^ s

/-- The domain of `densJet`. -/
def densDom : Set ((E2 →L[ℝ] E2) × (E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2 →L[ℝ] ℝ)) :=
  {p | 0 < detBil (pullBilin p.1 p.2.1) ∧ 0 < detBil p.2.2}

theorem contDiff_detPull : ContDiff ℝ ∞
    fun p : (E2 →L[ℝ] E2) × (E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2 →L[ℝ] ℝ) ↦
      detBil (pullBilin p.1 p.2.1) :=
  contDiff_detBil.comp (contDiff_pullBilin.comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))

theorem contDiff_detSnd : ContDiff ℝ ∞
    fun p : (E2 →L[ℝ] E2) × (E2 →L[ℝ] E2 →L[ℝ] ℝ) × (E2 →L[ℝ] E2 →L[ℝ] ℝ) ↦ detBil p.2.2 :=
  contDiff_detBil.comp (contDiff_snd.comp contDiff_snd)

theorem isOpen_densDom : IsOpen densDom :=
  (isOpen_lt continuous_const contDiff_detPull.continuous).inter
    (isOpen_lt continuous_const contDiff_detSnd.continuous)

theorem contDiffOn_densJet (s : ℝ) : ContDiffOn ℝ ∞ (densJet s) densDom := fun p hp ↦ by
  have h1 : 0 < detBil (pullBilin p.1 p.2.1) / detBil p.2.2 := div_pos hp.1 hp.2
  have h2 := (contDiff_detPull.contDiffAt (x := p)).div (contDiff_detSnd.contDiffAt (x := p))
    hp.2.ne'
  exact ((h2.sqrt h1.ne').rpow_const_of_ne (Real.sqrt_pos.2 h1).ne').contDiffWithinAt

/-- The jets that occur form a compact subset of the domain of `densJet`. -/
theorem densSet_subset {c : ℝ} (hc : 0 < c) (R : ℝ) :
    Metric.closedBall (.id ℝ E2) (1 / 2) ×ˢ ellSet c R ×ˢ ellSet c R ⊆ densDom := by
  rintro ⟨B, A', A⟩ ⟨hB, hA', hA⟩
  refine ⟨detBil_pos fun v hv ↦ ?_, detBil_pos_of_mem_ellSet hc hA⟩
  obtain ⟨B', -, hB', -⟩ := exists_inverse_of_near_id (mem_closedBall_iff_norm.1 hB)
  have h5 : B v ≠ 0 := fun h0 ↦ hv (by
    have := DFunLike.congr_fun hB' v
    simpa [h0] using this.symm)
  have h6 : 0 < A' (B v) (B v) :=
    lt_of_lt_of_le (by have := norm_pos_iff.2 h5; positivity) (hA'.2 (B v))
  exact h6

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X] {ι : Type}

/-! ### The Laplacian in a chart -/

/-- A function that is smooth on an open set agrees near each of its points with a function that is
smooth on the surface. -/
theorem exists_contMDiff_eventuallyEq (g : Metric X) {F : WithMetric g → ℝ} {W : Set (WithMetric g)}
    (hW : IsOpen W) (hF : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ F W) {y : WithMetric g} (hy : y ∈ W) :
    ∃ F' : WithMetric g → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F' ∧ F =ᶠ[𝓝 y] F' := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) y).mem_iff.1
    (hW.mem_nhds hy)
  refine ⟨fun x ↦ χ x * F x, contMDiff_of_tsupport fun x hx ↦ ?_, ?_⟩
  · have h1 : x ∈ tsupport χ := tsupport_mul_subset_left hx
    exact χ.contMDiff.contMDiffAt.mul (hF.contMDiffAt (hW.mem_nhds (hχ h1)))
  · filter_upwards [χ.eventuallyEq_one] with x hx
    rw [hx]; simp

/-- **The Laplacian in a chart** of a function that is smooth on an open set. -/
theorem laplaceBeltrami_ptC (g : Metric X) (x₀ : X) {F : WithMetric g → ℝ} {W : Set (WithMetric g)}
    (hW : IsOpen W) (hF : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ F W) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (hy : ptC g x₀ z ∈ W) :
    laplaceBeltrami (𝓡 2) F (ptC g x₀ z) =
      ∑ i, ∑ j, lapCoeff2 g x₀ i j z *
          fderiv ℝ (fderiv ℝ (F ∘ ptC g x₀)) z (eb i) (eb j) +
        ∑ k, lapCoeff1 g x₀ k z * fderiv ℝ (F ∘ ptC g x₀) z (eb k) := by
  obtain ⟨F', hF', he⟩ := exists_contMDiff_eventuallyEq g hW hF hy
  have h1 := laplaceBeltrami_congr_of_eventuallyEq (𝓡 2)
    ((hF.contMDiffAt (hW.mem_nhds hy)).of_le (by simp)) he
  have h2 := lapAt_extChartAt_symm g x₀
    ⟨fun y ↦ F' (toW g y), hF'.comp WithMetric.contMDiff_toWithMetric⟩ hz
  have h3 : F ∘ ptC g x₀ =ᶠ[𝓝 z] F' ∘ ptC g x₀ :=
    (contMDiffAt_ptC g x₀ hz).continuousAt.eventually he
  have h4 : F' ∘ ptC g x₀ = (fun y ↦ F' (toW g y)) ∘ (extChartAt (𝓡 2) x₀).symm := by
    funext w; simp only [Function.comp_apply, ptC_eq]
  rw [h1, h3.fderiv_eq, h3.fderiv.fderiv_eq, h4]
  rw [ptC_eq]
  exact h2

/-- The Laplacian in the second variable of a function `u` of the coordinates `(w, z)`. -/
def lapSnd (g : Metric X) (x₀ : X) (u : E2 × E2 → ℝ) (q : E2 × E2) : ℝ :=
  ∑ i, ∑ j, lapCoeff2 g x₀ i j q.2 * fderiv ℝ (fderiv ℝ u) q (0, eb i) (0, eb j) +
    ∑ k, lapCoeff1 g x₀ k q.2 * fderiv ℝ u q (0, eb k)

/-- The differentials of a slice. -/
theorem fderiv_slice_snd {u : E2 × E2 → ℝ} {q : E2 × E2} (hu : ContDiffAt ℝ ∞ u q) (a b : E2) :
    fderiv ℝ (fun z ↦ u (q.1, z)) q.2 a = fderiv ℝ u q (0, a) ∧
    fderiv ℝ (fderiv ℝ (fun z ↦ u (q.1, z))) q.2 a b =
      fderiv ℝ (fderiv ℝ u) q (0, a) (0, b) := by
  have h1 : ∀ᶠ z in 𝓝 q.2, fderiv ℝ (fun z ↦ u (q.1, z)) z =
      (fderiv ℝ u (q.1, z)).comp (.inr ℝ E2 E2) := by
    have h2 : ∀ᶠ z in 𝓝 q.2, DifferentiableAt ℝ u (q.1, z) :=
      (Continuous.prodMk_right q.1).continuousAt.eventually (eventually_differentiableAt hu)
    filter_upwards [h2] with z hz
    exact fderiv_slice_right (p := (q.1, z)) hz
  refine ⟨by rw [h1.self_of_nhds]; rfl, ?_⟩
  rw [EventuallyEq.fderiv_eq h1]
  have hD : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) q) (q.1, q.2) :=
    ((hu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ fderiv ℝ u (q.1, z))
      ((fderiv ℝ (fderiv ℝ u) q).comp (.inr ℝ E2 E2)) q.2 :=
    HasFDerivAt.comp q.2 (f := fun z ↦ (q.1, z)) hD (hasFDerivAt_prodMk_right q.1 q.2)
  have h3 := h2.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inr ℝ E2 E2) q.2)
  rw [h3.fderiv]
  simp

/-! ### The transport coefficients in the chart -/

/-- The power `Θ_y^s` of the density at the vector with components `v`. -/
def powC (g : Metric X) (x₀ : X) (s : ℝ) (q : E2 × E2) : ℝ :=
  normalDensity g (ptC g x₀ q.1) (vecC g x₀ q) ^ s

/-- The coefficient `U_j(x, y)` for `y` of coordinates `q.1` and `x` of coordinates `q.2`. -/
def uC (g : Metric X) (x₀ : X) (j : ℕ) (q : E2 × E2) : ℝ :=
  transportCoeff g j (ptC g x₀ q.2) (ptC g x₀ q.1)

theorem vecC_smul {g : Metric X} {x₀ : X} {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (t : ℝ)
    (v : E2) : vecC g x₀ (z, t • v) = t • vecC g x₀ (z, v) := by
  rw [vecC_eq_symmL hz, vecC_eq_symmL hz, map_smul]

/-- The powers of the density in terms of the jet function. -/
theorem powC_eq {g : Metric X} {x₀ : X} {q : E2 × E2} (hz : q.1 ∈ (extChartAt (𝓡 2) x₀).target)
    (hd : InDom g x₀ 1 (q.1, q.2)) (s : ℝ) : powC g x₀ s q =
      densJet s (dexpC g x₀ q, chartG g x₀ (expC g x₀ q), chartG g x₀ q.1) := by
  have h := normalDensity_vecC hz hd
  unfold powC densJet dexpC
  exact congrArg (· ^ s) h

variable {β : ι → Metric X} {x₀ : X} {K₁ U : Set E2} {ρ r₀ : ℝ}

namespace LogChart

variable (L : LogChart β x₀ K₁ U ρ r₀)
include L

theorem uC_zero {i : ι} {q : E2 × E2} (hq : q ∈ logDom (β i) x₀ U r₀) :
    uC (β i) x₀ 0 q = powC (β i) x₀ (-(1 / 2)) (q.1, logC (β i) x₀ q) := by
  unfold uC powC transportCoeff
  rw [← normalLog_eq_vecC (L.target hq.1)]

theorem mem_nearDiag {i : ι} {q : E2 × E2} (hq : q ∈ logDom (β i) x₀ U r₀) :
    ((ptC (β i) x₀ q.2, ptC (β i) x₀ q.1) : WithMetric (β i) × WithMetric (β i)) ∈
      nearDiag (β i) := by
  have h := hq.2.2.trans_le (L.le_injRad i)
  rw [distC_eq, gdist_comm] at h
  exact h

theorem contDiffAt_uC {i : ι} {q : E2 × E2} (hq : q ∈ logDom (β i) x₀ U r₀) (j : ℕ) :
    ContDiffAt ℝ ∞ (uC (β i) x₀ j) q := by
  have h1 := (contMDiffOn_transportCoeff (β i) j).contMDiffAt
    ((isOpen_nearDiag (β i)).mem_nhds (L.mem_nearDiag hq))
  rw [← contMDiffAt_iff_contDiffAt]
  exact h1.comp q (((contMDiffAt_ptC (β i) x₀ hq.2.1).comp q
    contDiff_snd.contMDiff.contMDiffAt).prodMk
      ((contMDiffAt_ptC (β i) x₀ (L.target hq.1)).comp q contDiff_fst.contMDiff.contMDiffAt))

/-- The Laplacian of `U_j` in its first variable. -/
theorem negLapAt_uC {i : ι} {q : E2 × E2} (hq : q ∈ logDom (β i) x₀ U r₀) (j : ℕ) :
    negLapAt (β i) (fun x' ↦ transportCoeff (β i) j x' (ptC (β i) x₀ q.1)) (ptC (β i) x₀ q.2) =
      -lapSnd (β i) x₀ (uC (β i) x₀ j) q := by
  have hW : IsOpen {x' : WithMetric (β i) | (x', ptC (β i) x₀ q.1) ∈ nearDiag (β i)} :=
    (isOpen_nearDiag (β i)).preimage (Continuous.prodMk_left _)
  have hF : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞
      (fun x' ↦ transportCoeff (β i) j x' (ptC (β i) x₀ q.1))
      {x' : WithMetric (β i) | (x', ptC (β i) x₀ q.1) ∈ nearDiag (β i)} :=
    (contMDiffOn_transportCoeff (β i) j).comp
      (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun x hx ↦ hx
  have h := laplaceBeltrami_ptC (β i) x₀ hW hF hq.2.1 (L.mem_nearDiag hq)
  have hu := L.contDiffAt_uC hq j
  have hs : (fun x' ↦ transportCoeff (β i) j x' (ptC (β i) x₀ q.1)) ∘ ptC (β i) x₀ =
      fun z ↦ uC (β i) x₀ j (q.1, z) := rfl
  unfold negLapAt lapSnd
  rw [h, hs]
  simp only [(fderiv_slice_snd hu _ _).2, (fderiv_slice_snd hu _ 0).1]

/-- **The recursion (17) in the chart.** -/
theorem uC_succ {i : ι} {q : E2 × E2} (hq : q ∈ logDom (β i) x₀ U r₀) (j : ℕ) :
    uC (β i) x₀ (j + 1) q = -powC (β i) x₀ (-(1 / 2)) (q.1, logC (β i) x₀ q) *
      ∫ t in (0 : ℝ)..1, t ^ j * (powC (β i) x₀ (1 / 2) (q.1, t • logC (β i) x₀ q) *
        -lapSnd (β i) x₀ (uC (β i) x₀ j)
          (q.1, expC (β i) x₀ (q.1, t • logC (β i) x₀ q))) := by
  have hz := L.target hq.1
  have h0 : powC (β i) x₀ (-(1 / 2)) (q.1, logC (β i) x₀ q) =
      normalDensity (β i) (ptC (β i) x₀ q.1)
        (normalLog (β i) (ptC (β i) x₀ q.1) (ptC (β i) x₀ q.2)) ^ (-(1 / 2 : ℝ)) := by
    unfold powC
    rw [← normalLog_eq_vecC hz]
  rw [h0]
  show -_ * _ = -_ * _
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨h1, h2, -⟩ := L.segment_mem hq ht
  have h3 : t • normalLog (β i) (ptC (β i) x₀ q.1) (ptC (β i) x₀ q.2) =
      vecC (β i) x₀ (q.1, t • logC (β i) x₀ q) := by
    rw [vecC_smul hz, normalLog_eq_vecC hz]
  rw [h3, riemannianExp_vecC (L.inDom hq.1 h1)]
  have h4 := L.negLapAt_uC h2 j
  simp only at h4
  rw [h4]
  rfl

/-! ### The bounds -/

variable {lam : ι → ℝ}

/-- The coordinates of the base point are in the class `WMap`. -/
theorem wMap_fst (hl : ∀ i, 1 ≤ lam i) (N : ℕ) {D : ι → Set (E2 × E2)}
    (hD : ∀ i, ∀ q ∈ D i, q.1 ∈ U) : WMap lam N D fun _ q ↦ q.1 := by
  obtain ⟨R₁, hR₁⟩ := L.isCompact.isBounded.exists_norm_le
  exact WMap.linear hl _ (.fst ℝ E2 E2) fun k q hq ↦ hR₁ _ (L.subset (hD k q hq))

theorem wBd_dexpC {N : ℕ} (hF : ChartFamily lam (N + 2) β x₀ K₁) :
    WBd lam N 0 (fun _ ↦ U ×ˢ Metric.ball (0 : E2) ρ) fun i ↦ dexpC (β i) x₀ :=
  (hF.wMap_expC (N := N + 1) L.isCompact L.subset_target L.isOpen L.subset
    L.confined).fderiv_wBd.clm
      ((ContinuousLinearMap.compL ℝ E2 (E2 × E2) E2).flip (.inr ℝ E2 E2))

theorem wBd_chartG_expC {N : ℕ} (hF : ChartFamily lam (N + 2) β x₀ K₁) :
    WBd lam N 0 (fun _ ↦ U ×ˢ Metric.ball (0 : E2) ρ)
      fun i ↦ chartG (β i) x₀ ∘ expC (β i) x₀ :=
  ((hF.metric.mono (show N ≤ N + 2 by omega) fun _ ↦ subset_rfl).comp hF.one_le
    ((hF.wMap_expC (N := N + 1) L.isCompact L.subset_target L.isOpen L.subset
      L.confined).mono (Nat.le_succ N) fun _ ↦ subset_rfl)
      fun _ _ hq ↦ L.expC_mem hq.1 hq.2).wBd hF.one_le

theorem wBd_chartG_fst {N : ℕ} (hF : ChartFamily lam (N + 2) β x₀ K₁) :
    WBd lam N 0 (fun _ ↦ U ×ˢ Metric.ball (0 : E2) ρ)
      fun i ↦ chartG (β i) x₀ ∘ fun q : E2 × E2 ↦ q.1 :=
  ((hF.metric.mono (show N ≤ N + 2 by omega) fun _ ↦ subset_rfl).comp hF.one_le
    (L.wMap_fst hF.one_le N (D := fun _ ↦ U ×ˢ Metric.ball (0 : E2) ρ) fun _ _ hq ↦ hq.1)
      fun _ _ hq ↦ L.subset hq.1).wBd hF.one_le

/-- **Uniform bounds of the powers of the density.** -/
theorem wBd_powC {N : ℕ} (hF : ChartFamily lam (N + 2) β x₀ K₁) (s : ℝ) :
    WBd lam N 0 (fun _ ↦ U ×ˢ Metric.ball (0 : E2) ρ) fun i ↦ powC (β i) x₀ s := by
  have hl := hF.one_le
  obtain ⟨c, hc, R, hR, hell⟩ := hF.exists_ellSet
  have h4 := WBd.fixed_comp hl isOpen_densDom (contDiffOn_densJet s)
    ((isCompact_closedBall _ _).prod ((isCompact_ellSet c R).prod (isCompact_ellSet c R)))
    (densSet_subset hc R)
    ((L.wBd_dexpC hF).prodMk hl ((L.wBd_chartG_expC hF).prodMk hl (L.wBd_chartG_fst hF)))
    fun i q hq ↦ ⟨mem_closedBall_iff_norm.2 (L.near_id i q.1 hq.1 q.2 hq.2),
      hell i _ (L.expC_mem hq.1 hq.2), hell i _ (L.subset hq.1)⟩
  refine h4.congr fun i q hq ↦ ?_
  filter_upwards [(L.isOpen.prod Metric.isOpen_ball).mem_nhds hq] with q' hq'
  exact powC_eq (L.target hq'.1) (L.inDom hq'.1 hq'.2) s

/-- **The Laplacian raises the weight by two.** -/
theorem wBd_lapSnd {N m : ℕ} (hF : ChartFamily lam N β x₀ K₁) {u : ι → E2 × E2 → ℝ}
    (hu : WBd lam (N + 2) m (fun i ↦ logDom (β i) x₀ U r₀) u) :
    WBd lam N (m + 2) (fun i ↦ logDom (β i) x₀ U r₀) fun i ↦ lapSnd (β i) x₀ (u i) := by
  have hl := hF.one_le
  obtain ⟨R₁, hR₁⟩ := L.isCompact.isBounded.exists_norm_le
  have hsnd : WMap lam N (fun i ↦ logDom (β i) x₀ U r₀) fun _ (q : E2 × E2) ↦ q.2 :=
    WMap.linear hl _ (.snd ℝ E2 E2) fun k q hq ↦ hR₁ _ (L.snd_mem hq)
  have hc2 : ∀ a b, WBd lam N 0 (fun i ↦ logDom (β i) x₀ U r₀)
      fun i q ↦ lapCoeff2 (β i) x₀ a b q.2 := fun a b ↦ by
    have h1 := hF.jet_comp (Ψ := invCoeff a b ∘ Prod.fst)
      ((contDiffOn_invCoeff a b).comp contDiffOn_fst fun p hp ↦ hp)
    exact (h1.comp hl hsnd fun i q hq ↦ L.snd_mem hq).wBd hl
  have hc1 : ∀ k, WBd lam N 0 (fun i ↦ logDom (β i) x₀ U r₀)
      fun i q ↦ lapCoeff1 (β i) x₀ k q.2 := fun k ↦ by
    have h1 := hF.jet_comp (contDiffOn_jetCoeff k)
    simp only [lapCoeff1_eq_jetCoeff]
    exact (h1.comp hl hsnd fun i q hq ↦ L.snd_mem hq).wBd hl
  have hD1 : WBd lam (N + 1) (m + 1) (fun i ↦ logDom (β i) x₀ U r₀) fun i ↦ fderiv ℝ (u i) :=
    hu.fderiv_wBd
  have hD2 : WBd lam N (m + 2) (fun i ↦ logDom (β i) x₀ U r₀)
      fun i ↦ fderiv ℝ (fderiv ℝ (u i)) := hD1.fderiv_wBd
  have hT1 : ∀ k, WBd lam N (m + 2) (fun i ↦ logDom (β i) x₀ U r₀)
      fun i q ↦ lapCoeff1 (β i) x₀ k q.2 * fderiv ℝ (u i) q (0, eb k) := fun k ↦
    ((hc1 k).mul hl ((hD1.mono hl (Nat.le_succ N) (Nat.le_succ _) fun _ ↦ subset_rfl).clm
      (ContinuousLinearMap.apply ℝ ℝ ((0, eb k) : E2 × E2)))).mono hl le_rfl (by omega)
      fun _ ↦ subset_rfl
  have hT2 : ∀ a b, WBd lam N (m + 2) (fun i ↦ logDom (β i) x₀ U r₀)
      fun i q ↦ lapCoeff2 (β i) x₀ a b q.2 *
        fderiv ℝ (fderiv ℝ (u i)) q (0, eb a) (0, eb b) := fun a b ↦
    ((hc2 a b).mul hl (hD2.clm ((ContinuousLinearMap.apply ℝ ℝ ((0, eb b) : E2 × E2)).comp
      (ContinuousLinearMap.apply ℝ (E2 × E2 →L[ℝ] ℝ) ((0, eb a) : E2 × E2))))).mono hl le_rfl
      (by omega) fun _ ↦ subset_rfl
  exact (WBd.sum hl _ fun a ↦ WBd.sum hl _ fun b ↦ hT2 a b).add hl (WBd.sum hl _ fun k ↦ hT1 k)

/-- **Uniform bounds of the transport coefficients.** The derivatives of order `a ≤ N` of `U_j`
are `O(λ^{2j + a})`. -/
theorem wBd_uC (j : ℕ) : ∀ {N : ℕ}, ChartFamily lam (N + 2 * j + 2) β x₀ K₁ →
    WBd lam N (2 * j) (fun i ↦ logDom (β i) x₀ U r₀) fun i ↦ uC (β i) x₀ j := by
  induction j with
  | zero =>
    intro N hF
    have hl := hF.one_le
    have hlog := (L.wMap_logC hF).mono (Nat.le_succ N) fun _ ↦ subset_rfl
    have h1 := (L.wBd_powC hF (-(1 / 2))).comp hl
      ((L.wMap_fst hl N (D := fun i ↦ logDom (β i) x₀ U r₀) fun i q hq ↦ hq.1).prodMk hl hlog) fun i q hq ↦ ⟨hq.1, L.logC_mem hq⟩
    refine h1.congr fun i q hq ↦ ?_
    filter_upwards [(L.isOpen_logDom i).mem_nhds hq] with q' hq'
    exact L.uC_zero hq'
  | succ j ih =>
    intro N hF
    have hl := hF.one_le
    have hF' : ChartFamily lam (N + 2) β x₀ K₁ := hF.mono (by omega) subset_rfl
    have hu := ih (N := N + 2) (hF.mono (by omega) subset_rfl)
    have hlap := L.wBd_lapSnd (hF.mono (by omega) subset_rfl) hu
    have hlog := (L.wMap_logC hF').mono (Nat.le_succ N) fun _ ↦ subset_rfl
    have hfst := L.wMap_fst hl N (D := fun i ↦ logDom (β i) x₀ U r₀) fun i q hq ↦ hq.1
    have hE := (hF'.wMap_expC (N := N + 1) L.isCompact L.subset_target L.isOpen L.subset
      L.confined).mono (Nat.le_succ N) fun _ ↦ subset_rfl
    have hP := L.wBd_powC hF' (1 / 2)
    have h0 := (L.wBd_powC hF' (-(1 / 2))).comp hl (hfst.prodMk hl hlog)
      fun i q hq ↦ ⟨hq.1, L.logC_mem hq⟩
    -- the family over the segment
    let e : ι × Icc (0 : ℝ) 1 → ι := Prod.fst
    have hle : ∀ p, 1 ≤ (lam ∘ e) p := fun p ↦ hl p.1
    have hv : WMap (lam ∘ e) N (fun p ↦ logDom (β p.1) x₀ U r₀)
        fun p q ↦ (q.1, (p.2 : ℝ) • logC (β p.1) x₀ q) :=
      (hfst.comp_index e).prodMk hle ((hlog.comp_index e).smul_bdd hle (c := fun p ↦ (p.2 : ℝ))
        fun p ↦ abs_le.2 ⟨by linarith [p.2.2.1], p.2.2.2⟩)
    have hvm : ∀ p : ι × Icc (0 : ℝ) 1, MapsTo
        (fun q : E2 × E2 ↦ (q.1, (p.2 : ℝ) • logC (β p.1) x₀ q)) (logDom (β p.1) x₀ U r₀)
        (U ×ˢ Metric.ball (0 : E2) ρ) := fun p q hq ↦ ⟨hq.1, (L.segment_mem hq p.2.2).1⟩
    have hx : WMap (lam ∘ e) N (fun p ↦ logDom (β p.1) x₀ U r₀)
        fun p q ↦ (q.1, expC (β p.1) x₀ (q.1, (p.2 : ℝ) • logC (β p.1) x₀ q)) :=
      (hfst.comp_index e).prodMk hle ((hE.comp_index e).comp hle hv hvm)
    have hA := (hP.comp_index e).comp hle hv hvm
    have hB := (hlap.comp_index e).comp hle hx fun p q hq ↦ (L.segment_mem hq p.2.2).2.1
    have hc : WBd (lam ∘ e) N 0 (fun p ↦ logDom (β p.1) x₀ U r₀)
        fun p (_ : E2 × E2) ↦ (p.2 : ℝ) ^ j :=
      WBd.const hle N (C := 1) fun p ↦ by
        rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg p.2.2.1]
        exact pow_le_one₀ p.2.2.1 p.2.2.2
    have hint := WBd.integral (N := N) (m := 2 * j + 2) (lam := lam) (fun i ↦ L.isOpen_logDom i)
      (f := fun i t q ↦ t ^ j * (powC (β i) x₀ (1 / 2) (q.1, t • logC (β i) x₀ q) *
        -lapSnd (β i) x₀ (uC (β i) x₀ j) (q.1, expC (β i) x₀ (q.1, t • logC (β i) x₀ q)))) ?_ ?_
    · have h2 := ((h0.clm (-ContinuousLinearMap.id ℝ ℝ)).mul hl hint)
      refine (h2.mono hl le_rfl (by omega) fun _ ↦ subset_rfl).congr fun i q hq ↦ ?_
      filter_upwards [(L.isOpen_logDom i).mem_nhds hq] with q' hq'
      exact L.uC_succ hq' j
    · intro i t ht q hq
      have k1 : ContDiffAt ℝ ∞ (fun p : (E2 × E2) × ℝ ↦ (p.1.1, p.2 • logC (β i) x₀ p.1)) (q, t) :=
        (contDiffAt_fst.fst).prodMk (contDiffAt_snd.smul
          ((hlog.1 i q hq).comp (q, t) contDiffAt_fst))
      have hm := L.segment_mem hq ht
      have k2 := (hP.1 i (q.1, t • logC (β i) x₀ q) ⟨hq.1, hm.1⟩).comp (q, t) k1
      have k3 := (hE.1 i (q.1, t • logC (β i) x₀ q) ⟨hq.1, hm.1⟩).comp (q, t) k1
      have k4 := (hlap.1 i _ hm.2.1).comp (q, t) (contDiffAt_fst.fst.prodMk k3)
      exact (contDiffAt_snd.pow j).mul (k2.mul k4.neg)
    · exact (hc.mul hle (hA.mul hle (hB.clm (-ContinuousLinearMap.id ℝ ℝ)))).mono hle le_rfl
        (by omega) fun _ ↦ subset_rfl

/-- **Uniform bounds of the squared distance.** -/
theorem wBd_distC_sq {N : ℕ} (hF : ChartFamily lam (N + 2) β x₀ K₁) :
    WBd lam N 0 (fun i ↦ logDom (β i) x₀ U r₀) fun i q ↦ distC (β i) x₀ q ^ 2 := by
  have hl := hF.one_le
  have hlog := ((L.wMap_logC hF).mono (Nat.le_succ N) fun _ ↦ subset_rfl).wBd hl
  have hG := ((hF.metric.mono (show N ≤ N + 2 by omega) fun _ ↦ subset_rfl).comp hl
    (L.wMap_fst hl N (D := fun i ↦ logDom (β i) x₀ U r₀) fun i q hq ↦ hq.1)
    fun i q hq ↦ L.subset hq.1).wBd hl
  have h1 := (hG.bilinear hl (ContinuousLinearMap.id ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ)) hlog).bilinear hl
    (ContinuousLinearMap.id ℝ (E2 →L[ℝ] ℝ)) hlog
  refine h1.congr fun i q hq ↦ ?_
  filter_upwards [(L.isOpen_logDom i).mem_nhds hq] with q' hq'
  exact (chartG_logC (L.target hq'.1) (hq'.2.2.trans_le (L.le_injRad i))).symm

end LogChart

end HearSurface
