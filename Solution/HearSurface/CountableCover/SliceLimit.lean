module

public import Solution.HearSurface.CountableCover.SliceIteration

/-!
# The limit of the approximate solutions of the slice equation

* `AmbientData.IsC1With z D`: the function `z` on the surface is of class `C¹`, and `D` is the
  differential of `z`, read in the ambient space.
* `AmbientData.exists_limit`: the approximate solutions converge to a solution of class `C¹`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function
open scoped Manifold ContDiff

/-- A sequence of functions with geometric increments converges uniformly. -/
theorem exists_uniform_limit {X V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    {f : ℕ → X → V} {K : ℝ} (h : ∀ k x, ‖f (k + 1) x - f k x‖ ≤ K / 2 / 2 ^ k) :
    ∃ g : X → V, ∀ k x, ‖f k x - g x‖ ≤ K / 2 ^ k := by
  have h1 : ∀ x k, dist (f k x) (f (k + 1) x) ≤ K / 2 / 2 ^ k := fun x k ↦ by
    rw [dist_comm, dist_eq_norm]
    exact h k x
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (h1 x))
  refine ⟨g, fun k x ↦ ?_⟩
  rw [← dist_eq_norm]
  exact dist_le_of_le_geometric_two_of_tendsto (h1 x) (hg x) k

theorem tendsto_div_two_pow (K : ℝ) : Tendsto (fun k : ℕ ↦ K / 2 ^ k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem tendsto_of_norm_sub_le {V : Type*} [NormedAddCommGroup V] {f : ℕ → V} {g : V} {K : ℝ}
    (h : ∀ k, ‖f k - g‖ ≤ K / 2 ^ k) : Tendsto f atTop (𝓝 g) :=
  tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _) h (tendsto_div_two_pow K))

theorem tendsto_clm_apply {ι V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ι → V →L[ℝ] W} {g : ι → V} {F : V →L[ℝ] W} {v : V}
    {l : Filter ι} (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun i ↦ f i (g i)) l (𝓝 (F v)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (F, v)).comp (hf.prodMk_nhds hg)

theorem HBound.of_tendsto {X V : Type*} [NormedAddCommGroup V] {μ : X → X → ℝ}
    {f : ℕ → X → V} {g : X → V} {s : ℝ} (hf : ∀ k, HBound μ (f k) s)
    (h : ∀ x, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) : HBound μ g s :=
  ⟨fun x ↦ le_of_tendsto (h x).norm (Eventually.of_forall fun k ↦ (hf k).1 x),
    fun x y ↦ le_of_tendsto ((h x).sub (h y)).norm (Eventually.of_forall fun k ↦ (hf k).2 x y)⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

local notation "E²" => EuclideanSpace ℝ (Fin 2)

namespace AmbientData

variable (a : AmbientData Y)

local notation "Eₐ" => EuclideanSpace ℝ (Fin a.N)

local instance instNormedGroupBilinB : NormedAddCommGroup (Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceBilinB : NormedSpace ℝ (Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The differential of the map `e ∘ P`. -/
def G (y : Eₐ) : Eₐ →L[ℝ] Eₐ := fderiv ℝ (a.e ∘ a.P) y

theorem continuousOn_G : ContinuousOn a.G a.T :=
  (a.contDiffOn_comp_P le_rfl a.smooth_e).continuousOn_fderiv_of_isOpen a.isOpen_T (by simp)

theorem G_apply {y : Eₐ} (hy : y ∈ a.T) (v : Eₐ) : a.G y v = a.J (a.P y) (a.dP y v) :=
  DFunLike.congr_fun (a.fderiv_comp_P hy (a.mdifferentiableAt_e (a.P y))).fderiv v

theorem G_e (x : Y) (u : E²) : a.G (a.e x) (a.J x u) = a.J x u := by
  rw [a.G_apply (a.e_mem x), a.dP_J, a.P_e]

/-- The function `z` is differentiable with the differential `D`, read in the ambient space. -/
def IsC1With (z : Y → Eₐ) (D : Y → Eₐ →L[ℝ] Eₐ) : Prop :=
  ∀ y ∈ a.T, HasFDerivAt (z ∘ a.P) (D (a.P y) ∘L a.G y) y

theorem isC1With_dd {z : Y → Eₐ} (hz : MDifferentiable (𝓡 2) 𝓘(ℝ, Eₐ) z) :
    a.IsC1With z (a.dd z) := fun y hy ↦ by
  have h1 := a.fderiv_comp_P hy (hz (a.P y))
  convert h1 using 1
  ext1 v
  rw [ContinuousLinearMap.comp_apply, a.G_apply hy, a.dd_J (hz _)]
  rfl

theorem IsC1With.of_tendsto {z : ℕ → Y → Eₐ} {D : ℕ → Y → Eₐ →L[ℝ] Eₐ} {z' : Y → Eₐ}
    {D' : Y → Eₐ →L[ℝ] Eₐ} {K : ℝ} (h : ∀ k, a.IsC1With (z k) (D k))
    (hz : ∀ k x, ‖z k x - z' x‖ ≤ K / 2 ^ k) (hD : ∀ k x, ‖D k x - D' x‖ ≤ K / 2 ^ k) :
    a.IsC1With z' D' := fun y hy ↦ by
  let s : Set Eₐ := a.T ∩ a.G ⁻¹' Metric.ball (a.G y) 1
  have hs : IsOpen s := a.continuousOn_G.isOpen_inter_preimage a.isOpen_T Metric.isOpen_ball
  have hys : y ∈ s := ⟨hy, Metric.mem_ball_self one_pos⟩
  have hG : ∀ p ∈ s, ‖a.G p‖ ≤ ‖a.G y‖ + 1 := fun p hp ↦ by
    have h1 : ‖a.G p - a.G y‖ < 1 := mem_ball_iff_norm.1 hp.2
    linarith [norm_sub_norm_le (a.G p) (a.G y)]
  refine hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fun k ↦ z k ∘ a.P)
    (f' := fun k p ↦ D k (a.P p) ∘L a.G p) (g' := fun p ↦ D' (a.P p) ∘L a.G p) hs ?_
    (fun k p hp ↦ h k p hp.1) (fun p _ ↦ tendsto_of_norm_sub_le fun k ↦ hz k (a.P p)) hys
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h2 := (tendsto_div_two_pow K).mul_const (‖a.G y‖ + 1)
  rw [zero_mul] at h2
  filter_upwards [h2.eventually_lt_const hε] with k hk p hp
  rw [dist_comm, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_).trans_lt hk
  exact mul_le_mul (hD k _) (hG p hp) (norm_nonneg _) ((norm_nonneg _).trans (hD k (a.P p)))

variable {m : ℕ}

/-- **The limit of the approximate solutions.** The limit solves the slice equation. -/
theorem exists_limit (b γ : Metric Y) (q : Fin m → SymTensor Y) {δ : ℝ}
    {u : ℕ → Unknown Y m} (hu : ∀ k, a.Small (u k) δ)
    (hd : ∀ k, a.Small (u (k + 1) - u k) (δ / 2 / 2 ^ k))
    (he : ∀ k, a.linPart b q (u (k + 1)) = -a.remPart b γ q (u k)) :
    ∃ (z : Y → Eₐ) (D : Y → Eₐ →L[ℝ] Eₐ) (l : Y → ℝ) (c : EuclideanSpace ℝ (Fin m)),
      HBound a.mod z δ ∧ HBound a.mod D δ ∧ HBound a.mod l δ ∧ ‖c‖ ≤ δ ∧ a.IsC1With z D ∧
      ∀ x, trilin (a.amb γ.toSymmetricSection (a.e x + z x)) (a.A x + D x) (a.A x + D x) =
        (1 + l x) • (a.amb b.toSymmetricSection (a.e x) +
          coeffSum (fun i x ↦ a.amb (q i) (a.e x)) c x) := by
  obtain ⟨z, hz⟩ := exists_uniform_limit (f := fun k ↦ a.disp (u k).1) (K := δ) fun k x ↦ by
    have h1 := (hd k).2.1.1 x
    rwa [show (u (k + 1) - u k).1 = (u (k + 1)).1 - (u k).1 from rfl, a.disp_sub] at h1
  obtain ⟨D, hD⟩ := exists_uniform_limit (f := fun k ↦ a.dd (a.disp (u k).1)) (K := δ)
    fun k x ↦ by
      have h1 := (hd k).2.2.1.1 x
      rwa [show (u (k + 1) - u k).1 = (u (k + 1)).1 - (u k).1 from rfl, a.dd_disp_sub] at h1
  obtain ⟨l, hl⟩ := exists_uniform_limit (f := fun k x ↦ (u k).2.1 x) (K := δ)
    fun k x ↦ (hd k).2.2.2.1.1 x
  obtain ⟨c, hc⟩ := exists_uniform_limit (X := Unit) (f := fun k _ ↦ (u k).2.2) (K := δ)
    fun k _ ↦ (hd k).2.2.2.2
  have tz : ∀ x, Tendsto (fun k ↦ a.disp (u k).1 x) atTop (𝓝 (z x)) := fun x ↦
    tendsto_of_norm_sub_le fun k ↦ hz k x
  have tD : ∀ x, Tendsto (fun k ↦ a.dd (a.disp (u k).1) x) atTop (𝓝 (D x)) := fun x ↦
    tendsto_of_norm_sub_le fun k ↦ hD k x
  have tl : ∀ x, Tendsto (fun k ↦ (u k).2.1 x) atTop (𝓝 (l x)) := fun x ↦
    tendsto_of_norm_sub_le fun k ↦ hl k x
  have tc : Tendsto (fun k ↦ (u k).2.2) atTop (𝓝 (c ())) :=
    tendsto_of_norm_sub_le fun k ↦ hc k ()
  refine ⟨z, D, l, c (), HBound.of_tendsto (fun k ↦ (hu k).2.1) tz,
    HBound.of_tendsto (fun k ↦ (hu k).2.2.1) tD, HBound.of_tendsto (fun k ↦ (hu k).2.2.2.1) tl,
    le_of_tendsto tc.norm (Eventually.of_forall fun k ↦ (hu k).2.2.2.2),
    IsC1With.of_tendsto a (fun k ↦ a.isC1With_dd fun x ↦ a.mdifferentiableAt_disp _ x) hz hD,
    fun x ↦ ?_⟩
  ext v w
  set B := a.amb b.toSymmetricSection with hB
  set B' := a.amb γ.toSymmetricSection with hB'
  have hB'c : Continuous B' := (a.contDiff_amb _).continuous
  have tQ : Tendsto (fun k ↦ coeffSum (fun i x ↦ a.amb (q i) (a.e x)) (u k).2.2 x v w) atTop
      (𝓝 (coeffSum (fun i x ↦ a.amb (q i) (a.e x)) (c ()) x v w)) := by
    have h1 : ∀ c : EuclideanSpace ℝ (Fin m), coeffSum (fun i x ↦ a.amb (q i) (a.e x)) c x v w =
        ∑ i, c i * a.amb (q i) (a.e x) v w := fun c ↦ by
      rw [coeffSum, _root_.sum_apply, _root_.sum_apply]
      rfl
    simp only [h1]
    exact tendsto_finsetSum _ fun i _ ↦
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.tendsto _).comp
        tc).mul_const _
  have tDv : ∀ v, Tendsto (fun k ↦ a.dd (a.disp (u k).1) x v) atTop (𝓝 (D x v)) := fun v ↦
    tendsto_clm_apply (tD x) tendsto_const_nhds
  -- The linear part converges.
  have hL : Tendsto (fun k ↦ a.linPart b q (u k) x v w) atTop
      (𝓝 (fderiv ℝ B (a.e x) (z x) (a.A x v) (a.A x w) + B (a.e x) (D x v) (a.A x w) +
        B (a.e x) (a.A x v) (D x w) - l x * B (a.e x) v w -
          coeffSum (fun i x ↦ a.amb (q i) (a.e x)) (c ()) x v w)) := by
    have h1 : ∀ k, a.linPart b q (u k) x v w =
        fderiv ℝ B (a.e x) (a.disp (u k).1 x) (a.A x v) (a.A x w) +
          B (a.e x) (a.dd (a.disp (u k).1) x v) (a.A x w) +
          B (a.e x) (a.A x v) (a.dd (a.disp (u k).1) x w) - (u k).2.1 x * B (a.e x) v w -
          coeffSum (fun i x ↦ a.amb (q i) (a.e x)) (u k).2.2 x v w := fun k ↦ by
      rw [linPart, amb_lieTensor]
      rfl
    simp only [h1]
    refine ((((?_ : Tendsto _ _ _).add ?_).add ?_).sub ((tl x).mul_const _)).sub tQ
    · exact tendsto_clm_apply (tendsto_clm_apply
        (((fderiv ℝ B (a.e x)).continuous.tendsto _).comp (tz x)) tendsto_const_nhds)
          tendsto_const_nhds
    · exact tendsto_clm_apply (((B (a.e x)).continuous.tendsto _).comp (tDv v)) tendsto_const_nhds
    · exact ((B (a.e x) (a.A x v)).continuous.tendsto _).comp (tDv w)
  -- The nonlinear part converges.
  have hN : Tendsto (fun k ↦ trilin (B' (a.e x + a.disp (u k).1 x))
      (a.A x + a.dd (a.disp (u k).1) x) (a.A x + a.dd (a.disp (u k).1) x) v w -
        (1 + (u k).2.1 x) * (B (a.e x) v w +
          coeffSum (fun i x ↦ a.amb (q i) (a.e x)) (u k).2.2 x v w)) atTop
      (𝓝 (trilin (B' (a.e x + z x)) (a.A x + D x) (a.A x + D x) v w -
        (1 + l x) * (B (a.e x) v w +
          coeffSum (fun i x ↦ a.amb (q i) (a.e x)) (c ()) x v w))) := by
    refine Tendsto.sub ?_ (((tl x).const_add 1).mul (tQ.const_add _))
    have h1 : ∀ (g : Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) (p : Eₐ →L[ℝ] Eₐ),
        trilin g (a.A x + p) (a.A x + p) v w = g (a.A x v + p v) (a.A x w + p w) :=
      fun _ _ ↦ rfl
    simp only [h1]
    exact tendsto_clm_apply (tendsto_clm_apply
      ((hB'c.tendsto _).comp ((tz x).const_add (a.e x))) ((tDv v).const_add (a.A x v)))
        ((tDv w).const_add (a.A x w))
  have h0 := hL.sub (hL.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at h0
  have h2 : ∀ k, trilin (B' (a.e x + a.disp (u k).1 x))
      (a.A x + a.dd (a.disp (u k).1) x) (a.A x + a.dd (a.disp (u k).1) x) v w -
        (1 + (u k).2.1 x) * (B (a.e x) v w +
          coeffSum (fun i x ↦ a.amb (q i) (a.e x)) (u k).2.2 x v w) =
      a.linPart b q (u k) x v w - a.linPart b q (u (k + 1)) x v w := fun k ↦ by
    have h3 : a.linPart b q (u (k + 1)) x v w = -a.remPart b γ q (u k) x v w := by
      rw [he k]
      rfl
    have h4 := congrArg (fun f : Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ ↦ f v w) (a.remPart_eq b γ q (u k) x)
    have h5 : a.remPart b γ q (u k) x v w = trilin (B' (a.e x + a.disp (u k).1 x))
      (a.A x + a.dd (a.disp (u k).1) x) (a.A x + a.dd (a.disp (u k).1) x) v w -
        (1 + (u k).2.1 x) * (B (a.e x) v w +
          coeffSum (fun i x ↦ a.amb (q i) (a.e x)) (u k).2.2 x v w) -
        a.linPart b q (u k) x v w := h4
    linarith
  exact sub_eq_zero.1 (tendsto_nhds_unique hN (h0.congr fun k ↦ (h2 k).symm))

end AmbientData

end HearSurface
