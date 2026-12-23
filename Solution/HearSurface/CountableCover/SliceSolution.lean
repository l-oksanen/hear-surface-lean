module

public import Solution.HearSurface.CountableCover.MetricCloseness
public import Solution.HearSurface.CountableCover.SliceLimit
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The solution of the slice equation

Let `b` be a smooth metric on a closed surface `Y`. Let `q₁, …, q_m` be smooth symmetric tensors
that span a complement of the tensors `L_Z b + λ b`.
`exists_conformal_near` solves the equation `F^*γ = ρ (b + ∑ vᵢ qᵢ)` for every metric `γ` near `b`,
with a map `F` of class `C¹`. The map is `F = P(e + z)`: the function `e` is an embedding of `Y`
into a Euclidean space, `P` is a retraction onto `Y`, and `z` is a small displacement.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function
open scoped Manifold ContDiff TauCeti.MetricCInfty

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

local notation "E²" => EuclideanSpace ℝ (Fin 2)

namespace AmbientData

variable (a : AmbientData Y)

local notation "Eₐ" => EuclideanSpace ℝ (Fin a.N)

theorem continuous_of_hBound {V : Type*} [NormedAddCommGroup V] {f : Y → V} {s : ℝ}
    (hf : HBound a.mod f s) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Continuous fun y ↦ s * a.mod y x :=
    continuous_const.mul (a.smooth_e.continuous.sub continuous_const).norm.sqrt
  have h2 := h1.tendsto x
  have h3 : s * a.mod x x = 0 := by simp [mod]
  rw [h3] at h2
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ hf.2 y x) h2

variable {a}

variable {z : Y → EuclideanSpace ℝ (Fin a.N)} {D : Y → EuclideanSpace ℝ (Fin a.N) →L[ℝ] EuclideanSpace ℝ (Fin a.N)}

theorem IsC1With.contDiffOn (h : a.IsC1With z D) (hD : Continuous D) :
    ContDiffOn ℝ 1 (z ∘ a.P) a.T := by
  have h1 : ContinuousOn (fun y ↦ D (a.P y) ∘L a.G y) a.T :=
    (hD.comp_continuousOn a.smooth_P.continuousOn).clm_comp a.continuousOn_G
  rw [show (1 : ℕ∞ω) = 0 + 1 from (zero_add 1).symm, contDiffOn_succ_iff_fderiv_of_isOpen a.isOpen_T]
  refine ⟨fun y hy ↦ (h y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.2 (h1.congr fun y hy ↦ (h y hy).fderiv)

theorem IsC1With.contMDiff (h : a.IsC1With z D) (hD : Continuous D) :
    ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin a.N)) 1 z := fun x ↦ by
  have h1 := ((h.contDiffOn hD).contDiffAt (a.isOpen_T.mem_nhds (a.e_mem x))).contMDiffAt.comp x
    ((a.smooth_e x).of_le (by simp))
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [a.P_e])

theorem IsC1With.mfderiv_apply (h : a.IsC1With z D) (x : Y) (u : E²) :
    (show E² →L[ℝ] EuclideanSpace ℝ (Fin a.N) from mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin a.N)) z x) u = D x (a.J x u) := by
  have h1 := (h (a.e x) (a.e_mem x)).hasMFDerivAt.comp x (a.mdifferentiableAt_e x).hasMFDerivAt
  have h2 : (z ∘ a.P) ∘ a.e = z := funext fun y ↦ by simp [a.P_e]
  rw [h2] at h1
  have h3 : (show E² →L[ℝ] EuclideanSpace ℝ (Fin a.N) from mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin a.N)) z x) u =
      D (a.P (a.e x)) (a.G (a.e x) (a.J x u)) := DFunLike.congr_fun h1.mfderiv u
  rw [h3, a.G_e, a.P_e]

variable (a) in
/-- The function that extends `e ∘ P` by the cutoff function. -/
def Ψ (y : EuclideanSpace ℝ (Fin a.N)) : EuclideanSpace ℝ (Fin a.N) := a.χ y • a.e (a.P y)

theorem Ψ_eq {x : Y} {y : EuclideanSpace ℝ (Fin a.N)} (hy : ‖y - a.e x‖ < a.δ₀) : a.Ψ y = a.e (a.P y) := by
  rw [Ψ, a.χ_eq x y hy, one_smul]

theorem exists_Ψ_bound : ∃ M, C2Bound a.Ψ M :=
  a.exists_c2Bound (a.contDiff_cutoff le_rfl (a.contDiffOn_comp_P le_rfl a.smooth_e))
    (a.hasCompactSupport_cutoff _)

/-- The displacement is Lipschitz with a small constant. -/
theorem IsC1With.lipschitz (h : a.IsC1With z D) {M δ : ℝ} (hM : C2Bound a.Ψ M) (hδ : 0 ≤ δ)
    (hz : ∀ x, ‖z x‖ ≤ δ) (hD : ∀ x, ‖D x‖ ≤ δ) (x y : Y) :
    ‖z x - z y‖ ≤ δ * (M + 2 / a.δ₀ + 1) * ‖a.e x - a.e y‖ := by
  have h0 := norm_nonneg (a.e x - a.e y)
  have hM0 := hM.nonneg
  have hδ₀ := a.δ₀_pos
  rcases lt_or_ge ‖a.e x - a.e y‖ a.δ₀ with hxy | hxy
  · have hball : ∀ p ∈ Metric.ball (a.e y) a.δ₀, p ∈ a.T ∧ ‖a.G p‖ ≤ M := fun p hp ↦ by
      refine ⟨a.mem_T (mem_ball_iff_norm.1 hp), ?_⟩
      have h1 : a.Ψ =ᶠ[𝓝 p] a.e ∘ a.P := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hp] with w hw
        exact Ψ_eq (mem_ball_iff_norm.1 hw)
      rw [G, ← h1.fderiv_eq]
      exact hM.norm_fderiv_le p
    have h2 := (convex_ball (a.e y) a.δ₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := z ∘ a.P) (f' := fun p ↦ D (a.P p) ∘L a.G p) (C := δ * M)
      (fun p hp ↦ (h p (hball p hp).1).hasFDerivWithinAt)
      (fun p hp ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hD _) (hball p hp).2 (norm_nonneg _) hδ))
      (Metric.mem_ball_self hδ₀) (mem_ball_iff_norm.2 hxy)
    simp only [comp_apply, a.P_e] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hδ) h0)
    have : 0 ≤ 2 / a.δ₀ := by positivity
    linarith
  · have h1 : ‖z x - z y‖ ≤ δ * 2 :=
      (norm_sub_le _ _).trans (by linarith [hz x, hz y])
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hδ
    have h2 : 2 ≤ 2 / a.δ₀ * ‖a.e x - a.e y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ₀]
      linarith
    nlinarith [mul_nonneg hM0 h0]

/-- The map `P(e + z)` is injective for a small displacement. -/
theorem IsC1With.injective (h : a.IsC1With z D) {M δ : ℝ} (hM : C2Bound a.Ψ M) (hδ : 0 ≤ δ)
    (hz : ∀ x, ‖z x‖ ≤ δ) (hD : ∀ x, ‖D x‖ ≤ δ) (hδ₀ : δ < a.δ₀)
    (h1 : δ * (M + 2 / a.δ₀ + 1) ≤ 1) (h2 : 2 * ((1 + 1) * M * (δ * (M + 2 / a.δ₀ + 1))) < 1) :
    Injective fun x ↦ a.P (a.e x + z x) := by
  intro x y hxy
  have hM0 := hM.nonneg
  have hd : 0 ≤ δ * (M + 2 / a.δ₀ + 1) := by
    have := a.δ₀_pos
    positivity
  have hδd : δ ≤ δ * (M + 2 / a.δ₀ + 1) := by
    have h3 : 0 ≤ 2 / a.δ₀ := div_nonneg zero_le_two a.δ₀_pos.le
    nlinarith [mul_nonneg hδ hM0, mul_nonneg hδ h3]
  have hzb : HBound (fun x y ↦ ‖a.e x - a.e y‖) z (δ * (M + 2 / a.δ₀ + 1)) :=
    ⟨fun x ↦ (hz x).trans hδd, h.lipschitz hM hδ hz hD⟩
  have hμ : ∀ x y, 0 ≤ ‖a.e x - a.e y‖ := fun _ _ ↦ norm_nonneg _
  have key := (HBound.comp_sub hμ zero_le_one (fun x y ↦ by rw [one_mul]) hM hd
    (hzb.mono hμ h1) ((HBound.zero (V := EuclideanSpace ℝ (Fin a.N))).mono hμ zero_le_one)
      (hzb.congr fun x ↦ sub_zero _)).2 x y
  have hΨ1 : ∀ x, a.Ψ (a.e x + z x) = a.e (a.P (a.e x + z x)) := fun x ↦
    Ψ_eq (x := x) (by simpa using (hz x).trans_lt hδ₀)
  have hΨ2 : ∀ x, a.Ψ (a.e x + 0) = a.e x := fun x ↦ by
    rw [add_zero, Ψ_eq (x := x) (by simpa using a.δ₀_pos), a.P_e]
  dsimp only at key hxy
  rw [hΨ1, hΨ1, hΨ2, hΨ2, hxy, sub_sub_sub_cancel_left, norm_sub_rev] at key
  by_contra hne
  have h3 : 0 < ‖a.e x - a.e y‖ := norm_pos_iff.2 (sub_ne_zero.2 (a.injective_e.ne hne))
  nlinarith

theorem IsC1With.contMDiff_map (h : a.IsC1With z D) (hD : Continuous D)
    (hz : ∀ x, ‖z x‖ < a.δ₀) : ContMDiff (𝓡 2) (𝓡 2) 1 fun x ↦ a.P (a.e x + z x) := fun x ↦ by
  have hT : a.e x + z x ∈ a.T := a.mem_T (x := x) (by simpa using hz x)
  exact ((((a.smooth_P _ hT).contMDiffAt (a.isOpen_T.mem_nhds hT)).of_le (by simp)).comp x
    (((a.smooth_e x).of_le (by simp)).add (h.contMDiff hD x)))

theorem IsC1With.mfderiv_map (h : a.IsC1With z D) (hD : Continuous D)
    (hz : ∀ x, ‖z x‖ < a.δ₀) (x : Y) (u : E²) :
    (show E² →L[ℝ] E² from mfderiv (𝓡 2) (𝓡 2) (fun x ↦ a.P (a.e x + z x)) x) u =
      a.dP (a.e x + z x) (a.J x u + D x (a.J x u)) := by
  have hT : a.e x + z x ∈ a.T := a.mem_T (x := x) (by simpa using hz x)
  have hzd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin a.N)) z x :=
    (h.contMDiff hD x).mdifferentiableAt one_ne_zero
  have h1 := (a.mdifferentiableAt_P hT).hasMFDerivAt.comp x
    ((a.mdifferentiableAt_e x).hasMFDerivAt.add hzd.hasMFDerivAt)
  have h2 : (show E² →L[ℝ] E² from mfderiv (𝓡 2) (𝓡 2) (fun x ↦ a.P (a.e x + z x)) x) u =
      a.dP (a.e x + z x) (a.J x u + (show E² →L[ℝ] EuclideanSpace ℝ (Fin a.N) from mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin a.N)) z x) u) :=
    DFunLike.congr_fun h1.mfderiv u
  rw [h2, h.mfderiv_apply]

end AmbientData

/-- An injective map of class `C¹` between closed surfaces is bijective if the differentials are
injective. -/
theorem bijective_of_injective_mfderiv {F : Y → Y} (hF : ContMDiff (𝓡 2) (𝓡 2) 1 F)
    (hi : Injective F) (hd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 2) F x)) : Bijective F := by
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) 1 F := by
    intro x
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) F x
    let E : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearEquiv.ofInjectiveEndo L.toLinearMap (hd x)).toContinuousLinearEquiv
    exact isLocalDiffeomorphAt_of_mfderiv_eq (n := 1) hF.contMDiffOn isOpen_univ (mem_univ x)
      BoundarylessManifold.isInteriorPoint (by simp) (e := E) (by ext v; rfl)
  have h1 : IsOpen (range F) := hloc.isOpen_range
  have h2 : IsClosed (range F) := (isCompact_range hF.continuous).isClosed
  exact ⟨hi, range_eq_univ.1 (IsClopen.eq_univ ⟨h2, h1⟩ (range_nonempty F))⟩

theorem exists_small_radius {M L r r' s : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hs : 0 < s) : ∃ δ, 0 < δ ∧ ∀ δ', 0 ≤ δ' → δ' ≤ δ → δ' ≤ r ∧ δ' ≤ r' ∧ δ' < s ∧ δ' < 1 ∧
      δ' * L ≤ 1 ∧ 2 * ((1 + 1) * M * (δ' * L)) < 1 := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), t < r ∧ t < r' ∧ t < s ∧ t < 1 ∧ t * L < 1 ∧
      2 * ((1 + 1) * M * (t * L)) < 1 := by
    have c1 : Continuous fun t : ℝ ↦ t * L := by fun_prop
    have c2 : Continuous fun t : ℝ ↦ 2 * ((1 + 1) * M * (t * L)) := by fun_prop
    exact (eventually_lt_nhds hr).and ((eventually_lt_nhds hr').and ((eventually_lt_nhds hs).and
      ((eventually_lt_nhds one_pos).and ((c1.continuousAt.eventually_lt_const (by simp)).and
        (c2.continuousAt.eventually_lt_const (by simp))))))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ / 2, by positivity, fun δ' h0 hδ' ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hb (y := δ') (by
    rw [dist_zero_right, Real.norm_of_nonneg h0]
    linarith)
  exact ⟨a1.le, a2.le, a3, a4, a5.le, a6⟩

/-- **The nonlinear part of the local slice.** Let `q₁, …, q_m` span a complement of the tensors
`L_Z b + λ b`, and let `r > 0`. Then every metric `γ` close to `b` satisfies
`F^*γ = ρ (b + ∑ vᵢ qᵢ)` for a bijective map `F` of class `C¹`, a positive function `ρ` and a vector
`v` with `|v| ≤ r`. -/
theorem exists_conformal_near (b : Metric Y) {m : ℕ} {q : Fin m → SymTensor Y}
    (hq : SpansCokernel b q) {r : ℝ} (hr : 0 < r) :
    ∃ U ∈ 𝓝 b, ∀ γ ∈ U, ∃ (F : Y → Y) (ρ : Y → ℝ) (v : EuclideanSpace ℝ (Fin m)),
      ContMDiff (𝓡 2) (𝓡 2) 1 F ∧ Bijective F ∧ (∀ x, 0 < ρ x) ∧ v ∈ Metric.closedBall 0 r ∧
      ∀ x (u w : TangentSpace (𝓡 2) x),
        γ.inner (F x) (mfderiv (𝓡 2) (𝓡 2) F x u) (mfderiv (𝓡 2) (𝓡 2) F x w) =
          ρ x * (b.inner x u w + ∑ i, v i * (q i).form x u w) := by
  obtain ⟨a⟩ := nonempty_ambientData Y
  obtain ⟨M, hM⟩ := AmbientData.exists_Ψ_bound (a := a)
  obtain ⟨r', hr', β, -, hβ⟩ := exists_metric_family b q
  obtain ⟨δ', hδ', hsmall⟩ := exists_small_radius (M := M) (L := M + 2 / a.δ₀ + 1) hr hr' a.δ₀_pos
  obtain ⟨δ, ε, hδ, hδδ', hε, happ⟩ := a.exists_approximation b hq hδ'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsmall δ hδ.le hδδ'
  refine ⟨_, a.eventually_c2Bound_amb_sub b hε, fun γ hγ ↦ ?_⟩
  obtain ⟨u, hu, hd, he⟩ := happ γ hγ
  obtain ⟨z, D, l, c, hz, hD, hl, hc, hC1, heq⟩ := a.exists_limit b γ q hu hd he
  have hDc := a.continuous_of_hBound hD
  have hzδ : ∀ x, ‖z x‖ < a.δ₀ := fun x ↦ (hz.1 x).trans_lt h3
  have hρ : ∀ x, 0 < 1 + l x := fun x ↦ by
    have h7 := hl.1 x
    rw [Real.norm_eq_abs] at h7
    linarith [neg_abs_le (l x)]
  have hcr : c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r' :=
    mem_closedBall_zero_iff.2 (hc.trans h2)
  have key : ∀ x (u w : TangentSpace (𝓡 2) x),
      γ.inner (a.P (a.e x + z x)) (mfderiv (𝓡 2) (𝓡 2) (fun x ↦ a.P (a.e x + z x)) x u)
        (mfderiv (𝓡 2) (𝓡 2) (fun x ↦ a.P (a.e x + z x)) x w) =
          (1 + l x) * (b.inner x u w + ∑ i, c i * (q i).form x u w) := fun x u w ↦ by
    have e1 := congrArg (fun f : EuclideanSpace ℝ (Fin a.N) →L[ℝ] EuclideanSpace ℝ (Fin a.N) →L[ℝ] ℝ
      ↦ f (a.J x u) (a.J x w)) (heq x)
    have e2 : (coeffSum (fun i x ↦ a.amb (q i) (a.e x)) c x) (a.J x u) (a.J x w) =
        ∑ i, c i * (q i).form x u w := by
      rw [coeffSum, _root_.sum_apply, _root_.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) (a.amb_e_J (q i) x u w)
    have e3 : (1 + l x) * (a.amb b.toSymmetricSection (a.e x) (a.J x u) (a.J x w) +
        (coeffSum (fun i x ↦ a.amb (q i) (a.e x)) c x) (a.J x u) (a.J x w)) =
          (1 + l x) * (b.inner x u w + ∑ i, c i * (q i).form x u w) := by
      rw [e2, a.inner_eq_amb]
    have e4 : ∀ u w : E², trilin (a.amb γ.toSymmetricSection (a.e x + z x)) (a.A x + D x) (a.A x + D x)
        (a.J x u) (a.J x w) = SymTensor.formAt γ.toSymmetricSection (a.P (a.e x + z x))
          (a.dP (a.e x + z x) (a.J x u + D x (a.J x u)))
          (a.dP (a.e x + z x) (a.J x w + D x (a.J x w))) := fun u w ↦ by
      rw [a.amb_eq_pull _ (x := x) (by simpa using hzδ x), trilin_apply, a.pull_apply,
        _root_.add_apply, _root_.add_apply, a.A_J, a.A_J]
    refine Eq.trans ?_ ((e4 u w).symm.trans (e1.trans e3))
    exact (toSymmetricSection_form γ _ _ _).symm.trans
      (congrArg₂ (fun p p' : E² ↦ SymTensor.formAt γ.toSymmetricSection (a.P (a.e x + z x)) p p')
        (hC1.mfderiv_map hDc hzδ x u) (hC1.mfderiv_map hDc hzδ x w))
  have hinj : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 2) (fun x ↦ a.P (a.e x + z x)) x) := fun x ↦ by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    by_contra h0
    have h7 := key x v v
    rw [hv, map_zero, ← hβ c hcr] at h7
    exact (mul_pos (hρ x) ((β c).pos x v h0)).ne h7
  have hF := hC1.contMDiff_map hDc hzδ
  exact ⟨fun x ↦ a.P (a.e x + z x), fun x ↦ 1 + l x, c, hF, bijective_of_injective_mfderiv hF
    (hC1.injective hM hδ.le hz.1 hD.1 h3 h5 h6) hinj, hρ, mem_closedBall_zero_iff.2 (hc.trans h1),
    key⟩

end HearSurface
