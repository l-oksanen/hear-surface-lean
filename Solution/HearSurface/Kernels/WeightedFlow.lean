module

public import Solution.HearSurface.Kernels.WeightedBounds
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive

/-!
# Weighted derivative bounds of flows, inverse maps and parametric integrals

The classes `WBd` and `WMap` of `Solution.HearSurface.Kernels.WeightedBounds` are closed under the
operations of Step 1 of the proof of Lemma 23:

* `WMap.flow`: the flow of a family of vector fields of the second class is of the second class.
  The proof is by induction on the order: the differential of the flow, applied to a vector of
  length at most `λ^{-1}`, is a component of the flow of the tangent lift of the vector field.
* `WMap.rightInverse`: the inverse maps of a family of the second class with bounded inverse
  differentials are of the second class.
* `WBd.integral`: integrals over `[0, 1]` of a family of the first class.
-/

@[expose] public noncomputable section

namespace HearSurface

open Set Filter Topology
open scoped ContDiff Nat NNReal

/-! ### Affine families -/

section Affine

variable {κ : Type*} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {lam : κ → ℝ} {D : κ → Set E}

/-- Constant families with bounded values. -/
theorem WBd.const (hl : ∀ k, 1 ≤ lam k) (N : ℕ) {c : κ → F} {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) :
    WBd lam N 0 D fun k _ ↦ c k := by
  refine ⟨fun _ _ _ ↦ contDiffAt_const, fun a _ ↦ ⟨max C 0, fun k x _ ↦ ?_⟩⟩
  have h1 : 1 ≤ lam k ^ (a + 0) := one_le_pow₀ (hl k)
  rcases a with - | a
  · simpa using Or.inl (hc k)
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simpa using mul_nonneg (le_max_right C 0) (zero_le_one.trans h1)

/-- Affine families with a fixed linear part and bounded values are in the second class. -/
theorem WMap.affine (hl : ∀ k, 1 ≤ lam k) (N : ℕ) (L : E →L[ℝ] F) (b : κ → F) {C : ℝ}
    (hC : ∀ k, ∀ x ∈ D k, ‖L x + b k‖ ≤ C) : WMap lam N D fun k x ↦ L x + b k := by
  have hs : ∀ k, ∀ x ∈ D k, ContDiffAt ℝ ∞ (fun x ↦ L x + b k) x := fun k x _ ↦
    (L.contDiff.add contDiff_const).contDiffAt
  refine (WMap.of_fderiv (N := N) hs hC ?_).mono (Nat.le_succ N) fun _ ↦ subset_rfl
  have : ∀ k, fderiv ℝ (fun x ↦ L x + b k) = fun _ ↦ L := fun k ↦ by
    funext x; rw [fderiv_add_const, L.fderiv]
  simp only [this]
  exact WBd.const hl N fun _ ↦ le_rfl

/-- Linear families in the second class. -/
theorem WMap.linear (hl : ∀ k, 1 ≤ lam k) (N : ℕ) (L : E →L[ℝ] F) {C : ℝ}
    (hC : ∀ k, ∀ x ∈ D k, ‖L x‖ ≤ C) : WMap lam N D fun _ x ↦ L x := by
  simpa using WMap.affine (D := D) hl N L (fun _ ↦ 0) (by simpa using hC)

/-- The rescaled linear family `x ↦ λ L x` is in the first class where it is bounded. -/
theorem WBd.smul_linear (hl : ∀ k, 1 ≤ lam k) (N : ℕ) (L : E →L[ℝ] F) {C : ℝ}
    (hC : ∀ k, ∀ x ∈ D k, ‖lam k • L x‖ ≤ C) : WBd lam N 0 D fun k x ↦ lam k • L x := by
  refine ⟨fun k x _ ↦ (L.contDiff.const_smul (lam k)).contDiffAt, fun a _ ↦ ?_⟩
  rcases a with - | a
  · exact ⟨C, fun k x hx ↦ by simpa using hC k x hx⟩
  refine ⟨‖L‖, fun k x _ ↦ ?_⟩
  have hl0 : 0 ≤ lam k := zero_le_one.trans (hl k)
  have hf : fderiv ℝ (fun x ↦ lam k • L x) = fun _ ↦ lam k • L := by
    funext x; exact (L.hasFDerivAt.const_smul (lam k)).fderiv
  rw [← norm_iteratedFDeriv_fderiv, hf]
  rcases a with - | a
  · rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg hl0]
    simp [mul_comm]
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simpa using mul_nonneg (norm_nonneg L) (pow_nonneg hl0 _)

end Affine

/-! ### Inverse maps -/

section Inverse

variable {κ : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {lam : κ → ℝ} {N : ℕ} {D D' : κ → Set E}

/-- **Inverse maps in the second class.** If `F_k ∘ L_k = id` near the points of `D k`, the maps
`L_k` are bounded on `D k` and map `D k` into `D' k`, and the inverse differentials of `F_k` are
bounded on `D' k`, then the bounds of `F` give the bounds of `L`. -/
theorem WMap.rightInverse (hl : ∀ k, 1 ≤ lam k) {F L : κ → E → E} (hF : WMap lam (N + 1) D' F)
    (hLs : ∀ k, ∀ y ∈ D k, ContDiffAt ℝ ∞ (L k) y) (hm : ∀ k, MapsTo (L k) (D k) (D' k))
    (hFL : ∀ k, ∀ y ∈ D k, ∀ᶠ y' in 𝓝 y, F k (L k y') = y') {C₀ : ℝ}
    (h0 : ∀ k, ∀ y ∈ D k, ‖L k y‖ ≤ C₀) {B : ℝ}
    (hinv : ∀ k, ∀ x ∈ D' k, ∃ A : E →L[ℝ] E, ‖A‖ ≤ B ∧ A ∘L fderiv ℝ (F k) x = .id ℝ E ∧
      fderiv ℝ (F k) x ∘L A = .id ℝ E) :
    WMap lam (N + 1) D L := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C₁, hC₁⟩ : ∃ C, ∀ k, ∀ x ∈ D' k, ‖fderiv ℝ (F k) x‖ ≤ C :=
    (hF.2 1 (by omega)).imp fun C hC k x hx ↦ by
      have := hC k x hx
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, Nat.sub_self, pow_zero,
        mul_one] at this
  -- the compact set of the differentials
  set S : Set ((E →L[ℝ] E) × (E →L[ℝ] E)) :=
    {p | ‖p.1‖ ≤ C₁ ∧ ‖p.2‖ ≤ B ∧ p.2 ∘L p.1 = .id ℝ E ∧ p.1 ∘L p.2 = .id ℝ E} with hS
  have hSc : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine (isClosed_le continuous_fst.norm continuous_const).inter
        ((isClosed_le continuous_snd.norm continuous_const).inter
          ((isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ continuous_const)))
      · exact continuous_snd.clm_comp continuous_fst
      · exact continuous_fst.clm_comp continuous_snd
    · refine (Metric.isBounded_closedBall (x := 0) (r := max C₁ B)).subset fun p hp ↦ ?_
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le_max hp.1 hp.2.1
  set K := Prod.fst '' S
  have hK : IsCompact K := hSc.image continuous_fst
  set U : Set (E →L[ℝ] E) := {A | A.IsInvertible}
  have hUo : IsOpen U := ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := E)
  have hinvb : ∀ p ∈ S, p.1.IsInvertible := fun p hp ↦
    ⟨ContinuousLinearEquiv.ofContinuousLinearMap p.1 p.2 hp.2.2.2 hp.2.2.1, rfl⟩
  have hKU : K ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩; exact hinvb p hp
  have hΦ : ContDiffOn ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) U :=
    fun A hA ↦ hA.contDiffAt_map_inverse.contDiffWithinAt
  have hmem : ∀ k, ∀ x ∈ D' k, fderiv ℝ (F k) x ∈ K := fun k x hx ↦ by
    obtain ⟨A, h1, h2, h3⟩ := hinv k x hx
    exact ⟨(_, A), ⟨hC₁ k x hx, h1, h2, h3⟩, rfl⟩
  have key : ∀ n ≤ N + 1, WMap lam n D L := by
    intro n
    induction n with
    | zero => exact fun _ ↦ WMap.of_bound hLs h0
    | succ n ih =>
      intro hn
      refine WMap.of_fderiv hLs h0 ?_
      have h1 : WBd lam n 0 D fun k ↦ fderiv ℝ (F k) ∘ L k :=
        (hF.fderiv_wBd.mono hl (by omega) le_rfl fun _ ↦ subset_rfl).comp hl (ih (by omega)) hm
      refine (h1.fixed_comp hl hUo hΦ hK hKU fun k y hy ↦ hmem k _ (hm k hy)).congr
        fun k y hy ↦ ?_
      have hev : ∀ᶠ y' in 𝓝 y, (∀ᶠ z in 𝓝 y', F k (L k z) = z) ∧ DifferentiableAt ℝ (L k) y' ∧
          DifferentiableAt ℝ (F k) (L k y') ∧ fderiv ℝ (F k) (L k y') ∈ U := by
        have hFd := hF.1 k _ (hm k hy)
        have hc := (hLs k y hy).continuousAt
        refine (hFL k y hy).eventually_nhds.and (((((hLs k y hy).of_le (m := 1) (by simp)).eventually
          (by simp)).mono fun y hy ↦ hy.differentiableAt one_ne_zero).and
          ((hc.eventually (((hFd.of_le (m := 1) (by simp)).eventually (by simp)).mono
            fun y hy ↦ hy.differentiableAt one_ne_zero)).and ?_))
        exact hc.eventually ((hFd.continuousAt_fderiv (by simp)).eventually
          (hUo.mem_nhds (hKU (hmem k _ (hm k hy)))))
      filter_upwards [hev] with y' ⟨e1, e2, e3, e4⟩
      have h2 : fderiv ℝ (F k) (L k y') ∘L fderiv ℝ (L k) y' = .id ℝ E := by
        rw [← fderiv_comp y' e3 e2]
        have : (F k ∘ L k) =ᶠ[𝓝 y'] id := e1
        rw [this.fderiv_eq, fderiv_id]
      obtain ⟨M, hM⟩ := e4
      show _ = ContinuousLinearMap.inverse (fderiv ℝ (F k) (L k y'))
      rw [← hM] at h2 ⊢
      rw [ContinuousLinearMap.inverse_equiv]
      ext v
      have := congrArg M.symm (DFunLike.congr_fun h2 v)
      simpa using this
  exact key _ le_rfl

end Inverse

/-! ### Flows -/

section Flow

universe u

section Slice

variable {E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The differential in the second variable. -/
theorem fderiv_slice_right {G : T × E → F} {p : T × E} (h : DifferentiableAt ℝ G p) :
    fderiv ℝ (fun y ↦ G (p.1, y)) p.2 = (fderiv ℝ G p).comp (.inr ℝ T E) :=
  (HasFDerivAt.comp p.2 (f := fun y ↦ (p.1, y)) (g := G) h.hasFDerivAt
    (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

/-- The differential in the first variable. -/
theorem fderiv_slice_left {G : T × E → F} {p : T × E} (h : DifferentiableAt ℝ G p) :
    fderiv ℝ (fun s ↦ G (s, p.2)) p.1 = (fderiv ℝ G p).comp (.inl ℝ T E) :=
  (HasFDerivAt.comp p.1 (f := fun s ↦ (s, p.2)) (g := G) h.hasFDerivAt
    (hasFDerivAt_prodMk_left p.1 p.2)).fderiv

/-- A map that is smooth at a point is differentiable near it. -/
theorem eventually_differentiableAt {G : E → F} {p : E} (h : ContDiffAt ℝ ∞ G p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ G q :=
  ((h.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hy ↦
    hy.differentiableAt one_ne_zero

/-- **The variational equation.** If `∂_s G(s, y) = X(G(s, y))` near `(t, x)`, then the
differential of `G` in `y`, applied to `v`, solves the linearized equation. -/
theorem hasDerivAt_fderiv_flow {G : ℝ × E → E} {X : E → E} {t : ℝ} {x : E}
    (hG : ContDiffAt ℝ ∞ G (t, x)) (hX : DifferentiableAt ℝ X (G (t, x)))
    (hode : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s ↦ G (s, y)) (X (G (t, y))) t) (v : E) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ G (s, y)) x v)
      (fderiv ℝ X (G (t, x)) (fderiv ℝ (fun y ↦ G (t, y)) x v)) t := by
  have hGd := hG.differentiableAt (by simp)
  have hev := eventually_differentiableAt hG
  have hD : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (t, x)) (t, x) :=
    ((hG.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ G (t, x) := hG.isSymmSndFDerivAt (by simp)
  -- the derivative in time of the differential
  have h1 : HasDerivAt (fun s ↦ fderiv ℝ G (s, x) (0, v))
      (fderiv ℝ (fderiv ℝ G) (t, x) (1, 0) (0, v)) t := by
    have hc : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (ContinuousLinearMap.apply ℝ E ((0 : ℝ), v)).hasFDerivAt.comp_hasDerivAt t
      (hD.comp_hasDerivAt (f := fun s : ℝ ↦ (s, x)) t hc)
  -- the differential of the time derivative
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ G (t, y) (1, 0))
      (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp
        (fderiv ℝ (fderiv ℝ G) (t, x))).comp (.inr ℝ ℝ E)) x :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt.comp x
      (hD.comp x (f := fun y ↦ (t, y)) (hasFDerivAt_prodMk_right t x))
  have h3 : HasFDerivAt (fun y ↦ X (G (t, y)))
      ((fderiv ℝ X (G (t, x))).comp (fderiv ℝ (fun y ↦ G (t, y)) x)) x :=
    hX.hasFDerivAt.comp x (f := fun y ↦ G (t, y)) (hGd.comp x (f := fun y ↦ (t, y))
      (hasFDerivAt_prodMk_right t x).differentiableAt).hasFDerivAt
  have heq : (fun y ↦ fderiv ℝ G (t, y) (1, 0)) =ᶠ[𝓝 x] fun y ↦ X (G (t, y)) := by
    have hy : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G (t, y) :=
      (Continuous.prodMk_right t).continuousAt.eventually hev
    filter_upwards [hode, hy] with y e1 e2
    have := fderiv_slice_left (p := (t, y)) e2
    have h4 := congrArg (fun L ↦ L 1) this
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h4
    rw [← h4]
    simpa using e1.deriv
  have h5 := DFunLike.congr_fun ((h2.congr_of_eventuallyEq heq.symm).unique h3) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.apply_apply] at h5
  rw [← h5, hsymm (0, v) (1, 0)]
  refine h1.congr_of_eventuallyEq ?_
  have hs : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ G (s, x) :=
    (Continuous.prodMk_left x).continuousAt.eventually hev
  filter_upwards [hs] with s hs
  rw [fderiv_slice_right (p := (s, x)) hs]
  simp

end Slice

/-- **The flow of a family of the second class.** Let `Φ_k(t, ·)`, `0 ≤ t ≤ 1`, be the flow of the
vector field `X_k` with initial data in an open set `D k`, with values in a bounded set `V k` on
which `X` is in the second class. Then the maps `Φ_k(t, ·)` are in the second class, uniformly in
`t`. -/
theorem WMap.flow (N : ℕ) : ∀ {κ : Type*} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : κ → ℝ} (_ : ∀ k, 1 ≤ lam k) {V D : κ → Set E} {X : κ → E → E} {Φ : κ → ℝ → E → E}
    (_ : ∀ k, IsOpen (D k)) (_ : WMap lam (N + 1) V X)
    (_ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D k, ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ Φ k p.1 p.2) (t, x))
    (_ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D k, HasDerivAt (fun s ↦ Φ k s x) (X k (Φ k t x)) t)
    (_ : ∀ k, ∀ x ∈ D k, Φ k 0 x = x) (_ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D k, Φ k t x ∈ V k)
    (_ : ∃ C, ∀ k, ∀ x ∈ V k, ‖x‖ ≤ C),
    WMap (fun p : κ × Icc (0 : ℝ) 1 ↦ lam p.1) N (fun p ↦ D p.1) fun p ↦ Φ p.1 p.2 := by
  induction N with
  | zero =>
    intro κ E _ _ lam hl V D X Φ hD hX hs hode h0 hV ⟨C, hC⟩
    exact WMap.of_bound (fun p x hx ↦ (hs p.1 p.2 p.2.2 x hx).comp x
      (contDiff_const.prodMk contDiff_id).contDiffAt)
      fun p x hx ↦ hC p.1 _ (hV p.1 p.2 p.2.2 x hx)
  | succ N ih =>
    intro κ E _ _ lam hl V D X Φ hD hX hs hode h0 hV ⟨C, hC⟩
    have hl0 : ∀ k, 0 < lam k := fun k ↦ zero_lt_one.trans_le (hl k)
    have hDV : ∀ k, D k ⊆ V k := fun k x hx ↦ by
      have := hV k 0 (by simp) x hx
      rwa [h0 k x hx] at this
    obtain ⟨K, hK0, hK⟩ : ∃ K ≥ (0 : ℝ), ∀ k, ∀ x ∈ V k, ‖fderiv ℝ (X k) x‖ ≤ K := by
      obtain ⟨K, hK⟩ := hX.2 1 (by omega)
      refine ⟨max K 0, le_max_right _ _, fun k x hx ↦ ?_⟩
      have := hK k x hx
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, Nat.sub_self, pow_zero,
        mul_one] at this
      exact this.trans (le_max_left _ _)
    set R := Real.exp K
    have hvar : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D k, ∀ v, HasDerivAt
        (fun s ↦ fderiv ℝ (Φ k s) x v) (fderiv ℝ (X k) (Φ k t x) (fderiv ℝ (Φ k t) x v)) t := by
      intro k t ht x hx v
      exact hasDerivAt_fderiv_flow (G := fun p : ℝ × E ↦ Φ k p.1 p.2) (hs k t ht x hx)
        ((hX.1 k _ (hV k t ht x hx)).differentiableAt (by simp))
        (mem_of_superset ((hD k).mem_nhds hx) fun y hy ↦ hode k t ht y hy) v
    have hid : ∀ k, ∀ x ∈ D k, fderiv ℝ (Φ k 0) x = .id ℝ E := fun k x hx ↦ by
      have : Φ k 0 =ᶠ[𝓝 x] id := mem_of_superset ((hD k).mem_nhds hx) fun y hy ↦ h0 k y hy
      rw [this.fderiv_eq, fderiv_id]
    have hgr : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D k, ∀ v, ‖fderiv ℝ (Φ k t) x v‖ ≤ R * ‖v‖ := by
      intro k t ht x hx v
      have h := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := 1) (δ := ‖v‖) (K := K)
        (ε := 0) (f := fun s ↦ fderiv ℝ (Φ k s) x v)
        (fun s hs ↦ (hvar k s hs x hx v).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hvar k s (Ico_subset_Icc_self hs) x hx v).hasDerivWithinAt)
        (by simp [hid k x hx])
        (fun s hs ↦ by
          rw [add_zero]
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (hK k _ (hV k s (Ico_subset_Icc_self hs) x hx)) (norm_nonneg _))) t ht
      rw [gronwallBound_ε0, sub_zero, mul_comm] at h
      refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
      exact mul_le_of_le_one_right hK0 ht.2
    -- the tangent lift
    set V' : κ → Set (E × E) := fun k ↦ {q | q.1 ∈ V k ∧ ‖q.2‖ ≤ R * (lam k)⁻¹} with hV'
    set D' : κ → Set (E × E) := fun k ↦ {q | q.1 ∈ D k ∧ ‖q.2‖ < (lam k)⁻¹} with hD'
    set X' : κ → E × E → E × E := fun k q ↦ (X k q.1, fderiv ℝ (X k) q.1 q.2) with hX'
    set Φ' : κ → ℝ → E × E → E × E := fun k t q ↦ (Φ k t q.1, fderiv ℝ (Φ k t) q.1 q.2) with hΦ'
    have hfst : WMap lam (N + 1) V' fun _ (q : E × E) ↦ q.1 :=
      WMap.linear hl _ (.fst ℝ E E) fun k q hq ↦ hC k _ hq.1
    have hX1 : WMap lam (N + 1) V' X' := by
      refine WMap.prodMk hl ((hX.mono (by omega) fun _ ↦ subset_rfl).comp hl hfst
        fun k q hq ↦ hq.1) ?_
      have h1 : WBd lam (N + 1) 0 V' fun k (q : E × E) ↦ fderiv ℝ (X k) q.1 :=
        hX.fderiv_wBd.comp hl hfst fun k q hq ↦ hq.1
      have h2 : WBd lam (N + 1) 0 V' fun k (q : E × E) ↦ lam k • q.2 :=
        WBd.smul_linear hl _ (.snd ℝ E E) (C := R) fun k q hq ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hl0 k).le]
          calc lam k * ‖q.2‖ ≤ lam k * (R * (lam k)⁻¹) :=
                mul_le_mul_of_nonneg_left hq.2 (hl0 k).le
            _ = R := by have := (hl0 k).ne'; field_simp
      have h3 := (h1.bilinear hl (.id ℝ (E →L[ℝ] E)) h2).inv_smul hl
      refine h3.congr fun k q _ ↦ Eventually.of_forall fun q' ↦ ?_
      simp [inv_smul_smul₀ (hl0 k).ne']
    have hmain := ih hl (V := V') (D := D') (X := X') (Φ := Φ')
      (fun k ↦ ((hD k).preimage continuous_fst).inter
        (isOpen_lt continuous_snd.norm continuous_const)) hX1
      (fun k t ht q hq ↦ by
        have hG := hs k t ht q.1 hq.1
        have hpr : ContDiffAt ℝ ∞ (fun p : ℝ × (E × E) ↦ (p.1, p.2.1)) (t, q) := by fun_prop
        have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × (E × E) ↦ Φ k p.1 p.2.1) (t, q) :=
          ContDiffAt.comp (g := fun p : ℝ × E ↦ Φ k p.1 p.2) (t, q) hG hpr
        have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × (E × E) ↦
            fderiv ℝ (fun p : ℝ × E ↦ Φ k p.1 p.2) (p.1, p.2.1) (0, p.2.2)) (t, q) :=
          (ContDiffAt.comp (g := fderiv ℝ fun p : ℝ × E ↦ Φ k p.1 p.2) (t, q)
            (hG.fderiv_right (m := ∞) (by simp)) hpr).clm_apply (by fun_prop)
        refine (h1.prodMk h2).congr_of_eventuallyEq ?_
        filter_upwards [hpr.continuousAt.eventually (eventually_differentiableAt hG)] with p hp
        have := fderiv_slice_right (G := fun p : ℝ × E ↦ Φ k p.1 p.2) (p := (p.1, p.2.1)) hp
        simp only [hΦ']
        rw [show Φ k p.1 = fun y ↦ Φ k p.1 y from rfl, this]
        simp)
      (fun k t ht q hq ↦ (hode k t ht q.1 hq.1).prodMk (hvar k t ht q.1 hq.1 q.2))
      (fun k q hq ↦ by simp [hΦ', h0 k q.1 hq.1, hid k q.1 hq.1])
      (fun k t ht q hq ↦ ⟨hV k t ht q.1 hq.1, (hgr k t ht q.1 hq.1 q.2).trans
        (mul_le_mul_of_nonneg_left hq.2.le (Real.exp_pos K).le)⟩)
      ⟨max C R, fun k q hq ↦ max_le_max (hC k _ hq.1) (hq.2.trans
        (mul_le_of_le_one_right (Real.exp_pos K).le (inv_le_one_of_one_le₀ (hl k))))⟩
    -- the bounds of the differential
    have hsl : ∀ p : κ × Icc (0 : ℝ) 1, ∀ x ∈ D p.1, ContDiffAt ℝ ∞ (Φ p.1 p.2) x := fun p x hx ↦
      (hs p.1 p.2 p.2.2 x hx).comp x (contDiff_const.prodMk contDiff_id).contDiffAt
    refine WMap.of_fderiv hsl (fun p x hx ↦ hC p.1 _ (hV p.1 p.2 p.2.2 x hx))
      ⟨fun p x hx ↦ (hsl p x hx).fderiv_right (by simp), fun a ha ↦ ?_⟩
    rcases a with - | a
    · refine ⟨R, fun p x hx ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, add_zero, pow_zero, mul_one]
      exact ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos K).le
        fun v ↦ hgr p.1 p.2 p.2.2 x hx v
    set lam' : (κ × Icc (0 : ℝ) 1) × Metric.closedBall (0 : E) 1 → ℝ := fun q ↦ lam q.1.1
    have hl' : ∀ q, 1 ≤ lam' q := fun q ↦ hl q.1.1
    have haff : WMap lam' N (fun q ↦ D q.1.1) fun q x ↦
        ContinuousLinearMap.inl ℝ E E x + (0, (2 * lam q.1.1)⁻¹ • (q.2 : E)) := by
      refine WMap.affine hl' N _ _ (C := max C 1) fun q x hx ↦ ?_
      simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add]
      refine max_le_max (hC q.1.1 x (hDV _ hx)) ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith [hl0 q.1.1])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
        (by linarith [hl q.1.1]))).trans (mem_closedBall_zero_iff.1 q.2.2)
    have hcomp := ((hmain.comp_index
      (Prod.fst : (κ × Icc (0 : ℝ) 1) × Metric.closedBall (0 : E) 1 → _)).comp hl' haff
      fun q x hx ↦ by
        refine ⟨by simpa using hx, ?_⟩
        simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add]
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith [hl0 q.1.1]), mul_inv]
        have h1 := mem_closedBall_zero_iff.1 q.2.2
        have h2 := inv_pos.2 (hl0 q.1.1)
        nlinarith [norm_nonneg (q.2 : E)]).clm (.snd ℝ E E)
    obtain ⟨B, hB⟩ := hcomp.2 (a + 1) ha
    refine ⟨2 * |B|, fun p x hx ↦ ?_⟩
    have hp0 := hl0 p.1
    refine norm_iteratedFDeriv_clm_le_of_forall
      (((hsl p x hx).fderiv_right (m := ∞) (by simp)).of_le (by exact_mod_cast le_top))
      (by positivity) fun u hu ↦ ?_
    have h1 := hB (p, ⟨u, mem_closedBall_zero_iff.2 hu⟩) x hx
    have h2 := hcomp.1 (p, ⟨u, mem_closedBall_zero_iff.2 hu⟩) x hx
    have he : (fun y ↦ fderiv ℝ (Φ p.1 p.2) y u) = fun y ↦ (2 * lam p.1) •
        ((ContinuousLinearMap.snd ℝ E E) ((Φ' p.1 p.2 ∘ fun x ↦
          ContinuousLinearMap.inl ℝ E E x + (0, (2 * lam p.1)⁻¹ • u)) y)) := by
      funext y
      have : 2 * lam p.1 ≠ 0 := by positivity
      simp only [hΦ', Function.comp_apply, ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
        add_zero, zero_add, ContinuousLinearMap.coe_snd', map_smul]
      rw [smul_smul, mul_inv_cancel₀ this, one_smul]
    have h3 := iteratedFDeriv_const_smul_apply' (a := 2 * lam p.1)
      (h2.of_le (by exact_mod_cast le_top : ((a + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))
    rw [he]
    refine (congrArg norm h3).le.trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 2 * lam p.1 * (B * lam p.1 ^ (a + 1 - 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 * lam p.1 * (|B| * lam p.1 ^ (a + 1 - 1)) := by gcongr; exact le_abs_self B
      _ = 2 * |B| * lam p.1 ^ (a + 1 + 0) := by simp only [Nat.add_sub_cancel, add_zero]; ring

end Flow

/-! ### Parametric integrals -/

section Integral

universe u

/-- The derivatives of a parametric integral are bounded by the derivatives of the integrand. -/
theorem norm_iteratedFDeriv_integral_le (a : ℕ) : ∀ {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → E → F} {D : Set E} (_ : IsOpen D)
    (_ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, ContDiffAt ℝ ∞ (fun p : E × ℝ ↦ f p.2 p.1) (x, t))
    {M : ℝ} (_ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, ‖iteratedFDeriv ℝ a (f t) x‖ ≤ M),
    ∀ x ∈ D, ‖iteratedFDeriv ℝ a (fun x ↦ ∫ t in (0 : ℝ)..1, f t x) x‖ ≤ M := by
  induction a with
  | zero =>
    intro E F _ _ _ _ _ f D hD hs M hM x hx
    rw [norm_iteratedFDeriv_zero]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ f t x) (C := M) fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        simpa using hM t (Ioc_subset_Icc_self ht) x hx
    simpa using h
  | succ a ih =>
    intro E F _ _ _ _ _ f D hD hs M hM x hx
    have hslice : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, ∀ᶠ p : E × ℝ in 𝓝 (x, t),
        fderiv ℝ (f p.2) p.1 = (fderiv ℝ (fun p : E × ℝ ↦ f p.2 p.1) p).comp (.inl ℝ E ℝ) :=
      fun t ht x hx ↦ (eventually_differentiableAt (hs t ht x hx)).mono fun p hp ↦
        fderiv_slice_left (G := fun p : E × ℝ ↦ f p.2 p.1) hp
    have hs' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D,
        ContDiffAt ℝ ∞ (fun p : E × ℝ ↦ fderiv ℝ (f p.2) p.1) (x, t) := fun t ht x hx ↦
      (((hs t ht x hx).fderiv_right (m := ∞) (by simp)).clm_comp
        contDiffAt_const).congr_of_eventuallyEq (hslice t ht x hx)
    have hd : ∀ x ∈ D, fderiv ℝ (fun x ↦ ∫ t in (0 : ℝ)..1, f t x) x =
        ∫ t in (0 : ℝ)..1, fderiv ℝ (f t) x := fun x hx ↦ by
      refine (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (f := fun x t ↦ f t x)
        (hD.mem_nhds hx) ?_ ?_ ?_).fderiv
      · rw [uIcc_of_le zero_le_one]
        exact fun p hp ↦ (hs p.2 hp.2 p.1 hp.1).continuousAt.continuousWithinAt
      · rw [uIcc_of_le zero_le_one]
        intro t ht y hy
        exact (((hs t ht y hy).comp y (contDiff_id.prodMk contDiff_const).contDiffAt
          ).differentiableAt (by simp)).differentiableWithinAt
      · rw [uIcc_of_le zero_le_one]
        exact fun p hp ↦ (hs' p.2 hp.2 p.1 hp.1).continuousAt.continuousWithinAt
    rw [← norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ (fun x ↦ ∫ t in (0 : ℝ)..1, f t x) =ᶠ[𝓝 x]
        fun x ↦ ∫ t in (0 : ℝ)..1, fderiv ℝ (f t) x := mem_of_superset (hD.mem_nhds hx) hd
    rw [(he.iteratedFDeriv ℝ a).self_of_nhds]
    exact ih hD hs' (fun t ht y hy ↦ by rw [norm_iteratedFDeriv_fderiv]; exact hM t ht y hy) x hx

/-- **Parametric integrals** of a family of the first class. -/
theorem WBd.integral {κ : Type*} {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {lam : κ → ℝ} {N m : ℕ} {D : κ → Set E} (hD : ∀ k, IsOpen (D k)) {f : κ → ℝ → E → F}
    (hs : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D k, ContDiffAt ℝ ∞ (fun p : E × ℝ ↦ f k p.2 p.1) (x, t))
    (hf : WBd (fun p : κ × Icc (0 : ℝ) 1 ↦ lam p.1) N m (fun p ↦ D p.1) fun p ↦ f p.1 p.2) :
    WBd lam N m D fun k x ↦ ∫ t in (0 : ℝ)..1, f k t x := by
  refine ⟨fun k x hx ↦ ?_, fun a ha ↦ (hf.2 a ha).imp fun C hC k x hx ↦ ?_⟩
  · refine (ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume) (hD k)
      (f := fun x t ↦ f k t x) ?_).contDiffAt ((hD k).mem_nhds hx)
    rw [uIcc_of_le zero_le_one]
    exact fun p hp ↦ (hs k p.2 hp.2 p.1 hp.1).contDiffWithinAt
  · exact norm_iteratedFDeriv_integral_le a (hD k) (hs k) (fun t ht y hy ↦ hC (k, ⟨t, ht⟩) y hy) x hx

end Integral

end HearSurface
