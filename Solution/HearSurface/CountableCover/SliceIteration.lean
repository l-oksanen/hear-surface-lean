module

public import Solution.HearSurface.CountableCover.SolutionBound

/-!
# The iteration for the local slice

* `exists_iteration`: the abstract Picard iteration for `Λ u = -R u`. The operator `Λ` has bounded
  solutions, and the map `R` is a contraction near zero.
* `AmbientData.exists_approximation`: the sequence of approximate solutions of the slice equation.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function
open scoped Manifold ContDiff

/-- **The Picard iteration.** The predicates `N` and `NH` say that an element has a norm of at most
the given number. The predicate `S` describes the right-hand sides for which the linear equation is
solvable. -/
theorem exists_iteration {U H : Type*} [AddCommGroup U] [AddCommGroup H] {N : U → ℝ → Prop}
    {NH : H → ℝ → Prop} {S : H → Prop} {Λ : U → H} {R : U → H} {C θ η δ : ℝ}
    (hN0 : N 0 0) (hNadd : ∀ {u v s t}, N u s → N v t → N (u + v) (s + t))
    (hNmono : ∀ {u s t}, N u s → s ≤ t → N u t)
    (hNHneg : ∀ {h s}, NH h s → NH (-h) s) (hSneg : ∀ {h}, S h → S (-h))
    (hSsub : ∀ {h k}, S h → S k → S (h - k))
    (hΛ : ∀ u v, Λ (u + v) = Λ u + Λ v)
    (hsolve : ∀ h s, S h → 0 ≤ s → NH h s → ∃ u, Λ u = h ∧ N u (C * s))
    (hRS : ∀ u, N u δ → S (R u)) (hR0 : NH (R 0) η) (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ)
    (hR : ∀ {u v d}, 0 ≤ d → N u δ → N v δ → N (u - v) d → NH (R u - R v) (θ * d))
    (h1 : C * η ≤ δ / 2) (h2 : C * θ ≤ 1 / 2) :
    ∃ u : ℕ → U, (∀ k, N (u k) δ) ∧ (∀ k, N (u (k + 1) - u k) (δ / 2 / 2 ^ k)) ∧
      ∀ k, Λ (u (k + 1)) = -R (u k) := by
  let P : ℕ → U × U → Prop := fun k p ↦ N p.1 (δ - δ / 2 ^ k) ∧ N p.2 (δ / 2 / 2 ^ k) ∧
    Λ (p.1 + p.2) = -R p.1
  have hle : ∀ k : ℕ, δ - δ / 2 ^ k ≤ δ := fun k ↦ by
    have : 0 ≤ δ / 2 ^ k := by positivity
    linarith
  have hstep : ∀ k p, P k p → ∃ p' : U × U, p'.1 = p.1 + p.2 ∧ P (k + 1) p' := by
    rintro k ⟨u, d⟩ ⟨hu, hd, he⟩
    have hud : N (u + d) (δ - δ / 2 ^ (k + 1)) :=
      hNmono (hNadd hu hd) (le_of_eq (by rw [pow_succ]; field_simp; ring))
    have hpos : 0 ≤ δ / 2 / 2 ^ k := by positivity
    have hu' := hNmono hu (hle k)
    have hud' := hNmono hud (hle (k + 1))
    have hr := hR hpos hud' hu' (by rwa [add_sub_cancel_left])
    obtain ⟨d', hd', hN'⟩ := hsolve _ _ (hSneg (hSsub (hRS _ hud') (hRS _ hu')))
      (mul_nonneg hθ hpos) (hNHneg hr)
    refine ⟨(u + d, d'), rfl, hud, hNmono hN' ?_, ?_⟩
    · calc C * (θ * (δ / 2 / 2 ^ k)) = (C * θ) * (δ / 2 / 2 ^ k) := by ring
        _ ≤ 1 / 2 * (δ / 2 / 2 ^ k) := mul_le_mul_of_nonneg_right h2 hpos
        _ = δ / 2 / 2 ^ (k + 1) := by rw [pow_succ]; field_simp
    · change Λ (u + d + d') = -R (u + d)
      rw [hΛ, hd', he]
      abel
  obtain ⟨d0, hd0, hN0'⟩ := hsolve _ _ (hSneg (hRS 0 (hNmono hN0 hδ))) hη (hNHneg hR0)
  have hP0 : P 0 (0, d0) := ⟨by simpa using hN0, by simpa using hNmono hN0' h1, by
    change Λ (0 + d0) = _
    rw [zero_add, hd0]⟩
  choose! f hf1 hf2 using hstep
  let p : ℕ → U × U := fun k ↦ Nat.rec (0, d0) (fun k p ↦ f k p) k
  have hp : ∀ k, P k (p k) := fun k ↦ by
    induction k with
    | zero => exact hP0
    | succ k ih => exact hf2 k _ ih
  have hp1 : ∀ k, (p (k + 1)).1 = (p k).1 + (p k).2 := fun k ↦ hf1 k _ (hp k)
  refine ⟨fun k ↦ (p k).1, fun k ↦ hNmono (hp k).1 (hle k), fun k ↦ ?_, fun k ↦ ?_⟩
  · dsimp only
    rw [hp1, add_sub_cancel_left]
    exact (hp k).2.1
  · dsimp only
    rw [hp1]
    exact (hp k).2.2

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

local notation "E²" => EuclideanSpace ℝ (Fin 2)

namespace AmbientData

variable (a : AmbientData Y)

local notation "Eₐ" => EuclideanSpace ℝ (Fin a.N)

variable {m : ℕ}

variable (Y m) in
/-- The unknowns of the slice equation. -/
abbrev Unknown : Type := SmoothField Y × C^∞⟮𝓡 2, Y; ℝ⟯ × EuclideanSpace ℝ (Fin m)

/-- The unknowns have the Hölder bound `s`. -/
def Small (u : Unknown Y m) (s : ℝ) : Prop :=
  0 ≤ s ∧ HBound a.mod (a.disp u.1) s ∧ HBound a.mod (a.dd (a.disp u.1)) s ∧
    HBound a.mod u.2.1 s ∧ ‖u.2.2‖ ≤ s

/-- The linear part of the slice equation. -/
def linPart (b : Metric Y) (q : Fin m → SymTensor Y) (u : Unknown Y m) (x : Y) :
    Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ :=
  a.amb (lieTensor b u.1) (a.e x) - u.2.1 x • a.amb b.toSymmetricSection (a.e x) -
    coeffSum (fun i x ↦ a.amb (q i) (a.e x)) u.2.2 x

/-- The remainder of the slice equation. -/
def remPart (b γ : Metric Y) (q : Fin m → SymTensor Y) (u : Unknown Y m) (x : Y) :
    Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ :=
  sliceRem a.e a.A (a.amb b.toSymmetricSection)
    (fun y ↦ a.amb γ.toSymmetricSection y - a.amb b.toSymmetricSection y)
    (fun i x ↦ a.amb (q i) (a.e x)) (a.disp u.1) (a.dd (a.disp u.1)) u.2.1 u.2.2 x

theorem linPart_add (b : Metric Y) (q : Fin m → SymTensor Y) (u v : Unknown Y m) :
    a.linPart b q (u + v) = a.linPart b q u + a.linPart b q v := by
  funext x
  have h1 : (u + v).2.1 x = u.2.1 x + v.2.1 x := rfl
  have h2 : (u + v).2.2 = u.2.2 + v.2.2 := rfl
  have h3 : (u + v).1 = u.1 + v.1 := rfl
  rw [Pi.add_apply, linPart, linPart, linPart, h1, h2, h3, coeffSum_add, amb_lieTensor, amb_lieTensor,
    amb_lieTensor, disp_add, dd_disp_add]
  ext p w
  simp only [trilin_apply, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, map_add,
    smul_eq_mul]
  ring

/-- The function `f` is a smooth symmetric tensor, read in the ambient space. -/
def IsTensor (f : Y → Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) : Prop :=
  ∃ h : SymTensor Y, ∀ x, a.amb h (a.e x) = f x

theorem isTensor_of {f : Y → Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) ∞ f) (hs : ∀ x v w, f x v w = f x w v)
    (hA : ∀ x, trilin (f x) (a.A x) (a.A x) = f x) : a.IsTensor f :=
  ⟨a.ofAmbient f hf hs, fun x ↦ by rw [amb_ofAmbient, hA]⟩

theorem IsTensor.contMDiff {f : Y → Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ} (h : a.IsTensor f) :
    ContMDiff (𝓡 2) 𝓘(ℝ, Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) ∞ f := by
  obtain ⟨h, hh⟩ := h
  rw [← funext hh]
  exact (a.contDiff_amb h).contMDiff.comp a.smooth_e

theorem IsTensor.neg {f : Y → Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ} (h : a.IsTensor f) : a.IsTensor (-f) := by
  have hc := IsTensor.contMDiff a h
  obtain ⟨h, hh⟩ := h
  refine a.isTensor_of hc.neg (fun x v w ↦ ?_) fun x ↦ ?_
  · change -(f x v w) = -(f x w v)
    rw [← hh, amb_symm]
  · ext v w
    change -(trilin (f x) (a.A x) (a.A x) v w) = -(f x v w)
    rw [← hh, trilin_amb_A]

theorem IsTensor.sub {f g : Y → Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ} (h : a.IsTensor f) (k : a.IsTensor g) :
    a.IsTensor (f - g) := by
  have hc := IsTensor.contMDiff a h
  have kc := IsTensor.contMDiff a k
  obtain ⟨h, hh⟩ := h
  obtain ⟨k, kk⟩ := k
  refine a.isTensor_of (hc.sub kc) (fun x v w ↦ ?_) fun x ↦ ?_
  · change f x v w - g x v w = f x w v - g x w v
    rw [← hh, ← kk, amb_symm, amb_symm a k]
  · ext v w
    change trilin (f x) (a.A x) (a.A x) v w - trilin (g x) (a.A x) (a.A x) v w = f x v w - g x v w
    rw [← hh, ← kk, trilin_amb_A, trilin_amb_A]

theorem isTensor_amb (h : SymTensor Y) : a.IsTensor fun x ↦ a.amb h (a.e x) := ⟨h, fun _ ↦ rfl⟩

theorem IsTensor.smul {f : Y → Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ} (h : a.IsTensor f) {l : Y → ℝ}
    (hl : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ l) : a.IsTensor fun x ↦ l x • f x := by
  have hc := IsTensor.contMDiff a h
  obtain ⟨h, hh⟩ := h
  refine a.isTensor_of (hl.smul hc) (fun x v w ↦ ?_) fun x ↦ ?_
  · change l x * f x v w = l x * f x w v
    rw [← hh, amb_symm]
  · ext v w
    change l x * trilin (f x) (a.A x) (a.A x) v w = l x * f x v w
    rw [← hh, trilin_amb_A]

theorem IsTensor.add {f g : Y → Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ} (h : a.IsTensor f) (k : a.IsTensor g) :
    a.IsTensor (f + g) := by
  have h1 := IsTensor.sub a h (IsTensor.neg a k)
  have h2 : f - -g = f + g := by
    funext x
    ext v w
    exact sub_neg_eq_add (f x v w) (g x v w)
  exact h2 ▸ h1

theorem isTensor_zero : a.IsTensor 0 := by
  have h1 := IsTensor.sub a (a.isTensor_amb (0 : SymTensor Y)) (a.isTensor_amb (0 : SymTensor Y))
  have h2 : (fun x ↦ a.amb (0 : SymTensor Y) (a.e x)) - (fun x ↦ a.amb (0 : SymTensor Y) (a.e x)) =
      0 := by
    funext x
    ext v w
    exact sub_self (a.amb (0 : SymTensor Y) (a.e x) v w)
  exact h2 ▸ h1

theorem isTensor_coeffSum (q : Fin m → SymTensor Y) (c : EuclideanSpace ℝ (Fin m)) :
    a.IsTensor (coeffSum (fun i x ↦ a.amb (q i) (a.e x)) c) := by
  have h1 : ∀ s : Finset (Fin m), a.IsTensor (∑ i ∈ s, fun x ↦ c i • a.amb (q i) (a.e x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact a.isTensor_zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact IsTensor.add a (IsTensor.smul a (a.isTensor_amb (q i)) contMDiff_const) ih
  convert h1 Finset.univ using 1
  funext x
  rw [coeffSum, Finset.sum_apply]

theorem isTensor_linPart (b : Metric Y) (q : Fin m → SymTensor Y) (u : Unknown Y m) :
    a.IsTensor (a.linPart b q u) :=
  IsTensor.sub a (IsTensor.sub a (a.isTensor_amb _)
    (IsTensor.smul a (a.isTensor_amb _) u.2.1.contMDiff)) (a.isTensor_coeffSum q u.2.2)

theorem contDiff_trilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ContDiff ℝ ∞ fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) ↦ trilin p.1 p.2 p.2 := by
  refine contDiff_clm_apply_iff.2 fun v ↦ contDiff_clm_apply_iff.2 fun w ↦ ?_
  exact (contDiff_fst.clm_apply (contDiff_snd.clm_apply contDiff_const)).clm_apply
    (contDiff_snd.clm_apply contDiff_const)

theorem contMDiff_comp₂ {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    {f : V₁ × V₂ → V₃} (hf : ContDiff ℝ ∞ f) {g : Y → V₁} {p : Y → V₂}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, V₁) ∞ g) (hp : ContMDiff (𝓡 2) 𝓘(ℝ, V₂) ∞ p) :
    ContMDiff (𝓡 2) 𝓘(ℝ, V₃) ∞ fun x ↦ f (g x, p x) :=
  hf.contMDiff.comp (hg.prodMk_space hp)

theorem contMDiff_trilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : Y → E →L[ℝ] E →L[ℝ] ℝ} {p : Y → E →L[ℝ] E}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ g)
    (hp : ContMDiff (𝓡 2) 𝓘(ℝ, E →L[ℝ] E) ∞ p) :
    ContMDiff (𝓡 2) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ fun x ↦ trilin (g x) (p x) (p x) :=
  contMDiff_comp₂ contDiff_trilin hg hp

/-- The nonlinear part of the slice equation: the pullback of `γ`. -/
theorem isTensor_pullback (γ : Metric Y) (Z : SmoothField Y) :
    a.IsTensor fun x ↦ trilin (a.amb γ.toSymmetricSection (a.e x + a.disp Z x))
      (a.A x + a.dd (a.disp Z) x) (a.A x + a.dd (a.disp Z) x) := by
  refine a.isTensor_of ?_ (fun x v w ↦ a.amb_symm γ.toSymmetricSection (a.e x + a.disp Z x)
    ((a.A x + a.dd (a.disp Z) x) v) ((a.A x + a.dd (a.disp Z) x) w)) fun x ↦ ?_
  · have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, Eₐ) ∞ fun x ↦ a.e x + a.disp Z x :=
      a.smooth_e.add (a.contMDiff_disp Z)
    have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, Eₐ →L[ℝ] Eₐ) ∞ fun x ↦ a.A x + a.dd (a.disp Z) x :=
      a.contMDiff_A.add (a.contMDiff_dd (a.contMDiff_disp Z))
    have h3 : ContMDiff (𝓡 2) 𝓘(ℝ, Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) ∞
        fun x ↦ a.amb γ.toSymmetricSection (a.e x + a.disp Z x) :=
      (a.contDiff_amb _).contMDiff.comp h1
    exact contMDiff_trilin h3 h2
  · ext v w
    simp only [trilin_apply, _root_.add_apply, a.A_A, a.dd_A (a.mdifferentiableAt_disp Z x)]

theorem remPart_eq (b γ : Metric Y) (q : Fin m → SymTensor Y) (u : Unknown Y m) (x : Y) :
    a.remPart b γ q u x = (trilin (a.amb γ.toSymmetricSection (a.e x + a.disp u.1 x))
      (a.A x + a.dd (a.disp u.1) x) (a.A x + a.dd (a.disp u.1) x) -
        (1 + u.2.1 x) • (a.amb b.toSymmetricSection (a.e x) +
          coeffSum (fun i x ↦ a.amb (q i) (a.e x)) u.2.2 x)) - a.linPart b q u x := by
  have h1 : a.amb b.toSymmetricSection +
      (fun y ↦ a.amb γ.toSymmetricSection y - a.amb b.toSymmetricSection y) =
        a.amb γ.toSymmetricSection := by
    funext y
    ext v w
    exact add_sub_cancel (a.amb b.toSymmetricSection y v w) (a.amb γ.toSymmetricSection y v w)
  rw [remPart, sliceRem_eq, h1, linPart, amb_lieTensor, trilin_amb_A]

theorem isTensor_remPart (b γ : Metric Y) (q : Fin m → SymTensor Y) (u : Unknown Y m) :
    a.IsTensor (a.remPart b γ q u) := by
  have h1 := IsTensor.sub a (IsTensor.sub a (a.isTensor_pullback γ u.1)
    (IsTensor.smul a (IsTensor.add a (a.isTensor_amb b.toSymmetricSection)
      (a.isTensor_coeffSum q u.2.2)) (contMDiff_const (c := (1 : ℝ)) |>.add u.2.1.contMDiff)))
        (a.isTensor_linPart b q u)
  exact (funext fun x ↦ a.remPart_eq b γ q u x) ▸ h1

/-- The solution of the linear equation, written with the unknowns of the slice equation. -/
theorem exists_small_solution (b : Metric Y) {q : Fin m → SymTensor Y} {C : ℝ}
    (hsol : ∀ (h : SymTensor Y) (s : ℝ), 0 ≤ s → HBound a.mod (fun x ↦ a.amb h (a.e x)) s →
      ∃ (Z : SmoothField Y) (l : C^∞⟮𝓡 2, Y; ℝ⟯) (c : EuclideanSpace ℝ (Fin m)),
        (∀ x v w, h.form x v w =
          b.lieDerivative Z x v w + l x * b.inner x v w + ∑ i, c i * (q i).form x v w) ∧
        HBound a.mod (a.disp Z) (C * s) ∧ HBound a.mod (a.dd (a.disp Z)) (C * s) ∧
        HBound a.mod l (C * s) ∧ ‖c‖ ≤ C * s) {f : Y → Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ} {s : ℝ}
    (hf : a.IsTensor f) (hs : 0 ≤ s) (hb : HBound a.mod f s) :
    ∃ u : Unknown Y m, a.linPart b q u = f ∧ a.Small u (C * s) := by
  obtain ⟨h, hh⟩ := hf
  obtain ⟨Z, l, c, he, h1, h2, h3, h4⟩ := hsol h s hs (hb.congr hh)
  refine ⟨(Z, -l, -c), ?_, (norm_nonneg c).trans h4, h1, h2, h3.neg.congr fun x ↦ rfl, by rwa [norm_neg]⟩
  funext x
  rw [← hh]
  ext v w
  have h5 := he x (a.dP (a.e x) v) (a.dP (a.e x) w)
  have h6 : coeffSum (fun i x ↦ a.amb (q i) (a.e x)) (-c) x v w =
      -∑ i, c i * (q i).form x (a.dP (a.e x) v) (a.dP (a.e x) w) := by
    rw [coeffSum, _root_.sum_apply, _root_.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (-c i) * a.amb (q i) (a.e x) v w = _
    rw [amb_e_apply, neg_mul]
    rfl
  have h7 : a.amb (lieTensor b Z) (a.e x) v w =
      b.lieDerivative Z x (a.dP (a.e x) v) (a.dP (a.e x) w) := by
    rw [amb_e_apply]
    exact lieTensor_form b Z x _ _
  have h8 : a.amb b.toSymmetricSection (a.e x) v w =
      b.inner x (a.dP (a.e x) v) (a.dP (a.e x) w) := by
    rw [amb_e_apply]
    exact toSymmetricSection_form b x _ _
  have h9 : a.amb h (a.e x) v w = h.form x (a.dP (a.e x) v) (a.dP (a.e x) w) :=
    a.amb_e_apply h x v w
  change a.amb (lieTensor b Z) (a.e x) v w - (-l x) * a.amb b.toSymmetricSection (a.e x) v w -
    coeffSum (fun i x ↦ a.amb (q i) (a.e x)) (-c) x v w = a.amb h (a.e x) v w
  rw [h6, h7, h8, h9, h5]
  ring

/-- The choice of the radius of the unknowns and of the distance of the metrics. -/
theorem exists_radii {C K δ' : ℝ} (hC : 0 < C) (hK : 0 < K) (hδ' : 0 < δ') :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ δ' ∧ δ ≤ 1 ∧ 0 < ε ∧ C * (K * ε) ≤ δ / 2 ∧
      C * (K * (ε + δ)) ≤ 1 / 2 := by
  have hCK : 0 < C * K := mul_pos hC hK
  refine ⟨min (min δ' 1) (1 / (4 * (C * K))),
    min (1 / (4 * (C * K))) (min (min δ' 1) (1 / (4 * (C * K))) / (2 * (C * K))), by positivity,
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    by positivity, ?_, ?_⟩
  · have h1 := min_le_right (1 / (4 * (C * K)))
      (min (min δ' 1) (1 / (4 * (C * K))) / (2 * (C * K)))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  · have h1 := min_le_left (1 / (4 * (C * K)))
      (min (min δ' 1) (1 / (4 * (C * K))) / (2 * (C * K)))
    have h2 := min_le_right (min δ' 1) (1 / (4 * (C * K)))
    rw [le_div_iff₀ (by positivity)] at h1 h2
    linarith

local instance instNormedGroupBilinA : NormedAddCommGroup (Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceBilinA : NormedSpace ℝ (Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

theorem exists_bounds (b : Metric Y) (q : Fin m → SymTensor Y) :
    ∃ M, HBound a.mod a.A M ∧ C2Bound (a.amb b.toSymmetricSection) M ∧
      C2Bound (fderiv ℝ (a.amb b.toSymmetricSection)) M ∧
      ∀ i, HBound a.mod (fun x ↦ a.amb (q i) (a.e x)) M := by
  obtain ⟨M1, hM1⟩ := a.exists_hBound a.contMDiff_A
  obtain ⟨M2, hM2⟩ := a.exists_c2Bound (a.contDiff_amb b.toSymmetricSection)
    (a.hasCompactSupport_amb _)
  obtain ⟨M3, hM3⟩ := a.exists_c2Bound_fderiv (a.contDiff_amb b.toSymmetricSection)
    (a.hasCompactSupport_amb _)
  have hqb : ∀ i, ∃ M, HBound a.mod (fun x ↦ a.amb (q i) (a.e x)) M := fun i ↦
    a.exists_hBound ((a.contDiff_amb (q i)).contMDiff.comp a.smooth_e)
  choose M4 hM4 using hqb
  have h4 : ∀ i, M4 i ≤ ∑ i, |M4 i| := fun i ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i ↦ |M4 i|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have h1 : M1 ≤ |M1| + |M2| + |M3| + ∑ i, |M4 i| := by
    have : 0 ≤ ∑ i, |M4 i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith [le_abs_self M1, abs_nonneg M2, abs_nonneg M3]
  have h2 : M2 ≤ |M1| + |M2| + |M3| + ∑ i, |M4 i| := by
    have : 0 ≤ ∑ i, |M4 i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith [le_abs_self M2, abs_nonneg M1, abs_nonneg M3]
  have h3 : M3 ≤ |M1| + |M2| + |M3| + ∑ i, |M4 i| := by
    have : 0 ≤ ∑ i, |M4 i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith [le_abs_self M3, abs_nonneg M2, abs_nonneg M1]
  have h4' : ∀ i, M4 i ≤ |M1| + |M2| + |M3| + ∑ i, |M4 i| := fun i ↦ by
    linarith [h4 i, abs_nonneg M1, abs_nonneg M2, abs_nonneg M3]
  generalize |M1| + |M2| + |M3| + ∑ i, |M4 i| = M at h1 h2 h3 h4'
  exact ⟨M, hM1.mono a.mod_nonneg h1, hM2.mono h2, hM3.mono h3,
    fun i ↦ (hM4 i).mono a.mod_nonneg (h4' i)⟩

/-- **The approximate solutions of the slice equation.** -/
theorem exists_approximation (b : Metric Y) {q : Fin m → SymTensor Y} (hq : SpansCokernel b q)
    {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ δ' ∧ 0 < ε ∧ ∀ γ : Metric Y,
      C2Bound (fun y ↦ a.amb γ.toSymmetricSection y - a.amb b.toSymmetricSection y) ε →
      ∃ u : ℕ → Unknown Y m, (∀ k, a.Small (u k) δ) ∧
        (∀ k, a.Small (u (k + 1) - u k) (δ / 2 / 2 ^ k)) ∧
        ∀ k, a.linPart b q (u (k + 1)) = -a.remPart b γ q (u k) := by
  obtain ⟨C, hC, hsol⟩ := exists_solution_bound a b hq
  obtain ⟨κ, hκ, hκ'⟩ := a.exists_mod_bound
  obtain ⟨M, hA, hB, hB', hQ⟩ := a.exists_bounds b q
  have hM := hB.nonneg
  have hμ := a.mod_nonneg
  obtain ⟨δ, ε, hδ, hδδ, hδ1, hε, hεδ, hεK⟩ :=
    exists_radii hC (remConst_pos (m := m) hκ hM) hδ'
  have hKpos := remConst_pos (m := m) hκ hM
  refine ⟨δ, ε, hδ, hδδ, hε, fun γ hγ ↦ ?_⟩
  refine exists_iteration (N := a.Small) (NH := fun f s ↦ HBound a.mod f s) (S := a.IsTensor)
    (Λ := a.linPart b q) (R := a.remPart b γ q) (C := C) (θ := remConst m κ M * (ε + δ)) (η := remConst m κ M * ε)
    ?_ ?_ ?_ (fun h ↦ h.neg) (fun h ↦ IsTensor.neg a h) (fun h k ↦ IsTensor.sub a h k)
    (a.linPart_add b q) ?_ (fun u _ ↦ a.isTensor_remPart b γ q u) ?_
    (by positivity) (by positivity) hδ.le ?_ hεδ hεK
  · refine ⟨le_rfl, HBound.zero.congr a.disp_zero, HBound.zero.congr a.dd_disp_zero,
      HBound.zero.congr fun x ↦ rfl, by simp⟩
  · rintro u v s t ⟨h0, h1, h2, h3, h4⟩ ⟨k0, k1, k2, k3, k4⟩
    exact ⟨add_nonneg h0 k0, (h1.add k1).congr (a.disp_add u.1 v.1),
      (h2.add k2).congr (a.dd_disp_add u.1 v.1), (h3.add k3).congr fun x ↦ rfl,
      (norm_add_le _ _).trans (add_le_add h4 k4)⟩
  · rintro u s t ⟨h0, h1, h2, h3, h4⟩ hst
    exact ⟨h0.trans hst, h1.mono hμ hst, h2.mono hμ hst, h3.mono hμ hst, h4.trans hst⟩
  · exact fun f s hf hs hb ↦ a.exists_small_solution b hsol hf hs hb
  · have h1 := HBound.sliceRem_zero (m := m) (q := fun i x ↦ a.amb (q i) (a.e x))
      (B := a.amb b.toSymmetricSection) hμ hκ hκ' hA hM hγ
    refine h1.congr fun x ↦ ?_
    unfold remPart sliceRem
    rw [show (0 : Unknown Y m).1 = 0 from rfl, a.disp_zero, a.dd_disp_zero]
    rfl
  · rintro u v d hd ⟨-, h1, h2, h3, h4⟩ ⟨-, k1, k2, k3, k4⟩ ⟨-, j1, j2, j3, j4⟩
    exact HBound.sliceRem_sub hμ hκ hκ' hA hB hB' hγ hQ hδ.le hδ1 hd h1 k1 h2 k2 k3 h4
      (j1.congr fun x ↦ (a.disp_sub u.1 v.1 x).symm)
      (j2.congr fun x ↦ (a.dd_disp_sub u.1 v.1 x).symm) (j3.congr fun x ↦ rfl) j4

end AmbientData

end HearSurface
