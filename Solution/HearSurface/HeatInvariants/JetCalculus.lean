module

public import Solution.HearSurface.HeatInvariants.JetClass

/-!
# Derivatives at one point

Iterated partial derivatives of products, the Euler operator `E = h · ∂`, `h = z - w`, and the
Laplacian `D = ∑ B^{ij} ∂_i ∂_j` with constant coefficients. All the functions are smooth near the
point `w`.

* `pd_mul_eventually`: the Leibniz rule for a list of directions.
* `pd_eul`: `∂^α (E f)(w) = |α| ∂^α f(w)`.
* `lapB_iterate_eul`: `D^n (E f)(w) = 2 n D^n f(w)`.
* `lapB_iterate_quad`: `D^{n+1} (q f)(w) = 4 (n+1)² D^n f(w)` for the quadratic form `q` inverse
  to `B`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Set Filter Topology
open scoped ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Smoothness near a point. -/
def Sm (f : E2 → ℝ) (w : E2) : Prop := ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ f z

variable {f g : E2 → ℝ} {w : E2}

theorem Sm.at (h : Sm f w) : ContDiffAt ℝ ∞ f w := h.self_of_nhds

theorem Sm.congr (h : Sm f w) (hg : g =ᶠ[𝓝 w] f) : Sm g w := by
  filter_upwards [h, hg.eventually_nhds] with z h1 h2 using h1.congr_of_eventuallyEq h2

theorem Sm.add (h : Sm f w) (h' : Sm g w) : Sm (fun z ↦ f z + g z) w := by
  filter_upwards [h, h'] with z h1 h2 using h1.add h2

theorem Sm.sub (h : Sm f w) (h' : Sm g w) : Sm (fun z ↦ f z - g z) w := by
  filter_upwards [h, h'] with z h1 h2 using h1.sub h2

theorem Sm.mul (h : Sm f w) (h' : Sm g w) : Sm (fun z ↦ f z * g z) w := by
  filter_upwards [h, h'] with z h1 h2 using h1.mul h2

theorem Sm.const (c : ℝ) : Sm (fun _ ↦ c) w := Eventually.of_forall fun _ ↦ contDiffAt_const

theorem Sm.sum {ι : Type*} (s : Finset ι) {F : ι → E2 → ℝ} (h : ∀ i ∈ s, Sm (F i) w) :
    Sm (fun z ↦ ∑ i ∈ s, F i z) w := by
  have := (Filter.eventually_all_finset s).2 h
  filter_upwards [this] with z hz using ContDiffAt.sum fun i hi ↦ hz i hi

theorem Sm.pdl (h : Sm f w) (l : List (Fin 2)) : Sm (pdl l f) w := by
  filter_upwards [h] with z h1 using contDiffAt_pd h1 l

theorem Sm.of_contDiff (h : ContDiff ℝ ∞ f) : Sm f w := Eventually.of_forall fun _ ↦ h.contDiffAt

theorem Sm.coord (i : Fin 2) : Sm (fun z ↦ z i - w i) w :=
  Sm.of_contDiff ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := i)).sub contDiff_const)

/-! ### The Leibniz rule -/

/-- The ways to distribute a list over two factors. -/
def splits : List (Fin 2) → List (List (Fin 2) × List (Fin 2))
  | [] => [([], [])]
  | i :: l => (splits l).map (fun p ↦ (i :: p.1, p.2)) ++ (splits l).map (fun p ↦ (p.1, i :: p.2))

theorem length_of_mem_splits {l : List (Fin 2)} : ∀ {p}, p ∈ splits l →
    p.1.length + p.2.length = l.length := by
  induction l with
  | nil => intro p hp; simp only [splits, List.mem_singleton] at hp; subst hp; rfl
  | cons i l ih =>
    intro p hp
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> have := ih hq <;>
      simp only [List.length_cons] <;> omega

theorem pd1_list_sum {ι : Type*} (L : List ι) {F : ι → E2 → ℝ} {z : E2}
    (h : ∀ p ∈ L, ContDiffAt ℝ ∞ (F p) z) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun y ↦ (L.map fun p ↦ F p y).sum) z ∧
    pdl [i] (fun y ↦ (L.map fun p ↦ F p y).sum) z = (L.map fun p ↦ pdl [i] (F p) z).sum := by
  induction L with
  | nil => exact ⟨by simpa using contDiffAt_const, by simpa using pd1_const i 0⟩
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have h3 := h p List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    exact ⟨h3.add h1, by rw [pd1_add i h3 h1, h2]⟩

/-- **The Leibniz rule.** -/
theorem pd_mul_eventually (hf : Sm f w) (hg : Sm g w) (l : List (Fin 2)) :
    ∀ᶠ z in 𝓝 w, pdl l (fun y ↦ f y * g y) z =
      ((splits l).map fun p ↦ pdl p.1 f z * pdl p.2 g z).sum := by
  induction l with
  | nil => exact Eventually.of_forall fun z ↦ by simp [splits]
  | cons i l ih =>
    filter_upwards [ih.eventually_nhds, hf, hg] with z h1 h2 h3
    rw [pd_cons, (pd_congr h1 [i]).self_of_nhds,
      (pd1_list_sum _ (fun p _ ↦ (contDiffAt_pd h2 p.1).mul (contDiffAt_pd h3 p.2)) i).2]
    have h4 : ∀ p : List (Fin 2) × List (Fin 2), pdl [i] (fun y ↦ pdl p.1 f y * pdl p.2 g y) z =
        pdl (i :: p.1) f z * pdl p.2 g z + pdl p.1 f z * pdl (i :: p.2) g z := fun p ↦
      pd1_mul i (contDiffAt_pd h2 p.1) (contDiffAt_pd h3 p.2)
    simp only [h4, List.sum_map_add, splits, List.map_append, List.map_map, List.sum_append,
      Function.comp_def]

theorem pd_add (hf : Sm f w) (hg : Sm g w) (l : List (Fin 2)) :
    ∀ᶠ z in 𝓝 w, pdl l (fun y ↦ f y + g y) z = pdl l f z + pdl l g z := by
  induction l with
  | nil => exact Eventually.of_forall fun z ↦ rfl
  | cons i l ih =>
    filter_upwards [ih.eventually_nhds, hf, hg] with z h1 h2 h3
    rw [pd_cons, (pd_congr h1 [i]).self_of_nhds, pd1_add i (contDiffAt_pd h2 l) (contDiffAt_pd h3 l)]
    rfl

theorem pd_sub (hf : Sm f w) (hg : Sm g w) (l : List (Fin 2)) :
    ∀ᶠ z in 𝓝 w, pdl l (fun y ↦ f y - g y) z = pdl l f z - pdl l g z := by
  induction l with
  | nil => exact Eventually.of_forall fun z ↦ rfl
  | cons i l ih =>
    filter_upwards [ih.eventually_nhds, hf, hg] with z h1 h2 h3
    rw [pd_cons, (pd_congr h1 [i]).self_of_nhds, pd1_sub i (contDiffAt_pd h2 l) (contDiffAt_pd h3 l)]
    rfl

theorem pd_const (c : ℝ) {l : List (Fin 2)} (hl : l ≠ []) (z : E2) : pdl l (fun _ ↦ c) z = 0 := by
  induction l generalizing z with
  | nil => exact absurd rfl hl
  | cons i l ih =>
    rcases eq_or_ne l [] with rfl | h
    · exact pd1_const i c
    · have : pdl l (fun _ ↦ c) = fun _ ↦ 0 := funext fun z ↦ ih h z
      rw [pd_cons, this]; exact pd1_const i 0

theorem pd_const_mul (hf : Sm f w) (c : ℝ) (l : List (Fin 2)) :
    ∀ᶠ z in 𝓝 w, pdl l (fun y ↦ c * f y) z = c * pdl l f z := by
  induction l with
  | nil => exact Eventually.of_forall fun z ↦ rfl
  | cons i l ih =>
    filter_upwards [ih.eventually_nhds, hf] with z h1 h2
    rw [pd_cons, (pd_congr h1 [i]).self_of_nhds, pd1_mul i contDiffAt_const (contDiffAt_pd h2 l),
      pd1_const, zero_mul, zero_add]
    rfl

theorem pd_sum {ι : Type*} (s : Finset ι) {F : ι → E2 → ℝ} (h : ∀ i ∈ s, Sm (F i) w)
    (l : List (Fin 2)) :
    ∀ᶠ z in 𝓝 w, pdl l (fun y ↦ ∑ i ∈ s, F i y) z = ∑ i ∈ s, pdl l (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Eventually.of_forall fun z ↦ ?_
    rcases eq_or_ne l [] with rfl | hl
    · simp
    · simpa using pd_const 0 hl z
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, Sm (F j) w := fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    filter_upwards [ih h2, pd_add h1 (Sm.sum s h2) l] with z h3 h4
    simp only [Finset.sum_insert hi]
    rw [h4, h3]

/-- **Partial derivatives commute.** -/
theorem pd_comm {z : E2} (hf : ContDiffAt ℝ ∞ f z) (i j : Fin 2) :
    pdl [i, j] f z = pdl [j, i] f z := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (ContDiffAt.fderiv_right (m := ∞) hf (by simp)).differentiableAt (by simp)
  have h2 : ∀ i j, pdl [i, j] f z = fderiv ℝ (fderiv ℝ f) z (eb i) (eb j) := fun i j ↦ by
    show fderiv ℝ (fun y ↦ fderiv ℝ f y (eb j)) z (eb i) = _
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  rw [h2, h2]
  exact (hf.isSymmSndFDerivAt (by simp)) _ _

/-! ### The Euler operator -/

/-- The Euler operator `h · ∂`, `h = z - w`. -/
def eul (w : E2) (f : E2 → ℝ) (z : E2) : ℝ := ∑ i, (z i - w i) * pdl [i] f z

theorem Sm.eul (h : Sm f w) : Sm (eul w f) w :=
  Sm.sum _ fun i _ ↦ (Sm.coord i).mul (h.pdl [i])

theorem pd1_coord (i j : Fin 2) (z : E2) :
    pdl [i] (fun y : E2 ↦ y j - w j) z = if i = j then 1 else 0 := by
  have h : HasFDerivAt (fun y : E2 ↦ y j - w j) (EuclideanSpace.proj j : E2 →L[ℝ] ℝ) z :=
    ((EuclideanSpace.proj j : E2 →L[ℝ] ℝ).hasFDerivAt).sub_const _
  rw [pd1_apply, h.fderiv]
  simp [eq_comm]

theorem pd1_eul {z : E2} (hf : ContDiffAt ℝ ∞ f z) (i : Fin 2) :
    pdl [i] (eul w f) z = pdl [i] f z + eul w (pdl [i] f) z := by
  have hc : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun y : E2 ↦ y j - w j) z := fun j ↦
    ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := j)).sub contDiff_const).contDiffAt
  have h1 : eul w f = fun z ↦ (z 0 - w 0) * pdl [0] f z + (z 1 - w 1) * pdl [1] f z :=
    funext fun z ↦ by simp [eul, Fin.sum_univ_two]
  have hp := fun j ↦ contDiffAt_pd hf [j]
  have hs : ∀ j, pdl [i] (pdl [j] f) z = pdl [j] (pdl [i] f) z := fun j ↦ pd_comm hf i j
  rw [h1, pd1_add i ((hc 0).mul (hp 0)) ((hc 1).mul (hp 1)), pd1_mul i (hc 0) (hp 0),
    pd1_mul i (hc 1) (hp 1), pd1_coord, pd1_coord, hs, hs]
  simp only [eul, Fin.sum_univ_two]
  fin_cases i <;> simp <;> ring

theorem eul_congr (h : f =ᶠ[𝓝 w] g) : eul w f =ᶠ[𝓝 w] eul w g := by
  have := fun i ↦ pd_congr h [i]
  filter_upwards [this 0, this 1] with z h0 h1
  simp only [eul, Fin.sum_univ_two, h0, h1]

theorem pd_eul_eventually (hf : Sm f w) (l : List (Fin 2)) :
    ∀ᶠ z in 𝓝 w, pdl l (eul w f) z = l.length * pdl l f z + eul w (pdl l f) z := by
  induction l with
  | nil => exact Eventually.of_forall fun z ↦ by simp
  | cons i l ih =>
    have h5 := (hf.pdl l).eul
    filter_upwards [ih.eventually_nhds, hf, h5] with z h1 h2 h3
    have h4 := contDiffAt_pd h2 l
    rw [pd_cons, (pd_congr h1 [i]).self_of_nhds, pd1_add i (contDiffAt_const.mul h4) h3,
      pd1_mul i contDiffAt_const h4, pd1_const, pd1_eul h4]
    rw [← pd_cons, List.length_cons]
    push_cast; ring

/-- **The Euler operator multiplies the derivatives of order `n` at `w` by `n`.** -/
theorem pd_eul (hf : Sm f w) (l : List (Fin 2)) : pdl l (eul w f) w = l.length * pdl l f w := by
  rw [(pd_eul_eventually hf l).self_of_nhds]
  simp [eul]

/-! ### The Laplacian with constant coefficients -/

/-- The operator `∑ B^{ij} ∂_i ∂_j`. -/
def lapB (B : Fin 2 → Fin 2 → ℝ) (f : E2 → ℝ) (z : E2) : ℝ := ∑ i, ∑ j, B i j * pdl [i, j] f z

variable (B : Fin 2 → Fin 2 → ℝ)

theorem lapB_congr (h : f =ᶠ[𝓝 w] g) : lapB B f =ᶠ[𝓝 w] lapB B g := by
  filter_upwards [pd_congr h [0, 0], pd_congr h [0, 1], pd_congr h [1, 0], pd_congr h [1, 1]]
    with z h1 h2 h3 h4
  simp only [lapB, Fin.sum_univ_two, h1, h2, h3, h4]

theorem Sm.lapB (h : Sm f w) : Sm (lapB B f) w :=
  Sm.sum _ fun i _ ↦ Sm.sum _ fun j _ ↦ (Sm.const _).mul (h.pdl [i, j])

theorem Sm.lapB_iterate (h : Sm f w) (n : ℕ) : Sm ((HearSurface.lapB B)^[n] f) w := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ]; exact ih (h.lapB B)

theorem lapB_iterate_congr (h : f =ᶠ[𝓝 w] g) (n : ℕ) :
    (lapB B)^[n] f =ᶠ[𝓝 w] (lapB B)^[n] g := by
  induction n generalizing f g with
  | zero => exact h
  | succ n ih => simp only [Function.iterate_succ]; exact ih (lapB_congr B h)

theorem lapB_lin (hf : Sm f w) (hg : Sm g w) (a b : ℝ) :
    lapB B (fun z ↦ a * f z + b * g z) =ᶠ[𝓝 w] fun z ↦ a * lapB B f z + b * lapB B g z := by
  have h1 : ∀ i j : Fin 2, ∀ᶠ z in 𝓝 w, pdl [i, j] (fun z ↦ a * f z + b * g z) z =
      a * pdl [i, j] f z + b * pdl [i, j] g z := fun i j ↦ by
    filter_upwards [pd_add ((Sm.const a).mul hf) ((Sm.const b).mul hg) [i, j],
      pd_const_mul hf a [i, j], pd_const_mul hg b [i, j]] with z h1 h2 h3
    rw [h1, h2, h3]
  filter_upwards [h1 0 0, h1 0 1, h1 1 0, h1 1 1] with z h2 h3 h4 h5
  simp only [lapB, Fin.sum_univ_two, h2, h3, h4, h5]; ring

theorem lapB_iterate_lin (hf : Sm f w) (hg : Sm g w) (a b : ℝ) (n : ℕ) :
    (lapB B)^[n] (fun z ↦ a * f z + b * g z) =ᶠ[𝓝 w]
      fun z ↦ a * (lapB B)^[n] f z + b * (lapB B)^[n] g z := by
  induction n generalizing f g with
  | zero => exact Eventually.of_forall fun _ ↦ rfl
  | succ n ih =>
    simp only [Function.iterate_succ, Function.comp_apply]
    exact (lapB_iterate_congr B (lapB_lin B hf hg a b) n).trans (ih (hf.lapB B) (hg.lapB B))

theorem lapB_eul (hf : Sm f w) :
    lapB B (eul w f) =ᶠ[𝓝 w] fun z ↦ 1 * eul w (lapB B f) z + 2 * lapB B f z := by
  have h1 : ∀ i j : Fin 2, ∀ᶠ z in 𝓝 w, pdl [i, j] (eul w f) z =
      2 * pdl [i, j] f z + eul w (pdl [i, j] f) z := fun i j ↦ by
    filter_upwards [pd_eul_eventually hf [i, j]] with z hz
    rw [hz]; simp
  have h2 : ∀ k : Fin 2, ∀ᶠ z in 𝓝 w, pdl [k] (lapB B f) z =
      ∑ i, ∑ j, B i j * pdl [k] (pdl [i, j] f) z := fun k ↦ by
    filter_upwards [hf] with z hz
    have h3 := fun i j ↦ contDiffAt_pd hz [i, j]
    have h4 : lapB B f = fun z ↦ (B 0 0 * pdl [0, 0] f z + B 0 1 * pdl [0, 1] f z) +
        (B 1 0 * pdl [1, 0] f z + B 1 1 * pdl [1, 1] f z) := by
      funext z; simp only [lapB, Fin.sum_univ_two]
    have h5 : ∀ i j, pdl [k] (fun z ↦ B i j * pdl [i, j] f z) z = B i j * pdl [k] (pdl [i, j] f) z :=
      fun i j ↦ by rw [pd1_mul k contDiffAt_const (h3 i j), pd1_const]; ring
    have h6 := fun i j ↦ (contDiffAt_const (c := B i j)).mul (h3 i j)
    rw [h4, pd1_add k ((h6 0 0).add (h6 0 1)) ((h6 1 0).add (h6 1 1)), pd1_add k (h6 0 0) (h6 0 1),
      pd1_add k (h6 1 0) (h6 1 1), h5, h5, h5, h5]
    simp only [Fin.sum_univ_two]
  filter_upwards [h1 0 0, h1 0 1, h1 1 0, h1 1 1, h2 0, h2 1] with z a1 a2 a3 a4 a5 a6
  have a7 : eul w (lapB B f) z = (z 0 - w 0) * pdl [0] (lapB B f) z +
    (z 1 - w 1) * pdl [1] (lapB B f) z := by simp [eul, Fin.sum_univ_two]
  rw [a7, a5, a6]
  simp only [lapB, Fin.sum_univ_two, a1, a2, a3, a4, eul]
  ring

/-- **`D^n (E f)(w) = 2 n D^n f(w)`.** -/
theorem lapB_iterate_eul (hf : Sm f w) (n : ℕ) :
    (lapB B)^[n] (eul w f) w = 2 * n * (lapB B)^[n] f w := by
  induction n generalizing f with
  | zero => simp [eul]
  | succ n ih =>
    simp only [Function.iterate_succ, Function.comp_apply]
    rw [((lapB_iterate_congr B (lapB_eul B hf) n).trans
      (lapB_iterate_lin B (hf.lapB B).eul (hf.lapB B) 1 2 n)).self_of_nhds]
    beta_reduce
    rw [ih (hf.lapB B)]
    push_cast; ring

/-- The quadratic form `∑ G_{ij} h_i h_j`, `h = z - w`. -/
def quadB (G : Fin 2 → Fin 2 → ℝ) (w z : E2) : ℝ :=
  ∑ i, ∑ j, G i j * ((z i - w i) * (z j - w j))

theorem Sm.quadB (G : Fin 2 → Fin 2 → ℝ) : Sm (quadB G w) w :=
  Sm.sum _ fun i _ ↦ Sm.sum _ fun j _ ↦ (Sm.const _).mul ((Sm.coord i).mul (Sm.coord j))

theorem pd1_quadB {G : Fin 2 → Fin 2 → ℝ} (hG : G 0 1 = G 1 0) (i : Fin 2) (z : E2) :
    pdl [i] (quadB G w) z = ∑ j, 2 * G i j * (z j - w j) := by
  have hc : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun y : E2 ↦ y j - w j) z := fun j ↦
    ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := j)).sub contDiff_const).contDiffAt
  have h1 : quadB G w = fun z ↦ (G 0 0 * ((z 0 - w 0) * (z 0 - w 0)) +
      G 0 1 * ((z 0 - w 0) * (z 1 - w 1))) + (G 1 0 * ((z 1 - w 1) * (z 0 - w 0)) +
      G 1 1 * ((z 1 - w 1) * (z 1 - w 1))) := by
    funext z; simp only [quadB, Fin.sum_univ_two]
  have h2 := fun i j ↦ (hc i).mul (hc j)
  have h3 := fun i j ↦ (contDiffAt_const (c := G i j)).mul (h2 i j)
  have h5 : ∀ a b, pdl [i] (fun z ↦ G a b * ((z a - w a) * (z b - w b))) z =
      G a b * ((if i = a then 1 else 0) * (z b - w b) + (z a - w a) * (if i = b then 1 else 0)) :=
    fun a b ↦ by
      rw [pd1_mul i contDiffAt_const (h2 a b), pd1_const, pd1_mul i (hc a) (hc b), pd1_coord,
        pd1_coord]; ring
  rw [h1, pd1_add i ((h3 0 0).add (h3 0 1)) ((h3 1 0).add (h3 1 1)), pd1_add i (h3 0 0) (h3 0 1),
      pd1_add i (h3 1 0) (h3 1 1), h5, h5, h5, h5]
  simp only [Fin.sum_univ_two]
  fin_cases i <;> simp [hG] <;> ring

theorem pd2_quadB {G : Fin 2 → Fin 2 → ℝ} (hG : G 0 1 = G 1 0) (i j : Fin 2) (z : E2) :
    pdl [i, j] (quadB G w) z = 2 * G i j := by
  have h1 : pdl [j] (quadB G w) = fun z ↦ 2 * G j 0 * (z 0 - w 0) + 2 * G j 1 * (z 1 - w 1) :=
    funext fun z ↦ by rw [pd1_quadB hG]; simp only [Fin.sum_univ_two]
  have hc : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun y : E2 ↦ y j - w j) z := fun j ↦
    ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := j)).sub contDiff_const).contDiffAt
  rw [pd_cons, h1, pd1_add i (contDiffAt_const.mul (hc 0)) (contDiffAt_const.mul (hc 1)),
    pd1_mul i contDiffAt_const (hc 0), pd1_mul i contDiffAt_const (hc 1), pd1_const, pd1_const,
    pd1_coord, pd1_coord]
  fin_cases i <;> fin_cases j <;> simp [hG]

/-- The derivatives of a quadratic form at its center. -/
theorem pd_quadB_eq_zero {G : Fin 2 → Fin 2 → ℝ} (hG : G 0 1 = G 1 0) {l : List (Fin 2)}
    (hl : l.length ≠ 2) : pdl l (quadB G w) w = 0 := by
  match l, hl with
  | [], _ => simp [quadB]
  | [i], _ => rw [pd1_quadB hG]; simp
  | [i, j], h => exact absurd rfl h
  | i :: j :: k :: l, _ =>
    have h1 : ∀ l' : List (Fin 2), l' ≠ [] → ∀ a b, pdl (l' ++ [a, b]) (quadB G w) w = 0 :=
      fun l' hl' a b ↦ by
        have : pdl [a, b] (quadB G w) = fun _ ↦ 2 * G a b := funext fun z ↦ pd2_quadB hG a b z
        rw [pd_append, this, pd_const _ hl']
    have h2 : ∃ l' a b, i :: j :: k :: l = l' ++ [a, b] ∧ l' ≠ [] := by
      have h3 := List.dropLast_append_getLast (l := i :: j :: k :: l) (by simp)
      have h4 : (i :: j :: k :: l).dropLast ≠ [] := by simp
      have h5 := List.dropLast_append_getLast h4
      refine ⟨(i :: j :: k :: l).dropLast.dropLast, (i :: j :: k :: l).dropLast.getLast h4,
        (i :: j :: k :: l).getLast (by simp), ?_, ?_⟩
      · conv_lhs => rw [← h3, ← h5]
        rw [List.append_assoc]; rfl
      · simp
    obtain ⟨l', a, b, h, hne⟩ := h2
    rw [h]; exact h1 l' hne a b

/-- `B` and `G` are symmetric and inverse to each other. -/
structure InvPair (B G : Fin 2 → Fin 2 → ℝ) : Prop where
  symB : B 0 1 = B 1 0
  symG : G 0 1 = G 1 0
  h00 : B 0 0 * G 0 0 + B 0 1 * G 0 1 = 1
  h01 : B 0 0 * G 0 1 + B 0 1 * G 1 1 = 0
  h10 : B 0 1 * G 0 0 + B 1 1 * G 0 1 = 0
  h11 : B 0 1 * G 0 1 + B 1 1 * G 1 1 = 1

theorem lapB_quad {B G : Fin 2 → Fin 2 → ℝ} (h : InvPair B G) (hf : Sm f w) :
    lapB B (fun z ↦ quadB G w z * f z) =ᶠ[𝓝 w] fun z ↦
      1 * (4 * f z + 4 * eul w f z) + 1 * (quadB G w z * lapB B f z) := by
  have hq := Sm.quadB (w := w) G
  have h1 : ∀ i j : Fin 2, ∀ᶠ z in 𝓝 w, pdl [i, j] (fun z ↦ quadB G w z * f z) z =
      pdl [i, j] (quadB G w) z * f z + pdl [i] (quadB G w) z * pdl [j] f z +
      pdl [j] (quadB G w) z * pdl [i] f z + quadB G w z * pdl [i, j] f z := fun i j ↦ by
    filter_upwards [pd_mul_eventually hq hf [i, j]] with z hz
    rw [hz]; simp [splits]; ring
  filter_upwards [h1 0 0, h1 0 1, h1 1 0, h1 1 1] with z a1 a2 a3 a4
  simp only [lapB, Fin.sum_univ_two, a1, a2, a3, a4, pd2_quadB h.symG, pd1_quadB h.symG, eul]
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h
  rw [← b1, ← b2] at *
  linear_combination (2 * f z + 4 * (z 0 - w 0) * pdl [0] f z) * b3 + (4 * (z 1 - w 1) * pdl [0] f z) * b4 +
    (4 * (z 0 - w 0) * pdl [1] f z) * b5 + (2 * f z + 4 * (z 1 - w 1) * pdl [1] f z) * b6

/-- **`D^{n+1} (q f)(w) = 4 (n+1)² D^n f(w)`** for the quadratic form `q` inverse to `B`. -/
theorem lapB_iterate_quad {B G : Fin 2 → Fin 2 → ℝ} (h : InvPair B G) (hf : Sm f w) (n : ℕ) :
    (lapB B)^[n + 1] (fun z ↦ quadB G w z * f z) w = 4 * (n + 1) ^ 2 * (lapB B)^[n] f w := by
  have hq := Sm.quadB (w := w) G
  have key : ∀ n (f : E2 → ℝ), Sm f w → (lapB B)^[n + 1] (fun z ↦ quadB G w z * f z) w =
      4 * (2 * n + 1) * (lapB B)^[n] f w + (lapB B)^[n] (fun z ↦ quadB G w z * lapB B f z) w := by
    intro n f hf
    rw [Function.iterate_succ, Function.comp_apply, ((lapB_iterate_congr B (lapB_quad h hf) n).trans
      (lapB_iterate_lin B (((Sm.const 4).mul hf).add ((Sm.const 4).mul hf.eul))
        (hq.mul (hf.lapB B)) 1 1 n)).self_of_nhds]
    beta_reduce
    rw [(lapB_iterate_lin B hf hf.eul 4 4 n).self_of_nhds]
    beta_reduce
    rw [lapB_iterate_eul B hf]
    ring
  induction n generalizing f with
  | zero => rw [key 0 f hf]; simp [quadB]
  | succ n ih =>
    rw [key (n + 1) f hf, ih (hf.lapB B)]
    rw [← Function.comp_apply (f := (lapB B)^[n]) (g := lapB B), ← Function.iterate_succ]
    push_cast; ring

end HearSurface
