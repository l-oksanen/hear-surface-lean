module

public import Solution.HearSurface.Comparison

/-!
# §5.1 Choosing the frequencies

The label indices of a finite set (`LabelIdx`), the ratio sets `R_l` (`ratioSet`) and
**Lemma 19** (`lemma19_labels`).

Conventions.

* In Lemma 19 the finite set `D` is a finite type, the list of entries is indexed by a finite
  type `ε`, and the repetitions of the entry `e` are the pairs `(e, k)`, `k < m³ + 1`. An angle
  triple `α ∈ ℝ × ℝ × ℝ` has the components `angComp α j`.

## The proof of Lemma 19

* `U(q₁, q₂, q₃) = circumSq q₁ q₂ q₃` has partial derivatives in `[0.19, 0.26]` on the box
  `[0.995, 1.005]³` (`dU_bounds`), so an increase of the entries by `d_j ≥ 0` increases `U` by
  between `0.19 ∑ d_j` and `0.26 ∑ d_j` (`incr3`).
* The angle domain `Ω` (`angDom`) is the set of angle triples whose rescaled half-angle cosines
  `κ_j = (2/√3) cos(α_j/2)` (`kap`) lie in `(0.998, 1.002)`, decrease in `j`, and satisfy
  `3 (κ₁ - κ₂) < κ₂ - κ₃` (`GoodAng`). The last condition makes the triples `(j, j, j)` of one
  repetition distinguished among the triples of that repetition (`U3_ne_of_spread`).
* The frequencies are `q_i = s_{π(i)} κ_i` (`freq`) with one parameter `s_p ∈ (0.998, 1.002)`
  for each repetition and each point (`par`), and `r_l = s_l/√3`. Each equality to be avoided is
  the vanishing of a function which is either nonzero on the whole parameter box or injective in
  one parameter (`Avoidable`); finitely many such equalities are avoided simultaneously
  (`avoid_finite`). The intervals are then taken of a small common half-length `δ`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Topology Filter Set
open scoped EuclideanGeometry

/-- The components `α₁, α₂, α₃` of an angle triple. -/
def angComp (α : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  ![α.1, α.2.1, α.2.2]

/-- The label indices of Lemma 19 for the repetitions `ρ` of a list of triangles with vertices in
`D`: an index `inl (l, j)` (`i(l, j)`) for the `j`-th vertex of the repetition `l`, and an index
`inr x` (`c(x)`) for each `x ∈ D`. -/
abbrev LabelIdx (ρ D : Type) : Type :=
  (ρ × Fin 3) ⊕ D

/-- The three indices `Λ_l = {i(l, 1), i(l, 2), i(l, 3)}` of the repetition `l`. -/
def repIdx {ρ D : Type} (l : ρ) : Set (LabelIdx ρ D) :=
  range fun j ↦ Sum.inl (l, j)

/-- The ratio set `R_l = ⋃_{i ∉ Λ_l} {p / (2r) : p ∈ 𝓘_i, r ∈ K_l}` of item 3 of Lemma 19. -/
def ratioSet {ρ D : Type} (I : LabelIdx ρ D → Set ℝ) (K : ρ → Set ℝ) (l : ρ) : Set ℝ :=
  ⋃ i ∉ repIdx l, {s | ∃ p ∈ I i, ∃ r ∈ K l, s = p / (2 * r)}

namespace LabelChoice

/-! ### The squared circumradius near `(1, 1, 1)` -/

/-- The box `[0.995, 1.005]` of the frequencies. -/
abbrev box : Set ℝ := Icc (0.995 : ℝ) 1.005

/-- The denominator of `circumSq`. -/
def den (a b c : ℝ) : ℝ :=
  (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)

/-- The partial derivative of `circumSq` in its first entry. -/
def dU (a b c : ℝ) : ℝ :=
  2 * a * b ^ 2 * c ^ 2 * (a ^ 4 - (b ^ 2 - c ^ 2) ^ 2) / den a b c ^ 2

theorem den_bounds {a b c : ℝ} (ha : a ∈ box) (hb : b ∈ box) (hc : c ∈ box) :
    2.85 ≤ den a b c ∧ den a b c ≤ 3.16 := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  have h1 : (2.985 : ℝ) ≤ a + b + c := by linarith
  have h1' : a + b + c ≤ 3.015 := by linarith
  have h2 : (0.985 : ℝ) ≤ -a + b + c := by linarith
  have h2' : -a + b + c ≤ 1.015 := by linarith
  have h3 : (0.985 : ℝ) ≤ a - b + c := by linarith
  have h3' : a - b + c ≤ 1.015 := by linarith
  have h4 : (0.985 : ℝ) ≤ a + b - c := by linarith
  have h4' : a + b - c ≤ 1.015 := by linarith
  have l12 : (2.985 : ℝ) * 0.985 ≤ (a + b + c) * (-a + b + c) :=
    mul_le_mul h1 h2 (by norm_num) (by linarith)
  have u12 : (a + b + c) * (-a + b + c) ≤ 3.015 * 1.015 :=
    mul_le_mul h1' h2' (by linarith) (by norm_num)
  have l123 : (2.985 : ℝ) * 0.985 * 0.985 ≤ (a + b + c) * (-a + b + c) * (a - b + c) :=
    mul_le_mul l12 h3 (by norm_num) (by nlinarith)
  have u123 : (a + b + c) * (-a + b + c) * (a - b + c) ≤ 3.015 * 1.015 * 1.015 :=
    mul_le_mul u12 h3' (by linarith) (by norm_num)
  have l : (2.985 : ℝ) * 0.985 * 0.985 * 0.985 ≤ den a b c :=
    mul_le_mul l123 h4 (by norm_num) (by nlinarith)
  have u : den a b c ≤ 3.015 * 1.015 * 1.015 * 1.015 :=
    mul_le_mul u123 h4' (by linarith) (by norm_num)
  constructor
  · refine le_trans ?_ l; norm_num
  · refine u.trans ?_; norm_num

theorem den_pos {a b c : ℝ} (ha : a ∈ box) (hb : b ∈ box) (hc : c ∈ box) : 0 < den a b c := by
  linarith [(den_bounds ha hb hc).1]

theorem dU_bounds {a b c : ℝ} (ha : a ∈ box) (hb : b ∈ box) (hc : c ∈ box) :
    0.19 ≤ dU a b c ∧ dU a b c ≤ 0.26 := by
  obtain ⟨hD1, hD2⟩ := den_bounds ha hb hc
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  have hab : (0.995 : ℝ) * 0.995 ≤ a * b := mul_le_mul ha1 hb1 (by norm_num) (by linarith)
  have hab' : a * b ≤ 1.005 * 1.005 := mul_le_mul ha2 hb2 (by linarith) (by norm_num)
  have hbc : (0.995 : ℝ) * 0.995 ≤ b * c := mul_le_mul hb1 hc1 (by norm_num) (by linarith)
  have hbc' : b * c ≤ 1.005 * 1.005 := mul_le_mul hb2 hc2 (by linarith) (by norm_num)
  have hp : (0.995 : ℝ) * 0.995 * (0.995 * 0.995) * 0.995 ≤ a * b * (b * c) * c :=
    mul_le_mul (mul_le_mul hab hbc (by norm_num) (by linarith)) hc1 (by norm_num) (by positivity)
  have hp' : a * b * (b * c) * c ≤ 1.005 * 1.005 * (1.005 * 1.005) * 1.005 :=
    mul_le_mul (mul_le_mul hab' hbc' (by positivity) (by positivity)) hc2 (by linarith)
      (by positivity)
  have hsq : (b ^ 2 - c ^ 2) ^ 2 ≤ 0.000405 := by
    have h1 : |b ^ 2 - c ^ 2| ≤ 0.0201 := by
      rw [show b ^ 2 - c ^ 2 = (b - c) * (b + c) by ring, abs_mul]
      have : |b - c| ≤ 0.01 := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : |b + c| ≤ 2.01 := abs_le.2 ⟨by linarith, by linarith⟩
      calc |b - c| * |b + c| ≤ 0.01 * 2.01 := mul_le_mul this h2 (abs_nonneg _) (by norm_num)
        _ = 0.0201 := by norm_num
    calc (b ^ 2 - c ^ 2) ^ 2 = |b ^ 2 - c ^ 2| ^ 2 := (sq_abs _).symm
      _ ≤ 0.0201 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ 0.000405 := by norm_num
  have ha4 : (0.995 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha1 4
  have ha4' : a ^ 4 ≤ (1.005 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) ha2 4
  have hf : (0.979 : ℝ) ≤ a ^ 4 - (b ^ 2 - c ^ 2) ^ 2 := by
    have : (0.979 : ℝ) + 0.000405 ≤ 0.995 ^ 4 := by norm_num
    linarith
  have hf' : a ^ 4 - (b ^ 2 - c ^ 2) ^ 2 ≤ 1.0203 := by
    have : (1.005 : ℝ) ^ 4 ≤ 1.0203 := by norm_num
    nlinarith
  have hnum : 2 * a * b ^ 2 * c ^ 2 * (a ^ 4 - (b ^ 2 - c ^ 2) ^ 2) =
      2 * (a * b * (b * c) * c) * (a ^ 4 - (b ^ 2 - c ^ 2) ^ 2) := by ring
  have hn1 : 2 * (0.995 * 0.995 * (0.995 * 0.995) * 0.995) * 0.979 ≤
      2 * (a * b * (b * c) * c) * (a ^ 4 - (b ^ 2 - c ^ 2) ^ 2) :=
    mul_le_mul (by linarith) hf (by norm_num) (by positivity)
  have hn2 : 2 * (a * b * (b * c) * c) * (a ^ 4 - (b ^ 2 - c ^ 2) ^ 2) ≤
      2 * (1.005 * 1.005 * (1.005 * 1.005) * 1.005) * 1.0203 :=
    mul_le_mul (by linarith) hf' (by linarith) (by positivity)
  have hD2sq : den a b c ^ 2 ≤ 3.16 ^ 2 := pow_le_pow_left₀ (by linarith) hD2 2
  have hD1sq : (2.85 : ℝ) ^ 2 ≤ den a b c ^ 2 := pow_le_pow_left₀ (by norm_num) hD1 2
  have hDpos : 0 < den a b c ^ 2 := by positivity
  unfold dU
  rw [hnum]
  constructor
  · rw [le_div_iff₀ hDpos]
    calc (0.19 : ℝ) * den a b c ^ 2 ≤ 0.19 * 3.16 ^ 2 := by linarith
      _ ≤ 2 * (0.995 * 0.995 * (0.995 * 0.995) * 0.995) * 0.979 := by norm_num
      _ ≤ _ := hn1
  · rw [div_le_iff₀ hDpos]
    calc _ ≤ 2 * (1.005 * 1.005 * (1.005 * 1.005) * 1.005) * 1.0203 := hn2
      _ ≤ 0.26 * 2.85 ^ 2 := by norm_num
      _ ≤ 0.26 * den a b c ^ 2 := by linarith

theorem hasDerivAt_circumSq {a b c : ℝ} (h : den a b c ≠ 0) :
    HasDerivAt (fun x ↦ circumSq x b c) (dU a b c) a := by
  have hN : HasDerivAt (fun x ↦ (x * b * c) ^ 2) (2 * (a * b * c) * (b * c)) a :=
    ((((hasDerivAt_id' a).mul_const b).mul_const c).pow 2).congr_deriv (by
      simp only [Nat.cast_ofNat]; ring)
  have hD : HasDerivAt (fun x ↦ den x b c)
      ((-a + b + c) * (a - b + c) * (a + b - c) - (a + b + c) * (a - b + c) * (a + b - c) +
        (a + b + c) * (-a + b + c) * (a + b - c) + (a + b + c) * (-a + b + c) * (a - b + c)) a := by
    have h1 := ((hasDerivAt_id' a).add_const b).add_const c
    have h2 := ((hasDerivAt_neg' a).add_const b).add_const c
    have h3 := ((hasDerivAt_id' a).sub_const b).add_const c
    have h4 := ((hasDerivAt_id' a).add_const b).sub_const c
    exact (((h1.mul h2).mul h3).mul h4).congr_deriv (by simp only [Pi.mul_apply]; ring)
  refine (hN.div hD h).congr_deriv ?_
  unfold dU den at *
  field_simp
  ring

theorem circumSq_swap12 (a b c : ℝ) : circumSq a b c = circumSq b a c := by
  unfold circumSq; congr 1 <;> ring

theorem circumSq_swap13 (a b c : ℝ) : circumSq a b c = circumSq c b a := by
  unfold circumSq; congr 1 <;> ring

theorem circumSq_swap23 (a b c : ℝ) : circumSq a b c = circumSq a c b := by
  unfold circumSq; congr 1 <;> ring

/-- Increments of `U` in its first entry. -/
theorem incr1 {x y b c : ℝ} (hx : x ∈ box) (hy : y ∈ box) (hxy : x ≤ y) (hb : b ∈ box)
    (hc : c ∈ box) :
    0.19 * (y - x) ≤ circumSq y b c - circumSq x b c ∧
      circumSq y b c - circumSq x b c ≤ 0.26 * (y - x) := by
  have hd : ∀ z ∈ box, HasDerivAt (fun x ↦ circumSq x b c) (dU z b c) z :=
    fun z hz ↦ hasDerivAt_circumSq (den_pos hz hb hc).ne'
  have hcont : ContinuousOn (fun x ↦ circumSq x b c) box :=
    fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun x ↦ circumSq x b c) (interior box) :=
    fun z hz ↦ (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ z ∈ interior box, deriv (fun x ↦ circumSq x b c) z = dU z b c :=
    fun z hz ↦ (hd z (interior_subset hz)).deriv
  exact ⟨(convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hcont hdiff (fun z hz ↦ by
      rw [hderiv z hz]; exact (dU_bounds (interior_subset hz) hb hc).1) x hx y hy hxy,
    (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hcont hdiff (fun z hz ↦ by
      rw [hderiv z hz]; exact (dU_bounds (interior_subset hz) hb hc).2) x hx y hy hxy⟩

/-- `U` on a vector of three entries. -/
def U3 (v : Fin 3 → ℝ) : ℝ :=
  circumSq (v 0) (v 1) (v 2)

/-- **Increments of `U`.** If `a ≤ b` entrywise in the box, then `U(b) - U(a)` lies between
`0.19 ∑ (b_j - a_j)` and `0.26 ∑ (b_j - a_j)`. -/
theorem incr3 {a b : Fin 3 → ℝ} (ha : ∀ j, a j ∈ box) (hb : ∀ j, b j ∈ box)
    (hab : ∀ j, a j ≤ b j) :
    0.19 * ∑ j, (b j - a j) ≤ U3 b - U3 a ∧ U3 b - U3 a ≤ 0.26 * ∑ j, (b j - a j) := by
  simp only [Fin.sum_univ_three, U3]
  have s1 := incr1 (ha 0) (hb 0) (hab 0) (hb 1) (hb 2)
  have s2 := incr1 (ha 1) (hb 1) (hab 1) (ha 0) (hb 2)
  have s3 := incr1 (ha 2) (hb 2) (hab 2) (ha 1) (ha 0)
  rw [circumSq_swap12 (b 1), circumSq_swap12 (a 1)] at s2
  rw [circumSq_swap13 (b 2), circumSq_swap13 (a 2)] at s3
  constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2]

theorem U3_le {a b : Fin 3 → ℝ} (ha : ∀ j, a j ∈ box) (hb : ∀ j, b j ∈ box)
    (hab : ∀ j, a j ≤ b j) : U3 a ≤ U3 b := by
  have h := (incr3 ha hb hab).1
  have : 0 ≤ ∑ j, (b j - a j) := Finset.sum_nonneg fun j _ ↦ sub_nonneg.2 (hab j)
  linarith

theorem U3_lt {a b : Fin 3 → ℝ} (ha : ∀ j, a j ∈ box) (hb : ∀ j, b j ∈ box)
    (hab : ∀ j, a j ≤ b j) {m : Fin 3} (hm : a m < b m) : U3 a < U3 b := by
  have h := (incr3 ha hb hab).1
  have : 0 < ∑ j, (b j - a j) :=
    Finset.sum_pos' (fun j _ ↦ sub_nonneg.2 (hab j)) ⟨m, Finset.mem_univ _, sub_pos.2 hm⟩
  linarith

theorem continuousAt_U3 {v : Fin 3 → ℝ} (hv : ∀ j, v j ∈ box) : ContinuousAt U3 v := by
  have hd : den (v 0) (v 1) (v 2) ≠ 0 := (den_pos (hv 0) (hv 1) (hv 2)).ne'
  unfold U3 circumSq
  unfold den at hd
  exact ContinuousAt.div (by fun_prop) (by fun_prop) hd

/-- `U` depends only on the multiset of its entries: here, on a permutation of the triple
`(x, y, y)`. -/
theorem U3_single {m₀ : Fin 3} {v : Fin 3 → ℝ} {x y : ℝ} (h0 : v m₀ = x)
    (h1 : ∀ m, m ≠ m₀ → v m = y) : U3 v = circumSq x y y := by
  unfold U3
  obtain rfl | rfl | rfl : m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 := by fin_cases m₀ <;> simp
  · rw [h0, h1 1 (by decide), h1 2 (by decide)]
  · rw [h0, h1 0 (by decide), h1 2 (by decide), circumSq_swap12]
  · rw [h0, h1 0 (by decide), h1 1 (by decide), circumSq_swap13]

/-! ### The angle domain -/

/-- The rescaled half-angle cosine `κ(θ) = (2/√3) cos(θ/2)`: the frequency `2 r cos(θ/2)` of (14)
is `√3 r κ(θ)`. -/
def kap (θ : ℝ) : ℝ :=
  2 / √3 * Real.cos (θ / 2)

theorem continuous_kap : Continuous kap := by
  unfold kap; fun_prop

theorem kap_sq {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    kap θ ^ 2 = 2 * (1 + Real.cos θ) / 3 ∧ 0 ≤ kap θ := by
  have hc : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by unfold kap; positivity⟩
  unfold kap
  rw [mul_pow, div_pow, h3, Real.cos_sq, show 2 * (θ / 2) = θ by ring]
  ring

/-- The condition on the angles `θ` of one triangle: the values `κ(θ_j)` lie in
`(0.998, 1.002)`, decrease in `j`, and the first gap is less than a third of the second. -/
def GoodAng (θ : Fin 3 → ℝ) : Prop :=
  0.998 < kap (θ 2) ∧ kap (θ 2) < kap (θ 1) ∧ kap (θ 1) < kap (θ 0) ∧ kap (θ 0) < 1.002 ∧
    3 * (kap (θ 0) - kap (θ 1)) < kap (θ 1) - kap (θ 2)

/-- The angle domain `Ω` of Lemma 19. -/
def angDom : Set (ℝ × ℝ × ℝ) :=
  {α | (α.1 ∈ Ioo 0 Real.pi ∧ α.2.1 ∈ Ioo 0 Real.pi ∧ α.2.2 ∈ Ioo 0 Real.pi) ∧
    GoodAng (angComp α)}

theorem isOpen_angDom : IsOpen angDom := by
  have hk := continuous_kap
  simp only [angDom, GoodAng, angComp, mem_Ioo, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine IsOpen.and (IsOpen.and (IsOpen.and ?_ ?_) (IsOpen.and (IsOpen.and ?_ ?_)
    (IsOpen.and ?_ ?_))) (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_)))) <;>
    exact isOpen_lt (by fun_prop) (by fun_prop)

/-- The distance between two points of the plane given by coordinates. -/
theorem dist_vec2 (a₁ a₂ b₁ b₂ : ℝ) :
    dist (!₂[a₁, a₂] : EuclideanSpace ℝ (Fin 2)) !₂[b₁, b₂] = √((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- An angle with cosine in `(-1, 1)` lies in `(0, π)`. -/
theorem angle_mem_Ioo {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (h : Real.cos (∠ p₁ p₂ p₃) ∈ Ioo (-1 : ℝ) 1) : ∠ p₁ p₂ p₃ ∈ Ioo 0 Real.pi := by
  refine ⟨lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) fun h0 ↦ ?_,
    lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _) fun hπ ↦ ?_⟩
  · rw [← h0, Real.cos_zero] at h; exact lt_irrefl _ h.2
  · rw [hπ, Real.cos_pi] at h; exact lt_irrefl _ h.1

/-- Bounds for `κ` from its square. -/
theorem kap_bounds_of_sq {k w : ℝ} (hk : 0 ≤ k) (hw : k ^ 2 = w) : k = √w := by
  rw [← hw, Real.sqrt_sq hk]

/-- The numerical part of `exists_scalene_mem_angDom`. -/
theorem good_numeric {k0 k1 k2 : ℝ} (n0 : 0 ≤ k0) (n1 : 0 ≤ k1) (n2 : 0 ≤ k2)
    (e0 : k0 ^ 2 = 2 * (1 + 168671 / 335335) / 3) (e1 : k1 ^ 2 = 2 * (1 + 42001 / 83750) / 3)
    (e2 : k2 ^ 2 = 2 * (1 + 123997 / 250250) / 3) :
    0.998 < k2 ∧ k2 < k1 ∧ k1 < k0 ∧ k0 < 1.002 ∧ 3 * (k0 - k1) < k1 - k2 := by
  have u0 : k0 < 1.002 := by nlinarith
  have u1 : k1 < 1.002 := by nlinarith
  have u2 : k2 < 1.002 := by nlinarith
  have v0 : 0.998 < k0 := by nlinarith
  have v1 : 0.998 < k1 := by nlinarith
  have v2 : 0.998 < k2 := by nlinarith
  have d01 : (k0 - k1) * (k0 + k1) = 2 * (1 + 168671 / 335335) / 3 - 2 * (1 + 42001 / 83750) / 3 := by
    rw [← e0, ← e1]; ring
  have d12 : (k1 - k2) * (k1 + k2) = 2 * (1 + 42001 / 83750) / 3 - 2 * (1 + 123997 / 250250) / 3 := by
    rw [← e1, ← e2]; ring
  have p01 : 0 < k0 - k1 := by
    by_contra h; push Not at h
    have : (k0 - k1) * (k0 + k1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    rw [d01] at this; norm_num at this
  have p12 : 0 < k1 - k2 := by
    by_contra h; push Not at h
    have : (k1 - k2) * (k1 + k2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    rw [d12] at this; norm_num at this
  have g1 : (k0 - k1) * 1.996 < (k0 - k1) * (k0 + k1) :=
    mul_lt_mul_of_pos_left (by linarith) p01
  have g2 : (k1 - k2) * (k1 + k2) < (k1 - k2) * 2.004 :=
    mul_lt_mul_of_pos_left (by linarith) p12
  rw [d01] at g1
  rw [d12] at g2
  refine ⟨v2, by linarith, by linarith, u0, ?_⟩
  linarith

/-- The angle domain contains the angle triple of the scalene triangle with sides
`1, 1.001, 1.005`. -/
theorem exists_scalene_mem_angDom : ∃ α ∈ angDom, IsScaleneAngleTriple α := by
  set A : ℝ := 201 / 200
  set B : ℝ := 1001 / 1000
  set x₀ : ℝ := (A ^ 2 + B ^ 2 - 1) / (2 * A)
  set y₀ : ℝ := √(B ^ 2 - x₀ ^ 2)
  have hy₀ : y₀ ^ 2 = B ^ 2 - x₀ ^ 2 := Real.sq_sqrt (by norm_num [x₀, A, B])
  set pa : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  set pb : EuclideanSpace ℝ (Fin 2) := !₂[A, 0]
  set pc : EuclideanSpace ℝ (Fin 2) := !₂[x₀, y₀]
  have dab : dist pa pb = A := by
    rw [dist_vec2, show ((0 : ℝ) - A) ^ 2 + (0 - 0) ^ 2 = A ^ 2 by ring]
    exact Real.sqrt_sq (by norm_num [A])
  have hA : A ≠ 0 := by norm_num [A]
  have hx₀ : 2 * A * x₀ = A ^ 2 + B ^ 2 - 1 := by simp only [x₀]; field_simp
  have dac : dist pa pc = B := by
    rw [dist_vec2, show ((0 : ℝ) - x₀) ^ 2 + (0 - y₀) ^ 2 = B ^ 2 by linear_combination hy₀]
    exact Real.sqrt_sq (by norm_num [B])
  have dbc : dist pb pc = 1 := by
    rw [dist_vec2, show (A - x₀) ^ 2 + (0 - y₀) ^ 2 = 1 by linear_combination hy₀ - hx₀]
    exact Real.sqrt_one
  have dba : dist pb pa = A := by rw [dist_comm, dab]
  have dca : dist pc pa = B := by rw [dist_comm, dac]
  have dcb : dist pc pb = 1 := by rw [dist_comm, dbc]
  -- the cosines of the angles
  have l1 := EuclideanGeometry.law_cos pb pa pc
  have l2 := EuclideanGeometry.law_cos pc pb pa
  have l3 := EuclideanGeometry.law_cos pa pc pb
  rw [dbc, dba, dca] at l1
  rw [dca, dcb, dab] at l2
  rw [dab, dac, dbc] at l3
  have c1 : Real.cos (∠ pb pa pc) = 168671 / 335335 := by
    simp only [A, B] at l1; linarith
  have c2 : Real.cos (∠ pc pb pa) = 42001 / 83750 := by
    simp only [A, B] at l2; linarith
  have c3 : Real.cos (∠ pa pc pb) = 123997 / 250250 := by
    simp only [A, B] at l3; linarith
  have a1 := angle_mem_Ioo (p₁ := pb) (p₂ := pa) (p₃ := pc) (by rw [c1]; constructor <;> norm_num)
  have a2 := angle_mem_Ioo (p₁ := pc) (p₂ := pb) (p₃ := pa) (by rw [c2]; constructor <;> norm_num)
  have a3 := angle_mem_Ioo (p₁ := pa) (p₂ := pc) (p₃ := pb) (by rw [c3]; constructor <;> norm_num)
  obtain ⟨k1, k1n⟩ := kap_sq a1.1.le a1.2.le
  obtain ⟨k2, k2n⟩ := kap_sq a2.1.le a2.2.le
  obtain ⟨k3, k3n⟩ := kap_sq a3.1.le a3.2.le
  rw [c1] at k1
  rw [c2] at k2
  rw [c3] at k3
  refine ⟨(∠ pb pa pc, ∠ pc pb pa, ∠ pa pc pb), ⟨⟨a1, a2, a3⟩, ?_⟩,
    ⟨pa, pb, pc, ?_, ?_, ?_, rfl⟩⟩
  · simp only [GoodAng, angComp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact good_numeric k1n k2n k3n k1 k2 k3
  · rw [dab, dbc]; norm_num [A]
  · rw [dbc, dist_comm, dac]; norm_num [B]
  · rw [dist_comm, dac, dab]; norm_num [A, B]

theorem isAngleDomain_angDom : IsAngleDomain angDom := by
  refine ⟨isOpen_angDom, fun α hα ↦ ?_, exists_scalene_mem_angDom⟩
  exact ⟨hα.1.1, hα.1.2.1, hα.1.2.2⟩

/-- **Spread triples.** For three values `w₂ < w₁ < w₀` in the box with
`3 (w₀ - w₁) < w₁ - w₂`, the value of `U` at `(w_j, w_j, w_j)` differs from its value at every
other triple of the three values. -/
theorem U3_ne_of_spread {w : Fin 3 → ℝ} (hw : ∀ j, w j ∈ box) (h21 : w 2 < w 1)
    (h10 : w 1 < w 0) (hgap : 3 * (w 0 - w 1) < w 1 - w 2) {π : Fin 3 → Fin 3} {j : Fin 3}
    (hπ : π ≠ fun _ ↦ j) : U3 (w ∘ π) ≠ U3 (fun _ ↦ w j) := by
  have hle0 : ∀ a, w a ≤ w 0 := fun a ↦ by fin_cases a <;> simp <;> linarith
  have hge2 : ∀ a, w 2 ≤ w a := fun a ↦ by fin_cases a <;> simp <;> linarith
  have hwπ : ∀ m, (w ∘ π) m ∈ box := fun m ↦ hw _
  have hc : ∀ a, ∀ m : Fin 3, (fun _ ↦ w a) m ∈ box := fun a m ↦ hw a
  obtain ⟨m, hm⟩ : ∃ m, π m ≠ j := by
    by_contra h; push Not at h; exact hπ (funext h)
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · -- `j = 0`: the maximum
    have hlt : w (π m) < w 0 := by
      have := hm; generalize π m = a at this ⊢; fin_cases a <;> simp_all
      linarith
    exact (U3_lt hwπ (hc 0) (fun m ↦ hle0 (π m)) hlt).ne
  · -- `j = 1`
    by_cases h2 : ∃ m₁, π m₁ = 2
    · by_cases h0 : ∃ m₂, π m₂ = 0
      · obtain ⟨m₁, hm₁⟩ := h2
        let v : Fin 3 → ℝ := fun m ↦ if m = m₁ then w 2 else w 0
        let v' : Fin 3 → ℝ := fun m ↦ if m = m₁ then w 1 else w 0
        have hv : ∀ m, v m ∈ box := fun m ↦ by simp only [v]; split_ifs <;> exact hw _
        have hv' : ∀ m, v' m ∈ box := fun m ↦ by simp only [v']; split_ifs <;> exact hw _
        have h1 : U3 (w ∘ π) ≤ U3 v := U3_le hwπ hv fun m ↦ by
          simp only [v, Function.comp_apply]; split_ifs with h
          · rw [h, hm₁]
          · exact hle0 _
        have h2 := (incr3 hv hv' fun m ↦ by simp only [v, v']; split_ifs <;> linarith).1
        have h3 := (incr3 (hc 1) hv' fun m ↦ by simp only [v']; split_ifs <;> linarith).2
        have s2 : ∑ m, (v' m - v m) = w 1 - w 2 := by
          simp only [v, v']; fin_cases m₁ <;> simp [Fin.sum_univ_three]
        have s3 : ∑ m, (v' m - (fun _ ↦ w 1) m) = 2 * (w 0 - w 1) := by
          simp only [v']; fin_cases m₁ <;> simp [Fin.sum_univ_three] <;> ring
        rw [s2] at h2
        rw [s3] at h3
        intro heq
        linarith
      · push Not at h0
        -- all values are at most `w 1`, one is smaller
        have hle : ∀ m, (w ∘ π) m ≤ w 1 := fun m ↦ by
          have := h0 m; simp only [Function.comp_apply]
          generalize π m = a at this ⊢; fin_cases a <;> simp_all
        have hlt : (w ∘ π) m < w 1 := by
          obtain ⟨m₁, hm₁⟩ := h2
          have := h0 m; simp only [Function.comp_apply]
          generalize π m = a at this hm ⊢; fin_cases a <;> simp_all
        exact (U3_lt hwπ (hc 1) hle hlt).ne
    · push Not at h2
      have hge : ∀ m, w 1 ≤ (w ∘ π) m := fun m ↦ by
        have := h2 m; simp only [Function.comp_apply]
        generalize π m = a at this ⊢; fin_cases a <;> simp_all
      have hlt : w 1 < (w ∘ π) m := by
        have := h2 m; simp only [Function.comp_apply]
        generalize π m = a at this hm ⊢; fin_cases a <;> simp_all
      exact (U3_lt (hc 1) hwπ hge hlt).ne'
  · -- `j = 2`: the minimum
    have hlt : w 2 < w (π m) := by
      have := hm; generalize π m = a at this ⊢; fin_cases a <;> simp_all
      linarith
    exact (U3_lt (hc 2) hwπ (fun m ↦ hge2 (π m)) hlt).ne'

/-! ### Avoiding finitely many equalities -/

section Avoid

variable {P : Type} [DecidableEq P]

/-- The open box `(0.998, 1.002)^P` of parameters. -/
def pbox : Set (P → ℝ) :=
  {s | ∀ p, s p ∈ Ioo (0.998 : ℝ) 1.002}

omit [DecidableEq P] in
theorem isOpen_pbox [Finite P] : IsOpen (pbox (P := P)) := by
  have : pbox (P := P) = ⋂ p, (fun s ↦ s p) ⁻¹' Ioo 0.998 1.002 := by ext; simp [pbox]
  rw [this]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_Ioo.preimage (continuous_apply p)

theorem update_mem_pbox {s : P → ℝ} (hs : s ∈ pbox) (p : P) {x : ℝ}
    (hx : x ∈ Ioo (0.998 : ℝ) 1.002) : Function.update s p x ∈ pbox := fun p' ↦ by
  rcases eq_or_ne p' p with rfl | h
  · simpa using hx
  · simpa [h] using hs p'

/-- A function on the parameter box whose zero set can be avoided: it is continuous on the box,
and either vanishes nowhere on the box or is injective in one parameter. -/
def Avoidable (F : (P → ℝ) → ℝ) : Prop :=
  ContinuousOn F pbox ∧ ((∀ s ∈ pbox, F s ≠ 0) ∨
    ∃ p, ∀ s ∈ pbox, InjOn (fun x ↦ F (Function.update s p x)) (Ioo 0.998 1.002))

theorem avoidable_one : Avoidable (P := P) fun _ ↦ 1 :=
  ⟨continuousOn_const, Or.inl fun _ _ ↦ one_ne_zero⟩

theorem avoid_step {V : Set (P → ℝ)} (hV : IsOpen V) (hne : V.Nonempty) (hVB : V ⊆ pbox)
    {F : (P → ℝ) → ℝ} (hF : Avoidable F) :
    ∃ V' ⊆ V, IsOpen V' ∧ V'.Nonempty ∧ ∀ s ∈ V', F s ≠ 0 := by
  refine ⟨V ∩ F ⁻¹' {0}ᶜ, inter_subset_left,
    (hF.1.mono hVB).isOpen_inter_preimage hV isOpen_compl_singleton, ?_, fun s hs ↦ hs.2⟩
  obtain ⟨s, hs⟩ := hne
  rcases hF.2 with h | ⟨p, hp⟩
  · exact ⟨s, hs, h s (hVB hs)⟩
  by_cases h0 : F s = 0
  swap
  · exact ⟨s, hs, h0⟩
  have hcu : Continuous fun x : ℝ ↦ Function.update s p x :=
    continuous_const.update p continuous_id
  have hW : ∀ᶠ x in 𝓝 (s p), Function.update s p x ∈ V ∧ x ∈ Ioo (0.998 : ℝ) 1.002 := by
    have h1 : (fun x ↦ Function.update s p x) ⁻¹' V ∈ 𝓝 (s p) :=
      hcu.continuousAt.preimage_mem_nhds (by rw [Function.update_eq_self]; exact hV.mem_nhds hs)
    filter_upwards [h1, isOpen_Ioo.mem_nhds (hVB hs p)] with x hx1 hx2 using ⟨hx1, hx2⟩
  obtain ⟨x, ⟨hxV, hxI⟩, hxne⟩ :=
    ((hW.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {s p}ᶜ))).exists
  refine ⟨_, hxV, fun hx0 ↦ hxne (hp s (hVB hs) hxI (hVB hs p) ?_)⟩
  simp only [Function.update_eq_self]
  rw [h0]
  exact hx0

/-- **Avoiding finitely many equalities**: finitely many avoidable functions have a common
nonvanishing point in the box. -/
theorem avoid_finite [Finite P] {K : Type} [Finite K] (F : K → (P → ℝ) → ℝ) (hF : ∀ k, Avoidable (F k)) :
    ∃ s ∈ pbox, ∀ k, F k s ≠ 0 := by
  classical
  cases nonempty_fintype K
  have key : ∀ S : Finset K, ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ pbox ∧
      ∀ k ∈ S, ∀ s ∈ V, F k s ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨pbox, isOpen_pbox, ⟨fun _ ↦ 1, fun _ ↦ by norm_num⟩, subset_rfl, by simp⟩
    | insert k S hk ih =>
      obtain ⟨V, hV, hne, hVB, hS⟩ := ih
      obtain ⟨V', hV'V, hV', hne', hk'⟩ := avoid_step hV hne hVB (hF k)
      refine ⟨V', hV', hne', hV'V.trans hVB, fun k' hk'' s hs ↦ ?_⟩
      rcases Finset.mem_insert.1 hk'' with rfl | h
      · exact hk' s hs
      · exact hS k' h s (hV'V hs)
  obtain ⟨V, -, ⟨s, hs⟩, hVB, h⟩ := key Finset.univ
  exact ⟨s, hVB hs, fun k ↦ h k (Finset.mem_univ _) s hs⟩

end Avoid

/-! ### The frequencies as functions of the parameters -/

section Freq

variable {ρ D : Type} [DecidableEq ρ] [DecidableEq D]

/-- The parameter of a label index: `s_l` for the indices of the repetition `l`, and `s_x` for
`c(x)`. -/
def par : LabelIdx ρ D → ρ ⊕ D :=
  Sum.map Prod.fst id

/-- The factor `κ_i` of the label index `i`: `κ(α_{lj})` for `i(l, j)` and `1` for `c(x)`. -/
def kapIdx (A : ρ → Fin 3 → ℝ) : LabelIdx ρ D → ℝ :=
  Sum.elim (fun lj ↦ kap (A lj.1 lj.2)) fun _ ↦ 1

/-- The frequency `q_i = s_{π(i)} κ_i`. -/
def freq (A : ρ → Fin 3 → ℝ) (s : ρ ⊕ D → ℝ) (i : LabelIdx ρ D) : ℝ :=
  s (par i) * kapIdx A i

/-- The number of entries of `T` with parameter `p`. -/
def cnt (T : Fin 3 → LabelIdx ρ D) (p : ρ ⊕ D) : ℕ :=
  (Finset.univ.filter fun m ↦ par (T m) = p).card

variable {A : ρ → Fin 3 → ℝ}

omit [DecidableEq ρ] [DecidableEq D] in
theorem kapIdx_mem (hA : ∀ l, GoodAng (A l)) (i : LabelIdx ρ D) :
    kapIdx A i ∈ Ioo (0.998 : ℝ) 1.002 := by
  rcases i with ⟨l, j⟩ | x
  · obtain ⟨h1, h2, h3, h4, -⟩ := hA l
    simp only [kapIdx, Sum.elim_inl]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · exact ⟨by linarith, h4⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨h1, by linarith⟩
  · simp only [kapIdx, Sum.elim_inr]; norm_num

omit [DecidableEq ρ] [DecidableEq D] in
theorem freq_mem (hA : ∀ l, GoodAng (A l)) {s : ρ ⊕ D → ℝ} (hs : s ∈ pbox)
    (i : LabelIdx ρ D) : freq A s i ∈ Ioo (0.996 : ℝ) 1.0041 := by
  obtain ⟨k1, k2⟩ := kapIdx_mem hA i
  obtain ⟨s1, s2⟩ := hs (par i)
  simp only [freq]
  constructor <;> nlinarith

omit [DecidableEq ρ] [DecidableEq D] in
theorem freq_box (hA : ∀ l, GoodAng (A l)) {s : ρ ⊕ D → ℝ} (hs : s ∈ pbox)
    (i : LabelIdx ρ D) : freq A s i ∈ box := by
  have := freq_mem hA hs i
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem freq_update (s : ρ ⊕ D → ℝ) (p : ρ ⊕ D) (x : ℝ) (i : LabelIdx ρ D) :
    freq A (Function.update s p x) i = if par i = p then x * kapIdx A i else freq A s i := by
  unfold freq
  split_ifs with h
  · rw [h, Function.update_self]
  · rw [Function.update_of_ne h]

omit [DecidableEq ρ] [DecidableEq D] in
theorem continuous_freq (i : LabelIdx ρ D) : Continuous fun s : ρ ⊕ D → ℝ ↦ freq A s i := by
  unfold freq; fun_prop

omit [DecidableEq ρ] in
theorem kap_ne (hA : ∀ l, GoodAng (A l)) (l : ρ) {j j' : Fin 3} (h : j ≠ j') :
    kap (A l j) ≠ kap (A l j') := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hA l
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals obtain rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 := by fin_cases j' <;> simp
  all_goals first | exact absurd rfl h | exact ne_of_gt (by linarith) | exact ne_of_lt (by linarith)

omit [DecidableEq ρ] [DecidableEq D] in
theorem freq_inl_ne (hA : ∀ l, GoodAng (A l)) {s : ρ ⊕ D → ℝ} (hs : s ∈ pbox) (l : ρ)
    {j j' : Fin 3} (h : j ≠ j') :
    freq A s (Sum.inl (l, j)) ≠ freq A s (Sum.inl (l, j')) := by
  have hpos : 0 < s (Sum.inl l) := by linarith [(hs (Sum.inl l)).1]
  intro heq
  exact kap_ne hA l h (mul_left_cancel₀ hpos.ne' heq)

/-- The sum of the increments of the entries of `T` when the parameter `p` increases from `x` to
`y` lies between `cnt T p · 0.998 (y - x)` and `cnt T p · 1.002 (y - x)`. -/
theorem sum_freq_update (hA : ∀ l, GoodAng (A l)) (s : ρ ⊕ D → ℝ) (p : ρ ⊕ D) {x y : ℝ}
    (hxy : x ≤ y) (T : Fin 3 → LabelIdx ρ D) :
    (cnt T p : ℝ) * (0.998 * (y - x)) ≤
        ∑ m, (freq A (Function.update s p y) (T m) - freq A (Function.update s p x) (T m)) ∧
      ∑ m, (freq A (Function.update s p y) (T m) - freq A (Function.update s p x) (T m)) ≤
        (cnt T p : ℝ) * (1.002 * (y - x)) := by
  have hterm : ∀ m, freq A (Function.update s p y) (T m) - freq A (Function.update s p x) (T m) =
      if par (T m) = p then (y - x) * kapIdx A (T m) else 0 := by
    intro m; rw [freq_update, freq_update]; split_ifs <;> ring
  simp only [hterm]
  have hcnt : ∀ c : ℝ, ∑ m : Fin 3, (if par (T m) = p then c else 0) = (cnt T p : ℝ) * c := by
    intro c; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  constructor
  · rw [← hcnt]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    split_ifs
    · nlinarith [(kapIdx_mem hA (T m)).1]
    · exact le_rfl
  · rw [← hcnt]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    split_ifs
    · nlinarith [(kapIdx_mem hA (T m)).2]
    · exact le_rfl

theorem cnt_le_three (T : Fin 3 → LabelIdx ρ D) (p : ρ ⊕ D) : cnt T p ≤ 3 :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- **Different counts**: if the triple `T` uses the parameter `p` more often than `T'`, then
`U(q_T) - U(q_{T'})` is strictly increasing in `p`. -/
theorem strictMono_U3_sub (hA : ∀ l, GoodAng (A l)) {s : ρ ⊕ D → ℝ} (hs : s ∈ pbox)
    (p : ρ ⊕ D) {T T' : Fin 3 → LabelIdx ρ D} (hc : cnt T' p < cnt T p) :
    StrictMonoOn (fun x ↦ U3 (freq A (Function.update s p x) ∘ T) -
      U3 (freq A (Function.update s p x) ∘ T')) (Ioo 0.998 1.002) := by
  intro x hx y hy hxy
  have hb : ∀ z ∈ Ioo (0.998 : ℝ) 1.002, ∀ (T : Fin 3 → LabelIdx ρ D) m,
      (freq A (Function.update s p z) ∘ T) m ∈ box :=
    fun z hz T m ↦ freq_box hA (update_mem_pbox hs p hz) _
  have hle : ∀ (T : Fin 3 → LabelIdx ρ D) m,
      (freq A (Function.update s p x) ∘ T) m ≤ (freq A (Function.update s p y) ∘ T) m := by
    intro T m
    simp only [Function.comp_apply, freq_update]
    split_ifs
    · nlinarith [(kapIdx_mem hA (T m)).1]
    · exact le_rfl
  have i1 := (incr3 (hb x hx T) (hb y hy T) (hle T)).1
  have i2 := (incr3 (hb x hx T') (hb y hy T') (hle T')).2
  obtain ⟨l1, -⟩ := sum_freq_update hA s p hxy.le T
  obtain ⟨-, u2⟩ := sum_freq_update hA s p hxy.le T'
  simp only [Function.comp_apply] at i1 i2
  have hc3 : (cnt T p : ℝ) ≤ 3 := by exact_mod_cast cnt_le_three T p
  have hc' : (cnt T' p : ℝ) + 1 ≤ cnt T p := by exact_mod_cast hc
  have hyx : 0 < y - x := sub_pos.2 hxy
  simp only
  nlinarith [mul_le_mul_of_nonneg_right hc' hyx.le, mul_le_mul_of_nonneg_right hc3 hyx.le]

theorem exists_of_cnt_eq {T T' : Fin 3 → LabelIdx ρ D} (h : ∀ p, cnt T p = cnt T' p)
    (m : Fin 3) : ∃ m', par (T m') = par (T' m) := by
  have h1 : 0 < cnt T' (par (T' m)) := Finset.card_pos.2 ⟨m, by simp⟩
  rw [← h] at h1
  obtain ⟨m', hm'⟩ := Finset.card_pos.1 h1
  exact ⟨m', (Finset.mem_filter.1 hm').2⟩

omit [DecidableEq ρ] [DecidableEq D] in
theorem eq_inl_of_par {i : LabelIdx ρ D} {l : ρ} (h : par i = Sum.inl l) :
    ∃ j, i = Sum.inl (l, j) := by
  rcases i with ⟨l', j⟩ | y
  · simp only [par, Sum.map_inl, Sum.inl.injEq] at h
    exact ⟨j, by rw [h]⟩
  · simp [par] at h

omit [DecidableEq ρ] [DecidableEq D] in
theorem eq_inr_of_par {i : LabelIdx ρ D} {x : D} (h : par i = Sum.inr x) : i = Sum.inr x := by
  rcases i with ⟨l', j⟩ | y
  · simp [par] at h
  · simp only [par, Sum.map_inr, id, Sum.inr.injEq] at h
    rw [h]

/-- **Equal counts, the triple `(i, i, i)`.** -/
theorem auto_iii (hA : ∀ l, GoodAng (A l)) {s : ρ ⊕ D → ℝ} (hs : s ∈ pbox) (i : LabelIdx ρ D)
    (T' : Fin 3 → LabelIdx ρ D) (hc : ∀ p, cnt (fun _ ↦ i) p = cnt T' p)
    (hne : tripleMultiset T' ≠ tripleMultiset fun _ ↦ i) :
    U3 (freq A s ∘ fun _ ↦ i) ≠ U3 (freq A s ∘ T') := by
  have hpar : ∀ m, par (T' m) = par i := fun m ↦ by
    obtain ⟨m', h⟩ := exists_of_cnt_eq hc m; exact h.symm
  rcases i with ⟨l, j⟩ | x
  · choose π hπ using fun m ↦ eq_inl_of_par (hpar m)
    have hT' : T' = fun m ↦ Sum.inl (l, π m) := funext hπ
    subst hT'
    have hπne : π ≠ fun _ ↦ j := by rintro rfl; exact hne rfl
    obtain ⟨g1, g2, g3, g4, g5⟩ := hA l
    have hsl := hs (Sum.inl l)
    have hw : ∀ j, (fun j ↦ s (Sum.inl l) * kap (A l j)) j ∈ box :=
      fun j ↦ freq_box hA hs (Sum.inl (l, j))
    have := U3_ne_of_spread hw (by nlinarith [hsl.1]) (by nlinarith [hsl.1])
      (by nlinarith [hsl.1]) hπne
    exact fun h ↦ this h.symm
  · have hT' : T' = fun _ ↦ Sum.inr x := funext fun m ↦ eq_inr_of_par (hpar m)
    exact absurd (by rw [hT']) hne

/-- **Equal counts, the triple `(i, c(x_i), c(x_i))`.** -/
theorem auto_icc (hA : ∀ l, GoodAng (A l)) {s : ρ ⊕ D → ℝ} (hs : s ∈ pbox)
    (ptOf : LabelIdx ρ D → D) (hpt : ∀ x, ptOf (Sum.inr x) = x) (i : LabelIdx ρ D)
    (T' : Fin 3 → LabelIdx ρ D)
    (hc : ∀ p, cnt ![i, Sum.inr (ptOf i), Sum.inr (ptOf i)] p = cnt T' p)
    (hne : tripleMultiset T' ≠ tripleMultiset ![i, Sum.inr (ptOf i), Sum.inr (ptOf i)]) :
    U3 (freq A s ∘ ![i, Sum.inr (ptOf i), Sum.inr (ptOf i)]) ≠ U3 (freq A s ∘ T') := by
  rcases i with ⟨l, j⟩ | x
  · set c : LabelIdx ρ D := Sum.inr (ptOf (Sum.inl (l, j)))
    set T : Fin 3 → LabelIdx ρ D := ![Sum.inl (l, j), c, c]
    have hcntl : cnt T (Sum.inl l) = 1 := by
      rw [cnt, Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases m <;> simp [T, c, par]
    rw [hc] at hcntl
    obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.1 hcntl
    have hmem : ∀ m, par (T' m) = Sum.inl l ↔ m = m₀ := fun m ↦ by
      have := Finset.ext_iff.1 hm₀ m
      simpa using this
    obtain ⟨j', hj'⟩ := eq_inl_of_par ((hmem m₀).2 rfl)
    have hothers : ∀ m, m ≠ m₀ → T' m = c := by
      intro m hm
      obtain ⟨m', hm'⟩ := exists_of_cnt_eq hc m
      have hne' : par (T' m) ≠ Sum.inl l := fun h ↦ hm ((hmem m).1 h)
      obtain rfl | rfl | rfl : m' = 0 ∨ m' = 1 ∨ m' = 2 := by fin_cases m' <;> simp
      · exact absurd hm'.symm hne'
      · exact eq_inr_of_par hm'.symm
      · exact eq_inr_of_par hm'.symm
    have hv : ∀ m, T' m = if m = m₀ then Sum.inl (l, j') else c := fun m ↦ by
      split_ifs with h
      · rw [h, hj']
      · exact hothers m h
    have hjj : j' ≠ j := by
      rintro rfl
      apply hne
      simp only [tripleMultiset, hv, T]
      obtain rfl | rfl | rfl : m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 := by fin_cases m₀ <;> simp
      · simp
      · simp [Multiset.insert_eq_cons, Multiset.cons_swap]
      · simp only [Multiset.insert_eq_cons]
        simp
        rw [← Multiset.cons_zero, ← Multiset.cons_zero, Multiset.cons_swap c (Sum.inl (l, j')) 0,
          Multiset.cons_swap c (Sum.inl (l, j'))]
    have hU' : U3 (freq A s ∘ T') =
        circumSq (freq A s (Sum.inl (l, j'))) (freq A s c) (freq A s c) :=
      U3_single (m₀ := m₀) (by simp [hj']) (fun m hm ↦ by simp [hothers m hm])
    change circumSq (freq A s (Sum.inl (l, j))) (freq A s c) (freq A s c) ≠ _
    rw [hU']
    have hk := freq_inl_ne hA hs l hjj
    have hb := freq_box hA hs
    rcases lt_or_gt_of_ne hk with h | h
    · have := (incr1 (hb _) (hb _) h.le (hb c) (hb c)).1
      intro heq; nlinarith
    · have := (incr1 (hb _) (hb _) h.le (hb c) (hb c)).1
      intro heq; nlinarith
  · have hT : (![Sum.inr x, Sum.inr (ptOf (Sum.inr x)), Sum.inr (ptOf (Sum.inr x))] :
        Fin 3 → LabelIdx ρ D) = fun _ ↦ Sum.inr x := by
      rw [hpt]; funext m; fin_cases m <;> rfl
    rw [hT] at hc hne ⊢
    exact auto_iii hA hs _ T' hc hne

end Freq

/-! ### Separation persists on small intervals -/

theorem ev_sep {n m : ℕ} {f : (Fin n → ℝ) → ℝ} {g : (Fin m → ℝ) → ℝ} {c : Fin n → ℝ}
    {c' : Fin m → ℝ} (hf : ContinuousAt f c) (hg : ContinuousAt g c') (h : f c ≠ g c') :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v v', (∀ j, v j ∈ Icc (c j - δ) (c j + δ)) →
      (∀ j, v' j ∈ Icc (c' j - δ) (c' j + δ)) → f v ≠ g v' := by
  set ε := |f c - g c'| / 2
  have hε : 0 < ε := by have := abs_pos.2 (sub_ne_zero.2 h); positivity
  obtain ⟨η, hη, hfη⟩ := Metric.continuousAt_iff.1 hf ε hε
  obtain ⟨η', hη', hgη⟩ := Metric.continuousAt_iff.1 hg ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη hη')] with δ hδ v v' hv hv' heq
  have hd : ∀ {k : ℕ} (a b : Fin k → ℝ), (∀ j, a j ∈ Icc (b j - δ) (b j + δ)) → dist a b ≤ δ :=
    fun a b hab ↦ (dist_pi_le_iff hδ.1.le).2 fun j ↦ by
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [(hab j).1, (hab j).2]
  have h1 := hfη ((hd v c hv).trans_lt (hδ.2.trans_le (min_le_left _ _)))
  have h2 := hgη ((hd v' c' hv').trans_lt (hδ.2.trans_le (min_le_right _ _)))
  rw [Real.dist_eq, heq] at h1
  rw [Real.dist_eq] at h2
  have := abs_sub_le (f c) (g v') (g c')
  rw [abs_sub_comm] at h1
  have hεdef : ε = |f c - g c'| / 2 := rfl
  linarith

/-! ### The choice of the labels -/

section Core

variable {ρ D : Type} [Fintype ρ] [Fintype D] [DecidableEq ρ] [DecidableEq D]

omit [Fintype ρ] [Fintype D] [DecidableEq ρ] [DecidableEq D] in
theorem par_ne_of_notMem {l : ρ} {i : LabelIdx ρ D} (h : i ∉ repIdx l) : par i ≠ Sum.inl l := by
  intro hp
  obtain ⟨j, rfl⟩ := eq_inl_of_par hp
  exact h ⟨j, rfl⟩

theorem one_lt_sqrt_three : 1 < √3 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Lemma 19** for repetitions `ρ` with angles `A l j` satisfying `GoodAng`, with item 3 for
all pairs of distinct repetitions. -/
theorem core (A : ρ → Fin 3 → ℝ) (hA : ∀ l, GoodAng (A l)) (ptOf : LabelIdx ρ D → D)
    (hpt : ∀ x, ptOf (Sum.inr x) = x) :
    ∃ (r κ : ρ → ℝ) (q δ : LabelIdx ρ D → ℝ),
      let I := fun i ↦ Icc (q i - δ i) (q i + δ i)
      let K := fun l ↦ Icc (r l - κ l) (r l + κ l)
      (∀ l, r l ∈ waveR ∧ 0 < κ l ∧ K l ⊆ waveR) ∧
      (∀ i, 0 < δ i ∧ I i ⊆ Ioo (0.995 : ℝ) 1.005) ∧
      Pairwise (fun i i' ↦ Disjoint (I i) (I i')) ∧
      (∀ l j, q (Sum.inl (l, j)) = 2 * r l * Real.cos (A l j / 2)) ∧
      (∀ i, IsDistinguishedOf I (fun _ ↦ i) ∧
        IsDistinguishedOf I ![i, Sum.inr (ptOf i), Sum.inr (ptOf i)]) ∧
      ∀ l l', l ≠ l' → Disjoint (ratioSet I K l) (ratioSet I K l') := by
  classical
  let Tof : LabelIdx ρ D → Bool → Fin 3 → LabelIdx ρ D := fun i b ↦
    cond b (fun _ ↦ i) ![i, Sum.inr (ptOf i), Sum.inr (ptOf i)]
  -- the equalities to be avoided
  let FA : LabelIdx ρ D × LabelIdx ρ D → (ρ ⊕ D → ℝ) → ℝ := fun c s ↦
    if par c.1 = par c.2 then 1 else freq A s c.1 - freq A s c.2
  let FB : LabelIdx ρ D × Bool × (Fin 3 → LabelIdx ρ D) → (ρ ⊕ D → ℝ) → ℝ := fun c s ↦
    if ∀ p, cnt (Tof c.1 c.2.1) p = cnt c.2.2 p then 1 else
      U3 (freq A s ∘ Tof c.1 c.2.1) - U3 (freq A s ∘ c.2.2)
  let FC : ρ × ρ × LabelIdx ρ D × LabelIdx ρ D → (ρ ⊕ D → ℝ) → ℝ := fun c s ↦
    if c.1 = c.2.1 ∨ par c.2.2.1 = Sum.inl c.1 ∨ par c.2.2.2 = Sum.inl c.2.1 then 1 else
      freq A s c.2.2.1 / s (Sum.inl c.1) - freq A s c.2.2.2 / s (Sum.inl c.2.1)
  have hpos : ∀ s ∈ pbox, ∀ p : ρ ⊕ D, 0 < s p := fun s hs p ↦ by linarith [(hs p).1]
  have hFA : ∀ c, Avoidable (FA c) := by
    rintro ⟨i, i'⟩
    by_cases h : par i = par i'
    · simp only [FA, h, ↓reduceIte]; exact avoidable_one
    simp only [FA, h, ↓reduceIte]
    refine ⟨((continuous_freq i).sub (continuous_freq i')).continuousOn,
      Or.inr ⟨par i, fun s hs ↦ ?_⟩⟩
    refine StrictMonoOn.injOn fun x hx y hy hxy ↦ ?_
    simp only [freq_update, ↓reduceIte, Ne.symm h]
    nlinarith [(kapIdx_mem hA i).1]
  have hFB : ∀ c, Avoidable (FB c) := by
    rintro ⟨i, b, T'⟩
    by_cases h : ∀ p, cnt (Tof i b) p = cnt T' p
    · simp only [FB, h, implies_true, ↓reduceIte]; exact avoidable_one
    simp only [FB, h, ↓reduceIte]
    refine ⟨fun s hs ↦ ?_, Or.inr ?_⟩
    · have hc : ∀ T : Fin 3 → LabelIdx ρ D, ContinuousAt (fun s ↦ U3 (freq A s ∘ T)) s :=
        fun T ↦ ContinuousAt.comp (g := U3) (f := fun s ↦ freq A s ∘ T)
          (continuousAt_U3 fun m ↦ freq_box hA hs (T m))
          (continuous_pi fun m ↦ continuous_freq (T m)).continuousAt
      exact ((hc _).sub (hc _)).continuousWithinAt
    push Not at h
    obtain ⟨p, hp⟩ := h
    refine ⟨p, fun s hs ↦ ?_⟩
    rcases lt_or_gt_of_ne hp with hlt | hlt
    · have := (strictMono_U3_sub hA hs p hlt).injOn
      intro x hx y hy hxy
      exact this hx hy (by simp only at hxy ⊢; linarith)
    · exact (strictMono_U3_sub hA hs p hlt).injOn
  have hFC : ∀ c, Avoidable (FC c) := by
    rintro ⟨l, l', i, i'⟩
    by_cases h : l = l' ∨ par i = Sum.inl l ∨ par i' = Sum.inl l'
    · simp only [FC, h, ↓reduceIte]; exact avoidable_one
    simp only [FC, h, ↓reduceIte]
    push Not at h
    obtain ⟨hll, hi, hi'⟩ := h
    refine ⟨fun s hs ↦ ?_, Or.inr ⟨Sum.inl l, fun s hs ↦ ?_⟩⟩
    · exact (((continuous_freq i).continuousAt.div (continuous_apply _).continuousAt
        (hpos s hs _).ne').sub ((continuous_freq i').continuousAt.div
          (continuous_apply _).continuousAt (hpos s hs _).ne')).continuousWithinAt
    refine StrictAntiOn.injOn fun x hx y hy hxy ↦ ?_
    have hl' : (Sum.inl l' : ρ ⊕ D) ≠ Sum.inl l := fun h ↦ hll (Sum.inl_injective h).symm
    simp only [freq_update, hi, ↓reduceIte, Function.update_self, Function.update_of_ne hl']
    have hfi := (freq_mem hA hs i).1
    have hsl' := hpos s hs (Sum.inl l')
    have h1 : freq A s i / y < freq A s i / x :=
      div_lt_div_of_pos_left (by linarith) (by linarith [hx.1]) hxy
    have h2 : (if par i' = Sum.inl l then x * kapIdx A i' else freq A s i') / s (Sum.inl l') ≤
        (if par i' = Sum.inl l then y * kapIdx A i' else freq A s i') / s (Sum.inl l') := by
      rw [div_le_div_iff_of_pos_right hsl']
      split_ifs
      · nlinarith [(kapIdx_mem hA i').1]
      · exact le_rfl
    linarith
  obtain ⟨s, hs, hsF⟩ := avoid_finite (Sum.elim FA (Sum.elim FB FC))
    (by rintro (c | c | c); exacts [hFA c, hFB c, hFC c])
  set q := freq A s with hq
  set r : ρ → ℝ := fun l ↦ s (Sum.inl l) / √3 with hr
  have h3 := one_lt_sqrt_three
  -- the separations at the centers
  have fA : ∀ i i', i ≠ i' → q i ≠ q i' := by
    intro i i' hii
    by_cases hp : par i = par i'
    · rcases i with ⟨l, j⟩ | x <;> rcases i' with ⟨l', j'⟩ | x'
      · simp only [par, Sum.map_inl, Sum.inl.injEq] at hp
        subst hp
        exact freq_inl_ne hA hs l (fun h ↦ hii (by rw [h]))
      · simp [par] at hp
      · simp [par] at hp
      · simp only [par, Sum.map_inr, id, Sum.inr.injEq] at hp
        exact absurd (by rw [hp]) hii
    · have := hsF (Sum.inl (i, i'))
      simp only [Sum.elim_inl, FA, hp, ↓reduceIte] at this
      exact sub_ne_zero.1 this
  have fB : ∀ i b T', tripleMultiset T' ≠ tripleMultiset (Tof i b) →
      U3 (q ∘ Tof i b) ≠ U3 (q ∘ T') := by
    intro i b T' hne
    by_cases hc : ∀ p, cnt (Tof i b) p = cnt T' p
    · cases b
      · exact auto_icc hA hs ptOf hpt i T' hc hne
      · exact auto_iii hA hs i T' hc hne
    · have := hsF (Sum.inr (Sum.inl (i, b, T')))
      simp only [Sum.elim_inr, Sum.elim_inl, FB, hc, ↓reduceIte] at this
      exact sub_ne_zero.1 this
  have fC : ∀ l l' i i', l ≠ l' → par i ≠ Sum.inl l → par i' ≠ Sum.inl l' →
      q i / (2 * r l) ≠ q i' / (2 * r l') := by
    intro l l' i i' hll hi hi'
    have := hsF (Sum.inr (Sum.inr (l, l', i, i')))
    simp only [Sum.elim_inr, FC, hll, hi, hi', or_self, ↓reduceIte] at this
    have e : ∀ i l, q i / (2 * r l) = √3 / 2 * (freq A s i / s (Sum.inl l)) := by
      intro i l
      have := hpos s hs (Sum.inl l)
      simp only [hr, hq]
      field_simp
    rw [e, e]
    intro heq
    exact this (sub_eq_zero.2 (mul_left_cancel₀ (by positivity) heq))
  -- the separations persist on small intervals
  have E3 : ∀ c : LabelIdx ρ D × LabelIdx ρ D, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c.1 ≠ c.2 → 2 * δ < |q c.1 - q c.2| := by
    rintro ⟨i, i'⟩
    by_cases h : i = i'
    · exact Eventually.of_forall fun _ h' ↦ absurd h h'
    · have : 0 < |q i - q i'| / 2 := by
        have := abs_pos.2 (sub_ne_zero.2 (fA i i' h)); positivity
      filter_upwards [Ioo_mem_nhdsGT this] with δ hδ _
      linarith [hδ.2]
  have E4 : ∀ c : LabelIdx ρ D × Bool × (Fin 3 → LabelIdx ρ D), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      tripleMultiset c.2.2 ≠ tripleMultiset (Tof c.1 c.2.1) → ∀ v v' : Fin 3 → ℝ,
        (∀ j, v j ∈ Icc (q (Tof c.1 c.2.1 j) - δ) (q (Tof c.1 c.2.1 j) + δ)) →
        (∀ j, v' j ∈ Icc (q (c.2.2 j) - δ) (q (c.2.2 j) + δ)) → U3 v ≠ U3 v' := by
    rintro ⟨i, b, T'⟩
    by_cases h : tripleMultiset T' = tripleMultiset (Tof i b)
    · exact Eventually.of_forall fun _ h' ↦ absurd h h'
    · filter_upwards [ev_sep (continuousAt_U3 fun j ↦ freq_box hA hs (Tof i b j))
        (continuousAt_U3 fun j ↦ freq_box hA hs (T' j)) (fB i b T' h)] with δ hδ _
      exact hδ
  have E5 : ∀ c : ρ × ρ × LabelIdx ρ D × LabelIdx ρ D, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c.1 ≠ c.2.1 → par c.2.2.1 ≠ Sum.inl c.1 → par c.2.2.2 ≠ Sum.inl c.2.1 →
        ∀ v v' : Fin 2 → ℝ,
        (∀ j, v j ∈ Icc (![q c.2.2.1, r c.1] j - δ) (![q c.2.2.1, r c.1] j + δ)) →
        (∀ j, v' j ∈ Icc (![q c.2.2.2, r c.2.1] j - δ) (![q c.2.2.2, r c.2.1] j + δ)) →
        v 0 / (2 * v 1) ≠ v' 0 / (2 * v' 1) := by
    rintro ⟨l, l', i, i'⟩
    by_cases h : l ≠ l' ∧ par i ≠ Sum.inl l ∧ par i' ≠ Sum.inl l'
    · have hr0 : ∀ l, r l ≠ 0 := fun l ↦ by
        have := hpos s hs (Sum.inl l); simp only [hr]; positivity
      have hcont : ∀ l (x : ℝ), ContinuousAt (fun v : Fin 2 → ℝ ↦ v 0 / (2 * v 1)) ![x, r l] :=
        fun l x ↦ (continuous_apply 0).continuousAt.div
          (continuous_const.mul (continuous_apply 1)).continuousAt (by simp [hr0 l])
      filter_upwards [ev_sep (hcont l (q i)) (hcont l' (q i'))
        (by simpa using fC l l' i i' h.1 h.2.1 h.2.2)] with δ hδ _ _ _
      exact hδ
    · filter_upwards with δ h1 h2 h3
      exact absurd ⟨h1, h2, h3⟩ h
  obtain ⟨δ, hδ, h3', h4', h5'⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 0.0005 from
      Ioo_mem_nhdsGT (by norm_num)).and
    ((eventually_all.2 E3).and ((eventually_all.2 E4).and (eventually_all.2 E5)))).exists
  refine ⟨r, fun _ ↦ δ, q, fun _ ↦ δ, ?_⟩
  intro I K
  have hrR : ∀ l, r l - 1 / √3 ∈ Ioo (-0.002 : ℝ) 0.002 := by
    intro l
    have hsl := hs (Sum.inl l)
    have e : r l - 1 / √3 = (s (Sum.inl l) - 1) / √3 := by simp only [hr]; ring
    rw [e, mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith [hsl.1, hsl.2]
  refine ⟨fun l ↦ ⟨?_, hδ.1, ?_⟩, fun i ↦ ⟨hδ.1, ?_⟩, fun i i' hii ↦ ?_, fun l j ↦ ?_,
    fun i ↦ ⟨?_, ?_⟩, fun l l' hll ↦ ?_⟩
  · have := hrR l
    simp only [waveR, mem_Ioo]
    constructor <;> linarith [this.1, this.2]
  · intro x hx
    have := hrR l
    simp only [K, mem_Icc] at hx
    simp only [waveR, mem_Ioo]
    constructor <;> linarith [this.1, this.2, hx.1, hx.2, hδ.2]
  · intro x hx
    have := freq_mem hA hs i
    simp only [I, mem_Icc] at hx
    simp only [mem_Ioo]
    constructor <;> linarith [this.1, this.2, hx.1, hx.2, hδ.2]
  · have := h3' (i, i') hii
    refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
    simp only [I, mem_Icc] at hx hx'
    simp only at this
    rcases abs_cases (q i - q i') with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  · simp only [hq, hr, freq, par, kapIdx, Sum.map_inl, Sum.elim_inl, kap]
    ring
  · intro T' hT'
    exact Set.disjoint_left.2 fun U ⟨v, hv, hU⟩ ⟨v', hv', hU'⟩ ↦
      h4' (i, true, T') hT' v v' hv hv' (hU.symm.trans hU')
  · intro T' hT'
    exact Set.disjoint_left.2 fun U ⟨v, hv, hU⟩ ⟨v', hv', hU'⟩ ↦
      h4' (i, false, T') hT' v v' hv hv' (hU.symm.trans hU')
  · refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
    simp only [ratioSet, mem_iUnion] at hx hx'
    obtain ⟨i, hi, p, hp, r', hr', rfl⟩ := hx
    obtain ⟨i', hi', p', hp', r'', hr'', heq⟩ := hx'
    refine h5' (l, l', i, i') hll (par_ne_of_notMem hi) (par_ne_of_notMem hi') ![p, r'] ![p', r'']
      (fun j ↦ ?_) (fun j ↦ ?_) (by simpa using heq)
    · fin_cases j
      · simpa [I] using hp
      · simpa [K] using hr'
    · fin_cases j
      · simpa [I] using hp'
      · simpa [K] using hr''

end Core

end LabelChoice

/-- **Lemma 19** (choice of labels). There is an angle domain `Ω` with the following property.
Let `D` be a finite set of `m ≥ 1` points and take a finite list of ordered triples `vert e` of
distinct points of `D` with angle triples `ang e ∈ Ω`. Repeat each entry `m³ + 1` times; the
repetitions are the pairs `l = (e, k)`. Use the label indices `i(l, j)` and `c(x)` (`LabelIdx`),
with the point `x_{i(l, j)} = vert e j` and `x_{c(x)} = x`.

One can choose numbers `r_l ∈ ℛ`, closed intervals `K_l = [r_l - κ_l, r_l + κ_l] ⊆ ℛ` with
`κ_l > 0`, and closed intervals `𝓘_i = [q_i - δ_i, q_i + δ_i]` with `δ_i > 0` such that
1. the intervals `𝓘_i` are pairwise disjoint and included in `(.995, 1.005)`, and
   `q_{i(l, j)} = 2 r_l cos(α_{lj}/2)` (14);
2. for every `i`, the triples `(i, i, i)` and `(i, c(x_i), c(x_i))` are distinguished;
3. for distinct repetitions `l, l'` of the same entry, `R_l ∩ R_{l'} = ∅`. -/
theorem lemma19_labels :
    ∃ Ω : Set (ℝ × ℝ × ℝ), IsAngleDomain Ω ∧
      ∀ (D : Type) [Fintype D] [Nonempty D] (ε : Type) [Fintype ε] (vert : ε → Fin 3 → D)
        (ang : ε → ℝ × ℝ × ℝ), (∀ e, Function.Injective (vert e)) → (∀ e, ang e ∈ Ω) →
      let ρ := ε × Fin (Fintype.card D ^ 3 + 1)
      let ptOf : LabelIdx ρ D → D := Sum.elim (fun lj ↦ vert lj.1.1 lj.2) id
      ∃ (r κ : ρ → ℝ) (q δ : LabelIdx ρ D → ℝ),
        let I := fun i ↦ Icc (q i - δ i) (q i + δ i)
        let K := fun l ↦ Icc (r l - κ l) (r l + κ l)
        (∀ l, r l ∈ waveR ∧ 0 < κ l ∧ K l ⊆ waveR) ∧
        (∀ i, 0 < δ i ∧ I i ⊆ Ioo (0.995 : ℝ) 1.005) ∧ Pairwise (fun i i' ↦ Disjoint (I i) (I i')) ∧
        (∀ l j, q (Sum.inl (l, j)) = 2 * r l * Real.cos (angComp (ang l.1) j / 2)) ∧
        (∀ i, IsDistinguishedOf I (fun _ ↦ i) ∧
          IsDistinguishedOf I ![i, Sum.inr (ptOf i), Sum.inr (ptOf i)]) ∧
        ∀ (e : ε) (k k' : Fin (Fintype.card D ^ 3 + 1)), k ≠ k' →
          Disjoint (ratioSet I K (e, k)) (ratioSet I K (e, k')) := by
  classical
  refine ⟨LabelChoice.angDom, LabelChoice.isAngleDomain_angDom, ?_⟩
  intro D _ _ ε _ vert ang _ hang
  obtain ⟨r, κ, q, δ, h⟩ := LabelChoice.core (ρ := ε × Fin (Fintype.card D ^ 3 + 1))
    (fun l ↦ angComp (ang l.1)) (fun l ↦ (hang l.1).2) (Sum.elim (fun lj ↦ vert lj.1.1 lj.2) id)
    (fun _ ↦ rfl)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨r, κ, q, δ, h1, h2, h3, h4, h5, fun e k k' hk ↦ h6 _ _ fun h ↦ hk (Prod.ext_iff.1 h).2⟩

end HearSurface
