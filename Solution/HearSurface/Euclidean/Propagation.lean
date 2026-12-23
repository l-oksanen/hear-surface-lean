module

public import Solution.HearSurface.Euclidean.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.UnitInterval

/-!
# Propagation of positivity in an annulus (Lemma 17, item 2, geometric part)

Let `P` be an open set of positive values in the plane with `P = -P`. Suppose that a point `ξ` of
an annulus `A` lies in `P` if `ξ = η + (ξ - η)` with `η` and `ξ - η` in `P`. The doubling argument
of the paper shows: if three balls of radius `s` around a triple with sum zero lie in `P`, then the
balls of radius `2s` around the triple, intersected with `A`, lie in `P`. Moving a triple with
sum zero along a path in `A³` propagates membership in `P`. If the radii of `A` satisfy
`r₁ ≤ 2 r₀`, then a path joins any triple in `A³` with sum zero to a triple whose first vector is
any given point of `A`.

* `doubling`, `balls_subset_of_mem`: the doubling argument and its iteration.
* `path_propagation`: propagation along a path of triples.
* `exists_triple_path`: the path of triples in `ℂ`.
* `pos_of_mem_annulus`: a continuous even function `G` on `ℝ²`, positive somewhere, with the
  positivity set described by the convolution condition, is positive on the open annulus.
-/

@[expose] public noncomputable section

namespace HearSurface

open Metric Set Topology Filter

section Generic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P A : Set V}

/-- **The doubling step** of the proof of Lemma 17: if `ξ₁ + ξ₂ + ξ₃ = 0` and the balls of radius
`s` around `ξ₂` and `ξ₃` lie in `P`, then the ball of radius `2s` around `ξ₁`, intersected
with `A`, lies in `P`. -/
theorem doubling (hneg : ∀ ξ ∈ P, -ξ ∈ P) (hconv : ∀ ξ ∈ A, ∀ η ∈ P, ξ - η ∈ P → ξ ∈ P)
    {ξ₁ ξ₂ ξ₃ : V} (hsum : ξ₁ + ξ₂ + ξ₃ = 0) {s : ℝ} (h₂ : ball ξ₂ s ⊆ P) (h₃ : ball ξ₃ s ⊆ P) :
    ball ξ₁ (2 * s) ∩ A ⊆ P := by
  rintro ξ ⟨hξ, hA⟩
  set d := ξ - ξ₁
  have hd : ‖(1 / 2 : ℝ) • d‖ < s := by
    rw [mem_ball, dist_eq_norm] at hξ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  have hξ₁ : ξ₁ = -ξ₂ - ξ₃ := by rw [← sub_eq_zero, ← hsum]; abel
  refine hconv ξ hA (-ξ₂ + (1 / 2 : ℝ) • d) ?_ ?_
  · have h : ξ₂ - (1 / 2 : ℝ) • d ∈ P := h₂ (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hd)
    convert hneg _ h using 1
    abel
  · have h : ξ₃ - (1 / 2 : ℝ) • d ∈ P := h₃ (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hd)
    convert hneg _ h using 1
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • d) = d := by rw [smul_smul]; norm_num
    have : ξ = -ξ₂ - ξ₃ + d := by rw [← hξ₁]; simp [d]
    rw [this]
    nth_rewrite 1 [← h2]
    rw [two_smul]
    abel

/-- **The iterated doubling**: if a triple with sum zero lies in `P` and the balls of radius `ρ`
around it lie in `A`, then these balls lie in `P`. -/
theorem balls_subset_of_mem (hP : IsOpen P) (hneg : ∀ ξ ∈ P, -ξ ∈ P)
    (hconv : ∀ ξ ∈ A, ∀ η ∈ P, ξ - η ∈ P → ξ ∈ P) {ξ₁ ξ₂ ξ₃ : V} (hsum : ξ₁ + ξ₂ + ξ₃ = 0)
    (h₁ : ξ₁ ∈ P) (h₂ : ξ₂ ∈ P) (h₃ : ξ₃ ∈ P) {ρ : ℝ} (hA₁ : ball ξ₁ ρ ⊆ A)
    (hA₂ : ball ξ₂ ρ ⊆ A) (hA₃ : ball ξ₃ ρ ⊆ A) :
    ball ξ₁ ρ ⊆ P ∧ ball ξ₂ ρ ⊆ P ∧ ball ξ₃ ρ ⊆ P := by
  rcases le_or_gt ρ 0 with hρ0 | hρ0
  · simp [ball_eq_empty.2 hρ0]
  obtain ⟨s₁, hs₁, hb₁⟩ := Metric.isOpen_iff.1 hP ξ₁ h₁
  obtain ⟨s₂, hs₂, hb₂⟩ := Metric.isOpen_iff.1 hP ξ₂ h₂
  obtain ⟨s₃, hs₃, hb₃⟩ := Metric.isOpen_iff.1 hP ξ₃ h₃
  set s := min s₁ (min s₂ s₃)
  have hs : 0 < s := lt_min hs₁ (lt_min hs₂ hs₃)
  have hsum₂ : ξ₂ + ξ₃ + ξ₁ = 0 := by rw [← hsum]; abel
  have hsum₃ : ξ₃ + ξ₁ + ξ₂ = 0 := by rw [← hsum]; abel
  have key : ∀ m : ℕ, ball ξ₁ (min (2 ^ m * s) ρ) ⊆ P ∧ ball ξ₂ (min (2 ^ m * s) ρ) ⊆ P ∧
      ball ξ₃ (min (2 ^ m * s) ρ) ⊆ P := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, one_mul]
      refine ⟨(ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hb₁,
        (ball_subset_ball ((min_le_left _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))).trans hb₂,
        (ball_subset_ball ((min_le_left _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))).trans hb₃⟩
    | succ m ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      set r := min (2 ^ m * s) ρ
      have hle : min (2 ^ (m + 1) * s) ρ ≤ 2 * r := by
        rw [pow_succ]
        rcases le_total (2 ^ m * s) ρ with h | h
        · rw [show r = 2 ^ m * s from min_eq_left h]
          exact (min_le_left _ _).trans (le_of_eq (by ring))
        · rw [show r = ρ from min_eq_right h]
          exact (min_le_right _ _).trans (by linarith)
      have sub : ∀ ξ, ball ξ ρ ⊆ A → ball ξ (min (2 ^ (m + 1) * s) ρ) ⊆ ball ξ (2 * r) ∩ A :=
        fun ξ hA ↦ subset_inter (ball_subset_ball hle) ((ball_subset_ball (min_le_right _ _)).trans hA)
      exact ⟨(sub ξ₁ hA₁).trans (doubling hneg hconv hsum i₂ i₃),
        (sub ξ₂ hA₂).trans (doubling hneg hconv hsum₂ i₃ i₁),
        (sub ξ₃ hA₃).trans (doubling hneg hconv hsum₃ i₁ i₂)⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (ρ / s) (one_lt_two : (1 : ℝ) < 2)
  have hρ : min (2 ^ m * s) ρ = ρ := min_eq_right (by
    rw [div_lt_iff₀ hs] at hm
    exact hm.le)
  simpa only [hρ] using key m

/-- **Propagation along a path**: if `γ₁ t`, `γ₂ t` and `-(γ₁ t + γ₂ t)` lie in the open set `A`
for all `t`, and lie in `P` at `t = 0`, then they lie in `P` at `t = 1`. -/
theorem path_propagation (hP : IsOpen P) (hA : IsOpen A) (hneg : ∀ ξ ∈ P, -ξ ∈ P)
    (hconv : ∀ ξ ∈ A, ∀ η ∈ P, ξ - η ∈ P → ξ ∈ P) {γ₁ γ₂ : unitInterval → V}
    (hc₁ : Continuous γ₁) (hc₂ : Continuous γ₂) (hA₁ : ∀ t, γ₁ t ∈ A) (hA₂ : ∀ t, γ₂ t ∈ A)
    (hA₃ : ∀ t, -(γ₁ t + γ₂ t) ∈ A)
    (h₀ : γ₁ 0 ∈ P ∧ γ₂ 0 ∈ P ∧ -(γ₁ 0 + γ₂ 0) ∈ P) :
    γ₁ 1 ∈ P ∧ γ₂ 1 ∈ P ∧ -(γ₁ 1 + γ₂ 1) ∈ P := by
  set γ₃ : unitInterval → V := fun t ↦ -(γ₁ t + γ₂ t)
  have hc₃ : Continuous γ₃ := (hc₁.add hc₂).neg
  set S := {t | γ₁ t ∈ P ∧ γ₂ t ∈ P ∧ γ₃ t ∈ P}
  have hopen : IsOpen S :=
    (hP.preimage hc₁).inter ((hP.preimage hc₂).inter (hP.preimage hc₃))
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun t ht ↦ ?_
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hA _ (hA₁ t)
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 hA _ (hA₂ t)
    obtain ⟨ε₃, hε₃, hb₃⟩ := Metric.isOpen_iff.1 hA _ (hA₃ t)
    set δ := min ε₁ (min ε₂ ε₃)
    have hδ : 0 < δ := lt_min hε₁ (lt_min hε₂ hε₃)
    have hN : {t' | γ₁ t' ∈ ball (γ₁ t) (δ / 2) ∧ γ₂ t' ∈ ball (γ₂ t) (δ / 2) ∧
        γ₃ t' ∈ ball (γ₃ t) (δ / 2)} ∈ 𝓝 t :=
      inter_mem (hc₁.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by positivity)))
        (inter_mem (hc₂.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by positivity)))
          (hc₃.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by positivity))))
    obtain ⟨t', ⟨d₁, d₂, d₃⟩, p₁, p₂, p₃⟩ := mem_closure_iff_nhds.1 ht _ hN
    have hsub : ∀ {x y : V} {ε : ℝ}, x ∈ ball y (δ / 2) → δ ≤ ε → ball y ε ⊆ A →
        ball x (δ / 2) ⊆ A := fun hx hε hb ↦ (ball_subset_ball' (by
          rw [mem_ball] at hx
          linarith)).trans hb
    have hsum : γ₁ t' + γ₂ t' + γ₃ t' = 0 := by simp [γ₃]
    obtain ⟨q₁, q₂, q₃⟩ := balls_subset_of_mem hP hneg hconv hsum p₁ p₂ p₃
      (hsub d₁ (min_le_left _ _) hb₁)
      (hsub d₂ ((min_le_right _ _).trans (min_le_left _ _)) hb₂)
      (hsub d₃ ((min_le_right _ _).trans (min_le_right _ _)) hb₃)
    exact ⟨q₁ (mem_ball_comm.1 d₁), q₂ (mem_ball_comm.1 d₂), q₃ (mem_ball_comm.1 d₃)⟩
  have h := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h₀⟩).symm ▸ mem_univ (1 : unitInterval)
  exact h

end Generic

/-! ### The path of triples -/

open Complex in
/-- **The path of triples** of the proof of Lemma 17: if `r₁ ≤ 2 r₀` and `z₁`, `z₂`, `z₁ + z₂`
and `ζ` have lengths in `(r₀, r₁)`, a continuous path `(γ₁, γ₂)` with lengths of `γ₁`, `γ₂`,
`γ₁ + γ₂` in `(r₀, r₁)` joins `(z₁, z₂)` to a pair with first entry `ζ`. -/
theorem exists_triple_path {r₀ r₁ : ℝ} (h₀ : 0 < r₀) (h₀₁ : r₁ ≤ 2 * r₀) {z₁ z₂ ζ : ℂ}
    (hz₁ : ‖z₁‖ ∈ Ioo r₀ r₁) (hz₂ : ‖z₂‖ ∈ Ioo r₀ r₁) (hz₃ : ‖z₁ + z₂‖ ∈ Ioo r₀ r₁)
    (hζ : ‖ζ‖ ∈ Ioo r₀ r₁) :
    ∃ γ₁ γ₂ : unitInterval → ℂ, Continuous γ₁ ∧ Continuous γ₂ ∧ γ₁ 0 = z₁ ∧ γ₂ 0 = z₂ ∧
      γ₁ 1 = ζ ∧ ∀ t, ‖γ₁ t‖ ∈ Ioo r₀ r₁ ∧ ‖γ₂ t‖ ∈ Ioo r₀ r₁ ∧ ‖γ₁ t + γ₂ t‖ ∈ Ioo r₀ r₁ := by
  set r1 := ‖z₁‖ with hr1def
  set r2 := ‖z₂‖ with hr2def
  set r3 := ‖z₁ + z₂‖ with hr3def
  set ρ := ‖ζ‖ with hρdef
  have hr1 : 0 < r1 := h₀.trans hz₁.1
  have hρ : 0 < ρ := h₀.trans hζ.1
  have hz₁0 : z₁ ≠ 0 := norm_pos_iff.1 hr1
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 hρ
  set u₀ : ℂ := z₁ / (r1 : ℂ) with hu₀
  have hr1C : (r1 : ℂ) ≠ 0 := by exact_mod_cast hr1.ne'
  have hu₀n : ‖u₀‖ = 1 := by
    rw [hu₀, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr1, div_self hr1.ne']
  have hu₀0 : u₀ ≠ 0 := by rw [← norm_pos_iff, hu₀n]; exact one_pos
  set w : ℂ := z₂ / u₀ with hw
  have hz₂w : z₂ = w * u₀ := by rw [hw, div_mul_cancel₀ _ hu₀0]
  have hz₁u : z₁ = (r1 : ℂ) * u₀ := by rw [hu₀, mul_div_cancel₀ _ hr1C]
  -- the norm of `(a + b i) u` for a unit `u`
  have hnorm : ∀ (a b : ℝ) (v : ℂ), ‖v‖ = 1 → ‖((a : ℂ) + (b : ℂ) * I) * v‖ = √(a ^ 2 + b ^ 2) :=
    fun a b v hv ↦ by rw [norm_mul, hv, mul_one, Complex.norm_def, Complex.normSq_add_mul_I]
  have hwr2 : r2 ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [hr2def, hz₂w, ← Complex.re_add_im w, hnorm _ _ _ hu₀n, Real.sq_sqrt (by positivity)]
    simp
  have hwr3 : r3 ^ 2 = (r1 + w.re) ^ 2 + w.im ^ 2 := by
    have : z₁ + z₂ = (((r1 + w.re : ℝ) : ℂ) + (w.im : ℂ) * I) * u₀ := by
      rw [hz₁u, hz₂w]
      conv_lhs => rw [← Complex.re_add_im w]
      push_cast
      ring
    rw [hr3def, this, hnorm _ _ _ hu₀n, Real.sq_sqrt (by positivity)]
  set σ : ℝ := if 0 ≤ w.im then 1 else -1 with hσ
  have hσ2 : σ ^ 2 = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hσw : σ * |w.im| = w.im := by
    rw [hσ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  set θ : ℝ := Complex.arg (ζ / z₁)
  set R : ℝ → ℝ := fun t ↦ r1 + t * (ρ - r1) with hR
  set X : ℝ → ℝ := fun t ↦ (r3 ^ 2 - R t ^ 2 - r2 ^ 2) / (2 * R t) with hX
  set Y : ℝ → ℝ := fun t ↦ σ * √(r2 ^ 2 - X t ^ 2) with hY
  set u : ℝ → ℂ := fun t ↦ exp (((t * θ : ℝ) : ℂ) * I) * u₀ with hu
  have hun : ∀ t, ‖u t‖ = 1 := fun t ↦ by
    rw [hu, norm_mul, Complex.norm_exp_ofReal_mul_I, hu₀n, one_mul]
  have hRmem : ∀ t : unitInterval, R t ∈ Ioo r₀ r₁ := fun t ↦ by
    have ht0 := t.2.1
    have ht1 := t.2.2
    have e : R t = (1 - t) * r1 + t * ρ := by simp only [hR]; ring
    rw [e]
    constructor
    · set m := min (r1 - r₀) (ρ - r₀)
      have hm : 0 < m := lt_min (by linarith [hz₁.1]) (by linarith [hζ.1])
      have h1 : (1 - (t : ℝ)) * m ≤ (1 - t) * (r1 - r₀) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      have h2 : (t : ℝ) * m ≤ t * (ρ - r₀) := mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      nlinarith
    · set m := min (r₁ - r1) (r₁ - ρ)
      have hm : 0 < m := lt_min (by linarith [hz₁.2]) (by linarith [hζ.2])
      have h1 : (1 - (t : ℝ)) * m ≤ (1 - t) * (r₁ - r1) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      have h2 : (t : ℝ) * m ≤ t * (r₁ - ρ) := mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      nlinarith
  have hRpos : ∀ t : unitInterval, 0 < R t := fun t ↦ h₀.trans (hRmem t).1
  have hXsq : ∀ t : unitInterval, X t ^ 2 ≤ r2 ^ 2 := fun t ↦ by
    have hRt := hRmem t
    have h1 : 0 ≤ (R t + r2) ^ 2 - r3 ^ 2 := by
      nlinarith [hz₂.1, hz₃.2, hz₃.1, hRt.1]
    have h2 : 0 ≤ r3 ^ 2 - (R t - r2) ^ 2 := by
      nlinarith [hz₂.1, hz₂.2, hz₃.1, hRt.1, hRt.2]
    have hR2 : 0 < (2 * R t) ^ 2 := by have := hRpos t; positivity
    simp only [hX]
    rw [div_pow, div_le_iff₀ hR2]
    nlinarith [mul_nonneg h1 h2]
  have hγ₂n : ∀ t : unitInterval, ‖((X t : ℂ) + (Y t : ℂ) * I) * u t‖ = r2 := fun t ↦ by
    rw [hnorm _ _ _ (hun t)]
    simp only [hY]
    rw [mul_pow, hσ2, one_mul, Real.sq_sqrt (by linarith [hXsq t])]
    ring_nf
    exact Real.sqrt_sq (norm_nonneg _)
  have hγ₃n : ∀ t : unitInterval,
      ‖(R t : ℂ) * u t + ((X t : ℂ) + (Y t : ℂ) * I) * u t‖ = r3 := fun t ↦ by
    have e : (R t : ℂ) * u t + ((X t : ℂ) + (Y t : ℂ) * I) * u t =
        (((R t + X t : ℝ) : ℂ) + (Y t : ℂ) * I) * u t := by push_cast; ring
    rw [e, hnorm _ _ _ (hun t)]
    have hRX : 2 * R t * X t = r3 ^ 2 - R t ^ 2 - r2 ^ 2 := by
      simp only [hX]
      field_simp [(hRpos t).ne']
    simp only [hY]
    rw [mul_pow, hσ2, one_mul, Real.sq_sqrt (by linarith [hXsq t])]
    rw [show (R t + X t) ^ 2 + (r2 ^ 2 - X t ^ 2) = r3 ^ 2 by nlinarith [hRX]]
    exact Real.sqrt_sq (norm_nonneg _)
  have hcR : Continuous fun t : unitInterval ↦ R t := by simp only [hR]; fun_prop
  have hcX : Continuous fun t : unitInterval ↦ X t := by
    simp only [hX]
    exact ((continuous_const.sub (hcR.pow 2)).sub continuous_const).div
      (continuous_const.mul hcR) fun t ↦ by have := hRpos t; positivity
  have hcY : Continuous fun t : unitInterval ↦ Y t := by
    simp only [hY]
    exact continuous_const.mul (continuous_const.sub (hcX.pow 2)).sqrt
  have hcu : Continuous fun t : unitInterval ↦ u t := by simp only [hu]; fun_prop
  refine ⟨fun t ↦ (R t : ℂ) * u t, fun t ↦ ((X t : ℂ) + (Y t : ℂ) * I) * u t,
    (Complex.continuous_ofReal.comp hcR).mul hcu,
    ((Complex.continuous_ofReal.comp hcX).add
      ((Complex.continuous_ofReal.comp hcY).mul continuous_const)).mul hcu, ?_, ?_, ?_, ?_⟩
  · simp [hR, hu, hz₁u]
  · have hX0 : X 0 = w.re := by
      simp only [hX, hR, zero_mul, add_zero]
      field_simp
      nlinarith [hwr2, hwr3]
    have hY0 : Y 0 = w.im := by
      simp only [hY]
      rw [hX0, show r2 ^ 2 - w.re ^ 2 = w.im ^ 2 by rw [hwr2]; ring, Real.sqrt_sq_eq_abs, hσw]
    show ((X 0 : ℂ) + (Y 0 : ℂ) * I) * u 0 = z₂
    rw [hX0, hY0, Complex.re_add_im, hz₂w]
    simp [hu]
  · show (R 1 : ℂ) * u 1 = ζ
    have hexp : ((‖ζ / z₁‖ : ℝ) : ℂ) * exp ((θ : ℂ) * I) = ζ / z₁ :=
      Complex.norm_mul_exp_arg_mul_I _
    rw [norm_div, ← hρdef, ← hr1def] at hexp
    simp only [hR, hu, one_mul, add_sub_cancel]
    rw [hu₀]
    have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    push_cast at hexp
    calc (ρ : ℂ) * (exp ((θ : ℂ) * I) * (z₁ / r1)) =
        ((ρ : ℂ) / r1 * exp ((θ : ℂ) * I)) * z₁ := by field_simp
      _ = ζ := by rw [hexp, div_mul_cancel₀ _ hz₁0]
  · intro t
    exact ⟨by
        rw [norm_mul, hun, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hRpos t)]
        exact hRmem t,
      by rw [hγ₂n]; exact hz₂, by rw [hγ₃n]; exact hz₃⟩

/-! ### Positivity on the annulus -/

/-- **Lemma 17, item 2**, geometric part: let `r₁ ≤ 2 r₀` and let `G` be a continuous even
function on `ℝ²`, positive somewhere, such that:

* `G(ξ) > 0` implies `r₀ < |ξ| < r₁` and `G(η) > 0`, `G(ξ - η) > 0` for some `η`;
* `r₀ < |ξ| < r₁`, `G(η) > 0` and `G(ξ - η) > 0` imply `G(ξ) > 0`.

Then `G` is positive on the open annulus `r₀ < |ξ| < r₁`. -/
theorem pos_of_mem_annulus {r₀ r₁ : ℝ} (h₀ : 0 < r₀) (h₀₁ : r₁ ≤ 2 * r₀) {G : E2 → ℝ}
    (hG : Continuous G) (heven : ∀ ξ, G (-ξ) = G ξ) (hpos : ∃ ξ, 0 < G ξ)
    (hsplit : ∀ ξ, 0 < G ξ → (r₀ < ‖ξ‖ ∧ ‖ξ‖ < r₁) ∧ ∃ η, 0 < G η ∧ 0 < G (ξ - η))
    (hconv : ∀ ξ, r₀ < ‖ξ‖ → ‖ξ‖ < r₁ → ∀ η, 0 < G η → 0 < G (ξ - η) → 0 < G ξ) :
    ∀ ξ, r₀ < ‖ξ‖ → ‖ξ‖ < r₁ → 0 < G ξ := by
  set P := {ξ : E2 | 0 < G ξ}
  set A := {ξ : E2 | r₀ < ‖ξ‖ ∧ ‖ξ‖ < r₁}
  have hP : IsOpen P := isOpen_lt continuous_const hG
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hneg : ∀ ξ ∈ P, -ξ ∈ P := fun ξ h ↦ by
    simp only [P, mem_ofPred_eq, heven]
    exact h
  have hconv' : ∀ ξ ∈ A, ∀ η ∈ P, ξ - η ∈ P → ξ ∈ P := fun ξ hξ η h₁ h₂ ↦
    hconv ξ hξ.1 hξ.2 η h₁ h₂
  obtain ⟨ξ, hξ⟩ := hpos
  obtain ⟨-, η, hη₁, hη₂⟩ := hsplit ξ hξ
  intro ζ hζ₁ hζ₂
  set e : E2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hmem : ∀ x : E2, x ∈ P → ‖e x‖ ∈ Ioo r₀ r₁ := fun x hx ↦ by
    rw [LinearIsometryEquiv.norm_map]
    exact (hsplit x hx).1
  have hξ' : -ξ ∈ P := hneg ξ hξ
  obtain ⟨γ₁, γ₂, hc₁, hc₂, h0₁, h0₂, h1, hγ⟩ := exists_triple_path (z₁ := e η) (z₂ := e (ξ - η)) (ζ := e ζ) h₀ h₀₁ (hmem η hη₁)
    (hmem (ξ - η) hη₂) (by rw [← e.map_add, add_sub_cancel]; exact hmem ξ hξ)
    (by rw [LinearIsometryEquiv.norm_map]; exact ⟨hζ₁, hζ₂⟩)
  have hA' : ∀ z : ℂ, ‖z‖ ∈ Ioo r₀ r₁ → e.symm z ∈ A := fun z hz ↦ by
    simp only [A, mem_ofPred_eq, LinearIsometryEquiv.norm_map]
    exact hz
  have h := path_propagation hP hA hneg hconv' (γ₁ := fun t ↦ e.symm (γ₁ t))
    (γ₂ := fun t ↦ e.symm (γ₂ t)) (e.symm.continuous.comp hc₁) (e.symm.continuous.comp hc₂)
    (fun t ↦ hA' _ (hγ t).1) (fun t ↦ hA' _ (hγ t).2.1)
    (fun t ↦ by
      rw [← e.symm.map_add, ← map_neg e.symm]
      exact hA' _ (by rw [norm_neg]; exact (hγ t).2.2))
    (by
      simp only [h0₁, h0₂, LinearIsometryEquiv.symm_apply_apply]
      refine ⟨hη₁, hη₂, ?_⟩
      rw [add_sub_cancel]
      exact hξ')
  have := h.1
  rw [h1, LinearIsometryEquiv.symm_apply_apply] at this
  exact this

end HearSurface
