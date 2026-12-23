module

public import Solution.HearSurface.Perimeters.Triangles

/-!
# Small admissible triangles

Small triangles close in shape to a fixed scalene Euclidean triangle are admissible
(`exists_small_admissible`). The proof compares the interior angle at a vertex `a` with the angle
between two vectors of the tangent plane at `a` whose norms are the two sides at `a` and whose
difference has a norm close to the third side (`cosAngle`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set Function Module
open scoped Manifold ContDiff ENNReal NNReal EuclideanGeometry

/-! ### The angle as a function of three lengths -/

/-- The angle between two vectors of norms `D₁` and `D₂` whose difference has norm `K`. -/
def cosAngle (D₁ D₂ K : ℝ) : ℝ :=
  Real.arccos ((D₁ ^ 2 + D₂ ^ 2 - K ^ 2) / (2 * D₁ * D₂))

theorem angle_eq_cosAngle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (B C : V) :
    InnerProductGeometry.angle B C = cosAngle ‖B‖ ‖C‖ ‖B - C‖ := by
  rw [InnerProductGeometry.angle, cosAngle, norm_sub_sq_real]
  congr 1
  rw [show ‖B‖ ^ 2 + ‖C‖ ^ 2 - (‖B‖ ^ 2 - 2 * inner ℝ B C + ‖C‖ ^ 2) = 2 * inner ℝ B C by ring,
    mul_assoc, mul_div_mul_left _ _ (two_ne_zero)]

theorem cosAngle_div {s : ℝ} (hs : s ≠ 0) (D₁ D₂ K : ℝ) :
    cosAngle (D₁ / s) (D₂ / s) (K / s) = cosAngle D₁ D₂ K := by
  unfold cosAngle
  congr 1
  rcases eq_or_ne D₁ 0 with h1 | h1
  · simp [h1]
  rcases eq_or_ne D₂ 0 with h2 | h2
  · simp [h2]
  field_simp

theorem continuousAt_cosAngle {D₁ D₂ K : ℝ} (h₁ : D₁ ≠ 0) (h₂ : D₂ ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ cosAngle p.1 p.2.1 p.2.2) (D₁, D₂, K) := by
  unfold cosAngle
  refine Real.continuous_arccos.continuousAt.comp (ContinuousAt.div ?_ ?_ ?_)
  · fun_prop
  · fun_prop
  · simp [h₁, h₂]

/-- The angle of a Euclidean triangle at a vertex, in terms of its sides. -/
theorem euclideanAngle_eq_cosAngle {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (a b c : P) : ∠ b a c = cosAngle (dist a b) (dist a c) (dist b c) := by
  rw [EuclideanGeometry.angle, angle_eq_cosAngle, vsub_sub_vsub_cancel_right, dist_comm a b,
    dist_comm a c, dist_eq_norm_vsub, dist_eq_norm_vsub, dist_eq_norm_vsub]

/-- The model of a scalene Euclidean triangle with angle triple in `Ω`: the two sides at one vertex
have lengths `1` and `q > 1`, and the third side has length `ℓ`. The angle triple of the model, in
the order of the vertices with the sides `1`, `q` at the first vertex, lies in an open set `Ω'`
whose triples lie in `Ω` up to the exchange of the last two angles. -/
theorem exists_model {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsAngleDomain Ω) :
    ∃ q > 1, ∃ ℓ > 0, cosAngle 1 q ℓ ∈ Ioo 0 Real.pi ∧ ∃ Ω' : Set (ℝ × ℝ × ℝ), IsOpen Ω' ∧
      (cosAngle 1 q ℓ, cosAngle ℓ 1 q, cosAngle q ℓ 1) ∈ Ω' ∧
      ∀ t ∈ Ω', t ∈ Ω ∨ (t.1, t.2.2, t.2.1) ∈ Ω := by
  obtain ⟨α, hαΩ, a, b, c, h₁, h₂, h₃, rfl⟩ := hΩ.exists_scalene
  have hα := hΩ.subset hαΩ
  simp only [mem_prod, mem_Ioo] at hα
  obtain ⟨⟨hA0, hAπ⟩, ⟨hB0, hBπ⟩, ⟨hC0, hCπ⟩⟩ := hα
  -- The vertices are distinct.
  have hab : a ≠ b := by
    rintro rfl
    have hac : a ≠ c := fun h ↦ h₂ (by simp [h])
    rw [EuclideanGeometry.angle_self_of_ne hac] at hC0
    exact lt_irrefl _ hC0
  have hbc : b ≠ c := by
    rintro rfl
    rw [EuclideanGeometry.angle_self_of_ne hab.symm] at hA0
    exact lt_irrefl _ hA0
  have hca : c ≠ a := by
    rintro rfl
    rw [EuclideanGeometry.angle_self_of_ne hab] at hB0
    exact lt_irrefl _ hB0
  have pab : 0 < dist a b := dist_pos.2 hab
  have pac : 0 < dist a c := dist_pos.2 hca.symm
  have pbc : 0 < dist b c := dist_pos.2 hbc
  -- The scaled angles of a triangle.
  have key : ∀ a' b' c' : EuclideanSpace ℝ (Fin 2), 0 < dist a' b' →
      ∠ b' a' c' = cosAngle 1 (dist a' c' / dist a' b') (dist b' c' / dist a' b') ∧
      ∠ c' b' a' = cosAngle (dist b' c' / dist a' b') 1 (dist a' c' / dist a' b') ∧
      ∠ a' c' b' = cosAngle (dist a' c' / dist a' b') (dist b' c' / dist a' b') 1 := by
    intro a' b' c' h
    have hne := h.ne'
    refine ⟨?_, ?_, ?_⟩
    · rw [euclideanAngle_eq_cosAngle, ← cosAngle_div hne, div_self hne]
    · rw [euclideanAngle_eq_cosAngle, ← cosAngle_div hne, dist_comm b' a', div_self hne,
        dist_comm c' a']
    · rw [euclideanAngle_eq_cosAngle, ← cosAngle_div hne, div_self hne, dist_comm c' a',
        dist_comm c' b']
  rcases lt_or_gt_of_ne h₃ with hlt | hlt
  · -- `dist a c < dist a b`: the sides `1`, `q` are `a c`, `a b`.
    rw [dist_comm c a] at hlt
    obtain ⟨k₁, k₂, k₃⟩ := key a c b pac
    refine ⟨dist a b / dist a c, (one_lt_div pac).2 hlt, dist c b / dist a c,
      div_pos (dist_pos.2 hbc.symm) pac, ?_, {t | (t.1, t.2.2, t.2.1) ∈ Ω},
      hΩ.isOpen.preimage (by fun_prop), ?_, fun t ht ↦ Or.inr ht⟩
    · rw [← k₁, EuclideanGeometry.angle_comm]
      exact ⟨hA0, hAπ⟩
    · rw [← k₁, ← k₂, ← k₃]
      simp only [mem_ofPred_eq]
      rwa [EuclideanGeometry.angle_comm c a b, EuclideanGeometry.angle_comm a b c,
        EuclideanGeometry.angle_comm b c a]
  · -- `dist a b < dist a c`: the sides `1`, `q` are `a b`, `a c`.
    rw [dist_comm c a] at hlt
    obtain ⟨k₁, k₂, k₃⟩ := key a b c pab
    refine ⟨dist a c / dist a b, (one_lt_div pab).2 hlt, dist b c / dist a b,
      div_pos pbc pab, ?_, Ω, hΩ.isOpen, ?_, fun t ht ↦ Or.inl ht⟩
    · rw [← k₁]
      exact ⟨hA0, hAπ⟩
    · rwa [← k₁, ← k₂, ← k₃]


section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

variable (g : Metric X)

theorem abs_gdist_sub_le (a a' b b' : X) :
    |gdist g a b - gdist g a' b'| ≤ gdist g a a' + gdist g b b' := by
  rw [abs_le]
  have h1 := gdist_triangle g a a' b
  have h2 := gdist_triangle g a' b' b
  have h3 := gdist_triangle g a' a b'
  have h4 := gdist_triangle g a b b'
  rw [gdist_comm g b' b] at h2
  rw [gdist_comm g a' a] at h3
  constructor <;> linarith

/-- Two unit vectors `u, v` at the angle with cosine `(1 + q² - ℓ²) / (2 q)` satisfy
`‖u - q v‖ = ℓ`. -/
theorem norm_sub_smul_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {q ℓ : ℝ}
    (hq : 0 < q) (hℓ : 0 ≤ ℓ) {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : Real.cos (InnerProductGeometry.angle u v) = (1 + q ^ 2 - ℓ ^ 2) / (2 * q)) :
    ‖u - q • v‖ = ℓ := by
  have hin : inner ℝ u v = (1 + q ^ 2 - ℓ ^ 2) / (2 * q) := by
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, h, hu, hv, mul_one, mul_one]
  have hsq : ‖u - q • v‖ ^ 2 = ℓ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hin, hu, hv, Real.norm_eq_abs,
      abs_of_pos hq]
    field_simp
    ring
  exact (pow_left_inj₀ (norm_nonneg _) hℓ two_ne_zero).1 hsq

theorem abs_div_sub_lt {a b s e : ℝ} (hs : 0 < s) (h : |a - b * s| < e * s) : |a / s - b| < e := by
  rw [show a / s - b = (a - b * s) / s by field_simp, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  exact h

/-- At a vertex `a` of a small triangle `a, b, c'`, the interior angle is `cosAngle` of the
scaled sides at `a` and of a number `K / s` close to the scaled third side. -/
theorem angleAt_eq_cosAngle {R c r : ℝ} (hR : ∀ x, ENNReal.ofReal R ≤ injRadiusAt g x)
    (hc : 1 ≤ c) (hr : ∀ x : X, ∀ B C : TangentSpace (𝓡 2) (pt g x), ‖B‖ < r → ‖C‖ < r →
      ‖B - C‖ ≤ c * gdist g (expX g x B) (expX g x C) ∧
        gdist g (expX g x B) (expX g x C) ≤ c * ‖B - C‖)
    {a b c' : X} (hab : gdist g a b < min R r) (hac : gdist g a c' < min R r) {s : ℝ}
    (hs : 0 < s) :
    ∃ K, angleAt g a b c' = cosAngle (gdist g a b / s) (gdist g a c' / s) (K / s) ∧
      |K / s - gdist g b c' / s| ≤ (c - 1) * c * (gdist g b c' / s) := by
  have hR0 : 0 < R := (gdist_nonneg g a b).trans_lt (hab.trans_le (min_le_left _ _))
  have hlt : ∀ {t}, 0 ≤ t → t < min R r → ENNReal.ofReal t < injRadiusAt g a := fun ht h ↦
    ((ENNReal.ofReal_lt_ofReal_iff hR0).2 (h.trans_le (min_le_left _ _))).trans_le (hR a)
  obtain ⟨hb, hnb⟩ := expX_logMap g (hlt (gdist_nonneg g a b) hab)
  obtain ⟨hc', hnc⟩ := expX_logMap g (hlt (gdist_nonneg g a c') hac)
  refine ⟨‖logMap g a b - logMap g a c'‖, ?_, ?_⟩
  · rw [angleAt, angle_eq_cosAngle, hnb, hnc, cosAngle_div hs.ne']
  · obtain ⟨h1, h2⟩ := hr a (logMap g a b) (logMap g a c')
      (by rw [hnb]; exact hab.trans_le (min_le_right _ _))
      (by rw [hnc]; exact hac.trans_le (min_le_right _ _))
    rw [hb, hc'] at h1 h2
    set K := ‖logMap g a b - logMap g a c'‖
    set d := gdist g b c'
    have hd : 0 ≤ d := gdist_nonneg g _ _
    have hK : 0 ≤ K := norm_nonneg _
    rw [← sub_div, abs_div, abs_of_pos hs, mul_div_assoc', div_le_div_iff_of_pos_right hs,
      abs_le]
    have hc0 : 0 ≤ c - 1 := sub_nonneg.2 hc
    have e1 : (c - 1) * d ≤ (c - 1) * c * d := by
      have := mul_le_mul_of_nonneg_left hc (mul_nonneg hc0 hd)
      linarith
    constructor
    · -- `d - K ≤ (c - 1) d`
      rcases le_or_gt K d with hKd | hKd
      · have : c * (d - K) ≤ (c - 1) * d := by nlinarith
        have : d - K ≤ c * (d - K) := by nlinarith
        linarith
      · nlinarith
    · nlinarith

/-- **Small admissible triangles.** There are a ratio `q > 1`, an angle `θ ∈ (0, π)` and numbers
`ρ₀, ε > 0` with the following property. For every point `x`, every `s ∈ (0, ρ₀)` and all unit
vectors `u, v ∈ T_x X` at the angle `θ`, every triangle `x', z, w` with
`d(x, x') < ε s`, `d(exp_x(s u), z) < ε s` and `d(exp_x(q s v), w) < ε s` is admissible.

The ratio `q` and the angle `θ` come from a scalene Euclidean triangle whose angle triple lies in
`Ω`: two of its sides at one vertex have the ratio `q`, and `θ` is the angle between them. In
normal coordinates at `x`, rescaled by `1/s`, the metric converges smoothly to the Euclidean metric
as `s → 0`, uniformly in `x` by compactness. The rescaled triangle `x', z, w` is then close to the
Euclidean triangle with the sides `1`, `q` at the angle `θ`, so its angles are close to the angles
of the scalene triangle and lie in the open set `Ω`. Its vertices lie in a small ball about `x`,
which is a convex normal neighborhood, and its perimeter is at most about `2 (1 + q) s < T_*`. -/
theorem exists_small_admissible {T : ℝ} (hT : 0 < T) {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsAngleDomain Ω) :
    ∃ q > 1, ∃ θ ∈ Ioo 0 Real.pi, ∃ ρ₀ > 0, ∃ ε > 0, ∀ x : X, ∀ s ∈ Ioo 0 ρ₀,
      ∀ u v : TangentSpace (𝓡 2) (pt g x), ‖u‖ = 1 → ‖v‖ = 1 →
        InnerProductGeometry.angle u v = θ →
      ∀ x' z w : X, gdist g x x' < ε * s → gdist g (expX g x (s • u)) z < ε * s →
        gdist g (expX g x ((q * s) • v)) w < ε * s → IsAdmissible g T Ω x' z w := by
  obtain ⟨q, hq, ℓ, hℓ, hθ, Ω', hΩ'o, hmem, hΩ'⟩ := exists_model hΩ
  have hq0 : 0 < q := by linarith
  -- The cosine of the model angle at the first vertex.
  have hcosθ : Real.cos (cosAngle 1 q ℓ) = (1 + q ^ 2 - ℓ ^ 2) / (2 * q) := by
    have hy : (1 ^ 2 + q ^ 2 - ℓ ^ 2) / (2 * 1 * q) = (1 + q ^ 2 - ℓ ^ 2) / (2 * q) := by ring
    unfold cosAngle at hθ ⊢
    rw [hy] at hθ ⊢
    refine Real.cos_arccos ?_ ?_
    · by_contra h
      rw [Real.arccos_of_le_neg_one (not_le.1 h).le] at hθ
      exact lt_irrefl _ hθ.2
    · by_contra h
      rw [Real.arccos_of_one_le (not_le.1 h).le] at hθ
      exact lt_irrefl _ hθ.1
  -- The tolerance `η` of the angles and the tolerance `δ` of the scaled lengths.
  obtain ⟨η, hη, hηΩ⟩ := Metric.isOpen_iff.1 hΩ'o _ hmem
  obtain ⟨δ₀, hδ₀, hc₀⟩ := Metric.continuousAt_iff.1
    (continuousAt_cosAngle (K := ℓ) one_ne_zero hq0.ne') η hη
  obtain ⟨δ₁, hδ₁, hc₁⟩ := Metric.continuousAt_iff.1
    (continuousAt_cosAngle (K := q) hℓ.ne' one_ne_zero) η hη
  obtain ⟨δ₂, hδ₂, hc₂⟩ := Metric.continuousAt_iff.1
    (continuousAt_cosAngle (K := 1) hq0.ne' hℓ.ne') η hη
  set δ := min (min δ₀ δ₁) (min δ₂ (min 1 ℓ / 2)) with hδ_def
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ (by positivity))
  have hδδ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδδ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδδ₂ : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two))
  have hδℓ : δ ≤ ℓ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two))
  set ε := δ / 8 with hε_def
  have hε : 0 < ε := by positivity
  set κ := δ / (8 * (q + ℓ + 3)) with hκ_def
  have hκ : 0 < κ := by positivity
  have hκ' : κ * (q + ℓ + 3) = δ / 8 := by
    rw [hκ_def]
    field_simp
  have hκ1 : κ ≤ 1 := by nlinarith
  set c := 1 + κ with hc_def
  have hc1 : 1 < c := by linarith
  obtain ⟨r, hr, hU1⟩ := exists_dist_expX_bounds g hc1
  obtain ⟨R, hR, hRinj⟩ := exists_injRadius_lower g
  obtain ⟨rv, hrv, hconv⟩ := exists_isConvexNormal_ball g
  set m := min (min r R) (min rv (T / (2 * q + 6))) with hm_def
  have hm : 0 < m := lt_min (lt_min hr hR) (lt_min hrv (by positivity))
  refine ⟨q, hq, cosAngle 1 q ℓ, hθ, m / (q + 3), by positivity, ε, hε, ?_⟩
  intro x s hs u v hu hv huv x' z w hx' hz hw
  obtain ⟨hs0, hsm⟩ := hs
  have hbig : (q + 3) * s < m := by
    rw [lt_div_iff₀ (by positivity)] at hsm
    linarith
  have hmr : m ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hmR : m ≤ R := (min_le_left _ _).trans (min_le_right _ _)
  have hmrv : m ≤ rv := (min_le_right _ _).trans (min_le_left _ _)
  have hmT : m ≤ T / (2 * q + 6) := (min_le_right _ _).trans (min_le_right _ _)
  have hlt_inj : ∀ y {t : ℝ}, 0 ≤ t → t < R → ENNReal.ofReal t < injRadiusAt g y :=
    fun y t ht htR ↦ ((ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt htR)).2 htR).trans_le (hRinj y)
  set z₀ := expX g x (s • u) with hz₀
  set w₀ := expX g x ((q * s) • v) with hw₀
  have hnu : ‖s • u‖ = s := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
  have hnv : ‖(q * s) • v‖ = q * s := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hqs : s < q * s := lt_mul_of_one_lt_left hs0 hq
  have hsR : s < R := by linarith
  have hqsR : q * s < R := by linarith
  have hsr : s < r := by linarith
  have hqsr : q * s < r := by linarith
  have dz₀ : gdist g x z₀ = s := by
    rw [hz₀, gdist_expX g (by rw [hnu]; exact hlt_inj x hs0.le hsR), hnu]
  have dw₀ : gdist g x w₀ = q * s := by
    rw [hw₀, gdist_expX g (by rw [hnv]; exact hlt_inj x (by positivity) hqsR), hnv]
  have hch : ‖s • u - (q * s) • v‖ = s * ℓ := by
    rw [show s • u - (q * s) • v = s • (u - q • v) by rw [smul_sub, smul_smul, mul_comm],
      norm_smul, norm_sub_smul_eq hq0 hℓ.le hu hv (by rw [huv, hcosθ]), Real.norm_eq_abs,
      abs_of_pos hs0]
  obtain ⟨hlo, hhi⟩ := hU1 x (s • u) ((q * s) • v) (by rw [hnu]; exact hsr)
    (by rw [hnv]; exact hqsr)
  rw [hch] at hlo hhi
  -- The sides of the triangle `x', z, w`.
  set d₁ := gdist g x' z with hd₁
  set d₂ := gdist g x' w with hd₂
  set d₃ := gdist g z w with hd₃
  have e₁ : |d₁ - 1 * s| < 2 * ε * s := by
    have := abs_gdist_sub_le g x' x z z₀
    rw [gdist_comm g x' x, gdist_comm g z z₀, dz₀] at this
    rw [one_mul]
    linarith
  have e₂ : |d₂ - q * s| < 2 * ε * s := by
    have := abs_gdist_sub_le g x' x w w₀
    rw [gdist_comm g x' x, gdist_comm g w w₀, dw₀] at this
    linarith
  have e₀ : |gdist g z₀ w₀ - s * ℓ| ≤ κ * (s * ℓ) := by
    rw [abs_le]
    rw [hc_def] at hlo hhi
    have hsℓ : 0 ≤ s * ℓ := by positivity
    constructor
    · have h1 : (1 + κ) * ((1 - κ) * (s * ℓ)) ≤ (1 + κ) * gdist g z₀ w₀ := by
        have : 0 ≤ κ * κ * (s * ℓ) := by positivity
        linarith
      have h2 := le_of_mul_le_mul_left h1 (by linarith)
      linarith
    · linarith
  have e₃ : |d₃ - ℓ * s| < (2 * ε + κ * ℓ) * s := by
    have := abs_gdist_sub_le g z z₀ w w₀
    rw [gdist_comm g z z₀, gdist_comm g w w₀] at this
    have h := abs_sub_le d₃ (gdist g z₀ w₀) (ℓ * s)
    rw [mul_comm ℓ s] at h ⊢
    linarith
  have hε16 : ε ≤ 1 / 16 := by rw [hε_def]; linarith
  have hεs : ε * s ≤ s / 16 := by nlinarith only [hε16, hs0]
  have hεℓ : 2 * ε ≤ ℓ / 8 := by rw [hε_def]; linarith
  have hκℓ : κ * ℓ ≤ ℓ / 16 := by nlinarith only [hκ', hκ, hq0, hδℓ]
  have hεκs : (2 * ε + κ * ℓ) * s ≤ (3 * ℓ / 16) * s :=
    mul_le_mul_of_nonneg_right (by linarith) hs0.le
  have hd₁0 : 0 < d₁ := by have := (abs_lt.1 e₁).1; linarith
  have hd₂0 : 0 < d₂ := by have := (abs_lt.1 e₂).1; linarith
  have hd₃0 : 0 < d₃ := by
    have := (abs_lt.1 e₃).1
    have : 0 < ℓ * s := by positivity
    linarith
  have hd₁s : d₁ < 2 * s := by have := (abs_lt.1 e₁).2; linarith
  have hd₂s : d₂ < (q + 1) * s := by have := (abs_lt.1 e₂).2; linarith
  have hd₃s : d₃ < (q + 3) * s := by
    have := gdist_triangle g z x' w
    rw [gdist_comm g z x'] at this
    linarith
  have hRr : ∀ {t}, t < (q + 3) * s → t < min R r := fun ht ↦
    lt_min (ht.trans (hbig.trans_le hmR)) (ht.trans (hbig.trans_le hmr))
  have h1 : d₁ < (q + 3) * s := by linarith
  have h2 : d₂ < (q + 3) * s := by linarith
  -- The angles at the three vertices.
  obtain ⟨K₀, hA₀, hK₀⟩ := angleAt_eq_cosAngle g hRinj hc1.le hU1 (hRr h1) (hRr h2) hs0
  obtain ⟨K₁, hA₁, hK₁⟩ := angleAt_eq_cosAngle g hRinj hc1.le hU1 (a := z) (b := w) (c' := x')
    (hRr hd₃s) (by rw [gdist_comm]; exact hRr h1) hs0
  obtain ⟨K₂, hA₂, hK₂⟩ := angleAt_eq_cosAngle g hRinj hc1.le hU1 (a := w) (b := x') (c' := z)
    (by rw [gdist_comm]; exact hRr h2) (by rw [gdist_comm]; exact hRr hd₃s) hs0
  rw [gdist_comm g z x'] at hA₁
  rw [gdist_comm g w x', gdist_comm g w z] at hA₂
  rw [gdist_comm g w x'] at hK₁
  -- The scaled sides are close to the model.
  have f₁ : |d₁ / s - 1| < δ / 4 := by
    have := abs_div_sub_lt hs0 e₁
    linarith
  have f₂ : |d₂ / s - q| < δ / 4 := by
    have := abs_div_sub_lt hs0 e₂
    linarith
  have f₃ : |d₃ / s - ℓ| < δ / 4 + κ * ℓ := by
    have := abs_div_sub_lt hs0 e₃
    linarith
  have g₁ : d₁ / s < 2 := by rw [div_lt_iff₀ hs0]; linarith
  have g₂ : d₂ / s < q + 1 := by rw [div_lt_iff₀ hs0]; linarith
  have g₃ : d₃ / s < q + 3 := by rw [div_lt_iff₀ hs0]; linarith
  have hκc : κ * c ≤ 2 * κ := by rw [hc_def]; nlinarith only [hκ, hκ1]
  have hκℓ0 : 0 ≤ κ * ℓ := by positivity
  have hκq0 : 0 ≤ κ * q := by positivity
  have k₀ : |K₀ / s - ℓ| < δ := by
    have h := abs_sub_le (K₀ / s) (d₃ / s) ℓ
    have : (c - 1) * c * (d₃ / s) ≤ 2 * κ * (q + 3) := by
      rw [show c - 1 = κ by rw [hc_def]; ring]
      have := div_nonneg hd₃0.le hs0.le
      nlinarith only [hκc, g₃, this, hκ]
    linarith
  have k₁ : |K₁ / s - q| < δ := by
    have h := abs_sub_le (K₁ / s) (d₂ / s) q
    have : (c - 1) * c * (d₂ / s) ≤ 2 * κ * (q + 1) := by
      rw [show c - 1 = κ by rw [hc_def]; ring]
      have := div_nonneg hd₂0.le hs0.le
      nlinarith only [hκc, g₂, this, hκ]
    linarith
  have k₂ : |K₂ / s - 1| < δ := by
    have h := abs_sub_le (K₂ / s) (d₁ / s) 1
    have : (c - 1) * c * (d₁ / s) ≤ 2 * κ * 2 := by
      rw [show c - 1 = κ by rw [hc_def]; ring]
      have := div_nonneg hd₁0.le hs0.le
      nlinarith only [hκc, g₁, this, hκ]
    linarith
  have hdist3 : ∀ {a b c' a₀ b₀ c₀ : ℝ}, |a - a₀| < δ → |b - b₀| < δ → |c' - c₀| < δ →
      dist (a, b, c') (a₀, b₀, c₀) < δ := by
    intro a b c' a₀ b₀ c₀ ha hb hc
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt ha (max_lt hb hc)
  have a₀ := hc₀ (x := (d₁ / s, d₂ / s, K₀ / s))
    ((hdist3 (by linarith) (by linarith) k₀).trans_le hδδ₀)
  have a₁ := hc₁ (x := (d₃ / s, d₁ / s, K₁ / s))
    ((hdist3 (by linarith) (by linarith) k₁).trans_le hδδ₁)
  have a₂ := hc₂ (x := (d₂ / s, d₃ / s, K₂ / s))
    ((hdist3 (by linarith) (by linarith) k₂).trans_le hδδ₂)
  simp only [hd₁, hd₂, hd₃] at a₀ a₁ a₂
  rw [← hA₀] at a₀
  rw [← hA₁] at a₁
  rw [← hA₂] at a₂
  have ht : (angleAt g x' z w, angleAt g z w x', angleAt g w x' z) ∈ Ω' := by
    refine hηΩ ?_
    simp only [Metric.mem_ball, Prod.dist_eq]
    exact max_lt a₀ (max_lt a₁ a₂)
  -- The triangle is admissible.
  have hxz : gdist g x z < (q + 1) * s := by
    have := gdist_triangle g x z₀ z
    linarith
  have hxw : gdist g x w < (q + 1) * s := by
    have := gdist_triangle g x w₀ w
    linarith
  refine ⟨(gdist_pos g).1 hd₁0, (gdist_pos g).1 hd₃0, ?_, ?_, ?_, ?_⟩
  · exact (gdist_pos g).1 (by rw [gdist_comm]; exact hd₂0)
  · refine ⟨_, hconv x ((q + 1) * s) ⟨by positivity, by linarith⟩, ?_, hxz, hxw⟩
    show gdist g x x' < (q + 1) * s
    linarith
  · have hT' : (2 * q + 6) * ((q + 3) * s) < T := by
      have := hbig.trans_le hmT
      rwa [lt_div_iff₀ (by positivity), mul_comm] at this
    have : (2 * q + 6) * s ≤ (2 * q + 6) * ((q + 3) * s) := by
      have : 0 ≤ (2 * q + 6) * ((q + 2) * s) := by positivity
      linarith
    simp only [perimeter]
    rw [gdist_comm g w x']
    linarith
  · rcases hΩ' _ ht with h | h
    · exact ⟨1, h⟩
    · refine ⟨Equiv.swap 1 2, ?_⟩
      have e0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      have e1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := Equiv.swap_apply_left _ _
      have e2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := Equiv.swap_apply_right _ _
      rw [e0, e1, e2]
      change angleTriple g x' w z ∈ Ω
      have : angleTriple g x' w z = (angleAt g x' z w, angleAt g w x' z, angleAt g z w x') := by
        simp only [angleTriple, angleAt]
        rw [InnerProductGeometry.angle_comm (logMap g x' w),
          InnerProductGeometry.angle_comm (logMap g w z),
          InnerProductGeometry.angle_comm (logMap g z x')]
      rw [this]
      exact h

end

end HearSurface
