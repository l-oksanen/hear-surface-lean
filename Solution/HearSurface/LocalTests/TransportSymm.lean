module

public import Solution.HearSurface.LocalTests.Taylor

/-!
# The transport coefficients are symmetric up to high order at the diagonal

The heat kernel is symmetric. The expansion of Lemma 23 at the scales `h² = c d(x, y)²`,
`c = 1, …, J + 1`, therefore bounds `U_j(x, y) - U_j(y, x)` by a power of the distance
(`exists_transportX_sub_swap_le`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty ENNReal NNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The kernel of a function of the Laplacian is symmetric. -/
theorem kerP_comm (g : Metric X) (h : ℝ) (f : ℝ → ℂ) (x y : X) :
    kerP g h f x y = kerP g h f y x := by
  simp only [kerP, kernel]
  exact tsum_congr fun i ↦ by ring

/-- With `σ = 0` the bounds (16) do not depend on the scales. -/
theorem HasBounds16.change_scale {n : ℕ∞} {ι κ : Type*} {β : ι → Metric X} {h : ι → ℝ}
    (hb : HasBounds16 0 n β h) (e : κ → ι) {h' : κ → ℝ} (hh' : ∀ k, 0 < h' k ∧ h' k ≤ 1) :
    HasBounds16 0 n (β ∘ e) h' := by
  obtain ⟨-, A, c, hc, hell, hC⟩ := hb
  refine ⟨hh', A, c, hc, fun k ↦ hell (e k), fun j hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := hC j hj
  refine ⟨C, fun k p z hz a b ↦ ?_⟩
  have := hC (e k) p z hz a b
  simpa only [zero_mul, neg_zero, Real.rpow_zero, Function.comp_apply] using this

/-- **The transport coefficients are symmetric up to order four and two at the diagonal**,
uniformly in the family. -/
theorem exists_transportX_sub_swap_le :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 0 n β h →
      ∃ r₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x y : X, gdist (β i) x y < r₀ →
        |transportX (β i) 0 x y - transportX (β i) 0 y x| ≤ C * gdist (β i) x y ^ 4 ∧
        |transportX (β i) 1 x y - transportX (β i) 1 y x| ≤ C * gdist (β i) x y ^ 2 := by
  obtain ⟨J₀, hJ₀⟩ := lemma23_remainder_heat_sup (X := X) (Or.inl rfl) 1 1 one_pos 2
  set J := max J₀ 1
  obtain ⟨b, n, hn⟩ := hJ₀ J (le_max_left _ _)
  obtain ⟨Cn, hCn0, hCn⟩ := exists_coeff_le_of_nodes J
  refine ⟨n, fun {ι} β h hb ↦ ?_⟩
  obtain ⟨r₀, hr₀, hrem⟩ := hn (fun p : ι × Ioc (0 : ℝ) 1 ↦ β p.1) (fun p ↦ (p.2 : ℝ))
    (hb.change_scale Prod.fst fun p ↦ p.2.2)
  obtain ⟨ψ, hψ⟩ := exists_isCutoff hr₀
  obtain ⟨C, hC⟩ := hrem ψ hψ
  obtain ⟨r₁, hr₁, hψ1⟩ := Metric.eventually_nhds_iff.1 hψ.2.1
  set c' : ℝ := J + 1
  have hc' : 1 ≤ c' := by simp [c']
  set D : ℝ := 2 * |C| * 2 ^ b * (4 * Real.pi * c' ^ 2) * Real.exp 1
  have hD : 0 ≤ D := by positivity
  refine ⟨min r₁ c'⁻¹, lt_min hr₁ (by positivity), Cn * D, by positivity, fun i x y hxy ↦ ?_⟩
  set d := gdist (β i) x y with hd
  have hd0 : 0 ≤ d := gdist_nonneg _ _ _
  rcases hd0.eq_or_lt with h0 | hdpos
  · have : x = y := (gdist_eq_zero (β i)).1 h0.symm
    subst this
    simp only [sub_self, abs_zero]
    constructor <;> positivity
  have hψd : ψ d = 1 := hψ1 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hdpos]; exact hxy.trans_le (min_le_left _ _))
  have hdc : d * c' ≤ 1 := by
    have := (hxy.trans_le (min_le_right _ _)).le
    rwa [← le_div_iff₀ (by positivity), one_div]
  have hd1 : d ≤ 1 := by nlinarith
  set a : ℕ → ℝ := fun j ↦ (transportX (β i) j x y - transportX (β i) j y x) * (d ^ 2) ^ j
  have key : ∀ k : Fin (J + 1), |∑ j ∈ Finset.range (J + 1), a j * ((k : ℕ) + 1 : ℝ) ^ j| ≤
      D * d ^ 4 := by
    intro k
    set c : ℝ := (k : ℕ) + 1
    have hc1 : 1 ≤ c := by simp [c]
    have hcc : c ≤ c' := by
      have : (k : ℕ) ≤ J := Nat.lt_succ_iff.1 k.2
      simp only [c, c']
      exact_mod_cast Nat.succ_le_succ this
    set s := Real.sqrt c * d
    have hs0 : 0 < s := by positivity
    have hs2 : s ^ 2 = c * d ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hs1 : s ≤ 1 := by
      have h1 : Real.sqrt c ≤ c := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      calc s ≤ c * d := mul_le_mul_of_nonneg_right h1 hdpos.le
        _ ≤ c' * d := mul_le_mul_of_nonneg_right hcc hdpos.le
        _ ≤ 1 := by linarith
    have hR := hC (i, ⟨s, hs0, hs1⟩) 1 ⟨one_pos, le_rfl⟩ 1 (by simp) (by simp)
    have h1 := hR x y
    have h2 := hR y x
    simp only [remainderKernel, approxKernel, norm_one] at h1 h2
    rw [kerP_comm (β i) s (heatFn 1 1) y x, gdist_comm (β i) y x] at h2
    rw [← hd, hψd] at h1 h2
    have hEu : ∀ j, euclidKr s (heatFn 1 1) j d =
        (((c * d ^ 2) ^ j * ((4 * Real.pi * (c * d ^ 2))⁻¹ * Real.exp (-(1 / (4 * c)))) : ℝ) : ℂ) := by
      intro j
      rw [euclidKr, euclidK_heatFn (by simp) one_pos hs0]
      have h3 : ‖(EuclideanSpace.single 0 d : E2)‖ ^ 2 = d ^ 2 := by simp
      have h4 : ((1 : ℝ) : ℂ) * (s : ℂ) ^ 2 = ((c * d ^ 2 : ℝ) : ℂ) := by
        rw [← hs2]; push_cast; ring
      rw [h3, h4]
      have h5 : -((d ^ 2 : ℝ) : ℂ) / (4 * 1 * ((c * d ^ 2 : ℝ) : ℂ)) = ((-(1 / (4 * c)) : ℝ) : ℂ) := by
        have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
        have hc'' : (c : ℂ) ≠ 0 := by exact_mod_cast (by linarith : c ≠ 0)
        push_cast; field_simp
      rw [h5, ← Complex.ofReal_exp]
      push_cast; ring
    set E := (4 * Real.pi * (c * d ^ 2))⁻¹ * Real.exp (-(1 / (4 * c)))
    have hE : 0 < E := by positivity
    have hdiff : ((∑ j ∈ Finset.range (J + 1), a j * c ^ j) * E : ℝ) =
        (kerP (β i) s (heatFn 1 1) x y - (1 : ℝ) * ∑ j ∈ Finset.range (J + 1),
          (transportX (β i) j y x : ℂ) * euclidKr s (heatFn 1 1) j d) -
        (kerP (β i) s (heatFn 1 1) x y - (1 : ℝ) * ∑ j ∈ Finset.range (J + 1),
          (transportX (β i) j x y : ℂ) * euclidKr s (heatFn 1 1) j d) := by
      simp only [Complex.ofReal_one, one_mul, hEu]
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [a]
      push_cast
      ring
    have h6 : |(∑ j ∈ Finset.range (J + 1), a j * c ^ j) * E| ≤ 2 * (|C| * s ^ 2 * 2 ^ b) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
      refine (norm_sub_le _ _).trans ?_
      have h7 : C * s ^ 2 * (1 + 1) ^ b ≤ |C| * s ^ 2 * 2 ^ b := by
        rw [show (1 : ℝ) + 1 = 2 by norm_num]
        gcongr; exact le_abs_self C
      linarith [h1.trans h7, h2.trans h7]
    rw [abs_mul, abs_of_pos hE, ← le_div_iff₀ hE] at h6
    refine h6.trans ?_
    have hEinv : E⁻¹ ≤ 4 * Real.pi * (c * d ^ 2) * Real.exp 1 := by
      rw [mul_inv, inv_inv, ← Real.exp_neg, neg_neg]
      gcongr
      rw [div_le_one (by linarith)]; linarith
    calc 2 * (|C| * s ^ 2 * 2 ^ b) / E = 2 * (|C| * s ^ 2 * 2 ^ b) * E⁻¹ := div_eq_mul_inv _ _
      _ ≤ 2 * (|C| * (c * d ^ 2) * 2 ^ b) * (4 * Real.pi * (c * d ^ 2) * Real.exp 1) := by
          rw [hs2]; gcongr
      _ = 2 * |C| * 2 ^ b * (4 * Real.pi * c ^ 2) * Real.exp 1 * d ^ 4 := by ring
      _ ≤ D * d ^ 4 := by simp only [D]; gcongr
  have h := hCn a _ key
  have h0 := h 0 (Nat.zero_le _)
  have h1 := h 1 (le_max_right _ _)
  simp only [a, pow_zero, mul_one, pow_one] at h0 h1
  refine ⟨h0.trans_eq (by ring), ?_⟩
  rw [abs_mul, abs_of_nonneg (sq_nonneg d)] at h1
  have hd2 : 0 < d ^ 2 := by positivity
  refine le_of_mul_le_mul_right (h1.trans_eq ?_) hd2
  ring

end HearSurface
