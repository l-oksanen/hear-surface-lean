module

public import Solution.HearSurface.Comparison9.Basics

/-!
# Derivatives bounded by a weight up to powers of the logarithm

`LogTame D n F G` says that the derivatives of order at most `n` of the functions `F h` are bounded
on the set `D` by `C ℓ^e G h`, with `ℓ = log(1/h)`, for all scales `h < e⁻¹`. The class is
closed under sums, products, compositions with a fixed smooth function, inverses and square roots
(proof of Lemma 45).
-/

@[expose] public noncomputable section

namespace HearSurface

open Filter Set Topology
open scoped ContDiff

/-- The derivatives of order at most `n` of `F h` are bounded on `D` by `C ℓ^e G h`, for the scales
`h < e⁻¹`. -/
def LogTame (D : Set ℝ) (n : ℕ) (F G : ℝ → ℝ → ℝ) : Prop :=
  ∀ a ≤ n, ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ h ∈ Ioo 0 (Real.exp (-1)), ∀ x ∈ D,
    |iteratedDeriv a (F h) x| ≤ C * logInv h ^ e * G h x

/-- The scales `0 < h < e⁻¹`. -/
abbrev scales : Set ℝ := Ioo 0 (Real.exp (-1))

/-- `ℓ ≥ 1` at the scales `h < e⁻¹`. -/
theorem one_le_logInv {h : ℝ} (hh : h ∈ Ioo 0 (Real.exp (-1))) : 1 ≤ logInv h := by
  rw [logInv, one_div, Real.log_inv]
  have := Real.log_lt_log hh.1 hh.2
  rw [Real.log_exp] at this
  linarith

namespace LogTame

variable {D : Set ℝ} {n : ℕ} {F F' G G' : ℝ → ℝ → ℝ}

theorem mono (hF : LogTame D n F G) {m : ℕ} (hm : m ≤ n) : LogTame D m F G :=
  fun a ha ↦ hF a (ha.trans hm)

/-- A larger weight. -/
theorem weight (hF : LogTame D n F G) {c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ h ∈ Ioo 0 (Real.exp (-1)), ∀ x ∈ D, G h x ≤ c * G' h x) : LogTame D n F G' := by
  intro a ha
  obtain ⟨C, e, hC, H⟩ := hF a ha
  refine ⟨C * c, e, by positivity, fun h hh x hx ↦ (H h hh x hx).trans ?_⟩
  have hl : 0 ≤ logInv h := zero_le_one.trans (one_le_logInv hh)
  calc C * logInv h ^ e * G h x ≤ C * logInv h ^ e * (c * G' h x) :=
        mul_le_mul_of_nonneg_left (hG h hh x hx) (by positivity)
    _ = _ := by ring

theorem congr (hF : LogTame D n F G) (h : ∀ h ∈ scales, ∀ x, F h x = F' h x) :
    LogTame D n F' G := fun a ha ↦ by
  obtain ⟨C, e, hC, H⟩ := hF a ha
  exact ⟨C, e, hC, fun s hs x hx ↦ by
    rw [← show F s = F' s from funext (h s hs)]; exact H s hs x hx⟩

theorem add (hF : LogTame D n F G) (hF' : LogTame D n F' G)
    (sF : ∀ h ∈ scales, ContDiff ℝ ∞ (F h)) (sF' : ∀ h ∈ scales, ContDiff ℝ ∞ (F' h))
    (hG : ∀ h ∈ Ioo 0 (Real.exp (-1)), ∀ x ∈ D, 0 ≤ G h x) :
    LogTame D n (fun h x ↦ F h x + F' h x) G := by
  intro a ha
  obtain ⟨C, e, hC, H⟩ := hF a ha
  obtain ⟨C', e', hC', H'⟩ := hF' a ha
  refine ⟨C + C', max e e', by positivity, fun h hh x hx ↦ ?_⟩
  have hl := one_le_logInv hh
  have hG0 := hG h hh x hx
  have e1 : iteratedDeriv a (fun x ↦ F h x + F' h x) x =
      iteratedDeriv a (F h) x + iteratedDeriv a (F' h) x :=
    iteratedDeriv_add ((sF h hh).of_le (by exact_mod_cast le_top)).contDiffAt
      ((sF' h hh).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  have h1 : logInv h ^ e ≤ logInv h ^ max e e' := pow_le_pow_right₀ hl (le_max_left _ _)
  have h2 : logInv h ^ e' ≤ logInv h ^ max e e' := pow_le_pow_right₀ hl (le_max_right _ _)
  calc _ ≤ C * logInv h ^ e * G h x + C' * logInv h ^ e' * G h x :=
        add_le_add (H h hh x hx) (H' h hh x hx)
    _ ≤ C * logInv h ^ max e e' * G h x + C' * logInv h ^ max e e' * G h x := by gcongr
    _ = _ := by ring

theorem zero (hG : ∀ h ∈ Ioo 0 (Real.exp (-1)), ∀ x ∈ D, 0 ≤ G h x) :
    LogTame D n (fun _ _ ↦ 0) G := fun a _ ↦ ⟨0, 0, le_rfl, fun h hh x hx ↦ by
  have : iteratedDeriv a (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by simp [iteratedDeriv_const]
  rw [this]; simp⟩

/-- A constant function that depends on the scale. -/
theorem scale_const {c : ℝ → ℝ} (hc : ∀ h ∈ scales, ∀ x ∈ D, |c h| ≤ G h x) :
    LogTame D n (fun h _ ↦ c h) G := fun a _ ↦ ⟨1, 0, zero_le_one, fun h hh x hx ↦ by
  rw [pow_zero, one_mul, one_mul]
  refine le_trans ?_ (hc h hh x hx)
  rcases a with - | a
  · simp
  · have : iteratedDeriv (a + 1) (fun _ : ℝ ↦ c h) x = 0 := by simp [iteratedDeriv_const]
    rw [this, abs_zero]; exact abs_nonneg _⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ → ℝ} (hF : ∀ i ∈ s, LogTame D n (F i) G)
    (sF : ∀ i, ∀ h ∈ scales, ContDiff ℝ ∞ (F i h))
    (hG : ∀ h ∈ Ioo 0 (Real.exp (-1)), ∀ x ∈ D, 0 ≤ G h x) :
    LogTame D n (fun h x ↦ ∑ i ∈ s, F i h x) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hG
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) (sF i)
      (fun h hh ↦ ContDiff.sum fun j _ ↦ sF j h hh) hG

theorem mul (hF : LogTame D n F G) (hF' : LogTame D n F' G')
    (sF : ∀ h ∈ scales, ContDiff ℝ ∞ (F h)) (sF' : ∀ h ∈ scales, ContDiff ℝ ∞ (F' h)) :
    LogTame D n (fun h x ↦ F h x * F' h x) (fun h x ↦ G h x * G' h x) := by
  intro a ha
  choose! C e hC H using hF
  choose! C' e' hC' H' using hF'
  refine ⟨∑ i ∈ Finset.range (a + 1), a.choose i * C i * C' (a - i),
    ∑ i ∈ Finset.range (a + 1), (e i + e' (a - i)), Finset.sum_nonneg fun i hi ↦ ?_,
    fun h hh x hx ↦ ?_⟩
  · have h1 := hC i ((Finset.mem_range_succ_iff.1 hi).trans ha)
    have h2 := hC' (a - i) ((Nat.sub_le _ _).trans ha)
    positivity
  have hl := one_le_logInv hh
  have e1 : iteratedDeriv a (fun x ↦ F h x * F' h x) x = ∑ i ∈ Finset.range (a + 1),
      a.choose i * iteratedDeriv i (F h) x * iteratedDeriv (a - i) (F' h) x :=
    iteratedDeriv_mul ((sF h hh).of_le (by exact_mod_cast le_top)).contDiffAt
      ((sF' h hh).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [e1, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hia := (Finset.mem_range_succ_iff.1 hi).trans ha
  have hia' := (Nat.sub_le a i).trans ha
  have b1 := H i hia h hh x hx
  have b2 := H' (a - i) hia' h hh x hx
  have c1 := hC i hia
  have c2 := hC' (a - i) hia'
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have p : logInv h ^ (e i + e' (a - i)) ≤
      logInv h ^ ∑ i ∈ Finset.range (a + 1), (e i + e' (a - i)) :=
    pow_le_pow_right₀ hl (Finset.single_le_sum (f := fun i ↦ e i + e' (a - i))
      (fun _ _ ↦ Nat.zero_le _) hi)
  have g1 : 0 ≤ C i * logInv h ^ e i * G h x := (abs_nonneg _).trans b1
  have g2 : 0 ≤ C' (a - i) * logInv h ^ e' (a - i) * G' h x := (abs_nonneg _).trans b2
  have g3 := mul_nonneg g1 g2
  -- the product of the weights times the constants is nonnegative
  have key : C i * C' (a - i) * (G h x * G' h x) * logInv h ^ (e i + e' (a - i)) ≤
      C i * C' (a - i) * (G h x * G' h x) *
        logInv h ^ ∑ i ∈ Finset.range (a + 1), (e i + e' (a - i)) := by
    refine mul_le_mul_of_nonneg_left p ?_
    have hp : 0 < logInv h ^ (e i + e' (a - i)) := pow_pos (one_pos.trans_le hl) _
    have : C i * C' (a - i) * (G h x * G' h x) * logInv h ^ (e i + e' (a - i)) =
        C i * logInv h ^ e i * G h x * (C' (a - i) * logInv h ^ e' (a - i) * G' h x) := by
      rw [pow_add]; ring
    exact nonneg_of_mul_nonneg_left (this ▸ g3) hp
  calc (a.choose i : ℝ) * |iteratedDeriv i (F h) x| * |iteratedDeriv (a - i) (F' h) x|
      = a.choose i * (|iteratedDeriv i (F h) x| * |iteratedDeriv (a - i) (F' h) x|) := by ring
    _ ≤ a.choose i * (C i * logInv h ^ e i * G h x *
          (C' (a - i) * logInv h ^ e' (a - i) * G' h x)) := by gcongr
    _ = a.choose i * (C i * C' (a - i) * (G h x * G' h x) * logInv h ^ (e i + e' (a - i))) := by
        rw [pow_add]; ring
    _ ≤ a.choose i * (C i * C' (a - i) * (G h x * G' h x) *
        logInv h ^ ∑ i ∈ Finset.range (a + 1), (e i + e' (a - i))) := by gcongr
    _ = _ := by ring

theorem deriv (hF : LogTame D (n + 1) F G) : LogTame D n (fun h ↦ _root_.deriv (F h)) G :=
  fun a ha ↦ by
    obtain ⟨C, e, hC, H⟩ := hF (a + 1) (by omega)
    exact ⟨C, e, hC, fun h hh x hx ↦ by rw [← iteratedDeriv_succ']; exact H h hh x hx⟩

theorem succ (h0 : LogTame D 0 F G) (h1 : LogTame D n (fun h ↦ _root_.deriv (F h)) G) :
    LogTame D (n + 1) F G := fun a ha ↦ by
  rcases a with - | a
  · exact h0 0 le_rfl
  · obtain ⟨C, e, hC, H⟩ := h1 a (by omega)
    exact ⟨C, e, hC, fun h hh x hx ↦ by rw [iteratedDeriv_succ']; exact H h hh x hx⟩

/-- A function that does not depend on the scale, on a compact set. -/
theorem const {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hD : IsCompact D) :
    LogTame D n (fun _ ↦ f) (fun _ _ ↦ 1) := fun a _ ↦ by
  obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv a (by exact_mod_cast le_top)).continuousOn
  refine ⟨|C|, 0, abs_nonneg _, fun h _ x hx ↦ ?_⟩
  rw [pow_zero, mul_one, mul_one]
  exact (hC x hx).trans (le_abs_self _)

theorem order_zero (hF : ∀ h ∈ Ioo 0 (Real.exp (-1)), ∀ x ∈ D, |F h x| ≤ G h x) :
    LogTame D 0 F G := fun a ha ↦ by
  obtain rfl : a = 0 := by omega
  exact ⟨1, 0, zero_le_one, fun h hh x hx ↦ by simpa using hF h hh x hx⟩

/-- The composition with a fixed smooth function. -/
theorem comp {D' : Set ℝ} (hD : IsCompact D) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrD : MapsTo r D D') : ∀ {n : ℕ} {F : ℝ → ℝ → ℝ}, LogTame D' n F G →
    (∀ h ∈ scales, ContDiff ℝ ∞ (F h)) → LogTame D n (fun h x ↦ F h (r x)) (fun h x ↦ G h (r x)) := by
  have hz : ∀ {F : ℝ → ℝ → ℝ} {n : ℕ}, LogTame D' n F G →
      LogTame D 0 (fun h x ↦ F h (r x)) (fun h x ↦ G h (r x)) := fun {F n} hF a ha ↦ by
    obtain rfl : a = 0 := by omega
    obtain ⟨C, e, hC, H⟩ := hF 0 (Nat.zero_le _)
    exact ⟨C, e, hC, fun h hh x hx ↦ by
      simpa only [iteratedDeriv_zero] using H h hh (r x) (hrD hx)⟩
  intro n
  induction n with
  | zero => exact fun hF _ ↦ hz hF
  | succ n ih =>
    intro F hF sF
    refine succ (hz hF) ?_
    have s' : ∀ h ∈ scales, ContDiff ℝ ∞ (_root_.deriv (F h)) := fun h hh ↦ (contDiff_infty_iff_deriv.1 (sF h hh)).2
    have s'' : ContDiff ℝ ∞ (_root_.deriv r) := (contDiff_infty_iff_deriv.1 hr).2
    have := (ih hF.deriv s').mul (const (n := n) s'' hD) (fun h hh ↦ (s' h hh).comp hr) (fun _ _ ↦ s'')
    simp only [mul_one] at this
    refine this.congr fun h hh x ↦ ?_
    exact (((sF h hh).differentiable (by simp) (r x)).hasDerivAt.comp x
      (hr.differentiable (by simp) x).hasDerivAt).deriv.symm

/-- The inverse of a positive function that is a weight for itself. -/
theorem inv (sF : ∀ h ∈ scales, ContDiff ℝ ∞ (F h)) (hpos : ∀ h ∈ scales, ∀ x, 0 < F h x)
    (s0 : ∀ h ∈ scales, ContDiff ℝ ∞ fun x ↦ (F h x)⁻¹) :
    ∀ {n : ℕ}, LogTame D n F F → LogTame D n (fun h x ↦ (F h x)⁻¹) (fun h x ↦ (F h x)⁻¹) := by
  have hz : LogTame D 0 (fun h x ↦ (F h x)⁻¹) (fun h x ↦ (F h x)⁻¹) := order_zero fun h hh x _ ↦ by
    rw [abs_of_pos (inv_pos.2 (hpos h hh x))]
  intro n
  induction n with
  | zero => exact fun _ ↦ hz
  | succ n ih =>
    intro hF
    refine succ hz ?_
    have I := ih (hF.mono (Nat.le_succ n))
    have s' : ∀ h ∈ scales, ContDiff ℝ ∞ (_root_.deriv (F h)) := fun h hh ↦ (contDiff_infty_iff_deriv.1 (sF h hh)).2
    have m1 := ((hF.deriv.mul I s' s0).mul I (fun h hh ↦ (s' h hh).mul (s0 h hh)) s0)
    -- the derivative of the inverse is `-F' F⁻¹ F⁻¹`
    intro a ha
    obtain ⟨C, e, hC, H⟩ := m1 a ha
    refine ⟨C, e, hC, fun h hh x hx ↦ ?_⟩
    have hp := hpos h hh
    have e1 : _root_.deriv (fun x ↦ (F h x)⁻¹) =
        fun x ↦ -(_root_.deriv (F h) x * (F h x)⁻¹ * (F h x)⁻¹) := funext fun x ↦ by
      have := (((sF h hh).differentiable (by simp) x).hasDerivAt.inv (hp x).ne').deriv
      refine Eq.trans ?_ (this.trans ?_)
      · rfl
      · field_simp
    simp only
    rw [e1, iteratedDeriv_fun_neg, abs_neg]
    refine (H h hh x hx).trans_eq ?_
    simp only
    rw [mul_inv_cancel₀ (hp x).ne', one_mul]

/-- The square root of a positive function that is a weight for itself. -/
theorem sqrt (sF : ∀ h ∈ scales, ContDiff ℝ ∞ (F h)) (hpos : ∀ h ∈ scales, ∀ x, 0 < F h x)
    (s0 : ∀ h ∈ scales, ContDiff ℝ ∞ fun x ↦ (F h x)⁻¹) (s1 : ∀ h ∈ scales, ContDiff ℝ ∞ fun x ↦ √(F h x)) :
    ∀ {n : ℕ}, LogTame D n F F → LogTame D n (fun h x ↦ √(F h x)) (fun h x ↦ √(F h x)) := by
  have hz : LogTame D 0 (fun h x ↦ √(F h x)) (fun h x ↦ √(F h x)) := order_zero fun h _ x _ ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  intro n
  induction n with
  | zero => exact fun _ ↦ hz
  | succ n ih =>
    intro hF
    refine succ hz ?_
    have I := ih (hF.mono (Nat.le_succ n))
    have J := inv sF hpos s0 (hF.mono (Nat.le_succ n))
    have s' : ∀ h ∈ scales, ContDiff ℝ ∞ (_root_.deriv (F h)) := fun h hh ↦ (contDiff_infty_iff_deriv.1 (sF h hh)).2
    have m1 := ((hF.deriv.mul J s' s0).mul I (fun h hh ↦ (s' h hh).mul (s0 h hh)) s1)
    intro a ha
    obtain ⟨C, e, hC, H⟩ := m1 a ha
    refine ⟨C, e, hC, fun h hh x hx ↦ ?_⟩
    have hp := hpos h hh
    have e1 : _root_.deriv (fun x ↦ √(F h x)) =
        fun x ↦ (1 / 2 : ℝ) * (_root_.deriv (F h) x * (F h x)⁻¹ * √(F h x)) := funext fun x ↦ by
      rw [(((sF h hh).differentiable (by simp) x).hasDerivAt.sqrt (hp x).ne').deriv]
      have h1 := Real.mul_self_sqrt (hp x).le
      have h2 := Real.sqrt_pos.2 (hp x)
      have h3 := (hp x).ne'
      have h4 : (F h x)⁻¹ = (√(F h x))⁻¹ * (√(F h x))⁻¹ := by rw [← mul_inv, h1]
      rw [h4]
      field_simp
    simp only
    rw [e1, iteratedDeriv_const_mul_field, abs_mul]
    have b := H h hh x hx
    simp only at b
    rw [mul_inv_cancel₀ (hp x).ne', one_mul] at b
    have : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    rw [this]
    linarith [abs_nonneg (iteratedDeriv a
      (fun x ↦ _root_.deriv (F h) x * (F h x)⁻¹ * √(F h x)) x)]

end LogTame

end HearSurface
