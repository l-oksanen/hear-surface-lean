module

public import Solution.HearSurface.LocalTests.NormalFamily
public import Solution.HearSurface.LocalTests.QuadKernel

/-!
# The rescaled heat kernels for a family of metrics

Let `Re z = 1/2` and `0 < s ≤ 1`. The kernel `H_s` of `e^{-zsP}` has two bounds, uniformly for a
family of metrics with finitely many of the bounds (16) with `σ = 0`:
* `h² H_s` has the majorant `heatMaj` at the rescaled distance (`exists_heat_majorant`);
* in normal coordinates `h² H_s D` differs from the Euclidean heat kernel `eucHeat` by at most `h²`
  times a polynomial weight and the majorant (`exists_heat_chart`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal NNReal

/-- The Euclidean heat kernel `(4π z s)⁻¹ e^{-t / (4 z s)}` as a function of the square `t` of the
distance. -/
def eucHeat (z : ℂ) (s t : ℝ) : ℂ :=
  (4 * Real.pi * z * s)⁻¹ * Complex.exp (-(t : ℂ) / (4 * z * s))

/-- The profile `s⁻¹ (1 + δ/√s)⁻⁴ + e` with an integral that is bounded uniformly in `s`. -/
def heatProf (e s δ : ℝ) : ℝ :=
  s⁻¹ * ((1 + δ / √s) ^ 4)⁻¹ + e

/-- The majorant `(1 + δ)⁻¹⁶ (s⁻¹ (1 + δ/√s)⁻⁴ + e)` of the rescaled heat kernels. -/
def heatMaj (e s δ : ℝ) : ℝ :=
  ((1 + δ) ^ 16)⁻¹ * heatProf e s δ

theorem heatProf_nonneg {e s δ : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) : 0 ≤ heatProf e s δ := by
  unfold heatProf; positivity

theorem heatMaj_nonneg {e s δ : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) : 0 ≤ heatMaj e s δ :=
  mul_nonneg (by positivity) (heatProf_nonneg he hs)

/-- A Gaussian is bounded by a power, with a polynomial cost in `|z|`. -/
theorem exp_le_power {s a v : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ha : 0 < a) (hv : 0 ≤ v) :
    Real.exp (-(v ^ 2 / (64 * a ^ 2 * s))) ≤
      321 ^ 20 * (1 + a) ^ 20 * (((1 + v) ^ 16)⁻¹ * ((1 + v / √s) ^ 4)⁻¹) := by
  have hq : 0 < √s := Real.sqrt_pos.2 hs
  set u := v / √s with hu
  have hu0 : 0 ≤ u := by positivity
  have hq1 : √s ≤ 1 := Real.sqrt_le_one.2 hs1
  have hvu : v ≤ u := by
    rw [hu, le_div_iff₀ hq]
    exact mul_le_of_le_one_right hv hq1
  set t := u / a with ht
  have ht0 : 0 ≤ t := by positivity
  have hexp : v ^ 2 / (64 * a ^ 2 * s) = 20 * (t ^ 2 / 1280) := by
    rw [ht, hu, div_pow, div_pow, Real.sq_sqrt hs.le]
    field_simp
    ring
  have h1 : 1 + u ≤ (1 + a) * (1 + t) := by
    have : u = a * t := by rw [ht]; field_simp
    nlinarith
  have h2 : 1 + t ≤ 321 * Real.exp (t ^ 2 / 1280) := by
    have := Real.add_one_le_exp (t ^ 2 / 1280)
    nlinarith [sq_nonneg (t - 640), sq_nonneg t]
  have h3 : (1 + u) ^ 20 ≤ (1 + a) ^ 20 * (321 ^ 20 * Real.exp (v ^ 2 / (64 * a ^ 2 * s))) := by
    calc (1 + u) ^ 20 ≤ ((1 + a) * (321 * Real.exp (t ^ 2 / 1280))) ^ 20 := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by
          rw [hexp, mul_pow, mul_pow, ← Real.exp_natCast_mul]
          norm_num
  have h4 : (1 + v) ^ 16 * (1 + u) ^ 4 ≤ (1 + u) ^ 20 := by
    calc (1 + v) ^ 16 * (1 + u) ^ 4 ≤ (1 + u) ^ 16 * (1 + u) ^ 4 := by gcongr
      _ = _ := by ring
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  calc _ ≤ _ := h4.trans h3
    _ = _ := by ring

theorem re_div_four {z : ℂ} (hz : z.re = 1 / 2) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (-(t : ℂ) / (4 * z * s)).re = -(t / (8 * ‖z‖ ^ 2 * s)) := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e : -(t : ℂ) / (4 * z * s) = ((-(t / (4 * s)) : ℝ) : ℂ) * z⁻¹ := by
    push_cast; field_simp
  rw [e, Complex.re_ofReal_mul, Complex.inv_re, hz, Complex.normSq_eq_norm_sq]
  field_simp
  ring

/-- The Euclidean heat kernel is bounded by a Gaussian. -/
theorem norm_eucHeat {z : ℂ} (hz : z.re = 1 / 2) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ‖eucHeat z s t‖ = (4 * Real.pi * ‖z‖ * s)⁻¹ * Real.exp (-(t / (8 * ‖z‖ ^ 2 * s))) := by
  rw [eucHeat, norm_mul, Complex.norm_exp, re_div_four hz hs, norm_inv]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hs]
  norm_num

/-- **The Euclidean heat kernel at two distances.** -/
theorem norm_eucHeat_sub_le {z : ℂ} (hz : z.re = 1 / 2) {s : ℝ} (hs : 0 < s) {t t' m : ℝ}
    (ht : m ≤ t) (ht' : m ≤ t') :
    ‖eucHeat z s t - eucHeat z s t'‖ ≤
      (4 * Real.pi * ‖z‖ * s)⁻¹ * ((4 * ‖z‖ * s)⁻¹ * Real.exp (-(m / (8 * ‖z‖ ^ 2 * s)))) *
        |t - t'| := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hd : ∀ x ∈ Ici m, HasDerivWithinAt (fun t : ℝ ↦ eucHeat z s t)
      ((4 * Real.pi * z * s)⁻¹ * (Complex.exp (-(x : ℂ) / (4 * z * s)) * (-1 / (4 * z * s))))
      (Ici m) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) / (4 * z * s)) (-1 / (4 * z * s)) x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).neg.div_const (4 * z * s))
    exact (h1.cexp.const_mul _).hasDerivWithinAt
  have h := (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le hd (C :=
    (4 * Real.pi * ‖z‖ * s)⁻¹ * ((4 * ‖z‖ * s)⁻¹ * Real.exp (-(m / (8 * ‖z‖ ^ 2 * s)))))
    (fun x hx ↦ by
      rw [norm_mul, norm_mul, Complex.norm_exp, re_div_four hz hs, norm_inv, norm_div]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        abs_of_pos hs, norm_neg, norm_one]
      norm_num
      rw [mul_comm (Real.exp _)]
      have hx' : m ≤ x := hx
      gcongr) ht' ht
  rwa [Real.norm_eq_abs] at h

/-- The rescaled Euclidean kernel of `e^{-zsP}`. -/
theorem sq_mul_euclidKr_heatFn {z : ℂ} (hz : 0 < z.re) {s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (d : ℝ) : (h : ℂ) ^ 2 * euclidKr h (heatFn z s) 0 d = eucHeat z s ((d / h) ^ 2) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [euclidKr, euclidK_heatFn hz hs hh, PiLp.norm_single, Real.norm_eq_abs, sq_abs, eucHeat,
    pow_zero, one_mul]
  have e : -((d ^ 2 : ℝ) : ℂ) / (4 * z * (s * h ^ 2)) = -(((d / h) ^ 2 : ℝ) : ℂ) / (4 * z * s) := by
    push_cast; field_simp
  rw [e, ← mul_assoc]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- A power of `h` absorbs a power of the rescaled distance. -/
theorem pow_twenty_le {h v D : ℝ} (hh : 0 < h) (hv : 0 ≤ v) (hD : h * (1 + v) ≤ D) :
    h ^ 20 ≤ D ^ 16 * (((1 + v) ^ 16)⁻¹ * h ^ 2) * h ^ 2 := by
  have h1 : (h * (1 + v)) ^ 16 ≤ D ^ 16 := by gcongr
  have h2 : 1 ≤ D ^ 16 * ((1 + v) ^ 16)⁻¹ * (h ^ 16)⁻¹ := by
    rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, one_le_div (by positivity), ← mul_pow, mul_comm _ h]
    exact h1
  calc h ^ 20 = h ^ 20 * 1 := (mul_one _).symm
    _ ≤ h ^ 20 * (D ^ 16 * ((1 + v) ^ 16)⁻¹ * (h ^ 16)⁻¹) := by gcongr
    _ = _ := by field_simp

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The data of the expansion of the heat kernels: a cutoff `ψ` and an order `J` with a small
remainder. -/
structure HeatData (g : Metric S) (h r C : ℝ) (ψ : ℝ → ℝ) (J b : ℕ) : Prop where
  h_pos : 0 < h
  h_le : h ≤ 1
  C_ge : 1 ≤ C
  ψ_zero : ∀ d, r ≤ d → ψ d = 0
  ψ_le : ∀ d, 0 ≤ d → |ψ d| ≤ C ∧ |ψ d - 1| ≤ C * d ^ 2
  U_le : ∀ x y : S, gdist g x y < r → ∀ j ≤ J, |transportX g j x y| ≤ C
  U_zero : ∀ x y : S, gdist g x y < r → |transportX g 0 x y - 1| ≤ C * gdist g x y ^ 2
  rem : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, z.re = 1 / 2 → ∀ x y : S,
    ‖remainderKernel g h (heatFn z s) ψ J x y‖ ≤ C * h ^ 20 * (1 + ‖z‖) ^ b
  diam : ∀ x y : S, gdist g x y ≤ C

/-- The expansion of the heat kernels holds with common data for a family. -/
theorem exists_heatData : ∃ J b n : ℕ, ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
    HasBounds16 0 n β h → ∃ r > 0, ∃ C ψ, ∀ i, HeatData (β i) (h i) r C ψ J b := by
  obtain ⟨J, hJ⟩ := lemma23_remainder_heat_sup (X := S) (Or.inl rfl) (1 / 2) (1 / 2)
    (by norm_num) 20
  obtain ⟨b, n₁, h₁⟩ := hJ J le_rfl
  obtain ⟨n₂, h₂⟩ := exists_transportX_expansion (X := S) J
  obtain ⟨n₃, h₃⟩ := exists_family_normalChart (S := S)
  refine ⟨J, b, max n₁ (max n₂ n₃), fun {ι} β h hb ↦ ?_⟩
  obtain ⟨ra, hra, hrem⟩ := h₁ β h (hb.mono (by exact_mod_cast le_max_left _ _))
  obtain ⟨rb, hrb, -, Ce, hCe0, hexp⟩ := h₂ β h (hb.mono (by
    exact_mod_cast (le_max_left n₂ n₃).trans (le_max_right _ _)))
  obtain ⟨rc, hrc, Cc, hCc0, hfam⟩ := h₃ β h (hb.mono (by
    exact_mod_cast (le_max_right n₂ n₃).trans (le_max_right _ _)))
  obtain ⟨Dm, hDm0, hDm⟩ := hb.exists_gdist_le
  have hr₀ : 0 < min ra (min rb rc) := by positivity
  obtain ⟨ψ, hψ⟩ := exists_isCutoff hr₀
  obtain ⟨Cψ, hCψ0, hCψ⟩ := hψ.exists_bound
  obtain ⟨Cr, hCr⟩ := hrem ψ (hψ.mono (min_le_left _ _))
  obtain ⟨-, -, r, hr, hψ0⟩ := hψ
  have a1 := abs_nonneg Cr
  refine ⟨min rb rc, by positivity, 1 + Ce + Cc + Cψ + |Cr| + Dm, ψ, fun i ↦
    ⟨(hb.1 i).1, (hb.1 i).2, by linarith, fun d hd ↦ hψ0 d (hr.le.trans ((min_le_right _ _).trans hd)),
      fun d hd ↦ ⟨(hCψ d hd).1.trans (by linarith), (hCψ d hd).2.trans (by gcongr; linarith)⟩,
      fun x y hxy j hj ↦ (((hexp i).2 x y (hxy.trans_le (min_le_left _ _))).1 j hj).trans (by linarith),
      fun x y hxy ↦ ((hfam i).2.1 x y (hxy.trans_le (min_le_right _ _))).trans (by gcongr; linarith),
      fun s hs z hz x y ↦ (hCr i s hs z hz.ge hz.le x y).trans ?_,
      fun x y ↦ (hDm i x y).trans (by linarith)⟩⟩
  have := (hb.1 i).1
  gcongr
  linarith [le_abs_self Cr]

section Pointwise

variable {g : Metric S} {h r C : ℝ} {ψ : ℝ → ℝ} {J b : ℕ}

/-- The approximate heat kernel after rescaling. -/
theorem HeatData.sq_mul_approx (H : HeatData g h r C ψ J b) {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : z.re = 1 / 2) (x y : S) :
    (h : ℂ) ^ 2 * approxKernel g h (heatFn z s) ψ J x y =
      ψ (gdist g x y) * heatPoly (fun j ↦ transportX g j x y) J z h s *
        eucHeat z s ((gdist g x y / h) ^ 2) := by
  have hz' : 0 < z.re := by rw [hz]; norm_num
  rw [approxKernel_heatFn_eq_poly g H.h_pos hs hz', ← sq_mul_euclidKr_heatFn hz' hs H.h_pos]
  ring

theorem half_le_norm {z : ℂ} (hz : z.re = 1 / 2) : 1 / 2 ≤ ‖z‖ := by
  have := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  linarith

/-- The factor of the Gaussian is at most `s⁻¹`. -/
theorem heatFactor_le {z : ℂ} (hz : z.re = 1 / 2) {s : ℝ} (hs : 0 < s) :
    (4 * Real.pi * ‖z‖ * s)⁻¹ ≤ s⁻¹ := by
  have h1 := half_le_norm hz
  have h2 := Real.pi_gt_three
  refine inv_anti₀ hs (le_mul_of_one_le_left hs.le ?_)
  nlinarith

/-- A Gaussian with a sufficiently small exponent is bounded by the majorant. -/
theorem inv_mul_exp_le_heatMaj {z : ℂ} (hz : z.re = 1 / 2) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {e v m : ℝ} (he : 0 ≤ e) (hv : 0 ≤ v) (hm : v ^ 2 / (64 * ‖z‖ ^ 2 * s) ≤ m) :
    s⁻¹ * Real.exp (-m) ≤ 321 ^ 20 * (1 + ‖z‖) ^ 20 * heatMaj e s v := by
  have hn : 0 < ‖z‖ := by linarith [half_le_norm hz]
  have h1 := exp_le_power hs.1 hs.2 hn hv
  have hs0 := hs.1
  have h2 : ((1 + v) ^ 16)⁻¹ * (s⁻¹ * ((1 + v / √s) ^ 4)⁻¹) ≤ heatMaj e s v := by
    unfold heatMaj heatProf
    gcongr
    linarith
  calc s⁻¹ * Real.exp (-m) ≤ s⁻¹ * Real.exp (-(v ^ 2 / (64 * ‖z‖ ^ 2 * s))) := by gcongr
    _ ≤ s⁻¹ * (321 ^ 20 * (1 + ‖z‖) ^ 20 * (((1 + v) ^ 16)⁻¹ * ((1 + v / √s) ^ 4)⁻¹)) := by gcongr
    _ = 321 ^ 20 * (1 + ‖z‖) ^ 20 * (((1 + v) ^ 16)⁻¹ * (s⁻¹ * ((1 + v / √s) ^ 4)⁻¹)) := by ring
    _ ≤ _ := by gcongr

/-- **The majorant of the heat kernels** on the surface. -/
theorem HeatData.norm_le (H : HeatData g h r C ψ J b) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {z : ℂ}
    (hz : z.re = 1 / 2) (x y : S) :
    ‖(h : ℂ) ^ 2 * kerP g h (heatFn z s) x y‖ ≤
      (321 ^ 20 * C ^ 2 * (J + 1) + C * (1 + C) ^ 16) * (1 + ‖z‖) ^ (J + b + 20) *
        heatMaj (h ^ 2) s (gdist g x y / h) := by
  have hh := H.h_pos
  have hC : 0 ≤ C := by linarith [H.C_ge]
  have hn := half_le_norm hz
  have hd := gdist_nonneg g x y
  set d := gdist g x y
  set w := 1 + ‖z‖
  have hw : 1 ≤ w := by simp only [w]; linarith
  have hM := heatMaj_nonneg (δ := d / h) (sq_nonneg h) hs.1.le
  have e : (h : ℂ) ^ 2 * kerP g h (heatFn z s) x y =
      (h : ℂ) ^ 2 * approxKernel g h (heatFn z s) ψ J x y +
        (h : ℂ) ^ 2 * remainderKernel g h (heatFn z s) ψ J x y := by
    simp only [remainderKernel]; ring
  have h1 : ‖(h : ℂ) ^ 2 * approxKernel g h (heatFn z s) ψ J x y‖ ≤
      321 ^ 20 * C ^ 2 * (J + 1) * w ^ (J + b + 20) * heatMaj (h ^ 2) s (d / h) := by
    rw [H.sq_mul_approx hs.1 hz]
    rcases lt_or_ge d r with hdr | hdr
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eucHeat hz hs.1]
      have p1 := (H.ψ_le d hd).1
      have p2 := norm_heatPoly_le (z := z) (H.U_le x y hdr) hh H.h_le hs.1.le hs.2
      have p3 : (4 * Real.pi * ‖z‖ * s)⁻¹ * Real.exp (-((d / h) ^ 2 / (8 * ‖z‖ ^ 2 * s))) ≤
          321 ^ 20 * w ^ 20 * heatMaj (h ^ 2) s (d / h) := by
        refine le_trans ?_ (inv_mul_exp_le_heatMaj hz hs (sq_nonneg h) (by positivity) (m :=
          (d / h) ^ 2 / (8 * ‖z‖ ^ 2 * s)) ?_)
        · exact mul_le_mul_of_nonneg_right (heatFactor_le hz hs.1) (Real.exp_pos _).le
        · have := hs.1
          gcongr; norm_num
      have p4 : w ^ (J + 20) ≤ w ^ (J + b + 20) := pow_le_pow_right₀ hw (by omega)
      have hs0 := hs.1
      calc _ ≤ C * ((J + 1) * (C * w ^ J)) * (321 ^ 20 * w ^ 20 * heatMaj (h ^ 2) s (d / h)) := by
            gcongr
        _ = 321 ^ 20 * C ^ 2 * (J + 1) * w ^ (J + 20) * heatMaj (h ^ 2) s (d / h) := by ring
        _ ≤ _ := by gcongr
    · rw [H.ψ_zero _ hdr]
      simp only [Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
  have h2 : ‖(h : ℂ) ^ 2 * remainderKernel g h (heatFn z s) ψ J x y‖ ≤
      C * (1 + C) ^ 16 * w ^ (J + b + 20) * heatMaj (h ^ 2) s (d / h) := by
    have q1 := H.rem s hs z hz x y
    have q2 := pow_twenty_le (v := d / h) (D := 1 + C) hh (by positivity) (by
      have := H.diam x y; have := H.h_le
      rw [mul_add, mul_div_cancel₀ _ hh.ne']; linarith)
    have q3 : ((1 + d / h) ^ 16)⁻¹ * h ^ 2 ≤ heatMaj (h ^ 2) s (d / h) := by
      unfold heatMaj heatProf
      have := hs.1
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    have q4 : w ^ b ≤ w ^ (J + b + 20) := pow_le_pow_right₀ hw (by omega)
    have q5 : ‖(h : ℂ) ^ 2‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
      exact pow_le_one₀ hh.le H.h_le
    rw [norm_mul]
    calc _ ≤ 1 * (C * h ^ 20 * w ^ b) := by gcongr
      _ ≤ C * ((1 + C) ^ 16 * heatMaj (h ^ 2) s (d / h)) * w ^ (J + b + 20) := by
          rw [one_mul]
          gcongr
          refine q2.trans ((mul_le_of_le_one_right (by positivity) ?_).trans (by gcongr))
          exact pow_le_one₀ hh.le H.h_le
      _ = _ := by ring
  rw [e]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end Pointwise

/-- The polynomial of the transport coefficients is `1 + O(h² + d²)`. -/
theorem norm_heatPoly_sub_one_le {U : ℕ → ℝ} {J : ℕ} {C d h s : ℝ} {z : ℂ} (hC : 0 ≤ C)
    (hU : ∀ j ≤ J, |U j| ≤ C) (hU0 : |U 0 - 1| ≤ C * d ^ 2) (hh : 0 < h) (h1 : h ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖heatPoly U J z h s - 1‖ ≤ C * d ^ 2 + J * (C * (1 + ‖z‖) ^ J) * h ^ 2 := by
  have e : heatPoly U J z h s - 1 = ((U 0 - 1 : ℝ) : ℂ) +
      ∑ j ∈ Finset.range J, (U (j + 1) : ℂ) * (z * (s * h ^ 2)) ^ (j + 1) := by
    rw [heatPoly, Finset.sum_range_succ']
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rwa [Complex.norm_real, Real.norm_eq_abs]
  · refine (norm_sum_le_of_le (n := fun _ ↦ C * (1 + ‖z‖) ^ J * h ^ 2) _ fun j hj ↦ ?_).trans_eq
      (by simp; ring)
    have hj' : j + 1 ≤ J := Finset.mem_range.1 hj
    have hzs : ‖z * (s * h ^ 2)‖ ≤ (1 + ‖z‖) * h ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs0,
        Real.norm_of_nonneg hh.le]
      calc ‖z‖ * (s * h ^ 2) ≤ (1 + ‖z‖) * (1 * h ^ 2) := by gcongr; linarith
        _ = _ := by ring
    have hw : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul (hU _ hj') ?_ (by positivity) hC
    calc ‖z * (s * h ^ 2)‖ ^ (j + 1) ≤ ((1 + ‖z‖) * h ^ 2) ^ (j + 1) := by gcongr
      _ = (1 + ‖z‖) ^ (j + 1) * (h ^ 2) ^ (j + 1) := mul_pow _ _ _
      _ ≤ (1 + ‖z‖) ^ J * (h ^ 2) ^ 1 := by
          refine mul_le_mul (pow_le_pow_right₀ hw hj') ?_ (by positivity) (by positivity)
          exact pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hh.le h1) (by omega)
      _ = _ := by rw [pow_one]

section Chart

variable {g : Metric S} {h r C : ℝ} {ψ : ℝ → ℝ} {J b : ℕ}

set_option maxHeartbeats 800000 in
/-- **The heat kernels in a chart**, in the form of an estimate at two points. Here `d` is the
distance of the points, `v` the rescaled distance of their coordinates, `P` a bound of the
rescaled coordinates and `D` the area density. -/
theorem HeatData.norm_sub_le (H : HeatData g h r C ψ J b) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {z : ℂ}
    (hz : z.re = 1 / 2) {x y : S} {v P D : ℝ} (hv : 0 ≤ v) (hP : 1 ≤ P) (hvP : v ≤ P)
    (hPh : h * P ≤ 3) (hdr : gdist g x y < r) (hD : |D| ≤ 2) (hD1 : |D - 1| ≤ C * (h * P) ^ 2)
    (hd1 : |gdist g x y - h * v| ≤ C * (h * P) ^ 2 * (h * v))
    (hd2 : |gdist g x y - h * v| ≤ 1 / 2 * (h * v)) :
    ‖(h : ℂ) ^ 2 * kerP g h (heatFn z s) x y * D - eucHeat z s (v ^ 2)‖ ≤
      (321 ^ 20 * (57 * C + 8 * C ^ 2 + 2 * J * C ^ 2) + 2 * 6 ^ 16 * C) *
        (1 + ‖z‖) ^ (J + b + 21) * (h ^ 2 * P ^ 2 * heatMaj (h ^ 2) s v) := by
  have hh := H.h_pos
  have hC1 := H.C_ge
  have hC : 0 ≤ C := by linarith
  have hn := half_le_norm hz
  have hn0 : 0 < ‖z‖ := by linarith
  have hd := gdist_nonneg g x y
  set d := gdist g x y with hddef
  set w := 1 + ‖z‖ with hwdef
  have hw : 1 ≤ w := by simp only [w]; linarith
  have hzw : ‖z‖ ≤ w := by simp only [w]; linarith
  have hs0 := hs.1
  have hM := heatMaj_nonneg (δ := v) (sq_nonneg h) hs.1.le
  set δ := d / h with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hdδ : d = h * δ := by rw [hδ]; field_simp
  have hδv : |δ - v| ≤ C * (h * P) ^ 2 * v := by
    rw [hdδ, ← mul_sub, abs_mul, abs_of_pos hh] at hd1
    refine le_of_mul_le_mul_left (hd1.trans_eq ?_) hh
    ring
  have hδv2 : |δ - v| ≤ 1 / 2 * v := by
    rw [hdδ, ← mul_sub, abs_mul, abs_of_pos hh] at hd2
    refine le_of_mul_le_mul_left (hd2.trans_eq ?_) hh
    ring
  have a1 := abs_le.1 hδv2
  have hδ2 : δ ≤ 2 * v := by linarith [a1.2]
  have hδ1 : v / 2 ≤ δ := by linarith [a1.1]
  have hdP : d ^ 2 ≤ 4 * (h * P) ^ 2 := by
    have : d ≤ 2 * (h * P) := by
      rw [hdδ]
      calc h * δ ≤ h * (2 * P) := by gcongr; linarith
        _ = _ := by ring
    calc d ^ 2 ≤ (2 * (h * P)) ^ 2 := by gcongr
      _ = _ := by ring
  have hhP : h ^ 2 ≤ (h * P) ^ 2 := by
    gcongr; exact le_mul_of_one_le_right hh.le hP
  set Q := heatPoly (fun j ↦ transportX g j x y) J z h s
  have q1 : ‖Q‖ ≤ (J + 1) * (C * w ^ J) := norm_heatPoly_le (H.U_le x y hdr) hh H.h_le hs.1.le hs.2
  have q2 : ‖Q - 1‖ ≤ C * d ^ 2 + J * (C * w ^ J) * h ^ 2 :=
    norm_heatPoly_sub_one_le hC (H.U_le x y hdr) (H.U_zero x y hdr) hh H.h_le hs.1.le hs.2
  obtain ⟨p1, p2⟩ := H.ψ_le d hd
  have hwJ : 1 ≤ w ^ J := one_le_pow₀ hw
  -- the factor of the Gaussian
  have hfac : ‖(D : ℂ) * ψ d * Q - 1‖ ≤
      (9 * C + 8 * C ^ 2 + 2 * J * C ^ 2) * w ^ J * (h * P) ^ 2 := by
    have e : (D : ℂ) * ψ d * Q - 1 =
        (D : ℂ) * ψ d * (Q - 1) + (D : ℂ) * ((ψ d - 1 : ℝ) : ℂ) + ((D - 1 : ℝ) : ℂ) := by
      push_cast; ring
    have n1 : ‖(D : ℂ) * ψ d * (Q - 1)‖ ≤ 2 * C * (C * d ^ 2 + J * (C * w ^ J) * h ^ 2) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      gcongr
    have n2 : ‖(D : ℂ) * ((ψ d - 1 : ℝ) : ℂ)‖ ≤ 2 * (C * d ^ 2) := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
    have n3 : ‖((D - 1 : ℝ) : ℂ)‖ ≤ C * (h * P) ^ 2 := by
      rwa [Complex.norm_real, Real.norm_eq_abs]
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    calc _ ≤ 2 * C * (C * (4 * (h * P) ^ 2) + J * (C * w ^ J) * (h * P) ^ 2) +
          2 * (C * (4 * (h * P) ^ 2)) + C * (h * P) ^ 2 :=
          add_le_add (add_le_add (n1.trans (by gcongr)) (n2.trans (by gcongr))) n3
      _ = ((8 * C ^ 2 + 9 * C) * 1 + 2 * J * C ^ 2 * w ^ J) * (h * P) ^ 2 := by ring
      _ ≤ ((8 * C ^ 2 + 9 * C) * w ^ J + 2 * J * C ^ 2 * w ^ J) * (h * P) ^ 2 := by gcongr
      _ = _ := by ring
  set Y := v ^ 2 / (64 * ‖z‖ ^ 2 * s) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hz' : 0 < z.re := by rw [hz]; norm_num
  have hG : s⁻¹ * Real.exp (-Y) ≤ 321 ^ 20 * w ^ 20 * heatMaj (h ^ 2) s v :=
    inv_mul_exp_le_heatMaj hz hs (sq_nonneg h) hv le_rfl
  have hv2 : (v / 2) ^ 2 ≤ δ ^ 2 := by gcongr
  have hA : ‖((D : ℂ) * ψ d * Q - 1) * eucHeat z s (δ ^ 2)‖ ≤
      (9 * C + 8 * C ^ 2 + 2 * J * C ^ 2) * w ^ J * (h * P) ^ 2 *
        (321 ^ 20 * w ^ 20 * heatMaj (h ^ 2) s v) := by
    rw [norm_mul, norm_eucHeat hz hs.1]
    refine mul_le_mul hfac (le_trans ?_ hG) (by positivity) (by positivity)
    refine mul_le_mul (heatFactor_le hz hs.1) (Real.exp_le_exp.2 (neg_le_neg ?_))
      (Real.exp_pos _).le (by positivity)
    rw [hY, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ ‖z‖ ^ 2 * s := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hv2 this, mul_nonneg (sq_nonneg v) this]
  have hB : ‖eucHeat z s (δ ^ 2) - eucHeat z s (v ^ 2)‖ ≤
      48 * C * w * (h * P) ^ 2 * (321 ^ 20 * w ^ 20 * heatMaj (h ^ 2) s v) := by
    have h1 := norm_eucHeat_sub_le hz hs.1 (m := (v / 2) ^ 2) hv2 (by nlinarith : _ ≤ v ^ 2)
    have h2 : |δ ^ 2 - v ^ 2| ≤ 3 * C * (h * P) ^ 2 * v ^ 2 := by
      rw [show δ ^ 2 - v ^ 2 = (δ - v) * (δ + v) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ + v)]
      calc |δ - v| * (δ + v) ≤ C * (h * P) ^ 2 * v * (3 * v) := by gcongr; linarith
        _ = _ := by ring
    have h3 : (v / 2) ^ 2 / (8 * ‖z‖ ^ 2 * s) = Y + Y := by rw [hY]; field_simp; ring
    have h4 : Y * Real.exp (-Y) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos Y)]
      linarith [Real.add_one_le_exp Y]
    have h5 : (4 * ‖z‖ * s)⁻¹ * v ^ 2 = 16 * ‖z‖ * Y := by rw [hY]; field_simp; ring
    rw [h3, neg_add, Real.exp_add] at h1
    calc _ ≤ _ := h1
      _ ≤ s⁻¹ * ((4 * ‖z‖ * s)⁻¹ * (Real.exp (-Y) * Real.exp (-Y))) *
          (3 * C * (h * P) ^ 2 * v ^ 2) := by
          have hf := heatFactor_le hz hs.1
          exact mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity)) h2 (abs_nonneg _)
            (by positivity)
      _ = 3 * C * (h * P) ^ 2 * (s⁻¹ * Real.exp (-Y)) * Real.exp (-Y) *
          ((4 * ‖z‖ * s)⁻¹ * v ^ 2) := by ring
      _ = 48 * C * ‖z‖ * (h * P) ^ 2 * (s⁻¹ * Real.exp (-Y)) * (Y * Real.exp (-Y)) := by
          rw [h5]; ring
      _ ≤ 48 * C * w * (h * P) ^ 2 * (321 ^ 20 * w ^ 20 * heatMaj (h ^ 2) s v) * 1 := by gcongr
      _ = _ := mul_one _
  have hR : ‖(h : ℂ) ^ 2 * remainderKernel g h (heatFn z s) ψ J x y * D‖ ≤
      2 * 6 ^ 16 * C * w ^ b * ((h * P) ^ 2 * heatMaj (h ^ 2) s v) := by
    have k1 := H.rem s hs z hz x y
    have k2 := pow_twenty_le (D := 6) hh hv (by nlinarith)
    have k3 : ((1 + v) ^ 16)⁻¹ * h ^ 2 ≤ heatMaj (h ^ 2) s v := by
      unfold heatMaj heatProf
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    have k4 : ‖(h : ℂ) ^ 2‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
      exact pow_le_one₀ hh.le H.h_le
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ 1 * (C * h ^ 20 * w ^ b) * 2 := by gcongr
      _ ≤ 1 * (C * (6 ^ 16 * heatMaj (h ^ 2) s v * (h * P) ^ 2) * w ^ b) * 2 := by
          gcongr
          exact k2.trans (by gcongr)
      _ = _ := by ring
  have e : (h : ℂ) ^ 2 * kerP g h (heatFn z s) x y * D - eucHeat z s (v ^ 2) =
      ((D : ℂ) * ψ d * Q - 1) * eucHeat z s (δ ^ 2) +
        (eucHeat z s (δ ^ 2) - eucHeat z s (v ^ 2)) +
        (h : ℂ) ^ 2 * remainderKernel g h (heatFn z s) ψ J x y * D := by
    have h1 := H.sq_mul_approx hs.1 hz x y
    simp only [remainderKernel]
    linear_combination (D : ℂ) * h1
  rw [e]
  refine (norm_add₃_le.trans (add_le_add (add_le_add hA hB) hR)).trans ?_
  have e1 : w ^ J * w ^ 20 ≤ w ^ (J + b + 21) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hw (by omega)
  have e2 : w * w ^ 20 ≤ w ^ (J + b + 21) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hw (by omega)
  have e3 : w ^ b ≤ w ^ (J + b + 21) := pow_le_pow_right₀ hw (by omega)
  have hN : 0 ≤ (h * P) ^ 2 * heatMaj (h ^ 2) s v := by positivity
  calc _ = 321 ^ 20 * (9 * C + 8 * C ^ 2 + 2 * J * C ^ 2) * (w ^ J * w ^ 20) *
          ((h * P) ^ 2 * heatMaj (h ^ 2) s v) +
        321 ^ 20 * (48 * C) * (w * w ^ 20) * ((h * P) ^ 2 * heatMaj (h ^ 2) s v) +
        2 * 6 ^ 16 * C * w ^ b * ((h * P) ^ 2 * heatMaj (h ^ 2) s v) := by ring
    _ ≤ 321 ^ 20 * (9 * C + 8 * C ^ 2 + 2 * J * C ^ 2) * w ^ (J + b + 21) *
          ((h * P) ^ 2 * heatMaj (h ^ 2) s v) +
        321 ^ 20 * (48 * C) * w ^ (J + b + 21) * ((h * P) ^ 2 * heatMaj (h ^ 2) s v) +
        2 * 6 ^ 16 * C * w ^ (J + b + 21) * ((h * P) ^ 2 * heatMaj (h ^ 2) s v) := by gcongr
    _ = _ := by ring

end Chart

end HearSurface
