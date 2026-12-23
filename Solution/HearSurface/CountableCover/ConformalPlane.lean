module

public import Solution.HearSurface.Basic
public import TauCeti.Analysis.Complex.Beltrami.Isothermal

/-!
# Conformal maps of planar domains are smooth

A map `f` of class `C¹` between planar domains with smooth Riemannian metrics `g₁` and `g₂` is
*conformal* if `f^*g₂ = ρ g₁` with a positive function `ρ`. A conformal map is smooth
(`contDiffAt_of_conformal`).

A metric `g` determines the rotation `J_g` by a right angle (`rotation`). The differential of a
conformal map carries `J_{g₁}` to `J_{g₂}` or to `-J_{g₂}`, by the sign of its determinant
(`rotation_comp_of_conformal`). In smooth isothermal coordinates for `J_{g₁}` and `±J_{g₂}` the
map is therefore holomorphic.
-/

@[expose] public noncomputable section

namespace HearSurface

open Complex Topology Filter Set
open scoped ContDiff

/-- The determinant of a bilinear form on `ℂ` in the basis `1, i`. -/
def gramDet (g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ℝ := g 1 1 * g I I - g 1 I ^ 2

/-- The rotation by a right angle for a bilinear form `g` on `ℂ`: the endomorphism
`(det g)^{-1/2} Ω g` with `Ω` the rotation by a right angle for the standard form. -/
def rotation (g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℂ :=
  (√(gramDet g))⁻¹ • (reCLM.smulRight ((-g 1 I : ℝ) + (g 1 1 : ℝ) * I : ℂ) +
    imCLM.smulRight ((-g I I : ℝ) + (g 1 I : ℝ) * I : ℂ))

theorem rotation_apply_re (g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (v : ℂ) :
    (rotation g v).re = (√(gramDet g))⁻¹ * (-g 1 I * v.re - g I I * v.im) := by
  simp [rotation]
  ring

theorem rotation_apply_im (g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (v : ℂ) :
    (rotation g v).im = (√(gramDet g))⁻¹ * (g 1 1 * v.re + g 1 I * v.im) := by
  simp [rotation]
  ring

theorem rotation_rotation {g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hg : 0 < gramDet g) (v : ℂ) :
    rotation g (rotation g v) = -v := by
  have hs : (√(gramDet g))⁻¹ * (√(gramDet g))⁻¹ * (g 1 1 * g I I - g 1 I ^ 2) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hg.le]
    exact inv_mul_cancel₀ hg.ne'
  apply Complex.ext
  · rw [rotation_apply_re, rotation_apply_re, rotation_apply_im, neg_re]
    linear_combination (-v.re) * hs
  · rw [rotation_apply_im, rotation_apply_re, rotation_apply_im, neg_im]
    linear_combination (-v.im) * hs

/-- A real bilinear form on `ℂ` in coordinates. -/
theorem bilin_apply (g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (v w : ℂ) :
    g v w = v.re * w.re * g 1 1 + v.re * w.im * g 1 I + v.im * w.re * g I 1 +
      v.im * w.im * g I I := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  have hw : w = w.re • (1 : ℂ) + w.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv, hw]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul]
  ring

/-- The Gram determinant of a positive definite symmetric form is positive. -/
theorem gramDet_pos {g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hs : g I 1 = g 1 I) (hp : ∀ v, v ≠ 0 → 0 < g v v) :
    0 < gramDet g := by
  have h1 : 0 < g 1 1 := hp 1 one_ne_zero
  have h2 := hp ((-g 1 I : ℝ) + (g 1 1 : ℝ) * I : ℂ) (fun h ↦ by
    have := congrArg Complex.im h
    simp at this
    exact h1.ne' this)
  rw [bilin_apply, hs] at h2
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at h2
  have h3 : 0 < g 1 1 * gramDet g := by
    rw [gramDet]
    linarith
  exact (mul_pos_iff_of_pos_left h1).1 h3

/-- The determinant of a real linear endomorphism of `ℂ` in the basis `1, i`. -/
def planeDet (T : ℂ →L[ℝ] ℂ) : ℝ := (T 1).re * (T I).im - (T I).re * (T 1).im

/-- **The differential of a conformal map commutes with the rotations up to sign.** -/
theorem rotation_comp_of_conformal {g₁ g₂ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hs₂ : g₂ I 1 = g₂ 1 I)
    (h₁ : 0 < gramDet g₁) (h₂ : 0 < gramDet g₂) {T : ℂ →L[ℝ] ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hT : ∀ v w, g₂ (T v) (T w) = ρ * g₁ v w) :
    planeDet T ≠ 0 ∧ ∀ v, T (rotation g₁ v) =
      (if 0 < planeDet T then (1 : ℝ) else -1) • rotation g₂ (T v) := by
  have e1 := hT 1 1
  have e2 := hT 1 I
  have e3 := hT I I
  rw [bilin_apply, hs₂] at e1 e2 e3
  set p := (T 1).re
  set r := (T 1).im
  set q := (T I).re
  set s := (T I).im
  set d := planeDet T with hd
  have hd' : d = p * s - q * r := rfl
  have hdet : ρ ^ 2 * gramDet g₁ = d ^ 2 * gramDet g₂ := by
    have : ρ ^ 2 * gramDet g₁ = (ρ * g₁ 1 1) * (ρ * g₁ I I) - (ρ * g₁ 1 I) ^ 2 := by
      rw [gramDet]; ring
    rw [this, ← e1, ← e2, ← e3, hd', gramDet]
    ring
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0] at hdet
    have : 0 < ρ ^ 2 * gramDet g₁ := by positivity
    rw [hdet] at this
    simp at this
  refine ⟨hd0, ?_⟩
  set σ : ℝ := if 0 < d then 1 else -1 with hσ
  have hσd : 0 < σ * d := by
    rw [hσ]
    split_ifs with h
    · rwa [one_mul]
    · rcases lt_or_gt_of_ne hd0 with h' | h'
      · linarith
      · exact absurd h' h
  have hσ2 : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  set s₁ := √(gramDet g₁) with hs1
  set s₂ := √(gramDet g₂) with hs2
  have h1p : 0 < s₁ := Real.sqrt_pos.2 h₁
  have h2p : 0 < s₂ := Real.sqrt_pos.2 h₂
  have hroot : ρ * s₁ = σ * d * s₂ := by
    have h3 : (ρ * s₁) ^ 2 = (σ * d * s₂) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hs1, hs2, Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le, hdet,
        pow_two σ, hσ2, one_mul]
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h3
  -- the scalar identity `s₁⁻¹ = σ d s₂⁻¹ … ` in the form used below
  have hkey : ∀ x y : ℝ, ρ * x = d * y → s₁⁻¹ * x = σ * (s₂⁻¹ * y) := by
    intro x y hxy
    have h4 : s₂ * x * (σ * d) = σ * s₁ * y * (σ * d) := by
      calc s₂ * x * (σ * d) = (σ * d * s₂) * x := by ring
        _ = s₁ * (ρ * x) := by rw [← hroot]; ring
        _ = s₁ * (d * y) := by rw [hxy]
        _ = (σ * σ) * (s₁ * (d * y)) := by rw [hσ2, one_mul]
        _ = _ := by ring
    have h5 := mul_right_cancel₀ hσd.ne' h4
    field_simp
    linarith
  intro v
  have hTv : ∀ v : ℂ, (T v).re = v.re * p + v.im * q ∧ (T v).im = v.re * r + v.im * s := by
    intro v
    have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    simp [p, q, r, s]
  apply Complex.ext
  · rw [(hTv _).1, rotation_apply_re, rotation_apply_im, real_smul, re_ofReal_mul,
      rotation_apply_re, (hTv v).1, (hTv v).2]
    have := hkey ((-g₁ 1 I * v.re - g₁ I I * v.im) * p + (g₁ 1 1 * v.re + g₁ 1 I * v.im) * q)
      (-g₂ 1 I * (v.re * p + v.im * q) - g₂ I I * (v.re * r + v.im * s)) (by
        rw [hd']
        linear_combination (v.re * p - v.im * q) * e2 + v.im * p * e3 - v.re * q * e1)
    linear_combination this
  · rw [(hTv _).2, rotation_apply_re, rotation_apply_im, real_smul, im_ofReal_mul,
      rotation_apply_im, (hTv v).1, (hTv v).2]
    have := hkey ((-g₁ 1 I * v.re - g₁ I I * v.im) * r + (g₁ 1 1 * v.re + g₁ 1 I * v.im) * s)
      (g₂ 1 1 * (v.re * p + v.im * q) + g₂ 1 I * (v.re * r + v.im * s)) (by
        rw [hd']
        linear_combination (v.re * r - v.im * s) * e2 + v.im * r * e3 - v.re * s * e1)
    linear_combination this

/-- The rotations of a smooth field of positive definite forms are smooth. -/
theorem contDiffOn_rotation {g : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {U : Set ℂ} (hg : ContDiffOn ℝ ∞ g U)
    (hpos : ∀ z ∈ U, 0 < gramDet (g z)) : ContDiffOn ℝ ∞ (fun z ↦ rotation (g z)) U := by
  have hc : ∀ v w : ℂ, ContDiffOn ℝ ∞ (fun z ↦ g z v w) U := fun v w ↦
    (hg.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hd : ContDiffOn ℝ ∞ (fun z ↦ gramDet (g z)) U := by
    unfold gramDet
    exact ((hc 1 1).mul (hc I I)).sub ((hc 1 I).pow 2)
  have hr : ContDiffOn ℝ ∞ (fun z ↦ (√(gramDet (g z)))⁻¹) U :=
    (hd.sqrt fun z hz ↦ (hpos z hz).ne').inv fun z hz ↦ (Real.sqrt_pos.2 (hpos z hz)).ne'
  have ho : ∀ v w : ℂ, ContDiffOn ℝ ∞ (fun z ↦ ((g z v w : ℝ) : ℂ)) U := fun v w ↦
    ofRealCLM.contDiff.comp_contDiffOn (hc v w)
  unfold rotation
  refine hr.smul (ContDiffOn.add ?_ ?_)
  · refine contDiffOn_const.smulRight ?_
    refine ContDiffOn.add ?_ ((ho 1 1).mul contDiffOn_const)
    simpa using (ho 1 I).neg
  · refine contDiffOn_const.smulRight ?_
    refine ContDiffOn.add ?_ ((ho 1 I).mul contDiffOn_const)
    simpa using (ho I I).neg

/-- **Conformal maps between planar domains with smooth metrics are smooth.** -/
theorem contDiffAt_of_conformal {g₁ g₂ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {U V : Set ℂ} (hU : IsOpen U)
    (hV : IsOpen V) (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hg₂ : ContDiffOn ℝ ∞ g₂ V)
    (hs₁ : ∀ z ∈ U, g₁ z I 1 = g₁ z 1 I) (hs₂ : ∀ z ∈ V, g₂ z I 1 = g₂ z 1 I)
    (hp₁ : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g₁ z v v) (hp₂ : ∀ z ∈ V, ∀ v, v ≠ 0 → 0 < g₂ z v v)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f U) (hfV : MapsTo f U V) {ρ : ℂ → ℝ}
    (hρ : ∀ z ∈ U, 0 < ρ z)
    (hconf : ∀ z ∈ U, ∀ v w, g₂ (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) = ρ z * g₁ z v w)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) : ContDiffAt ℝ ∞ f z₀ := by
  have hd₁ : ∀ z ∈ U, 0 < gramDet (g₁ z) := fun z hz ↦ gramDet_pos (hs₁ z hz) (hp₁ z hz)
  have hd₂ : ∀ z ∈ V, 0 < gramDet (g₂ z) := fun z hz ↦ gramDet_pos (hs₂ z hz) (hp₂ z hz)
  have hdf : ContinuousOn (fun z ↦ fderiv ℝ f z) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdet : ContinuousOn (fun z ↦ planeDet (fderiv ℝ f z)) U := by
    have h1 : ∀ v : ℂ, ContinuousOn (fun z ↦ fderiv ℝ f z v) U := fun v ↦
      hdf.clm_apply continuousOn_const
    unfold planeDet
    exact ((continuous_re.comp_continuousOn (h1 1)).mul
      (continuous_im.comp_continuousOn (h1 I))).sub
      ((continuous_re.comp_continuousOn (h1 I)).mul (continuous_im.comp_continuousOn (h1 1)))
  have hkey := fun z (hz : z ∈ U) ↦ rotation_comp_of_conformal (hs₂ _ (hfV hz)) (hd₁ z hz)
    (hd₂ _ (hfV hz)) (hρ z hz) (hconf z hz)
  -- the sign of the determinant near `z₀`
  set σ : ℝ := if 0 < planeDet (fderiv ℝ f z₀) then 1 else -1 with hσ
  have hσ2 : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hsign : ∀ᶠ z in 𝓝 z₀, (if 0 < planeDet (fderiv ℝ f z) then (1 : ℝ) else -1) = σ := by
    have hc := (hdet.continuousAt (hU.mem_nhds hz₀))
    rcases lt_or_gt_of_ne (hkey z₀ hz₀).1 with h | h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with z hz
      rw [hσ, ite_eq_right (not_lt.2 hz.le), ite_eq_right (not_lt.2 h.le)]
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with z hz
      rw [hσ, ite_eq_left hz, ite_eq_left h]
  -- isothermal charts for the two rotations
  obtain ⟨e₁, hz1, -, hU1, he1, he1s, hl1⟩ := TauCeti.Beltrami.exists_centered_smooth_isothermal_chart
    (contDiffOn_rotation hg₁ hd₁) hU hz₀ fun z hz v ↦ rotation_rotation (hd₁ z hz) v
  obtain ⟨e₂, hz2, -, hV2, he2, he2s, hl2⟩ := TauCeti.Beltrami.exists_centered_smooth_isothermal_chart
    (J := fun z ↦ σ • rotation (g₂ z)) ((contDiffOn_rotation hg₂ hd₂).const_smul σ) hV
    (hfV hz₀) fun z hz v ↦ by
      rw [_root_.smul_apply, _root_.smul_apply, map_smul, smul_smul, hσ2,
        one_smul, rotation_rotation (hd₂ z hz)]
  -- the map in isothermal coordinates is holomorphic
  set h : ℂ → ℂ := e₂ ∘ f ∘ e₁.symm
  have hfc : ContinuousAt f z₀ := hf.continuousOn.continuousAt (hU.mem_nhds hz₀)
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ e₁.source ∧ f z ∈ e₂.source ∧
      (if 0 < planeDet (fderiv ℝ f z) then (1 : ℝ) else -1) = σ :=
    (show ∀ᶠ z in 𝓝 z₀, z ∈ e₁.source from e₁.open_source.mem_nhds hz1).and ((hfc.eventually (e₂.open_source.mem_nhds hz2)).and hsign)
  have hhol : ∀ᶠ w in 𝓝 (e₁ z₀), DifferentiableAt ℂ h w := by
    have h1 := (e₁.symm.continuousAt (e₁.map_source hz1)).eventually
      (by rw [e₁.left_inv hz1]; exact hev)
    filter_upwards [h1, e₁.open_target.mem_nhds (e₁.map_source hz1)] with w ⟨hw1, hw2, hw3⟩ hwt
    set z := e₁.symm w
    have hzU : z ∈ U := hU1 hw1
    have d1 : HasFDerivAt f (fderiv ℝ f z) z :=
      ((hf.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero).hasFDerivAt
    have d2 : HasFDerivAt e₂ (fderiv ℝ e₂ (f z)) (f z) :=
      ((he2.contDiffAt (e₂.open_source.mem_nhds hw2)).differentiableAt (by simp)).hasFDerivAt
    have d3 : HasFDerivAt e₁ (fderiv ℝ e₁ z) z :=
      ((he1.contDiffAt (e₁.open_source.mem_nhds hw1)).differentiableAt (by simp)).hasFDerivAt
    have d4 : HasFDerivAt e₁.symm (fderiv ℝ e₁.symm w) w :=
      ((he1s.contDiffAt (e₁.open_target.mem_nhds hwt)).differentiableAt (by simp)).hasFDerivAt
    have hD : HasFDerivAt h ((fderiv ℝ e₂ (f z)).comp ((fderiv ℝ f z).comp (fderiv ℝ e₁.symm w)))
        w := d2.comp w (d1.comp w d4)
    -- the inverse of the first chart carries `i` to the rotation
    have hinv1 : (fderiv ℝ e₁.symm w).comp (fderiv ℝ e₁ z) = ContinuousLinearMap.id ℝ ℂ := by
      have h5 : HasFDerivAt (e₁.symm ∘ e₁) ((fderiv ℝ e₁.symm w).comp (fderiv ℝ e₁ z)) z := by
        have h6 : e₁ z = w := e₁.right_inv hwt
        exact HasFDerivAt.comp z (by rw [h6]; exact d4) d3
      refine h5.unique ((hasFDerivAt_id z).congr_of_eventuallyEq ?_)
      filter_upwards [e₁.open_source.mem_nhds hw1] with x hx
      exact e₁.left_inv hx
    have hinv2 : (fderiv ℝ e₁ z).comp (fderiv ℝ e₁.symm w) = ContinuousLinearMap.id ℝ ℂ := by
      have h5 : HasFDerivAt (e₁ ∘ e₁.symm) ((fderiv ℝ e₁ z).comp (fderiv ℝ e₁.symm w)) w :=
        d3.comp w d4
      refine h5.unique ((hasFDerivAt_id w).congr_of_eventuallyEq ?_)
      filter_upwards [e₁.open_target.mem_nhds hwt] with x hx
      exact e₁.right_inv hx
    have hI : ∀ v, fderiv ℝ e₁.symm w (I * v) = rotation (g₁ z) (fderiv ℝ e₁.symm w v) := by
      intro v
      have h7 := hl1 z hw1 (fderiv ℝ e₁.symm w v)
      have h8 : fderiv ℝ e₁ z (fderiv ℝ e₁.symm w v) = v := DFunLike.congr_fun hinv2 v
      rw [h8] at h7
      rw [← h7]
      exact DFunLike.congr_fun hinv1 _
    refine (hD.complexOfReal_hasFDerivAt ?_).differentiableAt
    have h9 := (hkey z hzU).2 (fderiv ℝ e₁.symm w 1)
    rw [hw3] at h9
    have h10 := hl2 (f z) hw2 (fderiv ℝ f z (fderiv ℝ e₁.symm w 1))
    rw [_root_.smul_apply, ← h9, ← hI, mul_one] at h10
    exact h10
  have hsm : ContDiffAt ℝ ∞ h (e₁ z₀) := by
    obtain ⟨W, hW, hWo, hzW⟩ := eventually_nhds_iff.1 hhol
    have : DifferentiableOn ℂ h W := fun w hw ↦ (hW w hw).differentiableWithinAt
    exact ((this.contDiffOn hWo).restrict_scalars ℝ).contDiffAt (hWo.mem_nhds hzW)
  -- back to `f`
  have hcomp : ContDiffAt ℝ ∞ (e₂.symm ∘ h ∘ e₁) z₀ := by
    have h1 : ContDiffAt ℝ ∞ e₂.symm (h (e₁ z₀)) := by
      have : h (e₁ z₀) = e₂ (f z₀) := by simp only [h, Function.comp_apply, e₁.left_inv hz1]
      rw [this]
      exact he2s.contDiffAt (e₂.open_target.mem_nhds (e₂.map_source hz2))
    exact h1.comp z₀ (hsm.comp z₀ (he1.contDiffAt (e₁.open_source.mem_nhds hz1)))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hev] with z ⟨h1, h2, _⟩
  simp only [h, Function.comp_apply, e₁.left_inv h1, e₂.left_inv h2]

end HearSurface
