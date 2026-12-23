module

public import Solution.HearSurface.HeatInvariants.JetRecursion
public import Solution.HearSurface.HeatInvariants.Variation
public import Solution.HearSurface.Kernels.TransportBounds
public import Solution.HearSurface.PertSobolev
public import Solution.HearSurface.Kernels

/-!
# The transport equations in a chart

Let `b` be a metric and `ρ` a smooth positive function on `Y`, and let `x₀` be a point. The squared
distance and the transport coefficients of `ρ b`, read in the chart at `x₀`, satisfy the equations
of a `TransportData`. The gradient terms come from the formula for the Laplacian of `u |log_y|²`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open TauCeti.Manifold
open scoped Manifold ContDiff TauCeti.MetricCInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- The coefficients of the inverse metric and of the metric are inverse to each other. -/
theorem invPair_lapCoeff2 (b : Metric Y) (x₀ : Y) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    InvPair (fun i j ↦ lapCoeff2 b x₀ i j z) (fun i j ↦ metricCoeff b x₀ i j z) := by
  set A := chartG b x₀ z with hA
  have hinv := isInvertible_chartG b x₀ hz
  have hsym := chartG_symm b x₀ hz
  have hG : ∀ i j, metricCoeff b x₀ i j z = A (eb i) (eb j) := fun i j ↦ by
    simp [metricCoeff, hA]
  have h1 : ∀ j l, ∑ i, lapCoeff2 b x₀ i j z * A (eb i) (eb l) = if l = j then 1 else 0 := by
    intro j l
    set v := A.inverse (EuclideanSpace.proj j : E2 →L[ℝ] ℝ) with hv
    have h2 : A v = EuclideanSpace.proj j := hinv.self_apply_inverse _
    have h3 : v = ∑ i, v i • (eb i : E2) := by
      ext k; fin_cases k <;> simp [Fin.sum_univ_two]
    have h4 : A v (eb l) = ∑ i, v i * A (eb i) (eb l) := by
      conv_lhs => rw [h3]
      simp [Fin.sum_univ_two]
    rw [h2] at h4
    refine h4.symm.trans ?_
    fin_cases j <;> fin_cases l <;> simp
  have s01 : A (eb 0) (eb 1) = A (eb 1) (eb 0) := hsym _ _
  have e00 := h1 0 0
  have e01 := h1 0 1
  have e10 := h1 1 0
  have e11 := h1 1 1
  simp only [Fin.sum_univ_two, ← s01] at e00 e01 e10 e11
  simp only [if_true, one_ne_zero, zero_ne_one, if_false] at e00 e01 e10 e11
  have sB : lapCoeff2 b x₀ 0 1 z = lapCoeff2 b x₀ 1 0 z := by
    linear_combination (lapCoeff2 b x₀ 0 1 z) * (-e00) + (lapCoeff2 b x₀ 1 1 z) * (-e01) +
      (lapCoeff2 b x₀ 0 0 z) * e10 + (lapCoeff2 b x₀ 1 0 z) * e11
  refine ⟨sB, by rw [hG, hG, s01], ?_, ?_, ?_, ?_⟩ <;> simp only [hG]
  · rw [sB]; exact e00
  · rw [sB]; exact e01
  · exact e10
  · exact e11

variable (b : Metric Y) (ρ : C^∞⟮𝓡 2, Y; ℝ⟯) (hρ : ∀ y, 0 < ρ y) (x₀ : Y)

/-- A function on `Y` in the chart at `x₀`. -/
def rd (f : Y → ℝ) (z : E2) : ℝ := f ((extChartAt (𝓡 2) x₀).symm z)

theorem contDiffAt_rd (f : C^∞⟮𝓡 2, Y; ℝ⟯) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    ContDiffAt ℝ ∞ (rd x₀ f) z := by
  rw [← contMDiffAt_iff_contDiffAt]
  exact f.contMDiff.contMDiffAt.comp z ((contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞)
    x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz))

/-- The Laplacian of `ρ b` in the chart at `x₀`. -/
def opL (f : E2 → ℝ) (z : E2) : ℝ :=
  ∑ i, ∑ j, (rd x₀ ρ z)⁻¹ * lapCoeff2 b x₀ i j z * pdl [i, j] f z +
    ∑ i, (rd x₀ ρ z)⁻¹ * lapCoeff1 b x₀ i z * pdl [i] f z

variable {b ρ hρ} {g : Metric Y} (hg : g = b.rescale ρ ρ.contMDiff hρ)
include hg

/-- **The Laplacian of `ρ b` in a chart.** -/
theorem laplaceBeltrami_rescale_ptC {F : WithMetric g → ℝ} {W : Set (WithMetric g)} (hW : IsOpen W)
    (hF : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ F W) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (hy : ptC g x₀ z ∈ W) :
    laplaceBeltrami (𝓡 2) F (ptC g x₀ z) = opL b ρ x₀ (F ∘ ptC g x₀) z := by
  obtain ⟨F', hF', he⟩ := exists_contMDiff_eventuallyEq g hW hF hy
  have h1 := laplaceBeltrami_congr_of_eventuallyEq (𝓡 2)
    ((hF.contMDiffAt (hW.mem_nhds hy)).of_le (by simp)) he
  set f : C^∞⟮𝓡 2, Y; ℝ⟯ := ⟨fun y ↦ F' (toW g y), hF'.comp WithMetric.contMDiff_toWithMetric⟩
  have h2 : lapAt g f ((extChartAt (𝓡 2) x₀).symm z) = opL b ρ x₀ (rd x₀ f) z := by
    have h0 : ∀ y, lapY g f y = (ρ y)⁻¹ * lapY b f y := fun y ↦ by
      rw [hg]; exact lapY_rescale b ρ.contMDiff hρ f y
    rw [← lapY_apply, h0, lapY_apply, lapAt_extChartAt_symm b x₀ f hz,
      opL, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc]
      congr 2
      have h3 : DifferentiableAt ℝ (fderiv ℝ (rd x₀ f)) z :=
        ((contDiffAt_rd x₀ f hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
      show _ = fderiv ℝ (fun x ↦ fderiv ℝ (rd x₀ f) x (eb j)) z (eb i)
      rw [fderiv_clm_apply h3 (differentiableAt_const _)]
      simp
      rfl
    · exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
  have h3 : F ∘ ptC g x₀ =ᶠ[𝓝 z] rd x₀ f := by
    filter_upwards [(contMDiffAt_ptC g x₀ hz).continuousAt.eventually he] with w hw
    change F (ptC g x₀ w) = _
    rw [hw, ptC_eq]
    rfl
  have h4 : ∀ l, pdl l (F ∘ ptC g x₀) z = pdl l (rd x₀ f) z := fun l ↦ (pd_congr h3 l).self_of_nhds
  have h5 : opL b ρ x₀ (F ∘ ptC g x₀) z = opL b ρ x₀ (rd x₀ f) z := by simp only [opL, h4]
  rw [h1, h5, ptC_eq]
  exact h2

omit hg in
/-- The Laplacian of `u |log_y|²`. -/
theorem laplaceBeltrami_mul_norm_normalLog_sq {x y : WithMetric g} (hx : (x, y) ∈ nearDiag g)
    {u : WithMetric g → ℝ} (hu : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 u x) :
    laplaceBeltrami (𝓡 2) (fun x' ↦ u x' * ‖normalLog g y x'‖ ^ 2) x =
      ‖normalLog g y x‖ ^ 2 * laplaceBeltrami (𝓡 2) u x + 4 * radialDeriv g y u x +
        u x * (4 + radialLogDensity g y x) := by
  have h := negLapC_mul_comp_norm_normalLog_sq hx hu (Φ := fun r : ℝ ↦ (r : ℂ))
    Complex.ofRealCLM.contDiff
  have h1 : deriv (fun r : ℝ ↦ (r : ℂ)) = fun _ ↦ 1 := funext fun r ↦
    (hasDerivAt_id r).ofReal_comp.deriv.trans (by simp)
  have h2 := congrArg Complex.re h
  simp only [h1, deriv_const', negLapC, negLapAt] at h2
  simp only [← Complex.ofReal_mul, Complex.ofReal_re] at h2
  norm_num [← Complex.ofReal_mul, -Complex.ofReal_mul] at h2
  linarith

/-- The squared distance in the chart. -/
def phC (g : Metric Y) (x₀ : Y) (w z : E2) : ℝ := ‖normalLog g (ptC g x₀ w) (ptC g x₀ z)‖ ^ 2

variable {x₀} {w : E2} (hw : w ∈ (extChartAt (𝓡 2) x₀).target)
include hw

omit hg in
theorem eventually_nearDiag (g : Metric Y) : ∀ᶠ z in 𝓝 w, z ∈ (extChartAt (𝓡 2) x₀).target ∧
    (ptC g x₀ z, ptC g x₀ w) ∈ nearDiag g := by
  have h1 : ContinuousAt (fun z ↦ (ptC g x₀ z, ptC g x₀ w)) w :=
    (contMDiffAt_ptC g x₀ hw).continuousAt.prodMk continuousAt_const
  have h2 : (ptC g x₀ w, ptC g x₀ w) ∈ nearDiag g := by
    simp only [nearDiag, mem_ofPred_eq, gdist_self]
    exact injRad_pos g
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hw,
    h1.eventually ((isOpen_nearDiag g).mem_nhds h2)] with z h3 h4 using ⟨h3, h4⟩

omit hg hw in
theorem contDiffAt_comp_ptC {F : WithMetric g → ℝ} {W : Set (WithMetric g)} (hW : IsOpen W)
    (hF : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ F W) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (hy : ptC g x₀ z ∈ W) : ContDiffAt ℝ ∞ (F ∘ ptC g x₀) z := by
  rw [← contMDiffAt_iff_contDiffAt]
  exact (hF.contMDiffAt (hW.mem_nhds hy)).comp z (contMDiffAt_ptC g x₀ hz)

omit hg hw in
theorem isOpen_near (y : WithMetric g) : IsOpen {x : WithMetric g | (x, y) ∈ nearDiag g} :=
  (isOpen_nearDiag g).preimage (Continuous.prodMk_left _)

omit hg hw in
theorem sm_comp_ptC {F : WithMetric g → ℝ} {W : Set (WithMetric g)} (hW : IsOpen W)
    (hF : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ F W) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (hy : ptC g x₀ z ∈ W) : Sm (F ∘ ptC g x₀) z := by
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz,
    (contMDiffAt_ptC g x₀ hz).continuousAt.eventually (hW.mem_nhds hy)] with y h1 h2
  exact contDiffAt_comp_ptC hW hF h1 h2

omit hg hw in
theorem opL_mul {f h : E2 → ℝ} {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (hsf : Sm f z) (hsh : Sm h z) :
    opL b ρ x₀ (fun y ↦ f y * h y) z = f z * opL b ρ x₀ h z + h z * opL b ρ x₀ f z +
      2 * ∑ i, ∑ j, (rd x₀ ρ z)⁻¹ * lapCoeff2 b x₀ i j z * pdl [i] h z * pdl [j] f z := by
  have hf := hsf.at
  have hh := hsh.at
  have h1 : ∀ i, pdl [i] (fun y ↦ f y * h y) z = pdl [i] f z * h z + f z * pdl [i] h z := fun i ↦
    pd1_mul i hf hh
  have h2 : ∀ i j, pdl [i, j] (fun y ↦ f y * h y) z = pdl [i, j] f z * h z +
      pdl [j] f z * pdl [i] h z + (pdl [i] f z * pdl [j] h z + f z * pdl [i, j] h z) := fun i j ↦ by
    have h3 : pdl [j] (fun y ↦ f y * h y) =ᶠ[𝓝 z] fun y ↦ pdl [j] f y * h y + f y * pdl [j] h y := by
      filter_upwards [hsf, hsh] with y h4 h5 using pd1_mul j h4 h5
    have hfj := contDiffAt_pd hf [j]
    have hhj := contDiffAt_pd hh [j]
    rw [pd_cons i [j], (pd_congr h3 [i]).self_of_nhds, pd1_add i (hfj.mul hh) (hf.mul hhj),
      pd1_mul i hfj hh, pd1_mul i hf hhj]
    rfl
  have hs := (invPair_lapCoeff2 b x₀ hz).symB
  simp only [opL, Fin.sum_univ_two, h1, h2, hs]
  ring

/-- **The gradient term of the transport equations.** -/
theorem radialDeriv_ptC {u : WithMetric g → ℝ} {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (hzw : (ptC g x₀ z, ptC g x₀ w) ∈ nearDiag g)
    (hu : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ u {x | (x, ptC g x₀ w) ∈ nearDiag g}) :
    radialDeriv g (ptC g x₀ w) u (ptC g x₀ z) = 1 / 2 * ∑ i, ∑ j,
        (rd x₀ ρ z)⁻¹ * lapCoeff2 b x₀ i j z * pdl [i] (phC g x₀ w) z * pdl [j] (u ∘ ptC g x₀) z ∧
      1 / 4 * opL b ρ x₀ (phC g x₀ w) z = 1 +
        1 / 4 * radialLogDensity g (ptC g x₀ w) (ptC g x₀ z) := by
  have hW := isOpen_near (g := g) (ptC g x₀ w)
  have hΦ := contMDiffOn_norm_normalLog_sq g (ptC g x₀ w)
  have hu' := (hu.contMDiffAt (hW.mem_nhds hzw)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have e1 := laplaceBeltrami_mul_norm_normalLog_sq hzw hu'
  have e2 := laplaceBeltrami_mul_norm_normalLog_sq hzw
    (u := fun _ ↦ (1 : ℝ)) contMDiffAt_const
  have hm1 : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (fun x' ↦ u x' * ‖normalLog g (ptC g x₀ w) x'‖ ^ 2)
      {x | (x, ptC g x₀ w) ∈ nearDiag g} := hu.mul hΦ
  have hm2 : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (fun x' ↦ (1 : ℝ) * ‖normalLog g (ptC g x₀ w) x'‖ ^ 2)
      {x | (x, ptC g x₀ w) ∈ nearDiag g} := contMDiffOn_const.mul hΦ
  rw [laplaceBeltrami_rescale_ptC x₀ hg hW hm1 hz hzw,
    laplaceBeltrami_rescale_ptC x₀ hg hW hu hz hzw] at e1
  rw [laplaceBeltrami_rescale_ptC x₀ hg hW hm2 hz hzw,
    laplaceBeltrami_rescale_ptC x₀ hg hW contMDiffOn_const hz hzw] at e2
  have c1 := sm_comp_ptC hW hu hz hzw
  have c2 : Sm (phC g x₀ w) z := sm_comp_ptC hW hΦ hz hzw
  have e3 := opL_mul (b := b) (ρ := ρ) hz c1 c2
  have e4 : opL b ρ x₀ ((fun _ ↦ (1 : ℝ)) ∘ ptC g x₀) z = 0 := by
    have h1 : ∀ i, pdl [i] ((fun _ ↦ (1 : ℝ)) ∘ ptC g x₀) = fun _ ↦ 0 := fun i ↦
      funext fun y ↦ pd1_const i 1
    have h2 : ∀ i j, pdl [i, j] ((fun _ ↦ (1 : ℝ)) ∘ ptC g x₀) z = 0 := fun i j ↦ by
      rw [pd_cons i [j], h1]; exact pd1_const i 0
    simp only [opL, h1, h2]; simp
  have e5 : (fun x' ↦ (1 : ℝ) * ‖normalLog g (ptC g x₀ w) x'‖ ^ 2) ∘ ptC g x₀ = phC g x₀ w := by
    funext y; simp [phC]
  have e6 : radialDeriv g (ptC g x₀ w) (fun _ ↦ (1 : ℝ)) (ptC g x₀ z) = 0 := by
    simp [radialDeriv]
  rw [e4, e5, e6] at e2
  have e7 : opL b ρ x₀ ((fun x' ↦ u x' * ‖normalLog g (ptC g x₀ w) x'‖ ^ 2) ∘ ptC g x₀) z =
      opL b ρ x₀ (fun y ↦ (u ∘ ptC g x₀) y * phC g x₀ w y) z := rfl
  rw [e7, e3] at e1
  have e8 : phC g x₀ w z = ‖normalLog g (ptC g x₀ w) (ptC g x₀ z)‖ ^ 2 := rfl
  have e9 : (u ∘ ptC g x₀) z = u (ptC g x₀ z) := rfl
  rw [e8, e9] at e1
  constructor
  · rw [e2] at e1; linarith
  · linarith

theorem phC_self : phC g x₀ w w = 0 := by simp [phC, normalLog_self]

/-- **The equation `|∇Φ|² = 4Φ`.** -/
theorem eikonal_phC : ∀ᶠ z in 𝓝 w, ∑ i, ∑ j, (rd x₀ ρ z)⁻¹ * lapCoeff2 b x₀ i j z *
    pdl [i] (phC g x₀ w) z * pdl [j] (phC g x₀ w) z = 4 * phC g x₀ w z := by
  filter_upwards [eventually_nearDiag hw g] with z hz
  have h := (radialDeriv_ptC hg hw hz.1 hz.2 (contMDiffOn_norm_normalLog_sq g (ptC g x₀ w))).1
  have h1 : radialDeriv g (ptC g x₀ w) (fun x ↦ ‖normalLog g (ptC g x₀ w) x‖ ^ 2) (ptC g x₀ z) =
      2 * phC g x₀ w z := by
    set Z := normalLog g (ptC g x₀ w) (ptC g x₀ z) with hZ
    have h2 : (fun s : ℝ ↦ ‖normalLog g (ptC g x₀ w) (riemannianExp (𝓡 2) (WithMetric g)
        (ptC g x₀ w) (s • Z))‖ ^ 2) =ᶠ[𝓝 1] fun s ↦ s ^ 2 * ‖Z‖ ^ 2 := by
      filter_upwards [eventually_normalLog_ray hz.2] with s hs
      rw [hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖Z‖ ^ 2) (2 * ‖Z‖ ^ 2) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖Z‖ ^ 2)
    exact (h3.congr_of_eventuallyEq h2).deriv
  rw [h1] at h
  have h4 : (fun x ↦ ‖normalLog g (ptC g x₀ w) x‖ ^ 2) ∘ ptC g x₀ = phC g x₀ w := rfl
  rw [h4] at h
  linarith

omit hg in
theorem sm_phC (g : Metric Y) : Sm (phC g x₀ w) w := by
  filter_upwards [eventually_nearDiag hw g] with z hz
  exact contDiffAt_comp_ptC (isOpen_near _) (contMDiffOn_norm_normalLog_sq g (ptC g x₀ w)) hz.1 hz.2

omit hg hw in
theorem uC_eq_comp (g : Metric Y) (n : ℕ) : (fun z ↦ uC g x₀ n (w, z)) =
    (fun x' ↦ transportCoeff g n x' (ptC g x₀ w)) ∘ ptC g x₀ := rfl

omit hg hw in
theorem contMDiffOn_transportCoeff_left (y : WithMetric g) (n : ℕ) : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞
    (fun x' ↦ transportCoeff g n x' y) {x | (x, y) ∈ nearDiag g} :=
  (contMDiffOn_transportCoeff g n).comp
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun x hx ↦ hx

omit hg in
theorem sm_uC (g : Metric Y) (n : ℕ) : Sm (fun z ↦ uC g x₀ n (w, z)) w := by
  filter_upwards [eventually_nearDiag hw g] with z hz
  exact contDiffAt_comp_ptC (isOpen_near _) (contMDiffOn_transportCoeff_left _ n) hz.1 hz.2

/-- The first derivatives of the squared distance vanish on the diagonal. -/
theorem pd1_phC (i : Fin 2) : pdl [i] (phC g x₀ w) w = 0 := by
  have h : IsLocalMin (phC g x₀ w) w := Eventually.of_forall fun z ↦ by
    rw [phC_self hg hw]; exact sq_nonneg _
  rw [pd1_apply, h.fderiv_eq_zero]; rfl

/-- **The second derivatives of the squared distance** on the diagonal. -/
theorem pd2_phC (i j : Fin 2) :
    pdl [i, j] (phC g x₀ w) w = 2 * (rd x₀ ρ w * metricCoeff b x₀ i j w) := by
  set Γ : Fin 2 → Fin 2 → E2 → ℝ := fun i j z ↦ (rd x₀ ρ z)⁻¹ * lapCoeff2 b x₀ i j z with hΓ
  have hpos : 0 < rd x₀ ρ w := by
    have : ∀ y, 0 < ρ y := hρ
    exact this _
  have hO := isOpen_extChartAt_target (I := 𝓡 2) x₀
  have hΓs : ∀ i j, Sm (Γ i j) w := fun i j ↦ by
    filter_upwards [hO.mem_nhds hw] with z hz
    have h1 : ∀ y, 0 < ρ y := hρ
    exact ((contDiffAt_rd x₀ ρ hz).inv (h1 _).ne').mul
      ((contDiffOn_lapCoeff2 b x₀ i j).contDiffAt (hO.mem_nhds hz))
  have hs := sm_phC hw g
  have h1 := pd1_phC hg hw
  -- the second derivatives of the equation at `w`
  have key : ∀ a c, 2 * ∑ i, ∑ j, Γ i j w * pdl [a, i] (phC g x₀ w) w * pdl [c, j] (phC g x₀ w) w =
      4 * pdl [a, c] (phC g x₀ w) w := by
    intro a c
    have h2 := (pd_congr (eikonal_phC hg hw) [a, c]).self_of_nhds
    rw [(pd_const_mul hs 4 [a, c]).self_of_nhds] at h2
    rw [← h2]
    have ht : ∀ i j, Sm (fun z ↦ Γ i j z * pdl [i] (phC g x₀ w) z * pdl [j] (phC g x₀ w) z) w :=
      fun i j ↦ ((hΓs i j).mul (hs.pdl [i])).mul (hs.pdl [j])
    have h3 : ∀ i j, pdl [a, c] (fun z ↦ Γ i j z * pdl [i] (phC g x₀ w) z * pdl [j] (phC g x₀ w) z) w =
        Γ i j w * pdl [a, i] (phC g x₀ w) w * pdl [c, j] (phC g x₀ w) w +
          Γ i j w * pdl [c, i] (phC g x₀ w) w * pdl [a, j] (phC g x₀ w) w := by
      intro i j
      have h4 := (pd_mul_eventually ((hΓs i j).mul (hs.pdl [i])) (hs.pdl [j]) [a, c]).self_of_nhds
      have h5 := (pd_mul_eventually (hΓs i j) (hs.pdl [i]) [a]).self_of_nhds
      have h6 := (pd_mul_eventually (hΓs i j) (hs.pdl [i]) [c]).self_of_nhds
      have h7 : ∀ a c : Fin 2, pdl [a] (pdl [c] (phC g x₀ w)) w = pdl [a, c] (phC g x₀ w) w :=
        fun _ _ ↦ rfl
      simp only [splits, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
        List.nil_append, List.sum_cons, List.sum_nil, pd_nil, h7, h1] at h4 h5 h6
      rw [h4, h5, h6]; ring
    have h8 := (pd_sum (w := w) Finset.univ
      (F := fun i z ↦ ∑ j, Γ i j z * pdl [i] (phC g x₀ w) z * pdl [j] (phC g x₀ w) z)
      (fun i _ ↦ Sm.sum _ fun j _ ↦ ht i j) [a, c]).self_of_nhds
    have h9 := fun i ↦ (pd_sum (w := w) Finset.univ
      (F := fun j z ↦ Γ i j z * pdl [i] (phC g x₀ w) z * pdl [j] (phC g x₀ w) z)
      (fun j _ ↦ ht i j) [a, c]).self_of_nhds
    refine Eq.trans ?_ h8.symm
    simp only [h9, h3]
    have hsy : Γ 0 1 w = Γ 1 0 w := by
      simp only [hΓ]; rw [(invPair_lapCoeff2 b x₀ hw).symB]
    simp only [Fin.sum_univ_two, hsy]; ring
  -- the trace
  have htr : ∑ i, ∑ j, Γ i j w * pdl [i, j] (phC g x₀ w) w = 4 := by
    have hzw := (eventually_nearDiag hw g).self_of_nhds
    have h2 := (radialDeriv_ptC hg hw hw hzw.2
      (contMDiffOn_norm_normalLog_sq g (ptC g x₀ w))).2
    have h3 : radialLogDensity g (ptC g x₀ w) (ptC g x₀ w) = 0 := by
      simp [radialLogDensity, normalLog_self]
    rw [h3, opL] at h2
    simp only [h1, mul_zero, Finset.sum_const_zero, add_zero] at h2
    linarith
  have hc : pdl [0, 1] (phC g x₀ w) w = pdl [1, 0] (phC g x₀ w) w := pd_comm hs.at 0 1
  obtain ⟨s1, s2, g00, g01, g10, g11⟩ := invPair_lapCoeff2 b x₀ hw
  have k00 := key 0 0
  have k01 := key 0 1
  have k10 := key 1 0
  have k11 := key 1 1
  have hr := inv_mul_cancel₀ hpos.ne'
  simp only [Fin.sum_univ_two, hΓ] at k00 k01 k10 k11 htr
  simp only [← hc, ← s1] at k00 k01 k10 k11 htr
  set r := rd x₀ ρ w
  set h0 := pdl [0, 0] (phC g x₀ w) w
  set h1' := pdl [0, 1] (phC g x₀ w) w
  set h3 := pdl [1, 1] (phC g x₀ w) w
  set a := lapCoeff2 b x₀ 0 0 w
  set d := lapCoeff2 b x₀ 0 1 w
  set e := lapCoeff2 b x₀ 1 1 w
  set G0 := metricCoeff b x₀ 0 0 w
  set G1 := metricCoeff b x₀ 0 1 w
  set G3 := metricCoeff b x₀ 1 1 w
  -- the product `P` of the inverse metric and the Hessian
  obtain ⟨p, hp⟩ : ∃ p, p = r⁻¹ * (a * h0 + d * h1') := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = r⁻¹ * (a * h1' + d * h3) := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s, s = r⁻¹ * (d * h0 + e * h1') := ⟨_, rfl⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r⁻¹ * (d * h1' + e * h3) := ⟨_, rfl⟩
  have m0 : p + t = 4 := by rw [hp, ht']; linear_combination htr
  have m1 : p * p + q * s = 2 * p := by
    rw [hp, hq, hs']
    linear_combination (r⁻¹ * a / 2) * k00 + (r⁻¹ * d / 2) * k10
  have m2 : p * q + q * t = 2 * q := by
    rw [hp, hq, ht']
    linear_combination (r⁻¹ * a / 2) * k01 + (r⁻¹ * d / 2) * k11
  have m3 : s * p + t * s = 2 * s := by
    rw [hp, hs', ht']
    linear_combination (r⁻¹ * d / 2) * k00 + (r⁻¹ * e / 2) * k10
  have m4 : s * q + t * t = 2 * t := by
    rw [hq, hs', ht']
    linear_combination (r⁻¹ * d / 2) * k01 + (r⁻¹ * e / 2) * k11
  have hq0 : q = 0 := by linear_combination (1 / 2) * m2 - (q / 2) * m0
  have hs0 : s = 0 := by linear_combination (1 / 2) * m3 - (s / 2) * m0
  rw [hq0] at m1 m4
  have hp2 : p = 2 := by
    have : t = 4 - p := by linarith
    rw [this] at m4
    nlinarith
  have ht2 : t = 2 := by linarith
  rw [hp2] at hp
  rw [hq0] at hq
  rw [hs0] at hs'
  rw [ht2] at ht'
  have w0 : a * h0 + d * h1' = 2 * r := by
    linear_combination (-r) * hp - (a * h0 + d * h1') * hr
  have w1 : a * h1' + d * h3 = 0 := by
    linear_combination (-r) * hq - (a * h1' + d * h3) * hr
  have w2 : d * h0 + e * h1' = 0 := by
    linear_combination (-r) * hs' - (d * h0 + e * h1') * hr
  have w3 : d * h1' + e * h3 = 2 * r := by
    linear_combination (-r) * ht' - (d * h1' + e * h3) * hr
  have f0 : h0 = 2 * (r * G0) := by
    linear_combination G0 * w0 + G1 * w2 - h0 * g00 - h1' * g10
  have f1 : h1' = 2 * (r * G1) := by
    linear_combination G1 * w0 + G3 * w2 - h0 * g01 - h1' * g11
  have f3 : h3 = 2 * (r * G3) := by
    linear_combination G1 * w1 + G3 * w3 - h1' * g01 - h3 * g11
  fin_cases i <;> fin_cases j
  · exact f0
  · exact f1
  · exact hc.symm.trans (f1.trans (congrArg (fun q ↦ 2 * (r * q)) s2))
  · exact f3

/-- **The transport equation for `U_0`.** -/
theorem transport_zero_uC : ∀ᶠ z in 𝓝 w,
    1 / 4 * opL b ρ x₀ (phC g x₀ w) z * uC g x₀ 0 (w, z) - uC g x₀ 0 (w, z) +
      1 / 2 * ∑ i, ∑ j, (rd x₀ ρ z)⁻¹ * lapCoeff2 b x₀ i j z * pdl [i] (phC g x₀ w) z *
        pdl [j] (fun z ↦ uC g x₀ 0 (w, z)) z = 0 := by
  filter_upwards [eventually_nearDiag hw g] with z hz
  obtain ⟨h1, h2⟩ := radialDeriv_ptC hg hw hz.1 hz.2 (contMDiffOn_transportCoeff_left _ 0)
  rw [uC_eq_comp, ← h1, h2, radialDeriv_transportCoeff_zero hz.2]
  change (1 + _) * transportCoeff g 0 (ptC g x₀ z) (ptC g x₀ w) -
    transportCoeff g 0 (ptC g x₀ z) (ptC g x₀ w) + _ = 0
  ring

/-- **The transport equation for `U_{n+1}`.** -/
theorem transport_succ_uC (n : ℕ) : ∀ᶠ z in 𝓝 w,
    n * uC g x₀ (n + 1) (w, z) + 1 / 4 * opL b ρ x₀ (phC g x₀ w) z * uC g x₀ (n + 1) (w, z) +
      1 / 2 * ∑ i, ∑ j, (rd x₀ ρ z)⁻¹ * lapCoeff2 b x₀ i j z * pdl [i] (phC g x₀ w) z *
        pdl [j] (fun z ↦ uC g x₀ (n + 1) (w, z)) z = opL b ρ x₀ (fun z ↦ uC g x₀ n (w, z)) z := by
  filter_upwards [eventually_nearDiag hw g] with z hz
  obtain ⟨h1, h2⟩ := radialDeriv_ptC hg hw hz.1 hz.2 (contMDiffOn_transportCoeff_left _ (n + 1))
  have h3 := laplaceBeltrami_rescale_ptC x₀ hg (isOpen_near (ptC g x₀ w))
    (contMDiffOn_transportCoeff_left (ptC g x₀ w) n) hz.1 hz.2
  rw [uC_eq_comp, uC_eq_comp, ← h1, h2, radialDeriv_transportCoeff_succ hz.2, ← h3]
  change n * transportCoeff g (n + 1) (ptC g x₀ z) (ptC g x₀ w) +
    (1 + _) * transportCoeff g (n + 1) (ptC g x₀ z) (ptC g x₀ w) + _ = _
  simp only [negLapAt]
  ring

omit hg hw in
/-- **The transport data of a family of metrics `ρ_k b_k`** in the chart at `x₀`. -/
def transportDataOf {κ σ : Type*} [Fintype σ] (S : JetSetup κ σ) (s₀ : σ) (x₀ : Y)
    (b : κ → Metric Y) (ρ : κ → C^∞⟮𝓡 2, Y; ℝ⟯) (hρ : ∀ k y, 0 < ρ k y)
    (hΩ : S.Ω = (extChartAt (𝓡 2) x₀).target) (hv : ∀ k, S.v k s₀ = rd x₀ (ρ k))
    (coef_B : ∀ i j, S.Coef fun k ↦ lapCoeff2 (b k) x₀ i j)
    (coef_dB : ∀ i j a, S.Coef fun k ↦ pdl [a] (lapCoeff2 (b k) x₀ i j))
    (coef_G : ∀ i j, S.Coef fun k ↦ metricCoeff (b k) x₀ i j)
    (coef_c : ∀ i, S.Coef fun k ↦ lapCoeff1 (b k) x₀ i)
    (coef_inv : S.Coef fun k x ↦ (S.v k s₀ x)⁻¹) : TransportData S s₀ where
  B i j k := lapCoeff2 (b k) x₀ i j
  G i j k := metricCoeff (b k) x₀ i j
  c i k := lapCoeff1 (b k) x₀ i
  coef_B := coef_B
  coef_dB := coef_dB
  coef_G := coef_G
  coef_c := coef_c
  inv k w hw := invPair_lapCoeff2 (b k) x₀ (hΩ ▸ hw)
  pos k w hw := by rw [hv]; exact hρ k _
  coef_inv := coef_inv
  Φ k := phC ((b k).rescale (ρ k) (ρ k).contMDiff (hρ k)) x₀
  U n k w z := uC ((b k).rescale (ρ k) (ρ k).contMDiff (hρ k)) x₀ n (w, z)
  sm_Φ k w hw := sm_phC (hΩ ▸ hw) _
  sm_U n k w hw := sm_uC (hΩ ▸ hw) _ n
  Φ_zero k w hw := phC_self rfl (hΩ ▸ hw)
  Φ_one k w hw i := pd1_phC rfl (hΩ ▸ hw) i
  Φ_two k w hw i j := by rw [hv]; exact pd2_phC rfl (hΩ ▸ hw) i j
  U_zero k w hw := transportCoeff_zero_diag _ _
  eik k w hw := by simp only [hv]; exact eikonal_phC rfl (hΩ ▸ hw)
  tr_zero k w hw := by simp only [hv]; exact transport_zero_uC rfl (hΩ ▸ hw)
  tr_succ n k w hw := by simp only [hv]; exact transport_succ_uC rfl (hΩ ▸ hw) n

end HearSurface
