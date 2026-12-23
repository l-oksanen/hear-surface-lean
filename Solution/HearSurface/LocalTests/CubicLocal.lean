module

public import Solution.HearSurface.LocalTests.CubicFilter
public import Solution.HearSurface.LocalTests.WeakIntegral

/-!
# The product formula at one point

Steps 2 to 4 of the proof of Proposition 32 at one point `x`. The cubic heat form of the kernel
`K₀(·, x)` of a filter and of two filtered functions is integrated against a weight in the
parameter of the heat kernels. `CubicChart.cubic_local` compares it with the integral of a product
of filtered functions.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal NNReal

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The rescaled heat kernels on the surface. -/
def heatX (g : Metric X) (h : ℝ) (z : ℂ) (s : Fin 3 → ℝ) (j : Fin 3) (y y' : WithMetric g) : ℂ :=
  (h : ℂ) ^ 2 * kerP g h (heatFn z (s j)) y.ofWithMetric y'.ofWithMetric

/-- The heat kernels on the plane. -/
def heatPl (z : ℂ) (s : Fin 3 → ℝ) (j : Fin 3) (Z Z' : E2) : ℂ :=
  eucHeat z (s j) (‖Z - Z'‖ ^ 2)

/-- The constant of the bounds of the heat kernels. -/
def heatConst (C : ℝ) (J : ℕ) : ℝ :=
  (321 ^ 20 * C ^ 2 * (J + 1) + C * (1 + C) ^ 16) +
    (321 ^ 20 * (57 * C + 8 * C ^ 2 + 2 * J * C ^ 2) + 2 * 6 ^ 16 * C) + 321 ^ 20

theorem heatConst_nonneg {C : ℝ} (hC : 0 ≤ C) (J : ℕ) : 0 ≤ heatConst C J := by
  unfold heatConst; positivity

section HeatBounds

variable {g : Metric X} {h r C V : ℝ} {x : X} {E : Frame g x} {r' C' : ℝ} {ψ : ℝ → ℝ} {J b : ℕ}

theorem norm_heatX_le (D : HeatData g h r' C' ψ J b) {s : Fin 3 → ℝ}
    {j : Fin 3} (hs : s j ∈ Ioc (0 : ℝ) 1) {z : ℂ} (hz : z.re = 1 / 2) (y y' : WithMetric g) :
    ‖heatX g h z s j y y'‖ ≤ heatConst C' J * (1 + ‖z‖) ^ (J + b + 21) *
      heatMaj (h ^ 2) (s j) (gdist g y.ofWithMetric y'.ofWithMetric / h) := by
  have hC : 0 ≤ C' := by linarith [D.C_ge]
  have hK := heatConst_nonneg hC J
  refine (D.norm_le hs hz _ _).trans ?_
  have hM := heatMaj_nonneg (δ := gdist g y.ofWithMetric y'.ofWithMetric / h) (sq_nonneg h) hs.1.le
  have hw : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  gcongr
  · unfold heatConst
    have h1 : 0 ≤ 321 ^ 20 * (57 * C' + 8 * C' ^ 2 + 2 * J * C' ^ 2) + 2 * 6 ^ 16 * C' := by
      positivity
    linarith
  · norm_num

theorem norm_heatPl_le {C' : ℝ} (hC : 0 ≤ C') (J b : ℕ) {s : Fin 3 → ℝ} {j : Fin 3}
    (hs : s j ∈ Ioc (0 : ℝ) 1) {z : ℂ} (hz : z.re = 1 / 2) (Z Z' : E2) :
    ‖heatPl z s j Z Z'‖ ≤ heatConst C' J * (1 + ‖z‖) ^ (J + b + 21) *
      heatMaj 0 (s j) ‖Z - Z'‖ := by
  have hn := half_le_norm hz
  have hn0 : 0 < ‖z‖ := by linarith
  have hs0 := hs.1
  have hM := heatMaj_nonneg (δ := ‖Z - Z'‖) le_rfl hs.1.le
  have hw : 1 ≤ 1 + ‖z‖ := by linarith
  have hK := heatConst_nonneg hC J
  rw [heatPl, norm_eucHeat hz hs.1]
  have h1 := inv_mul_exp_le_heatMaj (e := 0) (v := ‖Z - Z'‖) hz hs le_rfl (norm_nonneg _)
    (m := ‖Z - Z'‖ ^ 2 / (8 * ‖z‖ ^ 2 * s j)) (by gcongr; norm_num)
  calc _ ≤ (s j)⁻¹ * Real.exp (-(‖Z - Z'‖ ^ 2 / (8 * ‖z‖ ^ 2 * s j))) := by
        gcongr
        have := Real.pi_gt_three
        have : 1 ≤ 4 * Real.pi * ‖z‖ := by nlinarith
        exact le_mul_of_one_le_left hs0.le this
    _ ≤ _ := h1
    _ ≤ _ := by
        gcongr
        · unfold heatConst
          have h1 : 0 ≤ (321 ^ 20 * C' ^ 2 * (J + 1) + C' * (1 + C') ^ 16) +
            (321 ^ 20 * (57 * C' + 8 * C' ^ 2 + 2 * J * C' ^ 2) + 2 * 6 ^ 16 * C') := by
              positivity
          linarith
        · omega

theorem CubicChart.norm_heat_sub_le (H : CubicChart g h r C V x E) (D : HeatData g h r' C' ψ J b)
    (hr' : 3 * r ≤ r') (hCC : C ≤ C') {s : Fin 3 → ℝ} {j : Fin 3} (hs : s j ∈ Ioc (0 : ℝ) 1)
    {z : ℂ} (hz : z.re = 1 / 2) {Z Z' : E2} (hZ : Z ∈ Metric.ball (0 : E2) (r / h))
    (hZ' : Z' ∈ Metric.ball (0 : E2) (r / h)) :
    ‖heatX g h z s j (scaledChart g x E h Z) (scaledChart g x E h Z') * scaledDensity g x E h Z' -
        heatPl z s j Z Z'‖ ≤
      h ^ 2 * (heatConst C' J * (1 + ‖z‖) ^ (J + b + 21) *
        ((aE Z * aE Z') ^ 2 * heatMaj (h ^ 2) (s j) ‖Z - Z'‖)) := by
  have hh := H.h_pos
  have hr := H.r_pos
  have hC : 0 ≤ C := by linarith [H.C_ge]
  have hC' : 0 ≤ C' := by linarith
  have hK := heatConst_nonneg hC' J
  have hnr : ∀ {W : E2}, W ∈ Metric.ball (0 : E2) (r / h) → h * ‖W‖ < r := fun {W} hW ↦ by
    rw [mul_comm, ← lt_div_iff₀ hh]; exact mem_ball_zero_iff.1 hW
  have n0 := hnr hZ
  have n1 := hnr hZ'
  have e0 : ∀ W : E2, ‖h • W‖ = h * ‖W‖ := fun W ↦ by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
  have hZ0 := norm_nonneg Z
  have hZ1 := norm_nonneg Z'
  set P := 1 + ‖Z‖ + ‖Z'‖ with hPdef
  have hv := norm_nonneg (Z - Z')
  have hvP : ‖Z - Z'‖ ≤ ‖Z‖ + ‖Z'‖ := norm_sub_le _ _
  have hdist := H.dist (h • Z) (h • Z') (by rwa [e0]) (by rwa [e0])
  rw [← smul_sub, e0, e0, e0] at hdist
  have hsm := H.small
  have hsum : h * ‖Z‖ + h * ‖Z'‖ ≤ 2 * r := by linarith
  have hd2 : |gdist g (normalCoord g x E (h • Z)) (normalCoord g x E (h • Z')) - h * ‖Z - Z'‖| ≤
      1 / 2 * (h * ‖Z - Z'‖) := by
    refine hdist.trans ?_
    gcongr
    exact (by gcongr : C * (h * ‖Z‖ + h * ‖Z'‖) ^ 2 ≤ C * (2 * r) ^ 2).trans hsm
  have hd1 : |gdist g (normalCoord g x E (h • Z)) (normalCoord g x E (h • Z')) - h * ‖Z - Z'‖| ≤
      C' * (h * P) ^ 2 * (h * ‖Z - Z'‖) := by
    refine hdist.trans ?_
    gcongr
    rw [hPdef]; nlinarith
  have hdr : gdist g (normalCoord g x E (h • Z)) (normalCoord g x E (h • Z')) < r' := by
    have h1 := (abs_le.1 hd2).2
    have h2 : h * ‖Z - Z'‖ ≤ h * (‖Z‖ + ‖Z'‖) := by gcongr
    nlinarith
  have hDD := (H.chart.2.2 (h • Z') (by rw [mem_ball_zero_iff, e0]; exact n1)).2.2
  rw [e0] at hDD
  have hD1 : |areaDensity g x E (h • Z') - 1| ≤ C' * (h * P) ^ 2 := by
    refine hDD.trans ?_
    gcongr
    rw [hPdef]; linarith
  have hD2 : |areaDensity g x E (h • Z')| ≤ 2 := by
    have h1 : C * (h * ‖Z'‖) ^ 2 ≤ 1 / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hC) hsm
      linarith
    have h2 := abs_le.1 (hDD.trans h1)
    rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  have key := D.norm_sub_le hs hz hv (by rw [hPdef]; linarith) (by rw [hPdef]; linarith)
    (by rw [hPdef]; nlinarith [H.h_le, H.r_le]) hdr hD2 hD1 hd1 hd2
  refine key.trans ?_
  have hM := heatMaj_nonneg (δ := ‖Z - Z'‖) (sq_nonneg h) hs.1.le
  have hw : 0 ≤ (1 + ‖z‖) := by positivity
  have hPa : P ≤ aE Z * aE Z' := by
    unfold aE; rw [hPdef]; nlinarith [mul_nonneg hZ0 hZ1]
  have hPP : P ^ 2 ≤ (aE Z * aE Z') ^ 2 := by gcongr
  calc _ ≤ heatConst C' J * (1 + ‖z‖) ^ (J + b + 21) *
        (h ^ 2 * (aE Z * aE Z') ^ 2 * heatMaj (h ^ 2) (s j) ‖Z - Z'‖) := by
        gcongr
        unfold heatConst
        have h1 : 0 ≤ 321 ^ 20 * C' ^ 2 * (J + 1) + C' * (1 + C') ^ 16 := by positivity
        linarith
    _ = _ := by ring

end HeatBounds

/-! ### Measurability in the parameter -/

/-- The parameters with positive simplex coordinates. -/
def posPar : Set (ℝ × (Fin 2 → ℝ)) :=
  {o | ∀ j, 0 < triPt o j}

theorem measurable_triPt (j : Fin 3) : Measurable fun o ↦ triPt o j :=
  ((continuous_apply j).comp continuous_triPt).measurable

theorem measurableSet_posPar : MeasurableSet posPar := by
  have : posPar = ⋂ j, {o | 0 < triPt o j} := by ext o; simp [posPar]
  rw [this]
  exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_triPt j)

/-- The heat kernels on the surface are measurable in the parameter and the points. -/
theorem measurable_heatX (g : Metric X) {h : ℝ} (hh : 0 < h) (j : Fin 3) :
    Measurable fun q : (ℝ × (Fin 2 → ℝ)) × (WithMetric g × WithMetric g) ↦
      posPar.indicator (fun o ↦ heatX g h (zPt o.1) (triPt o) j q.2.1 q.2.2) q.1 := by
  have h1 := measurable_indicator_kerP g (h := h) (m := fun o ↦ heatFn (zPt o.1) (triPt o j))
    measurableSet_posPar (fun lam ↦ by
      have h2 := measurable_triPt j
      have h3 := continuous_zPt.measurable
      unfold heatFn
      fun_prop)
    (fun o ho ↦ by
      have := fastDecay_heatFn_mul (z := zPt o.1) (by rw [zPt_re]; norm_num) (ho j)
        (by positivity : 0 < h ^ 2)
      exact this)
  convert h1.const_mul ((h : ℂ) ^ 2) using 1
  funext q
  by_cases hq : q.1 ∈ posPar
  · simp only [indicator_of_mem hq, heatX]
  · simp only [indicator_of_notMem hq, mul_zero]

/-- The heat kernels on the plane are measurable in the parameter and the points. -/
theorem measurable_heatPl (j : Fin 3) :
    Measurable fun q : (ℝ × (Fin 2 → ℝ)) × (E2 × E2) ↦
      heatPl (zPt q.1.1) (triPt q.1) j q.2.1 q.2.2 := by
  have h2 := (measurable_triPt j).comp
    (measurable_fst : Measurable fun q : (ℝ × (Fin 2 → ℝ)) × (E2 × E2) ↦ q.1)
  have h3 := continuous_zPt.measurable.comp ((measurable_fst.comp measurable_fst :
    Measurable fun q : (ℝ × (Fin 2 → ℝ)) × (E2 × E2) ↦ q.1.1))
  have h4 : Measurable fun q : (ℝ × (Fin 2 → ℝ)) × (E2 × E2) ↦ ‖q.2.1 - q.2.2‖ ^ 2 := by fun_prop
  simp only [Function.comp_def] at h2 h3
  unfold heatPl eucHeat
  exact (((h3.const_mul _).mul (Complex.measurable_ofReal.comp h2)).inv).mul
    (Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp h4).neg).div
      ((h3.const_mul _).mul (Complex.measurable_ofReal.comp h2))))

/-! ### The product formula at one point -/

/-- The kernel of a filter from the point `x` and two filtered functions. -/
def testFns (g : Metric X) (h : ℝ) (x : X) (Ξ : Fin 3 → ℝ → ℂ) (v₁ v₂ : X → ℂ) :
    Fin 3 → WithMetric g → ℂ :=
  ![fun y ↦ (h : ℂ) ^ 2 * kerP g h (Ξ 0) y.ofWithMetric x, filtFn g h (Ξ 1) v₁, filtFn g h (Ξ 2) v₂]

/-- The counterparts on the plane. -/
def testPl (B : Fin 3 → ℝ → ℂ) (V₁ V₂ : E2 → ℂ) : Fin 3 → E2 → ℂ :=
  ![eucKernel (B 0), waveSum (bandAmp (B 1) V₁), waveSum (bandAmp (B 2) V₂)]

/-- The constant of the filtered functions. -/
def filtConst (Cf C r : ℝ) : ℝ :=
  6 * Cf * C * (1 + (r ^ 2)⁻¹)

/-- The constants of the three functions. -/
def testConst (Cf C r N₁ N₂ : ℝ) : Fin 3 → ℝ :=
  ![2 * Cf, filtConst Cf C r * N₁, filtConst Cf C r * N₂]

theorem measurable_filtFn (g : Metric X) (h : ℝ) {Ξ : ℝ → ℂ} {v : X → ℂ}
    (hK : Continuous fun p : WithMetric g × WithMetric g ↦
      kerP g h Ξ p.1.ofWithMetric p.2.ofWithMetric)
    (hvm : Measurable fun y : WithMetric g ↦ v y.ofWithMetric) : Measurable (filtFn g h Ξ v) := by
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  have h1 : Measurable fun p : WithMetric g × WithMetric g ↦
      (h : ℂ) ^ 2 * kerP g h Ξ p.1.ofWithMetric p.2.ofWithMetric * v p.2.ofWithMetric :=
    (hK.measurable.const_mul _).mul (hvm.comp measurable_snd)
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := scaledVol g h)).measurable

/-- The integral of the cubic form over the internal points. -/
def cubA (g : Metric X) (h : ℝ) (f : Fin 3 → WithMetric g → ℂ) (o : ℝ × (Fin 2 → ℝ)) : ℂ :=
  ∫ p, cubInt f (heatX g h (zPt o.1) (triPt o)) p
    ∂((scaledVol g h).prod ((scaledVol g h).prod (scaledVol g h)))

section Local

variable {g : Metric X} {h r C V : ℝ} {x : X} {E : Frame g x} {r' C' : ℝ} {ψ : ℝ → ℝ} {J b : ℕ}

theorem mem_Ioc_triPt {o : ℝ × (Fin 2 → ℝ)}
    (ho : (∀ j, 0 < triPt o j) ∧ triPt o 0 + triPt o 1 + triPt o 2 = 1) (j : Fin 3) :
    triPt o j ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨ho.1 j, ?_⟩
  have h0 := ho.1 0
  have h1 := ho.1 1
  have h2 := ho.1 2
  have := ho.2
  fin_cases j <;> simp <;> linarith

theorem exists_third_le {o : ℝ × (Fin 2 → ℝ)}
    (ho : (∀ j, 0 < triPt o j) ∧ triPt o 0 + triPt o 1 + triPt o 2 = 1) :
    ∃ l, 1 / 3 ≤ triPt o l := by
  by_contra! hcon
  linarith [hcon 0, hcon 1, hcon 2, ho.2]

/-- The integrand of the cubic form on the surface, as a function of the parameter and the
points, is measurable. -/
theorem measurable_cubInt_heatX (g : Metric X) {h : ℝ} (hh : 0 < h)
    {f : Fin 3 → WithMetric g → ℂ} (hf : ∀ j, Measurable (f j)) :
    Measurable fun q : (ℝ × (Fin 2 → ℝ)) × (WithMetric g × WithMetric g × WithMetric g) ↦
      posPar.indicator (fun o ↦ cubInt f (heatX g h (zPt o.1) (triPt o)) q.2) q.1 := by
  have m1 := (measurable_heatX g hh 0).comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp (measurable_snd.comp
      measurable_snd))) : Measurable fun q : (ℝ × (Fin 2 → ℝ)) ×
        (WithMetric g × WithMetric g × WithMetric g) ↦ (q.1, (q.2.1, q.2.2.1)))
  have m2 := (measurable_heatX g hh 1).comp (measurable_fst.prodMk
    (measurable_snd.comp measurable_snd) : Measurable fun q : (ℝ × (Fin 2 → ℝ)) ×
        (WithMetric g × WithMetric g × WithMetric g) ↦ (q.1, q.2.2))
  have m3 := (measurable_heatX g hh 2).comp (measurable_fst.prodMk
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)) : Measurable fun q : (ℝ × (Fin 2 → ℝ)) ×
        (WithMetric g × WithMetric g × WithMetric g) ↦ (q.1, (q.2.2.2, q.2.1)))
  have m0 : Measurable fun q : (ℝ × (Fin 2 → ℝ)) × (WithMetric g × WithMetric g × WithMetric g) ↦
      f 0 q.2.1 * (f 1 q.2.2.1 * f 2 q.2.2.2) :=
    ((hf 0).comp (measurable_fst.comp measurable_snd)).mul
      (((hf 1).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).mul
        ((hf 2).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  convert m0.mul ((m1.mul m2).mul m3) using 1
  funext q
  by_cases hq : q.1 ∈ posPar
  · simp only [indicator_of_mem hq, cubInt, Function.comp_apply, Pi.mul_apply]
  · simp only [indicator_of_notMem hq, Function.comp_apply, Pi.mul_apply, mul_zero]

/-- The integrand of the cubic form on the plane is measurable. -/
theorem measurable_cubInt_heatPl {f : Fin 3 → E2 → ℂ} (hf : ∀ j, Measurable (f j)) :
    Measurable fun q : (ℝ × (Fin 2 → ℝ)) × (E2 × E2 × E2) ↦
      cubInt f (heatPl (zPt q.1.1) (triPt q.1)) q.2 := by
  have m1 := (measurable_heatPl 0).comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp (measurable_snd.comp
      measurable_snd))) : Measurable fun q : (ℝ × (Fin 2 → ℝ)) × (E2 × E2 × E2) ↦
        (q.1, (q.2.1, q.2.2.1)))
  have m2 := (measurable_heatPl 1).comp (measurable_fst.prodMk
    (measurable_snd.comp measurable_snd) : Measurable fun q : (ℝ × (Fin 2 → ℝ)) ×
        (E2 × E2 × E2) ↦ (q.1, q.2.2))
  have m3 := (measurable_heatPl 2).comp (measurable_fst.prodMk
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)) : Measurable fun q : (ℝ × (Fin 2 → ℝ)) ×
        (E2 × E2 × E2) ↦ (q.1, (q.2.2.2, q.2.1)))
  have m0 : Measurable fun q : (ℝ × (Fin 2 → ℝ)) × (E2 × E2 × E2) ↦
      f 0 q.2.1 * (f 1 q.2.2.1 * f 2 q.2.2.2) :=
    ((hf 0).comp (measurable_fst.comp measurable_snd)).mul
      (((hf 1).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).mul
        ((hf 2).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  exact m0.mul ((m1.mul m2).mul m3)

/-- **The cubic form on the surface converges absolutely**, with a bound that is polynomial in
`|z|`. -/
theorem CubicChart.lintegral_cubInt_le (H : CubicChart g h r C V x E)
    (D : HeatData g h r' C' ψ J b) {f : Fin 3 → WithMetric g → ℂ} {c : Fin 3 → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hf : ∀ j y, ‖f j y‖ ≤ c j * fWeight (aX g h x y) j)
    {o : ℝ × (Fin 2 → ℝ)} (ho : (∀ j, 0 < triPt o j) ∧ triPt o 0 + triPt o 1 + triPt o 2 = 1) :
    ∫⁻ p, ‖cubInt f (heatX g h (zPt o.1) (triPt o)) p‖ₑ
        ∂((scaledVol g h).prod ((scaledVol g h).prod (scaledVol g h))) ≤
      ENNReal.ofReal (c 0 * c 1 * c 2 * (heatConst C' J * (1 + ‖zPt o.1‖) ^ (J + b + 21)) ^ 3 * 4 *
        weightConst V ^ 3) := by
  have hh := H.h_pos
  have WX := H.weightSpace_X
  have hC' : 0 ≤ C' := by linarith [D.C_ge]
  have hK := heatConst_nonneg hC' J
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  obtain ⟨l, hl⟩ := exists_third_le ho
  refine (lintegral_mono (enorm_cubInt_le (a := aX g h x) (b := bX g h)
    (q := fun j y y' ↦ heatProf (h ^ 2) (triPt o j) (gdist g y.ofWithMetric y'.ofWithMetric / h))
    (K := heatConst C' J * (1 + ‖zPt o.1‖) ^ (J + b + 21)) hc (by positivity)
    WX.one_le_a WX.one_le_b (fun j _ _ ↦ heatProf_nonneg (sq_nonneg h) (ho.1 j).le) hf
    (fun j y y' ↦ norm_heatX_le D (mem_Ioc_triPt ho j) (zPt_re _) y y'))).trans ?_
  exact lintegral_cubMaj_univ_le WX (measurable_QX (triPt o)) (H.QX_row ho.1) (fun j y ↦ by
      have h1 := H.QX_row ho.1 j y
      simp only [QX, gdist_comm g y.ofWithMetric] at h1
      exact h1) (l := l) (by norm_num) (fun y y' ↦ ENNReal.ofReal_le_ofReal
        (heatProf_le (pow_le_one₀ hh.le H.h_le) hl (div_nonneg (gdist_nonneg _ _ _) hh.le)))
      (by positivity)

/-- The constant of the product formula at one point. -/
def localConst (C V r Cf K W : ℝ) : ℝ :=
  2 * Cf * filtConst Cf C r ^ 2 * (cmpConst V r * K ^ 3 * W + prodConst C V r)

set_option maxHeartbeats 800000 in
/-- **The product formula at one point.** -/
theorem CubicChart.cubic_local (H : CubicChart g h r C V x E) (D : HeatData g h r' C' ψ J b)
    (hr' : 3 * r ≤ r') (hCC : C ≤ C') {B Ξ M ΞM : Fin 3 → ℝ → ℂ} {Cf : ℝ}
    (hB : ∀ j, IsTestFnC (B j)) (hMB : ∀ j, IsTestFnC fun p ↦ M j p * B j p)
    (hF : ∀ j, FilterBound g h r x E (B j) (Ξ j) Cf)
    (hFM : ∀ j, FilterBound g h r x E (fun p ↦ M j p * B j p) (ΞM j) Cf) {v₁ v₂ : X → ℂ}
    (hv₁ : MemLp (fun y : WithMetric g ↦ v₁ y.ofWithMetric) ∞ (vol g))
    (hv₂ : MemLp (fun y : WithMetric g ↦ v₂ y.ofWithMetric) ∞ (vol g))
    (hm₁ : Measurable fun y : WithMetric g ↦ v₁ y.ofWithMetric)
    (hm₂ : Measurable fun y : WithMetric g ↦ v₂ y.ofWithMetric) {N₁ N₂ : ℝ} (hN₁ : 0 ≤ N₁)
    (hN₂ : 0 ≤ N₂)
    (hNN₁ : ∫⁻ p : WithMetric g, ENNReal.ofReal ((aX g h x p ^ 4)⁻¹) * ‖v₁ p.ofWithMetric‖ₑ
      ∂(scaledVol g h) ≤ ENNReal.ofReal N₁)
    (hNN₂ : ∫⁻ p : WithMetric g, ENNReal.ofReal ((aX g h x p ^ 4)⁻¹) * ‖v₂ p.ofWithMetric‖ₑ
      ∂(scaledVol g h) ≤ ENNReal.ofReal N₂) {w : ℝ → ℂ} (hw : Integrable w)
    (hwW : Integrable fun ξ ↦ ‖w ξ‖ * ((1 + ‖zPt ξ‖) ^ (J + b + 21)) ^ 3)
    (hM : ∀ θ η : E2, B 1 ‖θ‖ ≠ 0 → B 2 ‖η‖ ≠ 0 → B 0 ‖θ + η‖ ≠ 0 →
      ∫ o, w o.1 * ((4 * Real.pi * zPt o.1)⁻¹ *
        Complex.exp (-(zPt o.1 * triVar (triPt o) θ η))) ∂triMeas =
          M 1 ‖θ‖ * M 2 ‖η‖ * M 0 ‖θ + η‖) :
    ‖∫ o, w o.1 * cubA g h (testFns g h x Ξ v₁ v₂) o ∂triMeas -
        ∫ y, prodInt (testFns g h x ΞM v₁ v₂) y ∂(scaledVol g h)‖ ≤
      h ^ 2 * (localConst C V r Cf (heatConst C' J)
        (∫ o, ‖w o.1‖ * ((1 + ‖zPt o.1‖) ^ (J + b + 21)) ^ 3 ∂triMeas) * (N₁ * N₂)) := by
  have hh := H.h_pos
  have hr := H.r_pos
  have hC : 0 ≤ C := by linarith [H.C_ge]
  have hC' : 0 ≤ C' := by linarith
  have hK := heatConst_nonneg hC' J
  have hCf := (hF 0).nonneg
  have hfc : 0 ≤ filtConst Cf C r := by unfold filtConst; positivity
  have WE := H.weightSpace_E
  set U₁ := ballFn g x E h r v₁
  set U₂ := ballFn g x E h r v₂
  set c := testConst Cf C r N₁ N₂ with hcdef
  have hc : ∀ j : Fin 3, 0 ≤ c j := fun j ↦ by
    fin_cases j
    · exact mul_nonneg zero_le_two hCf
    · exact mul_nonneg hfc hN₁
    · exact mul_nonneg hfc hN₂
  have hD0 := areaDensity_zero g x E
  -- the bounds of the three functions, for each system of filters
  have hall : ∀ {B' Ξ' : Fin 3 → ℝ → ℂ}, (∀ j, IsTestFnC (B' j)) →
      (∀ j, FilterBound g h r x E (B' j) (Ξ' j) Cf) → Integrable U₁ ∧ Integrable U₂ ∧
      (∀ j y, ‖testFns g h x Ξ' v₁ v₂ j y‖ ≤ c j * fWeight (aX g h x y) j) ∧
      (∀ j Z, ‖testPl B' U₁ U₂ j Z‖ ≤ c j * fWeight (aE Z) j) ∧
      (∀ j, ∀ Z ∈ Metric.ball (0 : E2) (r / h),
        ‖testFns g h x Ξ' v₁ v₂ j (scaledChart g x E h Z) - testPl B' U₁ U₂ j Z‖ ≤
          h ^ 2 * (c j * fWeight (aE Z) j)) ∧
      (∀ j, Measurable (testFns g h x Ξ' v₁ v₂ j)) ∧ (∀ j, Measurable (testPl B' U₁ U₂ j)) := by
    intro B' Ξ' hB' hF'
    obtain ⟨p1, p2, p3⟩ := H.kernel_compare (hF' 0) hD0
    obtain ⟨i1, q1, q2, q3⟩ := H.filter_compare hv₁ hN₁ hNN₁ hm₁ (hF' 1) (hB' 1)
    obtain ⟨i2, s1, s2, s3⟩ := H.filter_compare hv₂ hN₂ hNN₂ hm₂ (hF' 2) (hB' 2)
    have hc0 : (![2 * Cf, filtConst Cf C r * N₁, filtConst Cf C r * N₂] : Fin 3 → ℝ) = c := rfl
    refine ⟨i1, i2, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j
      exacts [p1, q1, s1]
    · fin_cases j
      exacts [p2, q2, s2]
    · fin_cases j
      exacts [p3, q3, s3]
    · fin_cases j
      · exact ((hF' 0).cont.comp (continuous_id.prodMk continuous_const :
          Continuous fun y : WithMetric g ↦ (y, toW g x))).measurable.const_mul _
      · exact measurable_filtFn g h (hF' 1).cont hm₁
      · exact measurable_filtFn g h (hF' 2).cont hm₂
    · fin_cases j
      · exact (continuous_eucKernel (hB' 0)).measurable
      · exact (continuous_waveSum (integrable_bandAmp (hB' 1) i1)).measurable
      · exact (continuous_waveSum (integrable_bandAmp (hB' 2) i2)).measurable
  obtain ⟨i1, i2, a1, a2, a3, a4, a5⟩ := hall hB hF
  obtain ⟨-, -, b1, b2, b3, b4, b5⟩ := hall hMB hFM
  set f := testFns g h x Ξ v₁ v₂
  set f' := testPl B U₁ U₂
  set K := heatConst C' J
  set Pz : ℝ → ℝ := fun ξ ↦ (1 + ‖zPt ξ‖) ^ (J + b + 21) with hPz
  have hPz0 : ∀ ξ, 0 ≤ Pz ξ := fun ξ ↦ by positivity
  set ν₃ := (scaledVol g h).prod ((scaledVol g h).prod (scaledVol g h))
  set c' := c 0 * c 1 * c 2
  have hc' : 0 ≤ c' := mul_nonneg (mul_nonneg (hc 0) (hc 1)) (hc 2)
  -- the cubic form on the surface
  have hAi : ∀ᵐ o ∂triMeas, Integrable (cubInt f (heatX g h (zPt o.1) (triPt o))) ν₃ := by
    filter_upwards [ae_triMeas] with o ho
    refine ⟨?_, (H.lintegral_cubInt_le D hc a1 ho).trans_lt ENNReal.ofReal_lt_top⟩
    have h1 := (measurable_cubInt_heatX g hh a4).comp
      (measurable_prodMk_left (x := o))
    refine h1.aestronglyMeasurable.congr (Eventually.of_forall fun p ↦ ?_)
    have hoS : o ∈ posPar := ho.1
    simp only [Function.comp_apply, indicator_of_mem hoS]
  have hAm : AEStronglyMeasurable (fun o ↦ cubA g h f o) triMeas := by
    have h1 := (measurable_cubInt_heatX g hh a4).stronglyMeasurable.integral_prod_right'
      (ν := ν₃)
    refine h1.aestronglyMeasurable.congr ?_
    filter_upwards [ae_triMeas] with o ho
    have hoS : o ∈ posPar := ho.1
    simp only [indicator_of_mem hoS, cubA, ν₃]
  -- the cubic form on the plane
  set A' : ℝ × (Fin 2 → ℝ) → ℂ := fun o ↦ ∫ p, cubInt f' (heatPl (zPt o.1) (triPt o)) p with hA'
  have hA'm : AEStronglyMeasurable A' triMeas :=
    ((measurable_cubInt_heatPl a5).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (E2 × E2 × E2)))).aestronglyMeasurable
  have hdiff : ∀ᵐ o ∂triMeas, ‖cubA g h f o - A' o‖ ≤
      h ^ 2 * (cmpConst V r * (c' * K ^ 3)) * Pz o.1 ^ 3 := by
    filter_upwards [ae_triMeas, hAi] with o ho hoi
    obtain ⟨l, hl⟩ := exists_third_le ho
    have hs := mem_Ioc_triPt ho
    have h1 := H.cubic_compare (s := triPt o) ho.1 hl (f := f) (f' := f')
      (G := heatX g h (zPt o.1) (triPt o)) (G' := heatPl (zPt o.1) (triPt o)) (c := c)
      (K := K * Pz o.1) hc (mul_nonneg hK (hPz0 _)) a1 a2 a3
      (fun j ↦ norm_heatX_le D (hs j) (zPt_re _)) (fun j ↦ norm_heatPl_le hC' J b (hs j) (zPt_re _))
      (fun j Z hZ Z' hZ' ↦ H.norm_heat_sub_le D hr' hCC (hs j) (zPt_re _) hZ hZ') hoi
      ((measurable_cubInt_heatPl a5).comp (measurable_prodMk_left (x := o))).aestronglyMeasurable
    refine h1.trans_eq ?_
    simp only [c']; ring
  have hAb : ∀ᵐ o ∂triMeas, ‖cubA g h f o‖ ≤ c' * K ^ 3 * 4 * weightConst V ^ 3 * Pz o.1 ^ 3 := by
    have hA := H.weightSpace_X.A_nonneg
    filter_upwards [ae_triMeas] with o ho
    have h1 := (eNorm_integral_le_lintegral_eNorm _).trans (H.lintegral_cubInt_le D hc a1 ho)
    rw [← ofReal_norm] at h1
    refine ((ENNReal.ofReal_le_ofReal_iff (by have := hPz0 o.1; positivity)).1 h1).trans_eq ?_
    simp only [c', hPz]; ring
  have hwfst : AEStronglyMeasurable (fun o : ℝ × (Fin 2 → ℝ) ↦ w o.1) triMeas :=
    hw.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hWi : Integrable (fun o ↦ ‖w o.1‖ * Pz o.1 ^ 3) triMeas := integrable_triMeas_fst hwW
  have hdom : ∀ {F : ℝ × (Fin 2 → ℝ) → ℂ} {k : ℝ}, AEStronglyMeasurable F triMeas →
      (∀ᵐ o ∂triMeas, ‖F o‖ ≤ k * Pz o.1 ^ 3) → Integrable (fun o ↦ w o.1 * F o) triMeas :=
    fun {F k} hFm hFb ↦ (hWi.const_mul k).mono' (hwfst.mul hFm) (hFb.mono fun o ho ↦ by
      rw [norm_mul]
      calc _ ≤ ‖w o.1‖ * (k * Pz o.1 ^ 3) := by gcongr
        _ = _ := by ring)
  have I1 := hdom hAm hAb
  have I3 := hdom (hAm.sub hA'm) hdiff
  have I2 : Integrable (fun o ↦ w o.1 * A' o) triMeas := by
    refine (I1.sub I3).congr (Eventually.of_forall fun o ↦ ?_)
    simp only [Pi.sub_apply]; ring
  -- the exact formula on the plane
  have heuc : ∫ o, w o.1 * A' o ∂triMeas = ∫ Z, prodInt (testPl (fun j p ↦ M j p * B j p) U₁ U₂) Z :=
    cubic_euclid hw hB hMB i1 i2 hM
  have hprod := H.product_compare hc b1 b2 b3 (by
    have WX := H.weightSpace_X
    refine ⟨((b4 0).mul ((b4 1).mul (b4 2))).aestronglyMeasurable, ?_⟩
    refine (lintegral_mono (enorm_prodInt_le hc WX.one_le_a b1)).trans_lt ?_
    refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hc'
      (inv_le_one_of_one_le₀ (one_le_pow₀ (WX.one_le_a y))))).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
    ((b5 0).mul ((b5 1).mul (b5 2))).aestronglyMeasurable
  have hsum : ∫ o, w o.1 * cubA g h f o ∂triMeas -
      ∫ y, prodInt (testFns g h x ΞM v₁ v₂) y ∂(scaledVol g h) =
      ∫ o, w o.1 * (cubA g h f o - A' o) ∂triMeas -
        (∫ y, prodInt (testFns g h x ΞM v₁ v₂) y ∂(scaledVol g h) -
          ∫ Z, prodInt (testPl (fun j p ↦ M j p * B j p) U₁ U₂) Z) := by
    simp only [mul_sub]
    rw [integral_sub I1 I2, heuc]
    ring
  rw [hsum]
  have hfirst : ‖∫ o, w o.1 * (cubA g h f o - A' o) ∂triMeas‖ ≤
      h ^ 2 * (cmpConst V r * (c' * K ^ 3)) * ∫ o, ‖w o.1‖ * Pz o.1 ^ 3 ∂triMeas := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hWi.const_mul _) (hdiff.mono fun o ho ↦ ?_)
    rw [norm_mul]
    calc _ ≤ ‖w o.1‖ * (h ^ 2 * (cmpConst V r * (c' * K ^ 3)) * Pz o.1 ^ 3) := by gcongr
      _ = _ := by ring
  refine (norm_sub_le _ _).trans ((add_le_add hfirst hprod).trans_eq ?_)
  · have e : c' = 2 * Cf * filtConst Cf C r ^ 2 * (N₁ * N₂) := by
      simp only [c', hcdef, testConst, Matrix.cons_val]; ring
    change _ + h ^ 2 * (prodConst C V r * c') = _
    rw [e, localConst]
    ring

end Local

end HearSurface
