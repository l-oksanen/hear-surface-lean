module

public import Solution.HearSurface.Marks.Products

/-!
# A change of frame rotates the profile

If `E'_n = E_n ∘ R` for an orthogonal map `R`, then `T_h U` placed in the frames `E'_n` is
`T_h (U ∘ R⁻¹)` placed in the frames `E_n` with the rotated cutoff `ζ ∘ R⁻¹`
(`placeFn_frame_eq`). The two cutoffs agree on `B(0, r/2)`, so the two placements agree on the
ball `B(x, r/2)` and differ by at most their exterior norms there, which tend to zero
(`isStrongProfile_place_frame'`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The cutoff `ζ ∘ R⁻¹` for an orthogonal map `R`, of the same radius. -/
def Cutoff.rotate (c : Cutoff) (R : E2 ≃ₗᵢ[ℝ] E2) : Cutoff where
  r := c.r
  ζ := c.ζ ∘ R.symm
  r_pos := c.r_pos
  smooth := c.smooth.comp R.symm.contDiff
  nonneg Z := c.nonneg _
  le_one Z := c.le_one _
  tsupport_subset := by
    intro Z hZ
    have := c.tsupport_subset (tsupport_comp_subset_preimage c.ζ R.symm.continuous hZ)
    simpa [mem_ball_zero_iff, LinearIsometryEquiv.norm_map] using this
  eq_one Z hZ := c.eq_one _ (by simpa [mem_ball_zero_iff, LinearIsometryEquiv.norm_map] using hZ)

@[simp] theorem Cutoff.rotate_r (c : Cutoff) (R : E2 ≃ₗᵢ[ℝ] E2) : (c.rotate R).r = c.r := rfl

/-- A rotated cutoff is adapted if the cutoff is. -/
theorem Cutoff.IsAdapted.rotate {c : Cutoff} {σ : ScaleSeq S} (hc : c.IsAdapted σ)
    (R : E2 ≃ₗᵢ[ℝ] E2) : (c.rotate R).IsAdapted σ := by
  obtain ⟨r, C, h1, h2⟩ := hc
  exact ⟨r, C, h1, h2⟩

variable {η : Metric S} {x : S}

theorem normalCoordW_of_frame_eq {E E' : Frame η x} {R : E2 ≃ₗᵢ[ℝ] E2}
    (hR : ∀ Z, E' Z = E (R Z)) (Z : E2) :
    normalCoordW η x E' Z = normalCoordW η x E (R Z) := by
  simp only [normalCoordW, hR]

/-- **The placement in a rotated frame**: if `E' = E ∘ R` and the normal coordinates of `E` are
injective on `B(0, r)`, then `T_h U` in the frame `E'` is `T_h (U ∘ R⁻¹)` in the frame `E` with
the cutoff `ζ ∘ R⁻¹`. -/
theorem placeFn_frame_eq {E E' : Frame η x} {R : E2 ≃ₗᵢ[ℝ] E2} (hR : ∀ Z, E' Z = E (R Z))
    {c : Cutoff} (hinj : InjOn (normalCoordW η x E) (Metric.ball 0 c.r)) (h : ℝ)
    (U : E2 → ℝ) (y : WithMetric η) :
    placeFn η x E' c h U y = placeFn η x E (c.rotate R) h (U ∘ R.symm) y := by
  have hball : ∀ Z : E2, R Z ∈ Metric.ball (0 : E2) c.r ↔ Z ∈ Metric.ball (0 : E2) c.r :=
    fun Z ↦ by simp [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  have hex : (∃ Z ∈ Metric.ball (0 : E2) c.r, normalCoordW η x E' Z = y) ↔
      (∃ W ∈ Metric.ball (0 : E2) (c.rotate R).r, normalCoordW η x E W = y) := by
    constructor
    · rintro ⟨Z, hZ, hZy⟩
      exact ⟨R Z, (hball Z).2 hZ, by rw [← normalCoordW_of_frame_eq hR]; exact hZy⟩
    · rintro ⟨W, hW, hWy⟩
      refine ⟨R.symm W, (hball _).1 (by simpa using hW), ?_⟩
      rw [normalCoordW_of_frame_eq hR, LinearIsometryEquiv.apply_symm_apply]
      exact hWy
  unfold placeFn
  by_cases hy : ∃ Z ∈ Metric.ball (0 : E2) c.r, normalCoordW η x E' Z = y
  · have hy' := hex.1 hy
    rw [dif_pos hy, dif_pos hy']
    have h1 := hy.choose_spec
    have h2 := hy'.choose_spec
    have heq : R hy.choose = hy'.choose := hinj ((hball _).2 h1.1) h2.1
      (by rw [← normalCoordW_of_frame_eq hR, h1.2, h2.2])
    rw [← heq]
    simp [Cutoff.rotate, Function.comp_apply, map_smul]
  · rw [dif_neg hy, dif_neg fun h' ↦ hy (hex.2 h')]

/-- The `L²` norm of a function vanishing almost everywhere on a ball is its norm outside the
ball. -/
theorem norm_le_extNorm_of_ae_eq_zero (s : ℝ) (u : L2 η)
    (hu : ∀ᵐ y ∂((vol η).restrict (gball η x s)), u y = 0) : ‖u‖ ≤ extNorm η x s u := by
  have hm : MeasurableSet (gball η x s) := measurableSet_gball η x s
  have hae : (u : WithMetric η → ℝ) =ᵐ[vol η] (gball η x s)ᶜ.indicator u := by
    rw [ae_restrict_iff' hm] at hu
    filter_upwards [hu] with y hy
    by_cases hys : y ∈ gball η x s
    · rw [indicator_of_notMem (by simpa using hys), hy hys]
    · rw [indicator_of_mem hys]
  rw [Lp.norm_def, eLpNorm_congr_ae hae,
    eLpNorm_indicator_eq_eLpNorm_restrict hm.compl.nullMeasurableSet]
  rfl

variable {σ : ScaleSeq S} {c : Cutoff}

/-- **A change of frame rotates the profile**: if `E'_n = E_n ∘ R` for an orthogonal map `R`,
then `T_h U` placed in the frames `E'_n` has the strong profile `U ∘ R⁻¹` in the frames
`E_n`. -/
theorem isStrongProfile_place_frame' (hc : c.IsAdapted σ) (x : ℕ → S)
    (E E' : ∀ n, Frame (σ.η n) (x n)) (R : E2 ≃ₗᵢ[ℝ] E2) (hR : ∀ n Z, E' n Z = E n (R Z))
    (U : L2E) :
    IsStrongProfile σ c x E (fun n ↦ place (σ.η n) (x n) (E' n) c (σ.h n) U)
      (Lp.compMeasurePreserving R.symm R.symm.measurePreserving U) := by
  obtain ⟨r, C, hcr, hC, hNR, hN⟩ := hc.exists
  set c' := c.rotate R
  have hc' : c'.IsAdapted σ := hc.rotate R
  set V := Lp.compMeasurePreserving R.symm R.symm.measurePreserving U
  set P' : ∀ n, L2 (σ.η n) := fun n ↦ place (σ.η n) (x n) (E n) c' (σ.h n) V
  set P : ∀ n, L2 (σ.η n) := fun n ↦ place (σ.η n) (x n) (E n) c (σ.h n) V
  have hcr2 : 0 < c.r / 2 := half_pos c.r_pos
  -- the placement in the frames `E'` is the placement with the rotated cutoff
  have h1 : ∀ᶠ n in atTop, place (σ.η n) (x n) (E' n) c (σ.h n) U = P' n := by
    filter_upwards [hN] with n hn
    have hh := σ.h_pos n
    have hNE := hn (x n) (E n)
    have hNE' := hn (x n) (E' n)
    have hinj : InjOn (normalCoordW (σ.η n) (x n) (E n)) (Metric.ball 0 c.r) :=
      hNE.injOn.mono (Metric.ball_subset_ball hcr)
    refine Lp.ext ?_
    filter_upwards [hNE'.coeFn_place hcr hh U, hNE.coeFn_place (c := c') hcr hh V,
      hNE.placeFn_congr_ae (c := c') hcr hh
        (Lp.coeFn_compMeasurePreserving U R.symm.measurePreserving)] with y e1 e2 e3
    rw [e1, e2, e3, placeFn_frame_eq (hR n) hinj]
  -- the two cutoffs give placements which agree on `B(x, r/2)`
  have h2 : ∀ᶠ n in atTop, ‖P' n - P n‖ ≤ extNorm (σ.η n) (x n) (c.r / 2) (P' n) +
      extNorm (σ.η n) (x n) (c.r / 2) (P n) := by
    filter_upwards [hN] with n hn
    have hh := σ.h_pos n
    have hNE := hn (x n) (E n)
    have hzero : ∀ᵐ y ∂((vol (σ.η n)).restrict (gball (σ.η n) (x n) (c.r / 2))),
        (P' n - P n : L2 (σ.η n)) y = 0 := by
      rw [ae_restrict_iff' (measurableSet_gball _ _ _)]
      filter_upwards [Lp.coeFn_sub (P' n) (P n), hNE.coeFn_place (c := c') hcr hh V,
        hNE.coeFn_place hcr hh V] with y e1 e2 e3 hy
      rw [e1, Pi.sub_apply, e2, e3]
      rw [← hNE.image_ball (by linarith [c.r_pos] : c.r / 2 ≤ r)] at hy
      obtain ⟨W, hW, rfl⟩ := hy
      have hWr : W ∈ Metric.ball (0 : E2) r :=
        Metric.ball_subset_ball (by linarith [c.r_pos]) hW
      rw [hNE.placeFn_normalCoordW (c := c') hcr _ _ hWr, hNE.placeFn_normalCoordW hcr _ _ hWr,
        c'.eq_one W hW, c.eq_one W hW, sub_self]
    refine (norm_le_extNorm_of_ae_eq_zero _ _ hzero).trans ?_
    unfold extNorm
    rw [eLpNorm_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub (P' n) (P n)))]
    have ha : eLpNorm (P' n) 2 ((vol (σ.η n)).restrict (gball (σ.η n) (x n) (c.r / 2))ᶜ) ≠ ⊤ :=
      ne_top_of_le_ne_top (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hb : eLpNorm (P n) 2 ((vol (σ.η n)).restrict (gball (σ.η n) (x n) (c.r / 2))ᶜ) ≠ ⊤ :=
      ne_top_of_le_ne_top (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ Measure.restrict_le_self)
    rw [← ENNReal.toReal_add ha hb]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, hb⟩) (eLpNorm_sub_le one_le_two)
  have hself : ∀ (c₀ : Cutoff), IsStrongProfile σ c₀ x E
      (fun n ↦ place (σ.η n) (x n) (E n) c₀ (σ.h n) V) V := fun c₀ ↦ by
    simp only [IsStrongProfile, sub_self, norm_zero]
    exact tendsto_const_nhds
  have hlim := (tendsto_extNorm_of_isStrongProfile hc' (hself c') hcr2).add
    (tendsto_extNorm_of_isStrongProfile hc (hself c) hcr2)
  rw [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ hlim
  filter_upwards [h1, h2] with n e1 e2
  rw [e1]
  exact e2

end HearSurface
