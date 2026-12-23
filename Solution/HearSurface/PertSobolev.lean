module

public import Solution.HearSurface.SpectralSobolev
import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Schwartz
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal

/-!
# Sobolev bounds with a length scale, and the Laplacian of a conformal background

The analytic part of item 3 of Lemma 40. A smooth function `v` has a tail bound of order `k` at
the length scale `s` if `‖v‖_{H^n} ≤ A s^{k-n}` for every `n ≤ k` (`HasTailBound`). Two
operations act on these bounds:

* the product with `1/q` keeps the order `k` if `q ≥ c > 0` and `‖q‖_{H^{j+2}} ≤ N_j s^{-j}`
  (`exists_hasTailBound_inv_mul`);
* the Laplacian of `q b_*` lowers the order `k` by `2` (`exists_hasTailBound_lapY_rescale`),
  because `Δ_{q b_*} = q⁻¹ Δ_{b_*}` in dimension two.

The energies of `q b_*` follow (`exists_leadingEnergy_rescale_le`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace Distributions

variable {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- **A tail bound of order `k`** at the length scale `s` with the constant `A`:
`‖v‖_{H^n} ≤ A s^{k-n}` for every `n ≤ k`. -/
def HasTailBound (s : ℝ) (k : ℕ) (A : ℝ) (v : C^∞⟮𝓡 2, Y; ℝ⟯) : Prop :=
  ∀ n ≤ k, sobolevNorm n v ≤ A * s ^ (k - n)

/-- The reading of `v` in the chart number `i` of the chart partition, multiplied by the
cutoff. -/
abbrev cutReading (i : Fin (chartPartition Y).N) (v : C^∞⟮𝓡 2, Y; ℝ⟯) :
    SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ :=
  (chartAt (EuclideanSpace ℝ (Fin 2)) ((chartPartition Y).c i)).cutoffPushforwardSchwartz
    (IsManifold.chart_mem_maximalAtlas ((chartPartition Y).c i)) ((chartPartition Y).ψ i)
    (complexify v)

theorem cutReading_apply (i : Fin (chartPartition Y).N) (v : C^∞⟮𝓡 2, Y; ℝ⟯)
    (z : EuclideanSpace ℝ (Fin 2)) :
    cutReading i v z = (((chartPartition Y).ψ i z *
      v ((chartAt (EuclideanSpace ℝ (Fin 2)) ((chartPartition Y).c i)).symm z) : ℝ) : ℂ) := by
  rw [cutReading, OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply, Complex.ofReal_mul]
  rfl

theorem norm_cutReading_le (i : Fin (chartPartition Y).N) (m : ℕ) (v : C^∞⟮𝓡 2, Y; ℝ⟯) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 (cutReading i v)‖ ≤ sobolevNorm m v := by
  rw [cutReading, ← chartReading_apply
    (fun i ↦ IsManifold.chart_mem_maximalAtlas ((chartPartition Y).c i))
    (chartPartition Y).ψ _ (complexify v) i]
  exact PiLp.norm_apply_le _ i

theorem sobolevNorm_le_sum (m : ℕ) (v : C^∞⟮𝓡 2, Y; ℝ⟯) :
    sobolevNorm m v ≤
      ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 (cutReading i v)‖ := by
  rw [sobolevNorm, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  simp only [chartReading_apply]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

/-- The function `v` read in the chart number `i` is smooth on the chart target. -/
theorem contDiffOn_comp_chart_symm (x : Y) (v : C^∞⟮𝓡 2, Y; ℝ⟯) :
    ContDiffOn ℝ ∞ (v ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm)
      (chartAt (EuclideanSpace ℝ (Fin 2)) x).target := by
  have h := contMDiffOn_iff_contDiffOn.mp
    ((v.contMDiff.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm x)
      fun _ _ ↦ mem_univ _)
  simpa [extChartAt_target] using h

/-- **Leibniz's rule for the cut readings.** At every point, the derivative of order `n` of the
real part of the cut reading of `r v` is at most `∑_j (n choose j) B_j ‖D^{n-j} φ‖`, if `φ` is the
cut reading of `v` and the derivatives of order `j ≤ n` of `r` in the chart are at most `B_j` on
the support of the cutoff. -/
theorem norm_iteratedFDeriv_re_cutReading_mul_le (i : Fin (chartPartition Y).N) {n : ℕ}
    {B : ℕ → ℝ} (r v w : C^∞⟮𝓡 2, Y; ℝ⟯) (hw : ∀ y, w y = r y * v y)
    (hB0 : ∀ j ≤ n, 0 ≤ B j)
    (hB : ∀ j ≤ n, ∀ z ∈ tsupport ((chartPartition Y).ψ i),
      ‖iteratedFDeriv ℝ j
        (r ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) ((chartPartition Y).c i)).symm) z‖ ≤ B j)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ n (Complex.reCLM ∘ cutReading i w) z‖ ≤
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * B j *
        ‖iteratedFDeriv ℝ (n - j) (cutReading i v) z‖ := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) ((chartPartition Y).c i) with he
  set ψ := (chartPartition Y).ψ i with hψ
  have hnn : 0 ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * B j *
      ‖iteratedFDeriv ℝ (n - j) (cutReading i v) z‖ :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hB0 j (by have := Finset.mem_range.1 hj; omega))) (norm_nonneg _)
  by_cases hz : z ∈ tsupport ψ
  · have hzT : z ∈ e.target := ψ.tsupport_subset hz
    set φ : EuclideanSpace ℝ (Fin 2) → ℝ := Complex.reCLM ∘ cutReading i v
    have hφ : ContDiff ℝ ∞ φ := Complex.reCLM.contDiff.comp ((cutReading i v).smooth ⊤)
    have hEq : (Complex.reCLM ∘ cutReading i w) = fun z ↦ (r ∘ e.symm) z * φ z := by
      funext z
      simp only [φ, Function.comp_apply, cutReading_apply, Complex.reCLM_apply,
        Complex.ofReal_re, hw]
      ring
    rw [hEq, ← iteratedFDerivWithin_of_isOpen n e.open_target hzT]
    refine (norm_iteratedFDerivWithin_mul_le (N := ∞) (contDiffOn_comp_chart_symm _ r)
      hφ.contDiffOn e.open_target.uniqueDiffOn hzT (by exact_mod_cast le_top)).trans ?_
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjn : j ≤ n := by have := Finset.mem_range.1 hj; omega
    rw [iteratedFDerivWithin_of_isOpen j e.open_target hzT,
      iteratedFDerivWithin_of_isOpen (n - j) e.open_target hzT]
    have h1 := hB j hjn z hz
    have h2 : ‖iteratedFDeriv ℝ (n - j) φ z‖ ≤ ‖iteratedFDeriv ℝ (n - j) (cutReading i v) z‖ :=
      (Complex.reCLM.norm_iteratedFDeriv_comp_left ((cutReading i v).smooth ⊤).contDiffAt
        (WithTop.coe_le_coe.2 le_top)).trans (by rw [Complex.reCLM_norm, one_mul])
    have hc : (0 : ℝ) ≤ n.choose j := Nat.cast_nonneg _
    have := hB0 j hjn
    gcongr
  · have h0 : (Complex.reCLM ∘ cutReading i w) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with y hy
      rw [Function.comp_apply, cutReading_apply, image_eq_zero_of_notMem_tsupport hy]
      simp
    rw [(h0.iteratedFDeriv ℝ n).eq_of_nhds]
    simpa using hnn

/-- **Products keep the tail bounds.** If the derivatives of order `j ≤ a` of `r` in the charts
are at most `B_j s^{-j}` on the supports of the cutoffs, and `‖v‖_{H^n} ≤ A s^{k-n}` for `n ≤ a`,
then `‖r v‖_{H^a} ≤ C A s^{k-a}`, with a constant `C` that depends on `a` and `B` only. -/
theorem exists_sobolevNorm_mul_le (a : ℕ) (B : ℕ → ℝ) (hB0 : ∀ j, 0 ≤ B j) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r v w : C^∞⟮𝓡 2, Y; ℝ⟯, (∀ y, w y = r y * v y) →
      (∀ i, ∀ j ≤ a, ∀ z ∈ tsupport ((chartPartition Y).ψ i),
        ‖iteratedFDeriv ℝ j
          (r ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) ((chartPartition Y).c i)).symm) z‖ ≤
          B j * (s ^ j)⁻¹) →
      ∀ k ≥ a, ∀ A, 0 ≤ A → (∀ n ≤ a, sobolevNorm n v ≤ A * s ^ (k - n)) →
        sobolevNorm a w ≤ C * A * s ^ (k - a) := by
  have h12 : (1 : ENNReal) < 2 := by norm_num
  have h2t : (2 : ENNReal) ≠ ⊤ := by norm_num
  obtain ⟨C1, hC1⟩ :=
    SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_sum_lpNorm_iteratedFDeriv_re_add_im
      (E := EuclideanSpace ℝ (Fin 2)) h12 h2t a
  have hC2 := fun m : ℕ ↦ SchwartzMap.exists_lpNorm_iteratedFDeriv_le_norm_toBesselPotentialSpaceCLM
      (E := EuclideanSpace ℝ (Fin 2)) h12 h2t m
  choose C2 hC2 using hC2
  set D : ℝ := ∑ n ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * B j * |C2 (n - j)|
  refine ⟨(chartPartition Y).N * (|C1| * D), mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 j)) (abs_nonneg _))),
    fun s hs r v w hw hr k hk A hA hv ↦ ?_⟩
  have hs0 := hs.1
  have hmem : ∀ (i : Fin (chartPartition Y).N) (m : ℕ) (f : C^∞⟮𝓡 2, Y; ℝ⟯),
      MemLp (iteratedFDeriv ℝ m (cutReading i f)) 2 volume := fun i m f ↦
    SchwartzMap.memLp_iteratedFDeriv (cutReading i f) m 2 two_ne_zero volume
  have hpiece : ∀ i, ‖SchwartzMap.toBesselPotentialSpaceCLM (a : ℝ) 2 (cutReading i w)‖ ≤
      |C1| * D * A * s ^ (k - a) := fun i ↦ by
    have him : (Complex.imCLM ∘ cutReading i w) = fun _ ↦ (0 : ℝ) := by
      funext z
      rw [Function.comp_apply, cutReading_apply]
      simp
    have hterm : ∀ n ∈ Finset.range (a + 1),
        lpNorm (iteratedFDeriv ℝ n (Complex.reCLM ∘ cutReading i w)) 2 volume +
          lpNorm (iteratedFDeriv ℝ n (Complex.imCLM ∘ cutReading i w)) 2 volume ≤
        (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * B j * |C2 (n - j)|) *
          (A * s ^ (k - a)) := fun n hn ↦ by
      have hna : n ≤ a := by have := Finset.mem_range.1 hn; omega
      have h0 : lpNorm (iteratedFDeriv ℝ n (Complex.imCLM ∘ cutReading i w)) 2 volume = 0 := by
        rw [him]
        have : iteratedFDeriv ℝ n (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = 0 :=
          iteratedFDeriv_zero
        rw [this, lpNorm_zero]
      rw [h0, add_zero]
      set F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun j ↦ ((n.choose j : ℝ) * (B j * (s ^ j)⁻¹)) •
        fun z ↦ ‖iteratedFDeriv ℝ (n - j) (cutReading i v) z‖
      have hF : ∀ j ∈ Finset.range (n + 1), MemLp (F j) 2 volume := fun j _ ↦
        (hmem i (n - j) v).norm.const_smul _
      have hle : lpNorm (iteratedFDeriv ℝ n (Complex.reCLM ∘ cutReading i w)) 2 volume ≤
          ∑ j ∈ Finset.range (n + 1), lpNorm (F j) 2 volume := by
        refine (lpNorm_mono_real (memLp_finsetSum' _ hF) fun z ↦ ?_).trans
          (lpNorm_sum_le hF h12.le)
        rw [Finset.sum_apply]
        exact norm_iteratedFDeriv_re_cutReading_mul_le i (B := fun j ↦ B j * (s ^ j)⁻¹) r v w hw
          (fun j _ ↦ mul_nonneg (hB0 j) (by positivity))
          (fun j hj ↦ hr i j (hj.trans hna)) z
      refine hle.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjn : j ≤ n := by have := Finset.mem_range.1 hj; omega
      have hc : 0 ≤ (n.choose j : ℝ) * (B j * (s ^ j)⁻¹) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB0 j) (by positivity))
      have h1 : lpNorm (iteratedFDeriv ℝ (n - j) (cutReading i v)) 2 volume ≤
          |C2 (n - j)| * (A * s ^ (k - (n - j))) := by
        refine (hC2 (n - j) (cutReading i v) (n - j) le_rfl).trans ?_
        refine mul_le_mul (le_abs_self _) ?_ (norm_nonneg _) (abs_nonneg _)
        exact (norm_cutReading_le i (n - j) v).trans (hv (n - j) (by omega))
      have hpow : (s ^ j)⁻¹ * s ^ (k - (n - j)) ≤ s ^ (k - a) := by
        rw [show k - (n - j) = j + (k - n) by omega, pow_add, inv_mul_cancel_left₀
          (pow_pos hs0 j).ne']
        exact pow_le_pow_of_le_one hs0.le hs.2 (by omega)
      rw [lpNorm_const_smul, lpNorm_norm (hmem i (n - j) v).aestronglyMeasurable, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg hc]
      calc (n.choose j : ℝ) * (B j * (s ^ j)⁻¹) *
            lpNorm (iteratedFDeriv ℝ (n - j) (cutReading i v)) 2 volume
          ≤ (n.choose j : ℝ) * (B j * (s ^ j)⁻¹) * (|C2 (n - j)| * (A * s ^ (k - (n - j)))) :=
            mul_le_mul_of_nonneg_left h1 hc
        _ = (n.choose j : ℝ) * B j * |C2 (n - j)| * (A * ((s ^ j)⁻¹ * s ^ (k - (n - j)))) := by
            ring
        _ ≤ (n.choose j : ℝ) * B j * |C2 (n - j)| * (A * s ^ (k - a)) := by
            have := hB0 j
            gcongr
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul] at hsum
    refine (hC1 (cutReading i w)).trans ?_
    calc _ ≤ |C1| * (D * (A * s ^ (k - a))) := by
          refine mul_le_mul (le_abs_self _) hsum (Finset.sum_nonneg fun n _ ↦ ?_) (abs_nonneg _)
          exact add_nonneg lpNorm_nonneg lpNorm_nonneg
      _ = _ := by ring
  refine (sobolevNorm_le_sum a w).trans ((Finset.sum_le_sum fun i _ ↦ hpiece i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- **Derivatives of a reciprocal at a length scale.** If `q ≥ c > 0` and
`‖q‖_{H^{j+2}} ≤ N_j s^{-j}` for `j ≤ a`, then the derivatives of order `j ≤ a` of `1/q` in the
charts are at most `B_j s^{-j}` on the supports of the cutoffs, with constants `B_j` that depend
on `c`, `N` and `a` only. -/
theorem exists_norm_iteratedFDeriv_inv_le (a : ℕ) {c : ℝ} (hc : 0 < c) (N : ℕ → ℝ) :
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q r : C^∞⟮𝓡 2, Y; ℝ⟯,
      (∀ y, c ≤ q y) → (∀ y, r y = (q y)⁻¹) →
      (∀ j ≤ a, sobolevNorm (j + 2) q ≤ N j * (s ^ j)⁻¹) →
      ∀ i, ∀ j ≤ a, ∀ z ∈ tsupport ((chartPartition Y).ψ i),
        ‖iteratedFDeriv ℝ j
          (r ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) ((chartPartition Y).c i)).symm) z‖ ≤
          B j * (s ^ j)⁻¹ := by
  have hE := fun (p : Fin (chartPartition Y).N × ℕ) ↦ exists_norm_iteratedFDeriv_le_sobolevNorm
    ((chartPartition Y).c p.1) (K := tsupport ((chartPartition Y).ψ p.1))
    ((chartPartition Y).ψ p.1).hasCompactSupport
    (by rw [extChartAt_target]; simpa using ((chartPartition Y).ψ p.1).tsupport_subset) p.2
  choose E hE using hE
  set L : ℝ := 1 + ∑ i, ∑ j ∈ Finset.range (a + 1), |E (i, j)| * |N j| with hL
  have hterm : ∀ i, ∀ j ≤ a, |E (i, j)| * |N j| ≤ L := fun i j hj ↦ by
    have h1 : |E (i, j)| * |N j| ≤ ∑ j ∈ Finset.range (a + 1), |E (i, j)| * |N j| :=
      Finset.single_le_sum (f := fun j ↦ |E (i, j)| * |N j|) (fun _ _ ↦ by positivity)
        (Finset.mem_range.2 (by omega))
    have h2 : ∑ j ∈ Finset.range (a + 1), |E (i, j)| * |N j| ≤
        ∑ i, ∑ j ∈ Finset.range (a + 1), |E (i, j)| * |N j| :=
      Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.range (a + 1), |E (i, j)| * |N j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
    linarith
  have hL1 : 1 ≤ L := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hinv : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x⁻¹) (Ioi 0) := fun x hx ↦
    (contDiffAt_inv ℝ (ne_of_gt hx)).contDiffWithinAt
  have hG := fun j : ℕ ↦ (isCompact_Icc (a := c) (b := L)).exists_bound_of_continuousOn
    (f := iteratedFDerivWithin ℝ j (fun x : ℝ ↦ x⁻¹) (Ioi 0))
    ((hinv.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
      isOpen_Ioi.uniqueDiffOn).mono fun x hx ↦ hc.trans_le hx.1)
  choose G hG using hG
  set D : ℝ := ∑ j ∈ Finset.range (a + 1), |G j|
  refine ⟨fun j ↦ (j.factorial : ℝ) * D * L ^ j, fun j ↦ by positivity,
    fun s hs q r hq hr hN i j hj z hz ↦ ?_⟩
  have hs0 := hs.1
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) ((chartPartition Y).c i) with he
  have hsymm : ⇑(extChartAt (𝓡 2) ((chartPartition Y).c i)).symm = e.symm := by simp [he]
  have hzT : z ∈ e.target := ((chartPartition Y).ψ i).tsupport_subset hz
  have hqd : ∀ l ≤ a, ‖iteratedFDeriv ℝ l (q ∘ e.symm) z‖ ≤ L * (s ^ l)⁻¹ := fun l hl ↦ by
    have h1 := hE (i, l) q z hz
    rw [hsymm] at h1
    refine h1.trans ?_
    calc E (i, l) * sobolevNorm (l + 2) q ≤ |E (i, l)| * (|N l| * (s ^ l)⁻¹) := by
          refine mul_le_mul (le_abs_self _) ((hN l hl).trans ?_) (sobolevNorm_nonneg _ _)
            (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |E (i, l)| * |N l| * (s ^ l)⁻¹ := by ring
      _ ≤ L * (s ^ l)⁻¹ := mul_le_mul_of_nonneg_right (hterm i l hl) (by positivity)
  have hrq : (r ∘ e.symm) = (fun x : ℝ ↦ x⁻¹) ∘ (q ∘ e.symm) := by
    funext z
    exact hr _
  have hq0 : (q ∘ e.symm) z ∈ Icc c L := by
    refine ⟨hq _, ?_⟩
    have := hqd 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, pow_zero, inv_one, mul_one] at this
    exact (le_abs_self _).trans this
  rw [hrq, ← iteratedFDerivWithin_of_isOpen j e.open_target hzT]
  refine (norm_iteratedFDerivWithin_comp_le (N := ∞) (t := Ioi 0) (C := D) (D := L * s⁻¹) hinv
    (contDiffOn_comp_chart_symm _ q) (by exact_mod_cast le_top) isOpen_Ioi.uniqueDiffOn
    e.open_target.uniqueDiffOn (fun w _ ↦ hc.trans_le (hq _)) hzT (fun l hl ↦ ?_)
    fun l hl1 hl ↦ ?_).trans (le_of_eq ?_)
  · refine (hG l _ hq0).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun l ↦ |G l|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  · rw [iteratedFDerivWithin_of_isOpen l e.open_target hzT, mul_pow, inv_pow]
    refine (hqd l (hl.trans hj)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_self_pow₀ hL1 (by omega)
  · rw [mul_pow, inv_pow]
    ring

/-- **Division by a smoothed factor keeps a tail bound.** If `q ≥ c > 0` and
`‖q‖_{H^{j+2}} ≤ N_j s^{-j}` for `j ≤ k`, then a tail bound of `v` of order `k` with the
constant `A` gives a tail bound of `v/q` of order `k` with the constant `C A`. -/
theorem exists_hasTailBound_inv_mul (k : ℕ) {c : ℝ} (hc : 0 < c) (N : ℕ → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q v w : C^∞⟮𝓡 2, Y; ℝ⟯,
      (∀ y, c ≤ q y) → (∀ y, w y = (q y)⁻¹ * v y) →
      (∀ j ≤ k, sobolevNorm (j + 2) q ≤ N j * (s ^ j)⁻¹) →
      ∀ A, 0 ≤ A → HasTailBound s k A v → HasTailBound s k (C * A) w := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDeriv_inv_le (Y := Y) k hc N
  have hM := fun n : ℕ ↦ exists_sobolevNorm_mul_le (Y := Y) n B hB0
  choose C hC0 hC using hM
  refine ⟨∑ n ∈ Finset.range (k + 1), C n, Finset.sum_nonneg fun n _ ↦ hC0 n,
    fun s hs q v w hq hw hN A hA hv n hn ↦ ?_⟩
  let r : C^∞⟮𝓡 2, Y; ℝ⟯ :=
    ⟨fun y ↦ (q y)⁻¹, q.contMDiff.inv₀ fun y ↦ (hc.trans_le (hq y)).ne'⟩
  have h1 := hC n s hs r v w hw (fun i j hj z hz ↦ hB s hs q r hq (fun _ ↦ rfl) hN i j
    (hj.trans hn) z hz) k hn A hA fun m hm ↦ hv m (hm.trans hn)
  refine h1.trans ?_
  have h2 : C n ≤ ∑ n ∈ Finset.range (k + 1), C n :=
    Finset.single_le_sum (f := C) (fun n _ ↦ hC0 n) (Finset.mem_range.2 (by omega))
  have := pow_nonneg hs.1.le (k - n)
  gcongr

/-- **The Laplacians of a compact family of metrics** are bounded `H^{m+2}(Y) → H^m(Y)`,
uniformly. -/
theorem exists_sobolevNorm_lapY_le_of_isCompact {K : Set (Metric Y)} (hK : IsCompact K) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ b ∈ K, ∀ f : C^∞⟮𝓡 2, Y; ℝ⟯,
      sobolevNorm m (lapY b f) ≤ C * sobolevNorm (m + 2) f := by
  obtain ⟨C, hC⟩ := exists_forall_of_eventually_of_isCompact hK
    (fun C b ↦ ∀ f : C^∞⟮𝓡 2, Y; ℝ⟯, sobolevNorm m (lapY b f) ≤ C * sobolevNorm (m + 2) f)
    (fun C C' b h hb f ↦ (hb f).trans
      (mul_le_mul_of_nonneg_right h (sobolevNorm_nonneg _ _))) fun b₀ ↦ by
    obtain ⟨C, -, hC⟩ := exists_sobolevNorm_lapY_le b₀ m
    refine ⟨1 + C, ?_⟩
    filter_upwards [eventually_sobolevNorm_lapY_sub_le b₀ m one_pos] with b hb f
    have h1 := sobolevNorm_add_le m (lapY b f - lapY b₀ f) (lapY b₀ f)
    rw [sub_add_cancel] at h1
    linarith [hb f, hC f]
  exact ⟨|C|, abs_nonneg _, fun b hb f ↦ (hC b hb f).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sobolevNorm_nonneg _ _))⟩

/-- The Laplacian of `b` at a point, computed on `Y` with the metric `b` installed. -/
theorem lapAt_eq_laplaceBeltrami (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (y : Y) :
    lapAt b f y =
      (letI : RiemannianBundle (fun x : Y ↦ TangentSpace (𝓡 2) x) := ⟨b.toRiemannianMetric⟩;
        letI : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
          (fun x : Y ↦ TangentSpace (𝓡 2) x) :=
            IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top);
        laplaceBeltrami (𝓡 2) f y) := by
  let _ : RiemannianBundle (fun x : Y ↦ TangentSpace (𝓡 2) x) := ⟨b.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : Y ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have hiso : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2)
      (WithMetric.ofWithMetric : WithMetric b → Y) := by
    refine ⟨WithMetric.contMDiff_ofWithMetric, ?_, ?_⟩
    · intro y
      rw [WithMetric.mfderiv_ofWithMetric]
      exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    · intro y v w
      exact (WithMetric.inner_def y v w).symm
  exact hiso.laplaceBeltrami_comp (x := WithMetric.toWithMetric b y)
    (f.contMDiff.contMDiffAt.of_le (by simp))

/-- **The Laplacian of a conformal metric on a surface**: `Δ_{q b} f = q⁻¹ Δ_b f`. -/
theorem lapY_rescale (b : Metric Y) {q : Y → ℝ} (hq : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ q)
    (hpos : ∀ y, 0 < q y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (y : Y) :
    lapY (b.rescale q hq hpos) f y = (q y)⁻¹ * lapY b f y := by
  rw [lapY_apply, lapY_apply, lapAt_eq_laplaceBeltrami, lapAt_eq_laplaceBeltrami]
  have h := b.laplaceBeltrami_rescale (by exact_mod_cast le_top) hq hpos (u := f) (x := y)
    (f.contMDiff.contMDiffAt.of_le (by simp))
  refine h.trans ?_
  rw [finrank_euclideanSpace_fin]
  norm_num

/-- **The Laplacian of `q b_*` lowers the order of a tail bound by two**, uniformly for `b_*` in
a compact family and for `q ≥ c > 0` with `‖q‖_{H^{j+2}} ≤ N_j s^{-j}`. -/
theorem exists_hasTailBound_lapY_rescale {K : Set (Metric Y)} (hK : IsCompact K) (k : ℕ)
    {c : ℝ} (hc : 0 < c) (N : ℕ → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ b ∈ K, ∀ (q : C^∞⟮𝓡 2, Y; ℝ⟯) (hq : ∀ y, c ≤ q y),
      (∀ j ≤ k, sobolevNorm (j + 2) q ≤ N j * (s ^ j)⁻¹) →
      ∀ (v : C^∞⟮𝓡 2, Y; ℝ⟯) (A : ℝ), 0 ≤ A → HasTailBound s (k + 2) A v →
        HasTailBound s k (C * A)
          (lapY (b.rescale q q.contMDiff fun y ↦ hc.trans_le (hq y)) v) := by
  have hL := fun n : ℕ ↦ exists_sobolevNorm_lapY_le_of_isCompact hK n
  choose CL hCL0 hCL using hL
  obtain ⟨C, hC0, hC⟩ := exists_hasTailBound_inv_mul (Y := Y) k hc N
  have hS0 : 0 ≤ ∑ n ∈ Finset.range (k + 1), CL n := Finset.sum_nonneg fun n _ ↦ hCL0 n
  refine ⟨C * ∑ n ∈ Finset.range (k + 1), CL n, mul_nonneg hC0 hS0,
    fun s hs b hb q hq hN v A hA hv ↦ ?_⟩
  rw [mul_assoc]
  refine hC s hs q (lapY b v) _ hq (fun y ↦ lapY_rescale b _ _ v y) hN _ (mul_nonneg hS0 hA)
    fun n hn ↦ ?_
  have h1 := hv (n + 2) (by omega)
  rw [show k + 2 - (n + 2) = k - n by omega] at h1
  have h2 : CL n ≤ ∑ n ∈ Finset.range (k + 1), CL n :=
    Finset.single_le_sum (f := CL) (fun n _ ↦ hCL0 n) (Finset.mem_range.2 (by omega))
  calc sobolevNorm n (lapY b v) ≤ CL n * sobolevNorm (n + 2) v := hCL n b hb v
    _ ≤ (∑ n ∈ Finset.range (k + 1), CL n) * (A * s ^ (k - n)) :=
        mul_le_mul h2 h1 (sobolevNorm_nonneg _ _) hS0
    _ = _ := by ring

/-- **Powers of the Laplacian of `q b_*`** lower the order of a tail bound by `2m`. -/
theorem exists_hasTailBound_iterate_lapY_rescale {K : Set (Metric Y)} (hK : IsCompact K)
    {c : ℝ} (hc : 0 < c) (N : ℕ → ℝ) (m : ℕ) : ∀ k : ℕ,
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ b ∈ K, ∀ (q : C^∞⟮𝓡 2, Y; ℝ⟯) (hq : ∀ y, c ≤ q y),
      (∀ j, sobolevNorm (j + 2) q ≤ N j * (s ^ j)⁻¹) →
      ∀ (v : C^∞⟮𝓡 2, Y; ℝ⟯) (A : ℝ), 0 ≤ A → HasTailBound s (k + 2 * m) A v →
        HasTailBound s k (C * A)
          ((lapY (b.rescale q q.contMDiff fun y ↦ hc.trans_le (hq y)))^[m] v) := by
  induction m with
  | zero => exact fun k ↦ ⟨1, zero_le_one, fun s _ b _ q hq _ v A _ hv ↦ by simpa using hv⟩
  | succ m ih =>
    intro k
    obtain ⟨C1, hC10, hC1⟩ := ih (k + 2)
    obtain ⟨C2, hC20, hC2⟩ := exists_hasTailBound_lapY_rescale hK k hc N
    refine ⟨C2 * C1, mul_nonneg hC20 hC10, fun s hs b hb q hq hN v A hA hv ↦ ?_⟩
    rw [Function.iterate_succ_apply', mul_assoc]
    refine hC2 s hs b hb q hq (fun j _ ↦ hN j) _ _ (mul_nonneg hC10 hA) ?_
    refine hC1 s hs b hb q hq hN v A hA ?_
    rwa [show k + 2 + 2 * m = k + 2 * (m + 1) by ring]

/-- **The `L²` norm for a conformal metric**: `∫ w² dA_{q b_*} ≤ C ‖w‖²_{H^0}`, uniformly for
`b_*` in a compact family and `0 < q ≤ Q`. -/
theorem exists_leadingEnergy_zero_rescale_le {K : Set (Metric Y)} (hK : IsCompact K) (Q : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ b ∈ K, ∀ (q : Y → ℝ) (hq : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ q)
      (hpos : ∀ y, 0 < q y), (∀ y, q y ≤ Q) → ∀ w : C^∞⟮𝓡 2, Y; ℝ⟯,
        leadingEnergy 0 (b.rescale q hq hpos) w ≤ C * sobolevNorm 0 w ^ 2 := by
  obtain ⟨C, hC⟩ := exists_leadingEnergy_le_sobolevNorm_sq hK 0
  refine ⟨|Q| * |C|, by positivity, fun b hb q hq hpos hQ w ↦ ?_⟩
  have h1 : leadingEnergy 0 (b.rescale q hq hpos) w =
      ∫ x, toWithMetricFun b ⟨q, hq⟩ x * toWithMetricFun b w x ^ 2
        ∂riemannianVolume (𝓡 2) (WithMetric b) := by
    rw [leadingEnergy_zero]
    refine (WithMetric.integral_riemannianVolume_rescale (I := 𝓡 2) (g := b) (f := q)
      (hf := hq) (hf_pos := hpos) (fun y ↦ w y ^ 2)).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    norm_num
    rfl
  have hcont : ∀ f : C^∞⟮𝓡 2, WithMetric b; ℝ⟯,
      Integrable f (riemannianVolume (𝓡 2) (WithMetric b)) := fun f ↦
    f.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw2 : Continuous fun x ↦ toWithMetricFun b w x ^ 2 :=
    (toWithMetricFun b w).contMDiff.continuous.pow 2
  have h2 : leadingEnergy 0 (b.rescale q hq hpos) w ≤ |Q| * leadingEnergy 0 b w := by
    rw [h1, leadingEnergy_zero, ← integral_const_mul]
    refine integral_mono
      (((toWithMetricFun b ⟨q, hq⟩).contMDiff.continuous.mul
        hw2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul hw2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun x ↦ ?_
    exact mul_le_mul_of_nonneg_right ((hQ _).trans (le_abs_self Q)) (sq_nonneg _)
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC b hb w).trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)

/-- The leading energy of order `2m` is the energy of order `0` of the `m`-th power of the
Laplacian. -/
theorem leadingEnergy_two_mul (b : Metric Y) (m : ℕ) (v : C^∞⟮𝓡 2, Y; ℝ⟯) :
    leadingEnergy (2 * m) b v = leadingEnergy 0 b ((lapY b)^[m] v) := by
  rw [leadingEnergy_zero, toWithMetricFun_iterate_lapY]
  simp [leadingEnergy, leadingIntegrand]

/-- **The energies of a conformal background.** Let `b_*` lie in a compact family, let
`c ≤ q ≤ Q` with `‖q‖_{H^{j+2}} ≤ N_j s^{-j}` for every `j`, and let `v` have a tail bound of
order `k + 2m` with the constant `A`. Then the energy `‖Δ^m (v/q)‖²_{L²}` for `q b_*` is at most
`C (A s^k)²`. -/
theorem exists_leadingEnergy_rescale_le {K : Set (Metric Y)} (hK : IsCompact K) {c : ℝ}
    (hc : 0 < c) (Q : ℝ) (N : ℕ → ℝ) (m k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ b ∈ K, ∀ (q : C^∞⟮𝓡 2, Y; ℝ⟯) (hq : ∀ y, c ≤ q y),
      (∀ y, q y ≤ Q) → (∀ j, sobolevNorm (j + 2) q ≤ N j * (s ^ j)⁻¹) →
      ∀ v w : C^∞⟮𝓡 2, Y; ℝ⟯, (∀ y, w y = (q y)⁻¹ * v y) →
      ∀ A : ℝ, 0 ≤ A → HasTailBound s (k + 2 * m) A v →
        leadingEnergy (2 * m) (b.rescale q q.contMDiff fun y ↦ hc.trans_le (hq y)) w ≤
          C * (A * s ^ k) ^ 2 := by
  obtain ⟨C0, hC00, hC0⟩ := exists_leadingEnergy_zero_rescale_le hK Q
  obtain ⟨C1, hC10, hC1⟩ := exists_hasTailBound_inv_mul (Y := Y) (k + 2 * m) hc N
  obtain ⟨C2, hC20, hC2⟩ := exists_hasTailBound_iterate_lapY_rescale hK hc N m k
  refine ⟨C0 * (C2 * C1) ^ 2, by positivity, fun s hs b hb q hq hQ hN v w hw A hA hv ↦ ?_⟩
  have h1 := hC1 s hs q v w hq hw (fun j _ ↦ hN j) A hA hv
  have h2 := hC2 s hs b hb q hq hN w _ (mul_nonneg hC10 hA) h1 0 (Nat.zero_le _)
  rw [leadingEnergy_two_mul]
  refine (hC0 b hb q q.contMDiff _ hQ _).trans ?_
  calc C0 * sobolevNorm 0 _ ^ 2 ≤ C0 * (C2 * (C1 * A) * s ^ (k - 0)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sobolevNorm_nonneg _ _) h2 2) hC00
    _ = _ := by rw [Nat.sub_zero]; ring

end HearSurface
