module

public import Solution.HearSurface.HeatInvariants.JetWeights

/-!
# The structure of the transport coefficients on the diagonal

`TransportData S s₀` has a function `Φ`, the squared distance for the metric `ρ b` in a chart, and
the transport coefficients `U_j`, with the equations that they satisfy near the diagonal. The
unknown function is `ρ = v s₀`.

* `TransportData.tw_Φ`, `TransportData.tw_U`: the derivatives of order `n` at the diagonal have the
  weights `n - 2` and `n + 2j`.
* `TransportData.ng_U`: `U_m(w, w) = -c_m ρ⁻¹ D^m ρ (w)` modulo the negligible products of weight
  `2m`, where `D = ρ⁻¹ ∑ b^{ij} ∂_i ∂_j` with coefficients frozen at `w`, and `c_m > 0` is
  `diagCoeff m`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Set Filter Topology JetSetup
open scoped ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {κ σ : Type*} [Fintype σ]

/-- The data of the transport equations for the metrics `ρ b` in a chart, `ρ = v s₀`. The functions
`B`, `G` are the coefficients of the inverse metric and of the metric `b`, and `c` those of the
terms of first order of the Laplacian of `b`. -/
structure TransportData (S : JetSetup κ σ) (s₀ : σ) where
  B : Fin 2 → Fin 2 → κ → E2 → ℝ
  G : Fin 2 → Fin 2 → κ → E2 → ℝ
  c : Fin 2 → κ → E2 → ℝ
  coef_B : ∀ i j, S.Coef (B i j)
  coef_dB : ∀ i j a, S.Coef fun k ↦ pdl [a] (B i j k)
  coef_G : ∀ i j, S.Coef (G i j)
  coef_c : ∀ i, S.Coef (c i)
  inv : ∀ k, ∀ w ∈ S.Ω, InvPair (fun i j ↦ B i j k w) (fun i j ↦ G i j k w)
  pos : ∀ k, ∀ w ∈ S.Ω, 0 < S.v k s₀ w
  coef_inv : S.Coef fun k x ↦ (S.v k s₀ x)⁻¹
  /-- The squared distance. -/
  Φ : κ → E2 → E2 → ℝ
  /-- The transport coefficients. -/
  U : ℕ → κ → E2 → E2 → ℝ
  sm_Φ : S.SmF Φ
  sm_U : ∀ j, S.SmF (U j)
  Φ_zero : ∀ k, ∀ w ∈ S.Ω, Φ k w w = 0
  Φ_one : ∀ k, ∀ w ∈ S.Ω, ∀ i, pdl [i] (Φ k w) w = 0
  Φ_two : ∀ k, ∀ w ∈ S.Ω, ∀ i j, pdl [i, j] (Φ k w) w = 2 * (S.v k s₀ w * G i j k w)
  U_zero : ∀ k, ∀ w ∈ S.Ω, U 0 k w w = 1
  /-- The equation `|∇Φ|² = 4Φ`. -/
  eik : ∀ k, ∀ w ∈ S.Ω, ∀ᶠ z in 𝓝 w,
    ∑ i, ∑ j, (S.v k s₀ z)⁻¹ * B i j k z * pdl [i] (Φ k w) z * pdl [j] (Φ k w) z = 4 * Φ k w z
  /-- The transport equation for `U_0`. -/
  tr_zero : ∀ k, ∀ w ∈ S.Ω, ∀ᶠ z in 𝓝 w,
    1 / 4 * (∑ i, ∑ j, (S.v k s₀ z)⁻¹ * B i j k z * pdl [i, j] (Φ k w) z +
        ∑ i, (S.v k s₀ z)⁻¹ * c i k z * pdl [i] (Φ k w) z) * U 0 k w z - U 0 k w z +
      1 / 2 * ∑ i, ∑ j, (S.v k s₀ z)⁻¹ * B i j k z * pdl [i] (Φ k w) z * pdl [j] (U 0 k w) z = 0
  /-- The transport equation for `U_{j+1}`. -/
  tr_succ : ∀ (n : ℕ) (k), ∀ w ∈ S.Ω, ∀ᶠ z in 𝓝 w,
    n * U (n + 1) k w z +
      1 / 4 * (∑ i, ∑ j, (S.v k s₀ z)⁻¹ * B i j k z * pdl [i, j] (Φ k w) z +
        ∑ i, (S.v k s₀ z)⁻¹ * c i k z * pdl [i] (Φ k w) z) * U (n + 1) k w z +
      1 / 2 * ∑ i, ∑ j, (S.v k s₀ z)⁻¹ * B i j k z * pdl [i] (Φ k w) z * pdl [j] (U (n + 1) k w) z =
    ∑ i, ∑ j, (S.v k s₀ z)⁻¹ * B i j k z * pdl [i, j] (U n k w) z +
        ∑ i, (S.v k s₀ z)⁻¹ * c i k z * pdl [i] (U n k w) z

namespace TransportData

variable {S : JetSetup κ σ} {s₀ : σ} (D : TransportData S s₀)

/-- The inverse metric `ρ⁻¹ b^{ij}`. -/
def Γ (i j : Fin 2) (k : κ) (x : E2) : ℝ := (S.v k s₀ x)⁻¹ * D.B i j k x

/-- The metric `ρ b_{ij}`. -/
def Gm (i j : Fin 2) (k : κ) (x : E2) : ℝ := S.v k s₀ x * D.G i j k x

/-- The coefficients `ρ⁻¹ c^i`. -/
def cm (i : Fin 2) (k : κ) (x : E2) : ℝ := (S.v k s₀ x)⁻¹ * D.c i k x

/-- The difference `ρ⁻¹ b^{ij}(z) - ρ⁻¹ b^{ij}(w)`. -/
def del (i j : Fin 2) (k : κ) (w z : E2) : ℝ := D.Γ i j k z - D.Γ i j k w

/-- The quadratic form of the metric at `w`. -/
def q (k : κ) (w z : E2) : ℝ := quadB (fun i j ↦ D.Gm i j k w) w z

/-- The remainder `R = Φ - q`. -/
def R (k : κ) (w z : E2) : ℝ := D.Φ k w z - D.q k w z

/-- The difference `ρ(z) - ρ(w)`. -/
def eta (_ : TransportData S s₀) (k : κ) (w z : E2) : ℝ := S.v k s₀ z - S.v k s₀ w

theorem coef_Γ (i j : Fin 2) : S.Coef (D.Γ i j) := D.coef_inv.mul (D.coef_B i j)
theorem coef_Gm (i j : Fin 2) : S.Coef (D.Gm i j) := (Coef.unknown s₀).mul (D.coef_G i j)
theorem coef_cm (i : Fin 2) : S.Coef (D.cm i) := D.coef_inv.mul (D.coef_c i)

theorem invPair (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    InvPair (fun i j ↦ D.Γ i j k w) (fun i j ↦ D.Gm i j k w) := by
  have h := D.inv k w hw
  have hp := (D.pos k w hw).ne'
  have h1 : (S.v k s₀ w)⁻¹ * S.v k s₀ w = 1 := inv_mul_cancel₀ hp
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  constructor <;> simp only [Γ, Gm]
  · rw [a1]
  · rw [a2]
  · linear_combination h1 * (D.B 0 0 k w * D.G 0 0 k w + D.B 0 1 k w * D.G 0 1 k w) + a3
  · linear_combination h1 * (D.B 0 0 k w * D.G 0 1 k w + D.B 0 1 k w * D.G 1 1 k w) + a4
  · linear_combination h1 * (D.B 0 1 k w * D.G 0 0 k w + D.B 1 1 k w * D.G 0 1 k w) + a5
  · linear_combination h1 * (D.B 0 1 k w * D.G 0 1 k w + D.B 1 1 k w * D.G 1 1 k w) + a6

/-! ### Smoothness, weights and vanishing orders of the elementary functions -/

theorem sm_q : S.SmF D.q := fun _ _ _ ↦ Sm.quadB _
theorem sm_R : S.SmF D.R := D.sm_Φ.sub D.sm_q
theorem sm_del (i j : Fin 2) : S.SmF (D.del i j) := (SmF.base (D.coef_Γ i j)).sub (SmF.const _)
theorem sm_eta : S.SmF D.eta := (SmF.base (Coef.unknown s₀)).sub (SmF.const _)

theorem T_del {i j : Fin 2} {l : List (Fin 2)} (hl : l ≠ []) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    T l (D.del i j) k w = pdl l (D.Γ i j k) w := by
  have h := T_sub (S := S) (SmF.base (D.coef_Γ i j)) (SmF.const (D.Γ i j)) l k hw
  refine h.trans ?_
  have : T l (fun k w _ ↦ D.Γ i j k w) k w = 0 := pd_const _ hl w
  rw [this, sub_zero]; rfl

theorem T_eta {l : List (Fin 2)} (hl : l ≠ []) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    T l D.eta k w = pdl l (S.v k s₀) w := by
  have h := T_sub (S := S) (SmF.base (Coef.unknown s₀)) (SmF.const fun k ↦ S.v k s₀) l k hw
  refine h.trans ?_
  have : T l (fun k w _ ↦ S.v k s₀ w) k w = 0 := pd_const _ hl w
  rw [this, sub_zero]; rfl

theorem van_del (i j : Fin 2) : S.Van 1 (D.del i j) := fun l hl k w _ ↦ by
  rw [List.length_eq_zero_iff.1 (Nat.lt_one_iff.1 hl)]
  exact sub_self _

theorem tw_del (i j : Fin 2) (K : ℕ) : S.TW K 0 (D.del i j) :=
  (TW.base (D.coef_Γ i j) K).sub (SmF.base (D.coef_Γ i j)) (SmF.const _)
    (TW.const (D.coef_Γ i j) K)

theorem T_q {l : List (Fin 2)} (hl : l.length ≠ 2) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    T l D.q k w = 0 := pd_quadB_eq_zero (D.invPair k hw).symG hl

theorem T_q_two (i j : Fin 2) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    T [i, j] D.q k w = 2 * D.Gm i j k w := pd2_quadB (D.invPair k hw).symG i j w

theorem tw_q (K : ℕ) : S.TW K (-2) D.q := fun l _ ↦ by
  by_cases h : l.length = 2
  · obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 h
    exact (((Coef.const 2).mul (D.coef_Gm i j)).w (by simp)).congr fun k w hw ↦ D.T_q_two i j k hw
  · exact js_of_eq_zero fun k w hw ↦ D.T_q h k hw

theorem van_q : S.Van 2 D.q := fun l hl k _ hw ↦ D.T_q (by omega) k hw

theorem T_Φ {l : List (Fin 2)} (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    T l D.Φ k w = T l D.q k w + T l D.R k w := by
  rw [show T l D.R k w = T l D.Φ k w - T l D.q k w from T_sub D.sm_Φ D.sm_q l k hw]; ring

theorem van_Φ : S.Van 2 D.Φ := fun l hl k w hw ↦ by
  match l, hl with
  | [], _ => exact D.Φ_zero k w hw
  | [i], _ => exact D.Φ_one k w hw i

theorem van_R : S.Van 3 D.R := fun l hl k w hw ↦ by
  have h : T l D.R k w = T l D.Φ k w - T l D.q k w := T_sub D.sm_Φ D.sm_q l k hw
  rw [h]
  by_cases h2 : l.length = 2
  · obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 h2
    rw [D.T_q_two i j k hw]
    exact sub_eq_zero.2 (D.Φ_two k w hw i j)
  · rw [D.van_Φ l (by omega) k w hw, D.T_q h2 k hw, sub_zero]

/-! ### The equation of the remainder -/

theorem pd_R (l : List (Fin 2)) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    ∀ᶠ z in 𝓝 w, pdl l (D.R k w) z = pdl l (D.Φ k w) z - pdl l (D.q k w) z :=
  pd_sub (D.sm_Φ k w hw) (D.sm_q k w hw) l

/-- The nonlinear term with the difference of the coefficients. -/
def F1 (k : κ) (w z : E2) : ℝ :=
  ∑ i, ∑ j, D.del i j k w z * (pdl [i] (D.Φ k w) z * pdl [j] (D.Φ k w) z)

/-- The nonlinear term of the remainder. -/
def F2 (k : κ) (w z : E2) : ℝ :=
  ∑ i, ∑ j, D.Γ i j k w * (pdl [i] (D.R k w) z * pdl [j] (D.R k w) z)

theorem sm_F1 : S.SmF D.F1 := SmF.sum _ fun i _ ↦ SmF.sum _ fun j _ ↦
  (D.sm_del i j).mul ((D.sm_Φ.pdl [i]).mul (D.sm_Φ.pdl [j]))

theorem sm_F2 : S.SmF D.F2 := SmF.sum _ fun i _ ↦ SmF.sum _ fun j _ ↦
  (SmF.const _).mul ((D.sm_R.pdl [i]).mul (D.sm_R.pdl [j]))

theorem eq_R (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    ∀ᶠ z in 𝓝 w, 4 * eul w (D.R k w) z - 4 * D.R k w z + D.F1 k w z + D.F2 k w z = 0 := by
  have h := D.invPair k hw
  filter_upwards [D.eik k w hw, D.pd_R [0] k hw, D.pd_R [1] k hw] with z h1 h2 h3
  have h4 : ∀ i, pdl [i] (D.q k w) z = ∑ j, 2 * D.Gm i j k w * (z j - w j) :=
    fun i ↦ pd1_quadB h.symG i z
  have h1' : ∑ i, ∑ j, D.Γ i j k z * pdl [i] (D.Φ k w) z * pdl [j] (D.Φ k w) z = 4 * D.Φ k w z := h1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  have h5 : D.R k w z = D.Φ k w z - ∑ i, ∑ j, D.Gm i j k w * ((z i - w i) * (z j - w j)) := rfl
  simp only [F1, F2, eul, h2, h3, h4, h5, del, Fin.sum_univ_two] at h1' ⊢
  rw [← a1, ← a2] at *
  set P0 := pdl [0] (D.Φ k w) z
  set P1 := pdl [1] (D.Φ k w) z
  set g0 := D.Gm 0 0 k w
  set g1 := D.Gm 0 1 k w
  set g2 := D.Gm 1 1 k w
  set x := z 0 - w 0
  set y := z 1 - w 1
  linear_combination h1' + (-4 * P0 + 4 * (g0 * x + g1 * y)) * x * a3 +
    (-4 * P0 + 4 * (g0 * x + g1 * y)) * y * a4 + (-4 * P1 + 4 * (g1 * x + g2 * y)) * x * a5 +
    (-4 * P1 + 4 * (g1 * x + g2 * y)) * y * a6

theorem T_eq_R (l : List (Fin 2)) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    4 * ((l.length : ℝ) - 1) * T l D.R k w = -T l D.F1 k w - T l D.F2 k w := by
  have s1 : S.SmF fun k w z ↦ 4 * eul w (D.R k w) z :=
    (SmF.const fun _ _ ↦ 4).mul fun k w hw ↦ (D.sm_R k w hw).eul
  have s2 : S.SmF fun k w z ↦ 4 * D.R k w z := (SmF.const fun _ _ ↦ 4).mul D.sm_R
  have h1 : T l (fun k w z ↦ 4 * eul w (D.R k w) z - 4 * D.R k w z + D.F1 k w z + D.F2 k w z) k w
      = 0 := by
    have h2 := T_congr (S := S) (H := fun _ _ _ ↦ (0 : ℝ)) (fun k w hw ↦ D.eq_R k hw) l k hw
    refine h2.trans ?_
    rcases eq_or_ne l [] with rfl | hl
    · rfl
    · exact pd_const _ hl w
  rw [T_add ((s1.sub s2).add D.sm_F1) D.sm_F2 l k hw, T_add (s1.sub s2) D.sm_F1 l k hw,
    T_sub s1 s2 l k hw,
    T_const_mul (S := S) (F := fun k w ↦ eul w (D.R k w)) (fun k w hw ↦ (D.sm_R k w hw).eul)
      (fun _ _ ↦ 4) l k hw,
    T_const_mul D.sm_R (fun _ _ ↦ 4) l k hw] at h1
  have h3 : T l (fun k w ↦ eul w (D.R k w)) k w = l.length * T l D.R k w := pd_eul (D.sm_R k w hw) l
  rw [h3] at h1
  linear_combination h1

/-- **The derivatives of the squared distance** of order `n` have weight `n - 2`. -/
theorem tw_Φ (K : ℕ) : S.TW K (-2) D.Φ := by
  induction K with
  | zero => exact fun l hl ↦ by omega
  | succ K ih =>
    have hR : S.TW K (-2) D.R := ih.sub D.sm_Φ D.sm_q (D.tw_q K)
    have key : S.TW (K + 1) (-2) D.R := fun l hl ↦ by
      by_cases h3 : l.length < 3
      · exact js_of_eq_zero fun k w hw ↦ D.van_R l h3 k w hw
      have hK : 3 ≤ K := by omega
      have p1 : ∀ i, S.TW (K - 1) (-1) fun k w ↦ pdl [i] (D.Φ k w) := fun i ↦
        ih.pdl [i] (by simp; omega) (by simp)
      have v1 : ∀ i, S.Van 1 fun k w ↦ pdl [i] (D.Φ k w) := fun i ↦ D.van_Φ.pdl [i] (by simp)
      have p2 : ∀ i, S.TW (K - 1) (-1) fun k w ↦ pdl [i] (D.R k w) := fun i ↦
        hR.pdl [i] (by simp; omega) (by simp)
      have v2 : ∀ i, S.Van 2 fun k w ↦ pdl [i] (D.R k w) := fun i ↦ D.van_R.pdl [i] (by simp)
      have f1 : S.TW (K + 1) (-2) D.F1 := TW.sum _ (fun i _ ↦ SmF.sum _ fun j _ ↦
          (D.sm_del i j).mul ((D.sm_Φ.pdl [i]).mul (D.sm_Φ.pdl [j]))) fun i _ ↦
        TW.sum _ (fun j _ ↦ (D.sm_del i j).mul ((D.sm_Φ.pdl [i]).mul (D.sm_Φ.pdl [j]))) fun j _ ↦
          (D.tw_del i j (K + 1)).mul (r' := 2) (p := 0) (q := -2) (K₂ := K) (D.sm_del i j)
            ((D.sm_Φ.pdl [i]).mul (D.sm_Φ.pdl [j])) (D.van_del i j)
            ((p1 i).mul (D.sm_Φ.pdl [i]) (D.sm_Φ.pdl [j]) (v1 i) (p1 j) (v1 j) (by omega) (by omega)
              (by norm_num))
            (Van.mul (D.sm_Φ.pdl [i]) (D.sm_Φ.pdl [j]) (v1 i) (v1 j)) (by omega) (by omega)
              (by norm_num)
      have f2 : S.TW (K + 1) (-2) D.F2 := TW.sum _ (fun i _ ↦ SmF.sum _ fun j _ ↦
          (SmF.const _).mul ((D.sm_R.pdl [i]).mul (D.sm_R.pdl [j]))) fun i _ ↦
        TW.sum _ (fun j _ ↦ (SmF.const _).mul ((D.sm_R.pdl [i]).mul (D.sm_R.pdl [j]))) fun j _ ↦
          TW.coef_mul ((D.sm_R.pdl [i]).mul (D.sm_R.pdl [j])) (D.coef_Γ i j)
            ((p2 i).mul (D.sm_R.pdl [i]) (D.sm_R.pdl [j]) (v2 i) (p2 j) (v2 j) (by omega) (by omega)
              (by norm_num))
      refine (((f1 l hl).neg.sub (f2 l hl)).const_mul (4 * ((l.length : ℝ) - 1))⁻¹).congr
        fun k w hw ↦ ?_
      rw [← D.T_eq_R l k hw, inv_mul_cancel_left₀]
      have : (3 : ℝ) ≤ l.length := by exact_mod_cast not_lt.1 h3
      have : (0 : ℝ) < 4 * ((l.length : ℝ) - 1) := by linarith
      exact this.ne'
    exact fun l hl ↦ ((D.tw_q (K + 1) l hl).add (key l hl)).congr fun k w hw ↦ D.T_Φ k hw

theorem tw_R (K : ℕ) : S.TW K (-2) D.R := (D.tw_Φ K).sub D.sm_Φ D.sm_q (D.tw_q K)

theorem tw_dΦ (K : ℕ) (i : Fin 2) : S.TW K (-1) fun k w ↦ pdl [i] (D.Φ k w) :=
  (D.tw_Φ (K + 1)).pdl [i] (by simp) (by simp)

theorem van_dΦ (i : Fin 2) : S.Van 1 fun k w ↦ pdl [i] (D.Φ k w) := D.van_Φ.pdl [i] (by simp)

theorem tw_dR (K : ℕ) (i : Fin 2) : S.TW K (-1) fun k w ↦ pdl [i] (D.R k w) :=
  (D.tw_R (K + 1)).pdl [i] (by simp) (by simp)

theorem van_dR (i : Fin 2) : S.Van 2 fun k w ↦ pdl [i] (D.R k w) := D.van_R.pdl [i] (by simp)

/-! ### The transport equations -/

/-- The function `¼ ΔΦ - 1`. -/
def St (k : κ) (w z : E2) : ℝ :=
  1 / 4 * (∑ i, ∑ j, D.del i j k w z * pdl [i, j] (D.Φ k w) z +
    ∑ i, ∑ j, D.Γ i j k w * pdl [i, j] (D.R k w) z + ∑ i, D.cm i k z * pdl [i] (D.Φ k w) z)

/-- The vector field `½ ∇Φ - h`. -/
def Y (j : Fin 2) (k : κ) (w z : E2) : ℝ :=
  1 / 2 * (∑ i, D.del i j k w z * pdl [i] (D.Φ k w) z + ∑ i, D.Γ i j k w * pdl [i] (D.R k w) z)

/-- The Laplacian of `U_j`. -/
def LU (n : ℕ) (k : κ) (w z : E2) : ℝ :=
  ∑ i, ∑ j, D.Γ i j k z * pdl [i, j] (D.U n k w) z + ∑ i, D.cm i k z * pdl [i] (D.U n k w) z

theorem lap_eq (k : κ) {w : E2} (hw : w ∈ S.Ω) : ∀ᶠ z in 𝓝 w,
    1 / 4 * (∑ i, ∑ j, D.Γ i j k z * pdl [i, j] (D.Φ k w) z +
      ∑ i, D.cm i k z * pdl [i] (D.Φ k w) z) = 1 + D.St k w z := by
  have h := D.invPair k hw
  filter_upwards [D.pd_R [0, 0] k hw, D.pd_R [0, 1] k hw, D.pd_R [1, 0] k hw, D.pd_R [1, 1] k hw]
    with z h1 h2 h3 h4
  have h5 : ∀ i j, pdl [i, j] (D.q k w) z = 2 * D.Gm i j k w := fun i j ↦ pd2_quadB h.symG i j z
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  simp only [St, del, Fin.sum_univ_two, h1, h2, h3, h4, h5]
  rw [← a1, ← a2]
  linear_combination 1 / 2 * a3 + 1 / 2 * a6

theorem grad_eq (k : κ) {w : E2} (hw : w ∈ S.Ω) (f : E2 → ℝ) : ∀ᶠ z in 𝓝 w,
    1 / 2 * ∑ i, ∑ j, D.Γ i j k z * pdl [i] (D.Φ k w) z * pdl [j] f z =
      eul w f z + ∑ j, D.Y j k w z * pdl [j] f z := by
  have h := D.invPair k hw
  filter_upwards [D.pd_R [0] k hw, D.pd_R [1] k hw] with z h2 h3
  have h4 : ∀ i, pdl [i] (D.q k w) z = ∑ j, 2 * D.Gm i j k w * (z j - w j) :=
    fun i ↦ pd1_quadB h.symG i z
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  simp only [Y, del, eul, Fin.sum_univ_two, h2, h3, h4]
  rw [← a1, ← a2]
  linear_combination pdl [0] f z * ((z 0 - w 0) * a3 + (z 1 - w 1) * a4) +
    pdl [1] f z * ((z 0 - w 0) * a5 + (z 1 - w 1) * a6)

theorem sm_St : S.SmF D.St := (SmF.const fun _ _ ↦ 1 / 4).mul
  (((SmF.sum _ fun i _ ↦ SmF.sum _ fun j _ ↦ (D.sm_del i j).mul (D.sm_Φ.pdl [i, j])).add
    (SmF.sum _ fun i _ ↦ SmF.sum _ fun j _ ↦ (SmF.const _).mul (D.sm_R.pdl [i, j]))).add
      (SmF.sum _ fun i _ ↦ (SmF.base (D.coef_cm i)).mul (D.sm_Φ.pdl [i])))

theorem sm_Y (j : Fin 2) : S.SmF (D.Y j) := (SmF.const fun _ _ ↦ 1 / 2).mul
  ((SmF.sum _ fun i _ ↦ (D.sm_del i j).mul (D.sm_Φ.pdl [i])).add
    (SmF.sum _ fun i _ ↦ (SmF.const _).mul (D.sm_R.pdl [i])))

theorem sm_LU (n : ℕ) : S.SmF (D.LU n) :=
  (SmF.sum _ fun i _ ↦ SmF.sum _ fun j _ ↦ (SmF.base (D.coef_Γ i j)).mul ((D.sm_U n).pdl [i, j])).add
    (SmF.sum _ fun i _ ↦ (SmF.base (D.coef_cm i)).mul ((D.sm_U n).pdl [i]))

/-- The term `∑ Y^l ∂_l U_n`. -/
def YU (n : ℕ) (k : κ) (w z : E2) : ℝ := ∑ j, D.Y j k w z * pdl [j] (D.U n k w) z

theorem sm_YU (n : ℕ) : S.SmF (D.YU n) :=
  SmF.sum _ fun j _ ↦ (D.sm_Y j).mul ((D.sm_U n).pdl [j])

theorem eq_U_zero (k : κ) {w : E2} (hw : w ∈ S.Ω) : ∀ᶠ z in 𝓝 w,
    eul w (D.U 0 k w) z = -(D.St k w z * D.U 0 k w z) - D.YU 0 k w z := by
  filter_upwards [D.tr_zero k w hw, D.lap_eq k hw, D.grad_eq k hw (D.U 0 k w)] with z h1 h2 h3
  simp only [Γ, cm] at h2 h3
  rw [h2, h3] at h1
  simp only [YU]
  linear_combination h1

theorem eq_U_succ (n : ℕ) (k : κ) {w : E2} (hw : w ∈ S.Ω) : ∀ᶠ z in 𝓝 w,
    eul w (D.U (n + 1) k w) z = D.LU n k w z - (n + 1) * D.U (n + 1) k w z -
      D.St k w z * D.U (n + 1) k w z - D.YU (n + 1) k w z := by
  filter_upwards [D.tr_succ n k w hw, D.lap_eq k hw, D.grad_eq k hw (D.U (n + 1) k w)]
    with z h1 h2 h3
  simp only [Γ, cm] at h2 h3
  rw [h2, h3] at h1
  simp only [YU, LU, Γ, cm]
  linear_combination h1

theorem T_eq_U_zero (l : List (Fin 2)) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    (l.length : ℝ) * T l (D.U 0) k w =
      -T l (fun k w z ↦ D.St k w z * D.U 0 k w z) k w - T l (D.YU 0) k w := by
  have s1 := D.sm_St.mul (D.sm_U 0)
  have s2 : S.SmF fun k w z ↦ (-1) * (D.St k w z * D.U 0 k w z) := (SmF.const fun _ _ ↦ (-1)).mul s1
  have h1 := T_congr (S := S) (F := fun k w ↦ eul w (D.U 0 k w))
    (H := fun k w z ↦ (-1) * (D.St k w z * D.U 0 k w z) - D.YU 0 k w z) (fun k w hw ↦ by
      filter_upwards [D.eq_U_zero k hw] with z hz; rw [hz]; ring) l k hw
  rw [T_sub s2 (D.sm_YU 0) l k hw, T_const_mul s1 (fun _ _ ↦ -1) l k hw] at h1
  have h3 : T l (fun k w ↦ eul w (D.U 0 k w)) k w = l.length * T l (D.U 0) k w :=
    pd_eul (D.sm_U 0 k w hw) l
  rw [h3] at h1
  rw [h1]; ring

theorem T_eq_U_succ (n : ℕ) (l : List (Fin 2)) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    ((n : ℝ) + 1 + l.length) * T l (D.U (n + 1)) k w = T l (D.LU n) k w -
      T l (fun k w z ↦ D.St k w z * D.U (n + 1) k w z) k w - T l (D.YU (n + 1)) k w := by
  have s1 := D.sm_St.mul (D.sm_U (n + 1))
  have s2 : S.SmF fun k w z ↦ ((n : ℝ) + 1) * D.U (n + 1) k w z :=
    (SmF.const fun _ _ ↦ (n : ℝ) + 1).mul (D.sm_U (n + 1))
  have h1 := T_congr (S := S) (F := fun k w ↦ eul w (D.U (n + 1) k w))
    (fun k w hw ↦ D.eq_U_succ n k hw) l k hw
  rw [T_sub (((D.sm_LU n).sub s2).sub s1) (D.sm_YU (n + 1)) l k hw,
    T_sub ((D.sm_LU n).sub s2) s1 l k hw, T_sub (D.sm_LU n) s2 l k hw,
    T_const_mul (D.sm_U (n + 1)) (fun _ _ ↦ (n : ℝ) + 1) l k hw] at h1
  have h3 : T l (fun k w ↦ eul w (D.U (n + 1) k w)) k w = l.length * T l (D.U (n + 1)) k w :=
    pd_eul (D.sm_U (n + 1) k w hw) l
  rw [h3] at h1
  linear_combination h1

theorem tw_St (K : ℕ) : S.TW K 0 D.St := by
  refine TW.coef_mul (a := fun _ _ ↦ 1 / 4) (((SmF.sum _ fun i _ ↦ SmF.sum _ fun j _ ↦
    (D.sm_del i j).mul (D.sm_Φ.pdl [i, j])).add (SmF.sum _ fun i _ ↦ SmF.sum _ fun j _ ↦
    (SmF.const _).mul (D.sm_R.pdl [i, j]))).add
      (SmF.sum _ fun i _ ↦ (SmF.base (D.coef_cm i)).mul (D.sm_Φ.pdl [i]))) (Coef.const _) ?_
  have d2 : ∀ i j, S.TW K 0 fun k w ↦ pdl [i, j] (D.Φ k w) := fun i j ↦
    (D.tw_Φ (K + 2)).pdl [i, j] (by simp) (by simp)
  have d3 : ∀ i j, S.TW K 0 fun k w ↦ pdl [i, j] (D.R k w) := fun i j ↦
    (D.tw_R (K + 2)).pdl [i, j] (by simp) (by simp)
  refine TW.add ((SmF.sum _ fun i _ ↦ SmF.sum _ fun j _ ↦
    (D.sm_del i j).mul (D.sm_Φ.pdl [i, j])).add (SmF.sum _ fun i _ ↦ SmF.sum _ fun j _ ↦
    (SmF.const _).mul (D.sm_R.pdl [i, j])))
      (SmF.sum _ fun i _ ↦ (SmF.base (D.coef_cm i)).mul (D.sm_Φ.pdl [i])) (TW.add
      (SmF.sum _ fun i _ ↦ SmF.sum _ fun j _ ↦ (D.sm_del i j).mul (D.sm_Φ.pdl [i, j]))
      (SmF.sum _ fun i _ ↦ SmF.sum _ fun j _ ↦ (SmF.const _).mul (D.sm_R.pdl [i, j])) ?_ ?_) ?_
  · exact TW.sum _ (fun i _ ↦ SmF.sum _ fun j _ ↦ (D.sm_del i j).mul (D.sm_Φ.pdl [i, j])) fun i _ ↦
      TW.sum _ (fun j _ ↦ (D.sm_del i j).mul (D.sm_Φ.pdl [i, j])) fun j _ ↦
        (D.tw_del i j K).mul (D.sm_del i j) (D.sm_Φ.pdl [i, j]) Van.zero (d2 i j) Van.zero
          (by omega) (by omega) (by norm_num)
  · exact TW.sum _ (fun i _ ↦ SmF.sum _ fun j _ ↦ (SmF.const _).mul (D.sm_R.pdl [i, j])) fun i _ ↦
      TW.sum _ (fun j _ ↦ (SmF.const _).mul (D.sm_R.pdl [i, j])) fun j _ ↦
        TW.coef_mul (D.sm_R.pdl [i, j]) (D.coef_Γ i j) (d3 i j)
  · exact TW.sum _ (fun i _ ↦ (SmF.base (D.coef_cm i)).mul (D.sm_Φ.pdl [i])) fun i _ ↦
      (TW.base (D.coef_cm i) K).mul (SmF.base (D.coef_cm i)) (D.sm_Φ.pdl [i]) Van.zero (D.tw_dΦ K i)
        Van.zero (by omega) (by omega) (by norm_num)

theorem van_St : S.Van 1 D.St := by
  have h2 : S.Van 1 fun k w z ↦ ∑ i, ∑ j, D.del i j k w z * pdl [i, j] (D.Φ k w) z :=
    Van.sum _ (fun i _ ↦ SmF.sum _ fun j _ ↦ (D.sm_del i j).mul (D.sm_Φ.pdl [i, j])) fun i _ ↦
      Van.sum _ (fun j _ ↦ (D.sm_del i j).mul (D.sm_Φ.pdl [i, j])) fun j _ ↦
        Van.mul (r' := 0) (D.sm_del i j) (D.sm_Φ.pdl [i, j]) (D.van_del i j) Van.zero
  have h3 : S.Van 1 fun k w z ↦ ∑ i, ∑ j, D.Γ i j k w * pdl [i, j] (D.R k w) z :=
    Van.sum _ (fun i _ ↦ SmF.sum _ fun j _ ↦ (SmF.const _).mul (D.sm_R.pdl [i, j])) fun i _ ↦
      Van.sum _ (fun j _ ↦ (SmF.const _).mul (D.sm_R.pdl [i, j])) fun j _ ↦
        Van.coef_mul (D.sm_R.pdl [i, j]) _ (D.van_R.pdl [i, j] (by simp))
  have h4 : S.Van 1 fun k w z ↦ ∑ i, D.cm i k z * pdl [i] (D.Φ k w) z :=
    Van.sum _ (fun i _ ↦ (SmF.base (D.coef_cm i)).mul (D.sm_Φ.pdl [i])) fun i _ ↦
      Van.mul (r := 0) (SmF.base (D.coef_cm i)) (D.sm_Φ.pdl [i]) Van.zero (D.van_dΦ i)
  have k2 := SmF.sum (S := S) Finset.univ fun i _ ↦ SmF.sum Finset.univ fun j _ ↦
    (D.sm_del i j).mul (D.sm_Φ.pdl [i, j])
  have k3 := SmF.sum (S := S) Finset.univ fun i _ ↦ SmF.sum Finset.univ fun j _ ↦
    (SmF.const (S := S) (D.Γ i j)).mul (D.sm_R.pdl [i, j])
  have k4 := SmF.sum (S := S) Finset.univ fun i _ ↦ (SmF.base (D.coef_cm i)).mul (D.sm_Φ.pdl [i])
  exact Van.coef_mul ((k2.add k3).add k4) (fun _ _ ↦ 1 / 4) ((h2.add k2 k3 h3).add (k2.add k3) k4 h4)

theorem tw_Y (j : Fin 2) (K : ℕ) : S.TW K (-1) (D.Y j) := by
  have k2 := SmF.sum (S := S) Finset.univ fun i _ ↦ (D.sm_del i j).mul (D.sm_Φ.pdl [i])
  have k3 := SmF.sum (S := S) Finset.univ fun i _ ↦
    (SmF.const (S := S) (D.Γ i j)).mul (D.sm_R.pdl [i])
  refine TW.coef_mul (a := fun _ _ ↦ 1 / 2) (k2.add k3) (Coef.const _) (TW.add k2 k3 ?_ ?_)
  · exact TW.sum _ (fun i _ ↦ (D.sm_del i j).mul (D.sm_Φ.pdl [i])) fun i _ ↦
      (D.tw_del i j K).mul (D.sm_del i j) (D.sm_Φ.pdl [i]) Van.zero (D.tw_dΦ K i) Van.zero
        (by omega) (by omega) (by norm_num)
  · exact TW.sum _ (fun i _ ↦ (SmF.const _).mul (D.sm_R.pdl [i])) fun i _ ↦
      TW.coef_mul (D.sm_R.pdl [i]) (D.coef_Γ i j) (D.tw_dR K i)

theorem van_Y (j : Fin 2) : S.Van 2 (D.Y j) := by
  have k2 := SmF.sum (S := S) Finset.univ fun i _ ↦ (D.sm_del i j).mul (D.sm_Φ.pdl [i])
  have k3 := SmF.sum (S := S) Finset.univ fun i _ ↦
    (SmF.const (S := S) (D.Γ i j)).mul (D.sm_R.pdl [i])
  refine Van.coef_mul (k2.add k3) (fun _ _ ↦ 1 / 2) (Van.add k2 k3 ?_ ?_)
  · exact Van.sum _ (fun i _ ↦ (D.sm_del i j).mul (D.sm_Φ.pdl [i])) fun i _ ↦
      Van.mul (D.sm_del i j) (D.sm_Φ.pdl [i]) (D.van_del i j) (D.van_dΦ i)
  · exact Van.sum _ (fun i _ ↦ (SmF.const _).mul (D.sm_R.pdl [i])) fun i _ ↦
      Van.coef_mul (D.sm_R.pdl [i]) _ (D.van_dR i)

theorem tw_LU {n K : ℕ} (h : S.TW (K + 2) (2 * n) (D.U n)) : S.TW K (2 * n + 2) (D.LU n) := by
  have k2 := SmF.sum (S := S) Finset.univ fun i _ ↦ SmF.sum Finset.univ fun j _ ↦
    (SmF.base (D.coef_Γ i j)).mul ((D.sm_U n).pdl [i, j])
  have k3 := SmF.sum (S := S) Finset.univ fun i _ ↦
    (SmF.base (D.coef_cm i)).mul ((D.sm_U n).pdl [i])
  refine TW.add k2 k3 ?_ ?_
  · exact TW.sum _ (fun i _ ↦ SmF.sum _ fun j _ ↦
        (SmF.base (D.coef_Γ i j)).mul ((D.sm_U n).pdl [i, j])) fun i _ ↦
      TW.sum _ (fun j _ ↦ (SmF.base (D.coef_Γ i j)).mul ((D.sm_U n).pdl [i, j])) fun j _ ↦
        (TW.base (D.coef_Γ i j) K).mul (SmF.base (D.coef_Γ i j)) ((D.sm_U n).pdl [i, j]) Van.zero
          (q := 2 * n + 2) (K₂ := K) (h.pdl [i, j] (by simp) (by simp; omega)) Van.zero (by omega) (by omega)
            (by omega)
  · exact TW.sum _ (fun i _ ↦ (SmF.base (D.coef_cm i)).mul ((D.sm_U n).pdl [i])) fun i _ ↦
      (TW.base (D.coef_cm i) K).mul (SmF.base (D.coef_cm i)) ((D.sm_U n).pdl [i]) Van.zero
        (q := 2 * n + 2) (K₂ := K) (h.pdl [i] (by simp) (by simp; omega)) Van.zero (by omega) (by omega)
          (by omega)

/-- The step in the order of the derivatives. -/
theorem tw_step {n K : ℕ} (h : S.TW K (2 * n) (D.U n)) :
    S.TW (K + 1) (2 * n) (fun k w z ↦ D.St k w z * D.U n k w z) ∧
    S.TW (K + 1) (2 * n) (D.YU n) := by
  refine ⟨(D.tw_St (K + 1)).mul D.sm_St (D.sm_U n) D.van_St h Van.zero (by omega) (by omega)
    (by omega), TW.sum _ (fun j _ ↦ (D.sm_Y j).mul ((D.sm_U n).pdl [j])) fun j _ ↦ ?_⟩
  rcases K with _ | K
  · intro l hl
    exact js_of_eq_zero fun k w hw ↦ Van.mul (r' := 0) (D.sm_Y j) ((D.sm_U n).pdl [j]) (D.van_Y j)
      Van.zero l (by omega) k w hw
  · exact (D.tw_Y j (K + 2)).mul (D.sm_Y j) ((D.sm_U n).pdl [j]) (D.van_Y j) (K₂ := K)
      (q := 2 * n + 1) (h.pdl [j] (K₁ := K) (by simp) (by simp; omega)) Van.zero (by omega)
        (by omega) (by omega)

/-- **The derivatives of the transport coefficients** `U_n` of order `a` have weight `a + 2n`. -/
theorem tw_U (n : ℕ) : ∀ K, S.TW K (2 * n) (D.U n) := by
  induction n with
  | zero =>
    intro K
    induction K with
    | zero => exact fun l hl ↦ by omega
    | succ K ih =>
      obtain ⟨h1, h2⟩ := D.tw_step ih
      intro l hl
      rcases eq_or_ne l [] with rfl | h
      · exact ((Coef.const 1).w (by simp)).congr fun k w hw ↦ D.U_zero k w hw
      · refine (((h1 l hl).neg.sub (h2 l hl)).const_mul (l.length : ℝ)⁻¹).congr fun k w hw ↦ ?_
        rw [← D.T_eq_U_zero l k hw, inv_mul_cancel_left₀]
        exact_mod_cast (List.length_pos_iff.2 h).ne'
  | succ n ihn =>
    intro K
    induction K with
    | zero => exact fun l hl ↦ by omega
    | succ K ih =>
      obtain ⟨h1, h2⟩ := D.tw_step ih
      have h3 := D.tw_LU (ihn (K + 1 + 2))
      intro l hl
      have h3' := (h3 l hl).w_mono (w' := l.length + 2 * ((n + 1 : ℕ) : ℤ)) (by push_cast; omega)
      refine (((h3'.sub (h1 l hl)).sub (h2 l hl)).const_mul ((n : ℝ) + 1 + l.length)⁻¹).congr
        fun k w hw ↦ ?_
      rw [← D.T_eq_U_succ n l k hw, inv_mul_cancel_left₀]
      positivity

/-! ### The linear parts -/

/-- The part of the derivatives of the inverse metric that is linear in `ρ`. -/
theorem ng_dΓ (i j : Fin 2) {l : List (Fin 2)} (hl : l ≠ []) :
    S.Ng l.length fun k x ↦ pdl l (D.Γ i j k) x +
      (S.v k s₀ x)⁻¹ * D.Γ i j k x * pdl l (S.v k s₀) x := by
  have ha : S.Coef fun k x ↦ (S.v k s₀ x)⁻¹ * D.Γ i j k x := D.coef_inv.mul (D.coef_Γ i j)
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rcases eq_or_ne l [] with rfl | h
    · refine ((D.coef_inv.mul (D.coef_dB i j a)).ng (w := 1) le_rfl).congr fun k x hx ↦ ?_
      have hv := S.smooth k s₀ x hx
      have hp := (D.pos k x hx).ne'
      have h1 : pdl [a] (fun x ↦ (S.v k s₀ x)⁻¹) x =
          -((S.v k s₀ x)⁻¹ * (S.v k s₀ x)⁻¹) * pdl [a] (S.v k s₀) x := by
        have h3 := (hasDerivAt_inv hp).comp_hasFDerivAt x
          (hv.differentiableAt (by simp)).hasFDerivAt
        have h4 : fderiv ℝ (fun x ↦ (S.v k s₀ x)⁻¹) x = _ := h3.fderiv
        rw [pd1_apply, h4, pd1_apply]
        simp only [smul_apply, smul_eq_mul]
        field_simp
      have h2 : pdl [a] (D.Γ i j k) x = _ :=
        pd1_mul a (D.coef_inv.contDiffAt k hx) ((D.coef_B i j).contDiffAt k hx)
      rw [h2, h1]
      simp only [Γ]; ring
    · have h1 := (ih h).ng_pd1 a (w' := ((a :: l).length : ℤ)) (by simp)
      have h2 : S.Ng ((a :: l).length : ℤ) fun k x ↦
          pdl [a] (fun x ↦ (S.v k s₀ x)⁻¹ * D.Γ i j k x) x * pdl l (S.v k s₀) x :=
        ((ha.w (w := 0) le_rfl).w_pd1 a (w' := 1) le_rfl).w_mul_ng
          (((Coef.unknown s₀).w (w := 0) le_rfl).w_pd l (w' := l.length) (by simp)) le_rfl
          (by exact_mod_cast List.length_pos_iff.2 h) (by simp; omega)
      refine (h1.sub h2).congr fun k x hx ↦ ?_
      have h3 := contDiffAt_pd ((D.coef_Γ i j).contDiffAt k hx) l
      have h4 := contDiffAt_pd (S.smooth k s₀ x hx) l
      have h5 := ha.contDiffAt k hx
      rw [pd1_add a h3 (h5.mul h4), pd1_mul a h5 h4, ← pd_cons, ← pd_cons]
      ring

/-- The linear part of the difference of the coefficients. -/
def dl (i j : Fin 2) (k : κ) (w z : E2) : ℝ := (S.v k s₀ w)⁻¹ * D.Γ i j k w * D.eta k w z

theorem sm_dl (i j : Fin 2) : S.SmF (D.dl i j) := (SmF.const _).mul D.sm_eta

theorem tn_del (i j : Fin 2) (K : ℕ) : S.TN K 0 fun k w z ↦ D.del i j k w z + D.dl i j k w z := by
  intro l _
  have h0 : ∀ k, ∀ w ∈ S.Ω, T l (D.dl i j) k w = (S.v k s₀ w)⁻¹ * D.Γ i j k w * T l D.eta k w :=
    fun k w hw ↦ T_const_mul D.sm_eta (fun k w ↦ (S.v k s₀ w)⁻¹ * D.Γ i j k w) l k hw
  rcases eq_or_ne l [] with rfl | hl
  · refine js_of_eq_zero fun k w hw ↦ ?_
    simp [T, del, dl, eta]
  · refine ((D.ng_dΓ i j hl).ng_mono (by simp)).congr fun k w hw ↦ ?_
    rw [T_add (D.sm_del i j) (D.sm_dl i j) l k hw, h0 k w hw, D.T_del hl k hw, D.T_eta hl k hw]

theorem tn_F2 (K : ℕ) : S.TN K (-2) D.F2 :=
  TN.sum _ (fun i _ ↦ SmF.sum _ fun j _ ↦ (SmF.const _).mul ((D.sm_R.pdl [i]).mul (D.sm_R.pdl [j])))
    fun i _ ↦ TN.sum _ (fun j _ ↦ (SmF.const _).mul ((D.sm_R.pdl [i]).mul (D.sm_R.pdl [j]))) fun j _ ↦
      TN.coef_mul ((D.sm_R.pdl [i]).mul (D.sm_R.pdl [j])) (D.coef_Γ i j)
        ((D.tw_dR K i).mul_tn (D.sm_R.pdl [i]) (D.sm_R.pdl [j]) (D.van_dR i) (D.tw_dR K j)
          (D.van_dR j) (by norm_num) (by norm_num) (by norm_num))

/-- The linear part of the nonlinear term: `F1 = -4 ρ⁻¹ (ρ(z) - ρ(w)) q`. -/
theorem tn_F1 (K : ℕ) : S.TN K (-2) fun k w z ↦
    D.F1 k w z + (4 * (S.v k s₀ w)⁻¹) * (D.q k w z * D.eta k w z) := by
  have dq : ∀ i, S.TW K (-1) fun k w ↦ pdl [i] (D.q k w) := fun i ↦
    (D.tw_q (K + 1)).pdl [i] (by simp) (by simp)
  have vq : ∀ i, S.Van 1 fun k w ↦ pdl [i] (D.q k w) := fun i ↦ D.van_q.pdl [i] (by simp)
  have s1 : ∀ i j, S.SmF fun k w z ↦ pdl [i] (D.Φ k w) z * pdl [j] (D.R k w) z := fun i j ↦
    (D.sm_Φ.pdl [i]).mul (D.sm_R.pdl [j])
  have s2 : ∀ i j, S.SmF fun k w z ↦ pdl [i] (D.R k w) z * pdl [j] (D.q k w) z := fun i j ↦
    (D.sm_R.pdl [i]).mul (D.sm_q.pdl [j])
  have s3 : ∀ i j, S.SmF fun k w z ↦ pdl [i] (D.q k w) z * pdl [j] (D.q k w) z := fun i j ↦
    (D.sm_q.pdl [i]).mul (D.sm_q.pdl [j])
  have s4 : ∀ i j, S.SmF fun k w z ↦ D.del i j k w z + D.dl i j k w z := fun i j ↦
    (D.sm_del i j).add (D.sm_dl i j)
  have t1 : ∀ i j, S.TN K (-2) fun k w z ↦
      D.del i j k w z * (pdl [i] (D.Φ k w) z * pdl [j] (D.R k w) z) := fun i j ↦
    (D.tw_del i j K).mul_tn (D.sm_del i j) (s1 i j) (D.van_del i j) (q := -2) (r' := 3)
      ((D.tw_dΦ K i).mul (D.sm_Φ.pdl [i]) (D.sm_R.pdl [j]) Van.zero (D.tw_dR K j) Van.zero
        (by omega) (by omega) (by norm_num))
      (Van.mul (D.sm_Φ.pdl [i]) (D.sm_R.pdl [j]) (D.van_dΦ i) (D.van_dR j)) (by norm_num)
      (by norm_num) (by norm_num)
  have t2 : ∀ i j, S.TN K (-2) fun k w z ↦
      D.del i j k w z * (pdl [i] (D.R k w) z * pdl [j] (D.q k w) z) := fun i j ↦
    (D.tw_del i j K).mul_tn (D.sm_del i j) (s2 i j) (D.van_del i j) (q := -2) (r' := 3)
      ((D.tw_dR K i).mul (D.sm_R.pdl [i]) (D.sm_q.pdl [j]) Van.zero (dq j) Van.zero
        (by omega) (by omega) (by norm_num))
      (Van.mul (D.sm_R.pdl [i]) (D.sm_q.pdl [j]) (D.van_dR i) (vq j)) (by norm_num)
      (by norm_num) (by norm_num)
  have t3 : ∀ i j, S.TN K (-2) fun k w z ↦ (D.del i j k w z + D.dl i j k w z) *
      (pdl [i] (D.q k w) z * pdl [j] (D.q k w) z) := fun i j ↦
    (D.tn_del i j K).mul_w (s4 i j) (s3 i j) (q := -2)
      ((dq i).mul (D.sm_q.pdl [i]) (D.sm_q.pdl [j]) Van.zero (dq j) Van.zero (by omega) (by omega)
        (by norm_num)) (by norm_num)
  have u1 := fun i j ↦ (D.sm_del i j).mul (s1 i j)
  have u2 := fun i j ↦ (D.sm_del i j).mul (s2 i j)
  have u3 := fun i j ↦ (s4 i j).mul (s3 i j)
  have tot := TN.sum (S := S) Finset.univ (fun i _ ↦ SmF.sum Finset.univ fun j _ ↦
    ((u1 i j).add (u2 i j)).add (u3 i j)) fun i _ ↦ TN.sum Finset.univ
      (fun j _ ↦ ((u1 i j).add (u2 i j)).add (u3 i j)) fun j _ ↦
        ((t1 i j).add (u1 i j) (u2 i j) (t2 i j)).add ((u1 i j).add (u2 i j)) (u3 i j) (t3 i j)
  refine tot.congr fun k w hw ↦ ?_
  have h := D.invPair k hw
  filter_upwards [D.pd_R [0] k hw, D.pd_R [1] k hw] with z h2 h3
  have h4 : ∀ i, pdl [i] (D.q k w) z = ∑ j, 2 * D.Gm i j k w * (z j - w j) :=
    fun i ↦ pd1_quadB h.symG i z
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  have h5 : D.q k w z = ∑ i, ∑ j, D.Gm i j k w * ((z i - w i) * (z j - w j)) := rfl
  simp only [F1, dl, h2, h3, h4, h5, Fin.sum_univ_two]
  rw [← a1, ← a2] at *
  set g0 := D.Gm 0 0 k w
  set g1 := D.Gm 0 1 k w
  set g2 := D.Gm 1 1 k w
  set x := z 0 - w 0
  set y := z 1 - w 1
  linear_combination -4 * (S.v k s₀ w)⁻¹ * D.eta k w z * ((g0 * x + g1 * y) * (x * a3 + y * a4) +
    (g1 * x + g2 * y) * (x * a5 + y * a6))

/-- The linear part of `¼ ΔΦ - 1`. -/
theorem tn_St (K : ℕ) : S.TN K 0 fun k w z ↦
    D.St k w z + ((S.v k s₀ w)⁻¹ * D.eta k w z - 1 / 4 * frz D.Γ k w (D.R k w) z) := by
  have d1 : ∀ i j, S.TW K 0 fun k w ↦ pdl [i, j] (D.q k w) := fun i j ↦
    (D.tw_q (K + 2)).pdl [i, j] (by simp) (by simp)
  have d3 : ∀ i j, S.TW K 0 fun k w ↦ pdl [i, j] (D.R k w) := fun i j ↦
    (D.tw_R (K + 2)).pdl [i, j] (by simp) (by simp)
  have s4 : ∀ i j, S.SmF fun k w z ↦ D.del i j k w z + D.dl i j k w z := fun i j ↦
    (D.sm_del i j).add (D.sm_dl i j)
  have t1 : ∀ i j, S.TN K 0 fun k w z ↦ (D.del i j k w z + D.dl i j k w z) *
      pdl [i, j] (D.q k w) z := fun i j ↦
    (D.tn_del i j K).mul_w (s4 i j) (D.sm_q.pdl [i, j]) (d1 i j) (by norm_num)
  have t2 : ∀ i j, S.TN K 0 fun k w z ↦ D.del i j k w z * pdl [i, j] (D.R k w) z := fun i j ↦
    (D.tw_del i j K).mul_tn (D.sm_del i j) (D.sm_R.pdl [i, j]) (D.van_del i j) (d3 i j) (r' := 1)
      (D.van_R.pdl [i, j] (by simp)) (by norm_num) (by norm_num) (by norm_num)
  have t3 : ∀ i, S.TN K 0 fun k w z ↦ D.cm i k z * pdl [i] (D.Φ k w) z := fun i ↦
    ((TW.base (D.coef_cm i) K).mul (SmF.base (D.coef_cm i)) (D.sm_Φ.pdl [i]) Van.zero (D.tw_dΦ K i)
        Van.zero (by omega) (by omega) (p' := -1) (by norm_num)).tn (by norm_num)
  have u1 := fun i j ↦ (s4 i j).mul (D.sm_q.pdl [i, j])
  have u2 := fun i j ↦ (D.sm_del i j).mul (D.sm_R.pdl [i, j])
  have u3 := fun i ↦ (SmF.base (D.coef_cm i)).mul (D.sm_Φ.pdl [i])
  have v1 := SmF.sum (S := S) Finset.univ fun i _ ↦ SmF.sum Finset.univ fun j _ ↦
    (u1 i j).add (u2 i j)
  have v2 := SmF.sum (S := S) Finset.univ fun i _ ↦ u3 i
  have tot := TN.coef_mul (v1.add v2) (Coef.const (1 / 4)) (TN.add v1 v2
    (TN.sum (S := S) Finset.univ (fun i _ ↦ SmF.sum Finset.univ fun j _ ↦ (u1 i j).add (u2 i j))
      fun i _ ↦ TN.sum Finset.univ (fun j _ ↦ (u1 i j).add (u2 i j)) fun j _ ↦
        (t1 i j).add (u1 i j) (u2 i j) (t2 i j)) (TN.sum Finset.univ (fun i _ ↦ u3 i) fun i _ ↦ t3 i))
  refine tot.congr fun k w hw ↦ ?_
  have h := D.invPair k hw
  filter_upwards [D.pd_R [0, 0] k hw, D.pd_R [0, 1] k hw, D.pd_R [1, 0] k hw, D.pd_R [1, 1] k hw]
    with z h1 h2 h3 h4
  have h5 : ∀ i j, pdl [i, j] (D.q k w) z = 2 * D.Gm i j k w := fun i j ↦ pd2_quadB h.symG i j z
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  simp only [St, dl, frz, lapB, Fin.sum_univ_two, h1, h2, h3, h4, h5]
  rw [← a1, ← a2]
  linear_combination -1 / 2 * (S.v k s₀ w)⁻¹ * D.eta k w z * (a3 + a6)

/-! ### The contracted derivatives -/

/-- The derivative `D^n F` at the diagonal, for the Laplacian `D` of the metric at `w`. -/
def Cn (n : ℕ) (F : κ → E2 → E2 → ℝ) (k : κ) (w : E2) : ℝ := (frz D.Γ k w)^[n] (F k w) w

theorem Cn_eta {n : ℕ} (hn : n ≠ 0) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    D.Cn n D.eta k w = D.Cn n (fun k _ ↦ S.v k s₀) k w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hv : Sm (S.v k s₀) w := SmF.base (Coef.unknown s₀) k w hw
  have h : lapB (fun i j ↦ D.Γ i j k w) (D.eta k w) =ᶠ[𝓝 w]
      lapB (fun i j ↦ D.Γ i j k w) (S.v k s₀) := by
    have h1 : ∀ i j : Fin 2, ∀ᶠ z in 𝓝 w, pdl [i, j] (D.eta k w) z = pdl [i, j] (S.v k s₀) z :=
      fun i j ↦ by
        filter_upwards [pd_sub hv (Sm.const (S.v k s₀ w)) [i, j]] with z hz
        have h2 : pdl [i, j] (D.eta k w) z = _ := hz
        rw [h2, pd_const _ (by simp), sub_zero]
    filter_upwards [h1 0 0, h1 0 1, h1 1 0, h1 1 1] with z h2 h3 h4 h5
    simp only [lapB, Fin.sum_univ_two, h2, h3, h4, h5]
  simp only [Cn, Function.iterate_succ, Function.comp_apply]
  exact (lapB_iterate_congr _ h m).self_of_nhds

theorem sm_eul {F : κ → E2 → E2 → ℝ} (hF : S.SmF F) : S.SmF fun k w ↦ eul w (F k w) :=
  fun k w hw ↦ (hF k w hw).eul

/-- `(2n + 1) D^{n+1} R = 4 (n+1)² ρ⁻¹ D^n ρ` modulo negligible terms. -/
theorem ng_R (n : ℕ) : S.Ng (2 * n) fun k w ↦ (2 * n + 1) * D.Cn (n + 1) D.R k w -
    4 * (n + 1) ^ 2 * ((S.v k s₀ w)⁻¹ * D.Cn n D.eta k w) := by
  have sq := D.sm_q.mul D.sm_eta
  have s1 := (D.sm_F1.add ((SmF.const (S := S) fun k w ↦ 4 * (S.v k s₀ w)⁻¹).mul sq))
  have h1 := TN.coef_mul (s1.add D.sm_F2) (Coef.const (-(1 / 4)))
    ((D.tn_F1 (2 * (n + 1) + 1)).add s1 D.sm_F2 (D.tn_F2 _))
  have h2 : S.TN (2 * (n + 1) + 1) (-2) fun k w z ↦
      1 * (1 * eul w (D.R k w) z + (-1) * D.R k w z) +
        (-(S.v k s₀ w)⁻¹) * (D.q k w z * D.eta k w z) := h1.congr fun k w hw ↦ by
    filter_upwards [D.eq_R k hw] with z hz
    linear_combination 1 / 4 * hz
  have s3 : S.SmF fun k w z ↦ 1 * eul w (D.R k w) z + (-1) * D.R k w z :=
    ((SmF.const fun _ _ ↦ 1).mul (sm_eul D.sm_R)).add ((SmF.const fun _ _ ↦ -1).mul D.sm_R)
  have h3 := TN.frz D.coef_Γ (((SmF.const fun _ _ ↦ 1).mul s3).add
    ((SmF.const fun k w ↦ -(S.v k s₀ w)⁻¹).mul sq)) (n + 1) h2
  refine (h3.ng_mono (by push_cast; omega)).congr fun k w hw ↦ ?_
  have k1 := (lapB_iterate_lin (fun i j ↦ D.Γ i j k w) (s3 k w hw) (sq k w hw) 1
    (-(S.v k s₀ w)⁻¹) (n + 1)).self_of_nhds
  have k2 := (lapB_iterate_lin (fun i j ↦ D.Γ i j k w) (sm_eul D.sm_R k w hw) (D.sm_R k w hw) 1
    (-1) (n + 1)).self_of_nhds
  have k3 := lapB_iterate_eul (fun i j ↦ D.Γ i j k w) (D.sm_R k w hw) (n + 1)
  have k4 := lapB_iterate_quad (D.invPair k hw) (D.sm_eta k w hw) n
  refine Eq.trans ?_ k1.symm
  beta_reduce
  rw [k2]
  beta_reduce
  rw [k3]
  have k5 : (lapB fun i j ↦ D.Γ i j k w)^[n + 1] (fun z ↦ D.q k w z * D.eta k w z) w = _ := k4
  rw [k5]
  simp only [Cn, frz]
  push_cast; ring

/-- `2n D^n U_0 = ρ⁻¹ D^n ρ - ¼ D^{n+1} R` modulo negligible terms. -/
theorem ng_U_zero (n : ℕ) : S.Ng (2 * n) fun k w ↦ 2 * n * D.Cn n (D.U 0) k w -
    (S.v k s₀ w)⁻¹ * D.Cn n D.eta k w + 1 / 4 * D.Cn (n + 1) D.R k w := by
  set K := 2 * n + 1
  have sU : S.SmF fun k w z ↦ D.U 0 k w z - 1 := (D.sm_U 0).sub (SmF.const fun _ _ ↦ 1)
  have wU : S.TW K 0 fun k w z ↦ D.U 0 k w z - 1 :=
    ((D.tw_U 0 K).mono (q := 0) le_rfl (by simp)).sub (D.sm_U 0) (SmF.const fun _ _ ↦ 1)
      (TW.const (Coef.const 1) K)
  have vU : S.Van 1 fun k w z ↦ D.U 0 k w z - 1 := fun l hl k w hw ↦ by
    rw [List.length_eq_zero_iff.1 (Nat.lt_one_iff.1 hl)]
    exact sub_eq_zero.2 (D.U_zero k w hw)
  have t1 : S.TN K 0 fun k w z ↦ D.St k w z * (D.U 0 k w z - 1) :=
    (D.tw_St K).mul_tn D.sm_St sU D.van_St wU vU (by norm_num) (by norm_num) (by norm_num)
  have t2 : S.TN K 0 (D.YU 0) :=
    TN.sum _ (fun j _ ↦ (D.sm_Y j).mul ((D.sm_U 0).pdl [j])) fun j _ ↦
      (D.tw_Y j K).mul_tn (D.sm_Y j) ((D.sm_U 0).pdl [j]) (D.van_Y j) (q := 1) (r' := 0)
        ((D.tw_U 0 (K + 1)).pdl [j] (by simp) (by simp)) Van.zero (by norm_num) (by norm_num)
          (by norm_num)
  have s0 : S.SmF fun k w z ↦ (S.v k s₀ w)⁻¹ * D.eta k w z := (SmF.const _).mul D.sm_eta
  have sD : S.SmF fun k w ↦ frz D.Γ k w (D.R k w) := D.sm_R.frz 1
  have s1 : S.SmF fun k w z ↦ (S.v k s₀ w)⁻¹ * D.eta k w z - 1 / 4 * frz D.Γ k w (D.R k w) z :=
    s0.sub ((SmF.const fun _ _ ↦ 1 / 4).mul sD)
  have s2 := D.sm_St.add s1
  have h1 := TN.coef_mul ((s2.add (D.sm_St.mul sU)).add (D.sm_YU 0)) (Coef.const (-1))
    (TN.add (s2.add (D.sm_St.mul sU)) (D.sm_YU 0) (TN.add s2 (D.sm_St.mul sU) (D.tn_St K) t1) t2)
  have h2 : S.TN K 0 fun k w z ↦ 1 * (1 * eul w (D.U 0 k w) z + (-(S.v k s₀ w)⁻¹) * D.eta k w z) +
      1 / 4 * frz D.Γ k w (D.R k w) z := h1.congr fun k w hw ↦ by
    filter_upwards [D.eq_U_zero k hw] with z hz
    rw [hz]; ring
  have s3 : S.SmF fun k w z ↦ 1 * eul w (D.U 0 k w) z + (-(S.v k s₀ w)⁻¹) * D.eta k w z :=
    ((SmF.const fun _ _ ↦ 1).mul (sm_eul (D.sm_U 0))).add ((SmF.const _).mul D.sm_eta)
  have h3 := TN.frz D.coef_Γ (((SmF.const fun _ _ ↦ 1).mul s3).add
    ((SmF.const fun _ _ ↦ 1 / 4).mul sD)) n h2
  refine (h3.ng_mono (by omega)).congr fun k w hw ↦ ?_
  have k1 := (lapB_iterate_lin (fun i j ↦ D.Γ i j k w) (s3 k w hw) (sD k w hw) 1
    (1 / 4) n).self_of_nhds
  have k2 := (lapB_iterate_lin (fun i j ↦ D.Γ i j k w) (sm_eul (D.sm_U 0) k w hw)
    (D.sm_eta k w hw) 1 (-(S.v k s₀ w)⁻¹) n).self_of_nhds
  have k3 := lapB_iterate_eul (fun i j ↦ D.Γ i j k w) (D.sm_U 0 k w hw) n
  refine Eq.trans ?_ k1.symm
  beta_reduce
  rw [k2]
  beta_reduce
  rw [k3]
  simp only [Cn, frz, Function.iterate_succ, Function.comp_apply]
  ring

/-- `(j + 1 + 2n) D^n U_{j+1} = D^{n+1} U_j` modulo negligible terms. -/
theorem ng_U_succ (j n : ℕ) : S.Ng (2 * n + 2 * j + 2) fun k w ↦
    (j + 1 + 2 * n) * D.Cn n (D.U (j + 1)) k w - D.Cn (n + 1) (D.U j) k w := by
  set K := 2 * n + 1
  have cast : (2 * ((j + 1 : ℕ) : ℤ)) = 2 * j + 2 := by push_cast; ring
  have wU := D.tw_U (j + 1)
  rw [cast] at wU
  have t1 : S.TN K (2 * j + 2) fun k w z ↦ D.St k w z * D.U (j + 1) k w z :=
    (D.tw_St K).mul_tn D.sm_St (D.sm_U _) D.van_St (wU K) (r' := 0) Van.zero (by norm_num)
      (by push_cast; omega) (by omega)
  have t2 : S.TN K (2 * j + 2) (D.YU (j + 1)) :=
    TN.sum _ (fun i _ ↦ (D.sm_Y i).mul ((D.sm_U (j + 1)).pdl [i])) fun i _ ↦
      (D.tw_Y i K).mul_tn (D.sm_Y i) ((D.sm_U (j + 1)).pdl [i]) (D.van_Y i) (q := 2 * j + 3)
        (r' := 0) ((wU (K + 1)).pdl [i] (by simp) (by simp; omega)) Van.zero (by norm_num)
          (by push_cast; omega) (by omega)
  have sD : S.SmF fun k w ↦ frz D.Γ k w (D.U j k w) := (D.sm_U j).frz 1
  have u1 := fun i l ↦ (D.sm_del i l).mul ((D.sm_U j).pdl [i, l])
  have u2 := fun i ↦ (SmF.base (D.coef_cm i)).mul ((D.sm_U j).pdl [i])
  have v1 := SmF.sum (S := S) Finset.univ fun i _ ↦ SmF.sum Finset.univ fun l _ ↦ u1 i l
  have v2 := SmF.sum (S := S) Finset.univ fun i _ ↦ u2 i
  have t3 : S.TN K (2 * j + 2) fun k w z ↦ (∑ i, ∑ l, D.del i l k w z * pdl [i, l] (D.U j k w) z) +
      ∑ i, D.cm i k z * pdl [i] (D.U j k w) z := by
    refine TN.add v1 v2 (TN.sum _ (fun i _ ↦ SmF.sum _ fun l _ ↦ u1 i l) fun i _ ↦
      TN.sum _ (fun l _ ↦ u1 i l) fun l _ ↦ ?_) (TN.sum _ (fun i _ ↦ u2 i) fun i _ ↦ ?_)
    · exact (D.tw_del i l K).mul_tn (D.sm_del i l) ((D.sm_U j).pdl [i, l]) (D.van_del i l)
        (q := 2 * j + 2) (r' := 0) ((D.tw_U j (K + 2)).pdl [i, l] (by simp) (by simp; omega))
          Van.zero (by norm_num) (by push_cast; omega) (by omega)
    · exact ((TW.base (D.coef_cm i) K).mul (SmF.base (D.coef_cm i)) ((D.sm_U j).pdl [i]) Van.zero
        (q := 2 * j + 1) (K₂ := K) ((D.tw_U j (K + 1)).pdl [i] (by simp) (by simp; omega)) Van.zero
          (by omega) (by omega) (p' := 2 * j + 1) (by omega)).tn (by omega)
  have w1 := D.sm_St.mul (D.sm_U (j + 1))
  have h1 := TN.add (v1.add v2) ((SmF.const fun _ _ ↦ -1).mul (w1.add (D.sm_YU (j + 1)))) t3
    (TN.coef_mul (w1.add (D.sm_YU (j + 1))) (Coef.const (-1)) (TN.add w1 (D.sm_YU (j + 1)) t1 t2))
  have h2 : S.TN K (2 * j + 2) fun k w z ↦ 1 * (1 * eul w (D.U (j + 1) k w) z +
      ((j : ℝ) + 1) * D.U (j + 1) k w z) + (-1) * frz D.Γ k w (D.U j k w) z :=
    h1.congr fun k w hw ↦ by
      filter_upwards [D.eq_U_succ j k hw] with z hz
      rw [hz]
      simp only [LU, frz, lapB, del, Fin.sum_univ_two]
      ring
  have s3 : S.SmF fun k w z ↦ 1 * eul w (D.U (j + 1) k w) z + ((j : ℝ) + 1) * D.U (j + 1) k w z :=
    ((SmF.const fun _ _ ↦ 1).mul (sm_eul (D.sm_U _))).add ((SmF.const _).mul (D.sm_U _))
  have h3 := TN.frz D.coef_Γ (((SmF.const fun _ _ ↦ 1).mul s3).add
    ((SmF.const fun _ _ ↦ -1).mul sD)) n h2
  refine (h3.ng_mono (by omega)).congr fun k w hw ↦ ?_
  have k1 := (lapB_iterate_lin (fun i j ↦ D.Γ i j k w) (s3 k w hw) (sD k w hw) 1
    (-1) n).self_of_nhds
  have k2 := (lapB_iterate_lin (fun i j ↦ D.Γ i j k w) (sm_eul (D.sm_U (j + 1)) k w hw)
    (D.sm_U (j + 1) k w hw) 1 ((j : ℝ) + 1) n).self_of_nhds
  have k3 := lapB_iterate_eul (fun i j ↦ D.Γ i j k w) (D.sm_U (j + 1) k w hw) n
  refine Eq.trans ?_ k1.symm
  beta_reduce
  rw [k2]
  beta_reduce
  rw [k3]
  simp only [Cn, frz, Function.iterate_succ, Function.comp_apply]
  ring

end TransportData

/-- The coefficient of `ρ⁻¹ D^{n+j} ρ` in `-D^n U_j`. -/
def jetCoeffU : ℕ → ℕ → ℝ
  | 0, n => n / (2 * (2 * n + 1))
  | j + 1, n => jetCoeffU j (n + 1) / (j + 1 + 2 * n)

theorem jetCoeffU_pos (j : ℕ) : ∀ n, 0 < j + n → 0 < jetCoeffU j n := by
  induction j with
  | zero =>
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    simp only [jetCoeffU]; positivity
  | succ j ih =>
    intro n _
    have := ih (n + 1) (by omega)
    simp only [jetCoeffU]; positivity

/-- The constant `c_m` of the linear part `-c_m ρ⁻¹ D^m ρ` of `U_m` on the diagonal. -/
def diagCoeff (m : ℕ) : ℝ := jetCoeffU m 0

theorem diagCoeff_pos {m : ℕ} (hm : 0 < m) : 0 < diagCoeff m := jetCoeffU_pos m 0 (by omega)

/-- The constants of `u_1 = κ/3` and `u_2 = Δκ/15 + …`, with `κ = -Δ log ρ / 2`. -/
example : diagCoeff 1 = 1 / 6 ∧ diagCoeff 2 = 1 / 30 := by
  constructor <;> norm_num [diagCoeff, jetCoeffU]

namespace TransportData

variable {S : JetSetup κ σ} {s₀ : σ} (D : TransportData S s₀)

theorem ng_Cn_U (j : ℕ) : ∀ n, 0 < j + n → S.Ng (2 * n + 2 * j) fun k w ↦ D.Cn n (D.U j) k w +
    jetCoeffU j n * ((S.v k s₀ w)⁻¹ * D.Cn (n + j) (fun k _ ↦ S.v k s₀) k w) := by
  induction j with
  | zero =>
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    have h1 := (D.ng_U_zero n).const_mul (1 / (2 * n))
    have h2 := (D.ng_R n).const_mul (1 / (4 * (2 * n + 1)) * (1 / (2 * n)))
    refine ((h1.sub h2).ng_mono (by simp)).congr fun k w hw ↦ ?_
    rw [D.Cn_eta hn0 k hw]
    simp only [jetCoeffU, Nat.add_zero]
    have h3 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  | succ j ih =>
    intro n _
    have h1 := (D.ng_U_succ j n).const_mul (1 / (j + 1 + 2 * n))
    have h2 := (ih (n + 1) (by omega)).const_mul (1 / (j + 1 + 2 * n))
    refine ((h1.add (h2.ng_mono (w' := 2 * n + 2 * j + 2) (by push_cast; omega))).ng_mono
      (by push_cast; omega)).congr fun k w hw ↦ ?_
    have h3 : ((j : ℝ) + 1 + 2 * n) ≠ 0 := by positivity
    rw [show n + (j + 1) = n + 1 + j by ring]
    simp only [jetCoeffU]
    field_simp
    ring

/-- **The structure of the transport coefficients on the diagonal.** -/
theorem ng_U {m : ℕ} (hm : 0 < m) : S.Ng (2 * m) fun k w ↦ D.U m k w w +
    diagCoeff m * ((S.v k s₀ w)⁻¹ * D.Cn m (fun k _ ↦ S.v k s₀) k w) := by
  refine ((D.ng_Cn_U m 0 (by omega)).ng_mono (by simp)).congr fun k w _ ↦ ?_
  rw [Nat.zero_add]; rfl

end TransportData

end HearSurface
