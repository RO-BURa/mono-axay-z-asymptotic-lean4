/-
  Asym.Swap — colour swap symmetry (I6), the stability functional E_X and the comparison
  (I3)  E_X(q) ≤ 2 J  (PROOF_ASYMPTOTIC.md §2), threshold predicates and the statement of Lemma S.
-/
import Asym.LemmaR

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

lemma rd_swap (μ q : ℝ → ℝ) (ha : a ≠ 0) (x : ℝ) :
    rd a (fun y => 1 - μ y) (fun y => 1 - q y) x = 1 - rd a μ q x := by
  unfold rd; field_simp; ring

lemma RR_compl (r : ℝ → ℝ) (ω : ℝ) : RR (fun x => 1 - r x) ω = BB r ω := rfl

lemma BB_compl (r : ℝ → ℝ) (ω : ℝ) : BB (fun x => 1 - r x) ω = RR r ω := by
  unfold BB RR
  apply intervalIntegral.integral_congr; intro ξ _; simp only; ring

/-- **(I6)** swapping both colours changes nothing -/
theorem J_swap (ha : a ≠ 0) (μ q ρ : ℝ → ℝ) :
    J a (fun y => 1 - μ y) (fun y => 1 - q y) (fun y => 1 - ρ y) = J a μ q ρ := by
  unfold J
  have hr : rd a (fun y => 1 - μ y) (fun y => 1 - q y) = fun x => 1 - rd a μ q x :=
    funext (rd_swap μ q ha)
  rw [hr]
  apply intervalIntegral.integral_congr; intro ω _
  unfold cost
  rw [RR_compl, BB_compl]
  split_ifs <;> ring

lemma Col.swap (h : Col f) : Col (fun y => 1 - f y) := h.compl

lemma Q_compl (q : ℝ → ℝ) (hq : Col q) (x : ℝ) : Q (fun y => 1 - q y) x = x - Q q x := by
  unfold Q
  rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hq 0 x),
    intervalIntegral.integral_const]
  simp

/-- the functional of Lemma S -/
def E (X : ℝ) (q : ℝ → ℝ) : ℝ := ∫ ω in (0:ℝ)..X, min (RR q ω) (BB q ω)

lemma E_swap (X : ℝ) (q : ℝ → ℝ) : E X (fun y => 1 - q y) = E X q := by
  unfold E
  apply intervalIntegral.integral_congr; intro ω _
  simp only; rw [RR_compl, BB_compl, min_comm]

/-- `r ≥ k q` and `1 − r ≥ k (1 − q)` with `k = 1 − 1/a` give `RR_r ≥ k² RR_q` -/
lemma RR_rd_ge (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) {ω : ℝ} (hω : 0 ≤ ω) :
    (1 - 1 / a) ^ 2 * RR q ω ≤ RR (rd a μ q) ω := by
  have hk := one_sub_inv_nonneg ha
  have ha0 : 0 < a := by linarith
  unfold RR
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hω ((ii_conv hq ω 0 ω).const_mul _)
    (ii_conv (Col.rd ha hμ hq) ω 0 ω)
  intro ξ _
  have h1 : (1 - 1 / a) * q ξ ≤ rd a μ q ξ := by
    unfold rd; have : 0 ≤ μ ξ / a := div_nonneg (hμ.nonneg ξ) ha0.le; linarith
  have h2 : (1 - 1 / a) * q (ω - ξ) ≤ rd a μ q (ω - ξ) := by
    unfold rd; have : 0 ≤ μ (ω - ξ) / a := div_nonneg (hμ.nonneg _) ha0.le; linarith
  have e : (1 - 1 / a) ^ 2 * (q ξ * q (ω - ξ)) = ((1 - 1 / a) * q ξ) * ((1 - 1 / a) * q (ω - ξ)) := by
    ring
  rw [e]
  exact mul_le_mul h1 h2 (mul_nonneg hk (hq.nonneg _)) ((Col.rd ha hμ hq).nonneg _)

lemma BB_rd_ge (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) {ω : ℝ} (hω : 0 ≤ ω) :
    (1 - 1 / a) ^ 2 * BB q ω ≤ BB (rd a μ q) ω := by
  have ha0 : 0 < a := by linarith
  have h := RR_rd_ge (μ := fun y => 1 - μ y) (q := fun y => 1 - q y) ha hμ.swap hq.swap hω
  have hr : rd a (fun y => 1 - μ y) (fun y => 1 - q y) = fun x => 1 - rd a μ q x :=
    funext (rd_swap μ q ha0.ne')
  rw [hr, RR_compl, RR_compl] at h
  exact h

lemma J_nonneg (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) : 0 ≤ J a μ q ρ :=
  int_cost_nonneg (a := a) hμ hρ (Col.rd ha hμ hq) le_rfl (by linarith)

/-- **(I3)** `E_X(q) ≤ 2J` for `X ≤ a`, `a ≥ 4` -/
theorem E_le_two_J (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 4 ≤ a) {X : ℝ}
    (hX0 : 0 ≤ X) (hXa : X ≤ a) : E X q ≤ 2 * J a μ q ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hk : 3 / 4 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 / 4 := by gcongr
    linarith
  have hk2 : 9 / 16 ≤ (1 - 1 / a) ^ 2 := by nlinarith
  have hmin_m : Measurable (fun ω => min (RR q ω) (BB q ω)) := (measurable_RR hq).min (measurable_BB hq)
  have hmin_i : IntervalIntegrable (fun ω => (9 / 16) * min (RR q ω) (BB q ω)) volume 0 X :=
    ii_of_bound_on (hmin_m.const_mul _) hX0 (C := X) (fun ω hω => by
      have h0 : 0 ≤ min (RR q ω) (BB q ω) := le_min (RR_nonneg hq hω.1) (BB_nonneg hq hω.1)
      have h1 : min (RR q ω) (BB q ω) ≤ ω := (min_le_left _ _).trans (RR_le hq hω.1)
      rw [abs_of_nonneg (by positivity)]; nlinarith [hω.2])
  have hJ := J_ge hμ hq hρ ha1 le_rfl hX0 hXa hmin_i (fun ω hω => by
    have h0 : 0 ≤ min (RR q ω) (BB q ω) := le_min (RR_nonneg hq hω.1) (BB_nonneg hq hω.1)
    have hRR := RR_rd_ge ha1 hμ hq hω.1
    have hBB := BB_rd_ge ha1 hμ hq hω.1
    have hmin : (9 / 16) * min (RR q ω) (BB q ω) ≤ min (RR (rd a μ q) ω) (BB (rd a μ q) ω) := by
      apply le_min
      · have := min_le_left (RR q ω) (BB q ω)
        have := RR_nonneg hq hω.1
        nlinarith
      · have := min_le_right (RR q ω) (BB q ω)
        have := BB_nonneg hq hω.1
        nlinarith
    exact hmin.trans (cost_ge_min hμ hρ ω))
  rw [intervalIntegral.integral_const_mul] at hJ
  unfold E
  have := J_nonneg hμ hq hρ ha1
  linarith

/-! ## Thresholds and the statement of Lemma S -/

/-- `q|[0,Y]` is within `err` (in L¹) of the red-first threshold `1[0,c)` -/
def RedFirst (q : ℝ → ℝ) (Y c err : ℝ) : Prop :=
  0 ≤ c ∧ c ≤ Y ∧ (c - Q q c) + (Q q Y - Q q c) ≤ err

/-- `q|[0,Y]` is within `err` (in L¹) of the blue-first threshold `1[c,Y]` -/
def BlueFirst (q : ℝ → ℝ) (Y c err : ℝ) : Prop :=
  0 ≤ c ∧ c ≤ Y ∧ Q q c + ((Y - c) - (Q q Y - Q q c)) ≤ err

lemma BlueFirst.swap (hq : Col q) {Y c err : ℝ} (h : BlueFirst q Y c err) :
    RedFirst (fun y => 1 - q y) Y c err := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [Q_compl q hq, Q_compl q hq]
  have := h.2.2; linarith

/-- **Lemma S** (stability), as a statement; it is proved on paper by compactness
    (PROOF_ASYMPTOTIC.md §3) and used here as a hypothesis. -/
def LemmaS : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ X > 0, ∀ q : ℝ → ℝ, Col q → E X q ≤ η * X ^ 2 →
    ∃ c, RedFirst q (X / 2) c (ε * X) ∨ BlueFirst q (X / 2) c (ε * X)

end Asym
