/-
  Asym.Gap.RelBasic — basic facts on relaxed colourings: bounds, continuity of `P`,
  the symmetry `g ↦ −g`, and the last zero of `P`.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Rel

open MeasureTheory Set

noncomputable section

namespace Asym

namespace Rel

variable {a : ℝ} (g : Rel)

lemma G_meas : Measurable (G a g) :=
  (g.m0.div_const a).add (measurable_const.mul g.m1)

lemma G_abs (ha : 1 ≤ a) (s : ℝ) : |G a g s| ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have hl : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha
  unfold G
  calc |g.g0 s / a + (1 - 1 / a) * g.g1 s| ≤ |g.g0 s / a| + |(1 - 1 / a) * g.g1 s| := abs_add_le _ _
    _ = |g.g0 s| / a + (1 - 1 / a) * |g.g1 s| := by
        rw [abs_div, abs_of_pos ha0, abs_mul, abs_of_nonneg hl]
    _ ≤ 1 / a + (1 - 1 / a) * 1 := by
        gcongr
        · exact g.b0 s
        · exact g.b1 s
    _ = 1 := by ring

lemma ii_G (ha : 1 ≤ a) (u v : ℝ) : IntervalIntegrable (G a g) volume u v :=
  ii_of_bound (G_meas g) (G_abs g ha) u v

lemma P_zero : P a g 0 = 0 := by simp [P]

lemma P_sub (ha : 1 ≤ a) (u v : ℝ) : P a g v - P a g u = ∫ s in u..v, G a g s := by
  unfold P
  rw [intervalIntegral.integral_interval_sub_left (ii_G g ha 0 v) (ii_G g ha 0 u)]

lemma P_lip (ha : 1 ≤ a) (u v : ℝ) : |P a g v - P a g u| ≤ |v - u| := by
  rw [P_sub g ha]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := 1)
    (f := G a g) (fun s _ => by simpa [Real.norm_eq_abs] using G_abs g ha s)
  simpa [Real.norm_eq_abs] using h

lemma continuous_P (ha : 1 ≤ a) : Continuous (P a g) := by
  unfold P
  exact intervalIntegral.continuous_primitive (fun u v => ii_G g ha u v) 0

/-! ## symmetry -/

/-- the colour swap `g ↦ −g` -/
def neg : Rel where
  g0 x := -g.g0 x
  g1 x := -g.g1 x
  m0 := g.m0.neg
  m1 := g.m1.neg
  b0 x := by rw [abs_neg]; exact g.b0 x
  b1 x := by rw [abs_neg]; exact g.b1 x

lemma G_neg (s : ℝ) : G a g.neg s = -G a g s := by simp [G, neg]; ring

lemma P_neg (t : ℝ) : P a g.neg t = -P a g t := by
  simp only [P, G_neg, intervalIntegral.integral_neg]

lemma F_neg : F a g.neg = F a g := by
  unfold F
  simp only [G_neg, P_neg]
  have e1 : ∀ s, -G a g s * -P a g (1 / a - s) = G a g s * P a g (1 / a - s) := fun s => by ring
  have e2 : ∀ t, g.neg.g0 (a * t) * -P a g t = g.g0 (a * t) * P a g t := fun t => by
    simp [neg]
  simp_rw [e1, e2]

/-! ## the last zero of `P` on `[0, ε]` -/

/-- `y` is the last zero of `P` on `[0, ε]` and `P > 0` after it -/
def IsLastZero (a : ℝ) (g : Rel) (y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ 1 / a ∧ P a g y = 0 ∧ ∀ t, y < t → t ≤ 1 / a → 0 < P a g t

lemma exists_lastZero (ha : 1 ≤ a) (hP : 0 ≤ P a g (1 / a)) : ∃ y, IsLastZero a g y := by
  have ha0 : 0 < a := by linarith
  have hε : 0 ≤ 1 / a := by positivity
  set Z : Set ℝ := {t | t ∈ Icc 0 (1 / a) ∧ P a g t = 0} with hZ
  have hZc : IsClosed Z := by
    have : Z = Icc 0 (1 / a) ∩ (P a g) ⁻¹' {0} := by ext t; simp [hZ]
    rw [this]; exact isClosed_Icc.inter (isClosed_singleton.preimage (continuous_P g ha))
  have hZb : BddAbove Z := ⟨1 / a, fun t ht => ht.1.2⟩
  have hZn : Z.Nonempty := ⟨0, ⟨⟨le_rfl, hε⟩, P_zero g⟩⟩
  set y := sSup Z with hy
  have hyZ : y ∈ Z := hZc.csSup_mem hZn hZb
  refine ⟨y, hyZ.1.1, hyZ.1.2, hyZ.2, fun t hyt htε => ?_⟩
  by_contra hneg
  push_neg at hneg
  -- `P ≤ 0` at `t`; `P ε ≥ 0`: a zero in `[t, ε]` contradicts the choice of `y`
  have hcont : ContinuousOn (P a g) (Icc t (1 / a)) := (continuous_P g ha).continuousOn
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Icc t (1 / a), P a g z = 0 :=
    intermediate_value_Icc htε hcont ⟨hneg, hP⟩
  have hzZ : z ∈ Z := ⟨⟨by linarith [hyZ.1.1, hz.1], hz.2⟩, hz0⟩
  have := le_csSup hZb hzZ
  linarith [hz.1]

end Rel

end Asym
