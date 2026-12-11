/-
  Asym.Gap.Blueprint — the top level of the proof of `F ≥ F*` (proof_a5_127_v2.md, §2.3–§4),
  with the remaining pieces as named hypotheses. Written with AI Assistant (2026-12-11).

  Proved here: from a minimiser satisfying the first-order conditions and the three case
  statements, every relaxed colouring has `F ≥ F*`; then the discrete bound follows.
  Remaining hypotheses (to be discharged in later files):
  * `MinExists a`  — a minimiser exists and satisfies the first-order conditions (§2.3);
  * `CaseFar a`    — last zero `y ≥ ε/2` (§5);
  * `CaseMid a`    — `ε² ≤ y < ε/2` (§6, §7, §10.1);
  * `CaseNear a`   — `y < ε²` (§7, §8, §10.2).
-/
import Asym.Gap.RelBasic
import Mathlib.Data.Real.Sign

open MeasureTheory Set

noncomputable section

namespace Asym

namespace Rel

variable {a : ℝ}

/-- `k(x) = P(ε − x) + (1/a)∫_{ax}^1 g0` (half the `g1`-gradient over `λ`) -/
def k (a : ℝ) (g : Rel) (x : ℝ) : ℝ := P a g (1 / a - x) + (1 / a) * ∫ u in (a * x)..1, g.g0 u

/-- the `g0`-gradient over `2/a` -/
def d0 (a : ℝ) (g : Rel) (x : ℝ) : ℝ := (if x ≤ 1 / a then k a g x else 0) + P a g (x / a)

/-- first-order conditions of a minimiser: `g = −sign(gradient)` where the gradient is not 0 -/
def FOC (a : ℝ) (g : Rel) : Prop :=
  (∀ x, 0 ≤ x → x ≤ 1 / a → k a g x ≠ 0 → g.g1 x = -Real.sign (k a g x)) ∧
  (∀ x, 0 ≤ x → x ≤ 1 → d0 a g x ≠ 0 → g.g0 x = -Real.sign (d0 a g x))

def IsMin (a : ℝ) (g : Rel) : Prop := ∀ g' : Rel, F a g ≤ F a g'

/-! ## the remaining hypotheses -/

def MinExists (a : ℝ) : Prop := ∃ g : Rel, IsMin a g ∧ FOC a g

def CaseFar (a : ℝ) : Prop := ∀ (g : Rel) (y : ℝ), 0 ≤ P a g (1 / a) → IsLastZero a g y →
  1 / (2 * a) ≤ y → Fst a ≤ F a g

def CaseMid (a : ℝ) : Prop := ∀ (g : Rel) (y : ℝ), IsMin a g → FOC a g → 0 ≤ P a g (1 / a) →
  IsLastZero a g y → 1 / a ^ 2 ≤ y → y < 1 / (2 * a) → Fst a ≤ F a g

def CaseNear (a : ℝ) : Prop := ∀ (g : Rel) (y : ℝ), IsMin a g → FOC a g → 0 ≤ P a g (1 / a) →
  IsLastZero a g y → y < 1 / a ^ 2 → Fst a ≤ F a g

/-! ## the symmetry preserves the first-order conditions -/

lemma k_neg (g : Rel) (x : ℝ) : k a g.neg x = -k a g x := by
  simp only [k, P_neg]
  have : ∫ u in (a * x)..1, g.neg.g0 u = -∫ u in (a * x)..1, g.g0 u := by
    simp only [neg]; rw [intervalIntegral.integral_neg]
  rw [this]; ring

lemma d0_neg (g : Rel) (x : ℝ) : d0 a g.neg x = -d0 a g x := by
  simp only [d0, k_neg, P_neg]; split_ifs <;> ring

lemma FOC_neg {g : Rel} (h : FOC a g) : FOC a g.neg := by
  refine ⟨fun x h0 h1 hk => ?_, fun x h0 h1 hd => ?_⟩
  · rw [k_neg] at hk ⊢
    have := h.1 x h0 h1 (fun e => hk (by rw [e, neg_zero]))
    simp only [neg, this, Real.sign_neg, neg_neg]
  · rw [d0_neg] at hd ⊢
    have := h.2 x h0 h1 (fun e => hd (by rw [e, neg_zero]))
    simp only [neg, this, Real.sign_neg, neg_neg]

lemma IsMin_neg {g : Rel} (h : IsMin a g) : IsMin a g.neg := by
  intro g'; rw [F_neg]; exact h g'

/-- **top level**: the four statements give `F ≥ F*` for every relaxed colouring -/
theorem relBound_of_cases (ha : 1 ≤ a) (hmin : MinExists a) (hfar : CaseFar a)
    (hmid : CaseMid a) (hnear : CaseNear a) : RelBound a := by
  obtain ⟨m, hm, hf⟩ := hmin
  have key : ∀ m : Rel, IsMin a m → FOC a m → 0 ≤ P a m (1 / a) → Fst a ≤ F a m := by
    intro m hm hf hP
    obtain ⟨y, hy⟩ := exists_lastZero m ha hP
    rcases le_or_gt (1 / (2 * a)) y with h1 | h1
    · exact hfar m y hP hy h1
    · rcases le_or_gt (1 / a ^ 2) y with h2 | h2
      · exact hmid m y hm hf hP hy h2 h1
      · exact hnear m y hm hf hP hy h2
  have hm' : Fst a ≤ F a m := by
    rcases le_or_gt 0 (P a m (1 / a)) with hP | hP
    · exact key m hm hf hP
    · rw [← F_neg]
      exact key m.neg (IsMin_neg hm) (FOC_neg hf) (by rw [P_neg]; linarith)
  intro g
  exact hm'.trans (hm g)

end Rel

/-- **conditional discrete theorem**: for an integer `A ≥ 1` with the four statements,
  `M_A(n) ≥ n²/(A³D) − 4n` for all `n`. -/
theorem Mmin_lower_of_cases {A : ℕ} (hA : 1 ≤ A) (hmin : Rel.MinExists A)
    (hfar : Rel.CaseFar A) (hmid : Rel.CaseMid A) (hnear : Rel.CaseNear A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dg A) - 4 * n ≤ Mmin A n := by
  have hAr : (1:ℝ) ≤ A := by exact_mod_cast hA
  exact Mmin_lower_of_cont hA
    (contBound_of_relBound hAr (Rel.relBound_of_cases hAr hmin hfar hmid hnear)) n

end Asym
