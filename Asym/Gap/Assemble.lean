/-
  Asym.Gap.Assemble — the cases put together (proof_a5_127_v2.md §8).
  For every real `a ≥ 5`, two analytic statements (a minimiser exists, every minimiser satisfies
  the first-order conditions almost everywhere) give `F ≥ F*` for every relaxed colouring, hence
  the discrete lower bound. The penalty inequality is proved in `PenId`. With the unconditional result for `a ≥ 64`
  this covers every integer `a ≥ 5`.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Case4a
import Asym.Gap.PenId
import Asym.Bal24

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym

namespace Rel

variable {a : ℝ}

/-- **case 4** (`y < ε²`) for a minimiser: case 4b if `ρ < ε²/3`, case 4a otherwise -/
theorem caseNear_ae (ha : 5 ≤ a) (H : PenLower a) (hM : MinFOCae a) {g : Rel} (hmin : IsMin a g)
    {y : ℝ} (hy : IsLastZero a g y) (hy2 : y < 1 / a ^ 2) : Fst a ≤ F a g := by
  have hyL : y ≤ (1 / a) ^ 2 := by rw [div_pow, one_pow]; exact hy2.le
  rcases lt_or_ge (3 * P a g ((1 / a) ^ 2)) ((1 / a) ^ 2) with h | h
  · exact case4b ha H hM hmin hy hyL h
  · exact case4a g ha H hy hyL h

/-- the two analytic statements that remain as hypotheses -/
def GapHyp (a : ℝ) : Prop := (∃ g : Rel, IsMin a g) ∧ MinFOCae a

/-- **the relaxed bound for every real `a ≥ 5`** under the two analytic statements -/
theorem relBound_of_gapHyp (ha : 5 ≤ a) (hyp : GapHyp a) : RelBound a := by
  obtain ⟨⟨m, hm⟩, hM⟩ := hyp
  have ha1 : (1:ℝ) ≤ a := by linarith
  have H : PenLower a := penLower_of_ge_one ha1
  have key : ∀ m : Rel, IsMin a m → 0 ≤ P a m (1 / a) → Fst a ≤ F a m := by
    intro m hm hP
    obtain ⟨y, hy⟩ := exists_lastZero m ha1 hP
    rcases le_or_gt (1 / (2 * a)) y with h1 | h1
    · exact caseFar_of_penLower ha H m y hP hy h1
    · rcases le_or_gt (1 / a ^ 2) y with h2 | h2
      · exact caseMid_ae ha H hM hm hy h2 h1
      · exact caseNear_ae ha H hM hm hy h2
  have hm' : Fst a ≤ F a m := by
    rcases le_or_gt 0 (P a m (1 / a)) with hP | hP
    · exact key m hm hP
    · rw [← F_neg]
      exact key m.neg (IsMin_neg hm) (by rw [P_neg]; linarith)
  intro g
  exact hm'.trans (hm g)

end Rel

/-- **the discrete bound for an integer `A ≥ 5`** under the two analytic statements -/
theorem Mmin_lower_of_gapHyp {A : ℕ} (hA : 5 ≤ A) (hyp : Rel.GapHyp A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dg A) - 4 * n ≤ Mmin A n := by
  have hA5 : (5:ℝ) ≤ A := by exact_mod_cast hA
  exact Mmin_lower_of_cont (by omega)
    (contBound_of_relBound (by linarith) (Rel.relBound_of_gapHyp hA5 hyp)) n

/-- **every integer `A ≥ 5`**: unconditional for `A ≥ 64`, and for `5 ≤ A ≤ 63` from the two
  analytic statements -/
theorem Mmin_lower_ge5 {A : ℕ} (hA : 5 ≤ A) (hyp : A < 64 → Rel.GapHyp A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dg A) - 4 * n ≤ Mmin A n := by
  rcases lt_or_ge A 64 with h | h
  · exact Mmin_lower_of_gapHyp hA (hyp h) n
  · have := Mmin_lower_exact_64 h n
    have e : Dst (A:ℝ) = Dg (A:ℝ) := by unfold Dst Dg; rfl
    rwa [e] at this

end Asym

