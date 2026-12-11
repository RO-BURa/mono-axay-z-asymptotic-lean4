/-
  Asym.Gap.AssembleFOC — the cases put together with the first-order conditions proved
  (`FOC.lean`). For every integer `a ≥ 5` the discrete lower bound now rests on one analytic
  statement only: for `5 ≤ a < 64` a minimiser of `F` exists.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Assemble
import Asym.Gap.FOC

open MeasureTheory Set

noncomputable section

namespace Asym

namespace Rel

/-- the relaxed bound for every real `a ≥ 5` once a minimiser exists -/
theorem relBound_of_minExists {a : ℝ} (ha : 5 ≤ a) (hex : ∃ g : Rel, IsMin a g) : RelBound a :=
  relBound_of_gapHyp ha ⟨hex, minFOCae (by linarith)⟩

end Rel

/-- **the discrete lower bound for every integer `A ≥ 5`**, assuming only that `F` has a
minimiser when `5 ≤ A < 64` -/
theorem Mmin_lower_ge5_foc {A : ℕ} (hA : 5 ≤ A) (hex : A < 64 → ∃ g : Rel, Rel.IsMin A g)
    (n : ℕ) : (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dg A) - 4 * n ≤ Mmin A n := by
  have hA1 : (1:ℝ) < A := by
    have : (5:ℝ) ≤ A := by exact_mod_cast hA
    linarith
  exact Mmin_lower_ge5 hA (fun h => ⟨hex h, Rel.minFOCae hA1⟩) n

end Asym
