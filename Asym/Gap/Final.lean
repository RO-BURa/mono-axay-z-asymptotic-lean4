/-
  Asym.Gap.Final — the discrete lower bound for every integer `a ≥ 5`, with no hypotheses.
  Combines `AssembleFOC` (cases, penalty inequality, first-order conditions) with `Exist`
  (existence of a minimiser) and, for `a ≥ 64`, the result of `Asym.Bal24`.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.AssembleFOC
import Asym.Gap.Exist

noncomputable section

namespace Asym

/-- **the discrete lower bound for every integer `A ≥ 5`**:
`n² / (A³·D(A)) − 4n ≤ Mmin A n` with `D(A) = 8A³ + 4A² − 2A + 1` -/
theorem Mmin_lower_ge5_final {A : ℕ} (hA : 5 ≤ A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dg A) - 4 * n ≤ Mmin A n := by
  have hA1 : (1:ℝ) ≤ A := by
    have : (5:ℝ) ≤ A := by exact_mod_cast hA
    linarith
  exact Mmin_lower_ge5_foc hA (fun _ => Rel.exists_isMin hA1) n

end Asym
