/-
  Axay34.Final — the main theorems for a = 3 and a = 4:
    M₃(n) = n²/6669 + O(n),   M₄(n) = n²/36416 + O(n)
  (n²/(a³D), D = 8a³ + 4a² − 2a + 1; D(3) = 247, D(4) = 569).  Written with AI Assistant.
-/
import Axay34.Glue3
import Axay34.Glue4
import Asym.DiscStar

namespace Axay34

/-- **a = 3**: n²/6669 − 4n ≤ M₃(n) ≤ n²/6669 + 7n for every n -/
theorem M3_bounds (n : ℕ) :
    (n:ℝ) ^ 2 / 6669 - 4 * n ≤ Asym.Mmin 3 n ∧ (Asym.Mmin 3 n : ℝ) ≤ (n:ℝ) ^ 2 / 6669 + 7 * n := by
  refine ⟨A3.Mmin_lower n, ?_⟩
  have h := Asym.Mmin_upper_exact (A := 3) (by norm_num) n
  have e : ((3:ℕ):ℝ) ^ 3 * Asym.Dst ((3:ℕ):ℝ) = 6669 := by unfold Asym.Dst; norm_num
  rwa [e] at h

/-- **a = 4**: n²/36416 − 4n ≤ M₄(n) ≤ n²/36416 + 7n for every n -/
theorem M4_bounds (n : ℕ) :
    (n:ℝ) ^ 2 / 36416 - 4 * n ≤ Asym.Mmin 4 n ∧ (Asym.Mmin 4 n : ℝ) ≤ (n:ℝ) ^ 2 / 36416 + 7 * n := by
  refine ⟨A4.Mmin_lower n, ?_⟩
  have h := Asym.Mmin_upper_exact (A := 4) (by norm_num) n
  have e : ((4:ℕ):ℝ) ^ 3 * Asym.Dst ((4:ℕ):ℝ) = 36416 := by unfold Asym.Dst; norm_num
  rwa [e] at h

/-- O(n) form: |M₃(n) − n²/6669| ≤ 7n -/
theorem M3_asymptotic (n : ℕ) : |(Asym.Mmin 3 n : ℝ) - (n:ℝ) ^ 2 / 6669| ≤ 7 * (n:ℝ) := by
  obtain ⟨h1, h2⟩ := M3_bounds n
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_le]; constructor <;> linarith

/-- O(n) form: |M₄(n) − n²/36416| ≤ 7n -/
theorem M4_asymptotic (n : ℕ) : |(Asym.Mmin 4 n : ℝ) - (n:ℝ) ^ 2 / 36416| ≤ 7 * (n:ℝ) := by
  obtain ⟨h1, h2⟩ := M4_bounds n
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_le]; constructor <;> linarith

end Axay34
