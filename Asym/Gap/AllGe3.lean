/-
  Asym.Gap.AllGe3 — the asymptotic for every integer `a ≥ 3` in one statement.
  a = 3, 4: `Axay34.Final` (local analysis and kernel-checked certificates);
  a = 5, …, 63: `Asym.Gap.Final` (relaxed minimiser, first-order conditions, four cases);
  a ≥ 64: `Asym.Bal24`. Upper bound: `Asym.Mmin_upper_exact`.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Final
import Axay34.Final

noncomputable section

namespace Asym

/-- **two-sided bound for every integer `A ≥ 3`**, `D(A) = 8A³ + 4A² − 2A + 1` -/
theorem Mmin_bounds_ge3 {A : ℕ} (hA : 3 ≤ A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 4 * n ≤ Mmin A n ∧
      (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n := by
  refine ⟨?_, Mmin_upper_exact (by omega) n⟩
  rcases (by omega : A = 3 ∨ A = 4 ∨ 5 ≤ A) with h | h | h
  · subst h
    have e : ((3:ℕ):ℝ) ^ 3 * Dst ((3:ℕ):ℝ) = 6669 := by unfold Dst; norm_num
    rw [e]; exact (Axay34.M3_bounds n).1
  · subst h
    have e : ((4:ℕ):ℝ) ^ 3 * Dst ((4:ℕ):ℝ) = 36416 := by unfold Dst; norm_num
    rw [e]; exact (Axay34.M4_bounds n).1
  · have e : Dst (A:ℝ) = Dg (A:ℝ) := by unfold Dst Dg; rfl
    rw [e]; exact Mmin_lower_ge5_final h n

/-- **`M_a(n) = n²/(a³·D(a)) + O(n)` for every integer `a ≥ 3`**, with `|error| ≤ 7n` -/
theorem Mmin_asymptotic_ge3 {A : ℕ} (hA : 3 ≤ A) (n : ℕ) :
    |(Mmin A n : ℝ) - (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A)| ≤ 7 * (n:ℝ) := by
  obtain ⟨h1, h2⟩ := Mmin_bounds_ge3 hA n
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_le]; constructor <;> linarith

end Asym
