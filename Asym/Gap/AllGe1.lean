/-
  Asym.Gap.AllGe1 — the asymptotic for **every integer `a ≥ 1`** in one statement:
        |M_a(n) − n²/(a³·D(a))| ≤ 7(n + 1),        D(a) = 8a³ + 4a² − 2a + 1.
  a = 1: `Asym.Gap.One` (lower bound, relaxed minimiser and its sign dynamics) and
         `Asym.Gap.OneUpper` (upper bound); D(1) = 11, so M₁(n) = n²/11 + O(n);
  a = 2: `Far221` (the 2x + 2y = z development), D(2) = 77, n²/616;
  a ≥ 3: `Asym.Gap.AllGe3`.
  Written with AI Assistant (2026-12-12).
-/
import Asym.Gap.AllGe3
import Asym.Gap.One
import Asym.Gap.OneUpper
import Far221.DiscUpper

noncomputable section

namespace Asym

/-- the count of `Far221` is the count here with `a = 2` -/
lemma monoTriples_two (n : ℕ) (col : ℕ → Bool) : monoTriples 2 n col = L221.monoTriples n col :=
  rfl

/-- `a = 2`: `n²/616 − 7(n + 1) ≤ M₂(n) ≤ n²/616 + 7n` -/
theorem Mmin_bounds_two (n : ℕ) :
    (n:ℝ) ^ 2 / 616 - 7 * (n + 1) ≤ Mmin 2 n ∧ (Mmin 2 n : ℝ) ≤ (n:ℝ) ^ 2 / 616 + 7 * n := by
  constructor
  · have hne : {k | ∃ col : ℕ → Bool, monoTriples 2 n col = k}.Nonempty :=
      ⟨_, colHalf 2 n, rfl⟩
    obtain ⟨col, hcol⟩ := Nat.sInf_mem hne
    unfold Mmin; rw [← hcol, monoTriples_two]
    exact (L221.mono_2x2y_z n).1 col
  · have h := Mmin_upper_exact (le_refl 2) n
    have e : ((2:ℕ):ℝ) ^ 3 * Dst ((2:ℕ):ℝ) = 616 := by unfold Dst; norm_num
    rw [e] at h; exact h

/-- `a = 1`: `n²/11 − 4n ≤ M₁(n) ≤ n²/11 + 7n` -/
theorem Mmin_bounds_one (n : ℕ) :
    (n:ℝ) ^ 2 / 11 - 4 * n ≤ Mmin 1 n ∧ (Mmin 1 n : ℝ) ≤ (n:ℝ) ^ 2 / 11 + 7 * n :=
  ⟨Mmin_lower_one n, Mmin_upper_one n⟩

/-- **two-sided bound for every integer `A ≥ 1`** -/
theorem Mmin_bounds_ge1 {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 7 * (n + 1) ≤ Mmin A n ∧
      (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rcases (by omega : A = 1 ∨ A = 2 ∨ 3 ≤ A) with h | h | h
  · subst h
    have e : ((1:ℕ):ℝ) ^ 3 * Dst ((1:ℕ):ℝ) = 11 := by unfold Dst; norm_num
    rw [e]
    obtain ⟨h1, h2⟩ := Mmin_bounds_one n
    exact ⟨by linarith, h2⟩
  · subst h
    have e : ((2:ℕ):ℝ) ^ 3 * Dst ((2:ℕ):ℝ) = 616 := by unfold Dst; norm_num
    rw [e]
    exact Mmin_bounds_two n
  · obtain ⟨h1, h2⟩ := Mmin_bounds_ge3 h n
    exact ⟨by linarith, h2⟩

/-- **`M_a(n) = n²/(a³·D(a)) + O(n)` for every integer `a ≥ 1`**, with `|error| ≤ 7(n + 1)`,
  `D(a) = 8a³ + 4a² − 2a + 1` -/
theorem Mmin_asymptotic_ge1 {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    |(Mmin A n : ℝ) - (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A)| ≤ 7 * ((n:ℝ) + 1) := by
  obtain ⟨h1, h2⟩ := Mmin_bounds_ge1 hA n
  rw [abs_le]; constructor <;> linarith

/-- the same statement with the minimum written out over all colourings -/
theorem mono_axay_z_all {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    (∀ col : ℕ → Bool,
      (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 7 * (n + 1) ≤ (monoTriples A n col : ℝ)) ∧
    (∃ col : ℕ → Bool,
      (monoTriples A n col : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n) := by
  obtain ⟨h1, h2⟩ := Mmin_bounds_ge1 hA n
  have hne : {k | ∃ col : ℕ → Bool, monoTriples A n col = k}.Nonempty := ⟨_, colHalf A n, rfl⟩
  obtain ⟨c0, hc0⟩ := Nat.sInf_mem hne
  refine ⟨fun col => h1.trans ?_, ⟨c0, ?_⟩⟩
  · exact_mod_cast Mmin_le_mono col
  · unfold Mmin at h2; rw [← hc0] at h2; exact h2

end Asym
