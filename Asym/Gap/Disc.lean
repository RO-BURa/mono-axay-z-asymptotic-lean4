/-
  Asym.Gap.Disc — the discrete lower bound from the continuous one, for any integer A ≥ 1.
  Written with AI Assistant (2026-12-11). Same argument as `disc_lower_exact_128` (Bal21),
  with the continuous bound `a/D ≤ J` taken as the hypothesis `ContBound a`.
-/
import Asym.DiscMain
import Asym.DiscBound

open MeasureTheory Set

noncomputable section

namespace Asym

/-- `D(a) = 8a³ + 4a² − 2a + 1` -/
def Dg (a : ℝ) : ℝ := 8 * a ^ 3 + 4 * a ^ 2 - 2 * a + 1

lemma Dg_pos {a : ℝ} (ha : 1 ≤ a) : 0 < Dg a := by
  unfold Dg; nlinarith [sq_nonneg a, mul_pos (by linarith : (0:ℝ) < a) (by linarith : (0:ℝ) < a)]

/-- the continuous lower bound `J ≥ a/D` for every colouring -/
def ContBound (a : ℝ) : Prop :=
  ∀ μ q ρ : ℝ → ℝ, Col μ → Col q → Col ρ → a / Dg a ≤ J a μ q ρ

theorem disc_lower_of_cont {A : ℕ} (hA : 1 ≤ A) (H : ContBound (A:ℝ)) (n : ℕ) (col : ℕ → Bool) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dg A) - 4 * n ≤ monoTriples A n col := by
  have hA1 : 1 ≤ A := hA
  have hA0 : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hAr : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hD := Dg_pos (a := (A:ℝ)) (by linarith)
  set L₀ : ℝ := (A:ℝ) / Dg A with hL₀
  have hL₀0 : 0 ≤ L₀ := div_nonneg hA0.le hD.le
  have hcount0 : (0:ℝ) ≤ monoTriples A n col := Nat.cast_nonneg _
  set m := n / (A * A) with hm
  have hAAm : A * A * m ≤ n := by rw [hm, mul_comm]; exact Nat.div_mul_le_self n (A * A)
  have hdm := Nat.div_add_mod n (A * A)
  have hmod := Nat.mod_lt n (show 0 < A * A by positivity)
  rw [← hm] at hdm
  have hkey : (m:ℝ) ^ 2 * L₀ - 3 * ((A:ℝ) ^ 2 * m) ≤ monoTriples A n col := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · rw [hm0]; simp
    · have hred := disc_reduction hA1 hm0 col
      have hJ' : L₀ ≤ J A (muS A m col) (qS A m col) (rhoS A m col) :=
        H _ _ _ (col_muS A m col) (col_qS A m col) (col_rhoS A m col)
      have hmono : (monoTriples A (A * A * m) col : ℝ) ≤ monoTriples A n col := by
        exact_mod_cast monoTriples_mono A hAAm col
      have h2 : (m:ℝ) ^ 2 * L₀ ≤ (m:ℝ) ^ 2 * J A (muS A m col) (qS A m col) (rhoS A m col) :=
        mul_le_mul_of_nonneg_left hJ' (by positivity)
      linarith
  have hmr1 : ((A:ℝ) ^ 2) * m ≤ n := by
    have : ((A * A * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hAAm
    push_cast at this; nlinarith
  have hmr2 : (n:ℝ) < (A:ℝ) ^ 2 * (m + 1) := by
    have : n < A * A * (m + 1) := by nlinarith
    have : (n:ℝ) < ((A * A * (m + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; nlinarith
  have hA2 : (0:ℝ) < (A:ℝ) ^ 2 := by positivity
  set x : ℝ := (n:ℝ) / (A:ℝ) ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hxm : x - 1 ≤ m := by
    rw [hx, sub_le_iff_le_add, div_le_iff₀ hA2]; nlinarith
  have hm2 : x ^ 2 - 2 * x ≤ (m:ℝ) ^ 2 := by
    rcases le_or_gt 1 x with h | h
    · have h1 : 0 ≤ x - 1 := by linarith
      have h2 := pow_le_pow_left₀ h1 hxm 2
      nlinarith
    · nlinarith [sq_nonneg (m:ℝ)]
  have hnL : (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dg A) = x ^ 2 * L₀ := by
    have hDne : Dg A ≠ 0 := hD.ne'
    rw [hx, hL₀]; field_simp
  have h3 : 2 * x * L₀ ≤ n := by
    have hxn : x ≤ n := by
      rw [hx, div_le_iff₀ hA2]
      have : (1:ℝ) ≤ (A:ℝ) ^ 2 := by nlinarith
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hL₀2 : L₀ ≤ 1 / 2 := by
      rw [hL₀, div_le_iff₀ hD]; unfold Dg; nlinarith
    nlinarith
  have h4 : 3 * ((A:ℝ) ^ 2 * m) ≤ 3 * n := by linarith
  have h5 : (x ^ 2 - 2 * x) * L₀ ≤ (m:ℝ) ^ 2 * L₀ := mul_le_mul_of_nonneg_right hm2 hL₀0
  rw [hnL]
  nlinarith

/-- **the discrete lower bound for `M_a(n)` with the exact constant** (integer `A ≥ 128`, all `n`):
  `M_A(n) ≥ n²/(A³(8A³ + 4A² − 2A + 1)) − 4n` -/
theorem Mmin_lower_of_cont {A : ℕ} (hA : 1 ≤ A) (H : ContBound (A:ℝ)) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dg A) - 4 * n ≤ Mmin A n := by
  have hne : {k | ∃ col : ℕ → Bool, monoTriples A n col = k}.Nonempty := ⟨_, colHalf A n, rfl⟩
  obtain ⟨col, hcol⟩ := Nat.sInf_mem hne
  unfold Mmin; rw [← hcol]; exact disc_lower_of_cont hA H n col



end Asym
