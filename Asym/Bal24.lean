/-
  Asym.Bal24 — consequences of Theorem G4 at `a ≥ 64` (Bal23):

    Jmin_exact_64          : J_min(a) = a/(8a³ + 4a² − 2a + 1)                   (real a ≥ 64)
    disc_lower_exact_64, Mmin_lower_exact_64 : the discrete form                (integer A ≥ 64)
    J_third_order_64, J_second_order_64      : Theorems G3 and G for a ≥ 64
    Mmin_lower_third_64, Mmin_lower_second_64 : their discrete forms
-/
import Asym.Bal23

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ : ℝ → ℝ} {a : ℝ}

/-- **the exact value of the continuum minimum**: for every real `a ≥ 64`,
  `J_min(a) = a/(8a³ + 4a² − 2a + 1)` -/
theorem Jmin_exact_64 (ha : 64 ≤ a) : Jmin a = a / Dst a := by
  apply le_antisymm (Jmin_upper_exact (by linarith))
  have hne : {x | ∃ μ q ρ : ℝ → ℝ, Col μ ∧ Col q ∧ Col ρ ∧ x = J a μ q ρ}.Nonempty :=
    ⟨_, half, half, fun _ => 1, Col_half, Col_half, Col_one, rfl⟩
  apply le_csInf hne
  rintro x ⟨μ, q, ρ, hμ, hq, hρ, rfl⟩
  exact J_exact_64 hμ hq hρ ha

/-- the same, unfolded: `8a² J_min(a) = 8a³/(8a³ + 4a² − 2a + 1)` for `a ≥ 64` -/
theorem Jmin_exact_64' (ha : 64 ≤ a) :
    8 * a ^ 2 * Jmin a = 8 * a ^ 3 / (8 * a ^ 3 + 4 * a ^ 2 - 2 * a + 1) := by
  rw [Jmin_exact_64 ha]
  have hD := Dst_pos (a := a) (by linarith)
  unfold Dst at hD ⊢
  field_simp

/-- **Theorem G3** for `a ≥ 64`: `8a²J ≥ 1 − 1/(2a) + 1/(2a²) − 2/a³` -/
theorem J_third_order_64 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 64 ≤ a) :
    1 - 1 / (2 * a) + 1 / (2 * a ^ 2) - 2 / a ^ 3 ≤ 8 * a ^ 2 * J a μ q ρ := by
  have h := J_exact_64 hμ hq hρ ha
  have := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8 * a ^ 2 by positivity)
  linarith [third_le_exact (a := a) (by linarith)]

/-- **Theorem G** for `a ≥ 64`: `8a²J ≥ 1 − 1/(2a) − 1/a³` -/
theorem J_second_order_64 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 64 ≤ a) :
    1 - 1 / (2 * a) - 1 / a ^ 3 ≤ 8 * a ^ 2 * J a μ q ρ :=
  (second_le_third (by linarith)).trans (J_third_order_64 hμ hq hρ ha)

/-! ## The discrete statements -/

/-- **discrete lower bound, exact constant**: for every colouring of `[n]`, `A ≥ 64` -/
theorem disc_lower_exact_64 {A : ℕ} (hA : 64 ≤ A) (n : ℕ) (col : ℕ → Bool) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 4 * n ≤ monoTriples A n col := by
  have hA1 : 1 ≤ A := by omega
  have hA0 : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hAr : (64:ℝ) ≤ A := by exact_mod_cast hA
  have hD := Dst_pos (a := (A:ℝ)) (by linarith)
  set L₀ : ℝ := (A:ℝ) / Dst A with hL₀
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
        J_exact_64 (a := (A:ℝ)) (col_muS A m col) (col_qS A m col) (col_rhoS A m col) hAr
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
  have hnL : (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) = x ^ 2 * L₀ := by
    have hDne : Dst A ≠ 0 := hD.ne'
    rw [hx, hL₀]; field_simp
  have h3 : 2 * x * L₀ ≤ n := by
    have hxn : x ≤ n := by
      rw [hx, div_le_iff₀ hA2]
      have : (1:ℝ) ≤ (A:ℝ) ^ 2 := by nlinarith
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hL₀2 : L₀ ≤ 1 / 2 := by
      have : L₀ ≤ 1 / (8 * (A:ℝ) ^ 2) := Dst_le (a := (A:ℝ)) (by linarith)
      have : 1 / (8 * (A:ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    nlinarith
  have h4 : 3 * ((A:ℝ) ^ 2 * m) ≤ 3 * n := by linarith
  have h5 : (x ^ 2 - 2 * x) * L₀ ≤ (m:ℝ) ^ 2 * L₀ := mul_le_mul_of_nonneg_right hm2 hL₀0
  rw [hnL]
  nlinarith

/-- **the discrete lower bound for `M_a(n)` with the exact constant** (integer `A ≥ 64`, all `n`):
  `M_A(n) ≥ n²/(A³(8A³ + 4A² − 2A + 1)) − 4n` -/
theorem Mmin_lower_exact_64 {A : ℕ} (hA : 64 ≤ A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 4 * n ≤ Mmin A n := by
  have hne : {k | ∃ col : ℕ → Bool, monoTriples A n col = k}.Nonempty := ⟨_, colHalf A n, rfl⟩
  obtain ⟨col, hcol⟩ := Nat.sInf_mem hne
  unfold Mmin; rw [← hcol]; exact disc_lower_exact_64 hA n col


/-- the discrete third-order lower bound for `M_a(n)` (integer `A ≥ 64`, all `n`) -/
theorem Mmin_lower_third_64 {A : ℕ} (hA : 64 ≤ A) (n : ℕ) :
    (1 - 1 / (2 * (A:ℝ)) + 1 / (2 * (A:ℝ) ^ 2) - 2 / (A:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n
      ≤ Mmin A n := by
  have hAr : (64:ℝ) ≤ A := by exact_mod_cast hA
  have hA0 : (0:ℝ) < A := by linarith
  have hD := Dst_pos (a := (A:ℝ)) (by linarith)
  have h := Mmin_lower_exact_64 hA n
  have h3 := third_le_exact (a := (A:ℝ)) (by linarith)
  have hn : (0:ℝ) ≤ (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) := by positivity
  have := mul_le_mul_of_nonneg_right h3 hn
  have e : 8 * (A:ℝ) ^ 2 * ((A:ℝ) / Dst A) * ((n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6))
      = (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) := by
    field_simp
  have e2 : (1 - 1 / (2 * (A:ℝ)) + 1 / (2 * (A:ℝ) ^ 2) - 2 / (A:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6)
      = (1 - 1 / (2 * (A:ℝ)) + 1 / (2 * (A:ℝ) ^ 2) - 2 / (A:ℝ) ^ 3) * ((n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6)) := by
    ring
  linarith

/-- the discrete second-order lower bound for `M_a(n)` (integer `A ≥ 64`, all `n`) -/
theorem Mmin_lower_second_64 {A : ℕ} (hA : 64 ≤ A) (n : ℕ) :
    (1 - 1 / (2 * (A:ℝ)) - 1 / (A:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n ≤ Mmin A n := by
  have hAr : (64:ℝ) ≤ A := by exact_mod_cast hA
  have h := Mmin_lower_third_64 hA n
  have h2 := second_le_third (a := (A:ℝ)) (by linarith)
  have hn : (0:ℝ) ≤ (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) := by positivity
  have := mul_le_mul_of_nonneg_right h2 hn
  have e1 : (1 - 1 / (2 * (A:ℝ)) - 1 / (A:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6)
      = (1 - 1 / (2 * (A:ℝ)) - 1 / (A:ℝ) ^ 3) * ((n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6)) := by ring
  have e2 : (1 - 1 / (2 * (A:ℝ)) + 1 / (2 * (A:ℝ) ^ 2) - 2 / (A:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6)
      = (1 - 1 / (2 * (A:ℝ)) + 1 / (2 * (A:ℝ) ^ 2) - 2 / (A:ℝ) ^ 3) * ((n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6)) := by
    ring
  linarith

end Asym
