/-
  Asym.DiscMain — **the discrete asymptotic theorem**.

  M_a(n) := min over 2-colourings of [1, n] of the number of monochromatic ordered solutions
  (x, y, z) ∈ [1, n]³ of a x + a y = z.  For every integer a ≥ 65536 and every n,

        (1 − 800/a) · n²/(8a⁶) − 4n  ≤  M_a(n)  ≤  n²/(8a⁶),

  so 1 − 800/a − 32a⁶/n ≤ 8a⁶ M_a(n)/n² ≤ 1, and 8a⁶ M_a(n)/n² → 1 (n → ∞, then a → ∞).
  Lower bound: Lemma 0 (`disc_reduction`) + the continuum bound (`asymptotic_rate`).
  Upper bound: colour [1, n/(2a²)] ∪ (n/a, n] red, the rest blue.
-/
import Asym.DiscBound

open Finset

noncomputable section

namespace Asym

/-- **the discrete lower bound** -/
theorem disc_lower {A : ℕ} (hA : 65536 ≤ A) (n : ℕ) (col : ℕ → Bool) :
    (1 - 800 / (A:ℝ)) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n ≤ monoTriples A n col := by
  have hA1 : 1 ≤ A := by omega
  have hA0 : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hAr : (65536:ℝ) ≤ A := by exact_mod_cast hA
  set L₀ : ℝ := (1 - 800 / (A:ℝ)) / (8 * (A:ℝ) ^ 2) with hL₀
  have h800 : 800 / (A:ℝ) ≤ 1 := by rw [div_le_one hA0]; linarith
  have hL₀0 : 0 ≤ L₀ := div_nonneg (by linarith) (by positivity)
  have hL₀1 : L₀ ≤ 1 / (8 * (A:ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ 800 / (A:ℝ) := by positivity
    linarith
  have hcount0 : (0:ℝ) ≤ monoTriples A n col := Nat.cast_nonneg _
  set m := n / (A * A) with hm
  have hAAm : A * A * m ≤ n := by rw [hm, mul_comm]; exact Nat.div_mul_le_self n (A * A)
  have hdm := Nat.div_add_mod n (A * A)
  have hmod := Nat.mod_lt n (show 0 < A * A by positivity)
  rw [← hm] at hdm
  -- the key inequality, for every m
  have hkey : (m:ℝ) ^ 2 * L₀ - 3 * ((A:ℝ) ^ 2 * m) ≤ monoTriples A n col := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · rw [hm0]; simp
    · have hred := disc_reduction hA1 hm0 col
      have hJ := asymptotic_rate (a := (A:ℝ)) hAr (col_muS A m col) (col_qS A m col)
        (col_rhoS A m col)
      have hmono : (monoTriples A (A * A * m) col : ℝ) ≤ monoTriples A n col := by
        exact_mod_cast monoTriples_mono A hAAm col
      have h2 : (m:ℝ) ^ 2 * L₀ ≤ (m:ℝ) ^ 2 * J A (muS A m col) (qS A m col) (rhoS A m col) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
      linarith
  -- m is about n/A²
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
  -- assemble
  have hnL : (1 - 800 / (A:ℝ)) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) = x ^ 2 * L₀ := by
    rw [hx, hL₀]; field_simp
  have h3 : 2 * x * L₀ ≤ n := by
    have hxn : x ≤ n := by
      rw [hx, div_le_iff₀ hA2]
      have : (1:ℝ) ≤ (A:ℝ) ^ 2 := by nlinarith
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hL₀2 : L₀ ≤ 1 / 2 := by
      have : 1 / (8 * (A:ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    nlinarith
  have h4 : 3 * ((A:ℝ) ^ 2 * m) ≤ 3 * n := by linarith
  have h5 : (x ^ 2 - 2 * x) * L₀ ≤ (m:ℝ) ^ 2 * L₀ := mul_le_mul_of_nonneg_right hm2 hL₀0
  rw [hnL]
  nlinarith

/-! ## The upper bound -/

/-- the "first half red" colouring of `[1, n]`: red on `[1, n/(2a²)] ∪ (n/a, n]` -/
def colHalf (A n : ℕ) (v : ℕ) : Bool := decide (2 * (A * A) * v ≤ n ∨ n < A * v)

lemma tri_count (K : ℕ) : ∑ x ∈ Icc 1 K, ((K - x : ℕ) : ℝ) = (K:ℝ) * (K - 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have e : ∀ x ∈ Icc 1 K, ((K + 1 - x : ℕ) : ℝ) = ((K - x : ℕ) : ℝ) + 1 := by
      intro x hx
      simp only [mem_Icc] at hx
      have : K + 1 - x = (K - x) + 1 := by omega
      rw [this]; push_cast; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ih]
    simp
    ring

/-- **the discrete upper bound**: the first-half-red colouring has ≤ n²/(8a⁶) solutions -/
theorem disc_upper {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    (monoTriples A n (colHalf A n) : ℝ) ≤ (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) := by
  rw [monoTriples_eq hA]
  have hsub : (solP A n).filter (fun p => colHalf A n p.1 = colHalf A n p.2
      ∧ colHalf A n p.2 = colHalf A n (A * (p.1 + p.2))) ⊆ solP (2 * A ^ 3) n := by
    intro p hp
    simp only [solP, mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6, h7⟩ := hp
    refine ⟨⟨⟨h1, h2⟩, h3, h4⟩, ?_⟩
    unfold colHalf at h6 h7
    rw [decide_eq_decide] at h6 h7
    have hx : A * p.1 ≤ n := le_trans (Nat.mul_le_mul_left A (by omega)) h5
    have hy : A * p.2 ≤ n := le_trans (Nat.mul_le_mul_left A (by omega)) h5
    have hz : A * (A * (p.1 + p.2)) = A * A * p.1 + A * A * p.2 := by ring
    have hgoal : 2 * A ^ 3 * (p.1 + p.2) = 2 * (A * A) * (A * (p.1 + p.2)) := by ring
    rw [hgoal]
    by_cases hxr : 2 * (A * A) * p.1 ≤ n
    · have hyr : 2 * (A * A) * p.2 ≤ n := by
        rcases h6.mp (Or.inl hxr) with h | h
        · exact h
        · omega
      have hzr := h7.mp (Or.inl hyr)
      rcases hzr with h | h
      · exact h
      · exfalso
        rw [hz] at h
        nlinarith
    · exfalso
      have hyb : ¬ (2 * (A * A) * p.2 ≤ n ∨ n < A * p.2) := by
        intro h
        rcases h6.mpr h with h' | h'
        · exact hxr h'
        · omega
      have hzb : ¬ (2 * (A * A) * (A * (p.1 + p.2)) ≤ n ∨ n < A * (A * (p.1 + p.2))) := by
        intro h; exact hyb (h7.mpr h)
      have hy2 : n < 2 * (A * A) * p.2 := by
        by_contra hc; exact hyb (Or.inl (not_lt.mp hc))
      have hx2 : n < 2 * (A * A) * p.1 := not_le.mp hxr
      apply hzb
      right
      rw [hz]
      nlinarith
  have hcard := Finset.card_le_card hsub
  have hK : ((solP (2 * A ^ 3) n).card : ℝ)
      = ∑ x ∈ Icc 1 (n / (2 * A ^ 3)), ((n / (2 * A ^ 3) - x : ℕ) : ℝ) := by
    have h := sum_solP (a := 2 * A ^ 3) (by positivity) n (fun _ _ => (1:ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
  set K := n / (2 * A ^ 3) with hKdef
  have hKr : (K:ℝ) ≤ (n:ℝ) / (2 * (A:ℝ) ^ 3) := by
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := 2 * A ^ 3)
    push_cast at this; exact this
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hcount : ((monoPairs A n (colHalf A n) : ℕ) : ℝ) ≤ (K:ℝ) * (K - 1) / 2 := by
    rw [← tri_count, ← hK]
    exact_mod_cast hcard
  have hA0 : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hsq : (K:ℝ) ^ 2 ≤ ((n:ℝ) / (2 * (A:ℝ) ^ 3)) ^ 2 := by
    exact pow_le_pow_left₀ hK0 hKr 2
  have e : ((n:ℝ) / (2 * (A:ℝ) ^ 3)) ^ 2 / 2 = (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) := by
    field_simp; ring
  nlinarith

/-! ## The minimum and the limit -/

/-- `M_a(n)`: the minimum over all 2-colourings -/
def Mmin (A n : ℕ) : ℕ := sInf {k | ∃ col : ℕ → Bool, monoTriples A n col = k}

/-- **two-sided bound for `M_a(n)`** -/
theorem Mmin_bounds {A : ℕ} (hA : 65536 ≤ A) (n : ℕ) :
    (1 - 800 / (A:ℝ)) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n ≤ Mmin A n
      ∧ (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) := by
  have hne : {k | ∃ col : ℕ → Bool, monoTriples A n col = k}.Nonempty := ⟨_, colHalf A n, rfl⟩
  obtain ⟨col, hcol⟩ := Nat.sInf_mem hne
  constructor
  · unfold Mmin; rw [← hcol]; exact disc_lower hA n col
  · have h := Nat.sInf_le (show monoTriples A n (colHalf A n)
        ∈ {k | ∃ col : ℕ → Bool, monoTriples A n col = k} from ⟨_, rfl⟩)
    have h' : (Mmin A n : ℝ) ≤ monoTriples A n (colHalf A n) := by unfold Mmin; exact_mod_cast h
    exact h'.trans (disc_upper (by omega) n)

/-- **the discrete asymptotic theorem, explicit form**:
    for `a ≥ 65536` and `n ≥ 1`,  `1 − 800/a − 32a⁶/n ≤ 8a⁶ M_a(n)/n² ≤ 1`. -/
theorem Mmin_ratio {A n : ℕ} (hA : 65536 ≤ A) (hn : 1 ≤ n) :
    1 - 800 / (A:ℝ) - 32 * (A:ℝ) ^ 6 / n ≤ 8 * (A:ℝ) ^ 6 * Mmin A n / (n:ℝ) ^ 2
      ∧ 8 * (A:ℝ) ^ 6 * Mmin A n / (n:ℝ) ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := Mmin_bounds hA n
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hA0 : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have e : (1 - 800 / (A:ℝ) - 32 * (A:ℝ) ^ 6 / n) * (n:ℝ) ^ 2
        = 8 * (A:ℝ) ^ 6 * ((1 - 800 / (A:ℝ)) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n) := by
      field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · rw [div_le_one (by positivity)]
    have e : 8 * (A:ℝ) ^ 6 * ((n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6)) = (n:ℝ) ^ 2 := by field_simp
    have := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 8 * (A:ℝ) ^ 6 by positivity)
    linarith

/-- **the asymptotic theorem**: `lim_{a→∞} lim_{n→∞} 8a⁶ M_a(n)/n² = 1`, in ε-form. -/
theorem Mmin_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      |8 * (A:ℝ) ^ 6 * Mmin A n / (n:ℝ) ^ 2 - 1| ≤ ε := by
  refine ⟨max 65536 ⌈1600 / ε⌉₊, fun A hA => ?_⟩
  have hA1 : 65536 ≤ A := le_trans (le_max_left _ _) hA
  have hA2 : 1600 / ε ≤ A := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hA)
  have hA0 : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  refine ⟨⌈64 * (A:ℝ) ^ 6 / ε⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hn2 : 64 * (A:ℝ) ^ 6 / ε ≤ n := by
    have : (⌈64 * (A:ℝ) ^ 6 / ε⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈64 * (A:ℝ) ^ 6 / ε⌉₊ ≤ n)
    exact le_trans (Nat.le_ceil _) this
  obtain ⟨h1, h2⟩ := Mmin_ratio hA1 hn1
  have e1 : 800 / (A:ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hA0]
    rw [div_le_iff₀ hε] at hA2
    linarith
  have e2 : 32 * (A:ℝ) ^ 6 / n ≤ ε / 2 := by
    rw [div_le_iff₀ hn0]
    rw [div_le_iff₀ hε] at hn2
    linarith
  rw [abs_le]
  constructor <;> linarith

end Asym
