/-
  Asym.Gap.OneUpper — the upper bound for `a = 1`: `M₁(n) ≤ n²/11 + 7n`.
  The colouring `colOne t` of `[1, 11t]` is red on `[1, 4t] ∪ (10t, 11t]` and blue on
  `(4t, 10t]`.  A monochromatic `(x, y, x + y)` is red–red–red with `x + y ≤ 4t`, or has one
  summand `≤ t` and the other in `(10t, 11t]`, or is blue with `x, y > 4t`, `x + y ≤ 10t`; so
  there are at most `T(4t) + 2T(t) + T(2t) ≤ 11t²` of them, `T(M) = M(M − 1)/2`.
  Written with AI Assistant (2026-12-12).
-/
import Asym.DiscStar

open Finset

noncomputable section

namespace Asym

/-- red on `[1, 4t] ∪ (10t, ∞)` -/
def colOne (t : ℕ) (x : ℕ) : Bool := decide (x ≤ 4 * t ∨ 10 * t < x)

lemma card_solP_one (M : ℕ) : ((solP 1 M).card : ℝ) = (M:ℝ) * (M - 1) / 2 := by
  have h := sum_solP (a := 1) one_pos M (fun _ _ => (1:ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.div_one] at h
  rw [h, ← tri_count]
  apply Finset.sum_congr rfl
  intro x _
  congr 1

lemma mono_colOne (t : ℕ) : (monoTriples 1 (11 * t) (colOne t) : ℝ) ≤ 11 * (t:ℝ) ^ 2 := by
  rw [monoTriples_eq le_rfl]
  unfold monoPairs
  set S1 := solP 1 (4 * t)
  set S2 := (solP 1 t).image (fun q => (q.1, q.2 + 10 * t))
  set S3 := (solP 1 t).image (fun q => (q.1 + 10 * t, q.2))
  set S4 := (solP 1 (2 * t)).image (fun q => (q.1 + 4 * t, q.2 + 4 * t))
  have hsub : (solP 1 (11 * t)).filter (fun p => colOne t p.1 = colOne t p.2
      ∧ colOne t p.2 = colOne t (1 * (p.1 + p.2))) ⊆ ((S1 ∪ S2) ∪ S3) ∪ S4 := by
    rintro ⟨x, y⟩ hp
    simp only [solP, mem_filter, mem_product, mem_Icc, colOne, decide_eq_decide, one_mul] at hp
    obtain ⟨⟨⟨⟨hx1, hx2⟩, hy1, hy2⟩, hs⟩, h1, h2⟩ := hp
    have key : (x + y ≤ 4 * t) ∨ (x ≤ t ∧ 10 * t < y) ∨ (10 * t < x ∧ y ≤ t)
        ∨ (4 * t < x ∧ 4 * t < y ∧ x + y ≤ 10 * t) := by
      by_cases hxr : x ≤ 4 * t ∨ 10 * t < x
      · have hyr := h1.mp hxr
        have hzr := h2.mp hyr
        omega
      · have hyr : ¬ (y ≤ 4 * t ∨ 10 * t < y) := fun h => hxr (h1.mpr h)
        have hzr : ¬ (x + y ≤ 4 * t ∨ 10 * t < x + y) := fun h => hyr (h2.mpr h)
        omega
    rcases key with k | k | k | k
    · refine mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
      simp only [S1, solP, mem_filter, mem_product, mem_Icc, one_mul]; omega
    · refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
      refine mem_image.mpr ⟨(x, y - 10 * t), ?_, Prod.ext rfl ?_⟩
      · simp only [solP, mem_filter, mem_product, mem_Icc, one_mul]; omega
      · show y - 10 * t + 10 * t = y; omega
    · refine mem_union_left _ (mem_union_right _ ?_)
      refine mem_image.mpr ⟨(x - 10 * t, y), ?_, Prod.ext ?_ rfl⟩
      · simp only [solP, mem_filter, mem_product, mem_Icc, one_mul]; omega
      · show x - 10 * t + 10 * t = x; omega
    · refine mem_union_right _ ?_
      refine mem_image.mpr ⟨(x - 4 * t, y - 4 * t), ?_, Prod.ext ?_ ?_⟩
      · simp only [solP, mem_filter, mem_product, mem_Icc, one_mul]; omega
      · show x - 4 * t + 4 * t = x; omega
      · show y - 4 * t + 4 * t = y; omega
  have hc := card_le_card hsub
  have hu : (((S1 ∪ S2) ∪ S3) ∪ S4).card ≤ S1.card + S2.card + S3.card + S4.card := by
    have a1 := card_union_le (S1 ∪ S2 ∪ S3) S4
    have a2 := card_union_le (S1 ∪ S2) S3
    have a3 := card_union_le S1 S2
    omega
  have h2 : S2.card ≤ (solP 1 t).card := card_image_le
  have h3 : S3.card ≤ (solP 1 t).card := card_image_le
  have h4 : S4.card ≤ (solP 1 (2 * t)).card := card_image_le
  have hR : (((solP 1 (11 * t)).filter (fun p => colOne t p.1 = colOne t p.2
      ∧ colOne t p.2 = colOne t (1 * (p.1 + p.2)))).card : ℝ)
      ≤ (S1.card : ℝ) + (solP 1 t).card + (solP 1 t).card + (solP 1 (2 * t)).card := by
    exact_mod_cast (hc.trans hu).trans (by omega)
  have c1 : (S1.card : ℝ) = ((4 * t : ℕ) : ℝ) * ((4 * t : ℕ) - 1) / 2 := card_solP_one _
  rw [c1, card_solP_one, card_solP_one] at hR
  push_cast at hR
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

/-- **the discrete upper bound for `a = 1`**: `M₁(n) ≤ n²/11 + 7n` -/
theorem Mmin_upper_one (n : ℕ) : (Mmin 1 n : ℝ) ≤ (n:ℝ) ^ 2 / 11 + 7 * n := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hsmall : n ≤ 18
  · have h1 : (Mmin 1 n : ℝ) ≤ monoTriples 1 n (colOne 0) := by
      exact_mod_cast Mmin_le_mono (colOne 0)
    have h2 : monoTriples 1 n (colOne 0) ≤ (solP 1 n).card := by
      rw [monoTriples_eq le_rfl]; exact card_le_card (filter_subset _ _)
    have h3 : (monoTriples 1 n (colOne 0) : ℝ) ≤ (n:ℝ) * (n - 1) / 2 := by
      rw [← card_solP_one]; exact_mod_cast h2
    have h18 : (n:ℝ) ≤ 18 := by exact_mod_cast hsmall
    nlinarith
  · set t := n / 11 + 1 with htdef
    have hnN : n ≤ 11 * t := by omega
    have hNn : 11 * t ≤ n + 11 := by omega
    have h1 : (Mmin 1 n : ℝ) ≤ monoTriples 1 n (colOne t) := by
      exact_mod_cast Mmin_le_mono (colOne t)
    have h2 : monoTriples 1 n (colOne t) ≤ monoTriples 1 (11 * t) (colOne t) :=
      monoTriples_mono 1 hnN (colOne t)
    have h3 := mono_colOne t
    have hNr : 11 * (t:ℝ) ≤ n + 11 := by exact_mod_cast hNn
    have ht : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have h19 : (19:ℝ) ≤ n := by exact_mod_cast (show 19 ≤ n by omega)
    have hsq : (11 * (t:ℝ)) ^ 2 ≤ ((n:ℝ) + 11) ^ 2 := pow_le_pow_left₀ (by positivity) hNr 2
    have h2r : (monoTriples 1 n (colOne t) : ℝ) ≤ monoTriples 1 (11 * t) (colOne t) := by
      exact_mod_cast h2
    nlinarith

end Asym
