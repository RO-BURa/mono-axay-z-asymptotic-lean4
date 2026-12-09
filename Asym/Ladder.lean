/-
  Asym.Ladder — **Lemma K** (PROOF_ASYMPTOTIC.md §7): follow the red-first threshold up the scales.
  Given closeness to thresholds at every scale X ∈ [1, a] (the conclusion of Lemma S), a
  red-first start at β₀ either leads to a red-first threshold c ≥ (1 − λ − 4ε)β₀ with
  L¹-error ≤ 5εc on [0, 2c] (ready for Lemma C), or q is almost red on [0, L], L ∈ [a/16, a/8]
  (ready for Lemma R).
-/
import Asym.Swap

open MeasureTheory Set

noncomputable section

namespace Asym

theorem ladder {q : ℝ → ℝ} (hq : Col q) {ε a lam β₀ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hl1 : 8 * ε ≤ lam) (hl2 : lam ≤ 1 / 32)
    (hβ1 : 1 / 4 ≤ β₀) (hβ2 : β₀ < a / 16) (hb0 : β₀ - Q q β₀ ≤ lam * β₀)
    (hS : ∀ X, 1 ≤ X → X ≤ a →
      ∃ c, RedFirst q (X / 2) c (ε * X) ∨ BlueFirst q (X / 2) c (ε * X)) :
    (∃ c, (1 - lam - 4 * ε) * β₀ ≤ c ∧ c < a / 16 ∧
        (c - Q q c) + (Q q (2 * c) - Q q c) ≤ 5 * ε * c)
    ∨ (∃ L, a / 16 ≤ L ∧ L ≤ a / 8 ∧ L - Q q L ≤ lam * L) := by
  set S : Set ℝ := {β | β₀ ≤ β ∧ β ≤ a / 8 ∧ β - Q q β ≤ lam * β} with hSdef
  have hSc : IsClosed S := by
    have e : S = {β : ℝ | β₀ ≤ β} ∩ ({β : ℝ | β ≤ a / 8} ∩ {β : ℝ | β - Q q β ≤ lam * β}) := by
      ext β; simp [hSdef]
    rw [e]
    exact (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id continuous_const).inter
        (isClosed_le (continuous_id.sub (continuous_Q hq)) (continuous_const.mul continuous_id)))
  have hne : S.Nonempty := ⟨β₀, le_rfl, by linarith, hb0⟩
  have hbdd : BddAbove S := ⟨a / 8, fun β hβ => hβ.2.1⟩
  have hmem : sSup S ∈ S := hSc.csSup_mem hne hbdd
  set βs := sSup S with hβs
  have hβs0 : 1 / 4 ≤ βs := le_trans hβ1 hmem.1
  rcases le_or_gt (a / 16) βs with hbig | hbig
  · exact Or.inr ⟨βs, hbig, hmem.2.1, hmem.2.2⟩
  obtain ⟨c, hc⟩ := hS (4 * βs) (by linarith) (by linarith)
  have e2 : 4 * βs / 2 = 2 * βs := by ring
  rw [e2] at hc
  have hlam4 : lam + 4 * ε < 1 / 5 := by linarith
  rcases hc with hRF | hBF
  · -- red-first at c
    obtain ⟨hc0, hc2, hcl⟩ := hRF
    have hbcq : 0 ≤ c - Q q c := by have := Q_le hq hc0; linarith
    have hcβ : c ≤ βs := by
      by_contra hgt
      have hgt' : βs < c := not_le.mp hgt
      have hcS : c ∈ S := by
        refine ⟨by linarith [hmem.1], by linarith, ?_⟩
        have : 0 ≤ Q q (2 * βs) - Q q c := by linarith [Q_mono hq hc2]
        have : 4 * ε * βs ≤ lam * c := by nlinarith
        linarith
      have := le_csSup hbdd hcS
      linarith
    have hlow : (1 - lam - 4 * ε) * βs ≤ c := by
      have hblβ := hmem.2.2
      have hmid : (βs - c) - (Q q βs - Q q c) ≤ βs - Q q βs := by linarith
      have hQ2 := Q_mono hq (show βs ≤ 2 * βs by linarith)
      nlinarith
    refine Or.inl ⟨c, ?_, by linarith, ?_⟩
    · have : (1 - lam - 4 * ε) * β₀ ≤ (1 - lam - 4 * ε) * βs :=
        mul_le_mul_of_nonneg_left hmem.1 (by linarith)
      linarith
    · have hQ2c := Q_mono hq (show 2 * c ≤ 2 * βs by linarith)
      have hlb : (lam + 4 * ε) * βs ≤ βs / 5 :=
        by nlinarith [mul_le_mul_of_nonneg_right hlam4.le (by linarith : (0:ℝ) ≤ βs)]
      have h45 : 4 * βs ≤ 5 * c := by linarith
      have := mul_le_mul_of_nonneg_left h45 hε.le
      linarith
  · -- blue-first at c: impossible
    exfalso
    obtain ⟨hc0, hc2, hcl⟩ := hBF
    have hsecond : 0 ≤ (2 * βs - c) - (Q q (2 * βs) - Q q c) := by
      have := Q_lip hq hc2; linarith
    have hQc : Q q c ≤ 4 * ε * βs := by linarith
    have hmin : min c βs ≤ (lam + 4 * ε) * βs := by
      have h1 := blue_mono hq (min_le_right c βs)
      have h2 := Q_mono hq (min_le_left c βs)
      have h3 := hmem.2.2
      nlinarith
    have hcsmall : c ≤ (lam + 4 * ε) * βs := by
      rcases le_total c βs with h | h
      · rwa [min_eq_left h] at hmin
      · rw [min_eq_right h] at hmin; nlinarith
    have h2S : 2 * βs ∈ S := by
      refine ⟨by linarith [hmem.1], by linarith, ?_⟩
      have : 2 * βs - Q q (2 * βs) = (c - Q q c) + ((2 * βs - c) - (Q q (2 * βs) - Q q c)) := by ring
      have hQc0 := Q_nonneg hq hc0
      nlinarith
    have := le_csSup hbdd h2S
    linarith

end Asym
