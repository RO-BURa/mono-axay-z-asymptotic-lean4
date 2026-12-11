/-
  Asym.Bal23 — **Theorem G4 for every real `a ≥ 64`** (was `a ≥ 128`, Bal20).

  Same proof as Bal20, with the localisation re-tuned again (SECOND_ORDER.md §8.9):
    * `b ≥ 13/2`         : Lemma R₂ with windows `(5, 6)`; on `[10, 12]` beyond `b` the pairs with both
                           members in `[0, b]` give `RR ≥ 1/2` (`RR_ge_half`);
    * `b < 9/(2a)`       : Lemma R₂ for the swapped colouring, windows `(15, 16)`, `θ = 1/32`;
    * `9/(2a) ≤ b ≤ 1/2 − 6/a` : Lemma H₃ (Bal22) with `e₁ = b/a + B₁`, `e₂ = (1 − b)/a + 2/a − B₁`,
                           `η = 1/a`, where `B₁` is the blue mass of `q` on `[0, b]`;
    * otherwise the balanced point `c ∈ [b − (b + 2)/a, b + (b + 2)/(a − 2)]`, so `c ≥ 9/25`.  The
      blue below a balanced point equals the red in `[c, 2c]`, which gives `β ≤ (c + 2)/a`.  For
      `c < 1/2`: Lemma F₃ (Bal22); if `1/2 − c ≤ c/12` then `c ≥ 6/13` and Bal20's argument applies;
      otherwise the crude form of Proposition G″ that keeps `(c/3)B(c/2) + c·g`.
-/
import Asym.Bal22

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 2000000 in
/-- the core of Theorem G4 for `a ≥ 64`, for a red-first threshold at scale `a` -/
theorem G_core7 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 64 ≤ a) {b : ℝ}
    (hb : RedFirst q (a / 2) b (2 / a)) (hJ : J a μ q ρ < 1 / (8 * a ^ 2)) :
    a / Dst a ≤ J a μ q ρ := by
  obtain ⟨hb0, hbY, hbl⟩ := hb
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have h8 : 0 < 8 * a ^ 2 := by positivity
  have hbQ : 0 ≤ b - Q q b := by linarith [Q_le hq hb0]
  have hQY : 0 ≤ Q q (a / 2) - Q q b := by linarith [Q_mono hq hbY]
  have h1b : b - Q q b ≤ 2 / a := by linarith
  have h2b : Q q (a / 2) - Q q b ≤ 2 / a := by linarith
  have h2a : 2 / a ≤ 1 / 32 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have h1a : 1 / a ≤ 1 / 64 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  -- a large lower bound on J is a contradiction
  have hcontra : ∀ x : ℝ, 1 / (8 * a ^ 2) ≤ x → x ≤ J a μ q ρ → False := by
    intro x hx hxJ; linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  -- `1/(8a²) ≤ k/a²` for `k ≥ 1/8`
  have hk8 : ∀ k : ℝ, 1 / 8 ≤ k → 1 / (8 * a ^ 2) ≤ k / a ^ 2 := by
    intro k hk
    rw [div_le_div_iff₀ h8 (by positivity)]
    nlinarith [sq_nonneg a]
  rcases le_or_gt (13 / 2) b with hbig | hb1
  · -- wide red: Lemma R₂ with α = 5, β = 6, θ = 1/16, s = 1/2
    exfalso
    have hR1 : ∀ ω ∈ Icc (5 / a) (6 / a), 1 / 16 * ω ≤ RR (rd a μ q) ω := by
      intro ω hω
      have hω0 : 0 ≤ ω := le_trans (by positivity) hω.1
      have h1 := RR_ge hr hω0
      have h2 := blue_rd_le ha1 hμ hq hω0
      have hω6 : ω ≤ b := by
        have : 6 / a ≤ 6 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
        linarith [hω.2]
      have h3 := blue_mono hq hω6
      have h4 : ω / a ≤ ω / 64 := div_le_div_of_nonneg_left hω0 (by norm_num) ha
      have h5 : 2 / a ≤ 2 / 5 * ω := by
        have e : 2 / a = 2 / 5 * (5 / a) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left hω.1 (by norm_num)
      linarith
    have hR2 : ∀ ω ∈ Icc (2 * 5) (2 * 6), (6 - 5) / a ^ 2 ≤ RR (rd a μ q) ω := by
      intro ω hω
      have hω0 : 0 ≤ ω := by linarith [hω.1]
      have h5 : (6 - 5) / a ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      rcases le_total ω b with hωb | hωb
      · have h1 := RR_ge hr hω0
        have h2 := blue_rd_le ha1 hμ hq hω0
        have h3 := blue_mono hq hωb
        have h4 : ω / a ≤ ω / 64 := div_le_div_of_nonneg_left hω0 (by norm_num) ha
        linarith [hω.1, hω.2]
      · -- the pairs with both members in [0, b]
        have h1 := RR_ge_half hr (Y := b) (ω := ω) hωb (by linarith [hω.2])
        have h2 := blue_rd_le ha1 hμ hq hb0
        have h3 := Q_le hr (show (0:ℝ) ≤ ω - b by linarith)
        have h4 : b / a ≤ 12 / 64 := by
          have : b / a ≤ b / 64 := div_le_div_of_nonneg_left hb0 (by norm_num) ha
          linarith [hω.2]
        linarith [hω.2]
    have hR := lemmaR2 hμ hq hρ ha1 (α := 5) (β := 6) (θ := 1 / 16) (s := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num) hR1 hR2
    have hmin : min ((1:ℝ) / 16 * 5 * (6 - 5 - 1 / 2)) ((1 / 2) ^ 2) = 5 / 32 := by
      rw [min_eq_left (by norm_num)]; norm_num
    rw [hmin] at hR
    exact hcontra _ (hk8 _ (by norm_num)) hR
  rcases lt_or_ge b (9 / (2 * a)) with hsmall | hb2
  · -- almost no red: Lemma R₂ for the swapped colouring, α = 15, β = 16, θ = 1/32
    exfalso
    have hq' := hq.swap; have hμ' := hμ.swap; have hρ' := hρ.swap
    rw [← J_swap ha0.ne' μ q ρ] at hJ hcontra
    have hr' : Col (rd a (fun y => 1 - μ y) (fun y => 1 - q y)) := Col.rd ha1 hμ' hq'
    -- the swapped colouring has blue mass `≤ b + 2/a < 13/(2a)` on `[0, a/2]`
    have hQx : ∀ x, 0 ≤ x → x ≤ a / 2 → x - Q (fun y => 1 - q y) x ≤ 13 / (2 * a) := by
      intro x hx0 hxY
      rw [Q_compl q hq]
      have := Q_mono hq hxY
      have := Q_le hq hb0
      have e : (9:ℝ) / (2 * a) + 2 / a = 13 / (2 * a) := by field_simp; ring
      linarith
    have hR1 : ∀ ω ∈ Icc (15 / a) (16 / a),
        1 / 32 * ω ≤ RR (rd a (fun y => 1 - μ y) (fun y => 1 - q y)) ω := by
      intro ω hω
      have hω0 : 0 ≤ ω := le_trans (by positivity) hω.1
      have h1 := RR_ge hr' hω0
      have h2 := blue_rd_le ha1 hμ' hq' hω0
      have hωY : ω ≤ a / 2 := by
        have : 16 / a ≤ 16 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
        linarith [hω.2]
      have h3 := hQx ω hω0 hωY
      have h4 : ω / a ≤ ω / 64 := div_le_div_of_nonneg_left hω0 (by norm_num) ha
      have h5 : 13 / (2 * a) ≤ 13 / 30 * ω := by
        have e : 13 / (2 * a) = 13 / 30 * (15 / a) := by field_simp; ring
        rw [e]; exact mul_le_mul_of_nonneg_left hω.1 (by norm_num)
      linarith
    have hR2 : ∀ ω ∈ Icc (2 * 15) (2 * 16),
        (16 - 15) / a ^ 2 ≤ RR (rd a (fun y => 1 - μ y) (fun y => 1 - q y)) ω := by
      intro ω hω
      have hω0 : 0 ≤ ω := by linarith [hω.1]
      have h1 := RR_ge hr' hω0
      have h2 := blue_rd_le ha1 hμ' hq' hω0
      have h3 := hQx ω hω0 (by linarith [hω.2])
      have h4 : ω / a ≤ ω / 64 := div_le_div_of_nonneg_left hω0 (by norm_num) ha
      have h5 : (16 - 15) / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have h6 : 13 / (2 * a) ≤ 13 / 128 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith [hω.1, hω.2]
    have hR := lemmaR2 hμ' hq' hρ' ha1 (α := 15) (β := 16) (θ := 1 / 32) (s := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num) hR1 hR2
    have hmin : min ((1:ℝ) / 32 * 15 * (16 - 15 - 1 / 2)) ((1 / 2) ^ 2) = 15 / 64 := by
      rw [min_eq_left (by norm_num)]; norm_num
    rw [hmin] at hR
    exact hcontra _ (hk8 _ (by norm_num)) hR
  rcases le_or_gt b (1 / 2 - 6 / a) with hII | hmain
  · -- intermediate threshold: Lemma H₃ with e₁ = b/a + B₁, e₂ = (1 − b)/a + 2/a − B₁, η = 1/a
    exfalso
    obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, b - Q q b = B₁ := ⟨_, rfl⟩
    have hB₁0 : 0 ≤ B₁ := by rw [← hB₁]; exact hbQ
    have hB₁2 : B₁ ≤ 2 / a := by rw [← hB₁]; exact h1b
    have hR₁ : Q q (a / 2) - Q q b ≤ 2 / a - B₁ := by rw [← hB₁]; linarith
    obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ, e₁ = b / a + B₁ := ⟨_, rfl⟩
    obtain ⟨e₂, he₂⟩ : ∃ e₂ : ℝ, e₂ = (1 - b) / a + (2 / a - B₁) := ⟨_, rfl⟩
    have h6 : 0 ≤ 6 / a := by positivity
    have hb12 : b ≤ 1 / 2 := by linarith
    have hbpos : 0 < b := lt_of_lt_of_le (by positivity) hb2
    have hbl' : b - Q (rd a μ q) b ≤ e₁ := by
      have := blue_rd_le ha1 hμ hq hb0
      rw [hB₁] at this; rw [he₁]; linarith
    have hrd : Q (rd a μ q) 1 - Q (rd a μ q) b ≤ e₂ := by
      have h1 := red_rd_le ha1 hμ hq (show b ≤ 1 by linarith)
      have h2 := Q_mono hq (show (1:ℝ) ≤ a / 2 by linarith)
      rw [he₂]; linarith
    have hba : b / a ≤ 1 / (2 * a) := by
      rw [div_le_div_iff₀ ha0 (by positivity)]
      have := mul_le_mul_of_nonneg_right hb12 ha0.le
      linarith
    have h1ba : (1 - b) / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
    have h1ba0 : 0 ≤ (1 - b) / a := div_nonneg (by linarith) ha0.le
    have he₂0 : 0 ≤ e₂ := by rw [he₂]; linarith
    have he₂3 : e₂ ≤ 3 / a := by
      have e3 : 1 / a + 2 / a = 3 / a := by ring
      rw [he₂]; linarith
    have hηb : 1 / a ≤ b - e₁ := by
      have h1 : b / a ≤ b / 64 := div_le_div_of_nonneg_left hb0 (by norm_num) ha
      have h2 : (63 / 64) * (9 / (2 * a)) ≤ (63 / 64) * b := mul_le_mul_of_nonneg_left hb2 (by norm_num)
      have e : (63 / 64) * (9 / (2 * a)) = 3 / a + (183 / 128) / a := by field_simp; ring
      have h3 : 0 ≤ (183 / 128) / a := by positivity
      have e3 : 1 / a + 2 / a = 3 / a := by ring
      rw [he₁]; linarith
    have hm1 : 0 < 1 / 2 - b - e₂ := by
      have : 3 / a < 6 / a := div_lt_div_of_pos_right (by norm_num) ha0
      linarith
    have hYlo : 7 / (2 * a) ≤ 1 - (2 * b + 2 * e₂ + 2 * (1 / a)) - b / a := by
      have e1 : 7 / (2 * a) + 6 / a + 2 / a + 1 / (2 * a) = 12 / a := by field_simp; ring
      have : 2 * b ≤ 1 - 12 / a := by
        have : 2 * (6 / a) = 12 / a := by ring
        linarith
      have e2 : 2 * (1 / a) = 2 / a := by ring
      have e3 : 2 * (3 / a) = 6 / a := by ring
      linarith
    have hY : 0 < 1 - (2 * b + 2 * e₂ + 2 * (1 / a)) - b / a := lt_of_lt_of_le (by positivity) hYlo
    have hH := lemmaH3 hμ hq hρ ha1 (b := b) (e₁ := e₁) (e₂ := e₂) (η := 1 / a) hbpos
      (by positivity) he₂0 hbl' hrd hηb hm1 hY
    have hx1 : 1 / (8 * a ^ 2)
        ≤ (min b (1 / 2 - b - e₂)) ^ 2 - 2 * (min b (1 / 2 - b - e₂)) * e₁ := by
      have e2 : (min b (1 / 2 - b - e₂)) ^ 2 - 2 * (min b (1 / 2 - b - e₂)) * e₁
          = (min b (1 / 2 - b - e₂)) * ((min b (1 / 2 - b - e₂)) - 2 * e₁) := by ring
      rw [e2]
      rcases min_cases b (1 / 2 - b - e₂) with ⟨hm, _⟩ | ⟨hm, _⟩
      · -- m = b
        rw [hm]
        have hb64 : b / a ≤ b / 64 := div_le_div_of_nonneg_left hb0 (by norm_num) ha
        have hlo : 23 / (64 * a) ≤ b - 2 * e₁ := by
          have h2 : (31 / 32) * (9 / (2 * a)) ≤ (31 / 32) * b := mul_le_mul_of_nonneg_left hb2 (by norm_num)
          have e : (31 / 32) * (9 / (2 * a)) = 23 / (64 * a) + 4 / a := by field_simp; ring
          have e4 : 2 * (2 / a) = 4 / a := by ring
          rw [he₁]; linarith
        have h1 := mul_le_mul hb2 hlo (by positivity) hb0
        have e : 9 / (2 * a) * (23 / (64 * a)) = (207 / 128) / a ^ 2 := by field_simp; ring
        have := hk8 (207 / 128) (by norm_num)
        linarith
      · -- m = 1/2 − b − e₂
        rw [hm]
        have hx6 : 6 / a ≤ 1 / 2 - b := by linarith
        have hx0 : 0 ≤ 1 / 2 - b := le_trans h6 hx6
        have hxa : (1 / 2 - b) / a ≤ (1 / 2 - b) / 64 := div_le_div_of_nonneg_left hx0 (by norm_num) ha
        have e1b : (1 - b) / a = (1 / 2 - b) / a + 1 / (2 * a) := by field_simp; ring
        have hlo1 : 17 / (5 * a) ≤ 1 / 2 - b - e₂ := by
          have h2 : (63 / 64) * (6 / a) ≤ (63 / 64) * (1 / 2 - b) :=
            mul_le_mul_of_nonneg_left hx6 (by norm_num)
          have e : (63 / 64) * (6 / a) = 17 / (5 * a) + 5 / (2 * a) + (1 / 160) / a := by
            field_simp; ring
          have : 0 ≤ (1 / 160) / a := by positivity
          have e5 : 1 / (2 * a) + 2 / a = 5 / (2 * a) := by field_simp; ring
          rw [he₂]; linarith
        have hlo2 : 1 / (2 * a) ≤ 1 / 2 - b - e₂ - 2 * e₁ := by
          have e2 : 1 / (2 * a) + 7 / (2 * a) + 2 / a = 6 / a := by field_simp; ring
          have e3 : (1 - b) / a + 2 * (b / a) = 1 / a + b / a := by ring
          have e4 : 1 / a + 1 / (2 * a) + 2 / a = 7 / (2 * a) := by field_simp; ring
          rw [he₂, he₁]; linarith
        have h1 := mul_le_mul hlo1 hlo2 (by positivity) (by linarith)
        have e : 17 / (5 * a) * (1 / (2 * a)) = (17 / 10) / a ^ 2 := by field_simp; ring
        have := hk8 (17 / 10) (by norm_num)
        linarith
    have hx2 : 1 / (8 * a ^ 2) ≤ 2 * (1 / a) * (1 - (2 * b + 2 * e₂ + 2 * (1 / a)) - b / a) := by
      have : 2 * (1 / a) * (7 / (2 * a)) ≤ 2 * (1 / a) * (1 - (2 * b + 2 * e₂ + 2 * (1 / a)) - b / a) :=
        mul_le_mul_of_nonneg_left hYlo (by positivity)
      have e2 : 2 * (1 / a) * (7 / (2 * a)) = 7 / a ^ 2 := by field_simp
      have := hk8 7 (by norm_num)
      linarith
    exact hcontra _ (le_min hx1 hx2) hH
  -- the main case: 1/2 − 6/a < b < 13/2
  set κ := (b + 2) / (a - 2) with hκ
  set κ' := (b + 2) / a with hκ'
  have ha2 : 0 < a - 2 := by linarith
  have hκ0 : 0 ≤ κ := by positivity
  have hκ'0 : 0 ≤ κ' := by positivity
  have hκa : κ * (a - 2) = b + 2 := by rw [hκ]; field_simp
  have hκ'a : κ' * a = b + 2 := by rw [hκ']; field_simp
  have h6 : 6 / a ≤ 6 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have hb49 : 2 / 5 ≤ b := by linarith
  have hκκ' : κ' ≤ κ := by
    rw [hκ, hκ']; exact div_le_div_of_nonneg_left (by linarith) ha2 (by linarith)
  have hκb : 2 * κ ≤ b := by
    have : (b + 2) / (a - 2) ≤ b / 2 := by
      rw [div_le_div_iff₀ ha2 (by norm_num)]
      have hba' : b * 64 ≤ b * a := mul_le_mul_of_nonneg_left ha hb0
      have e : b * (a - 2) = b * a - 2 * b := by ring
      linarith
    linarith
  have hκ1 : κ ≤ 1 / 7 := by
    rw [hκ, div_le_iff₀ ha2]; linarith
  -- φ(t) = Q(2t) − t at b ± κ
  have hφc : Continuous (fun t => Q (rd a μ q) (2 * t) - t) :=
    ((continuous_Q hr).comp (continuous_const.mul continuous_id)).sub continuous_id
  have hφlo : 0 ≤ Q (rd a μ q) (2 * (b - κ')) - (b - κ') := by
    have h1 := Q_mono hr (show b ≤ 2 * (b - κ') by linarith)
    have h2 := blue_rd_le ha1 hμ hq hb0
    have h3 : b / a + 2 / a = κ' := by rw [hκ']; ring
    linarith
  have hφhi : Q (rd a μ q) (2 * (b + κ)) - (b + κ) ≤ 0 := by
    have h1 := red_rd_le ha1 hμ hq (show b ≤ 2 * (b + κ) by linarith)
    have h2 : Q q (2 * (b + κ)) - Q q b ≤ 2 / a := by
      have := Q_mono hq (show 2 * (b + κ) ≤ a / 2 by linarith)
      linarith
    have h3 := Q_le hr hb0
    have h4 : (2 * (b + κ) - b) / a + 2 / a ≤ κ := by
      have e : (2 * (b + κ) - b) / a + 2 / a = (b + 2 + 2 * κ) / a := by ring
      rw [e, div_le_iff₀ ha0]
      have e2 : κ * (a - 2) = κ * a - 2 * κ := by ring
      linarith
    linarith
  obtain ⟨c, hcI, hφ0⟩ := intermediate_value_Icc' (f := fun t => Q (rd a μ q) (2 * t) - t)
    (show b - κ' ≤ b + κ by linarith) hφc.continuousOn ⟨hφhi, hφlo⟩
  have hbal : Q (rd a μ q) (2 * c) = c := by simp only at hφ0; linarith
  have hc1 : b - κ' ≤ c := hcI.1
  have hc2 : c ≤ b + κ := hcI.2
  have hc0 : 0 < c := by linarith
  -- c ≥ 9/25:  (b − κ')a = b(a − 1) − 2 > a/2 − 17/2 ≥ (9/25)a
  have hc925 : 9 / 25 ≤ c := by
    have h1 : (1 / 2 - 6 / a) * (a - 1) ≤ b * (a - 1) :=
      mul_le_mul_of_nonneg_right hmain.le (by linarith)
    have h2 : (1 / 2 - 6 / a) * (a - 1) = a / 2 - 13 / 2 + 6 / a := by field_simp; ring
    have h3 : 0 ≤ 6 / a := by positivity
    have h4 : (b - κ') * a = b * (a - 1) - 2 := by rw [sub_mul, hκ'a]; ring
    have h5 : (9 / 25) * a ≤ (b - κ') * a := by rw [h4]; linarith
    have h6 : 9 / 25 ≤ b - κ' := le_of_mul_le_mul_right h5 ha0
    linarith
  -- the conditions of Proposition G′; β ≤ (c + 2)/a because the blue below a balanced point
  -- equals the red in [c, 2c]
  have h2cb : b ≤ 2 * c := by linarith
  have h2cY : 2 * c ≤ a / 2 := by linarith
  have hβ' : c - Q (rd a μ q) c ≤ (c + 2) / a := by
    rcases le_total c b with h | h
    · have h1 := blue_rd_le ha1 hμ hq hc0.le
      have h2 := blue_mono hq h
      have e : c / a + 2 / a = (c + 2) / a := by ring
      linarith
    · have h1 := red_rd_le ha1 hμ hq (show c ≤ 2 * c by linarith)
      have h2 := Q_mono hq h2cY
      have h3 := Q_mono hq h
      have e : (2 * c - c) / a + 2 / a = (c + 2) / a := by ring
      rw [hbal] at h1
      linarith
  have hβ : c - Q (rd a μ q) c ≤ c / 8 := by
    have : (c + 2) / a ≤ c / 8 := by
      rw [div_le_div_iff₀ ha0 (by norm_num)]; nlinarith
    linarith
  have hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8 := by
    have hk1 : 1 - 1 / a ≤ 1 := by have : 0 ≤ 1 / a := by positivity
                                   linarith
    have h1 : ∫ s in (2 * c)..(a / 2), q s = Q q (a / 2) - Q q (2 * c) := (Q_sub hq _ _).symm
    have h2 := Q_mono hq h2cb
    have h3 : 0 ≤ Q q (a / 2) - Q q (2 * c) := by
      have := Q_mono hq (show 2 * c ≤ a / 2 by linarith)
      linarith
    rw [h1]
    have : (1 - 1 / a) * (Q q (a / 2) - Q q (2 * c)) ≤ 1 * (Q q (a / 2) - Q q (2 * c)) :=
      mul_le_mul_of_nonneg_right hk1 h3
    linarith
  have hQY' : Q (rd a μ q) (a / 2) - c ≤ 1 / 2 + 2 / a := by
    have h1 := red_rd_le ha1 hμ hq (show 2 * c ≤ a / 2 by linarith)
    rw [hbal] at h1
    have h2 := Q_mono hq h2cb
    have h3 : (a / 2 - 2 * c) / a ≤ 1 / 2 := by
      rw [div_le_iff₀ ha0]; linarith
    linarith
  have hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2 := by linarith
  have hca : c ≤ a := by linarith
  rcases le_or_gt (1 / 2) c with hge | hlt
  · -- c ≥ 1/2
    rcases le_or_gt (c - Q (rd a μ q) c) (c / (5 * a)) with hA | hB
    · -- case A
      exact le_trans (caseA_ge_arith ha1 hge) (prop_G5_ge hμ hq hρ (by linarith) hge hbal hY hA hg)
    · -- case B
      have hG := prop_GB_ge hμ hq hρ (by linarith) hge hca hbal hY hβ hg
      have := caseB_ge_arith (by linarith) hge hB
      have hJ8 : a / Dst a ≤ 1 / (8 * a ^ 2) := Dst_le ha1
      linarith
  · -- c < 1/2: the half-red deficit
    have hJ8 : a / Dst a ≤ 1 / (8 * a ^ 2) := Dst_le ha1
    have hG1 : Q (rd a μ q) (a / 2) ≤ c + 1 := by linarith
    have hE : E a (rd a μ q) ≤ 1 / 8 := by
      have := E_le_J hμ hq hρ ha1 (ρ := ρ)
      have : 1 / (8 * a ^ 2) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ h8 (by norm_num)]; nlinarith
      linarith
    have hfar := far_red_small3 hr ha hc925 hlt.le hβ' hG1 hE
    have hext := hext_of_far3 hr ha hc925 hlt.le hG1 hfar
    rcases le_or_gt (1 / 2 - c) (c / 12) with hδ | hδbig
    · have hc25 : 2 / 5 ≤ c := by linarith
      rcases le_or_gt (c - Q (rd a μ q) c) (c / (5 * a)) with hA | hB
      · rcases le_or_gt (1 / 2 - c) (c / (4 * a)) with hδA | hδC
        · -- case A: the sharp bound
          exact le_trans (final_arith5 ha1 c)
            (prop_G5_lt hμ hq hρ (by linarith) hc25 hlt hδA hbal hY hA hg hext)
        · -- case C: Proposition G″ suffices
          have hG := prop_G3_lt hμ hq hρ (by linarith) hc25 hlt hδ hbal hY hβ hg hext
          have := caseC_arith3 ha hc25 hlt hδC
          linarith
      · -- case B
        have hG := prop_GB_lt hμ hq hρ (by linarith) hc25 hlt hδ hbal hY hβ hg hext
        have := caseB_lt_arith3 ha hc25 hlt hB
        linarith
    · -- a large deficit `1/2 − c > c/12`: the crude bound with the absorption terms
      have hG := prop_G3_crude2 hμ hq hρ (by linarith) (by linarith) hlt hbal hY hβ hg hext
      have hk0 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
      have hk1 : 1 - 1 / a ≤ 1 := by have : 0 ≤ 1 / a := by positivity
                                     linarith
      have hδ0 : 0 ≤ 1 / 2 - c := by linarith
      -- the loss coefficient is at most the error `2/a` of Lemma S
      have hgB : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s)
          + (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / 2 - c), (1 - q s) ≤ 2 / a := by
        have e1 : ∫ s in (2 * c)..(a / 2), q s = Q q (a / 2) - Q q (2 * c) := (Q_sub hq _ _).symm
        have e2 : ∫ s in (0:ℝ)..(1 / 2 - c), (1 - q s) = (1 / 2 - c) - Q q (1 / 2 - c) := by
          rw [← Q_compl q hq]; rfl
        have h1 := Q_mono hq h2cb
        have h2 : 0 ≤ Q q (a / 2) - Q q (2 * c) := by
          have := Q_mono hq h2cY
          linarith
        have h3 := blue_mono hq (show 1 / 2 - c ≤ b by linarith)
        have h4 : 0 ≤ (1 / 2 - c) - Q q (1 / 2 - c) := by
          have := Q_le hq hδ0
          linarith
        rw [e1, e2]
        have k1 : (1 - 1 / a) * (Q q (a / 2) - Q q (2 * c)) ≤ 1 * (Q q (a / 2) - Q q (2 * c)) :=
          mul_le_mul_of_nonneg_right hk1 h2
        have k2 : (1 - 1 / a) * ((1 / 2 - c) - Q q (1 / 2 - c))
            ≤ 1 * ((1 / 2 - c) - Q q (1 / 2 - c)) := mul_le_mul_of_nonneg_right hk1 h4
        linarith
      have hg0 : 0 ≤ (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) :=
        mul_nonneg hk0 (intervalIntegral.integral_nonneg h2cY (fun s _ => hq.nonneg s))
      have hBd0 : 0 ≤ (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / 2 - c), (1 - q s) :=
        mul_nonneg hk0 (intervalIntegral.integral_nonneg hδ0 (fun s _ => by linarith [hq.le_one s]))
      have hBdc : (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / 2 - c), (1 - q s)
          ≤ (1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s) :=
        mul_le_mul_of_nonneg_left
          (int_sub_le (μ := fun s => 1 - q s) hq.compl le_rfl hδ0 (by linarith)) hk0
      have := crude_arith2 ha hc925 hδbig hg0 hBd0 hBdc hgB
      linarith

/-- **Theorem G4** (exact value) **for `a ≥ 64`**: for every real `a ≥ 64` and every colouring,
  `J ≥ a/(8a³ + 4a² − 2a + 1)` -/
theorem J_exact_64 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 64 ≤ a) :
    a / Dst a ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  by_contra hlt
  have hlt' := not_le.mp hlt
  have hJ : J a μ q ρ < 1 / (8 * a ^ 2) := lt_of_lt_of_le hlt' (Dst_le ha1)
  -- Lemma S at the scale X = a
  have hE := E_le_two_J hμ hq hρ (by linarith) (X := a) ha0.le le_rfl
  have hE' : E a q ≤ (2 / a ^ 2) ^ 2 / 16 * a ^ 2 := by
    have e : (2 / a ^ 2) ^ 2 / 16 * a ^ 2 = 2 * (1 / (8 * a ^ 2)) := by field_simp; ring
    rw [e]; linarith
  obtain ⟨b, hb⟩ := lemmaS_explicit (ε := 2 / a ^ 2) (X := a) (by positivity) ha0 hq hE'
  have herr : 2 / a ^ 2 * a = 2 / a := by field_simp
  rw [herr] at hb
  rcases hb with hb | hb
  · exact hlt (G_core7 hμ hq hρ ha hb hJ)
  · have hb' := BlueFirst.swap hq hb
    have hJ' : J a (fun y => 1 - μ y) (fun y => 1 - q y) (fun y => 1 - ρ y) < 1 / (8 * a ^ 2) := by
      rw [J_swap ha0.ne']; exact hJ
    have := G_core7 hμ.swap hq.swap hρ.swap ha hb' hJ'
    rw [J_swap ha0.ne'] at this
    exact hlt this

end Asym
