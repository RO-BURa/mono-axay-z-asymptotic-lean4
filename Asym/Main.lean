/-
  Asym.Main — the case analysis of the asymptotic theorem (PROOF_ASYMPTOTIC.md §8):

    (stability with constant η) → ∀ a ≥ max(16384, 128/τ) with 1/(4a²) ≤ η,
                                    ∀ colourings, J ≥ (1 − τ)/(8a²).

  Lemma S itself is proved in `Asym.LemmaS1`–`LemmaS3` (η = ε²/16), and the matching upper
  bound and the limit lim 8a² J_min(a) = 1 are in `Asym.Upper`.
-/
import Asym.Ladder

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ : ℝ → ℝ} {a : ℝ}

/-- red mass of `r` on `[u,v]` is at most `(v−u)/a` plus red mass of `q` -/
lemma red_rd_le (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) {u v : ℝ} (huv : u ≤ v) :
    Q (rd a μ q) v - Q (rd a μ q) u ≤ (v - u) / a + (Q q v - Q q u) := by
  have ha0 : 0 < a := by linarith
  have hr := Col.rd ha hμ hq
  rw [Q_sub hr, Q_sub hq]
  have h : ∫ ξ in u..v, rd a μ q ξ ≤ ∫ ξ in u..v, (1 / a + q ξ) :=
    intervalIntegral.integral_mono_on huv (ii_col hr u v)
      (intervalIntegrable_const.add (ii_col hq u v)) (fun ξ _ => by
        unfold rd
        have h1 : μ ξ / a ≤ 1 / a := by gcongr; exact hμ.le_one ξ
        have h2 : (1 - 1 / a) * q ξ ≤ q ξ := by
          have : 0 ≤ q ξ / a := div_nonneg (hq.nonneg ξ) ha0.le
          have e : (1 - 1 / a) * q ξ = q ξ - q ξ / a := by ring
          linarith
        linarith)
  rw [intervalIntegral.integral_add intervalIntegrable_const (ii_col hq u v),
    intervalIntegral.integral_const, smul_eq_mul] at h
  have e : (v - u) * (1 / a) = (v - u) / a := by ring
  linarith

/-- the arithmetic of the main case -/
lemma caseI_arith {τ ε c : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) (hε0 : 0 < ε)
    (hετ : ε ≤ τ / 400) (ha : 128 / τ ≤ a) (ha2 : 16384 ≤ a)
    (hc : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ c) :
    (1 - τ) / (8 * a ^ 2) ≤ (c - 5 * (5 * ε * c + c / a)) ^ 2 / (a * (2 * a + 1)) := by
  have ha0 : 0 < a := by linarith
  have haτ : 128 ≤ a * τ := by rw [div_le_iff₀ hτ0] at ha; linarith
  have h5a : 5 / a ≤ 5 * τ / 128 := by
    rw [div_le_div_iff₀ ha0 (by norm_num)]; nlinarith
  set k := 1 - 25 * ε - 5 / a with hk
  have hk1 : 1 - τ / 8 ≤ k := by rw [hk]; linarith
  have hp1 : 1 - τ / 30 ≤ 1 - 12 * ε := by linarith
  have e : c - 5 * (5 * ε * c + c / a) = c * k := by rw [hk]; ring
  rw [e]
  have hck : (1 - τ / 30) * (1 - τ / 4) * (1 - τ / 8) ≤ 2 * (c * k) := by
    have h1 : (1 - τ / 30) * (1 / 2 - τ / 8) ≤ c := by
      have := mul_le_mul_of_nonneg_right hp1 (by linarith : (0:ℝ) ≤ 1 / 2 - τ / 8); linarith
    have hcp : 0 ≤ c := le_trans (mul_nonneg (by linarith) (by linarith)) hc
    have h2 : (1 - τ / 30) * (1 / 2 - τ / 8) * (1 - τ / 8) ≤ c * k :=
      mul_le_mul h1 hk1 (by linarith) hcp
    have e2 : (1 - τ / 30) * (1 - τ / 4) * (1 - τ / 8)
        = 2 * ((1 - τ / 30) * (1 / 2 - τ / 8) * (1 - τ / 8)) := by ring
    rw [e2]; linarith
  have hP : 1 - 41 / 100 * τ ≤ (1 - τ / 30) * (1 - τ / 4) * (1 - τ / 8) := by
    have q1 : 1 - τ / 4 - τ / 30 ≤ (1 - τ / 30) * (1 - τ / 4) := by nlinarith [sq_nonneg τ]
    have q2 : (1 - τ / 4 - τ / 30) * (1 - τ / 8) ≤ (1 - τ / 30) * (1 - τ / 4) * (1 - τ / 8) :=
      mul_le_mul_of_nonneg_right q1 (by linarith)
    have q3 : 1 - 41 / 100 * τ ≤ (1 - τ / 4 - τ / 30) * (1 - τ / 8) := by nlinarith [sq_nonneg τ]
    linarith
  have hsq : 1 - 82 / 100 * τ ≤ 4 * (c * k) ^ 2 := by
    have h3 : 1 - 41 / 100 * τ ≤ 2 * (c * k) := le_trans hP hck
    have h4 : 0 ≤ 1 - 41 / 100 * τ := by linarith
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma caseIII_arith {ε c : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 32768) (ha2 : 16384 ≤ a)
    (hc : 99 / 100 ≤ c) {τ : ℝ} (hτ0 : 0 < τ) :
    (1 - τ) / (8 * a ^ 2) ≤ (c - 5 * (5 * ε * c + c / a)) ^ 2 / (a * (2 * a + 1)) := by
  have ha0 : 0 < a := by linarith
  have h5a : 5 / a ≤ 5 / 16384 := by gcongr
  have e : c - 5 * (5 * ε * c + c / a) = c * (1 - 25 * ε - 5 / a) := by ring
  rw [e]
  have hk : 9 / 10 ≤ 1 - 25 * ε - 5 / a := by linarith
  have hck : 891 / 1000 ≤ c * (1 - 25 * ε - 5 / a) := by nlinarith
  have hsq : (891 / 1000 : ℝ) ^ 2 ≤ (c * (1 - 25 * ε - 5 / a)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hck 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 - τ) * (a * (2 * a + 1)) ≤ a * (2 * a + 1) :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  have h2 : a * (2 * a + 1) ≤ 3 * a ^ 2 := by nlinarith
  have h3 : 3 * a ^ 2 ≤ (c * (1 - 25 * ε - 5 / a)) ^ 2 * (8 * a ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg a)
      (by nlinarith : (0:ℝ) ≤ 8 * (c * (1 - 25 * ε - 5 / a)) ^ 2 - 3)]
  linarith

set_option maxHeartbeats 4000000 in
/-- the case analysis after a red-first threshold `b` at scale 2 -/
theorem main_red (hμ : Col μ) (hq : Col q) (hρ : Col ρ) {τ ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) (hε0 : 0 < ε) (hετ : ε ≤ τ / 400) (hε2 : ε ≤ 1 / 32768)
    (ha : 16384 ≤ a) (haτ : 128 / τ ≤ a)
    (hSq : ∀ X, 1 ≤ X → X ≤ a →
      ∃ c, RedFirst q (X / 2) c (ε * X) ∨ BlueFirst q (X / 2) c (ε * X))
    (hSq' : ∀ X, 1 ≤ X → X ≤ a → ∃ c, RedFirst (fun y => 1 - q y) (X / 2) c (ε * X)
      ∨ BlueFirst (fun y => 1 - q y) (X / 2) c (ε * X))
    {b : ℝ} (hb : RedFirst q 1 b (2 * ε)) :
    (1 - τ) / (8 * a ^ 2) ≤ J a μ q ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha4 : 4 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have haτ' : 128 ≤ a * τ := by rw [div_le_iff₀ hτ0] at haτ; linarith
  obtain ⟨hb0, hb1, hbl⟩ := hb
  have hQb1 : 0 ≤ Q q 1 - Q q b := by linarith [Q_mono hq hb1]
  have hblb : 0 ≤ b - Q q b := by linarith [Q_le hq hb0]
  have hsmall : (1 - τ) / (8 * a ^ 2) ≤ 1 / 16384 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- Lemma C applied at a ladder output
  have useC : ∀ {μ₁ q₁ ρ₁ : ℝ → ℝ}, Col μ₁ → Col q₁ → Col ρ₁ → ∀ c : ℝ, 0 < c → c < a / 16 →
      (c - Q q₁ c) + (Q q₁ (2 * c) - Q q₁ c) ≤ 5 * ε * c →
      (c - 5 * (5 * ε * c + c / a)) ^ 2 / (a * (2 * a + 1)) ≤ J a μ₁ q₁ ρ₁ := by
    intro μ₁ q₁ ρ₁ hμ₁ hq₁ hρ₁ c hc0 hca hcl
    have h1 : 0 ≤ c - Q q₁ c := by linarith [Q_le hq₁ hc0.le]
    have h2 : 0 ≤ Q q₁ (2 * c) - Q q₁ c := by linarith [Q_mono hq₁ (show c ≤ 2 * c by linarith)]
    apply lemmaC hμ₁ hq₁ hρ₁ ha4 hc0 (by linarith)
    · have := blue_rd_le ha1 hμ₁ hq₁ hc0.le
      linarith
    · have := red_rd_le ha1 hμ₁ hq₁ (show c ≤ 2 * c by linarith)
      have e : (2 * c - c) / a = c / a := by ring
      linarith
    · have : c / a ≤ c / 16384 := by gcongr
      nlinarith
  -- the three cases
  rcases le_or_gt (1 / 2 - τ / 8) b with hI | hb_lt
  · -- Case I: b ≥ 1/2 − δ
    have hb14 : 1 / 4 ≤ b := by linarith
    rcases ladder hq hε0 (by linarith) (le_refl (8 * ε)) (by linarith) hb14 (by linarith)
        (by nlinarith) hSq with ⟨c, hc1, hca, hcl⟩ | ⟨L, hL1, hL2, hLb⟩
    · have hc' : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ c := by
        have : (1 - 12 * ε) * (1 / 2 - τ / 8) ≤ (1 - 8 * ε - 4 * ε) * b := by
          have e : (1 - 8 * ε - 4 * ε) = (1 - 12 * ε) := by ring
          rw [e]; exact mul_le_mul_of_nonneg_left hI (by linarith)
        linarith
      have hc0 : 0 < c := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hc'
      exact le_trans (caseI_arith hτ0 hτ1 hε0 hετ haτ ha hc') (useC hμ hq hρ c hc0 hca hcl)
    · have hR := lemmaR hμ hq hρ (by linarith) hL1 hL2 (by nlinarith)
        (by have := blue_mono hq (show 1 / 16 ≤ b by linarith); linarith)
      have hL16 : 1 / 16384 ≤ L ^ 2 / (64 * a ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      linarith
  rcases le_or_gt (1 / 2048) b with hII | hIII
  · -- Case II: δ₀ ≤ b < 1/2 − δ
    set e := 2 * ε + 1 / a with he
    have h1a0 : 0 < 1 / a := by positivity
    have he0 : 0 < e := by rw [he]; linarith
    have hae : 1 / a ≤ e := by rw [he]; linarith
    have h1a : 1 / a ≤ 1 / 16384 := by gcongr
    have h1aτ : 1 / a ≤ τ / 128 := by
      rw [div_le_div_iff₀ ha0 (by norm_num)]; nlinarith
    have he1 : e ≤ 1 / 8192 := by rw [he]; linarith
    have he2 : e ≤ τ / 64 := by rw [he]; linarith
    have hm : 4 * e ≤ min b (1 / 2 - b - e) := le_min (by linarith) (by linarith)
    have hba : b / a ≤ 1 / a := by gcongr
    have hY : τ / 8 ≤ 1 - (2 * b + 4 * e) - b / a := by linarith
    have hH := lemmaH hμ hq hρ ha1 (by linarith) he0
      (by have := blue_rd_le ha1 hμ hq hb0
          rw [he]; linarith)
      (by have := red_rd_le ha1 hμ hq hb1
          have : (1 - b) / a ≤ 1 / a := by gcongr; linarith
          rw [he]; linarith)
      hm (by linarith)
    have hm0 : min (1 / 2048) (τ / 16) ≤ min b (1 / 2 - b - e) :=
      le_min (le_trans (min_le_left _ _) hII) (le_trans (min_le_right _ _) (by linarith))
    have hm00 : 0 < min (1 / 2048 : ℝ) (τ / 16) := lt_min (by norm_num) (by linarith)
    have hma : 8 ≤ a * min (1 / 2048 : ℝ) (τ / 16) := by
      rcases min_cases (1 / 2048 : ℝ) (τ / 16) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
    have hA : (1 - τ) / (8 * a ^ 2) ≤ (min b (1 / 2 - b - e)) ^ 2 / 2 := by
      have hsq : (min (1 / 2048 : ℝ) (τ / 16)) ^ 2 ≤ (min b (1 / 2 - b - e)) ^ 2 :=
        pow_le_pow_left₀ hm00.le hm0 2
      have hma2 : 64 ≤ (a * min (1 / 2048 : ℝ) (τ / 16)) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg a, mul_pow a (min (1 / 2048 : ℝ) (τ / 16)) 2]
    have hB : (1 - τ) / (8 * a ^ 2) ≤ 2 * e * (1 - (2 * b + 4 * e) - b / a) := by
      have h1 : 2 * (1 / a) * (τ / 8) ≤ 2 * e * (1 - (2 * b + 4 * e) - b / a) :=
        mul_le_mul (by linarith) hY (by positivity) (by positivity)
      have h2 : (1 - τ) / (8 * a ^ 2) ≤ 2 * (1 / a) * (τ / 8) := by
        rw [div_le_iff₀ (by positivity)]
        have e2 : 2 * (1 / a) * (τ / 8) * (8 * a ^ 2) = 2 * a * τ := by field_simp
        rw [e2]; nlinarith
      linarith
    exact le_trans (le_min hA hB) hH
  · -- Case III: b < δ₀ : swap colours
    have hq' := hq.swap; have hμ' := hμ.swap; have hρ' := hρ.swap
    rw [← J_swap ha0.ne' μ q ρ]
    have hQ1 : Q q 1 ≤ b + 2 * ε := by linarith [Q_le hq hb0]
    have hbl' : 1 - Q (fun y => 1 - q y) 1 ≤ (1 / 2048 + 10 * ε) * 1 := by
      rw [Q_compl q hq]; linarith
    rcases ladder hq' hε0 (by linarith) (by linarith) (by linarith) (by norm_num) (by linarith)
        hbl' hSq' with ⟨c, hc1, hca, hcl⟩ | ⟨L, hL1, hL2, hLb⟩
    · have hc : 99 / 100 ≤ c := by linarith
      exact le_trans (caseIII_arith hε0 hε2 ha hc hτ0)
        (useC hμ' hq' hρ' c (by linarith) hca hcl)
    · have h16 : 1 / 16 - Q (fun y => 1 - q y) (1 / 16) ≤ 1 / 1024 := by
        have := blue_mono hq' (show (1:ℝ) / 16 ≤ 1 by norm_num)
        linarith
      have hR := lemmaR hμ' hq' hρ' (by linarith) hL1 hL2 (by nlinarith) h16
      have hL16 : 1 / 16384 ≤ L ^ 2 / (64 * a ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      linarith

set_option maxHeartbeats 4000000 in
/-- **The asymptotic lower bound from a stability constant** `η` for `ε = min(τ/400, 1/32768)`:
    every `a ≥ max(16384, 128/τ)` with `1/(4a²) ≤ η` has `J ≥ (1 − τ)/(8a²)`. -/
theorem asymptotic_lower_core {τ η : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) (hη : 0 < η)
    (hSη : ∀ X > 0, ∀ q : ℝ → ℝ, Col q → E X q ≤ η * X ^ 2 →
      ∃ c, RedFirst q (X / 2) c (min (τ / 400) (1 / 32768) * X)
        ∨ BlueFirst q (X / 2) c (min (τ / 400) (1 / 32768) * X))
    {a : ℝ} (ha : max 16384 (128 / τ) ≤ a) (hηa : 1 / (4 * a ^ 2) ≤ η)
    {μ q ρ : ℝ → ℝ} (hμ : Col μ) (hq : Col q) (hρ : Col ρ) :
    (1 - τ) / (8 * a ^ 2) ≤ J a μ q ρ := by
  set ε := min (τ / 400) (1 / 32768) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have ha1 : 16384 ≤ a := le_trans (le_max_left _ _) ha
  have ha2 : 128 / τ ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  rcases le_or_gt (1 / (8 * a ^ 2)) (J a μ q ρ) with hbig | hsmall
  · have : (1 - τ) / (8 * a ^ 2) ≤ 1 / (8 * a ^ 2) := by gcongr; linarith
    linarith
  -- small cost: closeness to thresholds at every scale X ∈ [1, a]
  have hE : ∀ (q₁ μ₁ ρ₁ : ℝ → ℝ), Col μ₁ → Col q₁ → Col ρ₁ → J a μ₁ q₁ ρ₁ < 1 / (8 * a ^ 2) →
      ∀ X, 1 ≤ X → X ≤ a →
        ∃ c, RedFirst q₁ (X / 2) c (ε * X) ∨ BlueFirst q₁ (X / 2) c (ε * X) := by
    intro q₁ μ₁ ρ₁ hμ₁ hq₁ hρ₁ hJ X hX1 hXa
    apply hSη X (by linarith) q₁ hq₁
    have h1 := E_le_two_J hμ₁ hq₁ hρ₁ (by linarith) (by linarith) hXa
    have h2 : 2 * J a μ₁ q₁ ρ₁ ≤ 1 / (4 * a ^ 2) := by
      have e : 2 * (1 / (8 * a ^ 2)) = 1 / (4 * a ^ 2) := by field_simp; ring
      linarith
    have hX2 : 1 ≤ X ^ 2 := by nlinarith
    have h3 : η ≤ η * X ^ 2 := by
      have := mul_le_mul_of_nonneg_left hX2 hη.le; linarith
    linarith
  have hSq := hE q μ ρ hμ hq hρ hsmall
  have hsmall' : J a (fun y => 1 - μ y) (fun y => 1 - q y) (fun y => 1 - ρ y)
      < 1 / (8 * a ^ 2) := by
    rw [J_swap ha0.ne']; exact hsmall
  have hSq' := hE (fun y => 1 - q y) (fun y => 1 - μ y) (fun y => 1 - ρ y) hμ.swap hq.swap
    hρ.swap hsmall'
  have hετ : ε ≤ τ / 400 := min_le_left _ _
  have hε2 : ε ≤ 1 / 32768 := min_le_right _ _
  obtain ⟨b, hb⟩ := hSq 2 (by norm_num) (by linarith)
  have e2 : (2:ℝ) / 2 = 1 := by norm_num
  rw [e2, mul_comm] at hb
  rcases hb with hRF | hBF
  · exact main_red hμ hq hρ hτ0 hτ1 hε0 hετ hε2 ha1 ha2 hSq hSq' hRF
  · -- blue-first: swap the colours
    have hRF' := BlueFirst.swap hq hBF
    have hqq : (fun y => 1 - (fun y => 1 - q y) y) = q := by funext y; simp
    have hSq'' : ∀ X, 1 ≤ X → X ≤ a → ∃ c,
        RedFirst (fun y => 1 - (fun y => 1 - q y) y) (X / 2) c (ε * X)
        ∨ BlueFirst (fun y => 1 - (fun y => 1 - q y) y) (X / 2) c (ε * X) := by
      rw [hqq]; exact hSq
    rw [← J_swap ha0.ne' μ q ρ]
    exact main_red hμ.swap hq.swap hρ.swap hτ0 hτ1 hε0 hετ hε2 ha1 ha2 hSq' hSq'' hRF'

/-- **The asymptotic theorem (lower bound), assuming Lemma S.** -/
theorem asymptotic_lower (hS : LemmaS) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) :
    ∃ a₀ : ℝ, ∀ a : ℝ, a₀ ≤ a → ∀ μ q ρ : ℝ → ℝ, Col μ → Col q → Col ρ →
      (1 - τ) / (8 * a ^ 2) ≤ J a μ q ρ := by
  obtain ⟨η, hη, hSη⟩ := hS (min (τ / 400) (1 / 32768)) (lt_min (by linarith) (by norm_num))
  refine ⟨max (max 16384 (128 / τ)) (1 / (4 * η)), fun a ha μ q ρ hμ hq hρ => ?_⟩
  have ha1 : 16384 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha3 : 1 / (4 * η) ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hηa : 1 / (4 * a ^ 2) ≤ η := by
    rw [div_le_iff₀ (by positivity)] at ha3 ⊢
    nlinarith
  exact asymptotic_lower_core hτ0 hτ1 hη hSη (le_trans (le_max_left _ _) ha) hηa hμ hq hρ

end Asym
