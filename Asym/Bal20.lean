/-
  Asym.Bal20 — **Theorem G4 for every real `a ≥ 128`** (was `a ≥ 32768`, Bal15).

    J_exact_128         : J(μ, q, ρ) ≥ a/(8a³ + 4a² − 2a + 1)          (real a ≥ 128, all colourings)
    Jmin_exact_128      : J_min(a) = a/(8a³ + 4a² − 2a + 1)             (real a ≥ 128)
    Mmin_lower_exact_128: n²/(A³(8A³ + 4A² − 2A + 1)) − 4n ≤ M_A(n)    (integer A ≥ 128)

  Same proof as Bal15, with the localisation re-tuned (SECOND_ORDER.md §8.8):
    * `b ≥ 12`          : Lemma R₂ (Bal17) with windows `(5, 6)`, `θ = 1/16`;
    * `b < 7/a`         : Lemma R₂ for the swapped colouring, windows `(24, 32)`;
    * `7/a ≤ b ≤ 1/2 − 10/a` : Lemma H₂ (Bal18) with `e = 3/a`;
    * otherwise the balanced point `c ∈ [b − κ, b + κ]`, `κ = (b + 2)/(a − 2)`, `c ≥ 2/5`;
      for `c < 1/2` Lemma F₂ (Bal19, `a ≥ 108`), and when `1/2 − c > c/12` the crude form of
      Proposition G″ (the loss `2(g + B_δ)(2δ − δ/a)` is at most `(4/a)(2δ − δ/a)` because
      `g + B_δ ≤ 2/a` is the error of Lemma S).
-/
import Asym.Bal19

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 2000000 in
/-- the core of Theorem G4 for `a ≥ 128`, for a red-first threshold at scale `a` -/
theorem G_core6 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 128 ≤ a) {b : ℝ}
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
  have h2a : 2 / a ≤ 1 / 64 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have h1a : 1 / a ≤ 1 / 128 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  -- a large lower bound on J is a contradiction
  have hcontra : ∀ x : ℝ, 1 / (8 * a ^ 2) ≤ x → x ≤ J a μ q ρ → False := by
    intro x hx hxJ; linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  -- `1/(8a²) ≤ k/a²` for `k ≥ 1/8`
  have hk8 : ∀ k : ℝ, 1 / 8 ≤ k → 1 / (8 * a ^ 2) ≤ k / a ^ 2 := by
    intro k hk
    rw [div_le_div_iff₀ h8 (by positivity)]
    nlinarith [sq_nonneg a]
  rcases le_or_gt 12 b with hbig | hb1
  · -- wide red: Lemma R₂ with α = 5, β = 6, θ = 1/16, s = 1/2
    exfalso
    have hR1 : ∀ ω ∈ Icc (5 / a) (6 / a), 1 / 16 * ω ≤ RR (rd a μ q) ω := by
      intro ω hω
      have hω0 : 0 ≤ ω := le_trans (by positivity) hω.1
      have h1 := RR_ge hr hω0
      have h2 := blue_rd_le ha1 hμ hq hω0
      have hω6 : ω ≤ b := by
        have : 6 / a ≤ 6 / 128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
        linarith [hω.2]
      have h3 := blue_mono hq hω6
      have h4 : ω / a ≤ ω / 128 := div_le_div_of_nonneg_left hω0 (by norm_num) ha
      have h5 : 2 / a ≤ 2 / 5 * ω := by
        have e : 2 / a = 2 / 5 * (5 / a) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left hω.1 (by norm_num)
      linarith
    have hR2 : ∀ ω ∈ Icc (2 * 5) (2 * 6), (6 - 5) / a ^ 2 ≤ RR (rd a μ q) ω := by
      intro ω hω
      have hω0 : 0 ≤ ω := by linarith [hω.1]
      have h1 := RR_ge hr hω0
      have h2 := blue_rd_le ha1 hμ hq hω0
      have h3 := blue_mono hq (show ω ≤ b by linarith [hω.2])
      have h4 : ω / a ≤ ω / 128 := div_le_div_of_nonneg_left hω0 (by norm_num) ha
      have h5 : (6 - 5) / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith [hω.1, hω.2]
    have hR := lemmaR2 hμ hq hρ ha1 (α := 5) (β := 6) (θ := 1 / 16) (s := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num) hR1 hR2
    have hmin : min ((1:ℝ) / 16 * 5 * (6 - 5 - 1 / 2)) ((1 / 2) ^ 2) = 5 / 32 := by
      rw [min_eq_left (by norm_num)]; norm_num
    rw [hmin] at hR
    exact hcontra _ (hk8 _ (by norm_num)) hR
  rcases lt_or_ge b (7 / a) with hsmall | hb2
  · -- almost no red: Lemma R₂ for the swapped colouring, α = 24, β = 32
    exfalso
    have hq' := hq.swap; have hμ' := hμ.swap; have hρ' := hρ.swap
    rw [← J_swap ha0.ne' μ q ρ] at hJ hcontra
    have hr' : Col (rd a (fun y => 1 - μ y) (fun y => 1 - q y)) := Col.rd ha1 hμ' hq'
    -- the swapped colouring has blue mass `≤ b + 2/a < 9/a` on `[0, a/2]`
    have hQx : ∀ x, 0 ≤ x → x ≤ a / 2 → x - Q (fun y => 1 - q y) x ≤ 9 / a := by
      intro x hx0 hxY
      rw [Q_compl q hq]
      have := Q_mono hq hxY
      have := Q_le hq hb0
      have e : (7:ℝ) / a + 2 / a = 9 / a := by ring
      linarith
    have hR1 : ∀ ω ∈ Icc (24 / a) (32 / a),
        1 / 16 * ω ≤ RR (rd a (fun y => 1 - μ y) (fun y => 1 - q y)) ω := by
      intro ω hω
      have hω0 : 0 ≤ ω := le_trans (by positivity) hω.1
      have h1 := RR_ge hr' hω0
      have h2 := blue_rd_le ha1 hμ' hq' hω0
      have hωY : ω ≤ a / 2 := by
        have : 32 / a ≤ 32 / 128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
        linarith [hω.2]
      have h3 := hQx ω hω0 hωY
      have h4 : ω / a ≤ ω / 128 := div_le_div_of_nonneg_left hω0 (by norm_num) ha
      have h5 : 9 / a ≤ 3 / 8 * ω := by
        have e : 9 / a = 3 / 8 * (24 / a) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left hω.1 (by norm_num)
      linarith
    have hR2 : ∀ ω ∈ Icc (2 * 24) (2 * 32),
        (32 - 24) / a ^ 2 ≤ RR (rd a (fun y => 1 - μ y) (fun y => 1 - q y)) ω := by
      intro ω hω
      have hω0 : 0 ≤ ω := by linarith [hω.1]
      have h1 := RR_ge hr' hω0
      have h2 := blue_rd_le ha1 hμ' hq' hω0
      have h3 := hQx ω hω0 (by linarith [hω.2])
      have h4 : ω / a ≤ ω / 128 := div_le_div_of_nonneg_left hω0 (by norm_num) ha
      have h5 : (32 - 24) / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have h6 : 9 / a ≤ 9 / 128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
      linarith [hω.1, hω.2]
    have hR := lemmaR2 hμ' hq' hρ' ha1 (α := 24) (β := 32) (θ := 1 / 16) (s := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num) hR1 hR2
    have hmin : min ((1:ℝ) / 16 * 24 * (32 - 24 - 1 / 2)) ((1 / 2) ^ 2) = 1 / 4 := by
      rw [min_eq_right (by norm_num)]; norm_num
    rw [hmin] at hR
    exact hcontra _ (hk8 _ (by norm_num)) hR
  rcases le_or_gt b (1 / 2 - 10 / a) with hII | hmain
  · -- intermediate threshold: Lemma H₂ with e = 3/a
    exfalso
    set e := 3 / a with he
    have he0 : 0 < e := by positivity
    have h10 : 0 ≤ 10 / a := by positivity
    have hb12 : b ≤ 1 / 2 := by linarith
    have hbl' : b - Q (rd a μ q) b ≤ e := by
      have := blue_rd_le ha1 hμ hq hb0
      have : b / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
      have e3 : e = 1 / a + 2 / a := by rw [he]; ring
      linarith
    have hrd : Q (rd a μ q) 1 - Q (rd a μ q) b ≤ e := by
      have := red_rd_le ha1 hμ hq (show b ≤ 1 by linarith)
      have : (1 - b) / a ≤ 1 / a := div_le_div_of_nonneg_right (by linarith) ha0.le
      have := Q_mono hq (show (1:ℝ) ≤ a / 2 by linarith)
      have e3 : e = 1 / a + 2 / a := by rw [he]; ring
      linarith
    have h2e : 2 * e ≤ b := by
      have : 2 * e = 6 / a := by rw [he]; ring
      have : 6 / a ≤ 7 / a := div_le_div_of_nonneg_right (by norm_num) ha0.le
      linarith
    have hm7 : 7 / a ≤ 1 / 2 - b - e := by
      have : 7 / a + e = 10 / a := by rw [he]; ring
      linarith
    have hm1 : 0 < 1 / 2 - b - e := lt_of_lt_of_le (by positivity) hm7
    have hba : b / a ≤ 1 / (2 * a) := by
      rw [div_le_div_iff₀ ha0 (by positivity)]
      have := mul_le_mul_of_nonneg_right hb12 ha0.le
      linarith
    have hYlo : 1 / a ≤ 1 - (2 * b + 4 * e) - b / a := by
      have e1 : 4 * e = 12 / a := by rw [he]; ring
      have e2 : 1 / (2 * a) + 12 / a + 1 / a ≤ 20 / a := by
        have e : 1 / (2 * a) + 12 / a + 1 / a = (27 / 2) / a := by field_simp; ring
        rw [e]; exact div_le_div_of_nonneg_right (by norm_num) ha0.le
      have : 2 * b ≤ 1 - 20 / a := by
        have : 2 * (10 / a) = 20 / a := by ring
        linarith
      linarith
    have hY : 0 < 1 - (2 * b + 4 * e) - b / a := lt_of_lt_of_le (by positivity) hYlo
    have hH := lemmaH2 hμ hq hρ ha1 (by linarith) he0 hbl' hrd h2e hm1 hY
    set m := min b (1 / 2 - b - e) with hmdef
    have hm7' : 7 / a ≤ m := le_min (by linarith) hm7
    have hx1 : 1 / (8 * a ^ 2) ≤ m ^ 2 - 2 * m * e := by
      have hme : 1 / a ≤ m - 2 * e := by
        have : 2 * e = 6 / a := by rw [he]; ring
        have : 7 / a - 6 / a = 1 / a := by ring
        linarith
      have h1 := mul_le_mul hm7' hme (by positivity) (le_trans (by positivity) hm7')
      have e1 : 7 / a * (1 / a) = 7 / a ^ 2 := by field_simp
      have e2 : m * (m - 2 * e) = m ^ 2 - 2 * m * e := by ring
      have := hk8 7 (by norm_num)
      linarith
    have hx2 : 1 / (8 * a ^ 2) ≤ 2 * e * (1 - (2 * b + 4 * e) - b / a) := by
      have : 2 * e * (1 / a) ≤ 2 * e * (1 - (2 * b + 4 * e) - b / a) :=
        mul_le_mul_of_nonneg_left hYlo (by positivity)
      have e2 : 2 * e * (1 / a) = 6 / a ^ 2 := by rw [he]; field_simp; ring
      have := hk8 6 (by norm_num)
      linarith
    exact hcontra _ (le_min hx1 hx2) hH
  -- the main case: 1/2 − 10/a < b < 12
  set κ := (b + 2) / (a - 2) with hκ
  have ha2 : 0 < a - 2 := by linarith
  have hκ0 : 0 ≤ κ := by positivity
  have hκa : κ * (a - 2) = b + 2 := by rw [hκ]; field_simp
  have h10 : 10 / a ≤ 10 / 128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have hb49 : 2 / 5 ≤ b := by linarith
  have hκb : 2 * κ ≤ b := by
    have : (b + 2) / (a - 2) ≤ b / 2 := by
      rw [div_le_div_iff₀ ha2 (by norm_num)]
      have hba' : b * 128 ≤ b * a := mul_le_mul_of_nonneg_left ha hb0
      have e : b * (a - 2) = b * a - 2 * b := by ring
      linarith
    linarith
  have hκ1 : κ ≤ 1 / 9 := by
    rw [hκ, div_le_iff₀ ha2]; linarith
  -- φ(t) = Q(2t) − t at b ± κ
  have hφc : Continuous (fun t => Q (rd a μ q) (2 * t) - t) :=
    ((continuous_Q hr).comp (continuous_const.mul continuous_id)).sub continuous_id
  have hφlo : 0 ≤ Q (rd a μ q) (2 * (b - κ)) - (b - κ) := by
    have h1 := Q_mono hr (show b ≤ 2 * (b - κ) by linarith)
    have h2 := blue_rd_le ha1 hμ hq hb0
    have h3 : b / a + 2 / a ≤ κ := by
      have : (b + 2) / a ≤ (b + 2) / (a - 2) := by
        rw [div_le_div_iff₀ ha0 ha2]
        have e : (b + 2) * a - (b + 2) * (a - 2) = 2 * b + 4 := by ring
        linarith
      have e : b / a + 2 / a = (b + 2) / a := by ring
      linarith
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
    (show b - κ ≤ b + κ by linarith) hφc.continuousOn ⟨hφhi, hφlo⟩
  have hbal : Q (rd a μ q) (2 * c) = c := by simp only at hφ0; linarith
  have hc1 : b - κ ≤ c := hcI.1
  have hc2 : c ≤ b + κ := hcI.2
  have hc0 : 0 < c := by linarith
  -- c ≥ 2/5:  (b − κ)(a − 2) = b(a − 3) − 2 > a/2 − 27/2 ≥ (2/5)(a − 2)
  have hc25 : 2 / 5 ≤ c := by
    have h1 : (1 / 2 - 10 / a) * (a - 3) ≤ b * (a - 3) :=
      mul_le_mul_of_nonneg_right hmain.le (by linarith)
    have h2 : (1 / 2 - 10 / a) * (a - 3) = a / 2 - 23 / 2 + 30 / a := by field_simp; ring
    have h3 : 0 ≤ 30 / a := by positivity
    have h4 : (b - κ) * (a - 2) = b * (a - 3) - 2 := by rw [sub_mul, hκa]; ring
    have h5 : (2 / 5) * (a - 2) ≤ (b - κ) * (a - 2) := by rw [h4]; linarith
    have h6 : 2 / 5 ≤ b - κ := le_of_mul_le_mul_right h5 ha2
    linarith
  -- κ(a − 3) ≤ c + 2
  have hκc : 125 * κ ≤ c + 2 := by
    have h1 : κ * (a - 3) ≤ c + 2 := by
      have e : κ * (a - 3) = κ * (a - 2) - κ := by ring
      rw [e, hκa]; linarith
    have h2 : 125 * κ ≤ κ * (a - 3) := by nlinarith
    linarith
  -- the conditions of Proposition G′
  have hβ : c - Q (rd a μ q) c ≤ c / 8 := by
    have h1 := blue_rd_le ha1 hμ hq hc0.le
    have h2 : c - Q q c ≤ 2 / a + κ := by
      rcases le_total c b with h | h
      · have := blue_mono hq h; linarith
      · have := Q_mono hq h; linarith
    have h3 : c / a ≤ c / 128 := div_le_div_of_nonneg_left hc0.le (by norm_num) ha
    linarith
  have h2cb : b ≤ 2 * c := by linarith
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
    have hE : E a (rd a μ q) ≤ 1 := by
      have := E_le_J hμ hq hρ ha1 (ρ := ρ)
      have : 1 / (8 * a ^ 2) ≤ 1 := by rw [div_le_one h8]; nlinarith
      linarith
    have hfar := far_red_small2 hr (by linarith) hc25 hlt.le hβ hG1 hE
    have hext := hext_of_far hr (by linarith) hc25 hlt.le hG1 hfar
    rcases le_or_gt (1 / 2 - c) (c / 12) with hδ | hδbig
    · rcases le_or_gt (c - Q (rd a μ q) c) (c / (5 * a)) with hA | hB
      · rcases le_or_gt (1 / 2 - c) (c / (4 * a)) with hδA | hδC
        · -- case A: the sharp bound
          exact le_trans (final_arith5 ha1 c)
            (prop_G5_lt hμ hq hρ (by linarith) hc25 hlt hδA hbal hY hA hg hext)
        · -- case C: Proposition G″ suffices
          have hG := prop_G3_lt hμ hq hρ (by linarith) hc25 hlt hδ hbal hY hβ hg hext
          have := caseC_arith2 ha hc25 hlt hδC
          linarith
      · -- case B
        have hG := prop_GB_lt hμ hq hρ (by linarith) hc25 hlt hδ hbal hY hβ hg hext
        have := caseB_lt_arith2 ha hc25 hlt hB
        linarith
    · -- a large deficit `1/2 − c > c/12`: the crude bound
      have hG := prop_G3_crude hμ hq hρ (by linarith) hc25 hlt hbal hY hβ hg hext
      have hδ26 : 1 / 26 ≤ 1 / 2 - c := by linarith
      have hk0 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
      have hk1 : 1 - 1 / a ≤ 1 := by have : 0 ≤ 1 / a := by positivity
                                     linarith
      -- the loss is at most the error `2/a` of Lemma S
      have hgB : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s)
          + (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / 2 - c), (1 - q s) ≤ 2 / a := by
        have e1 : ∫ s in (2 * c)..(a / 2), q s = Q q (a / 2) - Q q (2 * c) := (Q_sub hq _ _).symm
        have e2 : ∫ s in (0:ℝ)..(1 / 2 - c), (1 - q s) = (1 / 2 - c) - Q q (1 / 2 - c) := by
          rw [← Q_compl q hq]; rfl
        have h1 := Q_mono hq h2cb
        have h2 : 0 ≤ Q q (a / 2) - Q q (2 * c) := by
          have := Q_mono hq (show 2 * c ≤ a / 2 by linarith)
          linarith
        have h3 := blue_mono hq (show 1 / 2 - c ≤ b by linarith)
        have h4 : 0 ≤ (1 / 2 - c) - Q q (1 / 2 - c) := by
          have := Q_le hq (show (0:ℝ) ≤ 1 / 2 - c by linarith)
          linarith
        rw [e1, e2]
        have k1 : (1 - 1 / a) * (Q q (a / 2) - Q q (2 * c)) ≤ 1 * (Q q (a / 2) - Q q (2 * c)) :=
          mul_le_mul_of_nonneg_right hk1 h2
        have k2 : (1 - 1 / a) * ((1 / 2 - c) - Q q (1 / 2 - c))
            ≤ 1 * ((1 / 2 - c) - Q q (1 / 2 - c)) := mul_le_mul_of_nonneg_right hk1 h4
        linarith
      have hw0 : 0 ≤ 2 * (1 / 2 - c) - (1 / 2 - c) / a := by
        have : (1 / 2 - c) / a ≤ (1 / 2 - c) := by
          rw [div_le_iff₀ ha0]; nlinarith
        linarith
      have hloss := mul_le_mul_of_nonneg_right hgB hw0
      have := crude_arith ha hc25 hδ26
      nlinarith

/-- **Theorem G4** (exact value) **for `a ≥ 128`**: for every real `a ≥ 128` and every colouring,
  `J ≥ a/(8a³ + 4a² − 2a + 1)` -/
theorem J_exact_128 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 128 ≤ a) :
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
  · exact hlt (G_core6 hμ hq hρ ha hb hJ)
  · have hb' := BlueFirst.swap hq hb
    have hJ' : J a (fun y => 1 - μ y) (fun y => 1 - q y) (fun y => 1 - ρ y) < 1 / (8 * a ^ 2) := by
      rw [J_swap ha0.ne']; exact hJ
    have := G_core6 hμ.swap hq.swap hρ.swap ha hb' hJ'
    rw [J_swap ha0.ne'] at this
    exact hlt this

end Asym
