/-
  Asym.Bal7 — **Theorem G** (SECOND_ORDER.md §6.3) and its consequences.

    J_second_order     : 1 − 1/(2a) − 1/a³ ≤ 8a² J(μ, q, ρ)        (real a ≥ 32768, all colourings)
    Jmin_second_bounds : 1 − 1/(2a) − 1/a³ ≤ 8a² J_min(a) ≤ 1 − 1/(2a+5)
    Jmin_second_order  : a (1 − 8a² J_min(a)) → 1/2
    Mmin_lower_second  : (1 − 1/(2A) − 1/A³) n²/(8A⁶) − 4n ≤ M_A(n)   (integer A ≥ 32768)
-/
import Asym.Bal6
import Asym.DiscMain

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

lemma half_arith (ha : 1 ≤ a) : 1 - 1 / (2 * a) - 1 / a ^ 3 ≤ 2 * a / (2 * a + 1) := by
  have ha0 : 0 < a := by linarith
  have e : 2 * a / (2 * a + 1) = 1 - 1 / (2 * a + 1) := by field_simp; ring
  have h1 : 1 / (2 * a + 1) ≤ 1 / (2 * a) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 0 ≤ 1 / a ^ 3 := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- the core of Theorem G, for a red-first threshold at scale `a` -/
theorem G_core (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 32768 ≤ a) {b : ℝ}
    (hb : RedFirst q (a / 2) b (2 / a)) (hJ : J a μ q ρ < 1 / (8 * a ^ 2)) :
    1 - 1 / (2 * a) - 1 / a ^ 3 ≤ 8 * a ^ 2 * J a μ q ρ := by
  obtain ⟨hb0, hbY, hbl⟩ := hb
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have h8 : 0 < 8 * a ^ 2 := by positivity
  have hbQ : 0 ≤ b - Q q b := by linarith [Q_le hq hb0]
  have hQY : 0 ≤ Q q (a / 2) - Q q b := by linarith [Q_mono hq hbY]
  have h1b : b - Q q b ≤ 2 / a := by linarith
  have h2b : Q q (a / 2) - Q q b ≤ 2 / a := by linarith
  have h2a : 2 / a ≤ 1 / 16384 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  -- a large lower bound on J is a contradiction
  have hcontra : ∀ x : ℝ, 1 / (8 * a ^ 2) ≤ x → x ≤ J a μ q ρ → False := by
    intro x hx hxJ; linarith
  have haa : (32768:ℝ) * 32768 ≤ a * a := mul_le_mul ha ha (by norm_num) ha0.le
  have hsq : a * a = a ^ 2 := by ring
  have h16384 : 1 / (8 * a ^ 2) ≤ 1 / 16384 := by
    rw [div_le_div_iff₀ h8 (by norm_num)]; linarith
  have hL : (a / 16) ^ 2 / (64 * a ^ 2) = 1 / 16384 := by field_simp; ring
  rcases le_or_gt (a / 16) b with hbig | hb1
  · -- wide red: Lemma R
    exfalso
    have hblL : a / 16 - Q q (a / 16) ≤ a / 16 / 32 := by
      have := blue_mono hq hbig
      have : 2 / a ≤ a / 16 / 32 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      linarith
    have hbl16 : 1 / 16 - Q q (1 / 16) ≤ 1 / 1024 := by
      have := blue_mono hq (show (1:ℝ) / 16 ≤ b by
        have : (1:ℝ) / 16 ≤ a / 16 := by linarith
        linarith)
      linarith
    have hR := lemmaR hμ hq hρ (by linarith) le_rfl (by linarith) hblL hbl16
    rw [hL] at hR
    exact hcontra _ h16384 hR
  rcases lt_or_ge b (1 / 2048) with hsmall | hb2
  · -- wide red after swapping: Lemma R
    exfalso
    have hq' := hq.swap; have hμ' := hμ.swap; have hρ' := hρ.swap
    rw [← J_swap ha0.ne' μ q ρ] at hJ hcontra
    have hQL : Q q (a / 16) ≤ b + 2 / a := by
      have := Q_mono hq (show a / 16 ≤ a / 2 by linarith)
      have := Q_le hq hb0
      linarith
    have hblL : a / 16 - Q (fun y => 1 - q y) (a / 16) ≤ a / 16 / 32 := by
      rw [Q_compl q hq]
      have : b + 2 / a ≤ a / 16 / 32 := by
        have : (1:ℝ) / 2048 + 1 / 16384 ≤ a / 16 / 32 := by
          rw [div_div]; rw [le_div_iff₀ (by norm_num)]; linarith
        linarith
      linarith
    have hbl16 : 1 / 16 - Q (fun y => 1 - q y) (1 / 16) ≤ 1 / 1024 := by
      rw [Q_compl q hq]
      have := Q_mono hq (show (1:ℝ) / 16 ≤ a / 2 by linarith)
      have := Q_le hq hb0
      linarith
    have hR := lemmaR hμ' hq' hρ' (by linarith) le_rfl (by linarith) hblL hbl16
    rw [hL] at hR
    exact hcontra _ h16384 hR
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  rcases le_or_gt b (1 / 2 - 15 / a) with hII | hmain
  · -- intermediate threshold: Lemma H with e = 3/a
    exfalso
    set e := 3 / a with he
    have he0 : 0 < e := by positivity
    have h15 : 15 / a ≤ 1 / 2048 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
    have h15p : 0 ≤ 15 / a := by positivity
    have hb12 : b ≤ 1 / 2 := by linarith
    have hbl : b - Q (rd a μ q) b ≤ e := by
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
    have hm : 4 * e ≤ min b (1 / 2 - b - e) := by
      apply le_min
      · have : 4 * e = 12 / a := by rw [he]; ring
        have : 12 / a ≤ 15 / a := div_le_div_of_nonneg_right (by norm_num) ha0.le
        linarith
      · have : 4 * e + e = 15 / a := by rw [he]; ring
        linarith
    have hba : b / a ≤ 1 / (2 * a) := by
      rw [div_le_div_iff₀ ha0 (by positivity)]
      have := mul_le_mul_of_nonneg_right hb12 ha0.le
      linarith
    have hY : 0 < 1 - (2 * b + 4 * e) - b / a := by
      have : b / a ≤ 1 / (2 * a) := hba
      have e1 : 4 * e = 12 / a := by rw [he]; ring
      have e2 : 1 / (2 * a) = (1 / 2) / a := by ring
      have : 30 / a - 12 / a - (1 / 2) / a = 35 / 2 / a := by ring
      have : 0 < 35 / 2 / a := by positivity
      have : 2 * b ≤ 1 - 30 / a := by
        have : 2 * (15 / a) = 30 / a := by ring
        linarith
      linarith
    have hH := lemmaH hμ hq hρ ha1 (by linarith) he0 hbl hrd hm hY
    have hmin1 : 12 / a ≤ min b (1 / 2 - b - e) := by
      have : 4 * e = 12 / a := by rw [he]; ring
      linarith
    have hx1 : 1 / (8 * a ^ 2) ≤ (min b (1 / 2 - b - e)) ^ 2 / 2 := by
      have h0 : (0:ℝ) ≤ 12 / a := by positivity
      have := pow_le_pow_left₀ h0 hmin1 2
      have e1 : (12 / a) ^ 2 / 2 = 72 / a ^ 2 := by field_simp; ring
      have : 1 / (8 * a ^ 2) ≤ 72 / a ^ 2 := by
        rw [div_le_div_iff₀ h8 (by positivity)]; linarith [sq_nonneg a]
      linarith
    have hx2 : 1 / (8 * a ^ 2) ≤ 2 * e * (1 - (2 * b + 4 * e) - b / a) := by
      have hYlo : 1 / a ≤ 1 - (2 * b + 4 * e) - b / a := by
        have : b / a ≤ 1 / (2 * a) := hba
        have e1 : 4 * e = 12 / a := by rw [he]; ring
        have : 2 * b ≤ 1 - 30 / a := by
          have : 2 * (15 / a) = 30 / a := by ring
          linarith
        have : 1 / (2 * a) + 12 / a + 1 / a ≤ 30 / a := by
          have e : 1 / (2 * a) + 12 / a + 1 / a = (27 / 2) / a := by field_simp; ring
          rw [e]; exact div_le_div_of_nonneg_right (by norm_num) ha0.le
        linarith
      have : 2 * e * (1 / a) ≤ 2 * e * (1 - (2 * b + 4 * e) - b / a) :=
        mul_le_mul_of_nonneg_left hYlo (by positivity)
      have e2 : 2 * e * (1 / a) = 6 / a ^ 2 := by rw [he]; field_simp; ring
      have : 1 / (8 * a ^ 2) ≤ 6 / a ^ 2 := by
        rw [div_le_div_iff₀ h8 (by positivity)]; linarith [sq_nonneg a]
      linarith
    exact hcontra _ (le_min hx1 hx2) hH
  -- the main case: 1/2 − 15/a < b < a/16
  set κ := (b + 4) / (a - 2) with hκ
  have ha2 : 0 < a - 2 := by linarith
  have hκ0 : 0 ≤ κ := by positivity
  have hκa : κ * (a - 2) = b + 4 := by rw [hκ]; field_simp
  have h15m : 15 / a ≤ 1 / 2048 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have hb49 : 49 / 100 ≤ b := by linarith
  have hκb : 2 * κ ≤ b := by
    have : (b + 4) / (a - 2) ≤ b / 2 := by
      rw [div_le_div_iff₀ ha2 (by norm_num)]
      have hba' : b * 32768 ≤ b * a := mul_le_mul_of_nonneg_left ha hb0
      have e : b * (a - 2) = b * a - 2 * b := by ring
      linarith
    linarith
  have hκ1 : κ ≤ (b + 4) / 32766 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  -- φ(t) = Q(2t) − t at b ± κ
  have hφc : Continuous (fun t => Q (rd a μ q) (2 * t) - t) :=
    ((continuous_Q hr).comp (continuous_const.mul continuous_id)).sub continuous_id
  have hφlo : 0 ≤ Q (rd a μ q) (2 * (b - κ)) - (b - κ) := by
    have h1 := Q_mono hr (show b ≤ 2 * (b - κ) by linarith)
    have h2 := blue_rd_le ha1 hμ hq hb0
    have h3 : b / a + 2 / a ≤ κ := by
      have : (b + 2) / a ≤ (b + 4) / (a - 2) := by
        rw [div_le_div_iff₀ ha0 ha2]
        have e : (b + 4) * a - (b + 2) * (a - 2) = 2 * b + 2 * a + 4 := by ring
        linarith
      have e : b / a + 2 / a = (b + 2) / a := by ring
      linarith
    linarith
  have hφhi : Q (rd a μ q) (2 * (b + κ)) - (b + κ) ≤ 0 := by
    have h1 := red_rd_le ha1 hμ hq (show b ≤ 2 * (b + κ) by linarith)
    have h2 : Q q (2 * (b + κ)) - Q q b ≤ 2 / a := by
      have := Q_mono hq (show 2 * (b + κ) ≤ a / 2 by
        have : κ ≤ 1 := by
          rw [hκ, div_le_one ha2]; linarith
        linarith)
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
  -- the conditions of Proposition G′
  have hβ : c - Q (rd a μ q) c ≤ c / 8 := by
    have h1 := blue_rd_le ha1 hμ hq hc0.le
    have h2 : c - Q q c ≤ 2 / a + κ := by
      rcases le_total c b with h | h
      · have := blue_mono hq h; linarith
      · have := Q_mono hq h; linarith
    have h3 : c / a ≤ c / 32768 := div_le_div_of_nonneg_left hc0.le (by norm_num) ha
    have h4 : 2 / a ≤ 2 / 32768 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
    have h5 : 2 / 5 ≤ c := by
      have : 15 / a ≤ 1 / 2048 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      linarith
    linarith
  have h2cb : b ≤ 2 * c := by linarith
  have hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8 := by
    have hk : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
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
    have : 2 / a ≤ c / 8 := by
      have : 15 / a ≤ 1 / 2048 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      have : 2 / a ≤ 1 / 16384 := h2a
      linarith
    linarith
  have hQY : Q (rd a μ q) (a / 2) - c ≤ 1 / 2 + 2 / a := by
    have h1 := red_rd_le ha1 hμ hq (show 2 * c ≤ a / 2 by linarith)
    rw [hbal] at h1
    have h2 := Q_mono hq h2cb
    have h3 : (a / 2 - 2 * c) / a ≤ 1 / 2 := by
      rw [div_le_iff₀ ha0]; linarith
    linarith
  have hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2 := by
    have : κ ≤ 1 := by rw [hκ, div_le_one ha2]; linarith
    linarith
  have hca : c ≤ a := by linarith
  rcases le_or_gt (1 / 2) c with hge | hlt
  · -- c ≥ 1/2
    have hG := prop_G_ge hμ hq hρ (by linarith) hge hca hbal hY hβ hg
    have h1 : 2 * a / (2 * a + 1) ≤ 8 * a ^ 2 * (c ^ 2 / (a * (2 * a + 1))) := by
      have e : 8 * a ^ 2 * (c ^ 2 / (a * (2 * a + 1))) = (8 * a / (2 * a + 1)) * c ^ 2 := by
        field_simp
      have e2 : 2 * a / (2 * a + 1) = (8 * a / (2 * a + 1)) * (1 / 2) ^ 2 := by
        field_simp; ring
      have hc2 : (1 / 2 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left hc2 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hG h8.le
    linarith [half_arith ha1]
  · -- c < 1/2: the half-red deficit
    have hδ : 1 / 2 - c ≤ c / 12 := by
      have h15 : 15 / a ≤ 1 / 2048 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      have : κ ≤ 1 / 1000 := by
        have : b ≤ 1 := by linarith
        have : (b + 4) / 32766 ≤ 5 / 32766 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
        linarith
      linarith
    have hG1 : Q (rd a μ q) (a / 2) ≤ c + 1 := by
      have : 2 / a ≤ 1 / 2 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      linarith
    have hE : E a (rd a μ q) ≤ 1 := by
      have := E_le_J hμ hq hρ ha1 (ρ := ρ)
      have : 1 / (8 * a ^ 2) ≤ 1 := by rw [div_le_one h8]; linarith
      linarith
    have hc25 : 2 / 5 ≤ c := by
      have : 15 / a ≤ 1 / 2048 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      have : κ ≤ 1 / 1000 := by
        have : b ≤ 1 := by linarith
        have : (b + 4) / 32766 ≤ 5 / 32766 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
        linarith
      linarith
    have hfar := far_red_small hr (by linarith) hc25 hlt.le hβ hG1 hE
    have hext := hext_of_far hr (by linarith) hc25 hlt.le hG1 hfar
    have hG := prop_G_lt hμ hq hρ (by linarith) hc25 hlt hδ hbal hY hβ hg hext
    have h2 := mul_le_mul_of_nonneg_left hG h8.le
    have h3 := final_arith (a := a) (by linarith) (1 / 2 - c)
    have e : (1 / 2 - (1 / 2 - c)) = c := by ring
    rw [e] at h3
    linarith

/-- **Theorem G**: for every real `a ≥ 32768` and every colouring, `8a²J ≥ 1 − 1/(2a) − 1/a³` -/
theorem J_second_order (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 32768 ≤ a) :
    1 - 1 / (2 * a) - 1 / a ^ 3 ≤ 8 * a ^ 2 * J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have h8 : 0 < 8 * a ^ 2 := by positivity
  by_contra hlt
  have hlt' := not_le.mp hlt
  have hT : 1 - 1 / (2 * a) - 1 / a ^ 3 ≤ 1 := by
    have : 0 ≤ 1 / (2 * a) := by positivity
    have : 0 ≤ 1 / a ^ 3 := by positivity
    linarith
  have hJ : J a μ q ρ < 1 / (8 * a ^ 2) := by
    rw [lt_div_iff₀ h8]; linarith
  -- Lemma S at the scale X = a
  have hE := E_le_two_J hμ hq hρ (by linarith) (X := a) ha0.le le_rfl
  have hE' : E a q ≤ (2 / a ^ 2) ^ 2 / 16 * a ^ 2 := by
    have e : (2 / a ^ 2) ^ 2 / 16 * a ^ 2 = 2 * (1 / (8 * a ^ 2)) := by field_simp; ring
    rw [e]; linarith
  obtain ⟨b, hb⟩ := lemmaS_explicit (ε := 2 / a ^ 2) (X := a) (by positivity) ha0 hq hE'
  have herr : 2 / a ^ 2 * a = 2 / a := by field_simp
  rw [herr] at hb
  rcases hb with hb | hb
  · exact hlt (G_core hμ hq hρ ha hb hJ)
  · have hb' := BlueFirst.swap hq hb
    have hJ' : J a (fun y => 1 - μ y) (fun y => 1 - q y) (fun y => 1 - ρ y) < 1 / (8 * a ^ 2) := by
      rw [J_swap ha0.ne']; exact hJ
    have := G_core hμ.swap hq.swap hρ.swap ha hb' hJ'
    rw [J_swap ha0.ne'] at this
    exact hlt this

/-- **two-sided bound** for `J_min`: `1 − 1/(2a) − 1/a³ ≤ 8a² J_min(a) ≤ 1 − 1/(2a+5)` -/
theorem Jmin_second_bounds (ha : 32768 ≤ a) :
    1 - 1 / (2 * a) - 1 / a ^ 3 ≤ 8 * a ^ 2 * Jmin a
      ∧ 8 * a ^ 2 * Jmin a ≤ 1 - 1 / (2 * a + 5) := by
  have ha0 : 0 < a := by linarith
  have h8 : 0 < 8 * a ^ 2 := by positivity
  have hne : {x | ∃ μ q ρ : ℝ → ℝ, Col μ ∧ Col q ∧ Col ρ ∧ x = J a μ q ρ}.Nonempty :=
    ⟨_, half, half, fun _ => 1, Col_half, Col_half, Col_one, rfl⟩
  constructor
  · have hlow : (1 - 1 / (2 * a) - 1 / a ^ 3) / (8 * a ^ 2) ≤ Jmin a := by
      apply le_csInf hne
      rintro x ⟨μ, q, ρ, hμ, hq, hρ, rfl⟩
      rw [div_le_iff₀ h8]
      have := J_second_order hμ hq hρ ha; linarith
    rw [div_le_iff₀ h8] at hlow; linarith
  · exact Jmin_upper_second (by linarith)

/-- **the second-order term for all colourings**: `a (1 − 8a² J_min(a)) → 1/2` -/
theorem Jmin_second_order :
    Filter.Tendsto (fun a => a * (1 - 8 * a ^ 2 * Jmin a)) Filter.atTop (nhds (1 / 2)) := by
  have hlow : Filter.Tendsto (fun a : ℝ => a / (2 * a + 5)) Filter.atTop (nhds (1 / 2)) := by
    have e : ∀ a : ℝ, 0 < a → a / (2 * a + 5) = 1 / (2 + 5 / a) := by
      intro a ha; field_simp
    have h : Filter.Tendsto (fun a : ℝ => 1 / (2 + 5 / a)) Filter.atTop (nhds (1 / 2)) := by
      have h1 : Filter.Tendsto (fun a : ℝ => 5 / a) Filter.atTop (nhds 0) :=
        (tendsto_const_nhds (x := (5:ℝ))).div_atTop Filter.tendsto_id
      have h2 := (tendsto_const_nhds (x := (2:ℝ))).add h1
      simp only [add_zero] at h2
      exact (tendsto_const_nhds (x := (1:ℝ))).div h2 (by norm_num)
    exact h.congr' (by
      filter_upwards [Filter.eventually_gt_atTop 0] with a ha
      exact (e a ha).symm)
  have hup : Filter.Tendsto (fun a : ℝ => 1 / 2 + 1 / a ^ 2) Filter.atTop (nhds (1 / 2)) := by
    have h1 : Filter.Tendsto (fun a : ℝ => 1 / a ^ 2) Filter.atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
        (Filter.tendsto_pow_atTop (n := 2) (by norm_num) : Filter.Tendsto (fun a : ℝ => a ^ 2)
          Filter.atTop Filter.atTop)
      simpa using this
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
  · filter_upwards [Filter.eventually_ge_atTop 32768] with a ha
    have h := (Jmin_second_bounds ha).2
    have ha0 : 0 < a := by linarith
    have e : a / (2 * a + 5) = a * (1 - (1 - 1 / (2 * a + 5))) := by field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) ha0.le
  · filter_upwards [Filter.eventually_ge_atTop 32768] with a ha
    have h := (Jmin_second_bounds ha).1
    have ha0 : 0 < a := by linarith
    have e : 1 / 2 + 1 / a ^ 2 = a * (1 - (1 - 1 / (2 * a) - 1 / a ^ 3)) := by
      field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) ha0.le

/-! ## The discrete statement -/

/-- **discrete lower bound, second order**: for every colouring of `[n]`, `A ≥ 32768` -/
theorem disc_lower_second {A : ℕ} (hA : 32768 ≤ A) (n : ℕ) (col : ℕ → Bool) :
    (1 - 1 / (2 * (A:ℝ)) - 1 / (A:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n
      ≤ monoTriples A n col := by
  have hA1 : 1 ≤ A := by omega
  have hA0 : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hAr : (32768:ℝ) ≤ A := by exact_mod_cast hA
  set L₀ : ℝ := (1 - 1 / (2 * (A:ℝ)) - 1 / (A:ℝ) ^ 3) / (8 * (A:ℝ) ^ 2) with hL₀
  have hT0 : 0 ≤ 1 - 1 / (2 * (A:ℝ)) - 1 / (A:ℝ) ^ 3 := by
    have : 1 / (2 * (A:ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have : 1 / (A:ℝ) ^ 3 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pow_le_pow_left₀ (by norm_num) hAr 3]
    linarith
  have hL₀0 : 0 ≤ L₀ := div_nonneg hT0 (by positivity)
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
      have hJ := J_second_order (a := (A:ℝ)) (col_muS A m col) (col_qS A m col)
        (col_rhoS A m col) hAr
      have hJ' : L₀ ≤ J A (muS A m col) (qS A m col) (rhoS A m col) := by
        rw [hL₀, div_le_iff₀ (by positivity)]; linarith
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
  have hnL : (1 - 1 / (2 * (A:ℝ)) - 1 / (A:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) = x ^ 2 * L₀ := by
    rw [hx, hL₀]; field_simp
  have h3 : 2 * x * L₀ ≤ n := by
    have hxn : x ≤ n := by
      rw [hx, div_le_iff₀ hA2]
      have : (1:ℝ) ≤ (A:ℝ) ^ 2 := by nlinarith
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hL₀2 : L₀ ≤ 1 / 2 := by
      have h1 : 1 - 1 / (2 * (A:ℝ)) - 1 / (A:ℝ) ^ 3 ≤ 1 := by
        have : 0 ≤ 1 / (2 * (A:ℝ)) := by positivity
        have : 0 ≤ 1 / (A:ℝ) ^ 3 := by positivity
        linarith
      have : L₀ ≤ 1 / (8 * (A:ℝ) ^ 2) := div_le_div_of_nonneg_right h1 (by positivity)
      have : 1 / (8 * (A:ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    nlinarith
  have h4 : 3 * ((A:ℝ) ^ 2 * m) ≤ 3 * n := by linarith
  have h5 : (x ^ 2 - 2 * x) * L₀ ≤ (m:ℝ) ^ 2 * L₀ := mul_le_mul_of_nonneg_right hm2 hL₀0
  rw [hnL]
  nlinarith

/-- **the discrete second-order lower bound for `M_a(n)`** (integer `A ≥ 32768`, all `n`) -/
theorem Mmin_lower_second {A : ℕ} (hA : 32768 ≤ A) (n : ℕ) :
    (1 - 1 / (2 * (A:ℝ)) - 1 / (A:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n ≤ Mmin A n := by
  have hne : {k | ∃ col : ℕ → Bool, monoTriples A n col = k}.Nonempty := ⟨_, colHalf A n, rfl⟩
  obtain ⟨col, hcol⟩ := Nat.sInf_mem hne
  unfold Mmin; rw [← hcol]; exact disc_lower_second hA n col

end Asym
