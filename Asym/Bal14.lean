/-
  Asym.Bal14 — the exact value, part 3 (SECOND_ORDER.md §8): Propositions G‴, B, and the
  arithmetic.

    prop_G5_ge / prop_G5_lt : case A (`β ≤ c/(5a)`), the sharp bounds
        J ≥ c²/((a+1)(2a−1))                         (c ≥ 1/2)
        J ≥ c²/((a+1)(2a−1)) + a(1 − 2c)²/(2a + 1)    (c < 1/2, 1/2 − c ≤ c/(4a))
    bal_coreB, prop_GB_ge / prop_GB_lt : case B (`β > c/(5a)`), the second-order trade-off plus β²
    final_arith5 : min over c of the case-A bound is exactly a/D
    caseB_*, caseC_arith : in cases B and C, 8a²J ≥ 1 > 8a³/D
-/
import Asym.Bal13

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-! ## Proposition G‴ -/

/-- **Proposition G‴, `c ≥ 1/2`**: `J ≥ c²/((a + 1)(2a − 1))` -/
theorem prop_G5_ge (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c : ℝ}
    (hc : 1 / 2 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ5 : c - Q (rd a μ q) c ≤ c / (5 * a))
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8) :
    c ^ 2 / ((a + 1) * (2 * a - 1)) ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hY0 : 0 ≤ a / 2 := by positivity
  have h2c : 2 * c ≤ a / 2 := by have := Q_nonneg hr hY0; linarith
  have hcore := bal_core5 hμ hq hρ ha (c := c) (v := 1) (top := 2 * c) (by linarith) hbal hY hβ5 hg
    le_rfl (by rw [div_le_one ha0]; linarith) le_rfl
  have hext : 0 ≤ ∫ ω in (a / 2)..(2 * (a / 2)),
      min (RRe (rd a μ q) (a / 2) ω) (BBe (rd a μ q) (a / 2) ω) :=
    intervalIntegral.integral_nonneg (by linarith) (fun ω hω =>
      le_min (RRe_nonneg hr hY0 hω.1 hω.2) (RRe_nonneg hr.compl hY0 hω.1 hω.2))
  have hb1 : 0 ≤ (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s)) :=
    mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hq.le_one s])))
  have hb2 : 0 ≤ c * ((1 - 1 / a) * ∫ s in (2 * c)..(a / 2), q s) :=
    mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s)))
  have hb3 : 0 ≤ c / (2 * a) * (∫ s in (0:ℝ)..(c / 2), (1 - μ s)) :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hμ.le_one s]))
  simp only [intervalIntegral.integral_same, add_zero, mul_zero] at hcore
  linarith

/-- **Proposition G‴, `c < 1/2`**: `J ≥ c²/((a + 1)(2a − 1)) + a(1 − 2c)²/(2a + 1)`
  when `1/2 − c ≤ c/(4a)` -/
theorem prop_G5_lt (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c : ℝ}
    (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / (4 * a))
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ5 : c - Q (rd a μ q) c ≤ c / (5 * a))
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8)
    (hext : ∀ ω ∈ Icc (2 * a * c) a, RRe (rd a μ q) (a / 2) ω ≤ BBe (rd a μ q) (a / 2) ω) :
    c ^ 2 / ((a + 1) * (2 * a - 1)) + a * (1 - 2 * c) ^ 2 / (2 * a + 1) ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have h1a : 1 / a ≤ 2 * c := by
    have : 1 / a ≤ 1 / 12 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
    linarith
  have hcore := bal_core5 hμ hq hρ ha (c := c) (v := 2 * c) (top := 1) hc hbal hY hβ5 hg
    (by linarith) h1a (by linarith)
  have hH := H5_bound hμ hq (by linarith) hc hc2 hbal hext
  set r := rd a μ q with hrdef
  set M2 := (1 / a) * ∫ s in (2 * c)..1, μ s with hM2
  set g := (1 - 1 / a) * ∫ s in (2 * c)..(a / 2), q s with hgdef
  set β₂ := a * (1 - 2 * c) - Q r (a * (1 - 2 * c)) with hβ₂
  set β₁ := 1 / a - Q r (1 / a) with hβ₁
  set N2 := ∫ s in (0:ℝ)..(c / 2), (1 - μ s) with hN2
  set Bc := (1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s) with hBc
  have hM20 : 0 ≤ M2 := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith) (fun s _ => hμ.nonneg s))
  have h2c : 2 * c ≤ a / 2 := by
    have := Q_nonneg hr (show (0:ℝ) ≤ a / 2 by positivity); linarith
  have hg0 : 0 ≤ g := mul_nonneg hk1 (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s))
  have hN20 : 0 ≤ N2 := intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hμ.le_one s])
  have hBc0 : 0 ≤ Bc := mul_nonneg hk1
    (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hq.le_one s]))
  have hβ₂0 : 0 ≤ β₂ := by
    have := Q_le hr (show 0 ≤ a * (1 - 2 * c) by nlinarith); rw [hβ₂]; linarith
  -- `2(1 − 2c) ≤ c/a`
  have hw : 2 * (1 - 2 * c) ≤ c / a := by
    have : c / (4 * a) * 4 = c / a := by field_simp
    linarith
  -- the multiples in `[2c, 1]`: paid by `W₀` on `[2c/a, 1/a]`
  have hβ₁le : β₁ ≤ c / (5 * a) := by
    have := blue_mono hr (show 1 / a ≤ c by
      have : 1 / a ≤ 1 / 12 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      linarith)
    rw [hβ₁]; linarith
  have k1 : 2 * (1 - 2 * c) * M2 ≤ (2 * c / a - 2 * β₁) * M2 := by
    apply mul_le_mul_of_nonneg_right _ hM20
    have : c / (5 * a) * 5 = c / a := by field_simp
    have : 2 * c / a = 2 * (c / a) := by ring
    linarith
  -- far red non-multiples
  have k2 : 2 * (1 - 2 * c) * g ≤ c * g := by
    apply mul_le_mul_of_nonneg_right _ hg0
    have : c / a ≤ c := by rw [div_le_iff₀ ha0]; nlinarith
    linarith
  -- the blue mass below `a(1 − 2c) ≤ c/2`
  have hβ₂le : β₂ ≤ (1 / a) * N2 + Bc := by
    have hb := blue_mono hr (show a * (1 - 2 * c) ≤ c / 2 by
      have : a * (1 - 2 * c) ≤ a * (c / (2 * a)) := by
        apply mul_le_mul_of_nonneg_left _ ha0.le
        have : c / (4 * a) * 2 = c / (2 * a) := by field_simp; ring
        linarith
      have e : a * (c / (2 * a)) = c / 2 := by field_simp
      linarith)
    have hs := blue_split hμ hq (c / 2) (a := a)
    rw [← hrdef] at hs
    rw [hβ₂, hN2, hBc]; linarith
  have k3 : 2 * (1 - 2 * c) * β₂ ≤ c / 3 * Bc + c / (2 * a) * N2 := by
    have h1 : 2 * (1 - 2 * c) * β₂ ≤ c / a * ((1 / a) * N2 + Bc) := by
      have hw0 : 0 ≤ 2 * (1 - 2 * c) := by linarith
      calc 2 * (1 - 2 * c) * β₂ ≤ 2 * (1 - 2 * c) * ((1 / a) * N2 + Bc) :=
            mul_le_mul_of_nonneg_left hβ₂le hw0
        _ ≤ c / a * ((1 / a) * N2 + Bc) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
    have h2 : c / a * Bc ≤ c / 3 * Bc := by
      apply mul_le_mul_of_nonneg_right _ hBc0
      rw [div_le_div_iff₀ ha0 (by norm_num)]; nlinarith
    have h3 : c / a * ((1 / a) * N2) ≤ c / (2 * a) * N2 := by
      have e : c / a * ((1 / a) * N2) = (c / a ^ 2) * N2 := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_right _ hN20
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have e : c / a * ((1 / a) * N2 + Bc) = c / a * ((1 / a) * N2) + c / a * Bc := by ring
    linarith
  have e : 2 * (1 - 2 * c) * (M2 + g + β₂)
      = 2 * (1 - 2 * c) * M2 + 2 * (1 - 2 * c) * g + 2 * (1 - 2 * c) * β₂ := by ring
  have e2 : (2 * c / a - 2 * β₁) * M2 = (2 * c / a - 2 * (1 / a - Q r (1 / a))) * M2 := by rw [hβ₁]
  linarith

/-! ## Proposition B (case `β > c/(5a)`) -/

set_option maxHeartbeats 1000000 in
/-- **core of Proposition B**: the second-order trade-off with the full `β²` of `red_above` -/
theorem bal_coreB (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c v : ℝ}
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8)
    (hv1 : c / a ≤ v) (hv2 : v ≤ 1) :
    c ^ 2 / (a * (2 * a + 1)) + (c - Q (rd a μ q) c) ^ 2
        + (∫ ω in v..1, (1 - μ (a * ω)) * max (-Pf (rd a μ q) ω) 0)
        + (∫ ω in (a / 2)..(2 * (a / 2)), min (RRe (rd a μ q) (a / 2) ω) (BBe (rd a μ q) (a / 2) ω))
        + (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(a / 2), q s)
      ≤ J a μ q ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  set Y := a / 2 with hYdef
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hak : 1 / a ≤ 1 / 12 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  set G := Q r Y - c with hGdef
  set g := (1 - 1 / a) * ∫ s in (2 * c)..Y, q s with hgdef
  set β := c - Q r c with hβdef
  set T := 2 * β with hT
  have hβ0 : 0 ≤ β := by have := Q_le hr hc0.le; linarith
  have hT0 : 0 ≤ T := by linarith
  have hTc4 : T ≤ c / 4 := by linarith
  have h2cY : 2 * c ≤ Y := by
    have := Q_nonneg hr (show (0:ℝ) ≤ Y by rw [hYdef]; positivity)
    rw [hGdef] at hY; linarith
  have hG0 : 0 ≤ G := by have := Q_mono hr h2cY; linarith
  have hgG : g ≤ G := by
    have e := int_rd_split hμ hq (2 * c) Y (a := a)
    have h1 : Q r Y - Q r (2 * c) = ∫ s in (2 * c)..Y, r s := Q_sub hr _ _
    have hμ0 : 0 ≤ ∫ s in (2 * c)..Y, μ s := intervalIntegral.integral_nonneg h2cY (fun s _ => hμ.nonneg s)
    have : 0 ≤ (1 / a) * ∫ s in (2 * c)..Y, μ s := mul_nonneg (by positivity) hμ0
    rw [hGdef, hgdef]; rw [← hrdef] at e; linarith
  have hg0 : 0 ≤ g := mul_nonneg hk1 (intervalIntegral.integral_nonneg h2cY (fun s _ => hq.nonneg s))
  have hsplit := J_ge_split hμ hq hρ ha1 (u := c / a) (v := v) (by positivity) hv1 hv2
  have hhalf := E_ge_half_ext hr (Y := Y) (by rw [hYdef]; positivity)
  have h2Y : 2 * Y = a := by rw [hYdef]; ring
  rw [h2Y] at hhalf
  have hK : ∀ t ∈ Icc (0:ℝ) (2 * c), Pf r Y ≤ Pf r t := by
    intro t ht
    have := Q_nonneg hr ht.1
    unfold Pf
    have : 2 * Q r Y - Y ≤ -(2 * c) := by rw [hGdef] at hY; linarith
    linarith [ht.2]
  have hid := bal_identity hr hc0.le h2cY hbal hK
  have hfar := far_red_bound hμ hq (by linarith) h2cY hbal
  have hTc : T ≤ c := by linarith
  have hE2 := E2_bound hr hT0 hTc (le_of_eq rfl)
  have hE3 := E3_bound hr hT0 hTc hbal (le_of_eq rfl)
  have hPm : ∫ t in (0:ℝ)..(2 * c), max (-Pf r t) 0
      = (∫ t in (0:ℝ)..c, max (-Pf r t) 0) + ∫ t in c..(2 * c), max (-Pf r t) 0 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((continuous_Pf hr).neg.max continuous_const).intervalIntegrable 0 c)
      (((continuous_Pf hr).neg.max continuous_const).intervalIntegrable c (2 * c))).symm
  have hW0 := W0_bound hμ hr ha1 hc0.le
  have hLin := Lin_split hμ hq c (a := a)
  rw [← hrdef] at hLin
  set N : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, (1 - μ s) with hN
  set Bq : ℝ → ℝ := fun x => (1 - 1 / a) * ∫ s in (0:ℝ)..x, (1 - q s) with hBq
  set T₁ := max T (c / a) with hT₁
  have hT₁0 : 0 ≤ T₁ := le_trans hT0 (le_max_left _ _)
  have hT₁c : T₁ ≤ c / 4 := max_le hTc4 (by have := div_le_div12 ha hc0.le; linarith)
  have hT₁s : T₁ ≤ 2 * a * c / (2 * a + 1) := by
    have : c / 4 ≤ 2 * a * c / (2 * a + 1) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hexc := phi0_excess hμ ha0 hc0.le hT₁0 hT₁s
  have hΦ : (1 / a) * (∫ x in (0:ℝ)..c, μ x * (x / a)) + 2 / a * (∫ s in (0:ℝ)..c, (1 - μ s) * (c - s))
      = ∫ x in (0:ℝ)..c, (μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (c - x)) := by
    have i1 : IntervalIntegrable (fun x => μ x * x / a ^ 2) volume 0 c :=
      ((ii_col hμ 0 c).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x / a ^ 2).continuousOn
        |>.congr (by intro x _; simp only; ring))
    have i2 : IntervalIntegrable (fun x => 2 / a * (1 - μ x) * (c - x)) volume 0 c :=
      (((intervalIntegrable_const.sub (ii_col hμ 0 c)).const_mul (2 / a)).mul_continuousOn
        (by fun_prop : Continuous fun x : ℝ => c - x).continuousOn)
    rw [intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1
    · apply intervalIntegral.integral_congr; intro x _; simp only; field_simp
    · apply intervalIntegral.integral_congr; intro s _; simp only; ring
  have hbcA : c / a - Q r (c / a) = (1 / a) * N (c / a) + Bq (c / a) := blue_split hμ hq _
  have hbT : T - Q r T = (1 / a) * N T + Bq T := blue_split hμ hq _
  have hNmono : ∀ x y, 0 ≤ x → x ≤ y → N x ≤ N y := by
    intro x y hx hxy
    simp only [hN]
    exact int_sub_le (μ := fun s => 1 - μ s) hμ.compl (le_refl 0) hx hxy
  have hBmono : ∀ x y, 0 ≤ x → x ≤ y → Bq x ≤ Bq y := by
    intro x y hx hxy
    simp only [hBq]
    exact mul_le_mul_of_nonneg_left (int_sub_le (μ := fun s => 1 - q s) hq.compl (le_refl 0) hx hxy) hk1
  have hN0 : ∀ x, 0 ≤ x → 0 ≤ N x := fun x hx =>
    intervalIntegral.integral_nonneg hx (fun s _ => by linarith [hμ.le_one s])
  have hB0 : ∀ x, 0 ≤ x → 0 ≤ Bq x := fun x hx =>
    mul_nonneg hk1 (intervalIntegral.integral_nonneg hx (fun s _ => by linarith [hq.le_one s]))
  have habs1 : 2 * (c / a) * ((1 / a) * N (c / a)) + 2 * T * ((1 / a) * N T)
      ≤ (2 / a * (c - T₁) - T₁ / a ^ 2) * N T₁ := by
    have n1 := hNmono (c / a) T₁ (by positivity) (le_max_right _ _)
    have n2 := hNmono T T₁ hT0 (le_max_left _ _)
    have hcoef := coef_le ha hc0 hT0 (le_max_left T (c / a)) hT₁c
    have hNT : 0 ≤ N T₁ := hN0 T₁ hT₁0
    have m1 : 2 * (c / a) * (1 / a) * N (c / a) ≤ 2 * (c / a) * (1 / a) * N T₁ :=
      mul_le_mul_of_nonneg_left n1 (by positivity)
    have m2 : 2 * T * (1 / a) * N T ≤ 2 * T * (1 / a) * N T₁ :=
      mul_le_mul_of_nonneg_left n2 (by positivity)
    have m3 := mul_le_mul_of_nonneg_right hcoef hNT
    have e1 : 2 * (c / a) * ((1 / a) * N (c / a)) = 2 * (c / a) * (1 / a) * N (c / a) := by ring
    have e2 : 2 * T * ((1 / a) * N T) = 2 * T * (1 / a) * N T := by ring
    have e3 : (2 * (c / a) * (1 / a) + 2 * T * (1 / a)) * N T₁
        = 2 * (c / a) * (1 / a) * N T₁ + 2 * T * (1 / a) * N T₁ := by ring
    linarith
  have hwlo := weight_lo hq hc0.le
  have habs2 : 2 * (c / a) * Bq (c / a) + 2 * T * Bq T + (c / 3) * Bq (c / 2)
      ≤ 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s) := by
    have b1 := hBmono (c / a) (c / 2) (by positivity) (by have := div_le_div12 ha hc0.le; linarith)
    have b2 := hBmono T (c / 2) hT0 (by linarith)
    have b0 := hB0 (c / a) (by positivity)
    have b0' := hB0 T hT0
    have hBc : 0 ≤ Bq (c / 2) := hB0 _ (by positivity)
    have hL : c * Bq (c / 2) ≤ 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s) := by
      simp only [hBq]
      have := mul_le_mul_of_nonneg_left hwlo hk1
      have e : 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s)
          = 2 * ((1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s)) := by ring
      have e2 : c * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
          = 2 * ((1 - 1 / a) * ((c / 2) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))) := by ring
      rw [e, e2]; linarith
    have hca := two_c_div_le ha hc0.le
    have m1 : 2 * (c / a) * Bq (c / a) ≤ 2 * (c / a) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_left b1 (by positivity)
    have m2 : 2 * (c / a) * Bq (c / 2) ≤ (c / 6) * Bq (c / 2) := mul_le_mul_of_nonneg_right hca hBc
    have m3 : 2 * T * Bq T ≤ 2 * T * Bq (c / 2) := mul_le_mul_of_nonneg_left b2 (by positivity)
    have m4 : 2 * T * Bq (c / 2) ≤ (c / 2) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hBc
    linarith
  have hred := red_above hr hc0 hbal hβ
  rw [← hβdef] at hred
  rw [← hT] at hred
  have hLhi : 2 * ∫ s in c..(2 * c), r s * (s - c)
      = 2 / a * (∫ s in c..(2 * c), μ s * (s - c)) + 2 * (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c) := by
    have hπ : ∀ f : ℝ → ℝ, Col f → ∀ u v, IntervalIntegrable (fun s => f s * (s - c)) volume u v :=
      fun f hf u v => (ii_col hf u v).mul_continuousOn (by fun_prop : Continuous fun s : ℝ => s - c).continuousOn
    have e2 : ∫ s in c..(2 * c), r s * (s - c)
        = (1 / a) * (∫ s in c..(2 * c), μ s * (s - c))
          + (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hπ μ hμ _ _).const_mul _) ((hπ q hq _ _).const_mul _)]
      apply intervalIntegral.integral_congr; intro s _; simp only [hrdef, rd]; ring
    rw [e2]; ring
  have habs4 := far_coef ha hc0.le hg0 hg hgG
  have hE1 : 2 * (c / a) * (c / a - Q r (c / a))
      = 2 * (c / a) * ((1 / a) * N (c / a)) + 2 * (c / a) * Bq (c / a) := by rw [hbcA]; ring
  have hE2' : 2 * T * (T - Q r T) = 2 * T * ((1 / a) * N T) + 2 * T * Bq T := by rw [hbT]; ring
  have hEa : E (2 * Y) r = E a r := by rw [h2Y]
  have hW0' := hW0
  rw [hE1] at hW0'
  have hE2'' := hE2; rw [hE2'] at hE2''
  have hΦx := hexc; rw [← hΦ] at hΦx
  rw [← hGdef] at hid
  rw [← hgdef] at hfar
  rw [← hrdef] at hsplit hfar
  rw [h2Y]
  simp only [hN, hBq] at habs1 habs2 hW0' hE2''
  linarith only [hhalf, hsplit, hEa, hid, hfar, hE2'', hE3, hPm, hW0', hLin, hΦx, habs1, habs2,
    hred, hLhi, habs4]

/-- **Proposition B, `c ≥ 1/2`**: `J ≥ c²/(a(2a + 1)) + β²` -/
theorem prop_GB_ge (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c : ℝ}
    (hc : 1 / 2 ≤ c) (hca : c ≤ a) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8) :
    c ^ 2 / (a * (2 * a + 1)) + (c - Q (rd a μ q) c) ^ 2 ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hcore := bal_coreB hμ hq hρ ha (c := c) (v := 1) (by linarith) hbal hY hβ hg
    (by rw [div_le_one ha0]; exact hca) le_rfl
  have hY0 : 0 ≤ a / 2 := by positivity
  have hext : 0 ≤ ∫ ω in (a / 2)..(2 * (a / 2)),
      min (RRe (rd a μ q) (a / 2) ω) (BBe (rd a μ q) (a / 2) ω) :=
    intervalIntegral.integral_nonneg (by linarith) (fun ω hω =>
      le_min (RRe_nonneg hr hY0 hω.1 hω.2) (RRe_nonneg hr.compl hY0 hω.1 hω.2))
  have hb1 : 0 ≤ (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s)) :=
    mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hq.le_one s])))
  have hb2 : 0 ≤ c * ((1 - 1 / a) * ∫ s in (2 * c)..(a / 2), q s) := by
    have h2c : 2 * c ≤ a / 2 := by
      have := Q_nonneg hr hY0; linarith
    exact mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s)))
  simp only [intervalIntegral.integral_same, add_zero] at hcore
  linarith

/-- **Proposition B, `c < 1/2`**: `J ≥ c²/(a(2a + 1)) + β² + (1 − 2/a)(2δ − δ/a)²/2`, `δ = 1/2 − c` -/
theorem prop_GB_lt (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c : ℝ}
    (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8)
    (hext : ∀ ω ∈ Icc (2 * a * c) a, RRe (rd a μ q) (a / 2) ω ≤ BBe (rd a μ q) (a / 2) ω) :
    c ^ 2 / (a * (2 * a + 1)) + (c - Q (rd a μ q) c) ^ 2
        + (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / a) ^ 2 / 2
      ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hcore := bal_coreB hμ hq hρ ha (c := c) (v := 2 * c) hc hbal hY hβ hg
    (by have := div_le_div12 ha hc0.le; linarith) (by linarith)
  have hH := H_bound hμ hq (by linarith) (by linarith) hc2 hbal hext
  set δ := 1 / 2 - c with hδdef
  set g := (1 - 1 / a) * ∫ s in (2 * c)..(a / 2), q s with hgdef
  set Bd := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q s) with hBd
  set Bc := (1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s) with hBc
  have hδ0 : 0 < δ := by linarith
  have hg0 : 0 ≤ g := by
    have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
    have h2c : 2 * c ≤ a / 2 := by
      have := Q_nonneg hr (show (0:ℝ) ≤ a / 2 by positivity); linarith
    exact mul_nonneg hk1 (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s))
  have hBd0 : 0 ≤ Bd := mul_nonneg hk1 (intervalIntegral.integral_nonneg hδ0.le
    (fun s _ => by linarith [hq.le_one s]))
  have hBdc : Bd ≤ Bc := mul_le_mul_of_nonneg_left
    (int_sub_le (μ := fun s => 1 - q s) hq.compl le_rfl hδ0.le (by linarith)) hk1
  have hw : 0 ≤ 2 * δ - δ / a := by
    have : δ / a ≤ δ := by rw [div_le_iff₀ ha0]; nlinarith
    linarith
  have hw2 : 2 * δ - δ / a ≤ 2 * δ := by have : 0 ≤ δ / a := by positivity
                                         linarith
  have k1 : 2 * g * (2 * δ - δ / a) ≤ c * g := by
    have : 2 * (2 * δ - δ / a) ≤ c := by linarith
    nlinarith
  have k2 : 2 * Bd * (2 * δ - δ / a) ≤ (c / 3) * Bc := by
    have h1 : 2 * Bd * (2 * δ - δ / a) ≤ 2 * Bc * (2 * δ) := by
      have := mul_le_mul hBdc hw2 hw (by linarith)
      nlinarith
    have h2 : 2 * Bc * (2 * δ) ≤ (c / 3) * Bc := by
      have hBc0 : 0 ≤ Bc := le_trans hBd0 hBdc
      nlinarith
    linarith
  have e : 2 * (g + Bd) * (2 * δ - δ / a) = 2 * g * (2 * δ - δ / a) + 2 * Bd * (2 * δ - δ / a) := by
    ring
  linarith

/-! ## The arithmetic -/

lemma Dst_le (ha : 1 ≤ a) : a / Dst a ≤ 1 / (8 * a ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hD := Dst_pos ha
  rw [div_le_div_iff₀ hD (by positivity)]
  unfold Dst
  nlinarith [sq_nonneg a]

/-- **the exact minimum**: `min_c [c²/((a+1)(2a−1)) + a(1 − 2c)²/(2a+1)] = a/D`;
  with `p = (a+1)(2a−1)`, `q = 2a+1`, `D = q + 4ap`, the difference times `pqD` is
  `(cD − 2ap)²` -/
lemma final_arith5 (ha : 1 ≤ a) (c : ℝ) :
    a / Dst a ≤ c ^ 2 / ((a + 1) * (2 * a - 1)) + a * (1 - 2 * c) ^ 2 / (2 * a + 1) := by
  have hD := Dst_pos ha
  have hp0 : 0 < (a + 1) * (2 * a - 1) := by nlinarith
  have hq0 : 0 < 2 * a + 1 := by linarith
  have ha0 : 0 < a := by linarith
  have hD' : Dst a = (2 * a + 1) + 4 * a * ((a + 1) * (2 * a - 1)) := by unfold Dst; ring
  rw [hD'] at hD ⊢
  generalize (a + 1) * (2 * a - 1) = p at hp0 hD ⊢
  generalize 2 * a + 1 = q at hq0 hD ⊢
  rw [div_add_div _ _ hp0.ne' hq0.ne', div_le_div_iff₀ hD (by positivity)]
  nlinarith [sq_nonneg (c * (q + 4 * a * p) - 2 * a * p)]

/-- case A, `c ≥ 1/2` -/
lemma caseA_ge_arith (ha : 1 ≤ a) {c : ℝ} (hc : 1 / 2 ≤ c) :
    a / Dst a ≤ c ^ 2 / ((a + 1) * (2 * a - 1)) := by
  have ha0 : 0 < a := by linarith
  have hD := Dst_pos ha
  have hD2 : 0 < (a + 1) * (2 * a - 1) := by nlinarith
  have hc2 : (1 / 2 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
  have h1 : a / Dst a ≤ (1 / 2) ^ 2 / ((a + 1) * (2 * a - 1)) := by
    rw [div_le_div_iff₀ hD hD2]; unfold Dst; nlinarith
  have h2 : (1 / 2 : ℝ) ^ 2 / ((a + 1) * (2 * a - 1)) ≤ c ^ 2 / ((a + 1) * (2 * a - 1)) :=
    div_le_div_of_nonneg_right hc2 hD2.le
  linarith

/-- case B, `c ≥ 1/2`: `8a²J ≥ 1` -/
lemma caseB_ge_arith (ha : 12 ≤ a) {c β : ℝ} (hc : 1 / 2 ≤ c) (hβ : c / (5 * a) < β) :
    1 / (8 * a ^ 2) ≤ c ^ 2 / (a * (2 * a + 1)) + β ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hb0 : 0 < c / (5 * a) := by positivity
  have h1 : (c / (5 * a)) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hb0.le hβ.le 2
  have hc2 : (1 / 2 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
  have h2 : (1 / 2) ^ 2 / (5 * a) ^ 2 ≤ (c / (5 * a)) ^ 2 := by
    rw [div_pow c (5 * a) 2]; exact div_le_div_of_nonneg_right hc2 (by positivity)
  have h3 : (1 / 2) ^ 2 / (a * (2 * a + 1)) ≤ c ^ 2 / (a * (2 * a + 1)) :=
    div_le_div_of_nonneg_right hc2 (by positivity)
  have h4 : 1 / (8 * a ^ 2) ≤ (1 / 2) ^ 2 / (a * (2 * a + 1)) + (1 / 2) ^ 2 / (5 * a) ^ 2 := by
    have e : (1 / 2 : ℝ) ^ 2 / (a * (2 * a + 1)) + (1 / 2) ^ 2 / (5 * a) ^ 2 - 1 / (8 * a ^ 2)
        = (4 * a - 23) / (200 * a ^ 2 * (2 * a + 1)) := by field_simp; ring
    have : 0 ≤ (4 * a - 23) / (200 * a ^ 2 * (2 * a + 1)) := by
      apply div_nonneg (by linarith) (by positivity)
    linarith
  linarith

/-- case B, `c < 1/2`: `8a²J ≥ 1` -/
lemma caseB_lt_arith (ha : 1000 ≤ a) {c β : ℝ} (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
    (hβ : c / (5 * a) < β) :
    1 / (8 * a ^ 2) ≤ c ^ 2 / (a * (2 * a + 1)) + β ^ 2
        + (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / a) ^ 2 / 2 := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  set δ := 1 / 2 - c with hδ
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 / 10 := by linarith
  have hcδ : c = 1 / 2 - δ := by rw [hδ]; ring
  have hb0 : 0 < c / (5 * a) := by positivity
  have h1 : (c / (5 * a)) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hb0.le hβ.le 2
  -- multiply through by `8a²`
  have hA : 8 * a ^ 2 * (c ^ 2 / (a * (2 * a + 1))) = 8 * a / (2 * a + 1) * c ^ 2 := by
    field_simp
  have hB : 8 * a ^ 2 * (c / (5 * a)) ^ 2 = 8 / 25 * c ^ 2 := by field_simp; ring
  have hH : 8 * a ^ 2 * ((1 - 2 / a) * (2 * δ - δ / a) ^ 2 / 2)
      = 4 * (a - 2) * (2 * a - 1) ^ 2 / a * δ ^ 2 := by field_simp; ring
  have hHa : 15 * a ^ 2 ≤ 4 * (a - 2) * (2 * a - 1) ^ 2 / a := by
    rw [le_div_iff₀ ha0]; nlinarith [sq_nonneg a, mul_pos ha0 ha0]
  have hCa : 1 - 1 / (2 * a + 1) ≤ 8 * a / (2 * a + 1) / 4 := by
    have e : 8 * a / (2 * a + 1) / 4 = 1 - 1 / (2 * a + 1) := by field_simp; ring
    linarith
  have hsm : 1 / (2 * a + 1) ≤ 1 / 2001 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  -- `8a²J ≥ (C_B)(1 − 2δ)² + 15a²δ²` with `C_B ≥ 1 + 1/25 − 1/2001`
  have hcsq : c ^ 2 = (1 - 2 * δ) ^ 2 / 4 := by rw [hcδ]; ring
  have hsq : 1 - 4 * δ ≤ (1 - 2 * δ) ^ 2 := by nlinarith [sq_nonneg δ]
  have hgoal : 1 ≤ 8 * a / (2 * a + 1) * c ^ 2 + 8 / 25 * c ^ 2
      + 4 * (a - 2) * (2 * a - 1) ^ 2 / a * δ ^ 2 := by
    have k1 : (1 - 1 / 2001 + 2 / 25) * (1 - 4 * δ) / 1
        ≤ 8 * a / (2 * a + 1) * c ^ 2 + 8 / 25 * c ^ 2 := by
      rw [hcsq]
      have hC : 1 - 1 / 2001 + 2 / 25 ≤ 8 * a / (2 * a + 1) / 4 + 2 / 25 := by linarith
      have hp : 0 ≤ (1 - 2 * δ) ^ 2 := sq_nonneg _
      have hq0 : 0 ≤ 1 - 4 * δ := by linarith
      have := mul_le_mul hC hsq hq0 (by positivity)
      have e : (8 * a / (2 * a + 1) / 4 + 2 / 25) * (1 - 2 * δ) ^ 2
          = 8 * a / (2 * a + 1) * ((1 - 2 * δ) ^ 2 / 4) + 8 / 25 * ((1 - 2 * δ) ^ 2 / 4) := by ring
      linarith
    have k2 : 15 * a ^ 2 * δ ^ 2 ≤ 4 * (a - 2) * (2 * a - 1) ^ 2 / a * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hHa (sq_nonneg δ)
    have k3 : 0 ≤ (a * δ - 1 / 1000) ^ 2 := sq_nonneg _
    have k4 : 1000 * δ ≤ a * δ := mul_le_mul_of_nonneg_right ha hδ0.le
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 8 * a ^ 2 by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- case C (`1/2 − c > c/(4a)`): Proposition G″ already gives `8a²J ≥ 1` -/
lemma caseC_arith (ha : 1000 ≤ a) {c : ℝ} (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
    (hδ : c / (4 * a) < 1 / 2 - c) :
    1 / (8 * a ^ 2) ≤ c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3))
        + (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / a) ^ 2 / 2 := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  set δ := 1 / 2 - c with hδdef
  have hδ0 : 0 < δ := by linarith
  have hcδ : c = 1 / 2 - δ := by rw [hδdef]; ring
  -- `aδ ≥ 1/10`
  have ht : 1 / 10 ≤ a * δ := by
    have : c / (4 * a) * a = c / 4 := by field_simp
    have h := mul_le_mul_of_nonneg_right hδ.le ha0.le
    rw [this] at h
    linarith
  have hA : 8 * a ^ 2 * (c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3))) = 8 * (a + 1) / (2 * a + 3) * c ^ 2 := by
    field_simp
  have hH : 8 * a ^ 2 * ((1 - 2 / a) * (2 * δ - δ / a) ^ 2 / 2)
      = 4 * (a - 2) * (2 * a - 1) ^ 2 / a * δ ^ 2 := by field_simp; ring
  have hHa : 15 * a ^ 2 ≤ 4 * (a - 2) * (2 * a - 1) ^ 2 / a := by
    rw [le_div_iff₀ ha0]; nlinarith [sq_nonneg a, mul_pos ha0 ha0]
  have hCa : 4 - 4 / a ≤ 8 * (a + 1) / (2 * a + 3) := by
    have e : 8 * (a + 1) / (2 * a + 3) - (4 - 4 / a) = (4 * a + 12) / (a * (2 * a + 3)) := by
      field_simp; ring
    have : 0 ≤ (4 * a + 12) / (a * (2 * a + 3)) := by positivity
    linarith
  have hcsq : c ^ 2 = (1 - 2 * δ) ^ 2 / 4 := by rw [hcδ]; ring
  have hsq : 1 - 4 * δ ≤ (1 - 2 * δ) ^ 2 := by nlinarith [sq_nonneg δ]
  have hδ1 : δ ≤ 1 / 10 := by linarith
  have hgoal : 1 ≤ 8 * (a + 1) / (2 * a + 3) * c ^ 2 + 4 * (a - 2) * (2 * a - 1) ^ 2 / a * δ ^ 2 := by
    have k1 : (1 - 1 / a) * (1 - 4 * δ) ≤ 8 * (a + 1) / (2 * a + 3) * c ^ 2 := by
      rw [hcsq]
      have hq0 : 0 ≤ 1 - 4 * δ := by linarith
      have h1a : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg (by linarith)
      have := mul_le_mul (show 1 - 1 / a ≤ 8 * (a + 1) / (2 * a + 3) / 4 by
        have : (4 - 4 / a) / 4 = 1 - 1 / a := by ring
        linarith) hsq hq0 (by positivity)
      have e : 8 * (a + 1) / (2 * a + 3) / 4 * (1 - 2 * δ) ^ 2
          = 8 * (a + 1) / (2 * a + 3) * ((1 - 2 * δ) ^ 2 / 4) := by ring
      linarith
    have k2 : 15 * a ^ 2 * δ ^ 2 ≤ 4 * (a - 2) * (2 * a - 1) ^ 2 / a * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hHa (sq_nonneg δ)
    -- `15 (aδ)² ≥ (3/2)(aδ)` and `(3/2)aδ ≥ 1/a + 4δ`
    have k3 : 15 * a ^ 2 * δ ^ 2 ≥ 3 / 2 * (a * δ) := by nlinarith
    have k4 : 1 / a + 4 * δ ≤ 3 / 2 * (a * δ) := by
      have : 1 / a ≤ 1 / 1000 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      nlinarith
    have k5 : (1 - 1 / a) * (1 - 4 * δ) ≥ 1 - 1 / a - 4 * δ := by
      have : 0 ≤ 1 / a * (4 * δ) := by positivity
      nlinarith
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Asym
