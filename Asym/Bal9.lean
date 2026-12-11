/-
  Asym.Bal9 — the third-order term, part 2 (SECOND_ORDER.md §7): Proposition G″.

  As Proposition G′ (Bal5), but the linear cost of the red mass above the balanced point also
  pays `β² ≥ (N(c)/a)²`, and the multiples' trade-off becomes `phi3_excess`:
    J ≥ c²(a+1)/(a²(2a+3)) + W₁ + Ext + (c/3)·B(c/2) + c·g.
  Then the final arithmetic for `1 − 1/(2a) + 1/(2a²) − 2/a³`.
-/
import Asym.Bal8

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-- **core of Proposition G″** (third order) -/
theorem bal_core3 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c v : ℝ}
    (hc : 0 < c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8)
    (hv1 : c / a ≤ v) (hv2 : v ≤ 1) :
    c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3))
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
  -- (B1), (B2), (B3)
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
  -- the P₋ errors
  have hTc : T ≤ c := by linarith
  have hE2 := E2_bound hr hT0 hTc (le_of_eq rfl)
  have hE3 := E3_bound hr hT0 hTc hbal (le_of_eq rfl)
  have hPm : ∫ t in (0:ℝ)..(2 * c), max (-Pf r t) 0
      = (∫ t in (0:ℝ)..c, max (-Pf r t) 0) + ∫ t in c..(2 * c), max (-Pf r t) 0 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((continuous_Pf hr).neg.max continuous_const).intervalIntegrable 0 c)
      (((continuous_Pf hr).neg.max continuous_const).intervalIntegrable c (2 * c))).symm
  -- tiny sums
  have hW0 := W0_bound hμ hr ha1 hc0.le
  -- the linear cost
  have hLin := Lin_split hμ hq c (a := a)
  rw [← hrdef] at hLin
  -- Φ₀ and its excess
  set N : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, (1 - μ s) with hN
  set Bq : ℝ → ℝ := fun x => (1 - 1 / a) * ∫ s in (0:ℝ)..x, (1 - q s) with hBq
  set T₁ := max T (c / a) with hT₁
  have hT₁0 : 0 ≤ T₁ := le_trans hT0 (le_max_left _ _)
  have hT₁c : T₁ ≤ c / 4 := max_le hTc4 (by have := div_le_div12 ha hc0.le; linarith)
  have hexc := phi3_excess hμ ha0 hc0.le hT₁0 (by linarith)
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
    · apply intervalIntegral.integral_congr; intro x _; simp only; ring
  -- blue masses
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
  -- (i) blue multiples near 0: paid by the excess of Φ₀
  have habs1 : 2 * (c / a) * ((1 / a) * N (c / a)) + 2 * T * ((1 / a) * N T)
      ≤ (2 / a * (c - T₁) - T₁ / a ^ 2) * N T₁ := by
    have n1 := hNmono (c / a) T₁ (by positivity) (le_max_right _ _)
    have n2 := hNmono T T₁ hT0 (le_max_left _ _)
    have n0 := hN0 (c / a) (by positivity)
    have n0' := hN0 T hT0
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
  -- (ii) blue non-multiples near 0: paid by L_β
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
  -- (iii) red mass above c: pays E₃ and β² (red_above), and β² ≥ (N(c)/a)²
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
  have hbc : c - Q r c = (1 / a) * N c + Bq c := blue_split hμ hq _
  have hβN : ((1 / a) * N c) ^ 2 ≤ β ^ 2 := by
    have h0 : 0 ≤ (1 / a) * N c := mul_nonneg (by positivity) (hN0 c hc0.le)
    have h1 : (1 / a) * N c ≤ β := by have := hB0 c hc0.le; rw [hβdef]; linarith
    exact pow_le_pow_left₀ h0 h1 2
  -- (iv) far red: 2cG + G² − 4g²/(1 − 2/a) ≥ c g
  have habs4 := far_coef ha hc0.le hg0 hg hgG
  -- assemble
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
  simp only [hN, hBq] at habs1 habs2 hW0' hE2'' hβN
  linarith only [hhalf, hsplit, hEa, hid, hfar, hE2'', hE3, hPm, hW0', hLin, hΦx, habs1, habs2,
    hred, hLhi, hβN, habs4]

/-! ## Proposition G″ -/

/-- **Proposition G″, `c ≥ 1/2`**: `J ≥ c²(a+1)/(a²(2a+3))` -/
theorem prop_G3_ge (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c : ℝ}
    (hc : 1 / 2 ≤ c) (hca : c ≤ a) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8) :
    c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3)) ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hcore := bal_core3 hμ hq hρ ha (c := c) (v := 1) (by linarith) hbal hY hβ hg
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

/-- **Proposition G″, `c < 1/2`**: `J ≥ c²(a+1)/(a²(2a+3)) + (1 − 2/a)(2δ − δ/a)²/2`, `δ = 1/2 − c` -/
theorem prop_G3_lt (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c : ℝ}
    (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8)
    (hext : ∀ ω ∈ Icc (2 * a * c) a, RRe (rd a μ q) (a / 2) ω ≤ BBe (rd a μ q) (a / 2) ω) :
    c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3)) + (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / a) ^ 2 / 2
      ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hcore := bal_core3 hμ hq hρ ha (c := c) (v := 2 * c) (by linarith) hbal hY hβ hg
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


/-! ## The final arithmetic -/

lemma half_arith3 (ha : 1 ≤ a) :
    1 - 1 / (2 * a) + 1 / (2 * a ^ 2) - 2 / a ^ 3 ≤ 2 * (a + 1) / (2 * a + 3) := by
  have ha0 : 0 < a := by linarith
  have e : 2 * (a + 1) / (2 * a + 3) - (1 - 1 / (2 * a) + 1 / (2 * a ^ 2) - 2 / a ^ 3)
      = (a ^ 2 + 5 * a + 12) / (2 * a ^ 3 * (2 * a + 3)) := by
    field_simp; ring
  have : 0 ≤ (a ^ 2 + 5 * a + 12) / (2 * a ^ 3 * (2 * a + 3)) := by positivity
  linarith

lemma final_arith3 (ha : 12 ≤ a) (δ : ℝ) :
    1 - 1 / (2 * a) + 1 / (2 * a ^ 2) - 2 / a ^ 3
      ≤ 8 * a ^ 2 * ((1 / 2 - δ) ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3))
        + (1 - 2 / a) * (2 * δ - δ / a) ^ 2 / 2) := by
  have ha0 : 0 < a := by linarith
  have h2a : 0 < 2 * a + 3 := by linarith
  set C := 2 * (a + 1) / (2 * a + 3) with hC
  set H := 4 * (a - 2) * (2 * a - 1) ^ 2 / a with hH
  set T := 1 - 1 / (2 * a) + 1 / (2 * a ^ 2) - 2 / a ^ 3 with hT
  have hR : 8 * a ^ 2 * ((1 / 2 - δ) ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3))
        + (1 - 2 / a) * (2 * δ - δ / a) ^ 2 / 2)
      = C * (1 - 2 * δ) ^ 2 + H * δ ^ 2 := by
    rw [hC, hH]; field_simp; ring
  rw [hR]
  have hC0 : 0 < C := by rw [hC]; positivity
  have hH0 : 0 < H := by
    rw [hH]; apply div_pos _ ha0
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos (by linarith) 2)
  have hkey : (C * (1 - 2 * δ) ^ 2 + H * δ ^ 2) * (4 * C + H)
      = ((4 * C + H) * δ - 2 * C) ^ 2 + C * H := by ring
  have hP : 0 ≤ 6 * a ^ 4 - 3 * a ^ 3 - 95 * a ^ 2 + 106 * a - 24 := by
    have h1 : 0 ≤ a ^ 2 * (6 * a ^ 2 - 3 * a - 95) := by
      apply mul_nonneg (by positivity); nlinarith
    nlinarith
  have hCTH : (C - T) * H - 4 * C * T = 2 * (6 * a ^ 4 - 3 * a ^ 3 - 95 * a ^ 2 + 106 * a - 24)
      / (a ^ 4 * (2 * a + 3)) := by
    rw [hC, hH, hT]; field_simp; ring
  have hge : 4 * C * T ≤ (C - T) * H := by
    have : 0 ≤ (C - T) * H - 4 * C * T := by rw [hCTH]; positivity
    linarith
  have hden : 0 < 4 * C + H := by linarith
  rw [← sub_nonneg]
  have : (C * (1 - 2 * δ) ^ 2 + H * δ ^ 2 - T) * (4 * C + H) ≥ 0 := by
    have e : (C * (1 - 2 * δ) ^ 2 + H * δ ^ 2 - T) * (4 * C + H)
        = ((4 * C + H) * δ - 2 * C) ^ 2 + ((C - T) * H - 4 * C * T) := by
      rw [sub_mul, hkey]; ring
    rw [e]; nlinarith [sq_nonneg ((4 * C + H) * δ - 2 * C)]
  by_contra hneg
  have := mul_neg_of_neg_of_pos (not_le.mp hneg) hden
  linarith

end Asym
