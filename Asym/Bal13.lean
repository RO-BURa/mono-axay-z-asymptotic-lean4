/-
  Asym.Bal13 — the exact value, part 2 (SECOND_ORDER.md §8): Proposition G‴ and its two
  companions.

  * `bal_core5` (case A: `β ≤ c/(5a)`): as `bal_core3`, but
      – `W₀` runs up to `top/a`; on `[c/a, 2c/a]` it pays the red multiples above `c`
        (`W0_seg`), on `[2c/a, top/a]` it keeps `(2c/a − 2β(top/a)) M₂`;
      – the red non-multiples above `c` pay `k β²` (`red_above5`), `k = a/(a − 1)`;
      – the multiples' trade-off is `phi5_excess`, minimum `c²/((a + 1)(2a − 1))`.
    Then `J ≥ c²/((a+1)(2a−1)) + a(1 − 2c)²/(2a + 1)` for `c < 1/2` (with `H5_bound`), and the
    arithmetic gives exactly `J ≥ a/D`, `D = 8a³ + 4a² − 2a + 1`.
  * `bal_coreB` (case B: `β > c/(5a)`): the second-order trade-off `phi0_excess` and the full
    `β²` of `red_above`; then `8a²J ≥ 1`.
  * case C (`1/2 − c > c/(4a)`): Proposition G″ (`prop_G3_lt`) already gives `8a²J ≥ 1`.
-/
import Asym.Bal12

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-- `D(a) = 8a³ + 4a² − 2a + 1`: `J_min(a) = a/D(a)` -/
def Dst (a : ℝ) : ℝ := 8 * a ^ 3 + 4 * a ^ 2 - 2 * a + 1

lemma Dst_pos (ha : 1 ≤ a) : 0 < Dst a := by
  unfold Dst; nlinarith [sq_nonneg a, mul_pos (by linarith : (0:ℝ) < a) (by linarith : (0:ℝ) < a)]

set_option maxHeartbeats 1000000 in
/-- **core of Proposition G‴** (exact value, case A) -/
theorem bal_core5 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c v top : ℝ}
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ5 : c - Q (rd a μ q) c ≤ c / (5 * a))
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8)
    (htop1 : 2 * c ≤ top) (htop2 : top / a ≤ v) (hv2 : v ≤ 1) :
    c ^ 2 / ((a + 1) * (2 * a - 1))
        + (∫ ω in v..1, (1 - μ (a * ω)) * max (-Pf (rd a μ q) ω) 0)
        + (∫ ω in (a / 2)..(2 * (a / 2)), min (RRe (rd a μ q) (a / 2) ω) (BBe (rd a μ q) (a / 2) ω))
        + (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(a / 2), q s)
        + c / (2 * a) * (∫ s in (0:ℝ)..(c / 2), (1 - μ s))
        + (2 * c / a - 2 * (top / a - Q (rd a μ q) (top / a))) * ((1 / a) * ∫ x in (2 * c)..top, μ x)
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
  have hc5a : c / (5 * a) ≤ c / 60 := div_le_div_of_nonneg_left hc0.le (by norm_num) (by linarith)
  have hβ : β ≤ c / 8 := by linarith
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
  -- (B1) with `W₀` up to `top/a`, (B2), (B3)
  have htop0 : 0 ≤ top / a := by have : 0 ≤ top := by linarith
                                 positivity
  have hsplit := J_ge_split hμ hq hρ ha1 (u := top / a) (v := v) htop0 htop2 hv2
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
  -- `W₀` on `[0, c/a]`, `[c/a, 2c/a]`, `[2c/a, top/a]`
  have hca1 : c / a ≤ 2 * c / a := div_le_div_of_nonneg_right (by linarith) ha0.le
  have hca2 : 2 * c / a ≤ top / a := div_le_div_of_nonneg_right htop1 ha0.le
  have hW0split : ∫ ω in (0:ℝ)..(top / a), μ (a * ω) * max (Pf r ω) 0
      = (∫ ω in (0:ℝ)..(c / a), μ (a * ω) * max (Pf r ω) 0)
        + (∫ ω in (c / a)..(2 * c / a), μ (a * ω) * max (Pf r ω) 0)
        + ∫ ω in (2 * c / a)..(top / a), μ (a * ω) * max (Pf r ω) 0 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ii_mu_pos hμ hr _ _) (ii_mu_pos hμ hr _ _),
      intervalIntegral.integral_add_adjacent_intervals (ii_mu_pos hμ hr _ _) (ii_mu_pos hμ hr _ _)]
  have hW0 := W0_bound hμ hr ha1 hc0.le
  have hW0b := W0_seg hμ hr ha0 hca1
  rw [show a * (c / a) = c by field_simp, show a * (2 * c / a) = 2 * c by field_simp] at hW0b
  have hW0c := W0_seg hμ hr ha0 hca2
  rw [show a * (2 * c / a) = 2 * c by field_simp, show a * (top / a) = top by field_simp] at hW0c
  -- the linear cost
  have hLin := Lin_split hμ hq c (a := a)
  rw [← hrdef] at hLin
  -- Φ₀ and its excess
  set N : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, (1 - μ s) with hN
  set Bq : ℝ → ℝ := fun x => (1 - 1 / a) * ∫ s in (0:ℝ)..x, (1 - q s) with hBq
  have hexc := phi5_excess hμ (by linarith : (1:ℝ) < a) hc0.le (T₁ := c / 2) (by positivity)
    (by linarith)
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
  -- (i) blue multiples near 0: paid by the excess of Φ₀ at `T₁ = c/2`, with `c/(2a) N(c/2)` left
  have hTa : T ≤ 2 * c / (5 * a) := by
    have : 2 * (c / (5 * a)) = 2 * c / (5 * a) := by ring
    linarith
  have hcoef5 : 2 * (c / a) * (1 / a) + 2 * T * (1 / a) + c / (2 * a)
      ≤ 2 / a * (c - c / 2) - c / 2 / a ^ 2 := by
    have h1 : 2 * T * (1 / a) ≤ 2 * (2 * c / (5 * a)) * (1 / a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : 2 / a * (c - c / 2) - c / 2 / a ^ 2
        - (2 * (c / a) * (1 / a) + 2 * (2 * c / (5 * a)) * (1 / a) + c / (2 * a))
        = c * (5 * a - 33) / (10 * a ^ 2) := by field_simp; ring
    have : 0 ≤ c * (5 * a - 33) / (10 * a ^ 2) := by
      apply div_nonneg _ (by positivity); exact mul_nonneg hc0.le (by linarith)
    linarith
  have habs1 : 2 * (c / a) * ((1 / a) * N (c / a)) + 2 * T * ((1 / a) * N T) + c / (2 * a) * N (c / 2)
      ≤ (2 / a * (c - c / 2) - c / 2 / a ^ 2) * N (c / 2) := by
    have n1 := hNmono (c / a) (c / 2) (by positivity) (by have := div_le_div12 ha hc0.le; linarith)
    have n2 := hNmono T (c / 2) hT0 (by linarith)
    have hNT : 0 ≤ N (c / 2) := hN0 _ (by positivity)
    have m1 : 2 * (c / a) * (1 / a) * N (c / a) ≤ 2 * (c / a) * (1 / a) * N (c / 2) :=
      mul_le_mul_of_nonneg_left n1 (by positivity)
    have m2 : 2 * T * (1 / a) * N T ≤ 2 * T * (1 / a) * N (c / 2) :=
      mul_le_mul_of_nonneg_left n2 (by positivity)
    have m3 := mul_le_mul_of_nonneg_right hcoef5 hNT
    have e1 : 2 * (c / a) * ((1 / a) * N (c / a)) = 2 * (c / a) * (1 / a) * N (c / a) := by ring
    have e2 : 2 * T * ((1 / a) * N T) = 2 * T * (1 / a) * N T := by ring
    have e3 : (2 * (c / a) * (1 / a) + 2 * T * (1 / a) + c / (2 * a)) * N (c / 2)
        = 2 * (c / a) * (1 / a) * N (c / 2) + 2 * T * (1 / a) * N (c / 2)
          + c / (2 * a) * N (c / 2) := by ring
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
  -- (iii) red mass above c: the non-multiples pay E₃ and kβ², the multiples are paid by W₀
  have hred := red_above5 hμ hq (by linarith) hc0 hbal hβ
  rw [← hrdef] at hred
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
  -- `k (N(c)/a)² ≤ k β²`
  have hβN : N c ^ 2 / (a * (a - 1)) ≤ a / (a - 1) * β ^ 2 := by
    have h0 : 0 ≤ (1 / a) * N c := mul_nonneg (by positivity) (hN0 c hc0.le)
    have h1 : (1 / a) * N c ≤ β := by have := hB0 c hc0.le; rw [hβdef]; linarith
    have h2 := pow_le_pow_left₀ h0 h1 2
    have hk : 0 ≤ a / (a - 1) := div_nonneg ha0.le (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hk
    have e : a / (a - 1) * ((1 / a) * N c) ^ 2 = N c ^ 2 / (a * (a - 1)) := by
      have : a - 1 ≠ 0 := by linarith
      field_simp
    linarith
  -- the red multiples above c: `2kβ M_μ ≤ (c/a − 2β(2c/a)) M_μ`
  have hMμ : 2 * (a / (a - 1)) * β * ((1 / a) * ∫ s in c..(2 * c), μ s)
      ≤ (c / a - 2 * (2 * c / a - Q r (2 * c / a))) * ((1 / a) * ∫ s in c..(2 * c), μ s) := by
    have hM0 : 0 ≤ (1 / a) * ∫ s in c..(2 * c), μ s :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) (fun s _ => hμ.nonneg s))
    apply mul_le_mul_of_nonneg_right _ hM0
    have hb2 : 2 * c / a - Q r (2 * c / a) ≤ β := by
      have := blue_mono hr (show 2 * c / a ≤ c by
        rw [div_le_iff₀ ha0]; nlinarith)
      rw [hβdef]; exact this
    have hK : a / (a - 1) ≤ 3 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h5 : 5 * β ≤ c / a := by
      have : c / (5 * a) * 5 = c / a := by field_simp
      linarith
    nlinarith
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
  linarith only [hhalf, hsplit, hEa, hid, hfar, hE2'', hE3, hPm, hW0', hW0split, hW0b, hW0c, hLin,
    hΦx, habs1, habs2, hred, hLhi, hβN, hMμ, habs4]

end Asym
