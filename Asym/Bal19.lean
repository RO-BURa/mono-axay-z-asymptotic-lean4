/-
  Asym.Bal19 — the pieces with re-tuned constants for Theorem G4 at `a ≥ 128`:

    far_red_small2  : Lemma F for `a ≥ 108` (was `a ≥ 200`)
    caseB_lt_arith2 : case B, `c < 1/2`, for `a ≥ 128` (was `a ≥ 1000`)
    caseC_arith2    : case C for `a ≥ 128` (was `a ≥ 1000`)
    prop_G3_crude   : Proposition G″ without the condition `1/2 − c ≤ c/12`
    crude_arith     : with a loss `≤ 2/a` it still gives `8a²J ≥ 1` once `1/2 − c ≥ 1/26`
-/
import Asym.Bal18

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-- **Lemma F₂**: little red mass of `r` on `(a/2, a]`, now for `a ≥ 108`
  (the window ends at `a − 4` instead of `a − 6`) -/
theorem far_red_small2 (hr : Col r) (ha : 108 ≤ a) {c : ℝ} (hc1 : 2 / 5 ≤ c) (hc2 : c ≤ 1 / 2)
    (hβ : c - Q r c ≤ c / 8) (hG : Q r (a / 2) ≤ c + 1) (hE : E a r ≤ 1) :
    Q r a - Q r (a / 2) ≤ a / 8 := by
  have ha0 : 0 < a := by linarith
  set Y := a / 2 with hYdef
  set u := Y + 1 with hu
  set w := a - 4 with hw
  have hc0 : 0 < c := by linarith
  have huw : u ≤ w := by rw [hu, hw, hYdef]; linarith
  have hu0 : 0 ≤ u := by rw [hu, hYdef]; positivity
  have hβ0 : 0 ≤ c - Q r c := by linarith [Q_le hr hc0.le]
  set L : ℝ → ℝ := fun ω => 2 * ((Q r ω - Q r (ω - c)) - (c - Q r c)) with hL
  have hLc : Continuous L := continuous_const.mul
    (((continuous_Q hr).sub ((continuous_Q hr).comp (continuous_sub_right c))).sub continuous_const)
  -- pointwise: min(RR, BB) ≥ L on [u, w]
  have hpt : ∀ ω ∈ Icc u w, L ω ≤ min (RR r ω) (BB r ω) := by
    intro ω hω
    have hω2c : 2 * c ≤ ω := by rw [hu, hYdef] at hω; linarith [hω.1]
    have hRR := RR_ge_two hr hc0.le hω2c
    have hlin := conv_ge_lin hr (ω := ω) hc0.le
    have hRRL : L ω ≤ RR r ω := by simp only [hL]; linarith
    -- BB ≥ 1 ≥ L
    have hYω : Y ≤ ω := by rw [hu] at hω; linarith [hω.1]
    have hω2Y : ω ≤ 2 * Y := by linarith [hω.2]
    have hBBh := RRh_le hr.compl hYω hω2Y
    have hBBlin : (2 * Y - ω) - 2 * (Q r Y - Q r (ω - Y))
        ≤ ∫ ξ in (ω - Y)..Y, (1 - r ξ) * (1 - r (ω - ξ)) := by
      have e : ∫ ξ in (ω - Y)..Y, (1 - r ξ - r (ω - ξ)) = (2 * Y - ω) - 2 * (Q r Y - Q r (ω - Y)) := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub (ii_col hr _ _))
          (ii_rev hr ω _ _), intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr _ _),
          intervalIntegral.integral_const, smul_eq_mul, mul_one, ← Q_sub hr]
        have hrev : ∫ ξ in (ω - Y)..Y, r (ω - ξ) = Q r Y - Q r (ω - Y) := by
          rw [intervalIntegral.integral_comp_sub_left (fun x => r x), sub_sub_cancel, Q_sub hr]
        rw [hrev]; ring
      rw [← e]
      apply intervalIntegral.integral_mono_on (by linarith)
        ((intervalIntegrable_const.sub (ii_col hr _ _)).sub (ii_rev hr ω _ _)) (ii_conv hr.compl ω _ _)
      intro ξ _
      have h0 := hr.le_one ξ
      have h1 := hr.le_one (ω - ξ)
      have h2 := hr.nonneg ξ
      have h3 := hr.nonneg (ω - ξ)
      nlinarith [mul_nonneg h2 h3]
    have hQ1 : Q r (ω - Y) ≥ 0 := Q_nonneg hr (by linarith)
    have hBB3 : 1 ≤ BB r ω := by
      have : 2 * Y - ω ≥ 4 := by linarith [hω.2]
      unfold BB at hBBh ⊢
      linarith
    have hL3 : L ω ≤ 1 := by
      simp only [hL]
      have := Q_lip hr (show ω - c ≤ ω by linarith)
      linarith
    exact le_min hRRL (by linarith)
  -- integrate
  have hEsplit : (∫ ω in u..w, min (RR r ω) (BB r ω)) ≤ E a r := by
    unfold E
    have hi := fun x y (hx : 0 ≤ x) (hxy : x ≤ y) => ii_min_RR_BB hr hx hxy (r := r)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 u le_rfl hu0) (hi u a hu0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (hi u w hu0 huw) (hi w a (by linarith) (by linarith))]
    have n1 : 0 ≤ ∫ ω in (0:ℝ)..u, min (RR r ω) (BB r ω) :=
      intervalIntegral.integral_nonneg hu0 (fun ω hω => le_min (RR_nonneg hr hω.1) (BB_nonneg hr hω.1))
    have n2 : 0 ≤ ∫ ω in w..a, min (RR r ω) (BB r ω) :=
      intervalIntegral.integral_nonneg (by linarith) (fun ω hω =>
        le_min (RR_nonneg hr (by linarith [hω.1])) (BB_nonneg hr (by linarith [hω.1])))
    linarith
  have hLint : ∫ ω in u..w, L ω ≤ ∫ ω in u..w, min (RR r ω) (BB r ω) :=
    intervalIntegral.integral_mono_on huw (hLc.intervalIntegrable _ _) (ii_min_RR_BB hr hu0 huw) hpt
  -- ∫ L = 2(∫_u^w Q − ∫_{u−c}^{w−c} Q) − 2(w − u)β ≥ 2c(Q(w − c) − Q(u)) − 2(w − u)β
  have hQc : Continuous (Q r) := continuous_Q hr
  have hLval : ∫ ω in u..w, L ω
      = 2 * ((∫ ω in u..w, Q r ω) - (∫ ω in (u - c)..(w - c), Q r ω)) - 2 * (w - u) * (c - Q r c) := by
    have iQ : IntervalIntegrable (fun ω => Q r ω) volume u w := hQc.intervalIntegrable _ _
    have iQs : IntervalIntegrable (fun ω => Q r (ω - c)) volume u w :=
      (hQc.comp (continuous_sub_right c)).intervalIntegrable _ _
    have e1 : ∫ ω in u..w, L ω = 2 * ((∫ ω in u..w, Q r ω) - (∫ ω in u..w, Q r (ω - c)))
        - 2 * (w - u) * (c - Q r c) := by
      simp only [hL]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (iQ.sub iQs)
        intervalIntegrable_const, intervalIntegral.integral_sub iQ iQs, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    rw [e1, intervalIntegral.integral_comp_sub_right (fun x => Q r x) c]
  have htele : (∫ ω in u..w, Q r ω) - (∫ ω in (u - c)..(w - c), Q r ω)
      = (∫ ω in (w - c)..w, Q r ω) - ∫ ω in (u - c)..u, Q r ω := by
    have i := fun x y => hQc.intervalIntegrable (μ := volume) x y
    have e1 := intervalIntegral.integral_add_adjacent_intervals (i (u - c) u) (i u w)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (i (u - c) (w - c)) (i (w - c) w)
    linarith
  have hlo : c * Q r (w - c) ≤ ∫ ω in (w - c)..w, Q r ω := by
    have := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => Q r (w - c)) volume (w - c) w)
      (hQc.intervalIntegrable (w - c) w) (fun ω hω => Q_mono hr hω.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hhi : ∫ ω in (u - c)..u, Q r ω ≤ c * Q r u := by
    have := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      (hQc.intervalIntegrable (u - c) u)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => Q r u) volume (u - c) u)
      (fun ω hω => Q_mono hr hω.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  -- Q(w − c) − Q(u) ≥ (Q a − Q Y) − (5 + c)
  have hQw : Q r a - Q r (w - c) ≤ 4 + c := by
    have := Q_lip hr (show w - c ≤ a by rw [hw]; linarith)
    rw [hw] at this ⊢; linarith
  have hQu : Q r u - Q r Y ≤ 1 := by
    have := Q_lip hr (show Y ≤ u by rw [hu]; linarith)
    rw [hu] at this ⊢; linarith
  have hwu : w - u ≤ a / 2 := by rw [hw, hu, hYdef]; linarith
  have hfinal : 2 * c * ((Q r a - Q r Y) - (5 + c)) - 2 * (a / 2) * (c / 8) ≤ 1 := by
    have h1 : 2 * (c * Q r (w - c) - c * Q r u) - 2 * (w - u) * (c - Q r c) ≤ 1 := by
      have := hLint.trans hEsplit
      rw [hLval, htele] at this
      have : 2 * (c * Q r (w - c) - c * Q r u)
          ≤ 2 * ((∫ ω in (w - c)..w, Q r ω) - ∫ ω in (u - c)..u, Q r ω) := by linarith
      linarith
    have h2 : 2 * (w - u) * (c - Q r c) ≤ 2 * (a / 2) * (c / 8) := by
      apply mul_le_mul (by linarith) hβ hβ0 (by positivity)
    have h3 : c * ((Q r a - Q r Y) - (5 + c)) ≤ c * Q r (w - c) - c * Q r u := by
      have : (Q r a - Q r Y) - (5 + c) ≤ Q r (w - c) - Q r u := by linarith
      nlinarith
    linarith
  -- conclude
  have hc5 : 0 < 2 * c := by linarith
  have : (Q r a - Q r Y) - (5 + c) ≤ (1 + a * c / 8) / (2 * c) := by
    rw [le_div_iff₀ hc5]; nlinarith
  have hdiv : (1 + a * c / 8) / (2 * c) = 1 / (2 * c) + a / 16 := by field_simp; ring
  have h12c : 1 / (2 * c) ≤ 5 / 4 := by rw [div_le_iff₀ hc5]; linarith
  rw [hdiv] at this
  rw [hYdef] at this ⊢
  have : a / 16 + 27 / 4 ≤ a / 8 := by linarith
  linarith

/-- case B, `c < 1/2`: `8a²J ≥ 1` (for `a ≥ 128`) -/
lemma caseB_lt_arith2 (ha : 128 ≤ a) {c β : ℝ} (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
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
  have hsm : 1 / (2 * a + 1) ≤ 1 / 257 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  -- `8a²J ≥ (C_B)(1 − 2δ)² + 15a²δ²` with `C_B ≥ 1 + 1/25 − 1/257`
  have hcsq : c ^ 2 = (1 - 2 * δ) ^ 2 / 4 := by rw [hcδ]; ring
  have hsq : 1 - 4 * δ ≤ (1 - 2 * δ) ^ 2 := by nlinarith [sq_nonneg δ]
  have hgoal : 1 ≤ 8 * a / (2 * a + 1) * c ^ 2 + 8 / 25 * c ^ 2
      + 4 * (a - 2) * (2 * a - 1) ^ 2 / a * δ ^ 2 := by
    have k1 : (1 - 1 / 257 + 2 / 25) * (1 - 4 * δ) / 1
        ≤ 8 * a / (2 * a + 1) * c ^ 2 + 8 / 25 * c ^ 2 := by
      rw [hcsq]
      have hC : 1 - 1 / 257 + 2 / 25 ≤ 8 * a / (2 * a + 1) / 4 + 2 / 25 := by linarith
      have hp : 0 ≤ (1 - 2 * δ) ^ 2 := sq_nonneg _
      have hq0 : 0 ≤ 1 - 4 * δ := by linarith
      have := mul_le_mul hC hsq hq0 (by positivity)
      have e : (8 * a / (2 * a + 1) / 4 + 2 / 25) * (1 - 2 * δ) ^ 2
          = 8 * a / (2 * a + 1) * ((1 - 2 * δ) ^ 2 / 4) + 8 / 25 * ((1 - 2 * δ) ^ 2 / 4) := by ring
      linarith
    have k2 : 15 * a ^ 2 * δ ^ 2 ≤ 4 * (a - 2) * (2 * a - 1) ^ 2 / a * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hHa (sq_nonneg δ)
    have k3 : 0 ≤ (a * δ - 1 / 128) ^ 2 := sq_nonneg _
    have k4 : 128 * δ ≤ a * δ := mul_le_mul_of_nonneg_right ha hδ0.le
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 8 * a ^ 2 by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- case C (`1/2 − c > c/(4a)`): Proposition G″ already gives `8a²J ≥ 1` (for `a ≥ 128`) -/
lemma caseC_arith2 (ha : 128 ≤ a) {c : ℝ} (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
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
      have : 1 / a ≤ 1 / 128 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      nlinarith
    have k5 : (1 - 1 / a) * (1 - 4 * δ) ≥ 1 - 1 / a - 4 * δ := by
      have : 0 ≤ 1 / a * (4 * δ) := by positivity
      nlinarith
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith


/-! ## The crude bound for a large half-red deficit -/

/-- **Proposition G″, crude form**: the bound of `prop_G3_lt` before the loss term
  `2(g + B_δ)(2δ − δ/a)` is absorbed; no condition on `δ = 1/2 − c` -/
theorem prop_G3_crude (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c : ℝ}
    (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8)
    (hext : ∀ ω ∈ Icc (2 * a * c) a, RRe (rd a μ q) (a / 2) ω ≤ BBe (rd a μ q) (a / 2) ω) :
    c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3)) + (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / a) ^ 2 / 2
      - 2 * ((1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s)
          + (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / 2 - c), (1 - q s))
        * (2 * (1 / 2 - c) - (1 / 2 - c) / a)
      ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hcore := bal_core3 hμ hq hρ ha (c := c) (v := 2 * c) (by linarith) hbal hY hβ hg
    (by have := div_le_div12 ha hc0.le; linarith) (by linarith)
  have hH := H_bound hμ hq (by linarith) (by linarith) hc2 hbal hext
  have hBc : 0 ≤ (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s)) :=
    mul_nonneg (by positivity) (mul_nonneg hk1 (intervalIntegral.integral_nonneg (by linarith)
      (fun s _ => by linarith [hq.le_one s])))
  have hg0 : 0 ≤ c * ((1 - 1 / a) * ∫ s in (2 * c)..(a / 2), q s) := by
    have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
    have h2c : 2 * c ≤ a / 2 := by
      have := Q_nonneg hr (show (0:ℝ) ≤ a / 2 by positivity); linarith
    exact mul_nonneg hc0.le (mul_nonneg hk1 (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s)))
  linarith

/-- the arithmetic of the crude bound: `δ = 1/2 − c ≥ 1/26` and a loss of at most `2/a` -/
lemma crude_arith (ha : 128 ≤ a) {c : ℝ} (hc : 2 / 5 ≤ c) (hδ : 1 / 26 ≤ 1 / 2 - c) :
    1 / (8 * a ^ 2) ≤ c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3))
      + (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / a) ^ 2 / 2
      - 2 * (2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / a) := by
  have ha0 : 0 < a := by linarith
  set δ := 1 / 2 - c with hδdef
  set w := 2 * δ - δ / a with hw
  have hδa : δ / a ≤ δ / 128 := div_le_div_of_nonneg_left (by linarith) (by norm_num) ha
  have hw1 : 3 / 40 ≤ w := by rw [hw]; linarith
  have h2a : 2 / a ≤ 1 / 64 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have hk : 1 / 200 ≤ (1 - 2 / a) * w / 2 - 2 * (2 / a) := by
    have : (63 / 64) * (3 / 40) ≤ (1 - 2 / a) * w :=
      mul_le_mul (by linarith) hw1 (by norm_num) (by linarith)
    linarith
  have hprod : 3 / 8000 ≤ w * ((1 - 2 / a) * w / 2 - 2 * (2 / a)) := by
    have := mul_le_mul hw1 hk (by norm_num) (by linarith)
    linarith
  have hsmall : 1 / (8 * a ^ 2) ≤ 3 / 8000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hc0 : 0 ≤ c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3)) := by positivity
  have e : (1 - 2 / a) * w ^ 2 / 2 - 2 * (2 / a) * w
      = w * ((1 - 2 / a) * w / 2 - 2 * (2 / a)) := by ring
  linarith

end Asym
