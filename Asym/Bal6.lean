/-
  Asym.Bal6 — Theorem G (SECOND_ORDER.md §6.3): for every real `a ≥ 32768` and every colouring,
      8a² J ≥ 1 − 1/(2a) − 1/a³.

  Lemma S is used once, at the scale `X = a` (distance `≤ 4√E ≤ 2/a`); Lemmas R and H exclude
  thresholds far from `1/2`; the balanced point is found by the intermediate value theorem; the
  far-red lemma gives the condition on the outer pairs; Proposition G′ and an exact minimisation
  over `δ = 1/2 − c` finish.
-/
import Asym.Bal5

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-! ## Small lemmas -/

lemma int_r_rev (hr : Col r) (ω b : ℝ) : ∫ ξ in (0:ℝ)..b, r (ω - ξ) = Q r ω - Q r (ω - b) := by
  have h := intervalIntegral.integral_comp_sub_left (fun x => r x) ω (a := 0) (b := b)
  simp only [sub_zero] at h
  rw [h]; exact (Q_sub hr (ω - b) ω).symm

/-- `∫₀^b r(ξ) r(ω − ξ) ≥ Q(b) + Q(ω) − Q(ω − b) − b` -/
lemma conv_ge_lin (hr : Col r) {ω b : ℝ} (hb : 0 ≤ b) :
    Q r b + (Q r ω - Q r (ω - b)) - b ≤ ∫ ξ in (0:ℝ)..b, r ξ * r (ω - ξ) := by
  have h1 : ∫ ξ in (0:ℝ)..b, (r ξ + r (ω - ξ) - 1) = Q r b + (Q r ω - Q r (ω - b)) - b := by
    rw [intervalIntegral.integral_sub ((ii_col hr 0 b).add (ii_rev hr ω 0 b)) intervalIntegrable_const,
      intervalIntegral.integral_add (ii_col hr 0 b) (ii_rev hr ω 0 b), int_r_rev hr,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    rfl
  rw [← h1]
  apply intervalIntegral.integral_mono_on hb
    (((ii_col hr 0 b).add (ii_rev hr ω 0 b)).sub intervalIntegrable_const) (ii_conv hr ω 0 b)
  intro ξ _
  have h0 := hr.le_one ξ
  have h1 := hr.le_one (ω - ξ)
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]

lemma E_le_J (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) :
    E a (rd a μ q) ≤ J a μ q ρ := by
  have h := J_ge_split hμ hq hρ ha (u := 0) (v := 1) le_rfl zero_le_one le_rfl
  simp only [intervalIntegral.integral_same, add_zero] at h
  exact h

/-! ## The far-red lemma and the outer-pair condition -/

/-- **Lemma F**: little red mass of `r` on `(a/2, a]` -/
theorem far_red_small (hr : Col r) (ha : 200 ≤ a) {c : ℝ} (hc1 : 2 / 5 ≤ c) (hc2 : c ≤ 1 / 2)
    (hβ : c - Q r c ≤ c / 8) (hG : Q r (a / 2) ≤ c + 1) (hE : E a r ≤ 1) :
    Q r a - Q r (a / 2) ≤ a / 8 := by
  have ha0 : 0 < a := by linarith
  set Y := a / 2 with hYdef
  set u := Y + 1 with hu
  set w := a - 6 with hw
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
    -- BB ≥ 3 ≥ L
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
    have hBB3 : 3 ≤ BB r ω := by
      have : 2 * Y - ω ≥ 6 := by linarith [hω.2]
      unfold BB at hBBh ⊢
      linarith
    have hL3 : L ω ≤ 3 := by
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
  -- Q(w − c) − Q(u) ≥ (Q a − Q Y) − 8
  have hQw : Q r a - Q r (w - c) ≤ 6 + c := by
    have := Q_lip hr (show w - c ≤ a by rw [hw]; linarith)
    rw [hw] at this ⊢; linarith
  have hQu : Q r u - Q r Y ≤ 1 := by
    have := Q_lip hr (show Y ≤ u by rw [hu]; linarith)
    rw [hu] at this ⊢; linarith
  have hwu : w - u ≤ a / 2 := by rw [hw, hu, hYdef]; linarith
  have hfinal : 2 * c * ((Q r a - Q r Y) - (7 + c)) - 2 * (a / 2) * (c / 8) ≤ 1 := by
    have h1 : 2 * (c * Q r (w - c) - c * Q r u) - 2 * (w - u) * (c - Q r c) ≤ 1 := by
      have := hLint.trans hEsplit
      rw [hLval, htele] at this
      have : 2 * (c * Q r (w - c) - c * Q r u)
          ≤ 2 * ((∫ ω in (w - c)..w, Q r ω) - ∫ ω in (u - c)..u, Q r ω) := by linarith
      linarith
    have h2 : 2 * (w - u) * (c - Q r c) ≤ 2 * (a / 2) * (c / 8) := by
      apply mul_le_mul (by linarith) hβ hβ0 (by positivity)
    have h3 : c * ((Q r a - Q r Y) - (7 + c)) ≤ c * Q r (w - c) - c * Q r u := by
      have : (Q r a - Q r Y) - (7 + c) ≤ Q r (w - c) - Q r u := by linarith
      nlinarith
    linarith
  -- conclude
  have hc5 : 0 < 2 * c := by linarith
  have : (Q r a - Q r Y) - (7 + c) ≤ (1 + a * c / 8) / (2 * c) := by
    rw [le_div_iff₀ hc5]; nlinarith
  have hdiv : (1 + a * c / 8) / (2 * c) = 1 / (2 * c) + a / 16 := by field_simp; ring
  have h12c : 1 / (2 * c) ≤ 5 / 4 := by rw [div_le_iff₀ hc5]; linarith
  rw [hdiv] at this
  rw [hYdef] at this ⊢
  have : a / 16 + 9 ≤ a / 8 := by linarith
  linarith

/-- the outer-pair condition of Proposition G′ (needed when `c < 1/2`) -/
theorem hext_of_far (hr : Col r) (ha : 40 ≤ a) {c : ℝ} (hc1 : 2 / 5 ≤ c) (hc2 : c ≤ 1 / 2)
    (hG : Q r (a / 2) ≤ c + 1) (hfar : Q r a - Q r (a / 2) ≤ a / 8) :
    ∀ ω ∈ Icc (2 * a * c) a, RRe r (a / 2) ω ≤ BBe r (a / 2) ω := by
  intro ω hω
  have ha0 : 0 < a := by linarith
  set Y := a / 2 with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hYω : Y ≤ ω := by rw [hYdef]; nlinarith [hω.1]
  have hω2Y : ω ≤ 2 * Y := by rw [hYdef]; linarith [hω.2]
  have hd : 3 * a / 10 ≤ ω - Y := by rw [hYdef]; nlinarith [hω.1]
  rw [RRe_eq hr hY0 hYω hω2Y]
  have hBe : BBe r Y ω = 2 * ∫ y in (0:ℝ)..(ω - Y), (1 - r y) * (1 - r (ω - y)) :=
    RRe_eq hr.compl hY0 hYω hω2Y
  rw [hBe]
  have hup : ∫ y in (0:ℝ)..(ω - Y), r y * r (ω - y) ≤ Q r (ω - Y) := by
    unfold Q
    apply intervalIntegral.integral_mono_on (by linarith) (ii_conv hr ω _ _) (ii_col hr _ _)
    intro y _
    have := hr.le_one (ω - y); have := hr.nonneg y
    nlinarith
  have hlo : (ω - Y) - Q r (ω - Y) - (Q r ω - Q r Y)
      ≤ ∫ y in (0:ℝ)..(ω - Y), (1 - r y) * (1 - r (ω - y)) := by
    have e : ∫ y in (0:ℝ)..(ω - Y), (1 - r y - r (ω - y))
        = (ω - Y) - Q r (ω - Y) - (Q r ω - Q r Y) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub (ii_col hr _ _))
        (ii_rev hr ω _ _), intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr _ _),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, int_r_rev hr, sub_sub_cancel]
      unfold Q; ring
    rw [← e]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((intervalIntegrable_const.sub (ii_col hr _ _)).sub (ii_rev hr ω _ _)) (ii_conv hr.compl ω _ _)
    intro y _
    have h2 := hr.nonneg y
    have h3 := hr.nonneg (ω - y)
    nlinarith [mul_nonneg h2 h3]
  have hQ1 : Q r (ω - Y) ≤ Q r Y := Q_mono hr (by linarith)
  have hQ2 : Q r ω - Q r Y ≤ Q r a - Q r Y := by linarith [Q_mono hr hω.2]
  have hQ0 : 0 ≤ Q r (ω - Y) := Q_nonneg hr (by linarith)
  rw [hYdef] at hQ1 hQ2 hfar hG
  nlinarith

/-! ## The final minimisation over `δ` -/

lemma final_arith (ha : 12 ≤ a) (δ : ℝ) :
    1 - 1 / (2 * a) - 1 / a ^ 3
      ≤ 8 * a ^ 2 * ((1 / 2 - δ) ^ 2 / (a * (2 * a + 1))
        + (1 - 2 / a) * (2 * δ - δ / a) ^ 2 / 2) := by
  have ha0 : 0 < a := by linarith
  have h2a : 0 < 2 * a + 1 := by linarith
  set C := 2 * a / (2 * a + 1) with hC
  set H := 4 * (a - 2) * (2 * a - 1) ^ 2 / a with hH
  set T := 1 - 1 / (2 * a) - 1 / a ^ 3 with hT
  have hR : 8 * a ^ 2 * ((1 / 2 - δ) ^ 2 / (a * (2 * a + 1)) + (1 - 2 / a) * (2 * δ - δ / a) ^ 2 / 2)
      = C * (1 - 2 * δ) ^ 2 + H * δ ^ 2 := by
    rw [hC, hH]; field_simp; ring
  rw [hR]
  have hC0 : 0 < C := by rw [hC]; positivity
  have hH0 : 0 < H := by
    rw [hH]; apply div_pos _ ha0
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos (by linarith) 2)
  have hkey : (C * (1 - 2 * δ) ^ 2 + H * δ ^ 2) * (4 * C + H)
      = ((4 * C + H) * δ - 2 * C) ^ 2 + C * H := by ring
  have hP : 0 ≤ 12 * a ^ 4 - 62 * a ^ 3 + 28 * a ^ 2 + 20 * a - 8 := by
    have : 0 ≤ a ^ 3 * (12 * a - 62) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hCTH : (C - T) * H - 4 * C * T = (12 * a ^ 4 - 62 * a ^ 3 + 28 * a ^ 2 + 20 * a - 8)
      / (a ^ 4 * (2 * a + 1)) := by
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
