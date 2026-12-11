/-
  Asym.Gap.Inner — the inner one-dimensional problem (proof_a5_127_v2.md §9, §10.1).
  * the first term of Φ_Y in closed form (§9);
  * the case-3 inner bound  Y² − 4∫₀^Y P₋ + (2/a)∫₀^Y s (G₀ − G)₊ ≥ Y²/((a+1)(2a−1))  when P(Y) = 0,
    proved by a direct duality argument (no rearrangement needed).
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.LemmaB

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym

/-- `∫_c^Y (∫_s^Y f) ds = ∫_c^Y (t − c) f(t) dt` -/
lemma int_tail {f : ℝ → ℝ} (hf : ∀ u v, IntervalIntegrable f volume u v) (c Y : ℝ) :
    ∫ s in c..Y, (∫ t in s..Y, f t) = ∫ t in c..Y, (t - c) * f t := by
  have hAC : AbsolutelyContinuousOnInterval (fun s => ∫ t in Y..s, f t) c Y :=
    (hf c Y).absolutelyContinuousOnInterval_intervalIntegral (c := Y) (by simp)
  have hlip : LipschitzWith 1 (fun t : ℝ => t - c) :=
    LipschitzWith.of_dist_le_mul (fun u v => by simp [Real.dist_eq])
  have gAC : AbsolutelyContinuousOnInterval (fun t : ℝ => t - c) c Y :=
    hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hp := hAC.integral_mul_deriv_eq_deriv_mul gAC
  have hd : ∀ x, deriv (fun t : ℝ => t - c) x = 1 := fun x => by simp
  simp only [hd, mul_one, integral_same, zero_mul, sub_self, mul_zero, sub_zero, zero_sub] at hp
  have h1 : ∀ s, (∫ t in s..Y, f t) = -∫ t in Y..s, f t := fun s => integral_symm _ _
  simp_rw [h1]
  rw [intervalIntegral.integral_neg, hp]
  have hcongr : ∫ x in c..Y, deriv (fun s => ∫ t in Y..s, f t) x * (x - c)
      = ∫ x in c..Y, (x - c) * f x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hf c Y).ae_hasDerivAt_integral] with x hx hxI
    have hxI' : x ∈ uIcc c Y := uIoc_subset_uIcc hxI
    rw [(hx hxI' Y (by simp)).deriv]; ring
  rw [hcongr]; ring

lemma int_lin (α β u v : ℝ) : ∫ t in u..v, (α + β * t) = α * (v - u) + β * ((v ^ 2 - u ^ 2) / 2) := by
  rw [intervalIntegral.integral_add (f := fun _ => α) (g := fun t => β * t) intervalIntegrable_const
    ((continuous_const.mul continuous_id).intervalIntegrable u v), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

namespace Rel

variable {a : ℝ} (g : Rel)

lemma mul_sign_self (p : ℝ) : p * Real.sign p = |p| := by
  rcases lt_trichotomy p 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · subst h; simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- `∫₀^Y |P| G = P(Y)|P(Y)|/2` -/
lemma int_absP_G (ha : 1 ≤ a) (Y : ℝ) :
    ∫ s in (0:ℝ)..Y, |P a g s| * G a g s = P a g Y * |P a g Y| / 2 := by
  have hσG : ∀ u v, IntervalIntegrable (fun t => σ a g t * G a g t) volume u v := fun u v =>
    ii_of_bound (C := 1) ((σ_meas g ha).mul (G_meas g)) (fun t => by
      show |σ a g t * G a g t| ≤ 1
      rw [abs_mul]; exact mul_le_one₀ (σ_abs g t) (abs_nonneg _) (G_abs g ha t)) u v
  have hfun : (fun t => |P a g t|) = fun t => ∫ s in (0:ℝ)..t, σ a g s * G a g s :=
    funext (absP_eq g ha)
  have hAC1 : AbsolutelyContinuousOnInterval (fun t => |P a g t|) 0 Y := by
    rw [hfun]; exact (hσG 0 Y).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hAC2 : AbsolutelyContinuousOnInterval (P a g) 0 Y :=
    (ii_G g ha 0 Y).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hp := hAC1.integral_mul_deriv_eq_deriv_mul hAC2
  rw [P_zero, abs_zero, zero_mul, sub_zero] at hp
  have e1 : ∫ x in (0:ℝ)..Y, |P a g x| * deriv (P a g) x = ∫ x in (0:ℝ)..Y, |P a g x| * G a g x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ii_G g ha 0 Y).ae_hasDerivAt_integral] with x hx hxI
    rw [show deriv (P a g) x = G a g x from (hx (uIoc_subset_uIcc hxI) 0 (by simp)).deriv]
  have e2 : ∫ x in (0:ℝ)..Y, deriv (fun t => |P a g t|) x * P a g x
      = ∫ x in (0:ℝ)..Y, |P a g x| * G a g x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hσG 0 Y).ae_hasDerivAt_integral] with x hx hxI
    rw [hfun, (hx (uIoc_subset_uIcc hxI) 0 (by simp)).deriv, ← mul_sign_self]
    simp only [σ]; ring
  rw [e1, e2] at hp
  linarith

/-- §9: the first term of Φ_Y in closed form. -/
theorem first_term (ha : 1 ≤ a) (Y : ℝ) :
    ∫ s in (0:ℝ)..Y, 2 * (Y - s - P a g Y + P a g s) * (1 - G a g s * σ a g s)
      = Y ^ 2 - 2 * Y * P a g Y + P a g Y * |P a g Y|
        - 4 * ∫ s in (0:ℝ)..Y, max (-P a g s) 0 := by
  have hw := ii_w g ha
  have cP := continuous_P g ha
  have i1 : IntervalIntegrable (fun s => (Y - s) * (1 - G a g s * σ a g s)) volume 0 Y :=
    (hw 0 Y).continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  have i2 : IntervalIntegrable (fun s => P a g s * (1 - G a g s * σ a g s)) volume 0 Y :=
    (hw 0 Y).continuousOn_mul cP.continuousOn
  have i3 : IntervalIntegrable (fun s => |P a g s| * G a g s) volume 0 Y :=
    (ii_G g ha 0 Y).continuousOn_mul cP.abs.continuousOn
  have hsplit : ∫ s in (0:ℝ)..Y, 2 * (Y - s - P a g Y + P a g s) * (1 - G a g s * σ a g s)
      = 2 * (∫ s in (0:ℝ)..Y, (Y - s) * (1 - G a g s * σ a g s))
        - 2 * P a g Y * (∫ s in (0:ℝ)..Y, (1 - G a g s * σ a g s))
        + 2 * ∫ s in (0:ℝ)..Y, P a g s * (1 - G a g s * σ a g s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (i1.const_mul 2) ((hw 0 Y).const_mul _),
      ← intervalIntegral.integral_add ((i1.const_mul 2).sub ((hw 0 Y).const_mul _)) (i2.const_mul 2)]
    refine intervalIntegral.integral_congr (fun s _ => ?_); ring
  have hA : ∫ s in (0:ℝ)..Y, (1 - G a g s * σ a g s) = Y - |P a g Y| := mu_eq g ha Y
  have hB : ∫ s in (0:ℝ)..Y, (Y - s) * (1 - G a g s * σ a g s)
      = Y ^ 2 / 2 - ∫ s in (0:ℝ)..Y, |P a g s| := by
    rw [← int_mu g ha Y]
    have : ∀ s, mu a g s = s - |P a g s| := fun s => mu_eq g ha s
    simp_rw [this]
    rw [intervalIntegral.integral_sub intervalIntegrable_id (cP.abs.intervalIntegrable 0 Y),
      integral_id]; ring
  have hC : ∫ s in (0:ℝ)..Y, P a g s * (1 - G a g s * σ a g s)
      = (∫ s in (0:ℝ)..Y, P a g s) - P a g Y * |P a g Y| / 2 := by
    rw [← int_absP_G g ha Y, ← intervalIntegral.integral_sub (cP.intervalIntegrable 0 Y) i3]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [σ]; rw [← mul_sign_self]; ring
  have hD : ∫ s in (0:ℝ)..Y, max (-P a g s) 0
      = ((∫ s in (0:ℝ)..Y, |P a g s|) - ∫ s in (0:ℝ)..Y, P a g s) / 2 := by
    rw [← intervalIntegral.integral_sub (cP.abs.intervalIntegrable 0 Y) (cP.intervalIntegrable 0 Y),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    rcases le_total (P a g s) 0 with h | h
    · rw [max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_right (by linarith), abs_of_nonneg h]; ring
  rw [hsplit, hA, hB, hC, hD]; ring

/-- pointwise bound behind the case-3 dual argument -/
lemma dual_pt {a c t G : ℝ} (ha : 2 ≤ a) (ht : 0 ≤ t) (htc : t ≤ c) (hG1 : -1 ≤ G) :
    min (-4 * (c - t) + 4 * t / a ^ 2) (-4 * (c - t) * (1 - 2 / a))
      ≤ -4 * (c - t) * max (-G) 0 + 2 / a * t * max ((2 / a - 1) - G) 0 := by
  have ha0 : 0 < a := by linarith
  have h2a : 2 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have h2a0 : 0 < 2 / a := by positivity
  have hct : 0 ≤ c - t := by linarith
  have hq : 4 * t / a ^ 2 = 2 / a * t * (2 / a) := by field_simp; ring
  rcases le_total 0 G with h0 | h0
  · rw [max_eq_right (by linarith : -G ≤ 0), max_eq_right (by linarith : 2 / a - 1 - G ≤ 0)]
    refine (min_le_right _ _).trans ?_
    nlinarith [mul_nonneg hct (sub_nonneg.mpr h2a)]
  · rw [max_eq_left (by linarith : 0 ≤ -G)]
    rcases le_total (2 / a - 1) G with h1 | h1
    · rw [max_eq_right (by linarith : 2 / a - 1 - G ≤ 0)]
      refine (min_le_right _ _).trans ?_
      nlinarith
    · rw [max_eq_left (by linarith : 0 ≤ 2 / a - 1 - G)]
      rcases le_total (4 * (c - t)) (2 / a * t) with h2 | h2
      · refine (min_le_right _ _).trans ?_
        nlinarith
      · refine (min_le_left _ _).trans ?_
        rw [hq]; nlinarith

/-- **Case-3 inner bound** (§10.1): with `P(Y) = 0`,
`Y² − 4∫₀^Y P₋ + (2/a)∫₀^Y s (G₀ − G)₊ ≥ Y²/((a+1)(2a−1))`, `G₀ = −(1 − 2/a)`. -/
theorem inner3 (ha : 2 ≤ a) {Y : ℝ} (hY : 0 ≤ Y) (hPY : P a g Y = 0) :
    Y ^ 2 / ((a + 1) * (2 * a - 1)) ≤
      Y ^ 2 - 4 * (∫ s in (0:ℝ)..Y, max (-P a g s) 0)
        + 2 / a * ∫ s in (0:ℝ)..Y, s * max ((2 / a - 1) - G a g s) 0 := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hD : 0 < (a + 1) * (2 * a - 1) := by nlinarith
  set c := Y * a * (2 * a + 1) / (2 * ((a + 1) * (2 * a - 1))) with hc
  set x1 := 2 * a * c / (2 * a + 1) with hx1
  have hc0 : 0 ≤ c := by positivity
  have hcY : c ≤ Y := by
    rw [hc, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hY (show 0 ≤ 2 * a ^ 2 + a - 2 by nlinarith)]
  have hx10 : 0 ≤ x1 := by positivity
  have hx1c : x1 ≤ c := by
    rw [hx1, div_le_iff₀ (by positivity)]; nlinarith
  have cP := continuous_P g ha1
  set Gm : ℝ → ℝ := fun t => max (-G a g t) 0 with hGm
  set Gp : ℝ → ℝ := fun t => max (G a g t) 0 with hGp
  set pen : ℝ → ℝ := fun t => max ((2 / a - 1) - G a g t) 0 with hpen
  have mGm : Measurable Gm := (G_meas g).neg.max measurable_const
  have mGp : Measurable Gp := (G_meas g).max measurable_const
  have mpen : Measurable pen := (measurable_const.sub (G_meas g)).max measurable_const
  have bG := G_abs g ha1
  have iGm : ∀ u v, IntervalIntegrable Gm volume u v := fun u v => ii_of_bound (C := 1) mGm (fun t => by
    have := abs_le.mp (bG t)
    show |max (-G a g t) 0| ≤ 1
    rw [abs_le]; exact ⟨by linarith [le_max_right (-G a g t) 0], max_le (by linarith) (by norm_num)⟩) u v
  have iGp : ∀ u v, IntervalIntegrable Gp volume u v := fun u v => ii_of_bound (C := 1) mGp (fun t => by
    have := abs_le.mp (bG t)
    show |max (G a g t) 0| ≤ 1
    rw [abs_le]; exact ⟨by linarith [le_max_right (G a g t) 0], max_le (by linarith) (by norm_num)⟩) u v
  have ipen : ∀ u v, IntervalIntegrable pen volume u v := fun u v => ii_of_bound (C := 3) mpen (fun t => by
    have := abs_le.mp (bG t)
    have h2a : 2 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
    have h2a0 : 0 < 2 / a := by positivity
    show |max ((2 / a - 1) - G a g t) 0| ≤ 3
    rw [abs_le]; exact ⟨by linarith [le_max_right (2 / a - 1 - G a g t) 0], max_le (by linarith) (by norm_num)⟩) u v
  have itp : ∀ u v, IntervalIntegrable (fun t => t * pen t) volume u v := fun u v =>
    (ipen u v).continuousOn_mul continuous_id.continuousOn
  have iA : ∀ u v, IntervalIntegrable (fun t => (c - t) * Gm t) volume u v := fun u v =>
    (iGm u v).continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  have iB : ∀ u v, IntervalIntegrable (fun t => (t - c) * Gp t) volume u v := fun u v =>
    (iGp u v).continuousOn_mul (continuous_id.sub continuous_const).continuousOn
  have iPm : ∀ u v, IntervalIntegrable (fun s => max (-P a g s) 0) volume u v := fun u v =>
    (cP.neg.max continuous_const).intervalIntegrable u v
  -- P₋ ≤ A on [0,c], P₋ ≤ B on [c,Y]
  have hA : ∀ s, 0 ≤ s → max (-P a g s) 0 ≤ ∫ t in (0:ℝ)..s, Gm t := fun s hs => by
    refine max_le ?_ (intervalIntegral.integral_nonneg hs (fun t _ => le_max_right _ _))
    rw [show -P a g s = ∫ t in (0:ℝ)..s, -G a g t by simp [P, intervalIntegral.integral_neg]]
    exact intervalIntegral.integral_mono_on hs (ii_G g ha1 0 s).neg (iGm 0 s)
      (fun t _ => le_max_left _ _)
  have hB : ∀ s, s ≤ Y → max (-P a g s) 0 ≤ ∫ t in s..Y, Gp t := fun s hs => by
    refine max_le ?_ (intervalIntegral.integral_nonneg hs (fun t _ => le_max_right _ _))
    have : -P a g s = ∫ t in s..Y, G a g t := by rw [← P_sub g ha1, hPY]; ring
    rw [this]
    exact intervalIntegral.integral_mono_on hs (ii_G g ha1 s Y) (iGp s Y) (fun t _ => le_max_left _ _)
  have hPm : (∫ s in (0:ℝ)..Y, max (-P a g s) 0)
      ≤ (∫ t in (0:ℝ)..c, (c - t) * Gm t) + ∫ t in c..Y, (t - c) * Gp t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c) (iPm 0 c) (iPm c Y),
      ← int_prim iGm c, ← int_tail iGp c Y]
    have cA : Continuous (fun s => ∫ t in (0:ℝ)..s, Gm t) :=
      intervalIntegral.continuous_primitive (fun u v => iGm u v) 0
    have cB : Continuous (fun s => ∫ t in s..Y, Gp t) := by
      have : (fun s => ∫ t in s..Y, Gp t) = fun s => -∫ t in Y..s, Gp t :=
        funext (fun s => integral_symm _ _)
      rw [this]; exact (intervalIntegral.continuous_primitive (fun u v => iGp u v) Y).neg
    gcongr ?_ + ?_
    · exact intervalIntegral.integral_mono_on hc0 (iPm 0 c) (cA.intervalIntegrable 0 c)
        (fun s hs => hA s hs.1)
    · exact intervalIntegral.integral_mono_on hcY (iPm c Y) (cB.intervalIntegrable c Y)
        (fun s hs => hB s hs.2)
  -- pointwise lower bounds, piece by piece
  set L1 : ℝ → ℝ := fun t => -4 * (c - t) + 4 * t / a ^ 2 with hL1
  set L2 : ℝ → ℝ := fun t => -4 * (c - t) * (1 - 2 / a) with hL2
  have iq1 : ∀ u v, IntervalIntegrable (fun t => -4 * ((c - t) * Gm t) + 2 / a * (t * pen t)) volume u v :=
    fun u v => ((iA u v).const_mul (-4)).add ((itp u v).const_mul _)
  have iq2 : ∀ u v, IntervalIntegrable (fun t => -4 * ((t - c) * Gp t) + 2 / a * (t * pen t)) volume u v :=
    fun u v => ((iB u v).const_mul (-4)).add ((itp u v).const_mul _)
  have p1 : (∫ t in (0:ℝ)..x1, L1 t) ≤ ∫ t in (0:ℝ)..x1, (-4 * ((c - t) * Gm t) + 2 / a * (t * pen t)) := by
    refine intervalIntegral.integral_mono_on hx10 ((by fun_prop : Continuous L1).intervalIntegrable _ _)
      (iq1 _ _) (fun t ht => ?_)
    have hb := abs_le.mp (bG t)
    have := dual_pt (c := c) ha ht.1 (ht.2.trans hx1c) hb.1
    have hle : L1 t ≤ L2 t := by
      simp only [hL1, hL2]
      have h0 : t * (2 * a + 1) ≤ 2 * a * c := by rw [← le_div_iff₀ (by positivity)]; exact ht.2
      have h' : 4 * t / a ^ 2 - 4 * (c - t) * (2 / a) = 4 / a ^ 2 * (t * (2 * a + 1) - 2 * a * c) := by
        field_simp; ring
      have : 4 / a ^ 2 * (t * (2 * a + 1) - 2 * a * c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      nlinarith
    rw [min_eq_left hle] at this
    calc L1 t ≤ _ := this
      _ = _ := by simp only [hGm, hpen]; ring
  have p2 : (∫ t in x1..c, L2 t) ≤ ∫ t in x1..c, (-4 * ((c - t) * Gm t) + 2 / a * (t * pen t)) := by
    refine intervalIntegral.integral_mono_on hx1c ((by fun_prop : Continuous L2).intervalIntegrable _ _)
      (iq1 _ _) (fun t ht => ?_)
    have hb := abs_le.mp (bG t)
    have := dual_pt (c := c) ha (hx10.trans ht.1) ht.2 hb.1
    have hle : L2 t ≤ L1 t := by
      simp only [hL1, hL2]
      have h0 : 2 * a * c ≤ t * (2 * a + 1) := by rw [← div_le_iff₀ (by positivity)]; exact ht.1
      have h' : 4 * t / a ^ 2 - 4 * (c - t) * (2 / a) = 4 / a ^ 2 * (t * (2 * a + 1) - 2 * a * c) := by
        field_simp; ring
      have : 0 ≤ 4 / a ^ 2 * (t * (2 * a + 1) - 2 * a * c) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    rw [min_eq_right hle] at this
    calc L2 t ≤ _ := this
      _ = _ := by simp only [hGm, hpen]; ring
  have p3 : (∫ t in c..Y, -4 * (t - c)) ≤ ∫ t in c..Y, (-4 * ((t - c) * Gp t) + 2 / a * (t * pen t)) := by
    refine intervalIntegral.integral_mono_on hcY ((by fun_prop : Continuous (fun t : ℝ => -4 * (t - c))).intervalIntegrable _ _)
      (iq2 _ _) (fun t ht => ?_)
    have hb := abs_le.mp (bG t)
    have h1 : Gp t ≤ 1 := max_le hb.2 (by norm_num)
    have h2 : 0 ≤ t * pen t := mul_nonneg (hc0.trans ht.1) (le_max_right _ _)
    have h3 : 0 ≤ t - c := by linarith [ht.1]
    have : 0 ≤ 2 / a * (t * pen t) := mul_nonneg (by positivity) h2
    nlinarith
  have hpen3 : (∫ s in (0:ℝ)..Y, s * pen s)
      = (∫ s in (0:ℝ)..x1, s * pen s) + (∫ s in x1..c, s * pen s) + ∫ s in c..Y, s * pen s := by
    rw [intervalIntegral.integral_add_adjacent_intervals (itp 0 x1) (itp x1 c),
      intervalIntegral.integral_add_adjacent_intervals (itp 0 c) (itp c Y)]
  have hGm2 : (∫ t in (0:ℝ)..c, (c - t) * Gm t)
      = (∫ t in (0:ℝ)..x1, (c - t) * Gm t) + ∫ t in x1..c, (c - t) * Gm t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (iA 0 x1) (iA x1 c)]
  have e1 : ∀ u v, (∫ t in u..v, (-4 * ((c - t) * Gm t) + 2 / a * (t * pen t)))
      = -4 * (∫ t in u..v, (c - t) * Gm t) + 2 / a * ∫ t in u..v, t * pen t := by
    intro u v
    rw [intervalIntegral.integral_add ((iA u v).const_mul _) ((itp u v).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have e2 : (∫ t in c..Y, (-4 * ((t - c) * Gp t) + 2 / a * (t * pen t)))
      = -4 * (∫ t in c..Y, (t - c) * Gp t) + 2 / a * ∫ t in c..Y, t * pen t := by
    rw [intervalIntegral.integral_add ((iB c Y).const_mul _) ((itp c Y).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [e1] at p1 p2
  rw [e2] at p3
  -- explicit integrals
  have v1 : (∫ t in (0:ℝ)..x1, L1 t) = (-4 * c) * x1 + (4 + 4 / a ^ 2) * (x1 ^ 2 / 2) := by
    have : (fun t => L1 t) = fun t => (-4 * c) + (4 + 4 / a ^ 2) * t := by
      funext t; simp only [hL1]; ring
    rw [this, int_lin]; ring
  have v2 : (∫ t in x1..c, L2 t) = (-4 * c * (1 - 2 / a)) * (c - x1)
      + (4 * (1 - 2 / a)) * ((c ^ 2 - x1 ^ 2) / 2) := by
    have : (fun t => L2 t) = fun t => (-4 * c * (1 - 2 / a)) + (4 * (1 - 2 / a)) * t := by
      funext t; simp only [hL2]; ring
    rw [this, int_lin]
  have v3 : (∫ t in c..Y, -4 * (t - c)) = (4 * c) * (Y - c) + (-4) * ((Y ^ 2 - c ^ 2) / 2) := by
    have : (fun t : ℝ => -4 * (t - c)) = fun t => (4 * c) + (-4) * t := by funext t; ring
    rw [this, int_lin]
  have key : Y ^ 2 / ((a + 1) * (2 * a - 1))
      = Y ^ 2 + ((-4 * c) * x1 + (4 + 4 / a ^ 2) * (x1 ^ 2 / 2))
        + ((-4 * c * (1 - 2 / a)) * (c - x1) + (4 * (1 - 2 / a)) * ((c ^ 2 - x1 ^ 2) / 2))
        + ((4 * c) * (Y - c) + (-4) * ((Y ^ 2 - c ^ 2) / 2)) := by
    have h1 : (2 * a + 1) ≠ 0 := by positivity
    have h3 : 2 * a - 1 ≠ 0 := by intro h; linarith
    have h4 : a + 1 ≠ 0 := by intro h; linarith
    have h5 : a ≠ 0 := ha0.ne'
    have h6 : a * 2 - 1 ≠ 0 := by intro h; linarith
    have hx : x1 = Y * a ^ 2 / ((a + 1) * (2 * a - 1)) := by rw [hx1, hc]; field_simp
    rw [hx, hc]; field_simp; ring
  rw [hpen3]
  nlinarith [hPm, p1, p2, p3, v1, v2, v3, key, hGm2]

end Rel

end Asym
