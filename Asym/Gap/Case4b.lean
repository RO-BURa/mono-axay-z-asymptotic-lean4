/-
  Asym.Gap.Case4b — case 4b of proof_a5_127_v2.md (§7, §10.2): the last zero `y` lies
  below `ε²` and `ρ = P(ε²) < ε²/3`. The inner bound is done by the same dual argument as
  case 3 (no rearrangement): `F ≥ (ε² − ρ)²/((a+1)(2a−1)) + 4aρ'²/(2a+1) ≥ F*`.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Case3b

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym

namespace Rel

variable {a : ℝ}

/-- the tail beyond `ε²` when the last zero is at most `ε²` -/
lemma tail4_t (ha : 1 ≤ a) {g : Rel} (hf : FOCae a g) {y : ℝ} (hy : IsLastZero a g y)
    (hyL : y ≤ (1 / a) ^ 2) : ∀ᵐ t, (1 / a) ^ 2 < t → t ≤ 1 / a → g.g0 (a * t) = -1 := by
  have ha0 : 0 < a := by linarith
  filter_upwards [ae_scale (ne_of_gt ha0) hf.2] with t ht hLt htε
  have e1 : a * (1 / a) ^ 2 = 1 / a := by field_simp
  have hx1 : 1 / a < a * t := by nlinarith
  have hd : d0 a g (a * t) = P a g t := by
    unfold d0; rw [if_neg (not_le.2 hx1)]
    simp only [zero_add]; congr 1; field_simp
  have hP : 0 < P a g t := hy.2.2.2 t (by linarith) htε
  have hat : a * t ≤ 1 := by
    calc a * t ≤ a * (1 / a) := by gcongr
      _ = 1 := by field_simp
  have := ht (by nlinarith [hy.1]) hat (by rw [hd]; exact hP.ne')
  rw [this, hd, Real.sign_of_pos hP]

lemma tail4_x (ha : 1 ≤ a) {g : Rel} (hf : FOCae a g) {y : ℝ} (hy : IsLastZero a g y)
    (hyL : y ≤ (1 / a) ^ 2) : ∀ᵐ u, a * (1 / a) ^ 2 < u → u ≤ 1 → g.g0 u = -1 := by
  have ha0 : 0 < a := by linarith
  filter_upwards [hf.2] with u hu h1 h2
  have e1 : a * (1 / a) ^ 2 = 1 / a := by field_simp
  have hx1 : 1 / a < u := by linarith
  have hd : d0 a g u = P a g (u / a) := by
    unfold d0; rw [if_neg (not_le.2 hx1), zero_add]
  have hyt : y < u / a := by
    rw [lt_div_iff₀ ha0]
    have : y * a ≤ (1 / a) ^ 2 * a := mul_le_mul_of_nonneg_right hyL ha0.le
    nlinarith
  have htε : u / a ≤ 1 / a := div_le_div_of_nonneg_right h2 ha0.le
  have hP := hy.2.2.2 _ hyt htε
  have h0 : (0:ℝ) ≤ u := by have : (0:ℝ) < 1 / a := by positivity
                            linarith
  have := hu h0 h2 (by rw [hd]; exact hP.ne')
  rw [this, hd, Real.sign_of_pos hP]

/-- **the bound on `E` in case 4b** (§7): `E ≤ (ε² + 2ρ)/(2 − ε)` -/
theorem E_bound4 (ha : 5 ≤ a) {g : Rel} (hf : FOCae a g) {y : ℝ} (hy : IsLastZero a g y)
    (hyL : y ≤ (1 / a) ^ 2) (hρ : 3 * P a g ((1 / a) ^ 2) < (1 / a) ^ 2)
    (htail : ∀ᵐ u, a * (1 / a) ^ 2 < u → u ≤ 1 → g.g0 u = -1) :
    (∫ x in ((1 / a) ^ 2)..(1 / a), (1 - g.g0 x) / 2)
      ≤ ((1 / a) ^ 2 + 2 * P a g ((1 / a) ^ 2)) / (2 - 1 / a) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = 1 / a := ⟨_, rfl⟩
  rw [← he] at hyL hρ htail ⊢
  set ρ := P a g (e ^ 2) with hρdef
  have he0 : 0 < e := by rw [he]; positivity
  have he5 : e ≤ 1 / 5 := by rw [he]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have hae : a * e = 1 := by rw [he]; field_simp
  have hee : e ^ 2 ≤ e := by nlinarith
  have hρ0 : 0 ≤ ρ := by
    rcases eq_or_lt_of_le hyL with h | h
    · rw [hρdef, ← h, hy.2.2.1]
    · exact (hy.2.2.2 _ h (by rw [← he]; exact hee)).le
  have h2e : 0 < 2 - e := by linarith
  set z1 := (e ^ 2 + 2 * ρ) / (2 - e) with hz1
  have hz10 : 0 ≤ z1 := div_nonneg (by positivity) h2e.le
  have hz1e : z1 * (2 - e) = e ^ 2 + 2 * ρ := by rw [hz1]; field_simp
  set c := max (e ^ 2) (e - z1) with hc
  have hc1 : e ^ 2 ≤ c := le_max_left _ _
  have hc2 : c ≤ e := max_le hee (by linarith)
  have hce : e - c ≤ z1 := by linarith [le_max_right (e ^ 2) (e - z1)]
  have iw : ∀ u v, IntervalIntegrable (fun x => (1 - g.g0 x) / 2) volume u v := fun u v =>
    ((intervalIntegrable_const).sub (ii_g0 g u v)).div_const 2
  -- below `c` the weight vanishes
  have hzero : (∫ x in (e ^ 2)..c, (1 - g.g0 x) / 2) = 0 := by
    rw [show (0:ℝ) = ∫ x in (e ^ 2)..c, (0:ℝ) by simp]
    refine integral_congr_ae ?_
    filter_upwards [hf.2, measure_eq_zero_iff_ae_notMem.mp (measure_singleton c)] with x hx hxc' hxI
    rw [uIoc_of_le hc1] at hxI
    have hx0 : e ^ 2 < x := hxI.1
    have hxc : x < c := lt_of_le_of_ne hxI.2 hxc'
    have hxz : x < e - z1 := by
      rcases lt_max_iff.mp hxc with h | h
      · linarith
      · exact h
    have hxe : x ≤ e := by linarith
    have hxa : x ≤ 1 / a := by rw [← he]; exact hxe
    have hk := k_tail ha1 htail hx0.le hxa
    rw [← he] at hk
    have hd : d0 a g x = k a g x + P a g (x * e) := by
      unfold d0; rw [if_pos hxa, he, div_eq_mul_one_div]
    set t := x * e with ht
    have ht0 : 0 ≤ t := mul_nonneg (by linarith [sq_nonneg e]) he0.le
    have hte : t = e ^ 2 - (e - x) * e := by rw [ht]; ring
    have l1 := abs_le.mp (P_lip g ha1 (e ^ 2) (e - x))
    have l2 := abs_le.mp (P_lip g ha1 (e ^ 2) t)
    have hze : 0 ≤ (e - x) * e := mul_nonneg (by linarith) he0.le
    rw [show t - e ^ 2 = -((e - x) * e) by rw [hte]; ring, abs_neg,
      abs_of_nonneg hze] at l2
    have hdneg : d0 a g x < 0 := by
      rw [hd, hk]
      rcases le_total (e - x) (e ^ 2) with hz | hz
      · rw [abs_of_nonpos (by linarith : e - x - e ^ 2 ≤ 0)] at l1
        have : (e - x) * (2 - e) > e ^ 2 + 2 * ρ := by
          have := mul_lt_mul_of_pos_right (show z1 < e - x by linarith) h2e
          linarith
        nlinarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ e - x - e ^ 2)] at l1
        have l3 := abs_le.mp (P_lip g ha1 0 t)
        rw [P_zero, sub_zero, sub_zero, abs_of_nonneg ht0] at l3
        have l4 := abs_le.mp (P_lip g ha1 y t)
        rw [hy.2.2.1, sub_zero] at l4
        have hy0 := hy.1
        have hPt : 2 * P a g t < 2 * (e ^ 2 - ρ) := by
          rcases le_total t y with hty | hty
          · rw [abs_of_nonpos (by linarith : t - y ≤ 0)] at l4
            linarith
          · rw [abs_of_nonneg (by linarith : 0 ≤ t - y)] at l4
            linarith
        linarith
    have := hx (by linarith [sq_nonneg e]) (hxe.trans (by linarith)) hdneg.ne
    rw [Real.sign_of_neg hdneg] at this
    rw [this]; norm_num
  have hrest : (∫ x in c..e, (1 - g.g0 x) / 2) ≤ e - c := by
    have := integral_mono_on hc2 (iw c e) (intervalIntegrable_const (c := (1:ℝ)))
      (fun x _ => by have := (abs_le.mp (g.b0 x)).1; linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    exact this
  rw [← integral_add_adjacent_intervals (iw (e ^ 2) c) (iw c e), hzero, zero_add]
  linarith

/-- `G = −1` on `[0, Y/a]` from the first-order conditions, with `P(Y) ≥ 0` (§7) -/
theorem inner_G4 (ha : 5 ≤ a) {g : Rel} (hf : FOCae a g) {y : ℝ} (hy0 : 0 ≤ y) (hyε' : y ≤ 1 / a)
    (hy1 : (1 / a) ^ 2 ≤ y) (hyε : y * (1 + 1 / a) ≤ 1 / a)
    (htail : ∀ᵐ u, a * y < u → u ≤ 1 → g.g0 u = -1)
    (hg1 : ∀ s, y < s → s ≤ 1 / a → g.g1 s = 1)
    (hκ : 0 < P a g y + 2 * (1 / a) ^ 2 - y * (1 + 2 * (1 / a))
      - 4 * (1 / a) * (∫ x in y..(1 / a), (1 - g.g0 x) / 2) - y * (1 / a) ^ 2) :
    ∀ᵐ s, 0 ≤ s → s ≤ y / a → G a g s = -1 := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set E := ∫ x in y..(1 / a), (1 - g.g0 x) / 2 with hE
  set e := 1 / a with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by rw [he, div_le_one ha0]; exact ha1
  have hae : a * e = 1 := by rw [he]; field_simp
  have hEg : ∫ x in y..e, g.g0 x = (e - y) - 2 * E := by
    have : E = ((e - y) - ∫ x in y..e, g.g0 x) / 2 := by
      rw [hE, intervalIntegral.integral_div,
        intervalIntegral.integral_sub intervalIntegrable_const (ii_g0 g y e)]
      simp
    linarith
  have hGint : ∫ s in y..e, G a g s = e * ((e - y) - 2 * E) + (1 - e) * (e - y) := by
    have : ∫ s in y..e, G a g s = ∫ s in y..e, (g.g0 s * e + (1 - e)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
      rw [uIoc_of_le hyε'] at hs
      unfold G; rw [hg1 s hs.1 hs.2, he]; ring
    rw [this, intervalIntegral.integral_add ((ii_g0 g y e).mul_const e) intervalIntegrable_const,
      intervalIntegral.integral_mul_const, hEg]
    simp; ring
  filter_upwards [hf.1, hf.2] with x h1 h2 hx0 hxy
  have hxye : x ≤ y * e := by rw [he]; rw [div_eq_mul_one_div] at hxy; exact hxy
  have hxe : x ≤ e := by nlinarith
  have hax : a * x ≤ y := by
    have := mul_le_mul_of_nonneg_left hxye ha0.le
    nlinarith
  have hey : e ≤ a * y := by
    have := mul_le_mul_of_nonneg_left hy1 ha0.le
    nlinarith
  have hay : a * y ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hyε' ha0.le
    nlinarith
  have hyx : y ≤ e - x := by nlinarith
  -- `P(ε − x)`
  have hPe : P a g (e - x) ≥ P a g y + e * ((e - y) - 2 * E) + (1 - e) * (e - y) - x := by
    have h := P_sub g ha1 y (e - x)
    have hsplit := integral_add_adjacent_intervals (ii_G g ha1 y (e - x)) (ii_G g ha1 (e - x) e)
    have hup : ∫ s in (e - x)..e, G a g s ≤ x := by
      have := integral_mono_on (by linarith) (ii_G g ha1 (e - x) e)
        (intervalIntegrable_const (c := (1:ℝ))) (fun s _ => (abs_le.mp (G_abs g ha1 s)).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
      linarith
    linarith
  -- `∫_{ax}^1 g0`
  have hint : ∫ u in (a * x)..1, g.g0 u
      ≥ -(y - a * x) + ((e - y) - 2 * E) - (a * y - e) - (1 - a * y) := by
    have i := ii_g0 g
    rw [← integral_add_adjacent_intervals (i (a * x) y) (i y 1),
      ← integral_add_adjacent_intervals (i y e) (i e 1),
      ← integral_add_adjacent_intervals (i e (a * y)) (i (a * y) 1),
      int_tail_g0 htail le_rfl hay, hEg]
    have := int_g0_ge g hax
    have := int_g0_ge g hey
    linarith
  have hk : k a g x ≥ P a g y + 2 * e ^ 2 - y * (1 + 2 * e) - 4 * e * E := by
    have hk' : k a g x = P a g (e - x) + e * ∫ u in (a * x)..1, g.g0 u := rfl
    rw [hk']
    have hm := mul_le_mul_of_nonneg_left hint he0.le
    have e3 : e * (a * x) = x := by linear_combination x * hae
    have e4 : e * (a * y) = y := by linear_combination y * hae
    nlinarith
  have hPx : -(y * e ^ 2) ≤ P a g (x / a) := by
    have := absP_le g ha1 (x / a)
    have hxa : x / a = x * e := by rw [he]; ring
    rw [hxa, abs_of_nonneg (mul_nonneg hx0 he0.le)] at this
    rw [hxa]
    have := neg_abs_le (P a g (x * e))
    have : x * e ≤ y * e * e := mul_le_mul_of_nonneg_right hxye he0.le
    nlinarith
  have hkpos : 0 < k a g x := by nlinarith [mul_nonneg hy0 (sq_nonneg e)]
  have hd : 0 < d0 a g x := by
    unfold d0; rw [if_pos (show x ≤ 1 / a from hxe)]; linarith
  have hg1x := h1 hx0 hxe hkpos.ne'
  have hg0x := h2 hx0 (hxe.trans he1) hd.ne'
  rw [Real.sign_of_pos hkpos] at hg1x
  rw [Real.sign_of_pos hd] at hg0x
  unfold G; rw [hg1x, hg0x]; field_simp; ring



/-- the case-3 inner bound with `P(Y) ≥ 0` in place of `P(Y) = 0`:
`Y² − 4∫₀^Y P₋ + (2/a)∫₀^Y s (G₀ − G)₊ ≥ Y²/((a+1)(2a−1))`, `G₀ = −(1 − 2/a)`. -/
theorem inner3_ge (g : Rel) (ha : 2 ≤ a) {Y : ℝ} (hY : 0 ≤ Y) (hPY : 0 ≤ P a g Y) :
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
    have : -P a g s ≤ ∫ t in s..Y, G a g t := by rw [← P_sub g ha1]; linarith
    exact this.trans (intervalIntegral.integral_mono_on hs (ii_G g ha1 s Y) (iGp s Y)
      (fun t _ => le_max_left _ _))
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

/-- **the coupling term in case 4b** (§10.2): with `G = −1` on `[0, ε³]` and `0 ≤ r ≤ ε³`,
`r ≤ P(ε²)`, the last term of `Φ_Y` (`Y = ε²`) is at least `a r²/(2a+1)`. -/
theorem coupling4 (ha : 2 ≤ a) {g : Rel}
    (hG : ∀ᵐ s, 0 ≤ s → s ≤ (1 / a) ^ 2 / a → G a g s = -1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ (1 / a) ^ 2 / a) (hr2 : r ≤ P a g ((1 / a) ^ 2)) :
    a * r ^ 2 / (2 * a + 1) ≤ ∫ t in ((1 / a) ^ 2 / a)..((1 / a) ^ 2), min (max (P a g t) 0)
        (min (1 / a - a * t) ((1 / a) ^ 2) - P a g (min (1 / a - a * t) ((1 / a) ^ 2))) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have cP := continuous_P g ha1
  obtain ⟨e, he⟩ : ∃ e, e = 1 / a := ⟨_, rfl⟩
  rw [← he] at hG hr1 hr2 ⊢
  have he0 : 0 < e := by rw [he]; positivity
  have hae : a * e = 1 := by rw [he]; field_simp
  have he2 : e ≤ 1 / 2 := by rw [he]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have hq : e ^ 2 / a = e ^ 3 := by rw [he]; field_simp
  rw [hq] at hG hr1 ⊢
  set L := e ^ 2 with hL
  have haL : a * L = e := by rw [hL]; linear_combination e * hae
  have hae3 : a * e ^ 3 = L := by rw [hL]; linear_combination e ^ 2 * hae
  have hPin : ∀ z, 0 ≤ z → z ≤ e ^ 3 → P a g z = -z := fun z h0 h1 => P_inner hG h0 h1
  set f : ℝ → ℝ := fun t => min (max (P a g t) 0) (min (e - a * t) L - P a g (min (e - a * t) L))
    with hf
  have cf : Continuous f := by
    simp only [hf]
    exact (cP.max continuous_const).min ((continuous_const.sub (continuous_const.mul continuous_id)).min
      continuous_const |>.sub (cP.comp ((continuous_const.sub (continuous_const.mul continuous_id)).min
      continuous_const)))
  have hD : 0 < 2 * a + 1 := by linarith
  set tc := L - r / (2 * a + 1) with htc
  have hq1 : e ^ 3 ≤ L - r := by
    have : e ^ 3 ≤ L / 2 := by rw [hL]; nlinarith [sq_nonneg e]
    linarith
  have hrc : r / (2 * a + 1) ≤ r := div_le_self hr0 (by linarith)
  have hrc0 : 0 ≤ r / (2 * a + 1) := div_nonneg hr0 hD.le
  have h1 : L - r ≤ tc := by linarith
  have h2 : tc ≤ L := by linarith
  -- `P t ≥ r − (L − t)` for `t ≤ L`
  have hPt : ∀ t, t ≤ L → r - (L - t) ≤ P a g t := fun t ht => by
    have := abs_le.mp (P_lip g ha1 L t)
    rw [abs_of_nonpos (by linarith : t - L ≤ 0)] at this
    linarith
  -- pointwise bounds
  have hz : ∀ t, L - r ≤ t → t ≤ L → 0 ≤ e - a * t ∧ e - a * t ≤ a * r := fun t h1 h2 => by
    constructor
    · nlinarith
    · nlinarith
  have hzL : a * r ≤ L := by
    have := mul_le_mul_of_nonneg_left hr1 ha0.le; linarith
  have p0 : 0 ≤ ∫ t in (e ^ 3)..(L - r), f t := by
    refine integral_nonneg hq1 (fun t ht => le_min (le_max_right _ _) ?_)
    have hw : 0 ≤ min (e - a * t) L := by
      refine le_min ?_ (by positivity)
      have : a * t ≤ a * L := mul_le_mul_of_nonneg_left (by linarith [ht.2, hr0]) ha0.le
      linarith
    have := absP_le g ha1 (min (e - a * t) L)
    rw [abs_of_nonneg hw] at this
    linarith [le_abs_self (P a g (min (e - a * t) L))]
  have p1 : (∫ t in (L - r)..tc, (r - L + t)) ≤ ∫ t in (L - r)..tc, f t := by
    refine integral_mono_on h1 ((by fun_prop : Continuous (fun t : ℝ => r - L + t)).intervalIntegrable _ _)
      (cf.intervalIntegrable _ _) (fun t ht => ?_)
    obtain ⟨hz0, hz1⟩ := hz t ht.1 (ht.2.trans h2)
    have hmin : min (e - a * t) L = e - a * t := min_eq_left (hz1.trans hzL)
    simp only [hf, hmin]
    refine le_min ((show r - L + t ≤ P a g t by linarith [hPt t (ht.2.trans h2)]).trans (le_max_left _ _)) ?_
    have hzc : a * r ≤ (e - a * t) * (2 * a + 1) := by
      have : r / (2 * a + 1) ≤ L - t := by linarith [ht.2]
      have h3 := (div_le_iff₀ hD).mp this
      nlinarith
    rcases le_total (e - a * t) (e ^ 3) with hz3 | hz3
    · rw [hPin _ hz0 hz3]
      -- `r − (L − t) ≤ 2z` with `L − t = e z`
      have hLt : L - t = e * (e - a * t) := by
        rw [hL]; linear_combination t * hae
      nlinarith
    · have := abs_le.mp (P_lip g ha1 (e ^ 3) (e - a * t))
      rw [hPin _ (by positivity) le_rfl, abs_of_nonneg (by linarith)] at this
      have : 0 ≤ L - t := by linarith [ht.2]
      linarith
  have p2 : (∫ t in tc..L, 2 * (e - a * t)) ≤ ∫ t in tc..L, f t := by
    refine integral_mono_on h2 ((by fun_prop : Continuous (fun t : ℝ => 2 * (e - a * t))).intervalIntegrable _ _)
      (cf.intervalIntegrable _ _) (fun t ht => ?_)
    obtain ⟨hz0, hz1⟩ := hz t (h1.trans ht.1) ht.2
    have hmin : min (e - a * t) L = e - a * t := min_eq_left (hz1.trans hzL)
    simp only [hf, hmin]
    have hzc : (e - a * t) * (2 * a + 1) ≤ a * r := by
      have : L - t ≤ r / (2 * a + 1) := by linarith [ht.1]
      have h3 := (le_div_iff₀ hD).mp this
      nlinarith
    have hz3 : e - a * t ≤ e ^ 3 := by
      have : (e - a * t) * 2 ≤ a * r * e := by nlinarith
      have : a * r * e = r := by linear_combination r * hae
      nlinarith
    rw [hPin _ hz0 hz3]
    refine le_min ?_ (by linarith)
    have hLt : L - t = e * (e - a * t) := by
      rw [hL]; linear_combination t * hae
    have := hPt t ht.2
    refine le_trans ?_ (le_max_left _ _)
    nlinarith
  have hsplit : (∫ t in (e ^ 3)..L, f t)
      = (∫ t in (e ^ 3)..(L - r), f t) + (∫ t in (L - r)..tc, f t) + ∫ t in tc..L, f t := by
    rw [integral_add_adjacent_intervals (cf.intervalIntegrable _ _) (cf.intervalIntegrable _ _),
      integral_add_adjacent_intervals (cf.intervalIntegrable _ _) (cf.intervalIntegrable _ _)]
  have v1 : (∫ t in (L - r)..tc, (r - L + t)) = (r - L) * (tc - (L - r)) + 1 * ((tc ^ 2 - (L - r) ^ 2) / 2) := by
    rw [show (fun t => r - L + t) = fun t => (r - L) + 1 * t by funext t; ring, int_lin]
  have v2 : (∫ t in tc..L, 2 * (e - a * t)) = (2 * e) * (L - tc) + (-2 * a) * ((L ^ 2 - tc ^ 2) / 2) := by
    rw [show (fun t => 2 * (e - a * t)) = fun t => (2 * e) + (-2 * a) * t by funext t; ring, int_lin]
  have key : a * r ^ 2 / (2 * a + 1) = (r - L) * (tc - (L - r)) + 1 * ((tc ^ 2 - (L - r) ^ 2) / 2)
      + ((2 * e) * (L - tc) + (-2 * a) * ((L ^ 2 - tc ^ 2) / 2)) := by
    rw [htc]
    have he' : e = a * L := haL.symm
    rw [he']
    field_simp
    ring
  show _ ≤ ∫ t in (e ^ 3)..L, f t
  rw [hsplit]
  linarith

/-- the one-variable inequality that closes case 4b -/
lemma oneD (ha : 1 ≤ a) (ρ : ℝ) :
    Fst a ≤ ((1 / a) ^ 2 - ρ) ^ 2 / ((a + 1) * (2 * a - 1))
      + 4 * (a * (min ρ ((1 / a) ^ 2 / a)) ^ 2 / (2 * a + 1)) := by
  have ha0 : 0 < a := by linarith
  have hK : 0 < (a + 1) * (2 * a - 1) := by nlinarith
  have hD := Dg_pos ha
  have hD1 : 0 < 2 * a + 1 := by linarith
  rcases le_total ρ ((1 / a) ^ 2 / a) with h | h
  · rw [min_eq_left h]
    have hF : Fst a = 4 * a * ((1 / a) ^ 2) ^ 2 / Dg a := by
      unfold Fst; field_simp
    rw [hF]
    obtain ⟨L, hL⟩ : ∃ L, L = (1 / a) ^ 2 := ⟨_, rfl⟩
    rw [← hL]
    have hDg : Dg a = 4 * a * ((a + 1) * (2 * a - 1)) + (2 * a + 1) := by unfold Dg; ring
    generalize (a + 1) * (2 * a - 1) = K at hK hDg ⊢
    generalize 2 * a + 1 = B at hD1 hDg ⊢
    generalize Dg a = D at hD hDg ⊢
    have key : (L - ρ) ^ 2 / K + 4 * (a * ρ ^ 2 / B) - 4 * a * L ^ 2 / D
        = D / (B * K) * (ρ - L * B / D) ^ 2 := by
      field_simp
      subst hDg
      ring
    have : 0 ≤ D / (B * K) * (ρ - L * B / D) ^ 2 := by positivity
    linarith
  · rw [min_eq_right h]
    have h1 : 0 ≤ ((1 / a) ^ 2 - ρ) ^ 2 / ((a + 1) * (2 * a - 1)) := by positivity
    have h2 : Fst a ≤ 4 * (a * ((1 / a) ^ 2 / a) ^ 2 / (2 * a + 1)) := by
      unfold Fst
      rw [show 4 * (a * ((1 / a) ^ 2 / a) ^ 2 / (2 * a + 1)) = 4 / (a ^ 5 * (2 * a + 1)) by
        field_simp]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : a ^ 2 * (2 * a + 1) ≤ Dg a := by unfold Dg; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ a ^ 3)]
    linarith


set_option maxHeartbeats 1600000 in
/-- **case 4b** (`y ≤ ε²`, `3ρ < ε²`), after `g1 := 1` on `(ε², ε]` -/
theorem case4b_core (ha : 5 ≤ a) (H : PenLower a) {g : Rel} (hf : FOCae a g) {y : ℝ}
    (hy : IsLastZero a g y) (hyL : y ≤ (1 / a) ^ 2) (hρ : 3 * P a g ((1 / a) ^ 2) < (1 / a) ^ 2)
    (hg1 : ∀ s, (1 / a) ^ 2 < s → s ≤ 1 / a → g.g1 s = 1) : Fst a ≤ F a g := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have htt := tail4_t ha1 hf hy hyL
  have htx := tail4_x ha1 hf hy hyL
  have hE := E_bound4 ha hf hy hyL hρ htx
  obtain ⟨e, he⟩ : ∃ e, e = 1 / a := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have he5 : e ≤ 1 / 5 := by rw [he]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have hee : e ^ 2 ≤ e := by nlinarith
  set ρ := P a g ((1 / a) ^ 2) with hρdef
  have hρ0 : 0 ≤ ρ := by
    rcases eq_or_lt_of_le hyL with h | h
    · rw [hρdef, ← h, hy.2.2.1]
    · exact (hy.2.2.2 _ h (by rw [← he]; exact hee)).le
  -- the inner structure `G = −1` on `[0, ε³]`
  have hκ : 0 < P a g ((1 / a) ^ 2) + 2 * (1 / a) ^ 2 - (1 / a) ^ 2 * (1 + 2 * (1 / a))
      - 4 * (1 / a) * (∫ x in ((1 / a) ^ 2)..(1 / a), (1 - g.g0 x) / 2)
      - (1 / a) ^ 2 * (1 / a) ^ 2 := by
    rw [← hρdef]
    rw [← he] at hE ⊢
    generalize (∫ x in (e ^ 2)..e, (1 - g.g0 x) / 2) = E at hE ⊢
    have h2e : 0 < 2 - e := by linarith
    have hE' : E * (2 - e) ≤ e ^ 2 + 2 * ρ := (le_div_iff₀ h2e).mp hE
    have h4 : 4 * e * (E * (2 - e)) ≤ 4 * e * (e ^ 2 + 2 * ρ) :=
      mul_le_mul_of_nonneg_left hE' (by positivity)
    have hpos : 0 < (ρ + 2 * e ^ 2 - e ^ 2 * (1 + 2 * e) - 4 * e * E - e ^ 2 * e ^ 2) * (2 - e) := by
      have h9 : 0 ≤ ρ * (2 - 9 * e) := mul_nonneg hρ0 (by linarith)
      have h10 : 0 < e ^ 2 * (2 - 9 * e + e ^ 3) := by
        have : 0 < 2 - 9 * e + e ^ 3 := by nlinarith [pow_pos he0 3]
        positivity
      nlinarith
    exact pos_of_mul_pos_left hpos h2e.le
  have hyε : (1 / a) ^ 2 * (1 + 1 / a) ≤ 1 / a := by rw [← he]; nlinarith
  have hG := inner_G4 ha hf (by positivity) (by rw [← he]; exact hee) le_rfl hyε htx hg1 hκ
  -- the lower bound `F ≥ Φ_Y` with `Y = ε²`
  have hΦ := phiY g ha1 H le_rfl (by rw [← he]; nlinarith) hg1 htt
  rw [first_term g ha1 ((1 / a) ^ 2), ← hρdef, abs_of_nonneg hρ0] at hΦ
  have h2 := innermost ha1 (by positivity) hG
  set r := min ρ ((1 / a) ^ 2 / a) with hr
  have hc := coupling4 (by linarith) hG (r := r) (le_min hρ0 (by positivity)) (min_le_right _ _)
    (min_le_left _ _)
  have h1D := oneD ha1 ρ
  -- the inner bound on `[0, ε² − ρ]`
  set L := (1 / a) ^ 2 with hL
  have hρL : ρ ≤ L := by linarith
  have hPL : ∀ t, t ≤ L → ρ - (L - t) ≤ P a g t := fun t ht => by
    have := abs_le.mp (P_lip g ha1 L t)
    rw [abs_of_nonpos (by linarith : t - L ≤ 0), ← hρdef] at this
    linarith
  have h2a : (2:ℝ) ≤ a := by linarith
  have hLρ : 0 ≤ L - ρ := by linarith
  have hPLρ : 0 ≤ P a g (L - ρ) := by have := hPL (L - ρ) (by linarith); linarith
  have hin := inner3_ge g h2a hLρ hPLρ
  have cP := continuous_P g ha1
  have iPm : ∀ u v, IntervalIntegrable (fun s => max (-P a g s) 0) volume u v := fun u v =>
    (cP.neg.max continuous_const).intervalIntegrable u v
  have mpen : Measurable (fun t => max ((2 / a - 1) - G a g t) 0) :=
    (measurable_const.sub (G_meas g)).max measurable_const
  have ipen : ∀ u v, IntervalIntegrable (fun t => max ((2 / a - 1) - G a g t) 0) volume u v :=
    fun u v => ii_of_bound (C := 3) mpen (fun t => by
      have := abs_le.mp (G_abs g ha1 t)
      have h2a : 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith
      have h2a0 : 0 < 2 / a := by positivity
      show |max ((2 / a - 1) - G a g t) 0| ≤ 3
      rw [abs_le]; exact ⟨by linarith [le_max_right (2 / a - 1 - G a g t) 0],
        max_le (by linarith) (by norm_num)⟩) u v
  have itp : ∀ u v, IntervalIntegrable (fun t => t * max ((2 / a - 1) - G a g t) 0) volume u v :=
    fun u v => (ipen u v).continuousOn_mul continuous_id.continuousOn
  have hI : (∫ s in (0:ℝ)..L, max (-P a g s) 0) = ∫ s in (0:ℝ)..(L - ρ), max (-P a g s) 0 := by
    rw [← integral_add_adjacent_intervals (iPm 0 (L - ρ)) (iPm (L - ρ) L)]
    have : (∫ s in (L - ρ)..L, max (-P a g s) 0) = ∫ s in (L - ρ)..L, (0:ℝ) := by
      refine integral_congr (fun s hs => ?_)
      rw [uIcc_of_le (by linarith)] at hs
      have := hPL s hs.2
      show max (-P a g s) 0 = 0
      exact max_eq_right (show -P a g s ≤ 0 by linarith [hs.1])
    rw [this, intervalIntegral.integral_zero, add_zero]
  have hJ : (∫ s in (0:ℝ)..(L - ρ), s * max ((2 / a - 1) - G a g s) 0)
      ≤ ∫ s in (0:ℝ)..L, s * max ((2 / a - 1) - G a g s) 0 := by
    rw [← integral_add_adjacent_intervals (itp 0 (L - ρ)) (itp (L - ρ) L)]
    have : 0 ≤ ∫ s in (L - ρ)..L, s * max ((2 / a - 1) - G a g s) 0 :=
      integral_nonneg (by linarith) (fun s hs => mul_nonneg (by
        have : 0 ≤ L - ρ := by linarith
        linarith [hs.1]) (le_max_right _ _))
    linarith
  have hJ' := mul_le_mul_of_nonneg_left hJ (by positivity : (0:ℝ) ≤ 2 / a)
  rw [hI] at hΦ
  generalize (∫ t in (L / a)..L, min (max (P a g t) 0)
      (min (1 / a - a * t) L - P a g (min (1 / a - a * t) L))) = S3 at hΦ hc
  generalize (∫ t in (0:ℝ)..(L / a), |P a g t| * (1 + g.g0 (a * t) * σ a g t)) = S2 at hΦ h2
  generalize (∫ s in (0:ℝ)..L, s * max ((2 / a - 1) - G a g s) 0) = J at h2 hJ'
  generalize (∫ s in (0:ℝ)..(L - ρ), s * max ((2 / a - 1) - G a g s) 0) = J1 at hin hJ'
  generalize (∫ s in (0:ℝ)..(L - ρ), max (-P a g s) 0) = I at hin hΦ
  have hsq : (L - ρ) ^ 2 = L ^ 2 - 2 * L * ρ + ρ * ρ := by ring
  linarith


lemma setG1_lastZero' (ha : 1 ≤ a) (g : Rel) {y Y : ℝ} (hy : IsLastZero a g y) (hyY : y ≤ Y) :
    IsLastZero a (g.setG1 Y (1 / a)) y := by
  have hY0 : 0 ≤ Y := hy.1.trans hyY
  refine ⟨hy.1, hy.2.1, ?_, fun t h1 h2 => ?_⟩
  · rw [setG1_P_eq g hY0 hyY]; exact hy.2.2.1
  · exact lt_of_lt_of_le (hy.2.2.2 t h1 h2) (setG1_P_ge ha g _ _ (by linarith [hy.1]))

/-- **case 4b** for a minimiser, given that minimisers satisfy the a.e. first-order conditions -/
theorem case4b (ha : 5 ≤ a) (H : PenLower a) (hM : MinFOCae a) {g : Rel} (hmin : IsMin a g)
    {y : ℝ} (hy : IsLastZero a g y) (hyL : y ≤ (1 / a) ^ 2)
    (hρ : 3 * P a g ((1 / a) ^ 2) < (1 / a) ^ 2) : Fst a ≤ F a g := by
  have ha1 : 1 ≤ a := by linarith
  have htail := tail4_t ha1 (hM g hmin) hy hyL
  have hle := lemmaA g ha1 ((1 / a) ^ 2) htail
  have hmin' : IsMin a (g.setG1 ((1 / a) ^ 2) (1 / a)) := fun g'' => hle.trans (hmin g'')
  have hP : P a (g.setG1 ((1 / a) ^ 2) (1 / a)) ((1 / a) ^ 2) = P a g ((1 / a) ^ 2) :=
    setG1_P_eq g (by positivity) le_rfl
  have := case4b_core ha H (hM _ hmin') (setG1_lastZero' ha1 g hy hyL) hyL (by rw [hP]; exact hρ)
    (fun s h1 h2 => setG1_g1 g h1 h2)
  exact this.trans hle

end Rel

end Asym
