/-
  Asym.Gap.Case3b — case 3 of proof_a5_127_v2.md (§6 continuity, §7, §10.1):
  the bound on `M = μ(y/4)`, the positive-sign case, and the closing of case 3.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Case3a

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym

namespace Rel

variable {a : ℝ}

lemma Fst_le (ha : 1 ≤ a) : Fst a ≤ (1 / a) ^ 6 / 2 := by
  have ha0 : 0 < a := by linarith
  have hD := Dg_pos ha
  unfold Fst
  rw [show (1 / a) ^ 6 / 2 = 4 / (a ^ 3 * (8 * a ^ 3)) by field_simp; ring]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have : 8 * a ^ 3 ≤ Dg a := by unfold Dg; nlinarith
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- bathtub: `0 ≤ f ≤ 2` with mass at least the length gives `∫(v − x) f ≥ (v − u)²/4` -/
lemma bathtub {f : ℝ → ℝ} (hf : ∀ u v, IntervalIntegrable f volume u v) (hf0 : ∀ x, 0 ≤ f x)
    (hf2 : ∀ x, f x ≤ 2) {u v : ℝ} (huv : u ≤ v) (hm : v - u ≤ ∫ x in u..v, f x) :
    (v - u) ^ 2 / 4 ≤ ∫ x in u..v, (v - x) * f x := by
  set I := ∫ x in u..v, f x with hI
  have hT := int_tail hf u v
  have hc1 : Continuous (fun s => ∫ t in u..s, f t) := intervalIntegral.continuous_primitive hf u
  have hc2 : Continuous (fun s => ∫ t in s..v, f t) := by
    refine (intervalIntegral.continuous_primitive hf v).neg.congr (fun s => ?_)
    exact (integral_symm v s).symm
  have h2 : ∀ s, ∫ t in u..s, f t = I - ∫ t in s..v, f t := fun s => by
    linarith [integral_interval_sub_left (hf u v) (hf u s)]
  have i1 : IntervalIntegrable (fun x => (x - u) * f x) volume u v :=
    (hf u v).continuousOn_mul (by fun_prop : Continuous fun x : ℝ => x - u).continuousOn
  have e1 : ∫ x in u..v, (v - x) * f x = (v - u) * I - ∫ x in u..v, (x - u) * f x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hf u v).const_mul (v - u)) i1]
    exact integral_congr (fun x _ => by ring)
  have e2 : ∫ s in u..v, (∫ t in u..s, f t) = (v - u) * I - ∫ x in u..v, (x - u) * f x := by
    rw [integral_congr (fun s _ => h2 s), intervalIntegral.integral_sub intervalIntegrable_const
      (hc2.intervalIntegrable u v), hT]
    simp
  rw [e1, ← e2]
  set m := (u + v) / 2 with hmdef
  have hi := hc1.intervalIntegrable (μ := volume)
  rw [← integral_add_adjacent_intervals (hi u m) (hi m v)]
  have p1 : 0 ≤ ∫ s in u..m, (∫ t in u..s, f t) :=
    integral_nonneg (by linarith) (fun s hs => integral_nonneg hs.1 (fun t _ => hf0 t))
  have p2 : ∫ s in m..v, (-(u + v) + 2 * s) ≤ ∫ s in m..v, (∫ t in u..s, f t) := by
    refine integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun s : ℝ => -(u + v) + 2 * s).intervalIntegrable m v) (hi m v)
      (fun s hs => ?_)
    rw [h2 s]
    have := integral_mono_on hs.2 (hf s v) (intervalIntegrable_const (c := (2:ℝ)))
      (fun x _ => hf2 x)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  rw [int_lin] at p2
  have : -(u + v) * (v - m) + 2 * ((v ^ 2 - m ^ 2) / 2) = (v - u) ^ 2 / 4 := by
    rw [hmdef]; ring
  linarith


/-- **the bound on `M = μ(y/4)`** (pairing lemma + continuity in `θ`) -/
theorem M_bound (ha : 5 ≤ a) (H : PenLower a) {g : Rel} {y : ℝ} (hy : IsLastZero a g y)
    (hy2 : y ≤ 1 / a / 2) (hy1 : (1 / a) ^ 2 ≤ y) (hF : F a g < Fst a) :
    mu a g (y / 4) * (y * (1 - 1 / a / 2)) < 2 * Fst a := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hFs := Fst_le ha1
  set e := 1 / a with he
  have he0 : 0 < e := by positivity
  have he5 : e ≤ 1 / 5 := by rw [he, div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have hae : a * e = 1 := by rw [he]; field_simp
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy1
  have pairθ : ∀ θ, 0 ≤ θ → θ ≤ 1 / 4 → 2 * (θ * y * e) ^ 2
      + y * (2 - θ * (4 + 2 * e)) * mu a g (θ * y) - 2 * (mu a g (θ * y)) ^ 2 ≤ F a g := by
    intro θ h0 h1
    have hT0 : 0 ≤ θ * y * e := by positivity
    have e3 : θ * y * e * (4 * a + 2) = θ * y * (4 + 2 * e) := by
      linear_combination (4 * θ * y) * hae
    have hTK : θ * y * e * (4 * a + 2) ≤ 2 * y := by rw [e3]; nlinarith
    have := pairing g ha1 H hy hy2 hT0 hTK
    have e1 : a * (θ * y * e) = θ * y := by linear_combination θ * y * hae
    rw [e1, e3] at this
    linarith
  have hφc : Continuous (fun θ : ℝ => mu a g (θ * y) - y * (2 - θ * (4 + 2 * e)) / 4) := by
    have := continuous_mu g ha1
    fun_prop
  have hφ0 : mu a g (0 * y) - y * (2 - 0 * (4 + 2 * e)) / 4 < 0 := by
    simp [mu]; linarith
  have hφ1 : mu a g (1 / 4 * y) - y * (2 - 1 / 4 * (4 + 2 * e)) / 4 < 0 := by
    by_contra hge; push_neg at hge
    obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1 / 4) hφc.continuousOn
      ⟨hφ0.le, hge⟩
    simp only at hθ0
    have hp := pairθ θ hθ.1 hθ.2
    set B := y * (2 - θ * (4 + 2 * e)) with hB
    have hm : mu a g (θ * y) = B / 4 := by linarith
    rw [hm] at hp
    have hθe : θ * (4 + 2 * e) ≤ 11 / 10 := by nlinarith [hθ.1, hθ.2]
    have hB9 : 9 / 10 * y ≤ B := by
      rw [hB]; nlinarith [mul_le_mul_of_nonneg_left hθe hy0.le]
    have hB2 : (9 / 10 * y) ^ 2 ≤ B ^ 2 := by nlinarith
    have hy2' : e ^ 4 ≤ y ^ 2 := by nlinarith
    have he6 : e ^ 6 ≤ e ^ 4 / 25 := by nlinarith [pow_pos he0 4]
    nlinarith [sq_nonneg (θ * y * e)]
  have hp := pairθ (1 / 4) (by norm_num) (by norm_num)
  have e4 : 1 / 4 * y = y / 4 := by ring
  rw [e4] at hp hφ1
  have hm0 : 0 ≤ mu a g (y / 4) := mu_nonneg g ha1 (by linarith)
  set m := mu a g (y / 4)
  have eB : y * (2 - 1 / 4 * (4 + 2 * e)) = y * (1 - e / 2) := by ring
  rw [eB] at hp hφ1
  have hB0 : 0 ≤ y * (1 - e / 2) := by nlinarith
  nlinarith [sq_nonneg (1 / 4 * y * e)]


lemma P3_nonneg (g : Rel) : 0 ≤ P3 a g := by
  unfold P3
  exact mul_nonneg two_pos.le (integral_nonneg (sq_nonneg _)
    (fun t _ => mul_nonneg (abs_nonneg _) (v_nonneg g _ _)))

/-- **positive sign**: `P > 0` on `(M, c]` gives `F ≥ (c − M)²/2` -/
theorem pos_case (ha : 5 ≤ a) (H : PenLower a) {g : Rel} {y : ℝ} (hy : IsLastZero a g y)
    (h3y : 3 * y ≤ 1 / a) {M c : ℝ} (hM0 : 0 ≤ M) (hmu : mu a g c ≤ M) (hMc : M < c)
    (hcy : c ≤ y) (hPc : 0 < P a g c) : (c - M) ^ 2 / 2 ≤ F a g := by
  have ha1 : 1 ≤ a := by linarith
  have cP := continuous_P g ha1
  have hy0 := hy.1
  have hnz : ∀ s, M < s → s ≤ c → P a g s ≠ 0 := by
    intro s h1 h2 h0
    have e := absP_mu g ha1 s
    rw [h0, abs_zero] at e
    have := mu_mono g ha1 h2
    linarith
  set Z : Set ℝ := Icc c y ∩ (P a g) ⁻¹' {0} with hZ
  have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_singleton.preimage cP)
  have hZn : Z.Nonempty := ⟨y, ⟨hcy, le_rfl⟩, hy.2.2.1⟩
  have hZb : BddBelow Z := ⟨c, fun s hs => hs.1.1⟩
  set s1 := sInf Z with hs1
  have hs1Z : s1 ∈ Z := hZc.csInf_mem hZn hZb
  have hcs1 : c ≤ s1 := hs1Z.1.1
  have hs1y : s1 ≤ y := hs1Z.1.2
  have hpos : ∀ s, M ≤ s → s ≤ s1 → 0 ≤ P a g s := by
    intro s h1 h2
    by_contra hn; push_neg at hn
    rcases le_or_gt s c with hsc | hsc
    · obtain ⟨w, hw, hw0⟩ : ∃ w ∈ Icc s c, P a g w = 0 :=
        intermediate_value_Icc hsc cP.continuousOn ⟨hn.le, hPc.le⟩
      have hws : w ≠ s := fun h => by rw [h] at hw0; linarith
      exact hnz w (lt_of_le_of_lt h1 (lt_of_le_of_ne hw.1 (Ne.symm hws))) hw.2 hw0
    · obtain ⟨w, hw, hw0⟩ : ∃ w ∈ Icc c s, P a g w = 0 :=
        intermediate_value_Icc' hsc.le cP.continuousOn ⟨hn.le, hPc.le⟩
      have hwZ : w ∈ Z := ⟨⟨hw.1, by linarith [hw.2]⟩, hw0⟩
      have := csInf_le hZb hwZ
      have hws : w ≠ s := fun h => by rw [h] at hw0; linarith
      have : w < s := lt_of_le_of_ne hw.2 hws
      linarith
  have hU : ∀ s, M ≤ s → s ≤ s1 → s1 - s ≤ U a g s := by
    intro s h1 h2
    have hs0 : 0 ≤ s := by linarith
    have hA0 : 0 ≤ P a g (1 / a - s) := P_nonneg_after g hy (by linarith) (by linarith)
    have hA : P a g (1 / a - s) ≤ 1 / a - s - y := by
      have := P_lip g ha1 y (1 / a - s)
      rw [hy.2.2.1, sub_zero, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 / a - s - y)] at this
      linarith [le_abs_self (P a g (1 / a - s))]
    have hB0 := hpos s h1 h2
    have hB : P a g s ≤ s := by
      have := absP_le g ha1 s
      rw [abs_of_nonneg hs0] at this
      linarith [le_abs_self (P a g s)]
    have : |P a g (1 / a - s) - P a g s| ≤ 1 / a - s - s1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    unfold U; linarith
  have hw := ii_w g ha1
  have hf : ∀ u v, IntervalIntegrable (fun s => 2 * U a g s * (1 - G a g s * σ a g s)) volume u v :=
    fun u v => (hw u v).continuousOn_mul
      ((continuous_const.mul (continuous_U g ha1)).continuousOn)
  have hs1e : s1 ≤ 1 / a / 2 := by linarith
  have hP1 : ∫ s in M..s1, 2 * U a g s * (1 - G a g s * σ a g s) ≤ Pen1 a g := by
    unfold Pen1
    rw [← integral_add_adjacent_intervals (hf 0 M) (hf M (1 / a / 2)),
      ← integral_add_adjacent_intervals (hf M s1) (hf s1 (1 / a / 2))]
    have n1 : 0 ≤ ∫ s in (0:ℝ)..M, 2 * U a g s * (1 - G a g s * σ a g s) :=
      integral_nonneg hM0 (fun s hs => mul_nonneg (mul_nonneg two_pos.le
        (U_nonneg g ha1 (by linarith [hs.2]))) (w_nonneg g ha1 s))
    have n2 : 0 ≤ ∫ s in s1..(1 / a / 2), 2 * U a g s * (1 - G a g s * σ a g s) :=
      integral_nonneg hs1e (fun s hs => mul_nonneg (mul_nonneg two_pos.le
        (U_nonneg g ha1 hs.2)) (w_nonneg g ha1 s))
    linarith
  have hMs1 : M ≤ s1 := by linarith
  have hP2 : ∫ s in M..s1, 2 * ((s1 - s) * (1 - G a g s * σ a g s))
      ≤ ∫ s in M..s1, 2 * U a g s * (1 - G a g s * σ a g s) :=
    integral_mono_on hMs1
      (((hw M s1).continuousOn_mul (by fun_prop : Continuous fun s : ℝ => s1 - s).continuousOn).const_mul 2)
      (hf M s1)
      (fun s hs => by
        have := mul_le_mul_of_nonneg_right (hU s hs.1 hs.2) (w_nonneg g ha1 s)
        linarith)
  have hmass : s1 - M ≤ ∫ s in M..s1, (1 - G a g s * σ a g s) := by
    have e1 := integral_interval_sub_left (hw 0 s1) (hw 0 M)
    have h1 : mu a g s1 = s1 := by
      have := absP_mu g ha1 s1
      rw [hs1Z.2, abs_zero] at this
      linarith
    have h2 := mu_mono g ha1 hMc.le
    unfold mu at h1 h2 hmu
    linarith
  have hb := bathtub hw (w_nonneg g ha1) (fun x => by linarith [(Gσ_bd g ha1 x).1]) hMs1 hmass
  rw [intervalIntegral.integral_const_mul] at hP2
  have hH := H g
  have h3 := P3_nonneg (a := a) g
  have hsq : (c - M) ^ 2 ≤ (s1 - M) ^ 2 := by nlinarith
  linarith


/-- the innermost term of `Φ_Y` once `G = −1` on `[0, y/a]` -/
lemma innermost (ha : 1 ≤ a) {g : Rel} {y : ℝ} (hy0 : 0 ≤ y)
    (hG : ∀ᵐ s, 0 ≤ s → s ≤ y / a → G a g s = -1) :
    2 / a * (∫ s in (0:ℝ)..y, s * max ((2 / a - 1) - G a g s) 0)
      ≤ 2 * ∫ t in (0:ℝ)..(y / a), |P a g t| * (1 + g.g0 (a * t) * σ a g t) := by
  have ha0 : 0 < a := by linarith
  have h2 : ∫ t in (0:ℝ)..(y / a), a * t / a * (1 - g.g0 (a * t))
      = a⁻¹ * ∫ s in (0:ℝ)..y, s / a * (1 - g.g0 s) := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := y / a)
      (fun s => s / a * (1 - g.g0 s)) ha0.ne'
    rw [show a * (y / a) = y by field_simp, mul_zero, smul_eq_mul] at this
    exact this
  have h1 : ∫ t in (0:ℝ)..(y / a), |P a g t| * (1 + g.g0 (a * t) * σ a g t)
      = ∫ t in (0:ℝ)..(y / a), a * t / a * (1 - g.g0 (a * t)) := by
    refine integral_congr (fun t ht => ?_)
    rw [uIcc_of_le (by positivity)] at ht
    have hPt := P_inner hG ht.1 ht.2
    rw [mul_div_cancel_left₀ t ha0.ne', hPt]
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]; simp
    · have : σ a g t = -1 := by
        unfold σ; rw [hPt, Real.sign_of_neg (by linarith)]
      rw [this, abs_neg, abs_of_pos h0]; ring
  have hS2b : ∫ s in (0:ℝ)..y, s * max ((2 / a - 1) - G a g s) 0
      ≤ ∫ s in (0:ℝ)..y, s / a * (1 - g.g0 s) := by
    have hm : Measurable (fun s => max ((2 / a - 1) - G a g s) 0) :=
      (measurable_const.sub (G_meas g)).max measurable_const
    have h2a : 2 / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
    have hb : ∀ s, |max ((2 / a - 1) - G a g s) 0| ≤ 3 := fun s => by
      have := abs_le.mp (G_abs g ha s)
      exact abs_le.mpr ⟨by linarith [le_max_right ((2 / a - 1) - G a g s) 0],
        max_le (by linarith) (by norm_num)⟩
    refine integral_mono_on hy0
      ((ii_of_bound hm hb 0 y).continuousOn_mul continuous_id.continuousOn)
      ((intervalIntegrable_const.sub (ii_g0 g 0 y)).continuousOn_mul
        (by fun_prop : Continuous fun s : ℝ => s / a).continuousOn) (fun s hs => ?_)
    have hg := abs_le.mp (g.b1 s)
    have hg0 := abs_le.mp (g.b0 s)
    have hl : 0 ≤ 1 - 1 / a := by
      have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
      linarith
    have hmx : max ((2 / a - 1) - G a g s) 0 ≤ (1 - g.g0 s) / a := by
      apply max_le
      · unfold G
        have : -(1 - 1 / a) ≤ (1 - 1 / a) * g.g1 s := by nlinarith
        have e1 : (1 - g.g0 s) / a = 1 / a - g.g0 s / a := by ring
        have e2 : 2 / a = 2 * (1 / a) := by ring
        rw [e1, e2]; linarith
      · exact div_nonneg (by linarith) ha0.le
    have := mul_le_mul_of_nonneg_left hmx hs.1
    calc s * max ((2 / a - 1) - G a g s) 0 ≤ s * ((1 - g.g0 s) / a) := this
      _ = s / a * (1 - g.g0 s) := by ring
  rw [h1, h2]
  have h3 : 2 / a * (∫ s in (0:ℝ)..y, s * max ((2 / a - 1) - G a g s) 0)
      = 2 * (a⁻¹ * ∫ s in (0:ℝ)..y, s * max ((2 / a - 1) - G a g s) 0) := by ring
  rw [h3]
  have : 0 ≤ a⁻¹ := inv_nonneg.2 ha0.le
  have := mul_le_mul_of_nonneg_left hS2b this
  linarith

/-- the last term of `Φ_Y` is nonnegative -/
lemma last_nonneg (ha : 1 ≤ a) (g : Rel) {y : ℝ} (hy0 : 0 ≤ y) (hya : y / a ≤ (1 / a) ^ 2) :
    0 ≤ ∫ t in (y / a)..((1 / a) ^ 2), min (max (P a g t) 0)
        (min (1 / a - a * t) y - P a g (min (1 / a - a * t) y)) := by
  have ha0 : 0 < a := by linarith
  refine integral_nonneg hya (fun t ht => le_min (le_max_right _ _) ?_)
  have hz : 0 ≤ min (1 / a - a * t) y := by
    refine le_min ?_ hy0
    have : a * t ≤ a * (1 / a) ^ 2 := mul_le_mul_of_nonneg_left ht.2 ha0.le
    have e1 : a * (1 / a) ^ 2 = 1 / a := by field_simp
    linarith
  have := absP_le g ha (min (1 / a - a * t) y)
  rw [abs_of_nonneg hz] at this
  linarith [le_abs_self (P a g (min (1 / a - a * t) y))]

set_option maxHeartbeats 1600000 in
/-- **case 3, core**: for `g` with the a.e. first-order conditions and `g1 = 1` on `(y, ε]` -/
theorem case3_core (ha : 5 ≤ a) (H : PenLower a) {g : Rel} (hf : FOCae a g) {y : ℝ}
    (hy : IsLastZero a g y) (hy1 : (1 / a) ^ 2 ≤ y)
    (hyhi : 8 * y ^ 2 ≤ Fst a * ((4 * a + 2) ^ 2 + 16))
    (hg1 : ∀ s, y < s → s ≤ 1 / a → g.g1 s = 1) : Fst a ≤ F a g := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hFs := Fst_le ha1
  have htt := tail_of_FOC ha1 hf hy hy1
  have htx := tail_x ha1 hf hy hy1
  have hDg : Dg a = 4 * a * (a + 1) * (2 * a - 1) + (2 * a + 1) := by unfold Dg; ring
  have hFfin : Fst a ≤ y ^ 2 / ((a + 1) * (2 * a - 1)) := by
    have hD0 : 0 < (a + 1) * (2 * a - 1) := by nlinarith
    have h1 : Fst a ≤ (1 / a) ^ 4 / ((a + 1) * (2 * a - 1)) := by
      unfold Fst
      rw [show (1 / a) ^ 4 / ((a + 1) * (2 * a - 1)) = 1 / (a ^ 4 * ((a + 1) * (2 * a - 1))) by
        field_simp]
      rw [div_le_div_iff₀ (by have := Dg_pos ha1; positivity) (by positivity), hDg]
      nlinarith [pow_pos ha0 3]
    have h2 : (1 / a) ^ 4 ≤ y ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hy1 2
      rw [← pow_mul] at this; exact this
    exact h1.trans (div_le_div_of_nonneg_right h2 hD0.le)
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy1
  have hya : y / a ≤ (1 / a) ^ 2 := by
    calc y / a ≤ (1 / a) / a := div_le_div_of_nonneg_right hy.2.1 ha0.le
      _ = (1 / a) ^ 2 := by ring
  -- numerical facts in `e = 1/a`
  obtain ⟨e, he⟩ : ∃ e, e = 1 / a := ⟨_, rfl⟩
  rw [← he] at hFs hy1 hg1 hya
  have he0 : 0 < e := by rw [he]; positivity
  have he5 : e ≤ 1 / 5 := by rw [he, div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have hae : a * e = 1 := by rw [he]; field_simp
  have hye : y ≤ e := by rw [he]; exact hy.2.1
  have he2 : e ^ 2 ≤ 1 / 25 := by nlinarith
  have he4 : e ^ 4 ≤ e ^ 2 / 25 := by
    have : e ^ 4 = e ^ 2 * e ^ 2 := by ring
    rw [this]; nlinarith [pow_pos he0 2]
  have hyU : y ≤ 28 / 25 * e ^ 2 := by
    have hq : e ^ 6 / 2 * ((4 * a + 2) ^ 2 + 16) = 8 * e ^ 4 + 8 * e ^ 5 + 10 * e ^ 6 := by
      rw [he]; field_simp; ring
    have h1 : Fst a * ((4 * a + 2) ^ 2 + 16) ≤ e ^ 6 / 2 * ((4 * a + 2) ^ 2 + 16) :=
      mul_le_mul_of_nonneg_right hFs (by positivity)
    have h2 : 8 * e ^ 5 + 10 * e ^ 6 ≤ 2 * e ^ 4 := by
      have e5 : e ^ 5 = e * e ^ 4 := by ring
      have e6 : e ^ 6 = e ^ 2 * e ^ 4 := by ring
      rw [e5, e6]; nlinarith [pow_pos he0 4]
    by_contra hc; push_neg at hc
    have : (28 / 25 * e ^ 2) ^ 2 < y ^ 2 := by
      have : 0 ≤ 28 / 25 * e ^ 2 := by positivity
      nlinarith
    nlinarith [pow_pos he0 4]
  have hy2 : y ≤ e / 2 := by nlinarith
  have hy3 : 3 * y ≤ e := by nlinarith
  by_contra hF; push_neg at hF
  have hMb := M_bound ha H hy (by rw [← he]; exact hy2) (by rw [← he]; exact hy1) hF
  rw [← he] at hMb
  have hM0 : 0 ≤ mu a g (y / 4) := mu_nonneg g ha1 (by linarith)
  generalize hMdef : mu a g (y / 4) = M at hMb hM0
  have hM : M ≤ 10 / 9 * e ^ 4 := by
    have hb : 9 / 10 * e ^ 2 ≤ y * (1 - e / 2) := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hb hM0
    by_contra hc; push_neg at hc
    have : 10 / 9 * e ^ 4 * (9 / 10 * e ^ 2) < M * (9 / 10 * e ^ 2) :=
      mul_lt_mul_of_pos_right hc (by positivity)
    have e6 : 10 / 9 * e ^ 4 * (9 / 10 * e ^ 2) = e ^ 6 := by ring
    linarith
  have hMc : M < y / 4 := by nlinarith
  have hPabs : |P a g (y / 4)| = y / 4 - M := by rw [← hMdef]; exact absP_mu g ha1 (y / 4)
  have hmu : mu a g (y / 4) ≤ M := hMdef.le
  rcases lt_or_gt_of_ne (show P a g (y / 4) ≠ 0 from fun h => by
    rw [h, abs_zero] at hPabs; linarith) with hneg | hpos
  · -- negative sign: the inner structure and the inner bound
    have hval : y - (1 / a) ^ 2 + (2 * y - (1 / a) ^ 2) / (2 - 1 / a) / a < 2 * (y / 4) - M := by
      rw [← he]
      have hn : 0 ≤ 2 * y - e ^ 2 := by nlinarith
      have h9 : (9:ℝ) ≤ (2 - e) * a := by nlinarith
      have hD : (2 * y - e ^ 2) / (2 - e) / a ≤ (2 * y - e ^ 2) / 9 := by
        rw [div_div]; exact div_le_div_of_nonneg_left hn (by norm_num) h9
      nlinarith
    have hE := E_bound ha hf hy (by rw [← he]; exact hy1) htx hM0 hmu hneg hMc hval
    rw [← he] at hE
    have hE0 : 0 ≤ ∫ x in y..(1 / a), (1 - g.g0 x) / 2 := integral_nonneg hy.2.1 (fun x _ => by
      linarith [(abs_le.mp (g.b0 x)).2])
    rw [← he] at hE0
    generalize hEdef : ∫ x in y..e, (1 - g.g0 x) / 2 = E at hE hE0
    have hEb : E ≤ e ^ 2 / 10 := by
      rw [le_div_iff₀ (by linarith)] at hE
      nlinarith
    have hκ : 0 < 2 * (1 / a) ^ 2 - y * (1 + 2 * (1 / a))
        - 4 * (1 / a) * (∫ x in y..(1 / a), (1 - g.g0 x) / 2) - y * (1 / a) ^ 2 := by
      rw [← he, hEdef]
      have : 4 * e * E ≤ 4 * e * (e ^ 2 / 10) := mul_le_mul_of_nonneg_left hEb (by positivity)
      nlinarith
    have hyε : y * (1 + 1 / a) ≤ 1 / a := by rw [← he]; nlinarith
    have hG := inner_G ha hf hy (by rw [← he]; exact hy1) hyε htx (by rw [← he]; exact hg1) hκ
    have hΦ := phiY g ha1 H (by rw [← he]; exact hy1) (by rw [← he]; exact hy2)
      (by rw [← he]; exact hg1) htt
    rw [first_term g ha1 y, hy.2.2.1] at hΦ
    have hin := inner3 g (by linarith) hy0.le hy.2.2.1
    have h2 := innermost ha1 hy0.le hG
    have h3 := last_nonneg ha1 g hy0.le (by rw [← he]; exact hya)
    have hz : y ^ 2 - 2 * y * 0 + 0 * |(0:ℝ)| = y ^ 2 := by simp
    rw [hz] at hΦ
    generalize (∫ t in (y / a)..((1 / a) ^ 2), min (max (P a g t) 0)
        (min (1 / a - a * t) y - P a g (min (1 / a - a * t) y))) = S3 at hΦ h3
    generalize (∫ t in (0:ℝ)..(y / a), |P a g t| * (1 + g.g0 (a * t) * σ a g t)) = S2 at hΦ h2
    generalize (∫ s in (0:ℝ)..y, s * max ((2 / a - 1) - G a g s) 0) = J at hin h2
    generalize (∫ s in (0:ℝ)..y, max (-P a g s) 0) = I at hin hΦ
    linarith
  · -- positive sign
    have hy3' : 3 * y ≤ 1 / a := by rw [← he]; exact hy3
    have hcy : y / 4 ≤ y := by linarith
    have hp := pos_case (M := M) (c := y / 4) ha H hy hy3' hM0 hmu hMc hcy hpos
    have hq : e ^ 2 / 5 ≤ y / 4 - M := by nlinarith
    have hq2 : (e ^ 2 / 5) ^ 2 ≤ (y / 4 - M) ^ 2 := by
      have : 0 ≤ e ^ 2 / 5 := by positivity
      nlinarith
    have : e ^ 6 / 2 < (e ^ 2 / 5) ^ 2 / 2 := by
      have : e ^ 6 = e ^ 2 * e ^ 4 := by ring
      nlinarith [pow_pos he0 4]
    linarith


/-- **case 3** for a minimiser, given that minimisers satisfy the a.e. first-order conditions -/
theorem case3 (ha : 5 ≤ a) (H : PenLower a) (hM : MinFOCae a) {g : Rel} (hmin : IsMin a g)
    {y : ℝ} (hy : IsLastZero a g y) (hy1 : (1 / a) ^ 2 ≤ y)
    (hyhi : 8 * y ^ 2 ≤ Fst a * ((4 * a + 2) ^ 2 + 16)) : Fst a ≤ F a g := by
  have ha1 : 1 ≤ a := by linarith
  have htail := tail_of_FOC ha1 (hM g hmin) hy hy1
  have hle := lemmaA g ha1 y htail
  have hmin' : IsMin a (g.setG1 y (1 / a)) := fun g'' => hle.trans (hmin g'')
  have := case3_core ha H (hM _ hmin') (setG1_lastZero ha1 g hy) hy1 hyhi
    (fun s h1 h2 => setG1_g1 g h1 h2)
  linarith

/-- **the middle range** `ε² ≤ y < ε/2` (cases 2 and 3) for a minimiser -/
theorem caseMid_ae (ha : 5 ≤ a) (H : PenLower a) (hM : MinFOCae a) {g : Rel} (hmin : IsMin a g)
    {y : ℝ} (hy : IsLastZero a g y) (hy1 : 1 / a ^ 2 ≤ y) (hy2 : y < 1 / (2 * a)) :
    Fst a ≤ F a g := by
  have ha1 : 1 ≤ a := by linarith
  rcases le_or_gt (8 * y ^ 2) (Fst a * ((4 * a + 2) ^ 2 + 16)) with h | h
  · exact case3 ha H hM hmin hy (by rw [div_pow, one_pow]; exact hy1) h
  · have : y ≤ 1 / a / 2 := by
      have e : 1 / (2 * a) = 1 / a / 2 := by ring
      linarith
    exact case2_of_penLower ha1 H g hy this h

end Rel

end Asym
