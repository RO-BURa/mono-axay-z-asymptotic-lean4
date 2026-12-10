/-
  Asym.Bal12 — the exact value, part 1 (SECOND_ORDER.md §8): four sharper estimates.

  * `W0_seg`: the red-sum term `W₀` on any segment `[s, t]` pays `(s − 2β(t))` per unit of red
    multiples in `[as, at]`.
  * `red_above5`: above a balanced point the red non-multiples have density at most `1 − 1/a`,
    so their linear cost pays `k β²`, `k = a/(a − 1)`, up to the red multiples there.
  * `phi5_excess`: the multiples' trade-off with the forced red mass `k (N(c)/a)²` has minimum
    `c²/((a + 1)(2a − 1))`.
  * `H5_bound`: the half-red deficit with the exact slopes `1` (blue sums) and `2a` (red tail),
    `W₁ + Ext ≥ a(1 − 2c)²/(2a + 1) − errors`; the outer red pairs are counted exactly by a
    triangle Fubini (`ext_tri`).
-/
import Asym.Bal11

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-! ## `W₀` on a segment -/

/-- **`W₀` on a segment**: for `0 ≤ s ≤ t`,
  `(s − 2β(t)) · (1/a) ∫_{as}^{at} μ ≤ ∫_s^t μ(aω) P₊(ω)` -/
theorem W0_seg (hμ : Col μ) (hr : Col r) (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) :
    (s - 2 * (t - Q r t)) * ((1 / a) * ∫ x in (a * s)..(a * t), μ x)
      ≤ ∫ ω in s..t, μ (a * ω) * max (Pf r ω) 0 := by
  have hm : Measurable (fun ω => μ (a * ω)) := hμ.meas.comp (measurable_const_mul a)
  have hii : IntervalIntegrable (fun ω => μ (a * ω)) volume s t :=
    ii_of_bound (C := 1) hm (fun _ => hμ.abs_le _) s t
  have hint : ∫ ω in s..t, μ (a * ω) = (1 / a) * ∫ x in (a * s)..(a * t), μ x := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => μ x) (ne_of_gt ha), smul_eq_mul, one_div]
  rw [← hint, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hst (hii.const_mul _) (ii_mu_pos hμ hr s t)
  intro ω hω
  have hb : ω - Q r ω ≤ t - Q r t := blue_mono hr hω.2
  have hP : Pf r ω = ω - 2 * (ω - Q r ω) := by unfold Pf; ring
  have hm0 := hμ.nonneg (a * ω)
  have h1 : s - 2 * (t - Q r t) ≤ max (Pf r ω) 0 :=
    le_trans (by rw [hP]; linarith [hω.1]) (le_max_left _ _)
  have := mul_le_mul_of_nonneg_right h1 hm0
  linarith

/-! ## The red mass above a balanced point, with the density bound of the non-multiples -/

/-- **red mass above a balanced point, refined**: with `β = c − Q(c)`, `k = a/(a − 1)` and
  `M_μ = (1/a)∫_c^{2c} μ`,
  `2(2β)(c − Q(2c − 2β)) + kβ² ≤ 2∫_c^{2c} r(s)(s − c) + 2kβ M_μ` -/
lemma red_above5 (hμ : Col μ) (hq : Col q) (ha : 2 ≤ a) {c : ℝ} (hc : 0 < c)
    (hbal : Q (rd a μ q) (2 * c) = c) (hβ : c - Q (rd a μ q) c ≤ c / 8) :
    2 * (2 * (c - Q (rd a μ q) c)) * (c - Q (rd a μ q) (2 * c - 2 * (c - Q (rd a μ q) c)))
        + a / (a - 1) * (c - Q (rd a μ q) c) ^ 2
      ≤ 2 * (∫ s in c..(2 * c), rd a μ q s * (s - c))
        + 2 * (a / (a - 1)) * (c - Q (rd a μ q) c) * ((1 / a) * ∫ s in c..(2 * c), μ s) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have ha10 : 0 < a - 1 := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  set β := c - Q r c with hβdef
  set K := a / (a - 1) with hK
  set κ := 1 - 1 / a with hκ
  have hKκ : K * κ = 1 := by rw [hK, hκ]; field_simp
  have hK2 : K ≤ 2 := by rw [hK, div_le_iff₀ ha10]; linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hκ0 : 0 ≤ κ := one_sub_inv_nonneg ha1
  have hβ0 : 0 ≤ β := by have := Q_le hr hc.le; linarith
  have hTc : 2 * β ≤ c := by linarith
  have hi : ∀ u v, IntervalIntegrable (fun s => r s * (s - c)) volume u v := fun u v =>
    (ii_col hr u v).mul_continuousOn (by fun_prop : Continuous fun s : ℝ => s - c).continuousOn
  have hiq : ∀ u v, IntervalIntegrable (fun s => q s * (s - c)) volume u v := fun u v =>
    (ii_col hq u v).mul_continuousOn (by fun_prop : Continuous fun s : ℝ => s - c).continuousOn
  set mf := c - Q r (2 * c - 2 * β) with hmf
  have hmf0 : 0 ≤ mf := by
    have := Q_mono hr (show 2 * c - 2 * β ≤ 2 * c by linarith); rw [hbal] at this; linarith
  have hfar_int : ∫ s in (2 * c - 2 * β)..(2 * c), r s = mf := by
    rw [← Q_sub hr, hbal]
  -- the pieces of the non-multiples
  set A := ∫ s in c..(2 * c - 2 * β), q s with hA
  set B := ∫ s in (2 * c - 2 * β)..(2 * c), q s with hB
  set S := ∫ s in c..(2 * c - 2 * β), q s * (s - c) with hS
  set Mμ := (1 / a) * ∫ s in c..(2 * c), μ s with hMμ
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg (by linarith) (fun s _ => hq.nonneg s)
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg (by linarith) (fun s _ => hq.nonneg s)
  have hMμ0 : 0 ≤ Mμ := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith) (fun s _ => hμ.nonneg s))
  -- `β = M_μ + κ (A + B)`
  have hβsplit : β = Mμ + κ * (A + B) := by
    have e1 : β = ∫ s in c..(2 * c), r s := by rw [← Q_sub hr, hbal]
    have e2 := int_rd_split hμ hq c (2 * c) (a := a)
    rw [← hrdef] at e2
    have e3 : ∫ s in c..(2 * c), q s = A + B := by
      rw [hA, hB, intervalIntegral.integral_add_adjacent_intervals (ii_col hq _ _) (ii_col hq _ _)]
    rw [e1, e2, e3]
  -- near part: bathtub for `q` on `[c, 2c − 2β]`, and `κ q ≤ r`
  have hL : 0 ≤ c - 2 * β := by linarith
  have hcL : c + (c - 2 * β) = 2 * c - 2 * β := by ring
  have hbath : A ^ 2 ≤ 2 * S := by
    have hAle : ∫ s in c..(c + (c - 2 * β)), q s ≤ c - 2 * β := by
      have := intervalIntegral.integral_mono_on (show c ≤ c + (c - 2 * β) by linarith)
        (ii_col hq _ _) intervalIntegrable_const (fun s _ => hq.le_one s)
      simpa using this
    have hb := bathtub_sq hq hL hAle
    rw [hcL] at hb
    exact hb
  have hnear : κ * S ≤ ∫ s in c..(2 * c - 2 * β), r s * (s - c) := by
    rw [hS, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) ((hiq _ _).const_mul _) (hi _ _)
    intro s hs
    have h1 : κ * q s ≤ r s := by
      simp only [hrdef, rd, hκ]; have := hμ.nonneg s; have : 0 ≤ μ s / a := by positivity
      linarith
    have h2 : 0 ≤ s - c := by linarith [hs.1]
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith
  -- far part: distance at least `c − 2β`
  have hfar : (c - 2 * β) * mf ≤ ∫ s in (2 * c - 2 * β)..(2 * c), r s * (s - c) := by
    rw [← hfar_int, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) ((ii_col hr _ _).const_mul _) (hi _ _)
    intro s hs
    have := hr.nonneg s
    have : (c - 2 * β) * r s ≤ (s - c) * r s :=
      mul_le_mul_of_nonneg_right (by linarith [hs.1]) this
    linarith
  -- the far non-multiples are part of the far red mass
  have hκB : κ * B ≤ mf := by
    rw [← hfar_int, hB, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) ((ii_col hq _ _).const_mul _) (ii_col hr _ _)
    intro s _
    simp only [hrdef, rd, hκ]; have := hμ.nonneg s; have : 0 ≤ μ s / a := by positivity
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi c (2 * c - 2 * β))
    (hi (2 * c - 2 * β) (2 * c))
  -- assemble
  have h1 : κ * A ^ 2 ≤ 2 * ∫ s in c..(2 * c - 2 * β), r s * (s - c) := by
    have := mul_le_mul_of_nonneg_left hbath hκ0
    linarith
  have h5 : K * β ^ 2 - 2 * K * β * Mμ ≤ κ * (A + B) ^ 2 := by
    have e : K * β ^ 2 - 2 * K * β * Mμ = K * (β - Mμ) ^ 2 - K * Mμ ^ 2 := by ring
    have e2 : K * (β - Mμ) ^ 2 = κ * (A + B) ^ 2 := by
      rw [show β - Mμ = κ * (A + B) by linarith]
      have : K * (κ * (A + B)) ^ 2 = (K * κ) * (κ * (A + B) ^ 2) := by ring
      rw [this, hKκ, one_mul]
    have : 0 ≤ K * Mμ ^ 2 := by positivity
    linarith
  have h6 : κ * (A + B) ^ 2 - κ * A ^ 2 ≤ mf * (2 * A + B) := by
    have e : κ * (A + B) ^ 2 - κ * A ^ 2 = (κ * B) * (2 * A + B) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hκB (by linarith)
  have h7 : 2 * A + B ≤ 2 * (c - 4 * β) := by
    have hAB : A + B ≤ K * β := by
      have : κ * (A + B) ≤ β := by linarith
      have := mul_le_mul_of_nonneg_left this hK0.le
      rw [← mul_assoc, hKκ, one_mul] at this
      exact this
    have : K * β ≤ 2 * β := mul_le_mul_of_nonneg_right hK2 hβ0
    linarith
  have h8 : mf * (2 * A + B) ≤ mf * (2 * (c - 4 * β)) := mul_le_mul_of_nonneg_left h7 hmf0
  nlinarith [h1, h5, h6, h8, hfar, hsplit]

/-! ## The multiples' trade-off with the forced red mass `k (N(c)/a)²` -/

/-- `∫₀^c min(x/a², (2/a)(c − x) + 2w/a) = (a + 1)(2a − 1) w² + (a − 1) w²/a`,
  `w = c/((a + 1)(2a − 1))` -/
lemma int_min_phi5 (ha : 1 < a) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in (0:ℝ)..c, min (x / a ^ 2) (2 / a * (c - x) + 2 * (c / ((a + 1) * (2 * a - 1))) / a)
      = c ^ 2 / ((a + 1) * (2 * a - 1)) + (a - 1) * (c / ((a + 1) * (2 * a - 1))) ^ 2 / a := by
  have ha0 : 0 < a := by linarith
  have hD : 0 < (a + 1) * (2 * a - 1) := by nlinarith
  have hne1 : a + 1 ≠ 0 := (by linarith : (0:ℝ) < a + 1).ne'
  have hne2 : 2 * a - 1 ≠ 0 := (by linarith : (0:ℝ) < 2 * a - 1).ne'
  set w := c / ((a + 1) * (2 * a - 1)) with hw
  have hw0 : 0 ≤ w := by positivity
  have hcw : c = (a + 1) * (2 * a - 1) * w := by rw [hw, mul_div_cancel₀ c hD.ne']
  set s := 2 * a ^ 2 * w with hs
  have hs0 : 0 ≤ s := by positivity
  have hsc : s ≤ c := by
    rw [hcw, hs]
    have : 0 ≤ (a - 1) * w := mul_nonneg (by linarith) hw0
    nlinarith
  have hkey : ∀ x, 2 / a * (c - x) + 2 * w / a - x / a ^ 2 = (2 * a + 1) * (s - x) / a ^ 2 := by
    intro x
    rw [hcw, hs]; field_simp; ring
  have hcont : Continuous (fun x : ℝ => min (x / a ^ 2) (2 / a * (c - x) + 2 * w / a)) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 s)
    (hcont.intervalIntegrable s c)]
  have l1 : ∫ x in (0:ℝ)..s, min (x / a ^ 2) (2 / a * (c - x) + 2 * w / a)
      = ∫ x in (0:ℝ)..s, x / a ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hs0] at hx
    simp only
    apply min_eq_left
    have := hkey x
    have : 0 ≤ (2 * a + 1) * (s - x) / a ^ 2 := by
      apply div_nonneg _ (by positivity); exact mul_nonneg (by linarith) (by linarith [hx.2])
    linarith
  have l2 : ∫ x in s..c, min (x / a ^ 2) (2 / a * (c - x) + 2 * w / a)
      = ∫ x in s..c, (2 / a * (c - x) + 2 * w / a) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hsc] at hx
    simp only
    apply min_eq_right
    have := hkey x
    have : (2 * a + 1) * (s - x) / a ^ 2 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hx.1])
    linarith
  rw [l1, l2]
  have i1 : ∫ x in (0:ℝ)..s, x / a ^ 2 = s ^ 2 / (2 * a ^ 2) := by
    rw [intervalIntegral.integral_div, integral_id]; ring
  have i2 : ∫ x in s..c, (2 / a * (c - x) + 2 * w / a) = (c - s) ^ 2 / a + 2 * w / a * (c - s) := by
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ => 2 / a * (c - x)).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x) c, integral_id]
    rw [show c - c = (0:ℝ) by ring]
    ring
  rw [i1, i2, hcw, hs]
  field_simp
  ring

/-- **the multiples' trade-off with the forced red mass, refined**: for `0 ≤ T₁ ≤ c`,
  `Φ₀ + N(c)²/(a(a − 1)) ≥ c²/((a + 1)(2a − 1)) + ((2/a)(c − T₁) − T₁/a²) ∫₀^{T₁} (1 − μ)` -/
theorem phi5_excess (hμ : Col μ) (ha : 1 < a) {c T₁ : ℝ} (hc : 0 ≤ c) (hT0 : 0 ≤ T₁)
    (hTc : T₁ ≤ c) :
    c ^ 2 / ((a + 1) * (2 * a - 1))
        + (2 / a * (c - T₁) - T₁ / a ^ 2) * ∫ x in (0:ℝ)..T₁, (1 - μ x)
      ≤ (∫ x in (0:ℝ)..c, (μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (c - x)))
        + (∫ x in (0:ℝ)..c, (1 - μ x)) ^ 2 / (a * (a - 1)) := by
  have ha0 : 0 < a := by linarith
  have ha10 : 0 < a - 1 := by linarith
  have hD : 0 < (a + 1) * (2 * a - 1) := by nlinarith
  set w := c / ((a + 1) * (2 * a - 1)) with hw
  set lam := 2 * w / a with hlam
  have hw0 : 0 ≤ w := by positivity
  have hlam0 : 0 ≤ lam := by positivity
  have hν : ∀ u v, IntervalIntegrable (fun x => 1 - μ x) volume u v := fun u v =>
    intervalIntegrable_const.sub (ii_col hμ u v)
  set Nc := ∫ x in (0:ℝ)..c, (1 - μ x) with hNc
  -- `N²/(a(a − 1)) ≥ λN − (a − 1)w²/a`
  have hsq : lam * Nc - (a - 1) * w ^ 2 / a ≤ Nc ^ 2 / (a * (a - 1)) := by
    have e : Nc ^ 2 / (a * (a - 1)) - (lam * Nc - (a - 1) * w ^ 2 / a)
        = (Nc - (a - 1) * w) ^ 2 / (a * (a - 1)) := by
      rw [hlam]; field_simp; ring
    have : 0 ≤ (Nc - (a - 1) * w) ^ 2 / (a * (a - 1)) := by positivity
    linarith
  set F : ℝ → ℝ := fun x => μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (c - x) with hF
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v =>
    ((ii_col hμ u v).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x / a ^ 2).continuousOn
      |>.congr (by intro x _; simp only; ring)).add
      (((hν u v).const_mul (2 / a)).mul_continuousOn (by fun_prop))
  set Fl : ℝ → ℝ := fun x => F x + lam * (1 - μ x) with hFl
  have hFli : ∀ u v, IntervalIntegrable Fl volume u v := fun u v =>
    (hFi u v).add ((hν u v).const_mul lam)
  have hint : ∫ x in (0:ℝ)..c, Fl x = (∫ x in (0:ℝ)..c, F x) + lam * Nc := by
    simp only [hFl]
    rw [intervalIntegral.integral_add (hFi _ _) ((hν _ _).const_mul lam),
      intervalIntegral.integral_const_mul]
  have hmc : Continuous (fun x : ℝ => min (x / a ^ 2) (2 / a * (c - x) + lam)) := by fun_prop
  set gT := 2 / a * (c - T₁) - T₁ / a ^ 2 with hgT
  have hlo : (∫ x in (0:ℝ)..T₁, min (x / a ^ 2) (2 / a * (c - x) + lam))
      + gT * ∫ x in (0:ℝ)..T₁, (1 - μ x) ≤ ∫ x in (0:ℝ)..T₁, Fl x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hmc.intervalIntegrable _ _) ((hν _ _).const_mul _)]
    apply intervalIntegral.integral_mono_on hT0
      ((hmc.intervalIntegrable _ _).add ((hν _ _).const_mul _)) (hFli _ _)
    intro x hx
    have hm0 := hμ.nonneg x
    have hm1 := hμ.le_one x
    have hgx : gT ≤ 2 / a * (c - x) + lam - x / a ^ 2 := by
      have e : 2 / a * (c - x) - x / a ^ 2 - gT = (T₁ - x) * (2 / a + 1 / a ^ 2) := by
        rw [hgT]; ring
      have : 0 ≤ (T₁ - x) * (2 / a + 1 / a ^ 2) :=
        mul_nonneg (by linarith [hx.2]) (by positivity)
      linarith
    have hmin : min (x / a ^ 2) (2 / a * (c - x) + lam) ≤ x / a ^ 2 := min_le_left _ _
    have hFl' : Fl x = x / a ^ 2 + (1 - μ x) * (2 / a * (c - x) + lam - x / a ^ 2) := by
      simp only [hFl, hF]; ring
    rw [hFl']
    have : (1 - μ x) * gT ≤ (1 - μ x) * (2 / a * (c - x) + lam - x / a ^ 2) :=
      mul_le_mul_of_nonneg_left hgx (by linarith)
    linarith
  have hhi : ∫ x in T₁..c, min (x / a ^ 2) (2 / a * (c - x) + lam) ≤ ∫ x in T₁..c, Fl x := by
    apply intervalIntegral.integral_mono_on hTc (hmc.intervalIntegrable _ _) (hFli _ _)
    intro x _
    have hm0 := hμ.nonneg x
    have hm1 := hμ.le_one x
    have e : Fl x = μ x * (x / a ^ 2) + (1 - μ x) * (2 / a * (c - x) + lam) := by
      simp only [hFl, hF]; ring
    rw [e]
    have k1 : μ x * min (x / a ^ 2) (2 / a * (c - x) + lam) ≤ μ x * (x / a ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hm0
    have k2 : (1 - μ x) * min (x / a ^ 2) (2 / a * (c - x) + lam)
        ≤ (1 - μ x) * (2 / a * (c - x) + lam) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    linarith
  have hsplitF := intervalIntegral.integral_add_adjacent_intervals (hFli 0 T₁) (hFli T₁ c)
  have hsplitm := intervalIntegral.integral_add_adjacent_intervals
    (hmc.intervalIntegrable (μ := volume) 0 T₁) (hmc.intervalIntegrable (μ := volume) T₁ c)
  have hmin := int_min_phi5 ha hc
  rw [← hw] at hmin
  have hlam' : 2 * w / a = lam := rfl
  rw [hlam'] at hmin
  rw [hmin] at hsplitm
  linarith

/-! ## The outer red pairs through the red tail: a triangle Fubini -/

/-- the triangle kernel `r(ω − p) μ(p)` on `p < ω` -/
def Kt (r μ : ℝ → ℝ) (ω p : ℝ) : ℝ := if p < ω then r (ω - p) * μ p else 0

lemma Kt_meas (hr : Col r) (hμ : Col μ) : Measurable (fun z : ℝ × ℝ => Kt r μ z.1 z.2) := by
  unfold Kt
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_snd measurable_fst
  · exact (hr.meas.comp (measurable_fst.sub measurable_snd)).mul (hμ.meas.comp measurable_snd)

lemma Kt_abs (hr : Col r) (hμ : Col μ) (ω p : ℝ) : |Kt r μ ω p| ≤ 1 := by
  unfold Kt; split_ifs
  · exact abs_mul_le_one (hr.abs_le _) (hμ.abs_le _)
  · simp

lemma ii_Kt_p (hr : Col r) (hμ : Col μ) (ω u v : ℝ) :
    IntervalIntegrable (fun p => Kt r μ ω p) volume u v :=
  ii_of_bound ((Kt_meas hr hμ).comp (measurable_const.prodMk measurable_id))
    (fun p => Kt_abs hr hμ ω p) u v

lemma ii_Kt_ω (hr : Col r) (hμ : Col μ) (p u v : ℝ) :
    IntervalIntegrable (fun ω => Kt r μ ω p) volume u v :=
  ii_of_bound ((Kt_meas hr hμ).comp (measurable_id.prodMk measurable_const))
    (fun ω => Kt_abs hr hμ ω p) u v

/-- integrating the kernel in `p` -/
lemma Kt_int_p (hr : Col r) (hμ : Col μ) {L C ω : ℝ} (h0 : L ≤ ω) (h1 : ω ≤ C) :
    ∫ p in L..C, Kt r μ ω p = ∫ p in L..ω, r (ω - p) * μ p := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_Kt_p hr hμ ω L ω)
    (ii_Kt_p hr hμ ω ω C)]
  have hz : ∫ p in ω..C, Kt r μ ω p = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun p hp => ?_)
    rw [Set.uIoc_of_le h1] at hp
    simp only [Kt]; rw [if_neg (not_lt.mpr hp.1.le)]
  rw [hz, add_zero]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(Set.countable_singleton ω).ae_notMem volume] with p hpω hmem
  rw [Set.uIoc_of_le h0] at hmem
  have hne : p ≠ ω := by simpa using hpω
  have hlt : p < ω := lt_of_le_of_ne hmem.2 hne
  simp only [Kt, if_pos hlt]

/-- integrating the kernel in `ω` -/
lemma Kt_int_ω (hr : Col r) (hμ : Col μ) {L C p : ℝ} (h0 : L ≤ p) (h1 : p ≤ C) :
    ∫ ω in L..C, Kt r μ ω p = μ p * Q r (C - p) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_Kt_ω hr hμ p L p)
    (ii_Kt_ω hr hμ p p C)]
  have hz : ∫ ω in L..p, Kt r μ ω p = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun ω hω => ?_)
    rw [Set.uIoc_of_le h0] at hω
    simp only [Kt]; rw [if_neg (not_lt.mpr hω.2)]
  rw [hz, zero_add]
  have e1 : ∫ ω in p..C, Kt r μ ω p = ∫ ω in p..C, μ p * r (ω - p) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun ω hω => ?_)
    rw [Set.uIoc_of_le h1] at hω
    simp only [Kt]; rw [if_pos hω.1]; ring
  rw [e1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun u => r u) p, sub_self]
  rfl

/-- Fubini for the triangle kernel on a square -/
lemma Kt_swap (hr : Col r) (hμ : Col μ) (L C : ℝ) :
    ∫ ω in L..C, ∫ p in L..C, Kt r μ ω p = ∫ p in L..C, ∫ ω in L..C, Kt r μ ω p := by
  apply intervalIntegral_intervalIntegral_swap
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ ?_ <;>
      · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · exact (Kt_meas hr hμ).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun z => by
      simpa [Real.norm_eq_abs, Function.uncurry] using Kt_abs hr hμ z.1 z.2)

/-- **the outer red pairs through a red tail**: if `RRe ≤ BBe` on `[L, a]`, `a/2 ≤ L ≤ a`, then
  `Ext ≥ (2/a) ∫_L^a μ(p) Q(a − p) dp` (each red `p` pairs with the red summands below `a − p`) -/
theorem ext_tri (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {L : ℝ} (hL1 : a / 2 ≤ L) (hL2 : L ≤ a)
    (hext : ∀ ω ∈ Icc L a, RRe (rd a μ q) (a / 2) ω ≤ BBe (rd a μ q) (a / 2) ω) :
    (2 / a) * ∫ p in L..a, μ p * Q (rd a μ q) (a - p)
      ≤ ∫ ω in (a / 2)..(2 * (a / 2)), min (RRe (rd a μ q) (a / 2) ω) (BBe (rd a μ q) (a / 2) ω) := by
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha hμ hq
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha
  set Y := a / 2 with hYdef
  have h2Y : 2 * Y = a := by rw [hYdef]; ring
  have hY0 : 0 ≤ Y := by positivity
  -- step 1: `Ext ≥ ∫_L^a RRe`
  have hRRe_i : IntervalIntegrable (RRe r Y) volume L a := by
    refine ii_of_bound_on (measurable_RRe hr Y) hL2 (C := 3 * Y) (fun ω hω => ?_)
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have b1 := abs_int_Hk_le hr Y ω hY0
    have r0 := RR_nonneg hr hω0
    have r1 := RR_le hr hω0
    have e1 : RRe r Y ω = RR r ω - ∫ ξ in (0:ℝ)..Y, Hk r Y ω ξ := rfl
    rw [abs_le] at b1 ⊢
    rw [e1]
    constructor <;> linarith [hω.2]
  have hExt1 : ∫ ω in L..a, RRe r Y ω ≤ ∫ ω in Y..(2 * Y), min (RRe r Y ω) (BBe r Y ω) := by
    rw [h2Y]
    have hi := ii_min_RRe hr hY0
    rw [h2Y] at hi
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (by rw [uIcc_of_le hL1, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hL2))
      (hi.mono_set (by rw [uIcc_of_le hL2, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hL1 le_rfl))]
    have hnn : 0 ≤ ∫ ω in Y..L, min (RRe r Y ω) (BBe r Y ω) := by
      apply intervalIntegral.integral_nonneg hL1
      intro ω hω
      exact le_min (RRe_nonneg hr hY0 hω.1 (by linarith [hω.2]))
        (RRe_nonneg hr.compl hY0 hω.1 (by linarith [hω.2]))
    have heq : ∫ ω in L..a, min (RRe r Y ω) (BBe r Y ω) = ∫ ω in L..a, RRe r Y ω := by
      apply intervalIntegral.integral_congr
      intro ω hω
      rw [uIcc_of_le hL2] at hω
      exact min_eq_left (hext ω hω)
    rw [heq]; linarith
  -- step 2: `RRe(ω) ≥ (2/a) ∫_L^a Kt(ω, ·)` on `[L, a]`
  have hKi : IntervalIntegrable (fun ω => ∫ p in L..a, Kt r μ ω p) volume L a := by
    have hm : Measurable (fun ω => ∫ p in L..a, Kt r μ ω p) :=
      measurable_int_const (F := fun ω p => Kt r μ ω p) (Kt_meas hr hμ) L a
    refine ii_of_bound (C := a - L) hm (fun ω => ?_) L a
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := L) (b := a) (C := 1)
      (f := fun p => Kt r μ ω p) (fun p _ => by simpa [Real.norm_eq_abs] using Kt_abs hr hμ ω p)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ a - L)] at this
    simpa using this
  have hExt2 : (2 / a) * ∫ ω in L..a, ∫ p in L..a, Kt r μ ω p ≤ ∫ ω in L..a, RRe r Y ω := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hL2 (hKi.const_mul _) hRRe_i
    intro ω hω
    have h1 : Y ≤ ω := by linarith [hω.1]
    have h2 : ω ≤ 2 * Y := by rw [h2Y]; exact hω.2
    rw [RRe_eq hr hY0 h1 h2, Kt_int_p hr hμ hω.1 hω.2]
    -- substitution `p = ω − y`
    have hsub : ∫ y in (0:ℝ)..(ω - L), r y * μ (ω - y) = ∫ p in L..ω, r (ω - p) * μ p := by
      have e := intervalIntegral.integral_comp_sub_left (fun p => r (ω - p) * μ p) ω
        (a := 0) (b := ω - L)
      simp only [sub_sub_cancel, sub_zero] at e
      exact e
    rw [← hsub]
    have hle : ∫ y in (0:ℝ)..(ω - L), r y * r (ω - y) ≤ ∫ y in (0:ℝ)..(ω - Y), r y * r (ω - y) :=
      intervalIntegral.integral_mono_interval le_rfl (by linarith [hω.1]) (by linarith)
        (Filter.Eventually.of_forall (fun y => mul_nonneg (hr.nonneg _) (hr.nonneg _)))
        (ii_conv hr ω 0 (ω - Y))
    have hpt : ∫ y in (0:ℝ)..(ω - L), r y * μ (ω - y) / a ≤ ∫ y in (0:ℝ)..(ω - L), r y * r (ω - y) := by
      apply intervalIntegral.integral_mono_on (by linarith [hω.1])
      · exact (ii_of_bound (C := 1) ((hr.meas).mul (hμ.meas.comp (measurable_const.sub measurable_id)))
            (fun y => abs_mul_le_one (hr.abs_le _) (hμ.abs_le _)) 0 (ω - L)).div_const a
      · exact ii_conv hr ω 0 (ω - L)
      intro y _
      have : μ (ω - y) / a ≤ r (ω - y) := by
        simp only [hrdef, rd]
        have := mul_nonneg hk1 (hq.nonneg (ω - y)); linarith
      have hy := hr.nonneg y
      calc r y * μ (ω - y) / a = r y * (μ (ω - y) / a) := by ring
        _ ≤ r y * r (ω - y) := mul_le_mul_of_nonneg_left this hy
    have e : ∫ y in (0:ℝ)..(ω - L), r y * μ (ω - y) / a
        = (1 / a) * ∫ y in (0:ℝ)..(ω - L), r y * μ (ω - y) := by
      rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
      intro y _; simp only; ring
    rw [e] at hpt
    have : 2 / a * ∫ y in (0:ℝ)..(ω - L), r y * μ (ω - y)
        = 2 * ((1 / a) * ∫ y in (0:ℝ)..(ω - L), r y * μ (ω - y)) := by ring
    linarith
  -- step 3: Fubini
  have hExt3 : ∫ ω in L..a, ∫ p in L..a, Kt r μ ω p = ∫ p in L..a, μ p * Q r (a - p) := by
    rw [Kt_swap hr hμ]
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le hL2] at hp
    exact Kt_int_ω hr hμ hp.1 hp.2
  rw [hExt3] at hExt2
  linarith

/-! ## The half-red deficit with the exact slopes -/

/-- `∫_{2c}^1 min(ω − 2c, 2a(1 − ω)) dω = a(1 − 2c)²/(2a + 1)` -/
lemma int_min_H (ha : 0 < a) {c : ℝ} (hc : 2 * c ≤ 1) :
    ∫ ω in (2 * c)..1, min (ω - 2 * c) (2 * a * (1 - ω)) = a * (1 - 2 * c) ^ 2 / (2 * a + 1) := by
  have h2a : 0 < 2 * a + 1 := by linarith
  set wc := (2 * a + 2 * c) / (2 * a + 1) with hwc
  have hw1 : 2 * c ≤ wc := by
    rw [hwc, le_div_iff₀ h2a]; nlinarith
  have hw2 : wc ≤ 1 := by
    rw [hwc, div_le_iff₀ h2a]; linarith
  have hcont : Continuous (fun ω : ℝ => min (ω - 2 * c) (2 * a * (1 - ω))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (2 * c) wc)
    (hcont.intervalIntegrable wc 1)]
  have l1 : ∫ ω in (2 * c)..wc, min (ω - 2 * c) (2 * a * (1 - ω))
      = ∫ ω in (2 * c)..wc, (1 * ω + (-(2 * c))) := by
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [uIcc_of_le hw1] at hω
    simp only
    rw [min_eq_left]
    · ring
    have : ω * (2 * a + 1) ≤ 2 * a + 2 * c := by
      have := hω.2; rw [hwc, le_div_iff₀ h2a] at this; linarith
    nlinarith
  have l2 : ∫ ω in wc..1, min (ω - 2 * c) (2 * a * (1 - ω))
      = ∫ ω in wc..1, ((-(2 * a)) * ω + 2 * a) := by
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [uIcc_of_le hw2] at hω
    simp only
    rw [min_eq_right]
    · ring
    have : 2 * a + 2 * c ≤ ω * (2 * a + 1) := by
      have := hω.1; rw [hwc, div_le_iff₀ h2a] at this; linarith
    nlinarith
  rw [l1, l2, int_affine, int_affine, hwc]
  field_simp
  ring

/-- **the half-red deficit, exact slopes**: for a balanced point `c ∈ [2/5, 1/2)` with
  `RRe ≤ BBe` on `[2ac, a]`, with `M₂ = (1/a)∫_{2c}^1 μ`, `g = (1 − 1/a)∫_{2c}^{a/2} q` and
  `β₂ = β(a(1 − 2c))`:
  `W₁ + Ext ≥ a(1 − 2c)²/(2a + 1) − 2(1 − 2c)(M₂ + g + β₂)` -/
theorem H5_bound (hμ : Col μ) (hq : Col q) (ha : 8 ≤ a) {c : ℝ} (hc1 : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hext : ∀ ω ∈ Icc (2 * a * c) a, RRe (rd a μ q) (a / 2) ω ≤ BBe (rd a μ q) (a / 2) ω) :
    a * (1 - 2 * c) ^ 2 / (2 * a + 1)
      - 2 * (1 - 2 * c) * ((1 / a) * (∫ s in (2 * c)..1, μ s)
          + (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s)
          + (a * (1 - 2 * c) - Q (rd a μ q) (a * (1 - 2 * c))))
      ≤ (∫ ω in (2 * c)..1, (1 - μ (a * ω)) * max (-Pf (rd a μ q) ω) 0)
        + ∫ ω in (a / 2)..(2 * (a / 2)), min (RRe (rd a μ q) (a / 2) ω) (BBe (rd a μ q) (a / 2) ω) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have h2c1 : 2 * c ≤ 1 := by linarith
  have h1Y : 1 ≤ a / 2 := by linarith
  set M2 := (1 / a) * ∫ s in (2 * c)..1, μ s with hM2
  set g := (1 - 1 / a) * ∫ s in (2 * c)..(a / 2), q s with hg
  set β₂ := a * (1 - 2 * c) - Q r (a * (1 - 2 * c)) with hβ₂
  have hM20 : 0 ≤ M2 := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg h2c1 (fun s _ => hμ.nonneg s))
  have hg0 : 0 ≤ g := mul_nonneg hk1
    (intervalIntegral.integral_nonneg (by linarith) (fun s _ => hq.nonneg s))
  have hβ₂0 : 0 ≤ β₂ := by
    have := Q_le hr (show 0 ≤ a * (1 - 2 * c) by nlinarith); rw [hβ₂]; linarith
  set E := 2 * (M2 + g) + 2 * β₂ with hE
  -- the blue sums: `P₋(ω) ≥ (ω − 2c) − 2(M₂ + g)` on `[2c, 1]`
  have hPm : ∀ ω, 2 * c ≤ ω → ω ≤ 1 → (ω - 2 * c) - 2 * (M2 + g) ≤ max (-Pf r ω) 0 := by
    intro ω h1 h2
    have hQ : Q r ω = c + ∫ s in (2 * c)..ω, r s := by
      have h' := Q_sub hr (2 * c) ω; rw [hbal] at h'; linarith
    have hsplit := int_rd_split hμ hq (2 * c) ω (a := a)
    rw [← hrdef] at hsplit
    have hμle : (1 / a) * ∫ s in (2 * c)..ω, μ s ≤ M2 :=
      mul_le_mul_of_nonneg_left (int_sub_le hμ le_rfl h1 h2) (by positivity)
    have hqle : (1 - 1 / a) * ∫ s in (2 * c)..ω, q s ≤ g :=
      mul_le_mul_of_nonneg_left (int_sub_le hq le_rfl h1 (by linarith)) hk1
    refine le_trans ?_ (le_max_left _ _)
    unfold Pf; rw [hQ, hsplit]
    linarith
  -- the red tail: `Q(a − aω) ≥ a(1 − ω) − β₂` on `[2c, 1]`
  have hQa : ∀ ω, 2 * c ≤ ω → ω ≤ 1 → a * (1 - ω) - β₂ ≤ Q r (a - a * ω) := by
    intro ω h1 h2
    have hb := blue_mono hr (show a - a * ω ≤ a * (1 - 2 * c) by nlinarith)
    rw [hβ₂]
    have e : a - a * ω = a * (1 - ω) := by ring
    rw [e] at hb ⊢
    linarith
  -- `Ext ≥ 2 ∫_{2c}^1 μ(aω) Q(a − aω)`
  have hET := ext_tri hμ hq ha1 (L := 2 * a * c) (by nlinarith) (by nlinarith) hext
  rw [← hrdef] at hET
  have hcv : ∫ ω in (2 * c)..1, μ (a * ω) * Q r (a - a * ω)
      = (1 / a) * ∫ p in (2 * a * c)..a, μ p * Q r (a - p) := by
    have e := intervalIntegral.integral_comp_mul_left (fun p => μ p * Q r (a - p)) (ne_of_gt ha0)
      (a := 2 * c) (b := 1)
    simp only [smul_eq_mul, mul_one] at e
    rw [show a * (2 * c) = 2 * a * c by ring] at e
    rw [e, one_div]
  -- integrability
  have hmμ : Measurable (fun ω => μ (a * ω)) := hμ.meas.comp (measurable_const_mul a)
  have iμ : ∀ u v, IntervalIntegrable (fun ω => μ (a * ω)) volume u v := fun u v =>
    ii_of_bound (C := 1) hmμ (fun _ => hμ.abs_le _) u v
  have iν : ∀ u v, IntervalIntegrable (fun ω => 1 - μ (a * ω)) volume u v := fun u v =>
    intervalIntegrable_const.sub (iμ u v)
  have iX : IntervalIntegrable (fun ω => (1 - μ (a * ω)) * ((ω - 2 * c) - 2 * (M2 + g))) volume (2 * c) 1 :=
    (iν _ _).mul_continuousOn (by fun_prop : Continuous fun ω : ℝ => (ω - 2 * c) - 2 * (M2 + g)).continuousOn
  have iZ : IntervalIntegrable (fun ω => μ (a * ω) * (a * (1 - ω) - β₂)) volume (2 * c) 1 :=
    (iμ _ _).mul_continuousOn (by fun_prop : Continuous fun ω : ℝ => a * (1 - ω) - β₂).continuousOn
  have iQ : IntervalIntegrable (fun ω => μ (a * ω) * Q r (a - a * ω)) volume (2 * c) 1 :=
    (iμ _ _).mul_continuousOn
      ((continuous_Q hr).comp (by fun_prop : Continuous fun ω : ℝ => a - a * ω)).continuousOn
  -- W₁ part
  have hW : ∫ ω in (2 * c)..1, (1 - μ (a * ω)) * ((ω - 2 * c) - 2 * (M2 + g))
      ≤ ∫ ω in (2 * c)..1, (1 - μ (a * ω)) * max (-Pf r ω) 0 := by
    apply intervalIntegral.integral_mono_on h2c1 iX (ii_nu_neg hμ hr _ _)
    intro ω hω
    exact mul_le_mul_of_nonneg_left (hPm ω hω.1 hω.2) (by linarith [hμ.le_one (a * ω)])
  -- Ext part
  have hZ : ∫ ω in (2 * c)..1, μ (a * ω) * (a * (1 - ω) - β₂)
      ≤ ∫ ω in (2 * c)..1, μ (a * ω) * Q r (a - a * ω) := by
    apply intervalIntegral.integral_mono_on h2c1 iZ iQ
    intro ω hω
    exact mul_le_mul_of_nonneg_left (hQa ω hω.1 hω.2) (hμ.nonneg _)
  -- the pointwise minimum
  have hcm : Continuous (fun ω : ℝ => min (ω - 2 * c) (2 * a * (1 - ω)) - E) := by fun_prop
  have hmix : ∫ ω in (2 * c)..1, (min (ω - 2 * c) (2 * a * (1 - ω)) - E)
      ≤ (∫ ω in (2 * c)..1, (1 - μ (a * ω)) * ((ω - 2 * c) - 2 * (M2 + g)))
        + 2 * ∫ ω in (2 * c)..1, μ (a * ω) * (a * (1 - ω) - β₂) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add iX (iZ.const_mul 2)]
    apply intervalIntegral.integral_mono_on h2c1 (hcm.intervalIntegrable _ _) (iX.add (iZ.const_mul 2))
    intro ω _
    have hm0 := hμ.nonneg (a * ω)
    have hm1 := hμ.le_one (a * ω)
    set m := min (ω - 2 * c) (2 * a * (1 - ω)) with hm
    have k1 : m ≤ ω - 2 * c := min_le_left _ _
    have k2 : m ≤ 2 * a * (1 - ω) := min_le_right _ _
    have kX : m - E ≤ (ω - 2 * c) - 2 * (M2 + g) := by rw [hE]; linarith
    have kZ : m - E ≤ 2 * (a * (1 - ω) - β₂) := by rw [hE]; linarith
    have := mul_le_mul_of_nonneg_left kX (show 0 ≤ 1 - μ (a * ω) by linarith)
    have := mul_le_mul_of_nonneg_left kZ hm0
    nlinarith
  have hval : ∫ ω in (2 * c)..1, (min (ω - 2 * c) (2 * a * (1 - ω)) - E)
      = a * (1 - 2 * c) ^ 2 / (2 * a + 1) - E * (1 - 2 * c) := by
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun ω : ℝ =>
        min (ω - 2 * c) (2 * a * (1 - ω))).intervalIntegrable _ _) intervalIntegrable_const,
      int_min_H ha0 h2c1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hET' : 2 * ∫ ω in (2 * c)..1, μ (a * ω) * Q r (a - a * ω)
      ≤ ∫ ω in (a / 2)..(2 * (a / 2)), min (RRe r (a / 2) ω) (BBe r (a / 2) ω) := by
    rw [hcv]
    have : 2 * ((1 / a) * ∫ p in (2 * a * c)..a, μ p * Q r (a - p))
        = (2 / a) * ∫ p in (2 * a * c)..a, μ p * Q r (a - p) := by ring
    linarith
  have hEexp : E * (1 - 2 * c) = 2 * (1 - 2 * c) * (M2 + g + β₂) := by rw [hE]; ring
  linarith

end Asym
