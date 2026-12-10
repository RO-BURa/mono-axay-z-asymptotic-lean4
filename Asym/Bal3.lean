/-
  Asym.Bal3 — Theorem G, part 3 (SECOND_ORDER.md §6.2 (b), (c) and the excess in (f)).

  * the tiny sums:  W₀ ≥ (1/a)∫₀^c μ(x)(x/a) − (2c/a) β(c/a),   β(x) = x − Q(x);
  * the P₋ errors near 0 and near 2c (balanced `c`, `T ≥ 2β(c)`):
      ∫₀^c P₋ ≤ 2T β(T),   ∫_c^{2c} P₋ ≤ 2T (c − Q(2c − T));
  * the excess of Φ₀ over its pointwise minimum c²/(a(2a+1)).
-/
import Asym.Bal2

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-! ## Tiny sums -/

/-- **(b)**: `W₀ ≥ (1/a)∫₀^c μ(x)(x/a) − (2c/a) β(c/a)` -/
theorem W0_bound (hμ : Col μ) (hr : Col r) (ha : 1 ≤ a) {c : ℝ} (hc : 0 ≤ c) :
    (1 / a) * (∫ x in (0:ℝ)..c, μ x * (x / a)) - 2 * (c / a) * (c / a - Q r (c / a))
      ≤ ∫ ω in (0:ℝ)..(c / a), μ (a * ω) * max (Pf r ω) 0 := by
  have ha0 : 0 < a := by linarith
  have hca : 0 ≤ c / a := by positivity
  set β := c / a - Q r (c / a) with hβ
  have hW := int_W1 hμ ha0 hca (2 * β)
  rw [show a * (c / a) = c by field_simp] at hW
  rw [show 2 * (c / a) * β = c / a * (2 * β) by ring, ← hW]
  apply intervalIntegral.integral_mono_on hca
  · exact (ii_mu_mul_id hμ hca).sub intervalIntegrable_const
  · exact ii_mu_pos hμ hr 0 (c / a)
  intro ω hω
  have hb : ω - Q r ω ≤ β := blue_mono hr hω.2
  have hP : Pf r ω = ω - 2 * (ω - Q r ω) := by unfold Pf; ring
  have hm0 := hμ.nonneg (a * ω)
  have hm1 := hμ.le_one (a * ω)
  have hbl0 : 0 ≤ ω - Q r ω := by linarith [Q_le hr hω.1]
  have : μ (a * ω) * (Pf r ω) ≤ μ (a * ω) * max (Pf r ω) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hm0
  have : μ (a * ω) * (ω - Q r ω) ≤ β := by nlinarith
  rw [hP] at *
  nlinarith

/-! ## The P₋ errors -/

/-- **(c), near 0**: `∫₀^c P₋ ≤ 2T β(T)` when `2β(c) ≤ T ≤ c` -/
theorem E2_bound (hr : Col r) {c T : ℝ} (hT0 : 0 ≤ T) (hTc : T ≤ c)
    (hT : 2 * (c - Q r c) ≤ T) :
    ∫ t in (0:ℝ)..c, max (-Pf r t) 0 ≤ 2 * T * (T - Q r T) := by
  have hcont : Continuous (fun t => max (-Pf r t) 0) := (continuous_Pf hr).neg.max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 T)
    (hcont.intervalIntegrable T c)]
  have z : ∫ t in T..c, max (-Pf r t) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro t ht
    rw [uIcc_of_le hTc] at ht
    simp only
    have hb := blue_mono hr ht.2
    unfold Pf
    exact max_eq_right (by linarith [ht.1])
  rw [z, add_zero]
  have h := intervalIntegral.integral_mono_on hT0 (hcont.intervalIntegrable 0 T)
    (intervalIntegrable_const : IntervalIntegrable (fun _ => 2 * (T - Q r T)) volume 0 T)
    (fun t ht => by
      have hb := blue_mono hr ht.2
      have hq0 : Q r t ≤ t := Q_le hr ht.1
      have ht0 := ht.1
      unfold Pf
      exact max_le (by linarith) (by linarith))
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  linarith

/-- **(c), near 2c**: `∫_c^{2c} P₋ ≤ 2T (c − Q(2c − T))` when `Q(2c) = c`, `2β(c) ≤ T ≤ c` -/
theorem E3_bound (hr : Col r) {c T : ℝ} (hT0 : 0 ≤ T) (hTc : T ≤ c)
    (hbal : Q r (2 * c) = c) (hT : 2 * (c - Q r c) ≤ T) :
    ∫ t in c..(2 * c), max (-Pf r t) 0 ≤ 2 * T * (c - Q r (2 * c - T)) := by
  have hcont : Continuous (fun t => max (-Pf r t) 0) := (continuous_Pf hr).neg.max continuous_const
  have h1 : c ≤ 2 * c - T := by linarith
  have h2 : 2 * c - T ≤ 2 * c := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable c (2 * c - T))
    (hcont.intervalIntegrable (2 * c - T) (2 * c))]
  have z : ∫ t in c..(2 * c - T), max (-Pf r t) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro t ht
    rw [uIcc_of_le h1] at ht
    simp only
    -- the red mass of [t, 2c] is at most that of [c, 2c] = β(c)
    have hm := Q_mono hr ht.1
    unfold Pf
    exact max_eq_right (by linarith [ht.2])
  rw [z, zero_add]
  have h := intervalIntegral.integral_mono_on h2 (hcont.intervalIntegrable (2 * c - T) (2 * c))
    (intervalIntegrable_const :
      IntervalIntegrable (fun _ => 2 * (c - Q r (2 * c - T))) volume (2 * c - T) (2 * c))
    (fun t ht => by
      have hm := Q_mono hr ht.1
      have hm2 := Q_mono hr ht.2
      unfold Pf
      exact max_le (by linarith [ht.2]) (by linarith))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  have e : (2 * c - (2 * c - T)) = T := by ring
  rw [e] at h
  linarith

/-! ## The pointwise minimum of Φ₀ and its excess -/

/-- `∫₀^c min(x/a², (2/a)(c − x)) = c²/(a(2a+1))` -/
lemma int_min_phi (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in (0:ℝ)..c, min (x / a ^ 2) (2 / a * (c - x)) = c ^ 2 / (a * (2 * a + 1)) := by
  set ts := 2 * a * c / (2 * a + 1) with hts
  have h2a : 0 < 2 * a + 1 := by positivity
  have hts0 : 0 ≤ ts := by positivity
  have htsc : ts ≤ c := by
    rw [hts, div_le_iff₀ h2a]; nlinarith
  have hcont : Continuous (fun x : ℝ => min (x / a ^ 2) (2 / a * (c - x))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 ts)
    (hcont.intervalIntegrable ts c)]
  have l1 : ∫ x in (0:ℝ)..ts, min (x / a ^ 2) (2 / a * (c - x)) = ∫ x in (0:ℝ)..ts, (1 / a) * (x / a) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hts0] at hx
    simp only
    have : x / a ^ 2 ≤ 2 / a * (c - x) := by
      rw [div_le_iff₀ (by positivity)]
      have hx2 : x * (2 * a + 1) ≤ 2 * a * c := by
        have := hx.2; rw [hts, le_div_iff₀ h2a] at this; linarith
      have e : 2 / a * (c - x) * a ^ 2 = 2 * a * (c - x) := by field_simp
      rw [e]; nlinarith
    rw [min_eq_left this]; field_simp
  have l2 : ∫ x in ts..c, min (x / a ^ 2) (2 / a * (c - x)) = ∫ x in ts..c, (1 / a) * (2 * (c - x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le htsc] at hx
    simp only
    have : 2 / a * (c - x) ≤ x / a ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hx2 : 2 * a * c ≤ x * (2 * a + 1) := by
        have := hx.1; rw [hts, div_le_iff₀ h2a] at this; linarith
      have e : 2 / a * (c - x) * a ^ 2 = 2 * a * (c - x) := by field_simp
      rw [e]; nlinarith
    rw [min_eq_right this]; field_simp
  rw [l1, l2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← mul_add, final_integral ha c]
  field_simp

/-- **the excess of Φ₀**: for `0 ≤ T₁ ≤ t* = 2ac/(2a+1)`,
  `Φ₀ ≥ c²/(a(2a+1)) + ((2/a)(c − T₁) − T₁/a²) ∫₀^{T₁} (1 − μ)` -/
theorem phi0_excess (hμ : Col μ) (ha : 0 < a) {c T₁ : ℝ} (hc : 0 ≤ c) (hT0 : 0 ≤ T₁)
    (hT1 : T₁ ≤ 2 * a * c / (2 * a + 1)) :
    c ^ 2 / (a * (2 * a + 1)) + (2 / a * (c - T₁) - T₁ / a ^ 2) * ∫ x in (0:ℝ)..T₁, (1 - μ x)
      ≤ ∫ x in (0:ℝ)..c, (μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (c - x)) := by
  have h2a : 0 < 2 * a + 1 := by positivity
  have hTc : T₁ ≤ c := by
    refine hT1.trans ?_
    rw [div_le_iff₀ h2a]; nlinarith
  have hν : ∀ u v, IntervalIntegrable (fun x => 1 - μ x) volume u v := fun u v =>
    intervalIntegrable_const.sub (ii_col hμ u v)
  set F : ℝ → ℝ := fun x => μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (c - x) with hF
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v =>
    ((ii_col hμ u v).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x / a ^ 2).continuousOn
      |>.congr (by intro x _; simp only; ring)).add
      (((hν u v).const_mul (2 / a)).mul_continuousOn (by fun_prop))
  have hmc : Continuous (fun x : ℝ => min (x / a ^ 2) (2 / a * (c - x))) := by fun_prop
  set gT := 2 / a * (c - T₁) - T₁ / a ^ 2 with hgT
  -- on [0, T₁]: F ≥ x/a² + (1 − μ) gT and the minimum is x/a²
  have hlo : (∫ x in (0:ℝ)..T₁, min (x / a ^ 2) (2 / a * (c - x)))
      + gT * ∫ x in (0:ℝ)..T₁, (1 - μ x) ≤ ∫ x in (0:ℝ)..T₁, F x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hmc.intervalIntegrable _ _) ((hν _ _).const_mul _)]
    apply intervalIntegral.integral_mono_on hT0
      ((hmc.intervalIntegrable _ _).add ((hν _ _).const_mul _)) (hFi _ _)
    intro x hx
    have hm0 := hμ.nonneg x
    have hm1 := hμ.le_one x
    have hgx : gT ≤ 2 / a * (c - x) - x / a ^ 2 := by
      have e : 2 / a * (c - x) - x / a ^ 2 - gT = (T₁ - x) * (2 / a + 1 / a ^ 2) := by
        rw [hgT]; ring
      have : 0 ≤ (T₁ - x) * (2 / a + 1 / a ^ 2) :=
        mul_nonneg (by linarith [hx.2]) (by positivity)
      linarith
    have hmin : min (x / a ^ 2) (2 / a * (c - x)) ≤ x / a ^ 2 := min_le_left _ _
    have hF' : F x = x / a ^ 2 + (1 - μ x) * (2 / a * (c - x) - x / a ^ 2) := by
      simp only [hF]; ring
    rw [hF']
    have : (1 - μ x) * gT ≤ (1 - μ x) * (2 / a * (c - x) - x / a ^ 2) :=
      mul_le_mul_of_nonneg_left hgx (by linarith)
    linarith
  -- on [T₁, c]: F ≥ min
  have hhi : ∫ x in T₁..c, min (x / a ^ 2) (2 / a * (c - x)) ≤ ∫ x in T₁..c, F x := by
    apply intervalIntegral.integral_mono_on hTc (hmc.intervalIntegrable _ _) (hFi _ _)
    intro x _
    have hm0 := hμ.nonneg x
    have hm1 := hμ.le_one x
    rcases le_total (x / a ^ 2) (2 / a * (c - x)) with h | h
    · rw [min_eq_left h]
      have e : F x = x / a ^ 2 + (1 - μ x) * (2 / a * (c - x) - x / a ^ 2) := by simp only [hF]; ring
      have : 0 ≤ (1 - μ x) * (2 / a * (c - x) - x / a ^ 2) := mul_nonneg (by linarith) (by linarith)
      linarith
    · rw [min_eq_right h]
      have e : F x = 2 / a * (c - x) + μ x * (x / a ^ 2 - 2 / a * (c - x)) := by simp only [hF]; ring
      have : 0 ≤ μ x * (x / a ^ 2 - 2 / a * (c - x)) := mul_nonneg hm0 (by linarith)
      linarith
  have hsplitF := intervalIntegral.integral_add_adjacent_intervals (hFi 0 T₁) (hFi T₁ c)
  have hsplitm := intervalIntegral.integral_add_adjacent_intervals
    (hmc.intervalIntegrable (μ := volume) 0 T₁) (hmc.intervalIntegrable (μ := volume) T₁ c)
  rw [int_min_phi ha hc] at hsplitm
  linarith

end Asym
