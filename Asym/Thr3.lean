/-
  Asym.Thr3 — Proposition T, part 3: the half-red deficit (windows W4 = [2B, 1] and
  W5 = [2aB, a]) when the threshold `B = 1/2 − δ` lies below `1/2`.
-/
import Asym.Thr2

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ : ℝ → ℝ} {a B : ℝ}

/-- Fubini for `(ω, y) ↦ μ(ω − y)` on a rectangle -/
lemma mu_shift_swap (hμ : Col μ) (u v c d : ℝ) :
    ∫ ω in u..v, ∫ y in c..d, μ (ω - y) = ∫ y in c..d, ∫ ω in u..v, μ (ω - y) := by
  apply intervalIntegral_intervalIntegral_swap
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ ?_ <;>
      · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · exact (hμ.meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun p => by
      simpa [Real.norm_eq_abs, Function.uncurry] using hμ.abs_le (p.1 - p.2))

lemma measurable_int_shift (hμ : Col μ) (c d : ℝ) :
    Measurable (fun ω => ∫ y in c..d, μ (ω - y)) := by
  have hF : Measurable (fun p : ℝ × ℝ => μ (p.1 - p.2)) :=
    hμ.meas.comp (measurable_fst.sub measurable_snd)
  have h1 := measurable_setIntegral_Ioc (F := fun y ω => μ (ω - y))
    hF (fun _ => c) (fun _ => d) measurable_const measurable_const
  have h2 := measurable_setIntegral_Ioc (F := fun y ω => μ (ω - y))
    hF (fun _ => d) (fun _ => c) measurable_const measurable_const
  have e : (fun ω => ∫ y in c..d, μ (ω - y))
      = fun ω => (∫ y in Ioc c d, μ (ω - y)) - ∫ y in Ioc d c, μ (ω - y) := by
    funext ω; rw [intervalIntegral]
  rw [e]; exact h1.sub h2

/-- integral of a nonnegative density over a sub-interval -/
lemma int_sub_le (hμ : Col μ) {u u' v' v : ℝ} (h1 : u ≤ u') (_h2 : u' ≤ v') (h3 : v' ≤ v) :
    ∫ x in u'..v', μ x ≤ ∫ x in u..v, μ x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col hμ u u') (ii_col hμ u' v),
    ← intervalIntegral.integral_add_adjacent_intervals (ii_col hμ u' v') (ii_col hμ v' v)]
  have n1 : 0 ≤ ∫ x in u..u', μ x := intervalIntegral.integral_nonneg h1 (fun x _ => hμ.nonneg x)
  have n2 : 0 ≤ ∫ x in v'..v, μ x := intervalIntegral.integral_nonneg h3 (fun x _ => hμ.nonneg x)
  linarith

/-- **the half-red deficit**: for `B = 1/2 − δ ∈ [1/3, 1/2)`, the windows `[2B, 1]` and
`[2aB, a]` together cost at least `(1 − 1/a)² (2δ − δ/a)² / 2` -/
theorem Thr.half_red_deficit (ht : Thr q a B) (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 4 ≤ a)
    (hB1 : 1 / 3 ≤ B) (hB2 : B < 1 / 2) :
    (1 - 1 / a) ^ 2 * (2 * (1 / 2 - B) - (1 / 2 - B) / a) ^ 2 / 2
      ≤ (∫ ω in (2 * B)..1, cost a μ ρ (rd a μ q) ω)
        + ∫ ω in (2 * a * B)..a, cost a μ ρ (rd a μ q) ω := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hr := Col.rd ha1 hμ hq
  have hc := one_sub_inv_nonneg ha1
  have hc1 : 1 - 1 / a ≤ 1 := by have : 0 ≤ 1 / a := by positivity
                                 linarith
  set δ := 1 / 2 - B with hδ
  have hδ0 : 0 < δ := by linarith
  have hδB : δ < B := by linarith
  have h2aB : 1 ≤ 2 * a * B := by nlinarith
  have h2aBa : 2 * a * B ≤ a - δ := by nlinarith
  -- W4 pointwise and its integral in the variable p = aω
  set X : ℝ → ℝ := fun p => (1 - 1 / a) ^ 2 * (p / a - 2 * B) with hX
  have hW4 : ∫ ω in (2 * B)..1, (1 - μ (a * ω)) * ((1 - 1 / a) ^ 2 * (ω - 2 * B))
      ≤ ∫ ω in (2 * B)..1, cost a μ ρ (rd a μ q) ω := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · have : IntervalIntegrable (fun ω => 1 - μ (a * ω)) volume (2 * B) 1 :=
        intervalIntegrable_const.sub
          (ii_of_bound (C := 1) (hμ.meas.comp (measurable_const_mul a)) (fun _ => hμ.abs_le _) _ _)
      exact this.mul_continuousOn (by fun_prop)
    · exact ii_cost hμ hρ hr (by linarith) (by linarith)
    intro ω hω
    exact ht.cost_ge_coupled hμ hq hρ ha1 (by linarith) hω.1 hω.2 (by linarith [hω.2])
  have hW4v : ∫ ω in (2 * B)..1, (1 - μ (a * ω)) * ((1 - 1 / a) ^ 2 * (ω - 2 * B))
      = (1 / a) * ∫ p in (2 * a * B)..a, (1 - μ p) * X p := by
    have e : ∀ ω, (1 - μ (a * ω)) * ((1 - 1 / a) ^ 2 * (ω - 2 * B))
        = (fun p => (1 - μ p) * X p) (a * ω) := by
      intro ω; simp only [hX]; congr 2; field_simp
    simp_rw [e]
    rw [intervalIntegral.integral_comp_mul_left (fun p => (1 - μ p) * X p) (ne_of_gt ha0),
      smul_eq_mul, one_div, mul_one]
    congr 2; ring
  -- W5 pointwise and its integral
  have hW5 : ∫ ω in (2 * a * B)..a, 2 * (1 - 1 / a) * ((1 / a) * ∫ y in (0:ℝ)..δ, μ (ω - y))
      ≤ ∫ ω in (2 * a * B)..a, cost a μ ρ (rd a μ q) ω := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact ii_of_bound (C := 2 * (1 / a) * δ)
        (((measurable_int_shift hμ 0 δ).const_mul (1 / a)).const_mul (2 * (1 - 1 / a)))
        (fun ω => by
          have hb : |∫ y in (0:ℝ)..δ, μ (ω - y)| ≤ δ := by
            have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) (C := 1)
              (f := fun y => μ (ω - y)) (fun y _ => by
                simpa [Real.norm_eq_abs] using hμ.abs_le (ω - y))
            simpa [Real.norm_eq_abs, abs_of_nonneg hδ0.le] using this
          have hn : 0 ≤ ∫ y in (0:ℝ)..δ, μ (ω - y) :=
            intervalIntegral.integral_nonneg hδ0.le (fun y _ => hμ.nonneg (ω - y))
          rw [abs_of_nonneg hn] at hb
          have hn2 : 0 ≤ 2 * (1 - 1 / a) * ((1 / a) * ∫ y in (0:ℝ)..δ, μ (ω - y)) :=
            mul_nonneg (by positivity) (mul_nonneg (by positivity) hn)
          rw [abs_of_nonneg hn2]
          calc 2 * (1 - 1 / a) * (1 / a * ∫ y in (0:ℝ)..δ, μ (ω - y))
              ≤ 2 * 1 * (1 / a * δ) := by gcongr
            _ = 2 * (1 / a) * δ := by ring) _ _
    · exact ii_cost hμ hρ hr (by linarith) (by linarith)
    intro ω hω
    exact ht.cost_ge_free hμ hq hρ (by linarith) hδ0.le hδB hω.1 hω.2
  set M5 := ∫ p in (2 * a * B)..(a - δ), μ p with hM5
  have hW5v : 2 * (1 - 1 / a) * ((1 / a) * (δ * M5))
      ≤ ∫ ω in (2 * a * B)..a, 2 * (1 - 1 / a) * ((1 / a) * ∫ y in (0:ℝ)..δ, μ (ω - y)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      mu_shift_swap hμ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hpt : ∀ y ∈ Icc (0:ℝ) δ, M5 ≤ ∫ ω in (2 * a * B)..a, μ (ω - y) := by
      intro y hy
      rw [intervalIntegral.integral_comp_sub_right (fun x => μ x) y]
      exact int_sub_le hμ (by linarith [hy.1]) h2aBa (by linarith [hy.2])
    have hii : IntervalIntegrable (fun y => ∫ ω in (2 * a * B)..a, μ (ω - y)) volume 0 δ := by
      have hm : Measurable (fun y => ∫ ω in (2 * a * B)..a, μ (ω - y)) := by
        have hF : Measurable (fun p : ℝ × ℝ => μ (p.2 - p.1)) :=
          hμ.meas.comp (measurable_snd.sub measurable_fst)
        have h1 := measurable_setIntegral_Ioc (F := fun ω y => μ (ω - y))
          hF (fun _ => 2 * a * B) (fun _ => a) measurable_const measurable_const
        have h2 := measurable_setIntegral_Ioc (F := fun ω y => μ (ω - y))
          hF (fun _ => a) (fun _ => 2 * a * B) measurable_const measurable_const
        have e : (fun y => ∫ ω in (2 * a * B)..a, μ (ω - y))
            = fun y => (∫ ω in Ioc (2 * a * B) a, μ (ω - y)) - ∫ ω in Ioc a (2 * a * B), μ (ω - y) := by
          funext y; rw [intervalIntegral]
        rw [e]; exact h1.sub h2
      exact ii_of_bound (C := a) hm (fun y => by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 2 * a * B) (b := a)
          (C := 1) (f := fun ω => μ (ω - y)) (fun ω _ => by
            simpa [Real.norm_eq_abs] using hμ.abs_le (ω - y))
        rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith : (0:ℝ) ≤ a - 2 * a * B)] at this
        have hB0 : 0 ≤ 2 * a * B := by positivity
        calc |∫ ω in (2 * a * B)..a, μ (ω - y)| ≤ 1 * (a - 2 * a * B) := by
              simpa [Real.norm_eq_abs] using this
          _ ≤ a := by linarith) _ _
    have := intervalIntegral.integral_mono_on hδ0.le intervalIntegrable_const hii hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    linarith
  -- combine W4 and W5 on [2aB, a − δ]
  have hXnn : ∀ p, 2 * a * B ≤ p → 0 ≤ X p := by
    intro p hp; simp only [hX]
    apply mul_nonneg (by positivity)
    rw [sub_nonneg, le_div_iff₀ ha0]; linarith
  have hiX : ∀ u v, IntervalIntegrable (fun p => (1 - μ p) * X p) volume u v := fun u v =>
    ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hμ u v)).mul_continuousOn
      (by simp only [hX]; fun_prop)
  have hW4cut : ∫ p in (2 * a * B)..(a - δ), (1 - μ p) * X p
      ≤ ∫ p in (2 * a * B)..a, (1 - μ p) * X p := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hiX (2 * a * B) (a - δ))
      (hiX (a - δ) a)]
    have : 0 ≤ ∫ p in (a - δ)..a, (1 - μ p) * X p :=
      intervalIntegral.integral_nonneg (by linarith) (fun p hp =>
        mul_nonneg (by linarith [hμ.le_one p]) (hXnn p (by linarith [hp.1])))
    linarith
  have hmix : ∫ p in (2 * a * B)..(a - δ), X p
      ≤ ∫ p in (2 * a * B)..(a - δ), ((1 - μ p) * X p + 2 * (1 - 1 / a) * δ * μ p) := by
    apply intervalIntegral.integral_mono_on h2aBa
    · simp only [hX]; exact (by fun_prop : Continuous fun p => (1 - 1 / a) ^ 2 * (p / a - 2 * B)).intervalIntegrable _ _
    · exact (hiX _ _).add ((ii_col hμ _ _).const_mul _)
    intro p hp
    have hX0 := hXnn p hp.1
    have hXle : X p ≤ 2 * (1 - 1 / a) * δ := by
      simp only [hX]
      have k1 : p / a - 2 * B ≤ 2 * δ := by
        have k0 : p / a ≤ (a - δ) / a := div_le_div_of_nonneg_right hp.2 ha0.le
        have e2 : (a - δ) / a = 1 - δ / a := by field_simp
        have : 0 ≤ δ / a := by positivity
        linarith
      have k2 : 0 ≤ p / a - 2 * B := by rw [sub_nonneg, le_div_iff₀ ha0]; linarith [hp.1]
      calc (1 - 1 / a) ^ 2 * (p / a - 2 * B) = (1 - 1 / a) * ((1 - 1 / a) * (p / a - 2 * B)) := by ring
        _ ≤ (1 - 1 / a) * (1 * (2 * δ)) := by gcongr
        _ = 2 * (1 - 1 / a) * δ := by ring
    have hm0 := hμ.nonneg p
    nlinarith
  have hsplit : ∫ p in (2 * a * B)..(a - δ), ((1 - μ p) * X p + 2 * (1 - 1 / a) * δ * μ p)
      = (∫ p in (2 * a * B)..(a - δ), (1 - μ p) * X p) + 2 * (1 - 1 / a) * δ * M5 := by
    rw [intervalIntegral.integral_add (hiX _ _) ((ii_col hμ _ _).const_mul _),
      intervalIntegral.integral_const_mul]
  -- the value of ∫ X
  have hXval : ∫ p in (2 * a * B)..(a - δ), X p
      = (1 - 1 / a) ^ 2 * (((a - δ) ^ 2 - (2 * a * B) ^ 2) / (2 * a) - 2 * B * ((a - δ) - 2 * a * B)) := by
    simp only [hX]
    have h1 : IntervalIntegrable (fun x : ℝ => x / a) volume (2 * a * B) (a - δ) :=
      (continuous_id.div_const a).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1
      intervalIntegrable_const, intervalIntegral.integral_div, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    congr 1; field_simp
  have hfinal : (1 - 1 / a) ^ 2 * (2 * (1 / 2 - B) - (1 / 2 - B) / a) ^ 2 / 2
      = (1 / a) * ∫ p in (2 * a * B)..(a - δ), X p := by
    rw [hXval, hδ]; field_simp; ring
  rw [hfinal]
  rw [hW4v] at hW4
  have k1 : (1 / a) * ∫ p in (2 * a * B)..(a - δ), X p
      ≤ (1 / a) * ((∫ p in (2 * a * B)..(a - δ), (1 - μ p) * X p) + 2 * (1 - 1 / a) * δ * M5) := by
    rw [← hsplit]; exact mul_le_mul_of_nonneg_left hmix (by positivity)
  have k2 : (1 / a) * ∫ p in (2 * a * B)..(a - δ), (1 - μ p) * X p
      ≤ (1 / a) * ∫ p in (2 * a * B)..a, (1 - μ p) * X p :=
    mul_le_mul_of_nonneg_left hW4cut (by positivity)
  have k3 : (1 / a) * (2 * (1 - 1 / a) * δ * M5) = 2 * (1 - 1 / a) * ((1 / a) * (δ * M5)) := by ring
  linarith

end Asym
