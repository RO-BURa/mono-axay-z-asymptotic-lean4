/-
  Asym.LemmaH — **Lemma H** (PROOF_ASYMPTOTIC.md §5): a red-first threshold at b < 1/2 is expensive.

  Half-red criterion: on {Q(ω) ≤ ω/2} the cost is at least RR(ω).  Follow the sums from
  ω₀ = 2b + 4e up to the first exit ω₁ from that set:
    * if the exit happens (ω₁ < a) then Q(ω₁) = ω₁/2 ≥ 1/2 and the red block [0, b) pays ≥ m²/2;
    * if not, the coupled sums in [ω₀, 1] are blue (bonus 2e per unit) or the far multiples
      are red, which the red block again pays for.
  Lean version (the bonus is taken as 2e instead of the bathtub bound of the write-up):
        J ≥ min (m²/2) (2e·Y_max),   m = min(b, 1/2 − b − e),   Y_max = 1 − ω₀ − b/a.
-/
import Asym.LemmaC

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ : ℝ → ℝ} {a : ℝ}

/-- `∫ ω in u..v, r(ω − ξ) = Q(v − ξ) − Q(u − ξ)` -/
lemma int_shift (hr : Col r) (u v ξ : ℝ) :
    ∫ ω in u..v, r (ω - ξ) = Q r (v - ξ) - Q r (u - ξ) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => r x) ξ, Q_sub hr]

/-- Fubini on the rectangle `[u,v] × [0,b]` for the convolution integrand -/
lemma int_RRb (hr : Col r) (u v b : ℝ) :
    ∫ ω in u..v, ∫ ξ in (0:ℝ)..b, r ξ * r (ω - ξ)
      = ∫ ξ in (0:ℝ)..b, r ξ * (Q r (v - ξ) - Q r (u - ξ)) := by
  rw [intervalIntegral_intervalIntegral_swap]
  · apply intervalIntegral.integral_congr
    intro ξ _
    simp only
    rw [intervalIntegral.integral_const_mul, int_shift hr]
  · refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      refine ENNReal.mul_ne_top ?_ ?_ <;>
        · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    · exact ((hr.meas.comp measurable_snd).mul
        (hr.meas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun p => by
        simpa [Real.norm_eq_abs, Function.uncurry] using
          abs_mul_le_one (hr.abs_le p.2) (hr.abs_le (p.1 - p.2)))

lemma measurable_RRb (hr : Col r) (b : ℝ) :
    Measurable (fun ω => ∫ ξ in (0:ℝ)..b, r ξ * r (ω - ξ)) :=
  measurable_int_const (F := fun ω ξ => r ξ * r (ω - ξ))
    ((hr.meas.comp measurable_snd).mul (hr.meas.comp (measurable_fst.sub measurable_snd))) 0 b

lemma abs_RRb_le (hr : Col r) {b : ℝ} (hb : 0 ≤ b) (ω : ℝ) :
    |∫ ξ in (0:ℝ)..b, r ξ * r (ω - ξ)| ≤ b := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b) (C := 1)
    (f := fun ξ => r ξ * r (ω - ξ))
    (fun ξ _ => by simpa [Real.norm_eq_abs] using abs_mul_le_one (hr.abs_le ξ) (hr.abs_le (ω - ξ)))
  simpa [Real.norm_eq_abs, abs_of_nonneg hb] using h

theorem lemmaH (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) {b e : ℝ}
    (hb0 : 0 < b) (he0 : 0 < e)
    (hbl : b - Q (rd a μ q) b ≤ e) (hrd : Q (rd a μ q) 1 - Q (rd a μ q) b ≤ e)
    (hm : 4 * e ≤ min b (1 / 2 - b - e))
    (hY : 0 < 1 - (2 * b + 4 * e) - b / a) :
    min ((min b (1 / 2 - b - e)) ^ 2 / 2) (2 * e * (1 - (2 * b + 4 * e) - b / a))
      ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha hμ hq
  set m := min b (1 / 2 - b - e) with hmdef
  set ω₀ := 2 * b + 4 * e with hω₀
  set Ymax := 1 - ω₀ - b / a with hYmax
  have hmb : m ≤ b := min_le_left _ _
  have hm2 : m ≤ 1 / 2 - b - e := min_le_right _ _
  have hm0 : 0 < m := by linarith
  have hω₀1 : ω₀ < 1 := by have : 0 ≤ b / a := by positivity
                           linarith
  have hω₀0 : 0 ≤ ω₀ := by linarith
  -- (Ha) on the coupled range the red mass is small
  have hQsmall : ∀ ω, b ≤ ω → ω ≤ 1 → Q r ω ≤ b + e := by
    intro ω h1 h2
    have := Q_mono hr h2; have := Q_le hr hb0.le; linarith
  have hbelow : ∀ ω, ω₀ ≤ ω → ω ≤ 1 → 2 * Q r ω < ω := by
    intro ω h1 h2
    have := hQsmall ω (by linarith) h2; linarith
  -- (Hb) the first exit ω₁ from {2Q ≤ ω}
  set T : Set ℝ := {ω | ω₀ ≤ ω ∧ ω ≤ a ∧ ω ≤ 2 * Q r ω} with hT
  have hTc : IsClosed T := by
    have h1 : IsClosed {ω : ℝ | ω₀ ≤ ω} := isClosed_le continuous_const continuous_id
    have h2 : IsClosed {ω : ℝ | ω ≤ a} := isClosed_le continuous_id continuous_const
    have h3 : IsClosed {ω : ℝ | ω ≤ 2 * Q r ω} :=
      isClosed_le continuous_id (continuous_const.mul (continuous_Q hr))
    have e : T = {ω : ℝ | ω₀ ≤ ω} ∩ ({ω : ℝ | ω ≤ a} ∩ {ω : ℝ | ω ≤ 2 * Q r ω}) := by
      ext ω; simp [hT]
    rw [e]; exact h1.inter (h2.inter h3)
  have hbdd : BddBelow T := ⟨ω₀, fun ω hω => hω.1⟩
  -- ω₁ and its properties
  obtain ⟨ω₁, h1ω₁, hω₁a, hlow, hexit⟩ : ∃ ω₁, 1 ≤ ω₁ ∧ ω₁ ≤ a ∧
      (∀ ω, ω₀ ≤ ω → ω < ω₁ → 2 * Q r ω < ω) ∧ (ω₁ = a ∨ ω₁ ≤ 2 * Q r ω₁) := by
    by_cases hne : T.Nonempty
    · have hmem : sInf T ∈ T := hTc.csInf_mem hne hbdd
      refine ⟨sInf T, ?_, hmem.2.1, ?_, Or.inr hmem.2.2⟩
      · by_contra hlt
        have hlt' : sInf T < 1 := not_le.mp hlt
        have := hbelow (sInf T) hmem.1 hlt'.le
        linarith [hmem.2.2]
      · intro ω h1 h2
        by_contra hcon
        have hmemω : ω ∈ T := ⟨h1, by linarith [hmem.2.1], not_lt.mp hcon⟩
        have := csInf_le hbdd hmemω
        linarith
    · refine ⟨a, ha, le_rfl, ?_, Or.inl rfl⟩
      intro ω h1 h2
      by_contra hcon
      exact hne ⟨ω, h1, h2.le, not_lt.mp hcon⟩
  have hω₀ω₁ : ω₀ ≤ ω₁ := by linarith
  -- the minorant on [ω₀, ω₁]
  set bon : ℝ → ℝ := fun ω => if ω ≤ 1 then 2 * e * (1 - μ (a * ω)) else 0 with hbondef
  have hbon_m : Measurable bon :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_const.mul (measurable_const.sub (hμ.meas.comp (measurable_const_mul a))))
      measurable_const
  have hbon_b : ∀ ω, |bon ω| ≤ 2 * e := by
    intro ω; simp only [hbondef]
    split_ifs
    · have h0 := hμ.nonneg (a * ω); have h1 := hμ.le_one (a * ω)
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · simp; linarith
  have hbon_i : ∀ u v, IntervalIntegrable bon volume u v := fun u v =>
    ii_of_bound hbon_m hbon_b u v
  have hmin_m : Measurable (fun ω => min (RR r ω) (BB r ω)) :=
    (measurable_RR hr).min (measurable_BB hr)
  have hmin_i : IntervalIntegrable (fun ω => min (RR r ω) (BB r ω)) volume ω₀ ω₁ :=
    ii_of_bound_on hmin_m hω₀ω₁ (C := a) (fun ω hω => by
      have hω0 : 0 ≤ ω := by linarith [hω.1]
      rw [abs_of_nonneg (le_min (RR_nonneg hr hω0) (BB_nonneg hr hω0))]
      exact (min_le_left _ _).trans ((RR_le hr hω0).trans (hω.2.trans hω₁a)))
  have hgc : ∀ ω ∈ Icc ω₀ ω₁, min (RR r ω) (BB r ω) + bon ω ≤ cost a μ ρ r ω := by
    intro ω hω
    simp only [hbondef]
    by_cases h1 : ω ≤ 1
    · rw [if_pos h1]
      have hc : cost a μ ρ r ω = RR r ω + (1 - μ (a * ω)) * (ω - 2 * Q r ω) := by
        unfold cost; rw [if_pos h1]
        have hBB : BB r ω = RR r ω - (2 * Q r ω - ω) := by have := RR_sub_BB hr ω; linarith
        rw [hBB]; ring
      rw [hc]
      have hQ := hQsmall ω (by linarith [hω.1]) h1
      have hν0 : 0 ≤ 1 - μ (a * ω) := by linarith [hμ.le_one (a * ω)]
      have h2e : 2 * e ≤ ω - 2 * Q r ω := by linarith [hω.1]
      have h3 : (1 - μ (a * ω)) * (2 * e) ≤ (1 - μ (a * ω)) * (ω - 2 * Q r ω) :=
        mul_le_mul_of_nonneg_left h2e hν0
      have h4 := min_le_left (RR r ω) (BB r ω)
      nlinarith
    · rw [if_neg h1, add_zero]
      exact cost_ge_min hμ hρ ω
  have hJ := J_ge hμ hq hρ ha hω₀0 hω₀ω₁ hω₁a (hmin_i.add (hbon_i ω₀ ω₁)) hgc
  rw [intervalIntegral.integral_add hmin_i (hbon_i ω₀ ω₁)] at hJ
  -- the min equals RR before the exit
  have hminRR : ∫ ω in ω₀..ω₁, min (RR r ω) (BB r ω) = ∫ ω in ω₀..ω₁, RR r ω := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton ω₁).ae_notMem volume] with ω hω hmem
    rw [Set.uIoc_of_le hω₀ω₁] at hmem
    have hne : ω ≠ ω₁ := by simpa using hω
    have hlt : ω < ω₁ := lt_of_le_of_ne hmem.2 hne
    exact min_eq_RR hr (hlow ω hmem.1.le hlt).le
  -- the bonus lives on the coupled range
  have hbon : ∫ ω in ω₀..ω₁, bon ω = ∫ ω in ω₀..1, 2 * e * (1 - μ (a * ω)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hbon_i ω₀ 1) (hbon_i 1 ω₁)]
    have h1 : ∫ ω in ω₀..1, bon ω = ∫ ω in ω₀..1, 2 * e * (1 - μ (a * ω)) := by
      apply intervalIntegral.integral_congr
      intro ω hω
      rw [Set.uIcc_of_le hω₀1.le] at hω
      simp only [hbondef]; rw [if_pos hω.2]
    have h2 : ∫ ω in (1:ℝ)..ω₁, bon ω = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
      · simp
      refine Filter.Eventually.of_forall (fun ω hω => ?_)
      rw [Set.uIoc_of_le h1ω₁] at hω
      simp only [hbondef]; rw [if_neg (by linarith [hω.1])]
    rw [h1, h2, add_zero]
  rw [hminRR, hbon] at hJ
  have hbon0 : 0 ≤ ∫ ω in ω₀..1, 2 * e * (1 - μ (a * ω)) :=
    intervalIntegral.integral_nonneg hω₀1.le (fun ω _ => by
      have := hμ.le_one (a * ω); have : 0 ≤ 1 - μ (a * ω) := by linarith
      positivity)
  -- RR ≥ twice the pairs with one member in [0, b]
  have hRRb : 2 * ∫ ξ in (0:ℝ)..b, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) ≤ ∫ ω in ω₀..ω₁, RR r ω := by
    rw [← int_RRb hr ω₀ ω₁ b, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hω₀ω₁
    · exact ii_of_bound ((measurable_RRb hr b).const_mul 2) (C := 2 * b) (fun ω => by
        rw [abs_mul, abs_two]; have := abs_RRb_le hr hb0.le ω; linarith) _ _
    · exact ii_of_bound_on (measurable_RR hr) hω₀ω₁ (C := a) (fun ω hω => by
        have hω0 : 0 ≤ ω := by linarith [hω.1]
        rw [abs_of_nonneg (RR_nonneg hr hω0)]
        exact (RR_le hr hω0).trans (hω.2.trans hω₁a))
    · intro ω hω; exact RR_ge_two hr hb0.le (by linarith [hω.1])
  have hD : ∀ u v, IntervalIntegrable (fun ξ => r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ))) volume u v :=
    fun u v => (ii_col hr u v).mul_continuousOn
      (((continuous_Q hr).comp (continuous_const.sub continuous_id)).sub
        ((continuous_Q hr).comp (continuous_const.sub continuous_id))).continuousOn
  rcases hexit with hω₁eq | hQω₁
  · -- (He) no exit: the far multiples are red, or the coupled sums are blue
    apply le_trans (min_le_right _ _)
    subst ω₁
    set y := (1 / a) * ∫ ζ in (a * ω₀)..(a - b), (1 - μ ζ) with hy
    have haω₀ : a * ω₀ ≤ a - b := by
      have : ω₀ ≤ 1 - b / a := by linarith
      calc a * ω₀ ≤ a * (1 - b / a) := mul_le_mul_of_nonneg_left this ha0.le
        _ = a - b := by field_simp
    have hω₀aω₀ : ω₀ ≤ a * ω₀ := by nlinarith
    have hνi : ∀ u v, IntervalIntegrable (fun ζ => 1 - μ ζ) volume u v :=
      fun u v => intervalIntegrable_const.sub (ii_col hμ u v)
    have hy0 : 0 ≤ y := by
      rw [hy]; apply mul_nonneg (by positivity)
      exact intervalIntegral.integral_nonneg haω₀ (fun ζ _ => by linarith [hμ.le_one ζ])
    -- Δ := Q(a − b) − Q(ω₀) ≥ Ymax − y
    have hΔ : Ymax - y ≤ Q r (a - b) - Q r ω₀ := by
      have e1 : Q r (a - b) - Q r ω₀ = (∫ ξ in ω₀..(a * ω₀), r ξ) + ∫ ξ in (a * ω₀)..(a - b), r ξ := by
        rw [Q_sub hr, intervalIntegral.integral_add_adjacent_intervals (ii_col hr _ _) (ii_col hr _ _)]
      have e2 : 0 ≤ ∫ ξ in ω₀..(a * ω₀), r ξ :=
        intervalIntegral.integral_nonneg hω₀aω₀ (fun ξ _ => hr.nonneg ξ)
      have e3 : ∫ ξ in (a * ω₀)..(a - b), μ ξ / a ≤ ∫ ξ in (a * ω₀)..(a - b), r ξ :=
        intervalIntegral.integral_mono_on haω₀ ((ii_col hμ _ _).div_const a) (ii_col hr _ _)
          (fun ξ _ => by
            simp only [hrdef, rd]
            have := mul_nonneg (one_sub_inv_nonneg ha) (hq.nonneg ξ); linarith)
      have e4 : ∫ ξ in (a * ω₀)..(a - b), μ ξ / a = Ymax - y := by
        rw [intervalIntegral.integral_div, hy, hYmax,
          intervalIntegral.integral_sub intervalIntegrable_const (ii_col hμ _ _),
          intervalIntegral.integral_const, smul_eq_mul, mul_one]
        field_simp; ring
      linarith
    have hYy : 0 ≤ Ymax - y := by
      have h1 : ∫ ζ in (a * ω₀)..(a - b), (1 - μ ζ) ≤ ∫ ζ in (a * ω₀)..(a - b), (1:ℝ) :=
        intervalIntegral.integral_mono_on haω₀ (hνi _ _) intervalIntegrable_const
          (fun ζ _ => by linarith [hμ.nonneg ζ])
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
      have h2 : (1 / a) * ∫ ζ in (a * ω₀)..(a - b), (1 - μ ζ) ≤ (1 / a) * (a - b - a * ω₀) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have e : (1 / a) * (a - b - a * ω₀) = Ymax := by rw [hYmax]; field_simp; ring
      rw [hy]; linarith
    -- the pair term
    have hpair : 2 * (b - e) * (Ymax - y) ≤ 2 * ∫ ξ in (0:ℝ)..b, r ξ * (Q r (a - ξ) - Q r (ω₀ - ξ)) := by
      have hQb : b - e ≤ ∫ ξ in (0:ℝ)..b, r ξ := by unfold Q at hbl; linarith
      have hmono : ∫ ξ in (0:ℝ)..b, r ξ * (Ymax - y) ≤ ∫ ξ in (0:ℝ)..b, r ξ * (Q r (a - ξ) - Q r (ω₀ - ξ)) := by
        apply intervalIntegral.integral_mono_on hb0.le ((ii_col hr 0 b).mul_const _) (hD 0 b)
        intro ξ hξ
        apply mul_le_mul_of_nonneg_left _ (hr.nonneg ξ)
        have := Q_mono hr (show a - b ≤ a - ξ by linarith [hξ.2])
        have := Q_mono hr (show ω₀ - ξ ≤ ω₀ by linarith [hξ.1])
        linarith
      rw [intervalIntegral.integral_mul_const] at hmono
      have := mul_le_mul_of_nonneg_right hQb hYy
      linarith
    -- the bonus term
    have hbonus : 2 * e * y ≤ ∫ ω in ω₀..1, 2 * e * (1 - μ (a * ω)) := by
      rw [intervalIntegral.integral_const_mul]
      have hs := intervalIntegral.smul_integral_comp_mul_left (fun ζ => 1 - μ ζ) a (a := ω₀) (b := 1)
      simp only [smul_eq_mul, mul_one] at hs
      have hsplit : ∫ ζ in (a * ω₀)..a, (1 - μ ζ)
          = (∫ ζ in (a * ω₀)..(a - b), (1 - μ ζ)) + ∫ ζ in (a - b)..a, (1 - μ ζ) :=
        (intervalIntegral.integral_add_adjacent_intervals (hνi _ _) (hνi _ _)).symm
      have htail : 0 ≤ ∫ ζ in (a - b)..a, (1 - μ ζ) :=
        intervalIntegral.integral_nonneg (by linarith) (fun ζ _ => by linarith [hμ.le_one ζ])
      have hyle : y ≤ ∫ ω in ω₀..1, (1 - μ (a * ω)) := by
        rw [hy]
        have : a * ∫ ω in ω₀..1, (1 - μ (a * ω)) ≥ ∫ ζ in (a * ω₀)..(a - b), (1 - μ ζ) := by
          rw [hs, hsplit]; linarith
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ha0]; linarith
      exact mul_le_mul_of_nonneg_left hyle (by positivity)
    have hbe : e ≤ b - e := by linarith [hm, hmb]
    have hfin : 2 * e * Ymax ≤ 2 * (b - e) * (Ymax - y) + 2 * e * y := by nlinarith
    linarith [hRRb]
  · -- (Hd) the exit happens: the red block [0, b) pays
    apply le_trans (min_le_left _ _)
    have hQω₀ : Q r ω₀ ≤ b + e := hQsmall ω₀ (by linarith) hω₀1.le
    have hpt : ∀ ξ ∈ Icc (0:ℝ) m, (m - ξ) - m * (1 - r ξ) ≤ r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) := by
      intro ξ hξ
      have h1 := Q_lip hr (show ω₁ - ξ ≤ ω₁ by linarith [hξ.1])
      have h2 := Q_mono hr (show ω₀ - ξ ≤ ω₀ by linarith [hξ.1])
      have hD0 : m - ξ ≤ Q r (ω₁ - ξ) - Q r (ω₀ - ξ) := by linarith
      have hr0 := hr.nonneg ξ; have hr1 := hr.le_one ξ
      nlinarith [mul_nonneg hr0 (sub_nonneg.2 hD0), mul_nonneg (sub_nonneg.2 hr1) hξ.1]
    have hpt2 : ∀ ξ ∈ Icc m b, 0 ≤ r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) := by
      intro ξ _
      exact mul_nonneg (hr.nonneg ξ) (by linarith [Q_mono hr (show ω₀ - ξ ≤ ω₁ - ξ by linarith)])
    have hlow1 : ∫ ξ in (0:ℝ)..m, ((m - ξ) - m * (1 - r ξ))
        ≤ ∫ ξ in (0:ℝ)..m, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) :=
      intervalIntegral.integral_mono_on hm0.le
        ((intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_id).sub
          ((intervalIntegrable_const.sub (ii_col hr 0 m)).const_mul m)) (hD 0 m) hpt
    have hlow2 : 0 ≤ ∫ ξ in m..b, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) :=
      intervalIntegral.integral_nonneg hmb hpt2
    have hcalc : ∫ ξ in (0:ℝ)..m, ((m - ξ) - m * (1 - r ξ)) = m ^ 2 / 2 - m * (m - Q r m) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_id)
          ((intervalIntegrable_const.sub (ii_col hr 0 m)).const_mul m),
        intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr 0 m),
        intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id]
      simp only [smul_eq_mul, mul_one, sub_zero, Q]
      ring
    have hblm : m - Q r m ≤ e := by have := blue_mono hr hmb; linarith
    have hsplitb : ∫ ξ in (0:ℝ)..b, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ))
        = (∫ ξ in (0:ℝ)..m, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)))
          + ∫ ξ in m..b, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) :=
      (intervalIntegral.integral_add_adjacent_intervals (hD 0 m) (hD m b)).symm
    have hme : m * (m - Q r m) ≤ m * e := mul_le_mul_of_nonneg_left hblm hm0.le
    nlinarith [hRRb, hbon0]

end Asym
