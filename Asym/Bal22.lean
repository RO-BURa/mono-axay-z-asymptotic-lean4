/-
  Asym.Bal22 — the pieces with re-tuned constants for Theorem G4 at `a ≥ 64`:

    lemmaH3         : Lemma H with separate errors `e₁` (blue on `[0, b]`), `e₂` (red on `[b, 1]`) and
                      bonus `η`:  J ≥ min(m² − 2m·e₁, 2η·Y_max),  m = min(b, 1/2 − b − e₂)
    far_red_small3  : Lemma F with `β ≤ (c + 2)/a`, `c ≥ 9/25`: red mass on `(a/2, a]` at most 9
    hext_of_far3    : the outer-pair condition from it (`a ≥ 64`)
    RR_ge_half      : `RR(ω) ≥ 2(Q(Y) − Q(ω − Y)) − (2Y − ω)` for `Y ≤ ω ≤ 2Y`
    prop_G3_crude2, crude_arith2 : Proposition G″ for `1/2 − c > c/12`, keeping `(c/3)B(c/2) + c·g`
    caseB_lt_arith3, caseC_arith3 : the arithmetic of cases B and C for `a ≥ 64`

  Lemma H₃ is the proof of Lemma H (LemmaH.lean, Bal18) with `4e` split into `2e₂ + 2η`.
-/
import Asym.Bal21

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-- **Lemma H₃** -/
theorem lemmaH3 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) {b e₁ e₂ η : ℝ}
    (hb0 : 0 < b) (hη : 0 < η) (he₂ : 0 ≤ e₂)
    (hbl : b - Q (rd a μ q) b ≤ e₁) (hrd : Q (rd a μ q) 1 - Q (rd a μ q) b ≤ e₂)
    (hηb : η ≤ b - e₁) (hm1 : 0 < 1 / 2 - b - e₂)
    (hY : 0 < 1 - (2 * b + 2 * e₂ + 2 * η) - b / a) :
    min ((min b (1 / 2 - b - e₂)) ^ 2 - 2 * (min b (1 / 2 - b - e₂)) * e₁)
      (2 * η * (1 - (2 * b + 2 * e₂ + 2 * η) - b / a)) ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha hμ hq
  set m := min b (1 / 2 - b - e₂) with hmdef
  set ω₀ := 2 * b + 2 * e₂ + 2 * η with hω₀
  set Ymax := 1 - ω₀ - b / a with hYmax
  have hmb : m ≤ b := min_le_left _ _
  have hm2 : m ≤ 1 / 2 - b - e₂ := min_le_right _ _
  have hm0 : 0 < m := lt_min hb0 hm1
  have hω₀1 : ω₀ < 1 := by have : 0 ≤ b / a := by positivity
                           linarith
  have hω₀0 : 0 ≤ ω₀ := by linarith
  -- (Ha) on the coupled range the red mass is small
  have hQsmall : ∀ ω, b ≤ ω → ω ≤ 1 → Q r ω ≤ b + e₂ := by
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
  set bon : ℝ → ℝ := fun ω => if ω ≤ 1 then 2 * η * (1 - μ (a * ω)) else 0 with hbondef
  have hbon_m : Measurable bon :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_const.mul (measurable_const.sub (hμ.meas.comp (measurable_const_mul a))))
      measurable_const
  have hbon_b : ∀ ω, |bon ω| ≤ 2 * η := by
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
      have h2e : 2 * η ≤ ω - 2 * Q r ω := by linarith [hω.1]
      have h3 : (1 - μ (a * ω)) * (2 * η) ≤ (1 - μ (a * ω)) * (ω - 2 * Q r ω) :=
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
  have hbon : ∫ ω in ω₀..ω₁, bon ω = ∫ ω in ω₀..1, 2 * η * (1 - μ (a * ω)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hbon_i ω₀ 1) (hbon_i 1 ω₁)]
    have h1 : ∫ ω in ω₀..1, bon ω = ∫ ω in ω₀..1, 2 * η * (1 - μ (a * ω)) := by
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
  have hbon0 : 0 ≤ ∫ ω in ω₀..1, 2 * η * (1 - μ (a * ω)) :=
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
    have hpair : 2 * (b - e₁) * (Ymax - y) ≤ 2 * ∫ ξ in (0:ℝ)..b, r ξ * (Q r (a - ξ) - Q r (ω₀ - ξ)) := by
      have hQb : b - e₁ ≤ ∫ ξ in (0:ℝ)..b, r ξ := by unfold Q at hbl; linarith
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
    have hbonus : 2 * η * y ≤ ∫ ω in ω₀..1, 2 * η * (1 - μ (a * ω)) := by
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
    have hbe : η ≤ b - e₁ := hηb
    have hfin : 2 * η * Ymax ≤ 2 * (b - e₁) * (Ymax - y) + 2 * η * y := by nlinarith
    linarith [hRRb]
  · -- (Hd) the exit happens: the red block [0, b) pays
    apply le_trans (min_le_left _ _)
    have hQω₀ : Q r ω₀ ≤ b + e₂ := hQsmall ω₀ (by linarith) hω₀1.le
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
    have hblm : m - Q r m ≤ e₁ := by have := blue_mono hr hmb; linarith
    have hsplitb : ∫ ξ in (0:ℝ)..b, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ))
        = (∫ ξ in (0:ℝ)..m, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)))
          + ∫ ξ in m..b, r ξ * (Q r (ω₁ - ξ) - Q r (ω₀ - ξ)) :=
      (intervalIntegral.integral_add_adjacent_intervals (hD 0 m) (hD m b)).symm
    have hme : m * (m - Q r m) ≤ m * e₁ := mul_le_mul_of_nonneg_left hblm hm0.le
    linarith [hRRb, hbon0]


/-- **Lemma F₃**: the far-red lemma with `β ≤ (c + 2)/a` and `c ≥ 9/25`: the red mass of `r` on
  `(a/2, a]` is at most `9` -/
theorem far_red_small3 (hr : Col r) (ha : 64 ≤ a) {c : ℝ} (hc1 : 9 / 25 ≤ c) (hc2 : c ≤ 1 / 2)
    (hβ : c - Q r c ≤ (c + 2) / a) (hG : Q r (a / 2) ≤ c + 1) (hE : E a r ≤ 1 / 8) :
    Q r a - Q r (a / 2) ≤ 9 := by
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
  have hfinal : 2 * c * ((Q r a - Q r Y) - (5 + c)) - (c + 2) ≤ 1 / 8 := by
    have h1 : 2 * (c * Q r (w - c) - c * Q r u) - 2 * (w - u) * (c - Q r c) ≤ 1 / 8 := by
      have := hLint.trans hEsplit
      rw [hLval, htele] at this
      have : 2 * (c * Q r (w - c) - c * Q r u)
          ≤ 2 * ((∫ ω in (w - c)..w, Q r ω) - ∫ ω in (u - c)..u, Q r ω) := by linarith
      linarith
    have h2 : 2 * (w - u) * (c - Q r c) ≤ c + 2 := by
      have h3 : 2 * (w - u) * (c - Q r c) ≤ 2 * (a / 2) * ((c + 2) / a) :=
        mul_le_mul (by linarith) hβ hβ0 (by positivity)
      have e : 2 * (a / 2) * ((c + 2) / a) = c + 2 := by field_simp
      linarith
    have h3 : c * ((Q r a - Q r Y) - (5 + c)) ≤ c * Q r (w - c) - c * Q r u := by
      have : (Q r a - Q r Y) - (5 + c) ≤ Q r (w - c) - Q r u := by linarith
      nlinarith
    linarith
  -- conclude: 2c(R − 5 − c) ≤ c + 17/8, and 2c(4 − c) ≥ c + 17/8 for c ∈ [9/25, 1/2]
  rw [hYdef] at hfinal ⊢
  by_contra hcon
  push_neg at hcon
  have h1 : 2 * c * (4 - c) < 2 * c * ((Q r a - Q r (a / 2)) - (5 + c)) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hc2)]

/-- the outer-pair condition from Lemma F₃ (`c ≥ 9/25`, `a ≥ 64`) -/
theorem hext_of_far3 (hr : Col r) (ha : 64 ≤ a) {c : ℝ} (hc1 : 9 / 25 ≤ c) (hc2 : c ≤ 1 / 2)
    (hG : Q r (a / 2) ≤ c + 1) (hfar : Q r a - Q r (a / 2) ≤ 9) :
    ∀ ω ∈ Icc (2 * a * c) a, RRe r (a / 2) ω ≤ BBe r (a / 2) ω := by
  intro ω hω
  have ha0 : 0 < a := by linarith
  set Y := a / 2 with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hYω : Y ≤ ω := by rw [hYdef]; nlinarith [hω.1]
  have hω2Y : ω ≤ 2 * Y := by rw [hYdef]; linarith [hω.2]
  have hd : 11 * a / 50 ≤ ω - Y := by rw [hYdef]; nlinarith [hω.1]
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

/-- case B, `c < 1/2`: `8a²J ≥ 1` (for `a ≥ 64`) -/
lemma caseB_lt_arith3 (ha : 64 ≤ a) {c β : ℝ} (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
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
  have hsm : 1 / (2 * a + 1) ≤ 1 / 129 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  -- `8a²J ≥ (C_B)(1 − 2δ)² + 15a²δ²` with `C_B ≥ 1 + 1/25 − 1/129`
  have hcsq : c ^ 2 = (1 - 2 * δ) ^ 2 / 4 := by rw [hcδ]; ring
  have hsq : 1 - 4 * δ ≤ (1 - 2 * δ) ^ 2 := by nlinarith [sq_nonneg δ]
  have hgoal : 1 ≤ 8 * a / (2 * a + 1) * c ^ 2 + 8 / 25 * c ^ 2
      + 4 * (a - 2) * (2 * a - 1) ^ 2 / a * δ ^ 2 := by
    have k1 : (1 - 1 / 129 + 2 / 25) * (1 - 4 * δ) / 1
        ≤ 8 * a / (2 * a + 1) * c ^ 2 + 8 / 25 * c ^ 2 := by
      rw [hcsq]
      have hC : 1 - 1 / 129 + 2 / 25 ≤ 8 * a / (2 * a + 1) / 4 + 2 / 25 := by linarith
      have hp : 0 ≤ (1 - 2 * δ) ^ 2 := sq_nonneg _
      have hq0 : 0 ≤ 1 - 4 * δ := by linarith
      have := mul_le_mul hC hsq hq0 (by positivity)
      have e : (8 * a / (2 * a + 1) / 4 + 2 / 25) * (1 - 2 * δ) ^ 2
          = 8 * a / (2 * a + 1) * ((1 - 2 * δ) ^ 2 / 4) + 8 / 25 * ((1 - 2 * δ) ^ 2 / 4) := by ring
      linarith
    have k2 : 15 * a ^ 2 * δ ^ 2 ≤ 4 * (a - 2) * (2 * a - 1) ^ 2 / a * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hHa (sq_nonneg δ)
    have k3 : 0 ≤ (a * δ - 1 / 64) ^ 2 := sq_nonneg _
    have k4 : 64 * δ ≤ a * δ := mul_le_mul_of_nonneg_right ha hδ0.le
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 8 * a ^ 2 by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- case C (`1/2 − c > c/(4a)`): Proposition G″ already gives `8a²J ≥ 1` (for `a ≥ 64`) -/
lemma caseC_arith3 (ha : 64 ≤ a) {c : ℝ} (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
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
      have : 1 / a ≤ 1 / 64 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      nlinarith
    have k5 : (1 - 1 / a) * (1 - 4 * δ) ≥ 1 - 1 / a - 4 * δ := by
      have : 0 ≤ 1 / a * (4 * δ) := by positivity
      nlinarith
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith



/-! ## RR on the second half of a red block -/

/-- `RR(ω) ≥ 2(Q(Y) − Q(ω − Y)) − (2Y − ω)` for `Y ≤ ω ≤ 2Y`: the pairs with both members in `[0, Y]` -/
lemma RR_ge_half (hr : Col r) {Y ω : ℝ} (hYω : Y ≤ ω) (hω2 : ω ≤ 2 * Y) :
    2 * (Q r Y - Q r (ω - Y)) - (2 * Y - ω) ≤ RR r ω := by
  have hRRh := RRh_le hr hYω hω2
  have e : ∫ ξ in (ω - Y)..Y, (r ξ + r (ω - ξ) - 1) = 2 * (Q r Y - Q r (ω - Y)) - (2 * Y - ω) := by
    rw [intervalIntegral.integral_sub ((ii_col hr _ _).add (ii_rev hr ω _ _)) intervalIntegrable_const,
      intervalIntegral.integral_add (ii_col hr _ _) (ii_rev hr ω _ _),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, ← Q_sub hr]
    have hrev : ∫ ξ in (ω - Y)..Y, r (ω - ξ) = Q r Y - Q r (ω - Y) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x => r x), sub_sub_cancel, Q_sub hr]
    rw [hrev]; ring
  have hle : ∫ ξ in (ω - Y)..Y, (r ξ + r (ω - ξ) - 1) ≤ ∫ ξ in (ω - Y)..Y, r ξ * r (ω - ξ) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (((ii_col hr _ _).add (ii_rev hr ω _ _)).sub intervalIntegrable_const) (ii_conv hr ω _ _)
    intro ξ _
    have h0 := hr.le_one ξ
    have h1 := hr.le_one (ω - ξ)
    nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]
  linarith

/-! ## Proposition G″ for a large deficit, keeping the absorption terms -/

/-- **Proposition G″, crude form with the absorption terms** (`c ≥ 1/3`) -/
theorem prop_G3_crude2 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c : ℝ}
    (hc : 1 / 3 ≤ c) (hc2 : c < 1 / 2)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8)
    (hext : ∀ ω ∈ Icc (2 * a * c) a, RRe (rd a μ q) (a / 2) ω ≤ BBe (rd a μ q) (a / 2) ω) :
    c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3)) + (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / a) ^ 2 / 2
      - 2 * ((1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s)
          + (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / 2 - c), (1 - q s))
        * (2 * (1 / 2 - c) - (1 / 2 - c) / a)
      + (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
      + c * ((1 - 1 / a) * ∫ s in (2 * c)..(a / 2), q s)
      ≤ J a μ q ρ := by
  have hc0 : 0 < c := by linarith
  have hcore := bal_core3 hμ hq hρ ha (c := c) (v := 2 * c) hc0 hbal hY hβ hg
    (by have := div_le_div12 ha hc0.le; linarith) (by linarith)
  have hH := H_bound hμ hq (by linarith) hc hc2 hbal hext
  linarith

/-- the arithmetic of the crude case: `1/2 − c > c/12`, a loss coefficient `g + B_δ ≤ 2/a`, and the
  absorption terms `(c/3)B(c/2) + c·g`, for `a ≥ 64` and `c ≥ 9/25` -/
lemma crude_arith2 (ha : 64 ≤ a) {c g Bd Bc : ℝ} (hc : 9 / 25 ≤ c) (hδ : c / 12 < 1 / 2 - c)
    (hg0 : 0 ≤ g) (hBd0 : 0 ≤ Bd) (hBdc : Bd ≤ Bc) (hgB : g + Bd ≤ 2 / a) :
    1 / (8 * a ^ 2) ≤ c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3))
      + (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / a) ^ 2 / 2
      - 2 * (g + Bd) * (2 * (1 / 2 - c) - (1 / 2 - c) / a)
      + (c / 3) * Bc + c * g := by
  have ha0 : 0 < a := by linarith
  set δ := 1 / 2 - c with hδdef
  set w := 2 * δ - δ / a with hw
  have hδ26 : 1 / 26 < δ := by linarith
  have hδa : δ / a ≤ δ / 64 := div_le_div_of_nonneg_left (by linarith) (by norm_num) ha
  have hw1 : 3 / 40 ≤ w := by rw [hw]; linarith
  have hk : 31 / 32 ≤ 1 - 2 / a := by
    have : 2 / a ≤ 1 / 32 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
    linarith
  have hc0 : 0 ≤ c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3)) := by positivity
  have hBc0 : 0 ≤ Bc := le_trans hBd0 hBdc
  -- the defect terms
  have hX : (g + Bd) * (c / 3 - 2 * w) ≤ g * (c - 2 * w) + Bd * (c / 3 - 2 * w) := by
    have : g * (c / 3 - 2 * w) ≤ g * (c - 2 * w) := mul_le_mul_of_nonneg_left (by linarith) hg0
    linarith
  have hab : (c / 3) * Bd ≤ (c / 3) * Bc := mul_le_mul_of_nonneg_left hBdc (by linarith)
  have hsmall : 1 / (8 * a ^ 2) ≤ (1 - 2 / a) * w ^ 2 / 2 := by
    have h1 : (31 / 32) * (3 / 40) ^ 2 / 2 ≤ (1 - 2 / a) * w ^ 2 / 2 := by
      have := mul_le_mul hk (pow_le_pow_left₀ (by norm_num) hw1 2) (by positivity) (by linarith)
      linarith
    have h2 : 1 / (8 * a ^ 2) ≤ (31 / 32) * (3 / 40) ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  rcases le_total 0 (c / 3 - 2 * w) with h | h
  · -- the defect terms are nonnegative
    have : 0 ≤ (g + Bd) * (c / 3 - 2 * w) := mul_nonneg (by linarith) h
    nlinarith
  · -- the defect terms cost at most (2/a)(2w − c/3)
    have h1 : (2 / a) * (c / 3 - 2 * w) ≤ (g + Bd) * (c / 3 - 2 * w) :=
      mul_le_mul_of_nonpos_right hgB h
    -- (31/64)t² − 4t + 2ac/3 − 1/8 ≥ 0 with t = aw
    have hq : 1 / (8 * a ^ 2) ≤ (1 - 2 / a) * w ^ 2 / 2 + (2 / a) * (c / 3 - 2 * w) := by
      set t := a * w with ht
      have hwt : w = t / a := by rw [ht]; field_simp
      have hac : 2 * a * c / 3 ≥ 2 * 64 * (9 / 25) / 3 := by nlinarith
      have hpos : 0 ≤ (31 / 64) * (t - 128 / 31) ^ 2 := by positivity
      have key : 1 / 8 ≤ (31 / 64) * t ^ 2 - 4 * t + 2 * a * c / 3 := by nlinarith
      have e : (1 - 2 / a) * w ^ 2 / 2 + (2 / a) * (c / 3 - 2 * w) - 1 / (8 * a ^ 2)
          = ((1 - 2 / a) * t ^ 2 / 2 - 4 * t + 2 * a * c / 3 - 1 / 8) / a ^ 2 := by
        rw [hwt]; field_simp; ring
      have hk2 : (31 / 64) * t ^ 2 ≤ (1 - 2 / a) * t ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_right hk (sq_nonneg t); linarith
      have : 0 ≤ ((1 - 2 / a) * t ^ 2 / 2 - 4 * t + 2 * a * c / 3 - 1 / 8) / a ^ 2 :=
        div_nonneg (by linarith) (by positivity)
      linarith
    nlinarith

end Asym
