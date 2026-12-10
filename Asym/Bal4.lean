/-
  Asym.Bal4 — Theorem G, part 4 (SECOND_ORDER.md §6.2 (e)): the half-red deficit for
  a balanced point `c = 1/2 − δ < 1/2`.

  Blue multiples `p ∈ [2ac, a]` pay `P₋(p/a)` (from the splitting (B1)); red ones pay, as
  outer pairs `(y, p)`, `y ∈ [0, δ]`, the count `RRe` on the free sums near `a` (from (B2)).
  Result:  W₁ + Ext ≥ (1 − 2/a)(2δ − δ/a)²/2 − 2(g + B_δ)(2δ − δ/a).
-/
import Asym.Bal3

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-! ## The outer-pair counts -/

lemma RRe_eq (hr : Col r) {Y ω : ℝ} (_hY : 0 ≤ Y) (hYω : Y ≤ ω) (hω2 : ω ≤ 2 * Y) :
    RRe r Y ω = 2 * ∫ y in (0:ℝ)..(ω - Y), r y * r (ω - y) := by
  have hi := ii_conv hr ω
  have h0 : 0 ≤ ω - Y := by linarith
  have h1 : ω - Y ≤ Y := by linarith
  have hsplit : RR r ω = (∫ y in (0:ℝ)..(ω - Y), r y * r (ω - y))
      + (∫ y in (ω - Y)..Y, r y * r (ω - y)) + ∫ y in Y..ω, r y * r (ω - y) := by
    unfold RR
    rw [intervalIntegral.integral_add_adjacent_intervals (hi 0 (ω - Y)) (hi (ω - Y) Y),
      intervalIntegral.integral_add_adjacent_intervals (hi 0 Y) (hi Y ω)]
  have hrefl : ∫ y in Y..ω, r y * r (ω - y) = ∫ y in (0:ℝ)..(ω - Y), r y * r (ω - y) := by
    have e := intervalIntegral.integral_comp_sub_left (fun y => r y * r (ω - y)) ω (a := 0)
      (b := ω - Y)
    simp only [sub_zero, sub_sub_cancel] at e
    rw [← e]
    apply intervalIntegral.integral_congr; intro y _; simp only; ring
  unfold RRe
  rw [Hk_int_hi hr hYω hω2, hsplit, hrefl]
  ring

lemma RRe_nonneg (hr : Col r) {Y ω : ℝ} (hY : 0 ≤ Y) (hYω : Y ≤ ω) (hω2 : ω ≤ 2 * Y) :
    0 ≤ RRe r Y ω := by
  rw [RRe_eq hr hY hYω hω2]
  apply mul_nonneg (by norm_num)
  exact intervalIntegral.integral_nonneg (by linarith)
    (fun y _ => mul_nonneg (hr.nonneg _) (hr.nonneg _))

/-- Fubini for `(ω, y) ↦ r(y) μ(ω − y)` on a rectangle -/
lemma rmu_swap (hr : Col r) (hμ : Col μ) (u v c d : ℝ) :
    ∫ ω in u..v, ∫ y in c..d, r y * μ (ω - y) = ∫ y in c..d, ∫ ω in u..v, r y * μ (ω - y) := by
  apply intervalIntegral_intervalIntegral_swap
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ ?_ <;>
      · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · exact ((hr.meas.comp measurable_snd).mul
      (hμ.meas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun p => by
      simpa [Real.norm_eq_abs, Function.uncurry] using
        abs_mul_le_one (hr.abs_le p.2) (hμ.abs_le (p.1 - p.2)))

lemma measurable_int_rmu (hr : Col r) (hμ : Col μ) (c d : ℝ) :
    Measurable (fun ω => ∫ y in c..d, r y * μ (ω - y)) :=
  measurable_int_const (F := fun ω y => r y * μ (ω - y))
    ((hr.meas.comp measurable_snd).mul (hμ.meas.comp (measurable_fst.sub measurable_snd))) c d

/-- `∫ᵤᵛ (αx + β) = α(v² − u²)/2 + β(v − u)` -/
lemma int_affine (α β u v : ℝ) :
    ∫ x in u..v, (α * x + β) = α * (v ^ 2 - u ^ 2) / 2 + β * (v - u) := by
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun x : ℝ => α * x)).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ## The deficit -/

/-- **(e)**: the half-red deficit for a balanced point `c ∈ [2/5, 1/2)` -/
theorem H_bound (hμ : Col μ) (hq : Col q) (ha : 8 ≤ a) {c : ℝ} (hc1 : 2 / 5 ≤ c) (hc2 : c < 1 / 2)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hext : ∀ ω ∈ Icc (2 * a * c) a, RRe (rd a μ q) (a / 2) ω ≤ BBe (rd a μ q) (a / 2) ω) :
    (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / a) ^ 2 / 2
      - 2 * ((1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s)
          + (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / 2 - c), (1 - q s))
        * (2 * (1 / 2 - c) - (1 / 2 - c) / a)
      ≤ (∫ ω in (2 * c)..1, (1 - μ (a * ω)) * max (-Pf (rd a μ q) ω) 0)
        + ∫ ω in (a / 2)..(2 * (a / 2)), min (RRe (rd a μ q) (a / 2) ω) (BBe (rd a μ q) (a / 2) ω) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  set δ := 1 / 2 - c with hδ
  set Y := a / 2 with hYdef
  have hδ0 : 0 < δ := by linarith
  have hδc : δ ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  set g := (1 - 1 / a) * ∫ s in (2 * c)..Y, q s with hg
  set Bd := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q s) with hBd
  have h2Y : 2 * Y = a := by rw [hYdef]; ring
  have hY0 : 0 ≤ Y := by positivity
  have h2c1 : 2 * c ≤ 1 := by linarith
  have h1Y : 1 ≤ Y := by rw [hYdef]; linarith
  have h2acY : Y + δ ≤ 2 * a * c := by rw [hYdef]; nlinarith
  have h2aca : 2 * a * c ≤ a - δ := by nlinarith
  have hg0 : 0 ≤ g := mul_nonneg hk1 (intervalIntegral.integral_nonneg (by linarith)
    (fun s _ => hq.nonneg s))
  have hBd0 : 0 ≤ Bd := mul_nonneg hk1 (intervalIntegral.integral_nonneg hδ0.le
    (fun s _ => by linarith [hq.le_one s]))
  -- red mass of r on [2c, ω]
  have hred : ∀ ω, 2 * c ≤ ω → ω ≤ Y → ∫ s in (2 * c)..ω, r s ≤ (ω - 2 * c) / a + g := by
    intro ω h1 h2
    have e : ∫ s in (2 * c)..ω, r s
        = (1 / a) * (∫ s in (2 * c)..ω, μ s) + (1 - 1 / a) * ∫ s in (2 * c)..ω, q s := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((ii_col hμ _ _).const_mul _) ((ii_col hq _ _).const_mul _)]
      apply intervalIntegral.integral_congr; intro s _; simp only [hrdef, rd]; ring
    have hμle : ∫ s in (2 * c)..ω, μ s ≤ ω - 2 * c := by
      have := intervalIntegral.integral_mono_on h1 (ii_col hμ _ _) intervalIntegrable_const
        (fun s _ => hμ.le_one s)
      simpa using this
    have hqle : ∫ s in (2 * c)..ω, q s ≤ ∫ s in (2 * c)..Y, q s := int_sub_le hq le_rfl h1 h2
    rw [e]
    have : (1 / a) * (∫ s in (2 * c)..ω, μ s) ≤ (1 / a) * (ω - 2 * c) :=
      mul_le_mul_of_nonneg_left hμle (by positivity)
    have : (1 - 1 / a) * (∫ s in (2 * c)..ω, q s) ≤ g := mul_le_mul_of_nonneg_left hqle hk1
    have e2 : (ω - 2 * c) / a = (1 / a) * (ω - 2 * c) := by ring
    linarith
  -- the blue lower bound in the variable p = aω
  set X : ℝ → ℝ := fun p => (1 - 2 / a) * (p / a - 2 * c) with hX
  have hPm : ∀ ω, 2 * c ≤ ω → ω ≤ 1 → X (a * ω) - 2 * g ≤ max (-Pf r ω) 0 := by
    intro ω h1 h2
    have hQ : Q r ω = c + ∫ s in (2 * c)..ω, r s := by
      have h' := Q_sub hr (2 * c) ω; rw [hbal] at h'; linarith
    have hr' := hred ω h1 (by linarith)
    refine le_trans ?_ (le_max_left _ _)
    simp only [hX]
    rw [show a * ω / a = ω by field_simp]
    unfold Pf; rw [hQ]
    have e : 2 * ((ω - 2 * c) / a) = (2 / a) * (ω - 2 * c) := by ring
    nlinarith
  -- W₁ in the variable p, cut at a − δ
  have hW1 : (1 / a) * ∫ p in (2 * a * c)..(a - δ), (1 - μ p) * (X p - 2 * g)
      ≤ ∫ ω in (2 * c)..1, (1 - μ (a * ω)) * max (-Pf r ω) 0 := by
    have hcut : ∫ ω in (2 * c)..(1 - δ / a), (1 - μ (a * ω)) * (X (a * ω) - 2 * g)
        ≤ ∫ ω in (2 * c)..1, (1 - μ (a * ω)) * max (-Pf r ω) 0 := by
      have hδa : δ / a ≤ δ := by rw [div_le_iff₀ ha0]; nlinarith
      have hcut1 : 2 * c ≤ 1 - δ / a := by linarith
      have hi1 : IntervalIntegrable (fun ω => (1 - μ (a * ω)) * max (-Pf r ω) 0) volume
          (1 - δ / a) 1 := ii_nu_neg hμ hr _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii_nu_neg hμ hr (2 * c) (1 - δ / a))
        hi1]
      have hδa0 : 0 ≤ δ / a := by positivity
      have hnn : 0 ≤ ∫ ω in (1 - δ / a)..1, (1 - μ (a * ω)) * max (-Pf r ω) 0 :=
        intervalIntegral.integral_nonneg (by linarith) (fun ω _ =>
          mul_nonneg (by linarith [hμ.le_one (a * ω)]) (le_max_right _ _))
      have hmono : ∫ ω in (2 * c)..(1 - δ / a), (1 - μ (a * ω)) * (X (a * ω) - 2 * g)
          ≤ ∫ ω in (2 * c)..(1 - δ / a), (1 - μ (a * ω)) * max (-Pf r ω) 0 := by
        apply intervalIntegral.integral_mono_on hcut1
        · have hm : Measurable (fun ω => 1 - μ (a * ω)) :=
            measurable_const.sub (hμ.meas.comp (measurable_const_mul a))
          exact (ii_of_bound (C := 1) hm (fun _ => (hμ.compl).abs_le _) _ _).mul_continuousOn
            (by simp only [hX]; fun_prop)
        · exact ii_nu_neg hμ hr _ _
        intro ω hω
        exact mul_le_mul_of_nonneg_left (hPm ω hω.1 (by linarith [hω.2, hδa0]))
          (by linarith [hμ.le_one (a * ω)])
      linarith
    have hv : ∫ ω in (2 * c)..(1 - δ / a), (1 - μ (a * ω)) * (X (a * ω) - 2 * g)
        = (1 / a) * ∫ p in (2 * a * c)..(a - δ), (1 - μ p) * (X p - 2 * g) := by
      rw [intervalIntegral.integral_comp_mul_left (fun p => (1 - μ p) * (X p - 2 * g))
        (ne_of_gt ha0), smul_eq_mul, one_div]
      congr 2
      · ring
      · field_simp
    linarith
  -- the red part: Ext ≥ (2/a) Q(δ) M5
  set M5 := ∫ p in (2 * a * c)..(a - δ), μ p with hM5
  have hExt : (2 / a) * (Q r δ * M5)
      ≤ ∫ ω in Y..(2 * Y), min (RRe r Y ω) (BBe r Y ω) := by
    have hExt1 : ∫ ω in (2 * a * c)..a, RRe r Y ω
        ≤ ∫ ω in Y..(2 * Y), min (RRe r Y ω) (BBe r Y ω) := by
      rw [h2Y]
      have hi := ii_min_RRe hr hY0
      rw [h2Y] at hi
      have hYac : Y ≤ 2 * a * c := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (by rw [uIcc_of_le hYac, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)))
        (hi.mono_set (by rw [uIcc_of_le (by linarith : 2 * a * c ≤ a), uIcc_of_le (by linarith)]; exact Icc_subset_Icc hYac le_rfl))]
      have hnn : 0 ≤ ∫ ω in Y..(2 * a * c), min (RRe r Y ω) (BBe r Y ω) := by
        apply intervalIntegral.integral_nonneg hYac
        intro ω hω
        exact le_min (RRe_nonneg hr hY0 hω.1 (by linarith [hω.2]))
          (RRe_nonneg hr.compl hY0 hω.1 (by linarith [hω.2]))
      have heq : ∫ ω in (2 * a * c)..a, min (RRe r Y ω) (BBe r Y ω)
          = ∫ ω in (2 * a * c)..a, RRe r Y ω := by
        apply intervalIntegral.integral_congr
        intro ω hω
        rw [uIcc_of_le (by linarith)] at hω
        exact min_eq_left (hext ω hω)
      rw [heq]; linarith
    have hExt2 : (2 / a) * ∫ ω in (2 * a * c)..a, ∫ y in (0:ℝ)..δ, r y * μ (ω - y)
        ≤ ∫ ω in (2 * a * c)..a, RRe r Y ω := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact ii_of_bound (C := 2 / a * δ) ((measurable_int_rmu hr hμ 0 δ).const_mul _)
          (fun ω => by
            have hb : |∫ y in (0:ℝ)..δ, r y * μ (ω - y)| ≤ δ := by
              have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) (C := 1)
                (f := fun y => r y * μ (ω - y)) (fun y _ => by
                  simpa [Real.norm_eq_abs] using abs_mul_le_one (hr.abs_le y) (hμ.abs_le (ω - y)))
              simpa [Real.norm_eq_abs, abs_of_nonneg hδ0.le] using this
            rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 / a)]
            exact mul_le_mul_of_nonneg_left hb (by positivity)) _ _
      · refine ii_of_bound_on (measurable_RRe hr Y) (by linarith) (C := 3 * Y) (fun ω hω => ?_)
        have hω0 : 0 ≤ ω := by linarith [hω.1]
        have b1 := abs_int_Hk_le hr Y ω hY0
        have r0 := RR_nonneg hr hω0
        have r1 := RR_le hr hω0
        have e1 : RRe r Y ω = RR r ω - ∫ ξ in (0:ℝ)..Y, Hk r Y ω ξ := rfl
        rw [abs_le] at b1 ⊢
        rw [e1]
        constructor <;> linarith [hω.2]
      intro ω hω
      have h1 : Y ≤ ω := by linarith [hω.1]
      have h2 : ω ≤ 2 * Y := by rw [h2Y]; exact hω.2
      rw [RRe_eq hr hY0 h1 h2]
      have hle : ∫ y in (0:ℝ)..δ, r y * r (ω - y) ≤ ∫ y in (0:ℝ)..(ω - Y), r y * r (ω - y) :=
        intervalIntegral.integral_mono_interval le_rfl hδ0.le (by linarith [hω.1])
          (Filter.Eventually.of_forall (fun y => mul_nonneg (hr.nonneg _) (hr.nonneg _)))
          (ii_conv hr ω 0 (ω - Y))
      have hpt : ∫ y in (0:ℝ)..δ, r y * μ (ω - y) / a ≤ ∫ y in (0:ℝ)..δ, r y * r (ω - y) := by
        apply intervalIntegral.integral_mono_on hδ0.le
        · exact (ii_of_bound (C := 1) ((hr.meas).mul (hμ.meas.comp (measurable_const.sub measurable_id)))
              (fun y => abs_mul_le_one (hr.abs_le _) (hμ.abs_le _)) 0 δ).div_const a
        · exact ii_conv hr ω 0 δ
        intro y _
        have : μ (ω - y) / a ≤ r (ω - y) := by
          simp only [hrdef, rd]
          have := mul_nonneg hk1 (hq.nonneg (ω - y)); linarith
        have hy := hr.nonneg y
        calc r y * μ (ω - y) / a = r y * (μ (ω - y) / a) := by ring
          _ ≤ r y * r (ω - y) := mul_le_mul_of_nonneg_left this hy
      have e : ∫ y in (0:ℝ)..δ, r y * μ (ω - y) / a = (1 / a) * ∫ y in (0:ℝ)..δ, r y * μ (ω - y) := by
        rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
        intro y _; simp only; ring
      rw [e] at hpt
      have : 2 / a * ∫ y in (0:ℝ)..δ, r y * μ (ω - y) = 2 * ((1 / a) * ∫ y in (0:ℝ)..δ, r y * μ (ω - y)) := by ring
      linarith
    have hExt3 : Q r δ * M5 ≤ ∫ ω in (2 * a * c)..a, ∫ y in (0:ℝ)..δ, r y * μ (ω - y) := by
      rw [rmu_swap hr hμ]
      have hpt : ∀ y ∈ Icc (0:ℝ) δ, r y * M5 ≤ ∫ ω in (2 * a * c)..a, r y * μ (ω - y) := by
        intro y hy
        rw [intervalIntegral.integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (hr.nonneg y)
        rw [intervalIntegral.integral_comp_sub_right (fun x => μ x) y]
        exact int_sub_le hμ (by linarith [hy.1]) h2aca (by linarith [hy.2])
      have hii : IntervalIntegrable (fun y => ∫ ω in (2 * a * c)..a, r y * μ (ω - y)) volume 0 δ := by
        have hm : Measurable (fun y => ∫ ω in (2 * a * c)..a, r y * μ (ω - y)) :=
          measurable_int_const (F := fun y ω => r y * μ (ω - y))
            ((hr.meas.comp measurable_fst).mul (hμ.meas.comp (measurable_snd.sub measurable_fst))) _ _
        exact ii_of_bound (C := a) hm (fun y => by
          have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 2 * a * c) (b := a)
            (C := 1) (f := fun ω => r y * μ (ω - y)) (fun ω _ => by
              simpa [Real.norm_eq_abs] using abs_mul_le_one (hr.abs_le y) (hμ.abs_le (ω - y)))
          rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith : (0:ℝ) ≤ a - 2 * a * c)] at this
          have h0 : 0 ≤ 2 * a * c := by positivity
          calc |∫ ω in (2 * a * c)..a, r y * μ (ω - y)| ≤ 1 * (a - 2 * a * c) := by
                simpa [Real.norm_eq_abs] using this
            _ ≤ a := by linarith) _ _
      have := intervalIntegral.integral_mono_on hδ0.le ((ii_col hr 0 δ).mul_const M5) hii hpt
      rw [intervalIntegral.integral_mul_const] at this
      unfold Q; exact this
    have : (2 / a) * (Q r δ * M5)
        ≤ (2 / a) * ∫ ω in (2 * a * c)..a, ∫ y in (0:ℝ)..δ, r y * μ (ω - y) :=
      mul_le_mul_of_nonneg_left hExt3 (by positivity)
    linarith
  -- Q(δ) ≥ (1 − 1/a)δ − Bd
  have hQd : (1 - 1 / a) * δ - Bd ≤ Q r δ := by
    have e : Q r δ = (1 / a) * (∫ s in (0:ℝ)..δ, μ s) + (1 - 1 / a) * ∫ s in (0:ℝ)..δ, q s := by
      unfold Q
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((ii_col hμ _ _).const_mul _) ((ii_col hq _ _).const_mul _)]
      apply intervalIntegral.integral_congr; intro s _; simp only [hrdef, rd]; ring
    have e2 : ∫ s in (0:ℝ)..δ, (1 - q s) = δ - ∫ s in (0:ℝ)..δ, q s := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hq _ _),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    have hμ0 : 0 ≤ ∫ s in (0:ℝ)..δ, μ s := intervalIntegral.integral_nonneg hδ0.le (fun s _ => hμ.nonneg s)
    rw [e, hBd, e2]
    have : 0 ≤ (1 / a) * ∫ s in (0:ℝ)..δ, μ s := mul_nonneg (by positivity) hμ0
    nlinarith
  -- combine pointwise on [2ac, a − δ]
  have hXle : ∀ p, p ≤ a - δ → X p ≤ 2 * ((1 - 1 / a) * δ) := by
    intro p hp
    simp only [hX]
    have k0 : p / a ≤ (a - δ) / a := div_le_div_of_nonneg_right hp ha0.le
    have e2 : (a - δ) / a = 1 - δ / a := by field_simp
    have hk2 : 0 ≤ 1 - 2 / a := by
      have : 2 / a ≤ 1 := by rw [div_le_iff₀ ha0]; linarith
      linarith
    have : (1 - 2 / a) * (p / a - 2 * c) ≤ (1 - 2 / a) * (2 * δ) := by
      apply mul_le_mul_of_nonneg_left _ hk2
      have : 0 ≤ δ / a := by positivity
      linarith
    have : (1 - 2 / a) * (2 * δ) ≤ 2 * ((1 - 1 / a) * δ) := by
      have e1 : (1 - 2 / a) * (2 * δ) = 2 * δ - 4 * (δ / a) := by ring
      have e2 : 2 * ((1 - 1 / a) * δ) = 2 * δ - 2 * (δ / a) := by ring
      have : 0 ≤ δ / a := by positivity
      linarith
    linarith
  have hiXg : IntervalIntegrable (fun p => (1 - μ p) * (X p - 2 * g)) volume (2 * a * c) (a - δ) :=
    ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hμ _ _)).mul_continuousOn
      (by simp only [hX]; fun_prop)
  have hmix : ∫ p in (2 * a * c)..(a - δ), (X p - 2 * g - 2 * Bd)
      ≤ (∫ p in (2 * a * c)..(a - δ), (1 - μ p) * (X p - 2 * g)) + 2 * Q r δ * M5 := by
    have hsplit : (∫ p in (2 * a * c)..(a - δ), (1 - μ p) * (X p - 2 * g)) + 2 * Q r δ * M5
        = ∫ p in (2 * a * c)..(a - δ), ((1 - μ p) * (X p - 2 * g) + 2 * Q r δ * μ p) := by
      rw [intervalIntegral.integral_add hiXg ((ii_col hμ _ _).const_mul _),
        intervalIntegral.integral_const_mul]
    rw [hsplit]
    apply intervalIntegral.integral_mono_on h2aca
    · simp only [hX]; exact (by fun_prop : Continuous fun p =>
        (1 - 2 / a) * (p / a - 2 * c) - 2 * g - 2 * Bd).intervalIntegrable _ _
    · exact hiXg.add ((ii_col hμ _ _).const_mul _)
    intro p hp
    have hm0 := hμ.nonneg p
    have hm1 := hμ.le_one p
    have hXp := hXle p hp.2
    -- (1 − μ)(X − 2g) + 2Q(δ) μ ≥ X − 2g − 2Bd
    have h2 : X p - 2 * g ≤ 2 * Q r δ + 2 * Bd := by linarith
    nlinarith
  have hXval : ∫ p in (2 * a * c)..(a - δ), (X p - 2 * g - 2 * Bd)
      = a * ((1 - 2 / a) * (2 * δ - δ / a) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / a)) := by
    have e : ∀ p, X p - 2 * g - 2 * Bd
        = ((1 - 2 / a) / a) * p + (-(1 - 2 / a) * (2 * c) - 2 * g - 2 * Bd) := by
      intro p; simp only [hX]; ring
    simp_rw [e]
    rw [int_affine]
    rw [hδ]; field_simp; ring
  -- assemble
  have hfin : a * ((1 - 2 / a) * (2 * δ - δ / a) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / a))
      ≤ (∫ p in (2 * a * c)..(a - δ), (1 - μ p) * (X p - 2 * g)) + 2 * Q r δ * M5 := by
    rw [← hXval]; exact hmix
  have : (1 - 2 / a) * (2 * δ - δ / a) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / a)
      ≤ (1 / a) * ((∫ p in (2 * a * c)..(a - δ), (1 - μ p) * (X p - 2 * g)) + 2 * Q r δ * M5) := by
    have h := mul_le_mul_of_nonneg_left hfin (by positivity : (0:ℝ) ≤ 1 / a)
    have e : (1 / a) * (a * ((1 - 2 / a) * (2 * δ - δ / a) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / a)))
        = (1 - 2 / a) * (2 * δ - δ / a) ^ 2 / 2 - 2 * (g + Bd) * (2 * δ - δ / a) := by
      field_simp
    linarith
  have e : (1 / a) * ((∫ p in (2 * a * c)..(a - δ), (1 - μ p) * (X p - 2 * g)) + 2 * Q r δ * M5)
      = (1 / a) * (∫ p in (2 * a * c)..(a - δ), (1 - μ p) * (X p - 2 * g)) + (2 / a) * (Q r δ * M5) := by
    ring
  rw [e] at this
  linarith

end Asym
