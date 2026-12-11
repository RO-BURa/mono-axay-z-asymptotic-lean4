/-
  Asym.Gap.Pair — the pairing lemma (proof_a5_127_v2.md §6) and case 2,
  proved from the penalty inequality `PenLower`.
  Case 2 here closes every `y ≤ ε/2` with `8y² > F*((4a+2)² + 16)`, a threshold
  uniform in `a` (it lies below the threshold `c₁ε²` of §6 for a = 5..127).
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Far

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym

namespace Rel

variable {a : ℝ} (g : Rel)

lemma P_nonneg_after {y : ℝ} (hy : IsLastZero a g y) {t : ℝ} (h1 : y ≤ t) (h2 : t ≤ 1 / a) :
    0 ≤ P a g t := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h, hy.2.2.1]
  · exact (hy.2.2.2 t h h2).le

lemma U_nonneg (ha : 1 ≤ a) {s : ℝ} (hs : s ≤ 1 / a / 2) : 0 ≤ U a g s := by
  have := P_lip g ha s (1 / a - s)
  have e1 : |1 / a - s - s| = 1 / a - 2 * s := by rw [abs_of_nonneg (by linarith)]; ring
  unfold U; linarith

lemma U_ge_mid (ha : 1 ≤ a) {y : ℝ} (hy : IsLastZero a g y) (hy2 : y ≤ 1 / a / 2) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ y / 2) : y - 2 * s ≤ U a g s := by
  have hy0 := hy.1
  have h1 : 0 ≤ P a g (1 / a - s) := P_nonneg_after g hy (by linarith) (by linarith)
  have h2 : P a g (1 / a - s) ≤ 1 / a - s - y := by
    have := P_lip g ha y (1 / a - s)
    rw [hy.2.2.1, sub_zero, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 / a - s - y)] at this
    linarith [le_abs_self (P a g (1 / a - s))]
  have h3 := abs_le.mp ((absP_le g ha s).trans (le_of_eq (abs_of_nonneg hs0)))
  have hD : |P a g (1 / a - s) - P a g s| ≤ 1 / a - y := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold U; linarith

lemma Pen1_ge_mid (ha : 1 ≤ a) {y : ℝ} (hy : IsLastZero a g y) (hy2 : y ≤ 1 / a / 2) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ y / 2) :
    ∫ s in (0:ℝ)..u, 2 * (y - 2 * s) * (1 - G a g s * σ a g s) ≤ Pen1 a g := by
  have hf : ∀ u v, IntervalIntegrable (fun s => 2 * U a g s * (1 - G a g s * σ a g s)) volume u v :=
    fun u v => (ii_w g ha u v).continuousOn_mul
      ((continuous_const.mul (continuous_U g ha)).continuousOn)
  have hy0 := hy.1
  unfold Pen1
  rw [← integral_add_adjacent_intervals (hf 0 u) (hf u (1 / a / 2))]
  have h2 : 0 ≤ ∫ s in u..(1 / a / 2), 2 * U a g s * (1 - G a g s * σ a g s) :=
    integral_nonneg (by linarith) (fun s hs =>
      mul_nonneg (mul_nonneg two_pos.le (U_nonneg g ha hs.2)) (w_nonneg g ha s))
  have h1 : ∫ s in (0:ℝ)..u, 2 * (y - 2 * s) * (1 - G a g s * σ a g s)
      ≤ ∫ s in (0:ℝ)..u, 2 * U a g s * (1 - G a g s * σ a g s) :=
    integral_mono_on hu0
      ((ii_w g ha _ _).continuousOn_mul
        (show Continuous (fun s : ℝ => 2 * (y - 2 * s)) by fun_prop).continuousOn) (hf _ _)
      (fun s hs => mul_le_mul_of_nonneg_right
        (by linarith [U_ge_mid g ha hy hy2 hs.1 (by linarith [hs.2])]) (w_nonneg g ha s))
  linarith

lemma continuous_mu (ha : 1 ≤ a) : Continuous (mu a g) :=
  intervalIntegral.continuous_primitive (fun u v => ii_w g ha u v) 0

/-- `∫₀ᵀ μ = ∫₀ᵀ (T − s)(1 − Gσ)` (integration by parts) -/
lemma int_mu (ha : 1 ≤ a) (T : ℝ) :
    ∫ t in (0:ℝ)..T, mu a g t = ∫ s in (0:ℝ)..T, (T - s) * (1 - G a g s * σ a g s) := by
  have hAC : AbsolutelyContinuousOnInterval (mu a g) 0 T :=
    (ii_w g ha 0 T).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hlip : LipschitzWith 1 (fun t : ℝ => t - T) :=
    LipschitzWith.of_dist_le_mul (fun u v => by simp [Real.dist_eq])
  have gAC : AbsolutelyContinuousOnInterval (fun t : ℝ => t - T) 0 T :=
    hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hp := hAC.integral_mul_deriv_eq_deriv_mul gAC
  have hd : ∀ x, deriv (fun t : ℝ => t - T) x = 1 := fun x => by simp
  simp only [hd, mul_one] at hp
  have hmu0 : mu a g 0 = 0 := by simp [mu]
  rw [hp, hmu0]
  have hcongr : ∫ x in (0:ℝ)..T, deriv (mu a g) x * (x - T)
      = ∫ x in (0:ℝ)..T, -((T - x) * (1 - G a g x * σ a g x)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ii_w g ha 0 T).ae_hasDerivAt_integral] with x hx hxI
    have hxI' : x ∈ uIcc 0 T := uIoc_subset_uIcc hxI
    have hd : HasDerivAt (mu a g) (1 - G a g x * σ a g x) x := hx hxI' 0 (by simp)
    rw [hd.deriv]; ring
  rw [hcongr, intervalIntegral.integral_neg]; ring

lemma ii_aw (ha : 1 ≤ a) (u v : ℝ) :
    IntervalIntegrable (fun t => (a * t) * (1 - G a g (a * t) * σ a g (a * t))) volume u v :=
  (ii_wa g ha u v).continuousOn_mul (continuous_const.mul continuous_id).continuousOn

/-- the `P3` half of the pairing lemma (when `M = μ(aT) < T`) -/
lemma P3_ge_mid (ha : 1 ≤ a) {T : ℝ} (hT0 : 0 ≤ T) (hT : a * T ≤ 1 / a)
    (hMT : mu a g (a * T) < T) :
    2 * (T ^ 2 - (mu a g (a * T)) ^ 2)
      - 4 * (∫ s in (0:ℝ)..T, (T - s) * (1 - G a g s * σ a g s))
      - 2 / a * (∫ s in (0:ℝ)..(a * T), s * (1 - G a g s * σ a g s)) ≤ P3 a g := by
  have ha0 : 0 < a := by linarith
  set M := mu a g (a * T) with hM
  have hM0 : 0 ≤ M := mu_nonneg g ha (by positivity)
  have hTε : T ≤ (1 / a) ^ 2 := by
    have e : T = a * T * (1 / a) := by field_simp
    rw [e, sq]; exact mul_le_mul_of_nonneg_right hT (by positivity)
  have hmuc := continuous_mu g ha
  have hsub : ∫ t in M..T, |P a g t| * (1 + g.g0 (a * t) * σ a g t)
      ≤ ∫ t in (0:ℝ)..((1 / a) ^ 2), |P a g t| * (1 + g.g0 (a * t) * σ a g t) :=
    integral_mono_interval hM0 hMT.le hTε
      (Filter.Eventually.of_forall (fun t => mul_nonneg (abs_nonneg _) (v_nonneg g _ _)))
      (ii_h g ha _ _)
  have hi1 : ∀ u v, IntervalIntegrable (fun t => 2 * t - 2 * mu a g t) volume u v :=
    fun u v => (show Continuous (fun t => 2 * t - 2 * mu a g t) by fun_prop).intervalIntegrable _ _
  have hlow : ∫ t in M..T, (2 * t - 2 * mu a g t - (a * t) * (1 - G a g (a * t) * σ a g (a * t)))
      ≤ ∫ t in M..T, |P a g t| * (1 + g.g0 (a * t) * σ a g t) := by
    refine integral_mono_on hMT.le ((hi1 _ _).sub (ii_aw g ha _ _)) (ii_h g ha _ _) (fun t ht => ?_)
    have ht0 : 0 ≤ t := le_trans hM0 ht.1
    have hat : t ≤ a * t := by nlinarith
    have hatT : a * t ≤ a * T := mul_le_mul_of_nonneg_left ht.2 ha0.le
    have hp := absP_mu g ha t
    have hw := w_nonneg g ha (a * t)
    by_cases hs : σ a g (a * t) = σ a g t
    · rw [← hs]
      have wge := w_ge g ha (a * t)
      have hc := (abs_le.mp (abs_mul_le_one (g.b0 (a * t)) (σ_abs (a := a) g (a * t)))).2
      have hpt : |P a g t| ≤ t := by
        have := absP_le g ha t; rwa [abs_of_nonneg ht0] at this
      nlinarith [mul_le_mul_of_nonneg_right hpt
          (show (0:ℝ) ≤ 1 - g.g0 (a * t) * σ a g (a * t) by linarith),
        mul_le_mul_of_nonneg_left wge ht0]
    · have hcont := (continuous_P g ha).continuousOn (s := Icc t (a * t))
      have hz : ∃ c ∈ Icc t (a * t), P a g c = 0 := by
        by_cases h1 : P a g t = 0
        · exact ⟨t, ⟨le_rfl, hat⟩, h1⟩
        by_cases h2 : P a g (a * t) = 0
        · exact ⟨a * t, ⟨hat, le_rfl⟩, h2⟩
        rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2
        · exact absurd (show σ a g (a * t) = σ a g t by
            simp [σ, Real.sign_of_neg h1, Real.sign_of_neg h2]) hs
        · exact intermediate_value_Icc hat hcont ⟨h1.le, h2.le⟩
        · exact intermediate_value_Icc' hat hcont ⟨h2.le, h1.le⟩
        · exact absurd (show σ a g (a * t) = σ a g t by
            simp [σ, Real.sign_of_pos h1, Real.sign_of_pos h2]) hs
      obtain ⟨c, hc, hc0⟩ := hz
      have hcM : c ≤ M := by
        have h1 := absP_mu g ha c
        rw [hc0, abs_zero] at h1
        have := mu_mono g ha (show c ≤ a * T by linarith [hc.2])
        linarith
      have hct : c = t := le_antisymm (by linarith [ht.1]) hc.1
      rw [hct] at hc0
      rw [hc0, abs_zero] at hp
      rw [hc0, abs_zero, zero_mul]
      nlinarith [mul_nonneg (mul_nonneg ha0.le ht0) hw]
  -- evaluate the lower integral
  have hcomp : ∫ t in M..T, (2 * t - 2 * mu a g t - (a * t) * (1 - G a g (a * t) * σ a g (a * t)))
      = (T ^ 2 - M ^ 2) - 2 * (∫ t in M..T, mu a g t)
        - ∫ t in M..T, (a * t) * (1 - G a g (a * t) * σ a g (a * t)) := by
    rw [integral_sub (hi1 _ _) (ii_aw g ha _ _), integral_sub
      ((show Continuous (fun t : ℝ => 2 * t) by fun_prop).intervalIntegrable _ _)
      ((hmuc.intervalIntegrable _ _).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]
    ring
  have hmuI : ∫ t in M..T, mu a g t ≤ ∫ t in (0:ℝ)..T, mu a g t :=
    integral_mono_interval hM0 hMT.le le_rfl
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => mu_nonneg g ha ht.1.le))
      (hmuc.intervalIntegrable _ _)
  have hawI : ∫ t in M..T, (a * t) * (1 - G a g (a * t) * σ a g (a * t))
      ≤ ∫ t in (0:ℝ)..T, (a * t) * (1 - G a g (a * t) * σ a g (a * t)) :=
    integral_mono_interval hM0 hMT.le le_rfl
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht =>
        mul_nonneg (mul_nonneg ha0.le ht.1.le) (w_nonneg g ha _)))
      (ii_aw g ha _ _)
  have hcv := intervalIntegral.integral_comp_mul_left (a := 0) (b := T)
    (fun x => x * (1 - G a g x * σ a g x)) ha0.ne'
  simp only [smul_eq_mul, mul_zero] at hcv
  have hP3def : P3 a g = 2 * ∫ t in (0:ℝ)..((1 / a) ^ 2), |P a g t| * (1 + g.g0 (a * t) * σ a g t) := rfl
  rw [hP3def, ← int_mu g ha T]
  have e2 : 2 / a * (∫ s in (0:ℝ)..(a * T), s * (1 - G a g s * σ a g s))
      = 2 * (a⁻¹ * ∫ s in (0:ℝ)..(a * T), s * (1 - G a g s * σ a g s)) := by ring
  rw [e2, ← hcv]
  linarith

/-- **pairing lemma** (u = aT) -/
theorem pairing (ha : 1 ≤ a) (H : PenLower a) {y : ℝ} (hy : IsLastZero a g y)
    (hy2 : y ≤ 1 / a / 2) {T : ℝ} (hT0 : 0 ≤ T) (hTK : T * (4 * a + 2) ≤ 2 * y) :
    2 * T ^ 2 + (2 * y - T * (4 * a + 2)) * mu a g (a * T) - 2 * (mu a g (a * T)) ^ 2
      ≤ F a g := by
  have ha0 : 0 < a := by linarith
  have hy0 := hy.1
  set M := mu a g (a * T) with hM
  have hu0 : 0 ≤ a * T := by positivity
  have hM0 : 0 ≤ M := mu_nonneg g ha hu0
  have hu : a * T ≤ y / 2 := by nlinarith
  have hTu : T ≤ a * T := by nlinarith
  have hPen := Pen1_ge_mid g ha hy hy2 hu0 hu
  have hPL := H g
  have hP3nn : 0 ≤ P3 a g := by
    unfold P3
    exact mul_nonneg two_pos.le (integral_nonneg (by positivity)
      (fun t _ => mul_nonneg (abs_nonneg _) (v_nonneg g _ _)))
  have hiy : IntervalIntegrable (fun s => 2 * (y - 2 * s) * (1 - G a g s * σ a g s)) volume 0 (a * T) :=
    (ii_w g ha _ _).continuousOn_mul
      (show Continuous (fun s : ℝ => 2 * (y - 2 * s)) by fun_prop).continuousOn
  rcases le_or_gt T M with hTM | hMT
  · have hb : (2 * y - 4 * (a * T)) * M
        ≤ ∫ s in (0:ℝ)..(a * T), 2 * (y - 2 * s) * (1 - G a g s * σ a g s) := by
      rw [hM, mu, ← intervalIntegral.integral_const_mul]
      exact integral_mono_on hu0 ((ii_w g ha _ _).const_mul _) hiy
        (fun s hs => mul_le_mul_of_nonneg_right (by linarith [hs.2]) (w_nonneg g ha s))
    nlinarith [mul_nonneg hT0 hM0, mul_le_mul hTM hTM hT0 hM0]
  · have hT1 : a * T ≤ 1 / a := by
      have : y / 2 ≤ 1 / a := by have := one_div_pos.mpr ha0; linarith
      linarith
    have h3 := P3_ge_mid g ha hT0 hT1 hMT
    have hmx : ∀ u v, IntervalIntegrable (fun s => max (T - s) 0 * (1 - G a g s * σ a g s)) volume u v :=
      fun u v => (ii_w g ha _ _).continuousOn_mul
        (show Continuous (fun s : ℝ => max (T - s) 0) by fun_prop).continuousOn
    have hsw : ∀ u v, IntervalIntegrable (fun s => s * (1 - G a g s * σ a g s)) volume u v :=
      fun u v => (ii_w g ha _ _).continuousOn_mul continuous_id.continuousOn
    have hsplit : ∫ s in (0:ℝ)..(a * T), max (T - s) 0 * (1 - G a g s * σ a g s)
        = ∫ s in (0:ℝ)..T, (T - s) * (1 - G a g s * σ a g s) := by
      rw [← integral_add_adjacent_intervals (hmx 0 T) (hmx T (a * T))]
      have e1 : ∫ s in (0:ℝ)..T, max (T - s) 0 * (1 - G a g s * σ a g s)
          = ∫ s in (0:ℝ)..T, (T - s) * (1 - G a g s * σ a g s) := by
        refine integral_congr (fun s hs => ?_)
        rw [uIcc_of_le hT0] at hs
        simp only [max_eq_left (show (0:ℝ) ≤ T - s by linarith [hs.2])]
      have e2 : ∫ s in T..(a * T), max (T - s) 0 * (1 - G a g s * σ a g s) = 0 := by
        rw [integral_congr (g := fun _ => (0:ℝ)) (fun s hs => by
          rw [uIcc_of_le hTu] at hs
          simp only [max_eq_right (show T - s ≤ 0 by linarith [hs.1]), zero_mul])]
        simp
      rw [e1, e2, add_zero]
    have hcomb : ∫ s in (0:ℝ)..(a * T), (2 * y - T * (4 * a + 2)) * (1 - G a g s * σ a g s)
        ≤ ∫ s in (0:ℝ)..(a * T), (2 * (y - 2 * s) * (1 - G a g s * σ a g s)
            - 4 * (max (T - s) 0 * (1 - G a g s * σ a g s))
            - 2 / a * (s * (1 - G a g s * σ a g s))) := by
      refine integral_mono_on hu0 ((ii_w g ha _ _).const_mul _)
        ((hiy.sub ((hmx _ _).const_mul 4)).sub ((hsw _ _).const_mul _)) (fun s hs => ?_)
      have hw := w_nonneg g ha s
      have hsa : 2 / a * s ≤ 2 * T := by
        rw [div_mul_eq_mul_div, div_le_iff₀ ha0]; nlinarith [hs.2]
      have hk : 2 * y - T * (4 * a + 2) ≤ 2 * (y - 2 * s) - 4 * max (T - s) 0 - 2 / a * s := by
        rcases le_total s T with hsT | hsT
        · rw [max_eq_left (by linarith)]; nlinarith
        · rw [max_eq_right (by linarith)]; nlinarith [hs.2]
      nlinarith [mul_le_mul_of_nonneg_right hk hw]
    rw [intervalIntegral.integral_const_mul,
      integral_sub (hiy.sub ((hmx _ _).const_mul 4)) ((hsw _ _).const_mul _),
      integral_sub hiy ((hmx _ _).const_mul 4),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsplit] at hcomb
    have hMdef : M = ∫ s in (0:ℝ)..(a * T), (1 - G a g s * σ a g s) := rfl
    rw [← hMdef] at hcomb
    linarith

end Rel

/-- the remaining part of the middle range, below the case-2 threshold -/
def CaseMid3 (a : ℝ) : Prop := ∀ (g : Rel) (y : ℝ), Rel.IsMin a g → Rel.FOC a g →
  0 ≤ Rel.P a g (1 / a) → Rel.IsLastZero a g y → 1 / a ^ 2 ≤ y →
  8 * y ^ 2 ≤ Rel.Fst a * ((4 * a + 2) ^ 2 + 16) → Rel.Fst a ≤ Rel.F a g

open Rel in
/-- **Case 2** from the penalty inequality. -/
theorem case2_of_penLower {a : ℝ} (ha : 1 ≤ a) (H : PenLower a) (g : Rel) {y : ℝ}
    (hy : IsLastZero a g y) (hy2 : y ≤ 1 / a / 2)
    (hbig : Fst a * ((4 * a + 2) ^ 2 + 16) < 8 * y ^ 2) : Fst a ≤ F a g := by
  have ha0 : 0 < a := by linarith
  have hFs : 0 < Fst a := by unfold Fst; have := Dg_pos ha; positivity
  have hy0 : 0 < y := by
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [← h] at hbig; nlinarith [mul_pos hFs (show (0:ℝ) < (4 * a + 2) ^ 2 + 16 by positivity)]
    · exact h
  by_contra hlt
  push_neg at hlt
  set K := 4 * a + 2 with hK
  have hK0 : 0 < K := by positivity
  set T1 := 2 * y / K with hT1
  have hT10 : 0 ≤ T1 := by positivity
  have hT1K : T1 * K = 2 * y := by rw [hT1]; field_simp
  have hmuc := continuous_mu g ha
  have hψc : ContinuousOn (fun T => mu a g (a * T) - (2 * y - T * K) / 4) (Icc 0 T1) :=
    ((hmuc.comp (continuous_const.mul continuous_id)).sub (by fun_prop)).continuousOn
  have hψ0 : (fun T => mu a g (a * T) - (2 * y - T * K) / 4) 0 ≤ 0 := by
    simp only [mul_zero, zero_mul, sub_zero]
    have : mu a g 0 = 0 := by simp [mu]
    rw [this]; linarith
  have hψ1 : 0 ≤ (fun T => mu a g (a * T) - (2 * y - T * K) / 4) T1 := by
    simp only [hT1K, sub_self, zero_div, sub_zero]
    exact mu_nonneg g ha (by positivity)
  obtain ⟨T', hT', hψT'⟩ := intermediate_value_Icc hT10 hψc ⟨hψ0, hψ1⟩
  have hTK : T' * K ≤ 2 * y := by
    have := mul_le_mul_of_nonneg_right hT'.2 hK0.le; linarith
  have hp := pairing g ha H hy hy2 hT'.1 hTK
  have hM : mu a g (a * T') = (2 * y - T' * K) / 4 := by simp only at hψT'; linarith
  rw [hM] at hp
  have key : 64 * y ^ 2 ≤ (K ^ 2 + 16) * ((2 * y - T' * K) ^ 2 + 16 * T' ^ 2) := by
    nlinarith [sq_nonneg (2 * y * K - T' * (K ^ 2 + 16))]
  have hX : 8 * Fst a < (2 * y - T' * K) ^ 2 + 16 * T' ^ 2 := by
    have : 8 * Fst a * (K ^ 2 + 16) < ((2 * y - T' * K) ^ 2 + 16 * T' ^ 2) * (K ^ 2 + 16) := by
      nlinarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  nlinarith

open Rel in
/-- the middle range from case 2 and the rest -/
theorem caseMid_of {a : ℝ} (ha : 1 ≤ a) (H : PenLower a) (H3 : CaseMid3 a) : CaseMid a := by
  intro g y hmin hfoc hP hy hy1 hy2
  rcases le_or_gt (8 * y ^ 2) (Rel.Fst a * ((4 * a + 2) ^ 2 + 16)) with h | h
  · exact H3 g y hmin hfoc hP hy hy1 h
  · have : y ≤ 1 / a / 2 := by
      have e : 1 / (2 * a) = 1 / a / 2 := by ring
      linarith
    exact case2_of_penLower ha H g hy this h

end Asym
