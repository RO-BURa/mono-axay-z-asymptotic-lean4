/-
  Asym.Gap.Far — case 1 of proof_a5_127_v2.md (§5, the far case y ≥ ε/2),
  proved from the penalty inequality `Pen1 + P3 ≤ F` (a consequence of the
  penalty identity of §2.1, kept here as the hypothesis `PenLower`).
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Area

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym

namespace Rel

/-- `U(s) = ε − 2s − |P(ε − s) − P(s)|` -/
def U (a : ℝ) (g : Rel) (s : ℝ) : ℝ := 1 / a - 2 * s - |P a g (1 / a - s) - P a g s|

/-- `Pen1 = ∫₀^{ε/2} 2U(1 − Gσ)` -/
def Pen1 (a : ℝ) (g : Rel) : ℝ :=
  ∫ s in (0:ℝ)..(1 / a / 2), 2 * U a g s * (1 - G a g s * σ a g s)

/-- `P3 = 2∫₀^{ε²} |P|(1 + g0(at)σ)` -/
def P3 (a : ℝ) (g : Rel) : ℝ :=
  2 * ∫ t in (0:ℝ)..((1 / a) ^ 2), |P a g t| * (1 + g.g0 (a * t) * σ a g t)

/-- `μ(s) = ∫₀ˢ (1 − Gσ)` -/
def mu (a : ℝ) (g : Rel) (s : ℝ) : ℝ := ∫ t in (0:ℝ)..s, (1 - G a g t * σ a g t)

end Rel

/-- the penalty inequality (from the penalty identity, report §8.11) -/
def PenLower (a : ℝ) : Prop := ∀ g : Rel, Rel.Pen1 a g + Rel.P3 a g ≤ Rel.F a g

namespace Rel

variable {a : ℝ} (g : Rel)

lemma Gσ_bd (ha : 1 ≤ a) (t : ℝ) : -1 ≤ G a g t * σ a g t ∧ G a g t * σ a g t ≤ 1 :=
  abs_le.mp (abs_mul_le_one (G_abs g ha t) (σ_abs g t))

lemma w_nonneg (ha : 1 ≤ a) (t : ℝ) : 0 ≤ 1 - G a g t * σ a g t := by
  linarith [(Gσ_bd g ha t).2]

lemma ii_w (ha : 1 ≤ a) (u v : ℝ) :
    IntervalIntegrable (fun t => 1 - G a g t * σ a g t) volume u v := by
  refine ii_of_bound (C := 2) (measurable_const.sub ((G_meas g).mul (σ_meas g ha))) (fun t => ?_) u v
  have := Gσ_bd g ha t
  show |1 - G a g t * σ a g t| ≤ 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `1 − g0σ ≤ a(1 − Gσ)` -/
lemma w_ge (ha : 1 ≤ a) (x : ℝ) :
    1 - g.g0 x * σ a g x ≤ a * (1 - G a g x * σ a g x) := by
  have h := abs_le.mp (abs_mul_le_one (g.b1 x) (σ_abs (a := a) g x))
  have ha0 : a ≠ 0 := by linarith
  have e : a * (1 - G a g x * σ a g x)
      = a - g.g0 x * σ a g x - (a - 1) * (g.g1 x * σ a g x) := by
    unfold G; field_simp; ring
  rw [e]; nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h.2)]

lemma mu_mono (ha : 1 ≤ a) {s s' : ℝ} (hs : s ≤ s') : mu a g s ≤ mu a g s' := by
  unfold mu
  have := integral_interval_sub_left (ii_w g ha 0 s') (ii_w g ha 0 s)
  have h0 : 0 ≤ ∫ t in s..s', (1 - G a g t * σ a g t) :=
    integral_nonneg hs (fun t _ => w_nonneg g ha t)
  linarith

lemma mu_nonneg (ha : 1 ≤ a) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ mu a g s :=
  integral_nonneg hs (fun t _ => w_nonneg g ha t)

lemma absP_mu (ha : 1 ≤ a) (s : ℝ) : |P a g s| = s - mu a g s := by
  have := mu_eq g ha s; unfold mu; linarith

lemma absP_le_lz (ha : 1 ≤ a) {y : ℝ} (hy : IsLastZero a g y) (t : ℝ) :
    |P a g t| ≤ |t - y| := by
  have := P_lip g ha y t
  rwa [hy.2.2.1, sub_zero] at this

lemma absP_le (ha : 1 ≤ a) (t : ℝ) : |P a g t| ≤ |t| := by
  have := P_lip g ha 0 t
  rwa [P_zero, sub_zero, sub_zero] at this

lemma continuous_U (ha : 1 ≤ a) : Continuous (U a g) := by
  have hP := continuous_P g ha
  unfold U
  exact (continuous_const.sub (continuous_const.mul continuous_id)).sub
    (((hP.comp (continuous_const.sub continuous_id)).sub hP).abs)

/-- `Pen1 ≥ (ε/5)·μ(ε/5)` when the last zero is `y ≥ ε/2` -/
lemma Pen1_ge (ha : 1 ≤ a) {y : ℝ} (hy : IsLastZero a g y) (hy2 : 1 / a / 2 ≤ y) :
    1 / a / 5 * mu a g (1 / a / 5) ≤ Pen1 a g := by
  have ha0 : 0 < a := by linarith
  have hy1 := hy.2.1
  set ε := 1 / a with hε
  have hε0 : 0 < ε := by positivity
  have hf : ∀ u v, IntervalIntegrable (fun s => 2 * U a g s * (1 - G a g s * σ a g s)) volume u v :=
    fun u v => (ii_w g ha u v).continuousOn_mul
      ((continuous_const.mul (continuous_U g ha)).continuousOn)
  unfold Pen1
  rw [← integral_add_adjacent_intervals (hf 0 (ε / 5)) (hf (ε / 5) (ε / 2))]
  have h2 : 0 ≤ ∫ s in (ε / 5)..(ε / 2), 2 * U a g s * (1 - G a g s * σ a g s) := by
    refine integral_nonneg (by linarith) (fun s hs => ?_)
    refine mul_nonneg (mul_nonneg two_pos.le ?_) (w_nonneg g ha s)
    have := P_lip g ha s (ε - s)
    have e1 : |ε - s - s| = ε - 2 * s := by rw [abs_of_nonneg (by linarith [hs.2])]; ring
    show 0 ≤ ε - 2 * s - |P a g (ε - s) - P a g s|
    linarith
  have h1 : ∫ s in (0:ℝ)..(ε / 5), ε / 5 * (1 - G a g s * σ a g s)
      ≤ ∫ s in (0:ℝ)..(ε / 5), 2 * U a g s * (1 - G a g s * σ a g s) := by
    refine integral_mono_on (by linarith) ((ii_w g ha _ _).const_mul _) (hf _ _) (fun s hs => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (w_nonneg g ha s)
    have hB : |ε - s - y| ≤ ε / 2 - s := abs_le.mpr ⟨by linarith [hs.2], by linarith⟩
    have hA := abs_le.mp ((absP_le_lz g ha hy (ε - s)).trans hB)
    have hC := abs_le.mp ((absP_le g ha s).trans (le_of_eq (abs_of_nonneg hs.1)))
    have hD : |P a g (ε - s) - P a g s| ≤ ε / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    show ε / 5 ≤ 2 * (ε - 2 * s - |P a g (ε - s) - P a g s|)
    linarith [hs.2]
  rw [intervalIntegral.integral_const_mul] at h1
  unfold mu
  linarith

lemma v_nonneg (x t : ℝ) : 0 ≤ 1 + g.g0 x * σ a g t := by
  linarith [(abs_le.mp (abs_mul_le_one (g.b0 x) (σ_abs (a := a) g t))).1]

lemma ii_h (ha : 1 ≤ a) (u v : ℝ) :
    IntervalIntegrable (fun t => |P a g t| * (1 + g.g0 (a * t) * σ a g t)) volume u v := by
  have hm : IntervalIntegrable (fun t => 1 + g.g0 (a * t) * σ a g t) volume u v := by
    refine ii_of_bound (C := 2)
      (measurable_const.add ((g.m0.comp (measurable_const_mul a)).mul (σ_meas g ha))) (fun t => ?_) u v
    have := abs_le.mp (abs_mul_le_one (g.b0 (a * t)) (σ_abs (a := a) g t))
    show |1 + g.g0 (a * t) * σ a g t| ≤ 2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact hm.continuousOn_mul (continuous_P g ha).abs.continuousOn

lemma ii_wa (ha : 1 ≤ a) (u v : ℝ) :
    IntervalIntegrable (fun t => 1 - G a g (a * t) * σ a g (a * t)) volume u v := by
  refine ii_of_bound (C := 2)
    ((measurable_const.sub ((G_meas g).mul (σ_meas g ha))).comp (measurable_const_mul a)) (fun t => ?_) u v
  have := Gσ_bd g ha (a * t)
  show |1 - G a g (a * t) * σ a g (a * t)| ≤ 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Rel

open Rel in
/-- **Case 1 (far case)** from the penalty inequality. -/
theorem caseFar_of_penLower {a : ℝ} (ha : 5 ≤ a) (H : PenLower a) : CaseFar a := by
  intro g y _hP hy hy2
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  by_contra hlt
  push_neg at hlt
  have hFst : Fst a < (1 / a) ^ 6 / 2 := by
    have hD := Dg_pos ha1
    have e : (1 / a) ^ 6 / 2 = 1 / (2 * a ^ 6) := by field_simp
    rw [e, Fst, div_lt_div_iff₀ (by positivity) (by positivity)]
    unfold Dg
    nlinarith [pow_pos ha0 3, mul_pos (pow_pos ha0 4) (show (0:ℝ) < 2 * a - 1 by linarith)]
  have hy2' : 1 / a / 2 ≤ y := by
    have : 1 / (2 * a) = 1 / a / 2 := by ring
    linarith
  have hPen1 := Pen1_ge g ha1 hy hy2'
  have hPL := H g
  set ε := 1 / a with hε
  have hε0 : 0 < ε := by positivity
  have hε5 : ε ≤ 1 / 5 := by rw [hε, div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have haε : a * ε = 1 := by rw [hε]; field_simp
  have hε3 : ε ^ 3 ≤ 1 / 125 := by
    have := pow_le_pow_left₀ hε0.le hε5 3; norm_num at this; linarith
  have hF : F a g < ε ^ 6 / 2 := by linarith
  have hP3 : 0 ≤ P3 a g := by
    unfold P3
    exact mul_nonneg two_pos.le (integral_nonneg (by positivity)
      (fun t _ => mul_nonneg (abs_nonneg _) (v_nonneg g _ _)))
  have hmu0 := mu_nonneg g ha1 (s := ε / 5) (by positivity)
  set e := 5 * ε ^ 5 / 2 with he
  have he0 : 0 ≤ e := by positivity
  have hmu : mu a g (ε / 5) < e := by
    have h1 : ε / 5 * mu a g (ε / 5) < ε / 5 * e := by
      have : ε / 5 * e = ε ^ 6 / 2 := by rw [he]; ring
      linarith
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  have hnz : ∀ s, e < s → s ≤ ε / 5 → P a g s ≠ 0 := by
    intro s hs1 hs2 h0
    have h1 := absP_mu g ha1 s
    have h2 := mu_mono g ha1 hs2
    rw [h0, abs_zero] at h1
    linarith
  set T := ε ^ 2 / 5 with hT
  have hT0 : 0 ≤ T := by positivity
  have heT : e ≤ T := by
    rw [he, hT]; nlinarith [mul_le_mul_of_nonneg_left hε3 (sq_nonneg ε)]
  have hTε : a * T = ε / 5 := by
    have : a * T = (a * ε) * ε / 5 := by rw [hT]; ring
    rw [this, haε]; ring
  have hTε5 : T ≤ ε / 5 := by rw [hT]; nlinarith
  have hTε2 : T ≤ ε ^ 2 := by rw [hT]; nlinarith [sq_nonneg ε]
  have hsg : ∀ t, e < t → t ≤ T → σ a g (a * t) = σ a g t := by
    intro t ht1 ht2
    have ht0 : 0 < t := lt_of_le_of_lt he0 ht1
    have hat1 : t ≤ a * t := by nlinarith
    have hat2 : a * t ≤ ε / 5 := by rw [← hTε]; exact mul_le_mul_of_nonneg_left ht2 ha0.le
    have hne1 := hnz t ht1 (by linarith)
    have hne2 := hnz (a * t) (by linarith) hat2
    have hcont := (continuous_P g ha1).continuousOn (s := Icc t (a * t))
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
    · simp [σ, Real.sign_of_neg h1, Real.sign_of_neg h2]
    · exfalso
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hat1 hcont ⟨h1.le, h2.le⟩
      exact hnz c (by linarith [hc.1]) (by linarith [hc.2]) hc0
    · exfalso
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hat1 hcont ⟨h2.le, h1.le⟩
      exact hnz c (by linarith [hc.1]) (by linarith [hc.2]) hc0
    · simp [σ, Real.sign_of_pos h1, Real.sign_of_pos h2]
  -- the restricted lower bound
  have hsub : ∫ t in e..T, |P a g t| * (1 + g.g0 (a * t) * σ a g t)
      ≤ ∫ t in (0:ℝ)..(ε ^ 2), |P a g t| * (1 + g.g0 (a * t) * σ a g t) :=
    integral_mono_interval he0 heT hTε2
      (Filter.Eventually.of_forall (fun t => mul_nonneg (abs_nonneg _) (v_nonneg g _ _)))
      (ii_h g ha1 _ _)
  have hlow : ∫ t in e..T, (2 * (t - e) - T * (a * (1 - G a g (a * t) * σ a g (a * t))))
      ≤ ∫ t in e..T, |P a g t| * (1 + g.g0 (a * t) * σ a g t) := by
    refine integral_mono_on heT
      ((((continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _).sub
        (((ii_wa g ha1 _ _).const_mul a).const_mul T)) (ii_h g ha1 _ _) (fun t ht => ?_)
    have hw := w_nonneg g ha1 (a * t)
    have hv := v_nonneg (a := a) g (a * t) t
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      nlinarith [mul_nonneg hT0 (mul_nonneg ha0.le hw), mul_nonneg (abs_nonneg (P a g e)) hv]
    · have hs := hsg t h ht.2
      rw [← hs]
      have wge := w_ge g ha1 (a * t)
      have hc := (abs_le.mp (abs_mul_le_one (g.b0 (a * t)) (σ_abs (a := a) g (a * t)))).2
      have hp1 : t - e < |P a g t| := by
        have := absP_mu g ha1 t
        have := mu_mono g ha1 (show t ≤ ε / 5 by linarith [ht.2])
        linarith
      have hp2 : |P a g t| ≤ T := by
        have := absP_le g ha1 t
        rw [abs_of_pos (lt_of_le_of_lt he0 h)] at this
        linarith [ht.2]
      nlinarith [mul_le_mul_of_nonneg_right hp2 (show (0:ℝ) ≤ 1 - g.g0 (a * t) * σ a g (a * t) by linarith),
        mul_le_mul_of_nonneg_left wge hT0]
  have hcomp : ∫ t in e..T, (2 * (t - e) - T * (a * (1 - G a g (a * t) * σ a g (a * t))))
      = (T - e) ^ 2 - T * ∫ x in (a * e)..(a * T), (1 - G a g x * σ a g x) := by
    have hi1 : IntervalIntegrable (fun t => 2 * (t - e)) volume e T :=
      (by fun_prop : Continuous (fun t : ℝ => 2 * (t - e))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => T * (a * (1 - G a g (a * t) * σ a g (a * t)))) volume e T :=
      ((ii_wa g ha1 _ _).const_mul a).const_mul T
    rw [intervalIntegral.integral_sub hi1 hi2]
    have h1 : ∫ t in e..T, 2 * (t - e) = (T - e) ^ 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => x)]
      simp [integral_id]; ring
    have h2 := intervalIntegral.integral_comp_mul_left (a := e) (b := T)
      (fun x => 1 - G a g x * σ a g x) ha0.ne'
    simp only [smul_eq_mul] at h2
    rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h2]
    field_simp
  have hI : ∫ x in (a * e)..(a * T), (1 - G a g x * σ a g x) ≤ mu a g (ε / 5) := by
    rw [← hTε]
    exact integral_mono_interval (mul_nonneg ha0.le he0) (mul_le_mul_of_nonneg_left heT ha0.le) le_rfl
      (Filter.Eventually.of_forall (fun t => w_nonneg g ha1 t)) (ii_w g ha1 _ _)
  have hP3low : 2 * ((T - e) ^ 2 - T * e) ≤ P3 a g := by
    have hP3def : P3 a g = 2 * ∫ t in (0:ℝ)..(ε ^ 2), |P a g t| * (1 + g.g0 (a * t) * σ a g t) := rfl
    rw [hP3def]
    nlinarith [mul_le_mul_of_nonneg_left (hI.trans hmu.le) hT0]
  have hfin : ε ^ 6 / 2 ≤ 2 * ((T - e) ^ 2 - T * e) := by
    rw [hT, he]
    have key : ε ^ 2 / 2 ≤ 2 * ((1 / 5 - 5 * ε ^ 3 / 2) ^ 2 - ε ^ 3 / 2) := by
      nlinarith [sq_nonneg (ε ^ 3), sq_nonneg ε, pow_pos hε0 3]
    have e1 : 2 * ((ε ^ 2 / 5 - 5 * ε ^ 5 / 2) ^ 2 - ε ^ 2 / 5 * (5 * ε ^ 5 / 2))
        = ε ^ 4 * (2 * ((1 / 5 - 5 * ε ^ 3 / 2) ^ 2 - ε ^ 3 / 2)) := by ring
    rw [e1]
    have : ε ^ 6 / 2 = ε ^ 4 * (ε ^ 2 / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left key (by positivity)
  have hPen1nn : 0 ≤ Pen1 a g := le_trans (mul_nonneg (by positivity) hmu0) hPen1
  linarith

end Asym
