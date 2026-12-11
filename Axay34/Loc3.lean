/-
  Axay34.Loc3 — local lemma, generic tools: interval-integral comparison on open intervals,
  the weighted bathtub inequality (zones), far-region bounds, boundedness of h0, h1.
  Written with AI Assistant.
-/
import Axay34.Loc2

open MeasureTheory Set

noncomputable section

namespace Axay34
namespace Loc

/-! ## Interval integrals: conversion, congruence and comparison on open intervals -/

lemma sInt_ii {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) : ∫ x in Icc u v, f x = ∫ x in u..v, f x := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le huv]

lemma ii_congr_Ioo {f g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) (h : ∀ x ∈ Ioo u v, f x = g x) :
    ∫ x in u..v, f x = ∫ x in u..v, g x := by
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

lemma ii_mono_Ioo {f g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) (hf : IntervalIntegrable f volume u v)
    (hg : IntervalIntegrable g volume u v) (h : ∀ x ∈ Ioo u v, f x ≤ g x) :
    ∫ x in u..v, f x ≤ ∫ x in u..v, g x := by
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_on (hf.1.mono_set Ioo_subset_Ioc_self) (hg.1.mono_set Ioo_subset_Ioc_self)
    measurableSet_Ioo h

lemma ii_of_Icc {f : ℝ → ℝ} {lo hi u v : ℝ} (hI : IntegrableOn f (Icc lo hi)) (hlu : lo ≤ u)
    (huv : u ≤ v) (hvh : v ≤ hi) : IntervalIntegrable f volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
  exact hI.mono_set (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)

lemma ii_nonneg {w : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) (hw : ∀ x, 0 ≤ w x) : 0 ≤ ∫ x in u..v, w x :=
  intervalIntegral.integral_nonneg huv (fun x _ => hw x)

/-- integral of an interval indicator over a larger interval -/
lemma int_ind_Icc {f : ℝ → ℝ} {lo hi u v : ℝ} (hlu : lo ≤ u) (huv : u ≤ v) (hvh : v ≤ hi) :
    ∫ x in Icc lo hi, (Icc u v).indicator f x = ∫ x in u..v, f x := by
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr (Icc_subset_Icc hlu hvh),
    sInt_ii huv]

/-! ## Weighted bathtub (zones) -/

section bathtub
variable {h w : ℝ → ℝ}

lemma lin_neg_part (β m : ℝ) (hm : 0 ≤ m) :
    ∫ x in β..β + m, (x - (β + m)) = -(m ^ 2 / 2) := by
  have i : IntervalIntegrable (fun x : ℝ => x) volume β (β + m) := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i intervalIntegrable_const, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma lin_neg_part' (β m : ℝ) (hm : 0 ≤ m) :
    ∫ x in β - m..β, ((β - m) - x) = -(m ^ 2 / 2) := by
  have i : IntervalIntegrable (fun x : ℝ => x) volume (β - m) β := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const i, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- `∫_β^v (x−β) w ≥ (∫_β^v w)²/2` for `0 ≤ w ≤ 1` -/
lemma bath_right {β v : ℝ} (hβv : β ≤ v) (iw : IntervalIntegrable w volume β v)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    (∫ x in β..v, w x) ^ 2 / 2 ≤ ∫ x in β..v, (x - β) * w x := by
  set m := ∫ x in β..v, w x with hm
  have hm0 : 0 ≤ m := ii_nonneg hβv (fun x => (hw x).1)
  have hmv : m ≤ v - β := by
    have := ii_mono_Ioo hβv iw intervalIntegrable_const (fun x _ => (hw x).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this; exact this
  have cont : Continuous (fun x : ℝ => min (x - β - m) 0) := by fun_prop
  have i1 : IntervalIntegrable (fun x => m * w x) volume β v := iw.const_mul m
  have i2 : IntervalIntegrable (fun x : ℝ => min (x - β - m) 0) volume β v := cont.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x => (x - β) * w x) volume β v :=
    iw.continuousOn_mul (by fun_prop)
  have key : ∫ x in β..v, (m * w x + min (x - β - m) 0) ≤ ∫ x in β..v, (x - β) * w x := by
    apply ii_mono_Ioo hβv (i1.add i2) i3
    intro x _
    obtain ⟨w0, w1⟩ := hw x
    rcases le_total (x - β - m) 0 with hc | hc
    · rw [min_eq_left hc]; nlinarith
    · rw [min_eq_right hc]; nlinarith
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul] at key
  have split := intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable (μ := volume) β (β + m)) (cont.intervalIntegrable (μ := volume) (β + m) v)
  have p1 : ∫ x in β..β + m, min (x - β - m) 0 = -(m ^ 2 / 2) := by
    rw [← lin_neg_part β m hm0]
    exact intervalIntegral.integral_congr (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      rw [min_eq_left (by linarith [hx.2])]; ring)
  have p2 : ∫ x in β + m..v, min (x - β - m) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      rw [min_eq_right (by linarith [hx.1])])]
    simp
  rw [← split, p1, p2] at key
  nlinarith

lemma bath_left {u β : ℝ} (huβ : u ≤ β) (iw : IntervalIntegrable w volume u β)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    (∫ x in u..β, w x) ^ 2 / 2 ≤ ∫ x in u..β, (β - x) * w x := by
  set m := ∫ x in u..β, w x with hm
  have hm0 : 0 ≤ m := ii_nonneg huβ (fun x => (hw x).1)
  have hmv : m ≤ β - u := by
    have := ii_mono_Ioo huβ iw intervalIntegrable_const (fun x _ => (hw x).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this; exact this
  have cont : Continuous (fun x : ℝ => min (β - x - m) 0) := by fun_prop
  have i1 : IntervalIntegrable (fun x => m * w x) volume u β := iw.const_mul m
  have i2 : IntervalIntegrable (fun x : ℝ => min (β - x - m) 0) volume u β := cont.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x => (β - x) * w x) volume u β :=
    iw.continuousOn_mul (by fun_prop)
  have key : ∫ x in u..β, (m * w x + min (β - x - m) 0) ≤ ∫ x in u..β, (β - x) * w x := by
    apply ii_mono_Ioo huβ (i1.add i2) i3
    intro x _
    obtain ⟨w0, w1⟩ := hw x
    rcases le_total (β - x - m) 0 with hc | hc
    · rw [min_eq_left hc]; nlinarith
    · rw [min_eq_right hc]; nlinarith
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul] at key
  have split := intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable (μ := volume) u (β - m)) (cont.intervalIntegrable (μ := volume) (β - m) β)
  have p1 : ∫ x in β - m..β, min (β - x - m) 0 = -(m ^ 2 / 2) := by
    rw [← lin_neg_part' β m hm0]
    exact intervalIntegral.integral_congr (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      rw [min_eq_left (by linarith [hx.1])]; ring)
  have p2 : ∫ x in u..β - m, min (β - x - m) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      rw [min_eq_right (by linarith [hx.2])])]
    simp
  rw [← split, p1, p2] at key
  nlinarith

lemma wzone_right {β v κ : ℝ} (hβv : β ≤ v) (hκ : 0 ≤ κ) (iw : IntervalIntegrable w volume β v)
    (ihw : IntervalIntegrable (fun x => h x * w x) volume β v) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hh : ∀ x, β < x → x < v → κ * (x - β) ≤ h x) :
    κ * (∫ x in β..v, w x) ^ 2 / 2 ≤ ∫ x in β..v, h x * w x := by
  have b := bath_right hβv iw hw
  have i3 : IntervalIntegrable (fun x => κ * ((x - β) * w x)) volume β v :=
    (iw.continuousOn_mul (by fun_prop)).const_mul κ
  have c : ∫ x in β..v, κ * ((x - β) * w x) ≤ ∫ x in β..v, h x * w x :=
    ii_mono_Ioo hβv i3 ihw (fun x hx => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hh x hx.1 hx.2) (hw x).1)
  rw [intervalIntegral.integral_const_mul] at c
  nlinarith

lemma wzone_left {u β κ : ℝ} (huβ : u ≤ β) (hκ : 0 ≤ κ) (iw : IntervalIntegrable w volume u β)
    (ihw : IntervalIntegrable (fun x => h x * w x) volume u β) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hh : ∀ x, u < x → x < β → κ * (β - x) ≤ h x) :
    κ * (∫ x in u..β, w x) ^ 2 / 2 ≤ ∫ x in u..β, h x * w x := by
  have b := bath_left huβ iw hw
  have i3 : IntervalIntegrable (fun x => κ * ((β - x) * w x)) volume u β :=
    (iw.continuousOn_mul (by fun_prop)).const_mul κ
  have c : ∫ x in u..β, κ * ((β - x) * w x) ≤ ∫ x in u..β, h x * w x :=
    ii_mono_Ioo huβ i3 ihw (fun x hx => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hh x hx.1 hx.2) (hw x).1)
  rw [intervalIntegral.integral_const_mul] at c
  nlinarith

lemma wfar {u v c : ℝ} (huv : u ≤ v) (iw : IntervalIntegrable w volume u v)
    (ihw : IntervalIntegrable (fun x => h x * w x) volume u v) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hh : ∀ x, u < x → x < v → c ≤ h x) :
    c * ∫ x in u..v, w x ≤ ∫ x in u..v, h x * w x := by
  rw [← intervalIntegral.integral_const_mul]
  exact ii_mono_Ioo huv (iw.const_mul c) ihw (fun x hx =>
    mul_le_mul_of_nonneg_right (hh x hx.1 hx.2) (hw x).1)

end bathtub

/-! ## Boundedness of h0, h1 on [0,1] -/

lemma bdd_cont {f : ℝ → ℝ} (hf : Continuous f) : ∃ C, ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩

lemma h0_bdd (a p1 p2 q : ℝ) : ∃ C, ∀ x ∈ Icc (0:ℝ) 1, |h0 a p1 p2 q x| ≤ C := by
  obtain ⟨C1, hC1⟩ := bdd_cont (continuous_hA a p1 p2 q)
  obtain ⟨C2, hC2⟩ := bdd_cont (continuous_psiE a p1 p2 q)
  refine ⟨|4 / a ^ 2| * (C1 + C2), fun x hx => ?_⟩
  unfold h0
  rw [abs_mul, abs_mul, abs_neg, abs_gst0, mul_one]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hi : |(Icc (0:ℝ) (1/a)).indicator (hA a p1 p2 q) x| ≤ C1 := by
    by_cases h : x ∈ Icc (0:ℝ) (1/a)
    · rw [indicator_of_mem h]; exact hC1 x hx
    · rw [indicator_of_notMem h, abs_zero]; exact (abs_nonneg _).trans (hC1 x hx)
  calc _ ≤ |(Icc (0:ℝ) (1/a)).indicator (hA a p1 p2 q) x| + |psiE a p1 p2 q x| := abs_add_le _ _
    _ ≤ C1 + C2 := add_le_add hi (hC2 x hx)

lemma h1_bdd (a p1 p2 q : ℝ) : ∃ C, ∀ x ∈ Icc (0:ℝ) 1, |h1 a p1 p2 q x| ≤ C := by
  obtain ⟨C1, hC1⟩ := bdd_cont (continuous_hA a p1 p2 q)
  refine ⟨|4 / a ^ 2 * (a - 1)| * C1, fun x hx => ?_⟩
  unfold h1
  rw [show -(4 / a ^ 2) * (a - 1) * gst1 q x * hA a p1 p2 q x
      = -(4 / a ^ 2 * (a - 1)) * gst1 q x * hA a p1 p2 q x by ring,
    abs_mul, abs_mul, abs_neg, abs_gst1, mul_one]
  exact mul_le_mul_of_nonneg_left (hC1 x hx) (abs_nonneg _)

lemma int_hw {h w : ℝ → ℝ} (hm : Measurable h) (hb : ∃ C, ∀ x ∈ Icc (0:ℝ) 1, |h x| ≤ C)
    (gw : Good w) : IntegrableOn (fun x => h x * w x) (Icc (0:ℝ) 1) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨D, hD0, hD⟩ := gw.bdd
  apply Measure.integrableOn_of_bounded (M := C * D) (vIcc 0 1) (hm.mul gw.meas).aestronglyMeasurable
  refine ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => ?_)
  rw [Real.norm_eq_abs]; show |h x * w x| ≤ C * D; rw [abs_mul]
  exact mul_le_mul (hC x hx) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x hx))

end Loc
end Axay34
