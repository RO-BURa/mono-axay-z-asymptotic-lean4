/-
  Asym.Gap.Area — the area identity of proof_a5_127_v2.md, §2.2:
    |P(s)| = ∫₀ˢ sign(P)·G,   equivalently   ∫₀ˢ (1 − G·sign P) = s − |P(s)|.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Blueprint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Abs

open MeasureTheory Set

noncomputable section

namespace Asym

namespace Rel

variable {a : ℝ} (g : Rel)

/-- `σ = sign P` -/
def σ (a : ℝ) (g : Rel) (t : ℝ) : ℝ := Real.sign (P a g t)

lemma measurable_realSign : Measurable Real.sign := by
  have e : Real.sign = fun r : ℝ => if r < 0 then -1 else if 0 < r then 1 else 0 := by
    funext r; rfl
  rw [e]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma σ_meas (ha : 1 ≤ a) : Measurable (σ a g) :=
  measurable_realSign.comp (continuous_P g ha).measurable

lemma σ_abs (t : ℝ) : |σ a g t| ≤ 1 := by
  unfold σ
  rcases Real.sign_apply_eq (P a g t) with h | h | h <;> rw [h] <;> norm_num

lemma lip_absP (ha : 1 ≤ a) : LipschitzWith 1 (fun t => |P a g t|) := by
  refine LipschitzWith.of_dist_le_mul (fun u v => ?_)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (P_lip g ha v u)

/-- **area identity** -/
theorem absP_eq (ha : 1 ≤ a) (s : ℝ) :
    |P a g s| = ∫ t in (0:ℝ)..s, σ a g t * G a g t := by
  set f : ℝ → ℝ := fun t => |P a g t| with hf
  have hac : AbsolutelyContinuousOnInterval f 0 s :=
    ((lip_absP g ha).lipschitzOnWith).absolutelyContinuousOnInterval
  have hftc := hac.integral_deriv_eq_sub
  simp only [hf, P_zero, abs_zero, sub_zero] at hftc
  rw [← hftc]
  apply intervalIntegral.integral_congr_ae
  have hLeb := (ii_G g ha 0 s).ae_hasDerivAt_integral
  filter_upwards [hLeb, hac.ae_differentiableAt] with x hx hd hxI
  have hxI' : x ∈ uIcc 0 s := uIoc_subset_uIcc hxI
  have hP : HasDerivAt (P a g) (G a g x) x := hx hxI' 0 (by simp)
  rcases lt_trichotomy (P a g x) 0 with hneg | hzero | hpos
  · have h2 : HasDerivAt (fun t => |P a g t|) (-1 * G a g x) x :=
      (hasDerivAt_abs_neg hneg).comp x hP
    rw [h2.deriv]; simp [σ, Real.sign_of_neg hneg]
  · -- `f ≥ 0 = f x`: a local minimum, so the derivative is `0`
    have hmin : IsLocalMin f x := Filter.Eventually.of_forall (fun y => by
      simp only [hf, hzero, abs_zero]; exact abs_nonneg _)
    rw [hmin.deriv_eq_zero]; simp [σ, hzero]
  · have h2 : HasDerivAt (fun t => |P a g t|) (1 * G a g x) x :=
      (hasDerivAt_abs_pos hpos).comp x hP
    rw [h2.deriv]; simp [σ, Real.sign_of_pos hpos]

/-- `μ(s) = ∫₀ˢ (1 − G σ) = s − |P(s)|` -/
theorem mu_eq (ha : 1 ≤ a) (s : ℝ) :
    ∫ t in (0:ℝ)..s, (1 - G a g t * σ a g t) = s - |P a g s| := by
  have hii : IntervalIntegrable (fun t => σ a g t * G a g t) volume 0 s :=
    ii_of_bound ((σ_meas g ha).mul (G_meas g)) (fun t => abs_mul_le_one (σ_abs g t) (G_abs g ha t)) 0 s
  have e : (fun t => 1 - G a g t * σ a g t) = fun t => 1 - σ a g t * G a g t := by
    funext t; ring
  rw [e, intervalIntegral.integral_sub intervalIntegrable_const hii, absP_eq g ha]
  simp

end Rel

end Asym
