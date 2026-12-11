/-
  Axay34.Loc7 — the value F(g*) as two one–dimensional integrals, and a helper for
  integrating a piecewise linear function.  Written with AI Assistant.
-/
import Axay34.Loc6

open MeasureTheory Set

noncomputable section

namespace Axay34
namespace Loc

lemma ii_lin {f : ℝ → ℝ} {u v c0 c1 : ℝ} (huv : u ≤ v) (h : ∀ x, u < x → x < v → f x = c0 + c1 * x) :
    ∫ x in u..v, f x = c0 * (v - u) + c1 * (v ^ 2 - u ^ 2) / 2 := by
  rw [ii_congr_Ioo huv (fun x hx => h x hx.1 hx.2),
    intervalIntegral.integral_add (f := fun _ => c0) (g := fun x => c1 * x) intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

lemma int_GPhi (a p1 p2 q : ℝ) (hia : 1/a ≤ 1) :
    IntegrableOn (fun s => Gs a p1 p2 q s * PhiE a p1 p2 q (1/a - s)) (Icc (0:ℝ) (1/a)) := by
  have hc : Continuous (fun s => PhiE a p1 p2 q (1/a - s)) :=
    (continuous_PhiE a p1 p2 q).comp (continuous_const.sub continuous_id)
  have := (int_hw hc.measurable (bdd_cont hc) (good_Gs a p1 p2 q)).mono_set
    (Icc_subset_Icc le_rfl hia)
  refine this.congr_fun (fun s _ => ?_) measurableSet_Icc
  ring

lemma int_Gphi (a p1 p2 q : ℝ) (hia : 1/a ≤ 1) :
    IntegrableOn (fun s => Gs a p1 p2 q s * phiE a p1 p2 s) (Icc (0:ℝ) (1/a)) := by
  have hc := continuous_phiE a p1 p2
  have := (int_hw hc.measurable (bdd_cont hc) (good_Gs a p1 p2 q)).mono_set
    (Icc_subset_Icc le_rfl hia)
  refine this.congr_fun (fun s _ => ?_) measurableSet_Icc
  ring

theorem F_star_eq {a p1 p2 q : ℝ} (ha : 0 < a) (o : Ord p1 q p2) :
    F a (gst0 p1 p2) (gst1 q) = 1 / (2 * a ^ 2) + 1 / a ^ 2 *
      ((∫ s in Icc (0:ℝ) (1/a), Gs a p1 p2 q s * PhiE a p1 p2 q (1/a - s))
        + 2 * ∫ s in Icc (0:ℝ) (1/a), Gs a p1 p2 q s * phiE a p1 p2 s) := by
  have hG : Gc a (gst0 p1 p2) (gst1 q) = Gs a p1 p2 q := rfl
  unfold F
  rw [hG, A_iter (good_Gs a p1 p2 q) (good_Gs a p1 p2 q),
    B_iter_left (good_Gs a p1 p2 q) (good_gst0 p1 p2)]
  have e1 : (∫ s in Icc (0:ℝ) (1/a), Gs a p1 p2 q s * ∫ t in Icc (0:ℝ) (1/a), kA a (s, t) * Gs a p1 p2 q t)
      = ∫ s in Icc (0:ℝ) (1/a), Gs a p1 p2 q s * PhiE a p1 p2 q (1/a - s) :=
    setIntegral_congr_fun measurableSet_Icc (fun s hs => by
      rw [profile_a ha o.h0 (o.h0.trans o.h1) s hs])
  have e2 : (∫ s in Icc (0:ℝ) (1/a), Gs a p1 p2 q s * ∫ t in Icc (0:ℝ) 1, kB a (s, t) * gst0 p1 p2 t)
      = ∫ s in Icc (0:ℝ) (1/a), Gs a p1 p2 q s * phiE a p1 p2 s :=
    setIntegral_congr_fun measurableSet_Icc (fun s hs => by
      rw [profile_phi (p1 := p1) ha o.h3 s hs])
  rw [e1, e2]

end Loc
end Axay34
