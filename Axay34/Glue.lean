/-
  Axay34.Glue — joining the local lemma (near g* and near −g*) with the far-region bound.
  Written with AI Assistant.
-/
import Axay34.Loc7

open MeasureTheory Set

noncomputable section

namespace Axay34

lemma abs_pm_sum {g s : ℝ} (hg : |g| ≤ 1) (hs : s = 1 ∨ s = -1) : |-g - s| = 2 - |g - s| := by
  obtain ⟨h1, h2⟩ := abs_le.mp hg
  rcases hs with rfl | rfl
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

lemma int_flip {g s : ℝ → ℝ} (gg : Good g) (gs : Good s) (hb : ∀ x, |g x| ≤ 1)
    (hs : ∀ x, s x = 1 ∨ s x = -1) {lo hi : ℝ} (hlh : lo ≤ hi) :
    (∫ x in Icc lo hi, |-g x - s x|) = 2 * (hi - lo) - ∫ x in Icc lo hi, |g x - s x| := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun x _ => abs_pm_sum (hb x) (hs x)),
    integral_sub (Loc.gint (good_const 2) (Loc.vIcc _ _)) (Loc.gint (gg.sub gs).abs' (Loc.vIcc _ _)),
    Loc.integral_const_Icc _ _ _ hlh]
  ring

lemma distA_neg {a p1 p2 q : ℝ} (ha : 0 < a) {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) :
    distA a p1 p2 q (fun x => -g0 x) (fun x => -g1 x) = 2 * (1 + 1/a) - distA a p1 p2 q g0 g1 := by
  unfold distA
  rw [int_flip hg.good0 (good_gst0 p1 p2) hg.b0 (gst0_pm p1 p2) zero_le_one,
    int_flip hg.good1 (good_gst1 q) hg.b1 (gst1_pm q) (by positivity)]
  ring

/-- the case split: near g*, near −g*, or far from both -/
theorem glue {a p1 p2 q r Fs : ℝ} (ha : 0 < a)
    (hloc : ∀ g0 g1 : ℝ → ℝ, Adm g0 g1 → distA a p1 p2 q g0 g1 ≤ 2 * r → Fs ≤ F a g0 g1)
    (hfar : ∀ g0 g1 : ℝ → ℝ, Adm g0 g1 →
      (1 + 1/a - distA a p1 p2 q g0 g1) ^ 2 ≤ (1 + 1/a - 2 * r) ^ 2 → Fs ≤ F a g0 g1)
    {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) : Fs ≤ F a g0 g1 := by
  set d := distA a p1 p2 q g0 g1 with hd
  rcases le_or_gt d (2 * r) with h1 | h1
  · exact hloc g0 g1 hg h1
  rcases le_or_gt (2 * (1 + 1/a) - 2 * r) d with h2 | h2
  · have hn := hloc _ _ hg.neg (by rw [distA_neg ha hg, ← hd]; linarith)
    rwa [F_neg] at hn
  · exact hfar g0 g1 hg (sq_le_sq' (by linarith) (by linarith))

end Axay34
