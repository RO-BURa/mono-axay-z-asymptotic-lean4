/-
  Axay34.Star — admissible (relaxed) colourings, the optimal colourings g* for a = 3, 4,
  and the L¹ distance to g*.  These are the shared interfaces of the local lemma, the cell
  inequality and the glue.  Written with AI Assistant.

  a = 3 :  g0* = +1 on [12/247, 82/247], −1 elsewhere;   g1* = +1 on [14/247, 1], −1 below.
  a = 4 :  g0* = +1 on [16/569, 142/569], −1 elsewhere;  g1* = +1 on [18/569, 1], −1 below.
  (D = 8a³ + 4a² − 2a + 1;  B0 = [4a/D, (8a²+4a−2)/D],  B1 = (4a+2)/D.)
-/
import Axay34.Defs

open MeasureTheory Set

noncomputable section

namespace Axay34

/-- a relaxed colouring: measurable, values in [−1, 1] -/
structure Adm (g0 g1 : ℝ → ℝ) : Prop where
  m0 : Measurable g0
  m1 : Measurable g1
  b0 : ∀ x, |g0 x| ≤ 1
  b1 : ∀ x, |g1 x| ≤ 1

lemma Adm.good0 {g0 g1 : ℝ → ℝ} (h : Adm g0 g1) : Good g0 := good_of_bound h.m0 h.b0
lemma Adm.good1 {g0 g1 : ℝ → ℝ} (h : Adm g0 g1) : Good g1 := good_of_bound h.m1 h.b1

lemma Adm.neg {g0 g1 : ℝ → ℝ} (h : Adm g0 g1) : Adm (fun x => -g0 x) (fun x => -g1 x) :=
  ⟨h.m0.neg, h.m1.neg, fun x => by rw [abs_neg]; exact h.b0 x, fun x => by rw [abs_neg]; exact h.b1 x⟩

/-- the step profile of g0* : +1 on [p1, p2], −1 elsewhere -/
def gst0 (p1 p2 : ℝ) (x : ℝ) : ℝ := 2 * I p1 p2 x - 1
/-- the step profile of g1* : +1 on [q, 1], −1 elsewhere -/
def gst1 (q : ℝ) (x : ℝ) : ℝ := 2 * I q 1 x - 1

lemma gst0_pm (p1 p2 x : ℝ) : gst0 p1 p2 x = 1 ∨ gst0 p1 p2 x = -1 := by
  unfold gst0 I; by_cases h : x ∈ Icc p1 p2 <;> simp [h] <;> norm_num
lemma gst1_pm (q x : ℝ) : gst1 q x = 1 ∨ gst1 q x = -1 := by
  unfold gst1 I; by_cases h : x ∈ Icc q 1 <;> simp [h] <;> norm_num

lemma good_gst0 (p1 p2 : ℝ) : Good (gst0 p1 p2) := ((good_I p1 p2).const_mul 2).sub (good_const 1)
lemma good_gst1 (q : ℝ) : Good (gst1 q) := ((good_I q 1).const_mul 2).sub (good_const 1)

/-- L¹ distance to (g0*, g1*) on Ω = [0,1] ⊔ [0,1/a] (twice the flipped mass) -/
def distA (a p1 p2 q : ℝ) (g0 g1 : ℝ → ℝ) : ℝ :=
  (∫ x in Icc (0:ℝ) 1, |g0 x - gst0 p1 p2 x|) + ∫ x in Icc (0:ℝ) (1/a), |g1 x - gst1 q x|

namespace A3
def gs0 : ℝ → ℝ := gst0 (12/247) (82/247)
def gs1 : ℝ → ℝ := gst1 (14/247)
def dist (g0 g1 : ℝ → ℝ) : ℝ := distA 3 (12/247) (82/247) (14/247) g0 g1
end A3

namespace A4
def gs0 : ℝ → ℝ := gst0 (16/569) (142/569)
def gs1 : ℝ → ℝ := gst1 (18/569)
def dist (g0 g1 : ℝ → ℝ) : ℝ := distA 4 (16/569) (142/569) (18/569) g0 g1
end A4

end Axay34
