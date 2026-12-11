/-
  Axay34.Loc4 — local lemma, generic part: block evaluation of the near-zone quadratic term,
  splitting of Q, the final algebra, and the generic local theorem (all numerical facts are
  hypotheses, bundled in `LocHyp`; they are checked for a = 3, 4 in LocA3 / LocA4).
  Written with AI Assistant.
-/
import Axay34.Loc3

open MeasureTheory Set

noncomputable section

namespace Axay34
namespace Loc

/-! ## Kernel values -/

lemma kA_one {a s t : ℝ} (h : s + t ≤ 1/a) : kA a (s, t) = 1 := by
  show (if s + t ≤ 1/a then (1:ℝ) else 0) = 1; rw [if_pos h]
lemma kA_zero {a s t : ℝ} (h : 1/a < s + t) : kA a (s, t) = 0 := by
  show (if s + t ≤ 1/a then (1:ℝ) else 0) = 0; rw [if_neg (by linarith)]
lemma kB_one {a s t : ℝ} (h : a * s < t) : kB a (s, t) = 1 := by
  show (if a * s < t then (1:ℝ) else 0) = 1; rw [if_pos h]
lemma kB_zero {a s t : ℝ} (h : t ≤ a * s) : kB a (s, t) = 0 := by
  show (if a * s < t then (1:ℝ) else 0) = 0; rw [if_neg (by linarith)]

lemma U_eq (a : ℝ) (f g : ℝ → ℝ) : U a f g = fun x => 1 * f x + (a - 1) * g x := by
  ext x; unfold U; ring

/-! ## The near-zone quadratic term -/

section blocks
variable {a aL aR bL bR cL cR dL : ℝ} {ua uc ub ud : ℝ → ℝ}

lemma QN_eval (ha : 0 ≤ a) (ga : Good ua) (gc : Good uc) (gb : Good ub) (gd : Good ud)
    (sa : ∀ x, x ∉ Icc aL aR → ua x = 0) (sc : ∀ x, x ∉ Icc cL cR → uc x = 0)
    (sb : ∀ x, x ∉ Icc bL bR → ub x = 0) (sd : ∀ x, x ∉ Icc dL (1/a) → ud x = 0)
    (hac : aL ≤ cL) (hbd : bL ≤ dL)
    (kA1 : aR + aR ≤ 1/a) (kA2 : aR + bR ≤ 1/a) (kA3 : bR + bR ≤ 1/a) (kA4 : 1/a < cL + aL)
    (kA5 : 1/a < cL + bL) (kA6 : 1/a < dL + aL) (kA7 : 1/a < dL + bL)
    (kB1 : a * aR < cL) (kB2 : a * bR < cL) (kB3 : aR ≤ a * aL) (kB4 : aR ≤ a * bL)
    (kB5 : cR ≤ a * cL) (kB6 : cR ≤ a * dL) (kB7 : aR ≤ a * cL) (kB8 : aR ≤ a * dL) :
    A a (U a (fun x => ua x + uc x) (fun x => ub x + ud x)) (U a (fun x => ua x + uc x) (fun x => ub x + ud x))
      = ((∫ s in Icc (0:ℝ) (1/a), ua s) + (a - 1) * ∫ s in Icc (0:ℝ) (1/a), ub s) ^ 2
    ∧ B a (U a (fun x => ua x + uc x) (fun x => ub x + ud x)) (fun x => ua x + uc x)
      = ((∫ s in Icc (0:ℝ) (1/a), ua s) + (a - 1) * ∫ s in Icc (0:ℝ) (1/a), ub s)
          * ∫ t in Icc (0:ℝ) 1, uc t := by
  have gf : Good (fun x => ua x + uc x) := ga.add gc
  have gg : Good (fun x => ub x + ud x) := gb.add gd
  have gN : Good (fun x => 1 * (ua x + uc x) + (a - 1) * (ub x + ud x)) :=
    (gf.const_mul 1).add (gg.const_mul (a - 1))
  rw [U_eq]
  constructor
  · rw [A_lin_left gf gg gN, A_lin_right gf gf gg, A_lin_right gg gf gg]
    rw [A_add_left ga gc gf, A_add_left ga gc gg, A_add_left gb gd gf, A_add_left gb gd gg]
    rw [A_add_right ga ga gc, A_add_right ga gb gd, A_add_right gc ga gc, A_add_right gc gb gd,
      A_add_right gb ga gc, A_add_right gb gb gd, A_add_right gd ga gc, A_add_right gd gb gd]
    rw [A_block sa sa 1 (fun s hs t ht => kA_one (by linarith [hs.2, ht.2])),
      A_block sa sc 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
      A_block sa sb 1 (fun s hs t ht => kA_one (by linarith [hs.2, ht.2])),
      A_block sa sd 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
      A_block sc sa 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
      A_block sc sc 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
      A_block sc sb 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
      A_block sc sd 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
      A_block sb sa 1 (fun s hs t ht => kA_one (by linarith [hs.2, ht.2])),
      A_block sb sc 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
      A_block sb sb 1 (fun s hs t ht => kA_one (by linarith [hs.2, ht.2])),
      A_block sb sd 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
      A_block sd sa 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
      A_block sd sc 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
      A_block sd sb 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1])),
      A_block sd sd 0 (fun s hs t ht => kA_zero (by linarith [hs.1, ht.1]))]
    ring
  · rw [B_lin_left gf gg gf, B_add_left ga gc gf, B_add_left gb gd gf,
      B_add_right ga ga gc, B_add_right gc ga gc, B_add_right gb ga gc, B_add_right gd ga gc]
    rw [B_block sa sa 0 (fun s hs t ht => kB_zero (by
          have := mul_le_mul_of_nonneg_left hs.1 ha; linarith [ht.2])),
      B_block sa sc 1 (fun s hs t ht => kB_one (by
          have := mul_le_mul_of_nonneg_left hs.2 ha; linarith [ht.1])),
      B_block sc sa 0 (fun s hs t ht => kB_zero (by
          have := mul_le_mul_of_nonneg_left hs.1 ha; linarith [ht.2])),
      B_block sc sc 0 (fun s hs t ht => kB_zero (by
          have := mul_le_mul_of_nonneg_left hs.1 ha; linarith [ht.2])),
      B_block sb sa 0 (fun s hs t ht => kB_zero (by
          have := mul_le_mul_of_nonneg_left hs.1 ha; linarith [ht.2])),
      B_block sb sc 1 (fun s hs t ht => kB_one (by
          have := mul_le_mul_of_nonneg_left hs.2 ha; linarith [ht.1])),
      B_block sd sa 0 (fun s hs t ht => kB_zero (by
          have := mul_le_mul_of_nonneg_left hs.1 ha; linarith [ht.2])),
      B_block sd sc 0 (fun s hs t ht => kB_zero (by
          have := mul_le_mul_of_nonneg_left hs.1 ha; linarith [ht.2]))]
    ring

end blocks

/-! ## Splitting Q -/

lemma Q_split {a : ℝ} {u0 u1 UN UF u0N u0F : ℝ → ℝ} (gN : Good UN) (gF : Good UF)
    (g0N : Good u0N) (g0F : Good u0F) (hU : ∀ x, U a u0 u1 x = UN x + UF x)
    (h0 : ∀ x, u0 x = u0N x + u0F x) :
    Qf a u0 u1 = (A a UN UN + 2 * B a UN u0N)
      + (A a UN UF + A a UF UN + 2 * B a UN u0F + 2 * B a UF u0N)
      + (A a UF UF + 2 * B a UF u0F) := by
  have eU : U a u0 u1 = fun x => UN x + UF x := funext hU
  have e0 : u0 = fun x => u0N x + u0F x := funext h0
  unfold Qf
  rw [eU, e0, A_add_left gN gF (gN.add gF), A_add_right gN gN gF, A_add_right gF gN gF,
    B_add_left gN gF (g0N.add g0F), B_add_right gN g0N g0F, B_add_right gF g0N g0F]
  ring

/-! ## Final algebra -/

lemma alg_final {a κa κb κc hf r aLw aRw bLw bRw cLw cRw mN mF Ua Ub Uc E I : ℝ}
    (ha : 2 ≤ a) (hκa : 0 ≤ κa) (hκb : 0 ≤ κb) (hκc : 0 ≤ κc)
    (haL : 0 ≤ aLw) (haR : 0 ≤ aRw) (hbL : 0 ≤ bLw) (hbR : 0 ≤ bRw) (hcL : 0 ≤ cLw) (hcR : 0 ≤ cRw)
    (hmN : 0 ≤ mN) (hmF : 0 ≤ mF) (hm : mN + mF ≤ r)
    (hUa : Ua = -aLw + aRw) (hUb : Ub = -bLw + bRw) (hUc : Uc = cLw - cRw)
    (hI : κa * aLw ^ 2 / 2 + κa * aRw ^ 2 / 2 + κb * bLw ^ 2 / 2 + κb * bRw ^ 2 / 2
        + κc * cLw ^ 2 / 2 + κc * cRw ^ 2 / 2 + hf * mF ≤ I)
    (hpd : 0 ≤ κa / 2 * Ua ^ 2 + κb / 2 * Ub ^ 2 + κc / 2 * Uc ^ 2
        + 4 / a ^ 2 * ((Ua + (a - 1) * Ub) ^ 2 + 2 * ((Ua + (a - 1) * Ub) * Uc)))
    (hE : -((a ^ 2 - 1) * (2 * (mN * mF) + mF ^ 2)) ≤ E)
    (hrad : 8 / a ^ 2 * (a ^ 2 - 1) * r ≤ hf) :
    0 ≤ I + 4 / a ^ 2 * (((Ua + (a - 1) * Ub) ^ 2 + 2 * ((Ua + (a - 1) * Ub) * Uc)) + E) := by
  have k1 : 0 ≤ 4 / a ^ 2 := by positivity
  have ia : κa / 2 * Ua ^ 2 + κa * (aLw * aRw) = κa * aLw ^ 2 / 2 + κa * aRw ^ 2 / 2 := by
    rw [hUa]; ring
  have ib : κb / 2 * Ub ^ 2 + κb * (bLw * bRw) = κb * bLw ^ 2 / 2 + κb * bRw ^ 2 / 2 := by
    rw [hUb]; ring
  have ic : κc / 2 * Uc ^ 2 + κc * (cLw * cRw) = κc * cLw ^ 2 / 2 + κc * cRw ^ 2 / 2 := by
    rw [hUc]; ring
  have pa := mul_nonneg hκa (mul_nonneg haL haR)
  have pb := mul_nonneg hκb (mul_nonneg hbL hbR)
  have pc := mul_nonneg hκc (mul_nonneg hcL hcR)
  have ha2 : 0 ≤ a ^ 2 - 1 := by nlinarith
  set c1 := 8 / a ^ 2 * (a ^ 2 - 1) with hc1
  have hc1n : 0 ≤ c1 := by positivity
  have e1 := mul_le_mul_of_nonneg_left hE k1
  have e2 : 4 / a ^ 2 * -((a ^ 2 - 1) * (2 * (mN * mF) + mF ^ 2))
      = -(c1 * (mF * (mN + mF))) + c1 / 2 * mF ^ 2 := by rw [hc1]; ring
  have t1 : c1 * (mF * (mN + mF)) ≤ c1 * (mF * r) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hmF) hc1n
  have t2 : c1 * (mF * r) ≤ hf * mF := by
    have := mul_le_mul_of_nonneg_right hrad hmF
    linarith [show c1 * (mF * r) = c1 * r * mF by ring]
  have t3 : 0 ≤ c1 / 2 * mF ^ 2 := by positivity
  have e3 : 4 / a ^ 2 * (((Ua + (a - 1) * Ub) ^ 2 + 2 * ((Ua + (a - 1) * Ub) * Uc)) + E)
      = 4 / a ^ 2 * ((Ua + (a - 1) * Ub) ^ 2 + 2 * ((Ua + (a - 1) * Ub) * Uc)) + 4 / a ^ 2 * E := by
    ring
  rw [e3]
  linarith

/-! ## Hypotheses of the generic local theorem -/

structure LocHyp (a p1 p2 q aL aR bL bR cL cR dL κa κb κc hf r : ℝ) : Prop where
  ha : 2 ≤ a
  o : Ord p1 q p2
  z1 : 0 ≤ aL
  z2 : aL ≤ p1
  z3 : p1 ≤ aR
  z4 : aR < cL
  z5 : cL ≤ p2
  z6 : p2 ≤ cR
  z7 : cR ≤ 1
  y1 : 0 ≤ bL
  y2 : bL ≤ q
  y3 : q ≤ bR
  y4 : bR < dL
  y5 : dL ≤ 1/a
  kA1 : aR + aR ≤ 1/a
  kA2 : aR + bR ≤ 1/a
  kA3 : bR + bR ≤ 1/a
  kA4 : 1/a < cL + aL
  kA5 : 1/a < cL + bL
  kA6 : 1/a < dL + aL
  kA7 : 1/a < dL + bL
  kB1 : a * aR < cL
  kB2 : a * bR < cL
  kB3 : aR ≤ a * aL
  kB4 : aR ≤ a * bL
  kB5 : cR ≤ a * cL
  kB6 : cR ≤ a * dL
  kB7 : aR ≤ a * cL
  kB8 : aR ≤ a * dL
  ka : 0 ≤ κa
  kb : 0 ≤ κb
  kc : 0 ≤ κc
  hzaL : ∀ x, aL < x → x < p1 → κa * (p1 - x) ≤ h0 a p1 p2 q x
  hzaR : ∀ x, p1 < x → x < aR → κa * (x - p1) ≤ h0 a p1 p2 q x
  hzcL : ∀ x, cL < x → x < p2 → κc * (p2 - x) ≤ h0 a p1 p2 q x
  hzcR : ∀ x, p2 < x → x < cR → κc * (x - p2) ≤ h0 a p1 p2 q x
  hzbL : ∀ x, bL < x → x < q → κb * (q - x) ≤ h1 a p1 p2 q x
  hzbR : ∀ x, q < x → x < bR → κb * (x - q) ≤ h1 a p1 p2 q x
  hzd : ∀ x, dL < x → x < 1/a → 0 ≤ h1 a p1 p2 q x
  hf0a : ∀ x, 0 < x → x < aL → hf ≤ h0 a p1 p2 q x
  hf0b : ∀ x, aR < x → x < cL → hf ≤ h0 a p1 p2 q x
  hf0c : ∀ x, cR < x → x < 1 → hf ≤ h0 a p1 p2 q x
  hf1a : ∀ x, 0 < x → x < bL → hf ≤ h1 a p1 p2 q x
  hf1b : ∀ x, bR < x → x < dL → hf ≤ h1 a p1 p2 q x
  pd : ∀ Ua Ub Uc : ℝ, 0 ≤ κa / 2 * Ua ^ 2 + κb / 2 * Ub ^ 2 + κc / 2 * Uc ^ 2
        + 4 / a ^ 2 * ((Ua + (a - 1) * Ub) ^ 2 + 2 * ((Ua + (a - 1) * Ub) * Uc))
  rad : 8 / a ^ 2 * (a ^ 2 - 1) * r ≤ hf

end Loc
end Axay34
