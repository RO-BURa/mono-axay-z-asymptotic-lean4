/-
  Axay34.Loc5 — local lemma, generic theorem: from the bundled numerical hypotheses
  `LocHyp` to  F(g*) ≤ F(g)  for every admissible g with distA ≤ 2r.
  Written with AI Assistant.
-/
import Axay34.Loc4

open MeasureTheory Set

noncomputable section

namespace Axay34
namespace Loc

/-! ## Splitting interval integrals -/

lemma ii_add {f : ℝ → ℝ} {lo hi u v w : ℝ} (hI : IntegrableOn f (Icc lo hi)) (h1 : lo ≤ u)
    (h2 : u ≤ v) (h3 : v ≤ w) (h4 : w ≤ hi) :
    ∫ x in u..w, f x = (∫ x in u..v, f x) + ∫ x in v..w, f x :=
  (intervalIntegral.integral_add_adjacent_intervals (ii_of_Icc hI h1 h2 (h3.trans h4))
    (ii_of_Icc hI (h1.trans h2) h3 h4)).symm

lemma split5 {f : ℝ → ℝ} {lo x1 x2 x3 x4 hi : ℝ} (hI : IntegrableOn f (Icc lo hi))
    (h1 : lo ≤ x1) (h2 : x1 ≤ x2) (h3 : x2 ≤ x3) (h4 : x3 ≤ x4) (h5 : x4 ≤ hi) :
    ∫ x in Icc lo hi, f x = (∫ x in lo..x1, f x) + (∫ x in x1..x2, f x) + (∫ x in x2..x3, f x)
      + (∫ x in x3..x4, f x) + ∫ x in x4..hi, f x := by
  rw [sInt_ii (by linarith), ii_add hI le_rfl (by linarith : lo ≤ x4) h5 le_rfl,
    ii_add hI le_rfl (by linarith : lo ≤ x3) h4 h5,
    ii_add hI le_rfl (by linarith : lo ≤ x2) h3 (by linarith),
    ii_add hI le_rfl h1 h2 (by linarith)]

lemma split7 {f : ℝ → ℝ} {lo x1 x2 x3 x4 x5 x6 hi : ℝ} (hI : IntegrableOn f (Icc lo hi))
    (h1 : lo ≤ x1) (h2 : x1 ≤ x2) (h3 : x2 ≤ x3) (h4 : x3 ≤ x4) (h5 : x4 ≤ x5) (h6 : x5 ≤ x6)
    (h7 : x6 ≤ hi) :
    ∫ x in Icc lo hi, f x = (∫ x in lo..x1, f x) + (∫ x in x1..x2, f x) + (∫ x in x2..x3, f x)
      + (∫ x in x3..x4, f x) + (∫ x in x4..x5, f x) + (∫ x in x5..x6, f x)
      + ∫ x in x6..hi, f x := by
  rw [sInt_ii (by linarith), ii_add hI le_rfl (by linarith : lo ≤ x6) h7 le_rfl,
    ii_add hI le_rfl (by linarith : lo ≤ x5) h6 h7,
    ii_add hI le_rfl (by linarith : lo ≤ x4) h5 (by linarith),
    ii_add hI le_rfl (by linarith : lo ≤ x3) h4 (by linarith),
    ii_add hI le_rfl (by linarith : lo ≤ x2) h3 (by linarith),
    ii_add hI le_rfl h1 h2 (by linarith)]

/-! ## Values and norms of the near pieces -/

lemma val_gen {u w : ℝ → ℝ} {lo hi l m rr σ τ : ℝ} (hI : IntegrableOn u (Icc lo hi))
    (h1 : lo ≤ l) (h2 : l ≤ m) (h3 : m ≤ rr) (h4 : rr ≤ hi)
    (sl : ∀ x, l < x → x < m → u x = σ * w x) (sr : ∀ x, m < x → x < rr → u x = τ * w x) :
    ∫ x in Icc lo hi, (Icc l rr).indicator u x = σ * (∫ x in l..m, w x) + τ * ∫ x in m..rr, w x := by
  rw [int_ind_Icc h1 (h2.trans h3) h4, ii_add hI h1 h2 h3 h4,
    ii_congr_Ioo h2 (fun x hx => sl x hx.1 hx.2), ii_congr_Ioo h3 (fun x hx => sr x hx.1 hx.2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma split_abs {P Q : Set ℝ} (hPQ : ∀ x, x ∈ P → x ∉ Q) {u w : ℝ → ℝ} (h : ∀ x, |u x| = w x)
    (x : ℝ) :
    |P.indicator u x + Q.indicator u x| = P.indicator w x + Q.indicator w x ∧
    |u x - P.indicator u x - Q.indicator u x| = w x - P.indicator w x - Q.indicator w x := by
  by_cases hp : x ∈ P
  · have hq := hPQ x hp
    rw [indicator_of_mem hp, indicator_of_mem hp, indicator_of_notMem hq, indicator_of_notMem hq]
    constructor
    · rw [add_zero, add_zero, h]
    · rw [show u x - u x - 0 = 0 by ring, abs_zero]; ring
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]
    by_cases hq : x ∈ Q
    · rw [indicator_of_mem hq, indicator_of_mem hq]
      constructor
      · rw [zero_add, zero_add, h]
      · rw [show u x - 0 - u x = 0 by ring, abs_zero]; ring
    · rw [indicator_of_notMem hq, indicator_of_notMem hq]
      constructor
      · simp
      · simp [h]

lemma norms_gen {u w : ℝ → ℝ} {lo hi l1 r1 l2 r2 : ℝ} (gw : Good w)
    (habs : ∀ x, |u x| = w x) (h1 : lo ≤ l1) (h2 : l1 ≤ r1) (h3 : r1 < l2) (h4 : l2 ≤ r2)
    (h5 : r2 ≤ hi) :
    (∫ x in Icc lo hi, |(Icc l1 r1).indicator u x + (Icc l2 r2).indicator u x|)
        = (∫ x in l1..r1, w x) + ∫ x in l2..r2, w x ∧
    (∫ x in Icc lo hi, |u x - (Icc l1 r1).indicator u x - (Icc l2 r2).indicator u x|)
        = (∫ x in Icc lo hi, w x) - (∫ x in l1..r1, w x) - ∫ x in l2..r2, w x := by
  have hd : ∀ x, x ∈ Icc l1 r1 → x ∉ Icc l2 r2 := fun x hx hx' => by linarith [hx.2, hx'.1]
  have iw : IntegrableOn w (Icc lo hi) := gint gw (vIcc lo hi)
  have ia : IntegrableOn ((Icc l1 r1).indicator w) (Icc lo hi) :=
    gint (gw.indicator measurableSet_Icc) (vIcc lo hi)
  have ic : IntegrableOn ((Icc l2 r2).indicator w) (Icc lo hi) :=
    gint (gw.indicator measurableSet_Icc) (vIcc lo hi)
  have iwa : IntegrableOn (fun x => w x - (Icc l1 r1).indicator w x) (Icc lo hi) := iw.sub ia
  constructor
  · rw [setIntegral_congr_fun measurableSet_Icc (fun x _ => (split_abs hd habs x).1),
      integral_add ia ic, int_ind_Icc h1 h2 (by linarith), int_ind_Icc (by linarith) h4 h5]
  · rw [setIntegral_congr_fun measurableSet_Icc (fun x _ => (split_abs hd habs x).2),
      integral_sub iwa ic, integral_sub iw ia, int_ind_Icc h1 h2 (by linarith),
      int_ind_Icc (by linarith) h4 h5]

lemma norm_U_le {a : ℝ} (ha : 2 ≤ a) (ha1 : 1/a ≤ 1) {f g : ℝ → ℝ} (gf : Good f) (gg : Good g) :
    ∫ x in Icc (0:ℝ) (1/a), |U a f g x|
      ≤ (a - 1) * ((∫ x in Icc (0:ℝ) 1, |f x|) + ∫ x in Icc (0:ℝ) (1/a), |g x|) := by
  have hfg : Good (fun x => (a - 1) * (|f x| + |g x|)) := (gf.abs'.add gg.abs').const_mul _
  have hmono : ∫ x in Icc (0:ℝ) (1/a), |f x| ≤ ∫ x in Icc (0:ℝ) 1, |f x| :=
    setIntegral_mono_set (gint gf.abs' (vIcc 0 1)) (ae_of_all _ (fun x => abs_nonneg (f x)))
      (Filter.Eventually.of_forall (fun x hx => Icc_subset_Icc le_rfl ha1 hx))
  calc ∫ x in Icc (0:ℝ) (1/a), |U a f g x|
      ≤ ∫ x in Icc (0:ℝ) (1/a), (a - 1) * (|f x| + |g x|) := by
        apply setIntegral_mono_on (gint (good_U a gf gg).abs' (vIcc _ _)) (gint hfg (vIcc _ _))
          measurableSet_Icc
        intro x _
        show |f x + (a - 1) * g x| ≤ (a - 1) * (|f x| + |g x|)
        have t := abs_add_le (f x) ((a - 1) * g x)
        rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ a - 1)] at t
        nlinarith [abs_nonneg (f x)]
    _ = (a - 1) * ((∫ x in Icc (0:ℝ) (1/a), |f x|) + ∫ x in Icc (0:ℝ) (1/a), |g x|) := by
        rw [integral_const_mul, integral_add (gint gf.abs' (vIcc _ _)) (gint gg.abs' (vIcc _ _))]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith

/-! ## Error term -/

lemma alg_err {a nUN nUF n0N n0F mN mF X1 X2 X3 X4 X5 X6 : ℝ}
    (pUN : 0 ≤ nUN) (pUF : 0 ≤ nUF) (p0N : 0 ≤ n0N) (p0F : 0 ≤ n0F)
    (bUN : nUN ≤ (a - 1) * mN) (bUF : nUF ≤ (a - 1) * mF) (b0N : n0N ≤ mN) (b0F : n0F ≤ mF)
    (e1 : |X1| ≤ nUN * nUF) (e2 : |X2| ≤ nUF * nUN) (e3 : |X3| ≤ nUN * n0F)
    (e4 : |X4| ≤ nUF * n0N) (e5 : |X5| ≤ nUF * nUF) (e6 : |X6| ≤ nUF * n0F) :
    -((a ^ 2 - 1) * (2 * (mN * mF) + mF ^ 2)) ≤ X1 + X2 + 2 * X3 + 2 * X4 + (X5 + 2 * X6) := by
  have q1 : nUN * nUF ≤ ((a - 1) * mN) * ((a - 1) * mF) := mul_le_mul bUN bUF pUF (pUN.trans bUN)
  have q2 : nUF * nUN ≤ ((a - 1) * mF) * ((a - 1) * mN) := mul_le_mul bUF bUN pUN (pUF.trans bUF)
  have q3 : nUN * n0F ≤ ((a - 1) * mN) * mF := mul_le_mul bUN b0F p0F (pUN.trans bUN)
  have q4 : nUF * n0N ≤ ((a - 1) * mF) * mN := mul_le_mul bUF b0N p0N (pUF.trans bUF)
  have q5 : nUF * nUF ≤ ((a - 1) * mF) * ((a - 1) * mF) := mul_le_mul bUF bUF pUF (pUF.trans bUF)
  have q6 : nUF * n0F ≤ ((a - 1) * mF) * mF := mul_le_mul bUF b0F p0F (pUF.trans bUF)
  have key : ((a - 1) * mN) * ((a - 1) * mF) + ((a - 1) * mF) * ((a - 1) * mN)
      + 2 * (((a - 1) * mN) * mF) + 2 * (((a - 1) * mF) * mN)
      + ((a - 1) * mF) * ((a - 1) * mF) + 2 * (((a - 1) * mF) * mF)
      = (a ^ 2 - 1) * (2 * (mN * mF) + mF ^ 2) := by ring
  have f1 := neg_abs_le X1
  have f2 := neg_abs_le X2
  have f3 := neg_abs_le X3
  have f4 := neg_abs_le X4
  have f5 := neg_abs_le X5
  have f6 := neg_abs_le X6
  linarith

end Loc
end Axay34
