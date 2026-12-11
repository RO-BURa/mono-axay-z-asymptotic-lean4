/-
  Axay34.CellLin4 — for a = 4: the 94 cell means used by the far-region certificate
  (rows 0..59−1: g0 on the cells of [0,1]; rows 59..94−1: g1 on the cells of [0,1/4]),
  their bound, and the linear identity  w·x = ∫ g*·g = (1 + 1/4) − dist(g, g*).
  Ported from the a = 2 formalization (Glue); written with AI Assistant.
-/
import Axay34.CellPair4
import Axay34.Data4

open MeasureTheory Set Finset Axay34.Cell

noncomputable section

namespace Axay34.A4.Cl

/-! ## Cell means -/

/-- mean of g over cell c -/
def cm (g : ℝ → ℝ) (c : ℕ) : ℝ := (∫ t in Icc (PR c) (PR (c+1)), g t) / (PR (c+1) - PR c)
/-- the cell means (index k < 59: g0 on cell k; index 59 + c: g1 on cell c) -/
def xN (g0 g1 : ℝ → ℝ) (k : ℕ) : ℝ := if k < 59 then cm g0 k else cm g1 (k - 59)

lemma cm_bound {g : ℝ → ℝ} (hb : ∀ x, |g x| ≤ 1) {c : ℕ} (hc : c < 59) : |cm g c| ≤ 1 := by
  have hlt := PR_lt hc
  have hlen : 0 < PR (c+1) - PR c := by linarith
  unfold cm
  rw [abs_div, abs_of_pos hlen, div_le_one hlen]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (PR c) (PR (c+1))) (f := g)
    (C := 1) (by simp) (fun x _ => by rw [Real.norm_eq_abs]; exact hb x)
  rw [Real.norm_eq_abs, Real.volume_real_Icc_of_le hlt.le, one_mul] at this
  exact this

lemma xN_bound {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) {k : ℕ} (hk : k < 118) : |xN g0 g1 k| ≤ 1 := by
  unfold xN
  split_ifs with h
  · exact cm_bound hg.b0 h
  · exact cm_bound hg.b1 (by omega)

/-! ## The step profile g* on the grid -/

def s0 (c : ℕ) : ℚ := if 16/569 ≤ Pq c ∧ Pq (c+1) ≤ 142/569 then 1 else -1
def s1 (c : ℕ) : ℚ := if 18/569 ≤ Pq c then 1 else -1
def wn (k : ℕ) : ℚ := ((F4.D.wz.getD k 0 : ℤ) : ℚ) / F4.D.Dw

theorem gstr0 : ∀ c < 59, (16/569 ≤ Pq c ∧ Pq (c+1) ≤ 142/569) ∨ (Pq (c+1) ≤ 16/569 ∨ 142/569 ≤ Pq c) := by
  decide +kernel
theorem gstr1 : ∀ c < 35, 18/569 ≤ Pq c ∨ Pq (c+1) ≤ 18/569 := by decide +kernel
theorem gw0 : ∀ c < 59, wn c = (Pq (c+1) - Pq c) * s0 c := by decide +kernel
theorem gw1 : ∀ c < 35, wn (59 + c) = (Pq (c+1) - Pq c) * s1 c := by decide +kernel

lemma gs0_on_cell {c : ℕ} (hc : c < 59) {x : ℝ} (hx : x ∈ Ioo (PR c) (PR (c+1))) :
    gs0 x = (s0 c : ℝ) := by
  have hm := gmono c hc
  unfold gs0 gst0 I
  rcases gstr0 c hc with ⟨h1, h2⟩ | h
  · have e : s0 c = 1 := by unfold s0; rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨h1, h2⟩ hn)]
    rw [e, Rat.cast_one]
    have a1 : ((16/569 : ℚ) : ℝ) ≤ PR c := PR_ge h1
    have a2 : PR (c+1) ≤ ((142/569 : ℚ) : ℝ) := PR_le h2
    push_cast at a1 a2
    rw [indicator_of_mem (show x ∈ Icc (16/569 : ℝ) (142/569) from ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
    norm_num
  · have e : s0 c = -1 := by
      unfold s0; rw [ite_eq_right_iff.mpr]; rintro ⟨h1, h2⟩
      rcases h with h | h
      · have : Pq c < 16/569 := lt_of_lt_of_le hm h; linarith
      · have : 142/569 < Pq (c+1) := lt_of_le_of_lt h hm; linarith
    rw [e]; push_cast
    have hn : x ∉ Icc (16/569 : ℝ) (142/569) := by
      intro hm'
      rcases h with h | h
      · have a : PR (c+1) ≤ ((16/569 : ℚ) : ℝ) := PR_le h
        push_cast at a; linarith [hx.2, hm'.1]
      · have a : ((142/569 : ℚ) : ℝ) ≤ PR c := PR_ge h
        push_cast at a; linarith [hx.1, hm'.2]
    rw [indicator_of_notMem hn]; norm_num

lemma gs1_on_cell {c : ℕ} (hc : c < 35) {x : ℝ} (hx : x ∈ Ioo (PR c) (PR (c+1))) :
    gs1 x = (s1 c : ℝ) := by
  have hm := gmono c (by omega)
  have hr := PR_range (k := c + 1) (by omega)
  unfold gs1 gst1 I
  rcases gstr1 c hc with h | h
  · have e : s1 c = 1 := by unfold s1; rw [if_pos h]
    rw [e, Rat.cast_one]
    have a : ((18/569 : ℚ) : ℝ) ≤ PR c := PR_ge h
    push_cast at a
    rw [indicator_of_mem (show x ∈ Icc (18/569 : ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2, hr.2]⟩)]
    norm_num
  · have e : s1 c = -1 := by
      unfold s1; rw [if_neg]; intro h1
      have : Pq c < 18/569 := lt_of_lt_of_le hm h; linarith
    rw [e]; push_cast
    have a : PR (c+1) ≤ ((18/569 : ℚ) : ℝ) := PR_le h
    push_cast at a
    have hn : x ∉ Icc (18/569 : ℝ) 1 := fun hm' => by linarith [hx.2, hm'.1]
    rw [indicator_of_notMem hn]; norm_num

/-! ## The certificate's linear form is the overlap with g* -/

lemma gs0_pm' (x : ℝ) : gs0 x = 1 ∨ gs0 x = -1 := gst0_pm _ _ x
lemma gs1_pm' (x : ℝ) : gs1 x = 1 ∨ gs1 x = -1 := gst1_pm _ x

lemma prod_bd {s g : ℝ} (hs : s = 1 ∨ s = -1) (hg : |g| ≤ 1) : |s * g| ≤ 1 := by
  rcases hs with h | h <;> simp [h, hg]

/-- |g − s| = 1 − s·g for s = ±1 and |g| ≤ 1 -/
lemma abs_sub_pm {s g : ℝ} (hs : s = 1 ∨ s = -1) (hg : |g| ≤ 1) : s * g = 1 - |g - s| := by
  obtain ⟨g1, g2⟩ := abs_le.mp hg
  rcases hs with h | h <;> subst h
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [show g - -1 = g + 1 by ring, abs_of_nonneg (by linarith)]; ring

lemma cellL0 {g0 : ℝ → ℝ} (hm : Measurable g0) (hb : ∀ x, |g0 x| ≤ 1) {c : ℕ}
    (hc : c < 59) : (wn c : ℝ) * cm g0 c = ∫ x in PR c..PR (c+1), gs0 x * g0 x := by
  have hlt := PR_lt hc
  have hlen : PR (c+1) - PR c ≠ 0 := (sub_pos.mpr hlt).ne'
  have hw : (wn c : ℝ) = (PR (c+1) - PR c) * (s0 c : ℝ) := by
    unfold PR; rw [gw0 c hc]; push_cast; ring
  rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo]
  have e : ∫ x in Ioo (PR c) (PR (c+1)), gs0 x * g0 x
      = ∫ x in Ioo (PR c) (PR (c+1)), (s0 c : ℝ) * g0 x :=
    setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [gs0_on_cell hc hx])
  rw [e, ← integral_Icc_eq_integral_Ioo, integral_const_mul, hw]
  unfold cm
  field_simp

lemma cellL1 {g1 : ℝ → ℝ} (hm : Measurable g1) (hb : ∀ x, |g1 x| ≤ 1) {c : ℕ}
    (hc : c < 35) : (wn (59 + c) : ℝ) * cm g1 c = ∫ x in PR c..PR (c+1), gs1 x * g1 x := by
  have hlt := PR_lt (k := c) (by omega)
  have hlen : PR (c+1) - PR c ≠ 0 := (sub_pos.mpr hlt).ne'
  have hw : (wn (59 + c) : ℝ) = (PR (c+1) - PR c) * (s1 c : ℝ) := by
    unfold PR; rw [gw1 c hc]; push_cast; ring
  rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo]
  have e : ∫ x in Ioo (PR c) (PR (c+1)), gs1 x * g1 x
      = ∫ x in Ioo (PR c) (PR (c+1)), (s1 c : ℝ) * g1 x :=
    setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [gs1_on_cell hc hx])
  rw [e, ← integral_Icc_eq_integral_Ioo, integral_const_mul, hw]
  unfold cm
  field_simp

lemma good_gs0 : Good gs0 := good_gst0 _ _
lemma good_gs1 : Good gs1 := good_gst1 _

lemma sumL0 {g0 : ℝ → ℝ} (hm : Measurable g0) (hb : ∀ x, |g0 x| ≤ 1) :
    ∑ c ∈ range 59, (wn c : ℝ) * cm g0 c = ∫ x in Icc (0:ℝ) 1, gs0 x * g0 x := by
  have e : ∑ c ∈ range 59, (wn c : ℝ) * cm g0 c
      = ∑ c ∈ range 59, ∫ x in PR c..PR (c+1), gs0 x * g0 x :=
    Finset.sum_congr rfl (fun c hc => cellL0 hm hb (mem_range.mp hc))
  rw [e, intervalIntegral.sum_integral_adjacent_intervals (a := PR) (fun k hk => ?_)]
  · rw [PR0, PRM, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  · have hlt := PR_lt hk
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
    exact intOn_of_bdd (good_gs0.meas.mul hm) (fun x _ => prod_bd (gs0_pm' x) (hb x))

lemma sumL1 {g1 : ℝ → ℝ} (hm : Measurable g1) (hb : ∀ x, |g1 x| ≤ 1) :
    ∑ c ∈ range 35, (wn (59 + c) : ℝ) * cm g1 c = ∫ x in Icc (0:ℝ) (1/4), gs1 x * g1 x := by
  have e : ∑ c ∈ range 35, (wn (59 + c) : ℝ) * cm g1 c
      = ∑ c ∈ range 35, ∫ x in PR c..PR (c+1), gs1 x * g1 x :=
    Finset.sum_congr rfl (fun c hc => cellL1 hm hb (mem_range.mp hc))
  rw [e, intervalIntegral.sum_integral_adjacent_intervals (a := PR) (fun k hk => ?_)]
  · rw [PR0, PRIA, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  · have hlt := PR_lt (k := k) (by omega)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
    exact intOn_of_bdd (good_gs1.meas.mul hm) (fun x _ => prod_bd (gs1_pm' x) (hb x))

lemma overlap {g s : ℝ → ℝ} (hg : Good g) (hs : Good s) (hpm : ∀ x, s x = 1 ∨ s x = -1)
    (hb : ∀ x, |g x| ≤ 1) (L : ℝ) (hL : 0 ≤ L) :
    ∫ x in Icc (0:ℝ) L, s x * g x = L - ∫ x in Icc (0:ℝ) L, |g x - s x| := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun x _ => abs_sub_pm (hpm x) (hb x))]
  have i1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (0:ℝ) L) := goodIntOn (good_const 1) (vol_Icc_ne_top 0 L)
  have i2 : IntegrableOn (fun x => |g x - s x|) (Icc (0:ℝ) L) :=
    goodIntOn ((hg.sub hs).abs') (vol_Icc_ne_top 0 L)
  rw [integral_sub i1 i2, setIntegral_const, Real.volume_real_Icc_of_le hL]
  simp

end Axay34.A4.Cl

namespace Axay34.A4

open Cl

/-- the 94 cell means of (g0, g1) used by the far-region certificate -/
def xact (g0 g1 : ℝ → ℝ) : Fin 94 → ℝ := fun i => xN g0 g1 i.val

theorem xact_bound {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) : ∀ i, |xact g0 g1 i| ≤ 1 :=
  fun i => xN_bound hg (by omega)

/-- the certificate's linear form at the cell means is the overlap with g* -/
theorem lin {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) :
    ∑ i, (F4.D.wv i : ℝ) * xact g0 g1 i = 5/4 - Axay34.A4.dist g0 g1 := by
  have e1 : ∑ i, (F4.D.wv i : ℝ) * xact g0 g1 i = ∑ k ∈ range 94, (wn k : ℝ) * xN g0 g1 k :=
    Fin.sum_univ_eq_sum_range (fun k => (wn k : ℝ) * xN g0 g1 k) 94
  have e2 : ∑ k ∈ range 94, (wn k : ℝ) * xN g0 g1 k
      = ∑ k ∈ range 59, (wn k : ℝ) * xN g0 g1 k
        + ∑ k ∈ range 35, (wn (59 + k) : ℝ) * xN g0 g1 (59 + k) :=
    Finset.sum_range_add (fun k => (wn k : ℝ) * xN g0 g1 k) 59 35
  have e3 : ∑ k ∈ range 59, (wn k : ℝ) * xN g0 g1 k = ∑ k ∈ range 59, (wn k : ℝ) * cm g0 k :=
    Finset.sum_congr rfl (fun k hk => by unfold xN; rw [if_pos (mem_range.mp hk)])
  have e4 : ∑ k ∈ range 35, (wn (59 + k) : ℝ) * xN g0 g1 (59 + k)
      = ∑ k ∈ range 35, (wn (59 + k) : ℝ) * cm g1 k :=
    Finset.sum_congr rfl (fun k _ => by
      unfold xN; rw [if_neg (by omega), Nat.add_sub_cancel_left])
  rw [e1, e2, e3, e4, sumL0 hg.m0 hg.b0, sumL1 hg.m1 hg.b1,
    overlap hg.good0 good_gs0 gs0_pm' hg.b0 1 zero_le_one,
    overlap hg.good1 good_gs1 gs1_pm' hg.b1 (1/4) (by norm_num)]
  unfold Axay34.A4.dist distA gs0 gs1
  ring

end Axay34.A4
