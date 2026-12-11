/-
  Asym.Gap.Case3a — first-order conditions almost everywhere and the structure used in case 3
  (proof_a5_127_v2.md §3, §7).
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Inner
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym

namespace Rel

variable {a : ℝ}

/-- first-order conditions almost everywhere -/
def FOCae (a : ℝ) (g : Rel) : Prop :=
  (∀ᵐ x, 0 ≤ x → x ≤ 1 / a → k a g x ≠ 0 → g.g1 x = -Real.sign (k a g x)) ∧
  (∀ᵐ x, 0 ≤ x → x ≤ 1 → d0 a g x ≠ 0 → g.g0 x = -Real.sign (d0 a g x))

/-- every minimiser satisfies the first-order conditions almost everywhere -/
def MinFOCae (a : ℝ) : Prop := ∀ g : Rel, IsMin a g → FOCae a g

lemma ae_scale {p : ℝ → Prop} {c : ℝ} (hc : c ≠ 0) (h : ∀ᵐ x, p x) : ∀ᵐ t, p (c * t) := by
  have := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).ae h
  simpa [smul_eq_mul] using this

/-- the tail: `g0(at) = −1` a.e. on `(y, ε]` -/
lemma tail_of_FOC (ha : 1 ≤ a) {g : Rel} (hf : FOCae a g) {y : ℝ} (hy : IsLastZero a g y)
    (hy1 : (1 / a) ^ 2 ≤ y) : ∀ᵐ t, y < t → t ≤ 1 / a → g.g0 (a * t) = -1 := by
  have ha0 : 0 < a := by linarith
  filter_upwards [ae_scale (ne_of_gt ha0) hf.2] with t ht hyt htε
  have e1 : a * (1 / a) ^ 2 = 1 / a := by field_simp
  have hx1 : 1 / a < a * t := by nlinarith
  have hd : d0 a g (a * t) = P a g t := by
    unfold d0; rw [if_neg (not_le.2 hx1)]
    simp only [zero_add]; congr 1; field_simp
  have hP : 0 < P a g t := hy.2.2.2 t hyt htε
  have hat : a * t ≤ 1 := by
    calc a * t ≤ a * (1 / a) := by gcongr
      _ = 1 := by field_simp
  have := ht (by nlinarith [hy.1]) hat (by rw [hd]; exact hP.ne')
  rw [this, hd, Real.sign_of_pos hP]

/-! ## the modified minimiser `g1 := 1` on `(y, ε]` -/

lemma setG1_G_ge (ha : 1 ≤ a) (g : Rel) (Y E s : ℝ) : G a g s ≤ G a (g.setG1 Y E) s := by
  have hl : 0 ≤ 1 - 1 / a := by
    have : 1 / a ≤ 1 := by rw [div_le_one (by linarith)]; exact ha
    linarith
  unfold G setG1
  simp only
  split_ifs
  · have := (abs_le.mp (g.b1 s)).2
    nlinarith
  · exact le_rfl

lemma setG1_G_eq (g : Rel) {Y E s : ℝ} (hs : s ≤ Y) : G a (g.setG1 Y E) s = G a g s := by
  unfold G setG1
  simp only
  rw [if_neg (fun h => absurd h.1 (not_lt.2 hs))]

lemma setG1_P_eq (g : Rel) {Y E t : ℝ} (hY : 0 ≤ Y) (ht : t ≤ Y) :
    P a (g.setG1 Y E) t = P a g t := by
  unfold P
  refine integral_congr (fun s hs => ?_)
  have : s ≤ Y := by
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h] at hs; linarith [hs.2]
    · rw [uIcc_of_ge h] at hs; linarith [hs.2]
  exact setG1_G_eq g this

lemma setG1_P_ge (ha : 1 ≤ a) (g : Rel) (Y E : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P a g t ≤ P a (g.setG1 Y E) t := by
  unfold P
  exact integral_mono_on ht (ii_G g ha 0 t) (ii_G _ ha 0 t)
    (fun s _ => setG1_G_ge ha g Y E s)

lemma setG1_lastZero (ha : 1 ≤ a) (g : Rel) {y : ℝ} (hy : IsLastZero a g y) :
    IsLastZero a (g.setG1 y (1 / a)) y := by
  refine ⟨hy.1, hy.2.1, ?_, fun t h1 h2 => ?_⟩
  · rw [setG1_P_eq g hy.1 le_rfl]; exact hy.2.2.1
  · exact lt_of_lt_of_le (hy.2.2.2 t h1 h2) (setG1_P_ge ha g _ _ (by linarith [hy.1]))

lemma setG1_g1 (g : Rel) {Y E s : ℝ} (h1 : Y < s) (h2 : s ≤ E) : (g.setG1 Y E).g1 s = 1 := by
  simp [setG1, h1, h2]


lemma ii_g0 (g : Rel) (u v : ℝ) : IntervalIntegrable g.g0 volume u v := ii_of_bound g.m0 g.b0 u v

lemma int_g0_ge (g : Rel) {u v : ℝ} (huv : u ≤ v) : -(v - u) ≤ ∫ x in u..v, g.g0 x := by
  have := integral_mono_on huv (intervalIntegrable_const (c := (-1:ℝ))) (ii_g0 g u v)
    (fun x _ => (abs_le.mp (g.b0 x)).1)
  simpa using this

/-- the tail in the original variable: `g0 = −1` a.e. on `(ay, 1]` -/
lemma tail_x (ha : 1 ≤ a) {g : Rel} (hf : FOCae a g) {y : ℝ} (hy : IsLastZero a g y)
    (hy1 : (1 / a) ^ 2 ≤ y) : ∀ᵐ u, a * y < u → u ≤ 1 → g.g0 u = -1 := by
  have ha0 : 0 < a := by linarith
  filter_upwards [hf.2] with u hu h1 h2
  have e1 : a * (1 / a) ^ 2 = 1 / a := by field_simp
  have hx1 : 1 / a < u := by nlinarith
  have hd : d0 a g u = P a g (u / a) := by
    unfold d0; rw [if_neg (not_le.2 hx1), zero_add]
  have hyt : y < u / a := by rw [lt_div_iff₀ ha0]; linarith
  have htε : u / a ≤ 1 / a := div_le_div_of_nonneg_right h2 ha0.le
  have hP := hy.2.2.2 _ hyt htε
  have h0 : (0:ℝ) ≤ u := by have : (0:ℝ) < 1 / a := by positivity
                            linarith
  have := hu h0 h2 (by rw [hd]; exact hP.ne')
  rw [this, hd, Real.sign_of_pos hP]

lemma int_tail_g0 {g : Rel} {y : ℝ} (htail : ∀ᵐ u, a * y < u → u ≤ 1 → g.g0 u = -1)
    {v : ℝ} (hv : a * y ≤ v) (hv1 : v ≤ 1) : ∫ u in v..1, g.g0 u = -(1 - v) := by
  rw [show -(1 - v) = ∫ u in v..1, (-1:ℝ) by simp]
  refine integral_congr_ae ?_
  filter_upwards [htail] with u hu hu2
  rw [uIoc_of_le hv1] at hu2
  exact hu (by linarith [hu2.1]) hu2.2

lemma k_tail (ha : 1 ≤ a) {g : Rel} {y : ℝ} (htail : ∀ᵐ u, a * y < u → u ≤ 1 → g.g0 u = -1)
    {x : ℝ} (hx : y ≤ x) (hx1 : x ≤ 1 / a) : k a g x = P a g (1 / a - x) - (1 / a - x) := by
  have ha0 : 0 < a := by linarith
  have h1 : a * y ≤ a * x := mul_le_mul_of_nonneg_left hx ha0.le
  have h2 : a * x ≤ 1 := by
    calc a * x ≤ a * (1 / a) := by gcongr
      _ = 1 := by field_simp
  unfold k; rw [int_tail_g0 htail h1 h2]; field_simp; ring

/-- `Δ(z) = z − P(z) ≥ 2 min(z, c) − M` when `P(c) < 0` and `μ(c) ≤ M < c` -/
lemma delta_lb (ha : 1 ≤ a) (g : Rel) {M c : ℝ} (hmu : mu a g c ≤ M) (hPc : P a g c < 0)
    (hMc : M < c) {z : ℝ} (hz : 0 ≤ z) : 2 * min z c - M ≤ z - P a g z := by
  have cP := continuous_P g ha
  have hnz : ∀ s, M < s → s ≤ c → P a g s ≠ 0 := by
    intro s h1 h2 h0
    have e := absP_mu g ha s
    rw [h0, abs_zero] at e
    have := mu_mono g ha h2
    linarith
  have hPcabs : |P a g c| = c - mu a g c := absP_mu g ha c
  rw [abs_of_neg hPc] at hPcabs
  rcases le_or_gt c z with hzc | hzc
  · rw [min_eq_right hzc]
    have := P_lip g ha c z
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ z - c)] at this
    linarith [le_abs_self (P a g z - P a g c)]
  · rw [min_eq_left hzc.le]
    rcases le_or_gt z M with hzM | hzM
    · rcases le_or_gt (P a g z) 0 with hPz | hPz
      · linarith
      · obtain ⟨w, hw, hw0⟩ : ∃ w ∈ Icc z c, P a g w = 0 :=
          intermediate_value_Icc' hzc.le cP.continuousOn ⟨hPc.le, hPz.le⟩
        have hwM : w ≤ M := by
          by_contra h; push_neg at h; exact hnz w h hw.2 hw0
        have := P_lip g ha z w
        rw [abs_of_nonneg (by linarith [hw.1] : (0:ℝ) ≤ w - z), hw0] at this
        linarith [neg_abs_le (0 - P a g z)]
    · have hPz : P a g z < 0 := by
        by_contra h; push_neg at h
        obtain ⟨w, hw, hw0⟩ : ∃ w ∈ Icc z c, P a g w = 0 :=
          intermediate_value_Icc' hzc.le cP.continuousOn ⟨hPc.le, h⟩
        exact hnz w (by linarith [hw.1]) hw.2 hw0
      have e := absP_mu g ha z
      rw [abs_of_neg hPz] at e
      have := mu_mono g ha hzc.le
      linarith


/-- **the `|E|` bound** in case 3 when `P < 0` on `(M, c]` -/
theorem E_bound (ha : 5 ≤ a) {g : Rel} (hf : FOCae a g) {y : ℝ} (hy : IsLastZero a g y)
    (hy1 : (1 / a) ^ 2 ≤ y) (htail : ∀ᵐ u, a * y < u → u ≤ 1 → g.g0 u = -1)
    {M c : ℝ} (hM0 : 0 ≤ M) (hmu : mu a g c ≤ M) (hPc : P a g c < 0) (hMc : M < c)
    (hval : y - (1 / a) ^ 2 + (2 * y - (1 / a) ^ 2) / (2 - 1 / a) / a < 2 * c - M) :
    ∫ x in y..(1 / a), (1 - g.g0 x) / 2 ≤ (y - (1 / a) ^ 2 + M) / (2 - 1 / a) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hk0 := fun x (h1 : y ≤ x) (h2 : x ≤ 1 / a) => k_tail ha1 htail h1 h2
  have hyε : y ≤ 1 / a := hy.2.1
  set e := 1 / a with he
  have he0 : 0 < e := by positivity
  have he5 : e ≤ 1 / 5 := by rw [he, div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have hae : a * e = 1 := by rw [he]; field_simp
  have h2e : 0 < 2 - e := by linarith
  set L := (y - e ^ 2 + M) / (2 - e) with hL
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy1
  have key : ∀ᵐ x, x ∈ Ioc y e → g.g0 x < 1 → e - x ≤ L := by
    filter_upwards [hf.2] with x hx hxI hg
    have hx0 : 0 ≤ x := by linarith [hxI.1]
    have hx1 : x ≤ 1 := by linarith [hxI.2]
    have hd : 0 ≤ d0 a g x := by
      by_contra hneg; push_neg at hneg
      have := hx hx0 hx1 hneg.ne
      rw [Real.sign_of_neg hneg, neg_neg] at this
      linarith
    unfold d0 at hd
    rw [if_pos hxI.2, hk0 x hxI.1.le hxI.2] at hd
    have hxa : x / a = x * e := by rw [he]; ring
    have hle : x / a ≤ y := by rw [hxa]; nlinarith [hxI.2]
    have hPxa : P a g (x / a) ≤ y - x / a := by
      have := P_lip g ha1 y (x / a)
      rw [hy.2.2.1, sub_zero, abs_of_nonpos (by linarith : x / a - y ≤ 0)] at this
      linarith [le_abs_self (P a g (x / a))]
    set z := e - x with hz
    have hz0 : 0 ≤ z := by linarith [hxI.2]
    have hdl := delta_lb ha1 g hmu hPc hMc hz0
    rcases le_or_gt y z with hzy | hzy
    · have := P_lip g ha1 y z
      rw [hy.2.2.1, sub_zero, abs_of_nonneg (by linarith : (0:ℝ) ≤ z - y)] at this
      have := le_abs_self (P a g z)
      have hxpos : 0 < x / a := by rw [hxa]; nlinarith [hxI.1]
      linarith
    · have hcr : 2 * z - y ≤ z - P a g z := by
        have := P_lip g ha1 z y
        rw [hy.2.2.1, abs_of_nonneg (by linarith : (0:ℝ) ≤ y - z)] at this
        linarith [neg_abs_le (0 - P a g z)]
      have hxz : x / a = e ^ 2 - z * e := by rw [hxa, hz]; ring
      rw [hL, le_div_iff₀ h2e]
      rcases le_or_gt z c with hzc | hzc
      · rw [min_eq_left hzc] at hdl; nlinarith
      · rw [min_eq_right hzc.le] at hdl
        exfalso
        have hz2 : z * (2 - e) ≤ 2 * y - e ^ 2 := by nlinarith
        have e3 : z * e * ((2 - e) * a) = z * (2 - e) := by linear_combination z * (2 - e) * hae
        have : z * e ≤ (2 * y - e ^ 2) / (2 - e) / a := by
          rw [div_div, le_div_iff₀ (by positivity)]; linarith
        linarith
  have hL0 : 0 ≤ L := div_nonneg (by nlinarith) h2e.le
  set m := max y (e - L) with hm
  have hym : y ≤ m := le_max_left _ _
  have hme : m ≤ e := max_le hyε (by linarith)
  have hfi : ∀ u v, IntervalIntegrable (fun x => (1 - g.g0 x) / 2) volume u v := fun u v =>
    ((intervalIntegrable_const.sub (ii_g0 g u v)).div_const 2)
  rw [← integral_add_adjacent_intervals (hfi y m) (hfi m e)]
  have h1 : ∫ x in y..m, (1 - g.g0 x) / 2 = 0 := by
    rw [show (0:ℝ) = ∫ x in y..m, (0:ℝ) by simp]
    refine integral_congr_ae ?_
    filter_upwards [key, measure_eq_zero_iff_ae_notMem.mp (measure_singleton (e - L))]
      with x hk hne hx
    rw [uIoc_of_le hym] at hx
    have hxm := hx.2
    rw [hm, le_max_iff] at hxm
    have hxle : x < e - L := by
      have : x ≤ e - L := hxm.resolve_left (not_le.2 hx.1)
      exact lt_of_le_of_ne this (by simpa using hne)
    by_contra hne0
    have hg : g.g0 x < 1 := by
      rcases lt_or_eq_of_le (abs_le.mp (g.b0 x)).2 with h | h
      · exact h
      · exact absurd (by rw [h]; ring) hne0
    have := hk ⟨hx.1, by linarith [hx.2]⟩ hg
    linarith
  have h2 : ∫ x in m..e, (1 - g.g0 x) / 2 ≤ L := by
    have := integral_mono_on hme (hfi m e) (intervalIntegrable_const (c := (1:ℝ)))
      (fun x _ => by linarith [(abs_le.mp (g.b0 x)).1])
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    linarith [le_max_right y (e - L), hm]
  linarith


/-- **§7**: under the margin condition the innermost `G` is `−1` a.e. on `[0, y/a]` -/
theorem inner_G (ha : 5 ≤ a) {g : Rel} (hf : FOCae a g) {y : ℝ} (hy : IsLastZero a g y)
    (hy1 : (1 / a) ^ 2 ≤ y) (hyε : y * (1 + 1 / a) ≤ 1 / a)
    (htail : ∀ᵐ u, a * y < u → u ≤ 1 → g.g0 u = -1)
    (hg1 : ∀ s, y < s → s ≤ 1 / a → g.g1 s = 1)
    (hκ : 0 < 2 * (1 / a) ^ 2 - y * (1 + 2 * (1 / a))
      - 4 * (1 / a) * (∫ x in y..(1 / a), (1 - g.g0 x) / 2) - y * (1 / a) ^ 2) :
    ∀ᵐ s, 0 ≤ s → s ≤ y / a → G a g s = -1 := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hyε' : y ≤ 1 / a := hy.2.1
  have hy0 : 0 ≤ y := hy.1
  set E := ∫ x in y..(1 / a), (1 - g.g0 x) / 2 with hE
  set e := 1 / a with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by rw [he, div_le_one ha0]; exact ha1
  have hae : a * e = 1 := by rw [he]; field_simp
  have hEg : ∫ x in y..e, g.g0 x = (e - y) - 2 * E := by
    have : E = ((e - y) - ∫ x in y..e, g.g0 x) / 2 := by
      rw [hE, intervalIntegral.integral_div,
        intervalIntegral.integral_sub intervalIntegrable_const (ii_g0 g y e)]
      simp
    linarith
  have hGint : ∫ s in y..e, G a g s = e * ((e - y) - 2 * E) + (1 - e) * (e - y) := by
    have : ∫ s in y..e, G a g s = ∫ s in y..e, (g.g0 s * e + (1 - e)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
      rw [uIoc_of_le hyε'] at hs
      unfold G; rw [hg1 s hs.1 hs.2, he]; ring
    rw [this, intervalIntegral.integral_add ((ii_g0 g y e).mul_const e) intervalIntegrable_const,
      intervalIntegral.integral_mul_const, hEg]
    simp; ring
  filter_upwards [hf.1, hf.2] with x h1 h2 hx0 hxy
  have hxye : x ≤ y * e := by rw [he]; rw [div_eq_mul_one_div] at hxy; exact hxy
  have hxe : x ≤ e := by nlinarith
  have hax : a * x ≤ y := by
    have := mul_le_mul_of_nonneg_left hxye ha0.le
    nlinarith
  have hey : e ≤ a * y := by
    have := mul_le_mul_of_nonneg_left hy1 ha0.le
    nlinarith
  have hay : a * y ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hyε' ha0.le
    nlinarith
  have hyx : y ≤ e - x := by nlinarith
  -- `P(ε − x)`
  have hPe : P a g (e - x) ≥ e * ((e - y) - 2 * E) + (1 - e) * (e - y) - x := by
    have h := P_sub g ha1 y (e - x)
    rw [hy.2.2.1, sub_zero] at h
    have hsplit := integral_add_adjacent_intervals (ii_G g ha1 y (e - x)) (ii_G g ha1 (e - x) e)
    have hup : ∫ s in (e - x)..e, G a g s ≤ x := by
      have := integral_mono_on (by linarith) (ii_G g ha1 (e - x) e)
        (intervalIntegrable_const (c := (1:ℝ))) (fun s _ => (abs_le.mp (G_abs g ha1 s)).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
      linarith
    linarith
  -- `∫_{ax}^1 g0`
  have hint : ∫ u in (a * x)..1, g.g0 u
      ≥ -(y - a * x) + ((e - y) - 2 * E) - (a * y - e) - (1 - a * y) := by
    have i := ii_g0 g
    rw [← integral_add_adjacent_intervals (i (a * x) y) (i y 1),
      ← integral_add_adjacent_intervals (i y e) (i e 1),
      ← integral_add_adjacent_intervals (i e (a * y)) (i (a * y) 1),
      int_tail_g0 htail le_rfl hay, hEg]
    have := int_g0_ge g hax
    have := int_g0_ge g hey
    linarith
  have hk : k a g x ≥ 2 * e ^ 2 - y * (1 + 2 * e) - 4 * e * E := by
    have hk' : k a g x = P a g (e - x) + e * ∫ u in (a * x)..1, g.g0 u := rfl
    rw [hk']
    have hm := mul_le_mul_of_nonneg_left hint he0.le
    have e3 : e * (a * x) = x := by linear_combination x * hae
    have e4 : e * (a * y) = y := by linear_combination y * hae
    nlinarith
  have hPx : -(y * e ^ 2) ≤ P a g (x / a) := by
    have := absP_le g ha1 (x / a)
    have hxa : x / a = x * e := by rw [he]; ring
    rw [hxa, abs_of_nonneg (mul_nonneg hx0 he0.le)] at this
    rw [hxa]
    have := neg_abs_le (P a g (x * e))
    have : x * e ≤ y * e * e := mul_le_mul_of_nonneg_right hxye he0.le
    nlinarith
  have hkpos : 0 < k a g x := by nlinarith [mul_nonneg hy0 (sq_nonneg e)]
  have hd : 0 < d0 a g x := by
    unfold d0; rw [if_pos (show x ≤ 1 / a from hxe)]; linarith
  have hg1x := h1 hx0 hxe hkpos.ne'
  have hg0x := h2 hx0 (hxe.trans he1) hd.ne'
  rw [Real.sign_of_pos hkpos] at hg1x
  rw [Real.sign_of_pos hd] at hg0x
  unfold G; rw [hg1x, hg0x]; field_simp; ring

lemma P_inner {g : Rel} {Y : ℝ} (hG : ∀ᵐ s, 0 ≤ s → s ≤ Y → G a g s = -1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ Y) : P a g t = -t := by
  unfold P
  rw [show -t = ∫ s in (0:ℝ)..t, (-1:ℝ) by simp]
  refine integral_congr_ae ?_
  filter_upwards [hG] with s hs hsI
  rw [uIoc_of_le ht0] at hsI
  exact hs hsI.1.le (hsI.2.trans ht)

end Rel

end Asym
