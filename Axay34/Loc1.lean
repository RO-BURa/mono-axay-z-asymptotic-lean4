/-
  Axay34.Loc1 — local lemma, generic calculus: the profile integrals of the optimal colouring
  g* (step profiles with parameters p1 ≤ q ≤ p2), and the first variation h0, h1.
  Written with AI Assistant.
-/
import Axay34.Star

open MeasureTheory Set

noncomputable section

namespace Axay34
namespace Loc

/-! ## 1D integrals of step functions -/

lemma gint {f : ℝ → ℝ} (hf : Good f) {s : Set ℝ} (hs : volume s ≠ ⊤) : IntegrableOn f s := by
  obtain ⟨C, _, hC⟩ := hf.bdd
  apply Measure.integrableOn_of_bounded (M := C) hs hf.meas.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC x)

lemma vIcc (a b : ℝ) : volume (Icc a b) ≠ ⊤ := by simp

lemma integral_I (a b p q : ℝ) :
    ∫ x in Icc a b, I p q x = max 0 (min b q - max a p) := by
  unfold I
  rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Set.Icc_inter_Icc, Real.volume_real_Icc, max_comm]

lemma integral_const_Icc (a b c : ℝ) (hab : a ≤ b) : ∫ _ in Icc a b, c = (b - a) * c := by
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]

lemma integral_step (a b c0 c1 c2 p1 q1 p2 q2 : ℝ) (hab : a ≤ b) :
    ∫ x in Icc a b, (c0 + c1 * I p1 q1 x + c2 * I p2 q2 x)
      = (b - a) * c0 + c1 * max 0 (min b q1 - max a p1) + c2 * max 0 (min b q2 - max a p2) := by
  have i0 : IntegrableOn (fun _ : ℝ => c0) (Icc a b) := gint (good_const c0) (vIcc a b)
  have i1 : IntegrableOn (fun x => c1 * I p1 q1 x) (Icc a b) :=
    gint ((good_I p1 q1).const_mul c1) (vIcc a b)
  have i2 : IntegrableOn (fun x => c2 * I p2 q2 x) (Icc a b) :=
    gint ((good_I p2 q2).const_mul c2) (vIcc a b)
  have i01 : IntegrableOn (fun x => c0 + c1 * I p1 q1 x) (Icc a b) := i0.add i1
  rw [integral_add i01 i2, integral_add i0 i1, integral_const_Icc a b c0 hab,
    integral_const_mul, integral_const_mul, integral_I, integral_I]

/-! ## The optimal profile and its integrals -/

/-- G* = g0* + (a−1) g1* -/
def Gs (a p1 p2 q : ℝ) (x : ℝ) : ℝ := gst0 p1 p2 x + (a - 1) * gst1 q x

lemma good_Gs (a p1 p2 q : ℝ) : Good (Gs a p1 p2 q) := (good_gst0 p1 p2).add ((good_gst1 q).const_mul _)

/-- ∫_0^y G*  (y ≥ 0) -/
def PhiE (a p1 p2 q : ℝ) (y : ℝ) : ℝ :=
  -a * y + 2 * max 0 (min y p2 - p1) + 2 * (a - 1) * max 0 (min y 1 - q)

/-- ∫_{a s}^1 g0*  (a s ≤ 1) -/
def phiE (a p1 p2 : ℝ) (s : ℝ) : ℝ := -(1 - a * s) + 2 * max 0 (p2 - max (a * s) p1)

def psiE (a p1 p2 q : ℝ) (t : ℝ) : ℝ := PhiE a p1 p2 q (min (1/a) (t/a))

def hA (a p1 p2 q : ℝ) (x : ℝ) : ℝ := PhiE a p1 p2 q (1/a - x) + phiE a p1 p2 x

/-- first variation, multiples of a (Lean normalization of F) -/
def h0 (a p1 p2 q : ℝ) (x : ℝ) : ℝ :=
  -(4 / a ^ 2) * gst0 p1 p2 x * ((Icc (0:ℝ) (1/a)).indicator (hA a p1 p2 q) x + psiE a p1 p2 q x)

/-- first variation, the other residues -/
def h1 (a p1 p2 q : ℝ) (x : ℝ) : ℝ := -(4 / a ^ 2) * (a - 1) * gst1 q x * hA a p1 p2 q x

section params
variable {a p1 p2 q : ℝ}

lemma integral_Gs (hp1 : 0 ≤ p1) (hq : 0 ≤ q) (y : ℝ) (hy : 0 ≤ y) :
    ∫ x in Icc 0 y, Gs a p1 p2 q x = PhiE a p1 p2 q y := by
  have e : ∀ x, Gs a p1 p2 q x = -a + 2 * I p1 p2 x + (2 * (a - 1)) * I q 1 x := by
    intro x; unfold Gs gst0 gst1; ring
  simp_rw [e]
  rw [integral_step 0 y (-a) 2 (2 * (a - 1)) _ _ _ _ hy]
  unfold PhiE
  rw [max_eq_right hp1, max_eq_right hq]
  ring

lemma integral_gs0_tail (hp2 : p2 ≤ 1) (s : ℝ) (hs : a * s ≤ 1) :
    ∫ x in Icc (a * s) 1, gst0 p1 p2 x = phiE a p1 p2 s := by
  have e : ∀ x, gst0 p1 p2 x = -1 + 2 * I p1 p2 x + 0 * I 0 0 x := by
    intro x; unfold gst0; ring
  simp_rw [e]
  rw [integral_step (a * s) 1 (-1) 2 0 _ _ _ _ hs]
  unfold phiE
  rw [min_eq_right hp2]
  ring

lemma mul_le_one_of_le_inv (ha : 0 < a) {s : ℝ} (hs : s ≤ 1/a) : a * s ≤ 1 := by
  calc a * s ≤ a * (1/a) := mul_le_mul_of_nonneg_left hs ha.le
    _ = 1 := by field_simp

/-! ## The three profile integrals -/

lemma profile_a (ha : 0 < a) (hp1 : 0 ≤ p1) (hq : 0 ≤ q) (s : ℝ) (hs : s ∈ Icc (0:ℝ) (1/a)) :
    ∫ t in Icc (0:ℝ) (1/a), kA a (s, t) * Gs a p1 p2 q t = PhiE a p1 p2 q (1/a - s) := by
  obtain ⟨hs0, hs1⟩ := hs
  have hcongr : ∫ t in Icc (0:ℝ) (1/a), kA a (s, t) * Gs a p1 p2 q t
      = ∫ t in Icc (0:ℝ) (1/a), (Icc (0:ℝ) (1/a - s)).indicator (Gs a p1 p2 q) t := by
    refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    obtain ⟨ht0, ht1⟩ := ht
    simp only [kA]
    by_cases h : s + t ≤ 1/a
    · have hm : t ∈ Icc (0:ℝ) (1/a - s) := ⟨ht0, by linarith⟩
      rw [if_pos h, one_mul, indicator_of_mem hm]
    · have hm : t ∉ Icc (0:ℝ) (1/a - s) := fun hm => h (by linarith [hm.2])
      rw [if_neg h, zero_mul, indicator_of_notMem hm]
  rw [hcongr, setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc, max_self,
    min_eq_right (by linarith), integral_Gs hp1 hq _ (by linarith)]

lemma profile_phi (ha : 0 < a) (hp2 : p2 ≤ 1) (s : ℝ) (hs : s ∈ Icc (0:ℝ) (1/a)) :
    ∫ t in Icc (0:ℝ) 1, kB a (s, t) * gst0 p1 p2 t = phiE a p1 p2 s := by
  obtain ⟨hs0, hs1⟩ := hs
  have has : a * s ≤ 1 := mul_le_one_of_le_inv ha hs1
  have has0 : 0 ≤ a * s := mul_nonneg ha.le hs0
  have hcongr : ∫ t in Icc (0:ℝ) 1, kB a (s, t) * gst0 p1 p2 t
      = ∫ t in Icc (0:ℝ) 1, (Ioc (a * s) 1).indicator (gst0 p1 p2) t := by
    refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    obtain ⟨ht0, ht1⟩ := ht
    simp only [kB]
    by_cases h : a * s < t
    · have hm : t ∈ Ioc (a * s) 1 := ⟨h, ht1⟩
      rw [if_pos h, one_mul, indicator_of_mem hm]
    · have hm : t ∉ Ioc (a * s) 1 := fun hm => h hm.1
      rw [if_neg h, zero_mul, indicator_of_notMem hm]
  have hset : Icc (0:ℝ) 1 ∩ Ioc (a * s) 1 = Ioc (a * s) 1 := by
    ext t; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, h2⟩
  rw [hcongr, setIntegral_indicator measurableSet_Ioc, hset, ← integral_Icc_eq_integral_Ioc,
    integral_gs0_tail hp2 s has]

lemma profile_psi (ha : 0 < a) (hp1 : 0 ≤ p1) (hq : 0 ≤ q) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∫ s in Icc (0:ℝ) (1/a), kB a (s, t) * Gs a p1 p2 q s = psiE a p1 p2 q t := by
  obtain ⟨ht0, ht1⟩ := ht
  set m := min (1/a : ℝ) (t/a) with hm
  have hm0 : 0 ≤ m := le_min (by positivity) (div_nonneg ht0 ha.le)
  have hcongr : ∫ s in Icc (0:ℝ) (1/a), kB a (s, t) * Gs a p1 p2 q s
      = ∫ s in Icc (0:ℝ) (1/a), (Ico (0:ℝ) m).indicator (Gs a p1 p2 q) s := by
    refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
    obtain ⟨hs0, hs1⟩ := hs
    simp only [kB]
    by_cases h : a * s < t
    · have h' : s < t / a := by rw [lt_div_iff₀ ha]; linarith
      have h'' : s < 1 / a := by
        have := (mul_le_one_of_le_inv ha hs1)
        rcases lt_or_eq_of_le hs1 with hh | hh
        · exact hh
        · exfalso; rw [hh] at h; field_simp at h; linarith
      have hmem : s ∈ Ico (0:ℝ) m := ⟨hs0, lt_min_iff.mpr ⟨h'', h'⟩⟩
      rw [if_pos h, one_mul, indicator_of_mem hmem]
    · have hmem : s ∉ Ico (0:ℝ) m := fun hmem => h (by
        have h2 := hmem.2; rw [hm, lt_min_iff] at h2
        have := (lt_div_iff₀ ha).mp h2.2; linarith)
      rw [if_neg h, zero_mul, indicator_of_notMem hmem]
  have hset : Icc (0:ℝ) (1/a) ∩ Ico (0:ℝ) m = Ico (0:ℝ) m := by
    ext s; simp only [mem_inter_iff, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩
      have : m ≤ 1/a := min_le_left _ _
      exact ⟨⟨h1, by linarith⟩, h1, h2⟩
  rw [hcongr, setIntegral_indicator measurableSet_Ico, hset, ← integral_Icc_eq_integral_Ico,
    integral_Gs hp1 hq m hm0]
  rfl

end params

/-! ## Continuity -/

lemma continuous_PhiE (a p1 p2 q : ℝ) : Continuous (PhiE a p1 p2 q) := by unfold PhiE; fun_prop
lemma continuous_phiE (a p1 p2 : ℝ) : Continuous (phiE a p1 p2) := by unfold phiE; fun_prop
lemma continuous_psiE (a p1 p2 q : ℝ) : Continuous (psiE a p1 p2 q) := by
  unfold psiE; exact (continuous_PhiE a p1 p2 q).comp (by fun_prop)
lemma continuous_hA (a p1 p2 q : ℝ) : Continuous (hA a p1 p2 q) := by
  unfold hA; exact ((continuous_PhiE a p1 p2 q).comp (by fun_prop)).add (continuous_phiE a p1 p2)

lemma measurable_h0 (a p1 p2 q : ℝ) : Measurable (h0 a p1 p2 q) := by
  unfold h0
  exact (measurable_const.mul (good_gst0 p1 p2).meas).mul
    (((continuous_hA a p1 p2 q).measurable.indicator measurableSet_Icc).add
      (continuous_psiE a p1 p2 q).measurable)

lemma measurable_h1 (a p1 p2 q : ℝ) : Measurable (h1 a p1 p2 q) := by
  unfold h1
  exact (measurable_const.mul (good_gst1 q).meas).mul (continuous_hA a p1 p2 q).measurable

/-! ## Values of the step profiles -/

lemma gst0_neg {p1 p2 x : ℝ} (h : x < p1 ∨ p2 < x) : gst0 p1 p2 x = -1 := by
  have : x ∉ Icc p1 p2 := by rintro ⟨h1, h2⟩; rcases h with h | h <;> linarith
  simp [gst0, I, indicator_of_notMem this]

lemma gst0_pos {p1 p2 x : ℝ} (h1 : p1 ≤ x) (h2 : x ≤ p2) : gst0 p1 p2 x = 1 := by
  have : x ∈ Icc p1 p2 := ⟨h1, h2⟩
  simp only [gst0, I, indicator_of_mem this]; norm_num

lemma gst1_neg {q x : ℝ} (h : x < q) : gst1 q x = -1 := by
  have : x ∉ Icc q 1 := by rintro ⟨h1, _⟩; linarith
  simp [gst1, I, indicator_of_notMem this]

lemma gst1_pos {q x : ℝ} (h1 : q ≤ x) (h2 : x ≤ 1) : gst1 q x = 1 := by
  have : x ∈ Icc q 1 := ⟨h1, h2⟩
  simp only [gst1, I, indicator_of_mem this]; norm_num

lemma gst0_sq (p1 p2 x : ℝ) : gst0 p1 p2 x * gst0 p1 p2 x = 1 := by
  rcases gst0_pm p1 p2 x with h | h <;> rw [h] <;> norm_num
lemma gst1_sq (q x : ℝ) : gst1 q x * gst1 q x = 1 := by
  rcases gst1_pm q x with h | h <;> rw [h] <;> norm_num
lemma abs_gst0 (p1 p2 x : ℝ) : |gst0 p1 p2 x| = 1 := by
  rcases gst0_pm p1 p2 x with h | h <;> rw [h] <;> norm_num
lemma abs_gst1 (q x : ℝ) : |gst1 q x| = 1 := by
  rcases gst1_pm q x with h | h <;> rw [h] <;> norm_num

/-! ## Pieces of PhiE, phiE (for 0 ≤ p1 ≤ q ≤ p2 ≤ 1) -/

structure Ord (p1 q p2 : ℝ) : Prop where
  h0 : 0 ≤ p1
  h1 : p1 ≤ q
  h2 : q ≤ p2
  h3 : p2 ≤ 1

section pieces
variable {a p1 p2 q : ℝ}

lemma PhiE_1 (o : Ord p1 q p2) {y : ℝ} (h : y ≤ p1) : PhiE a p1 p2 q y = -a * y := by
  have := o.h0; have := o.h1; have := o.h2; have := o.h3
  unfold PhiE
  rw [min_eq_left (by linarith : y ≤ p2), max_eq_left (by linarith : y - p1 ≤ 0),
    min_eq_left (by linarith : y ≤ 1), max_eq_left (by linarith : y - q ≤ 0)]
  ring

lemma PhiE_2 (o : Ord p1 q p2) {y : ℝ} (h1 : p1 ≤ y) (h2 : y ≤ q) :
    PhiE a p1 p2 q y = (2 - a) * y - 2 * p1 := by
  have := o.h0; have := o.h1; have := o.h2; have := o.h3
  unfold PhiE
  rw [min_eq_left (by linarith : y ≤ p2), max_eq_right (by linarith : (0:ℝ) ≤ y - p1),
    min_eq_left (by linarith : y ≤ 1), max_eq_left (by linarith : y - q ≤ 0)]
  ring

lemma PhiE_3 (o : Ord p1 q p2) {y : ℝ} (h1 : q ≤ y) (h2 : y ≤ p2) :
    PhiE a p1 p2 q y = a * y - 2 * p1 - 2 * (a - 1) * q := by
  have := o.h0; have := o.h1; have := o.h2; have := o.h3
  unfold PhiE
  rw [min_eq_left (by linarith : y ≤ p2), max_eq_right (by linarith : (0:ℝ) ≤ y - p1),
    min_eq_left (by linarith : y ≤ 1), max_eq_right (by linarith : (0:ℝ) ≤ y - q)]
  ring

lemma PhiE_4 (o : Ord p1 q p2) {y : ℝ} (h1 : p2 ≤ y) (h2 : y ≤ 1) :
    PhiE a p1 p2 q y = (a - 2) * y + 2 * (p2 - p1) - 2 * (a - 1) * q := by
  have := o.h0; have := o.h1; have := o.h2; have := o.h3
  unfold PhiE
  rw [min_eq_right (by linarith : p2 ≤ y), max_eq_right (by linarith : (0:ℝ) ≤ p2 - p1),
    min_eq_left (by linarith : y ≤ 1), max_eq_right (by linarith : (0:ℝ) ≤ y - q)]
  ring

lemma phiE_1 (o : Ord p1 q p2) {s : ℝ} (h : a * s ≤ p1) :
    phiE a p1 p2 s = -(1 - a * s) + 2 * (p2 - p1) := by
  have := o.h0; have := o.h1; have := o.h2; have := o.h3
  unfold phiE
  rw [max_eq_right h, max_eq_right (by linarith : (0:ℝ) ≤ p2 - p1)]

lemma phiE_2 (o : Ord p1 q p2) {s : ℝ} (h1 : p1 ≤ a * s) (h2 : a * s ≤ p2) :
    phiE a p1 p2 s = -(1 - a * s) + 2 * (p2 - a * s) := by
  unfold phiE
  rw [max_eq_left h1, max_eq_right (by linarith : (0:ℝ) ≤ p2 - a * s)]

lemma phiE_3 (o : Ord p1 q p2) {s : ℝ} (h : p2 ≤ a * s) :
    phiE a p1 p2 s = -(1 - a * s) := by
  have := o.h1; have := o.h2
  unfold phiE
  rw [max_eq_left (by linarith : p1 ≤ a * s), max_eq_left (by linarith : p2 - a * s ≤ 0)]
  ring

lemma psiE_eq (ha : 0 < a) {t : ℝ} (ht : t ≤ 1) : psiE a p1 p2 q t = PhiE a p1 p2 q (t / a) := by
  unfold psiE; rw [min_eq_right ((div_le_div_iff_of_pos_right ha).mpr ht)]

lemma ind_in {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/a) :
    (Icc (0:ℝ) (1/a)).indicator (hA a p1 p2 q) x = hA a p1 p2 q x :=
  indicator_of_mem (show x ∈ Icc (0:ℝ) (1/a) from ⟨h0, h1⟩) _
lemma ind_out {x : ℝ} (h1 : 1/a < x) : (Icc (0:ℝ) (1/a)).indicator (hA a p1 p2 q) x = 0 :=
  indicator_of_notMem (fun h => by linarith [h.2]) _

end pieces

end Loc
end Axay34
