/-
  Axay34.Defs — the continuum functional F_a for a x + a y = z (general a > 0), in the
  cell coordinates of the a = 2 formalization (x/n ∈ [0,1] for every variable).

  F_a(g0, g1) = 1/(2a²) + (1/a²)·[ A(G,G) + 2 B(G, g0) ],   G = g0 + (a−1)·g1,
  A(U,V) = ∬_{[0,1/a]²} 1[s+t ≤ 1/a] U(s)V(t),   B(U,v) = ∬_{[0,1/a]×[0,1]} 1[a s < t] U(s) v(t).
  g0 = colour of the multiples of a, g1 = mean colour of the other residues (values in [−1,1]).
  Ported from Far221.LocalDefs (a = 2) with the parameter a.  Written with AI Assistant.
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice

open MeasureTheory Set

noncomputable section

namespace Axay34

/-! ## Basic objects -/

/-- indicator of the closed interval [p, q] -/
def I (p q x : ℝ) : ℝ := (Icc p q).indicator (fun _ => (1 : ℝ)) x

def kA (a : ℝ) (p : ℝ × ℝ) : ℝ := if p.1 + p.2 ≤ 1/a then 1 else 0
def kB (a : ℝ) (p : ℝ × ℝ) : ℝ := if a * p.1 < p.2 then 1 else 0

def SA (a : ℝ) : Set (ℝ × ℝ) := Icc (0:ℝ) (1/a) ×ˢ Icc (0:ℝ) (1/a)
def SB (a : ℝ) : Set (ℝ × ℝ) := Icc (0:ℝ) (1/a) ×ˢ Icc (0:ℝ) 1

def A (a : ℝ) (U V : ℝ → ℝ) : ℝ := ∫ p in SA a, kA a p * (U p.1 * V p.2) ∂(volume.prod volume)
def B (a : ℝ) (U V : ℝ → ℝ) : ℝ := ∫ p in SB a, kB a p * (U p.1 * V p.2) ∂(volume.prod volume)

/-- G = g0 + (a−1) g1 -/
def Gc (a : ℝ) (g0 g1 : ℝ → ℝ) (x : ℝ) : ℝ := g0 x + (a - 1) * g1 x

def F (a : ℝ) (g0 g1 : ℝ → ℝ) : ℝ :=
  1 / (2 * a ^ 2) + 1 / a ^ 2 * (A a (Gc a g0 g1) (Gc a g0 g1) + 2 * B a (Gc a g0 g1) g0)

/-! ## Bounded measurable functions -/

structure Good (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C

lemma good_const (c : ℝ) : Good (fun _ => c) :=
  ⟨measurable_const, ⟨|c|, abs_nonneg c, fun _ => le_rfl⟩⟩

lemma good_I (p q : ℝ) : Good (I p q) := by
  refine ⟨?_, ⟨1, zero_le_one, fun x => ?_⟩⟩
  · exact (measurable_const.indicator measurableSet_Icc)
  · unfold I; by_cases h : x ∈ Icc p q <;> simp [h]

lemma Good.add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun x => f x + g x) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd; obtain ⟨D, hD0, hD⟩ := hg.bdd
  refine ⟨hf.meas.add hg.meas, ⟨C + D, by linarith, fun x => ?_⟩⟩
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ C + D := add_le_add (hC x) (hD x)

lemma Good.mul {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun x => f x * g x) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd; obtain ⟨D, hD0, hD⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas, ⟨C * D, mul_nonneg hC0 hD0, fun x => ?_⟩⟩
  rw [abs_mul]; exact mul_le_mul (hC x) (hD x) (abs_nonneg _) hC0

lemma Good.const_mul {f : ℝ → ℝ} (hf : Good f) (c : ℝ) : Good (fun x => c * f x) :=
  (good_const c).mul hf

lemma Good.sub {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun x => f x - g x) := by
  have := hf.add (hg.const_mul (-1))
  simpa [sub_eq_add_neg] using this

lemma Good.neg {f : ℝ → ℝ} (hf : Good f) : Good (fun x => -f x) := by
  have := hf.const_mul (-1); simpa using this

lemma Good.indicator {f : ℝ → ℝ} (hf : Good f) {s : Set ℝ} (hs : MeasurableSet s) :
    Good (s.indicator f) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd
  refine ⟨hf.meas.indicator hs, ⟨C, hC0, fun x => ?_⟩⟩
  by_cases h : x ∈ s <;> simp [h, hC x, hC0]

lemma Good.abs' {f : ℝ → ℝ} (hf : Good f) : Good (fun x => |f x|) := by
  obtain ⟨C, hC0, hC⟩ := hf.bdd
  exact ⟨hf.meas.abs, ⟨C, hC0, fun x => by rw [abs_abs]; exact hC x⟩⟩

lemma good_of_bound {f : ℝ → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) : Good f :=
  ⟨hm, ⟨1, zero_le_one, hb⟩⟩

lemma good_Gc {a : ℝ} {g0 g1 : ℝ → ℝ} (h0 : Good g0) (h1 : Good g1) : Good (Gc a g0 g1) :=
  h0.add (h1.const_mul (a - 1))

/-! ## Integrability on rectangles -/

lemma measurable_kA (a : ℝ) : Measurable (kA a) :=
  Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const

lemma measurable_kB (a : ℝ) : Measurable (kB a) :=
  Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const measurable_const

lemma abs_kA_le (a : ℝ) (p : ℝ × ℝ) : |kA a p| ≤ 1 := by unfold kA; split_ifs <;> simp
lemma abs_kB_le (a : ℝ) (p : ℝ × ℝ) : |kB a p| ≤ 1 := by unfold kB; split_ifs <;> simp

lemma integrableOn_rect {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ p, |f p| ≤ C)
    (a b c d : ℝ) : IntegrableOn f (Icc a b ×ˢ Icc c d) (volume.prod volume) := by
  apply Measure.integrableOn_of_bounded (M := C)
  · exact ((isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  · exact hf.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun p => by simpa [Real.norm_eq_abs] using hC p)

lemma integrand_bdd {k : ℝ × ℝ → ℝ} (hk : ∀ p, |k p| ≤ 1) {U V : ℝ → ℝ} (hU : Good U)
    (hV : Good V) : ∃ C, ∀ p : ℝ × ℝ, |k p * (U p.1 * V p.2)| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hU.bdd; obtain ⟨D, hD0, hD⟩ := hV.bdd
  refine ⟨C * D, fun p => ?_⟩
  rw [abs_mul, abs_mul]
  calc |k p| * (|U p.1| * |V p.2|) ≤ 1 * (C * D) :=
        mul_le_mul (hk p) (mul_le_mul (hC _) (hD _) (abs_nonneg _) hC0)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    _ = C * D := one_mul _

variable {a : ℝ}

lemma integrableOn_A {U V : ℝ → ℝ} (hU : Good U) (hV : Good V) :
    IntegrableOn (fun p : ℝ × ℝ => kA a p * (U p.1 * V p.2)) (SA a) (volume.prod volume) := by
  obtain ⟨C, hC⟩ := integrand_bdd (abs_kA_le a) hU hV
  exact integrableOn_rect ((measurable_kA a).mul ((hU.meas.comp measurable_fst).mul
    (hV.meas.comp measurable_snd))) hC _ _ _ _

lemma integrableOn_B {U V : ℝ → ℝ} (hU : Good U) (hV : Good V) :
    IntegrableOn (fun p : ℝ × ℝ => kB a p * (U p.1 * V p.2)) (SB a) (volume.prod volume) := by
  obtain ⟨C, hC⟩ := integrand_bdd (abs_kB_le a) hU hV
  exact integrableOn_rect ((measurable_kB a).mul ((hU.meas.comp measurable_fst).mul
    (hV.meas.comp measurable_snd))) hC _ _ _ _

/-! ## Bilinearity -/

lemma A_lin_left {U1 U2 V : ℝ → ℝ} (h1 : Good U1) (h2 : Good U2) (hV : Good V) (c d : ℝ) :
    A a (fun x => c * U1 x + d * U2 x) V = c * A a U1 V + d * A a U2 V := by
  unfold A
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_A h1 hV).const_mul c) ((integrableOn_A h2 hV).const_mul d)]
  congr 1; ext p; ring

lemma A_lin_right {U V1 V2 : ℝ → ℝ} (hU : Good U) (h1 : Good V1) (h2 : Good V2) (c d : ℝ) :
    A a U (fun x => c * V1 x + d * V2 x) = c * A a U V1 + d * A a U V2 := by
  unfold A
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_A hU h1).const_mul c) ((integrableOn_A hU h2).const_mul d)]
  congr 1; ext p; ring

lemma B_lin_left {U1 U2 V : ℝ → ℝ} (h1 : Good U1) (h2 : Good U2) (hV : Good V) (c d : ℝ) :
    B a (fun x => c * U1 x + d * U2 x) V = c * B a U1 V + d * B a U2 V := by
  unfold B
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_B h1 hV).const_mul c) ((integrableOn_B h2 hV).const_mul d)]
  congr 1; ext p; ring

lemma B_lin_right {U V1 V2 : ℝ → ℝ} (hU : Good U) (h1 : Good V1) (h2 : Good V2) (c d : ℝ) :
    B a U (fun x => c * V1 x + d * V2 x) = c * B a U V1 + d * B a U V2 := by
  unfold B
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_B hU h1).const_mul c) ((integrableOn_B hU h2).const_mul d)]
  congr 1; ext p; ring

lemma A_add_left {f g V : ℝ → ℝ} (hf : Good f) (hg : Good g) (hV : Good V) :
    A a (fun x => f x + g x) V = A a f V + A a g V := by
  have := A_lin_left (a := a) hf hg hV 1 1; simp only [one_mul] at this; exact this
lemma A_add_right {U f g : ℝ → ℝ} (hU : Good U) (hf : Good f) (hg : Good g) :
    A a U (fun x => f x + g x) = A a U f + A a U g := by
  have := A_lin_right (a := a) hU hf hg 1 1; simp only [one_mul] at this; exact this
lemma B_add_left {f g V : ℝ → ℝ} (hf : Good f) (hg : Good g) (hV : Good V) :
    B a (fun x => f x + g x) V = B a f V + B a g V := by
  have := B_lin_left (a := a) hf hg hV 1 1; simp only [one_mul] at this; exact this
lemma B_add_right {U f g : ℝ → ℝ} (hU : Good U) (hf : Good f) (hg : Good g) :
    B a U (fun x => f x + g x) = B a U f + B a U g := by
  have := B_lin_right (a := a) hU hf hg 1 1; simp only [one_mul] at this; exact this

lemma A_neg_left (U V : ℝ → ℝ) : A a (fun x => -U x) V = -A a U V := by
  unfold A; rw [← integral_neg]; congr 1; ext p; ring
lemma A_neg_right (U V : ℝ → ℝ) : A a U (fun x => -V x) = -A a U V := by
  unfold A; rw [← integral_neg]; congr 1; ext p; ring
lemma B_neg_left (U V : ℝ → ℝ) : B a (fun x => -U x) V = -B a U V := by
  unfold B; rw [← integral_neg]; congr 1; ext p; ring
lemma B_neg_right (U V : ℝ → ℝ) : B a U (fun x => -V x) = -B a U V := by
  unfold B; rw [← integral_neg]; congr 1; ext p; ring

/-- the colour swap leaves F unchanged -/
theorem F_neg (g0 g1 : ℝ → ℝ) : F a (fun x => -g0 x) (fun x => -g1 x) = F a g0 g1 := by
  have e : Gc a (fun x => -g0 x) (fun x => -g1 x) = fun x => -Gc a g0 g1 x := by
    ext x; unfold Gc; ring
  unfold F
  rw [e, A_neg_left, A_neg_right, B_neg_left, B_neg_right]
  ring

/-! ## Symmetry of A and iterated forms (Fubini) -/

lemma A_symm (U V : ℝ → ℝ) : A a U V = A a V U := by
  unfold A SA
  rw [← setIntegral_prod_swap]
  congr 1; ext p
  simp only [Prod.fst_swap, Prod.snd_swap, kA]
  have e : p.2 + p.1 = p.1 + p.2 := add_comm _ _
  simp only [e]; ring

lemma A_iter {U V : ℝ → ℝ} (hU : Good U) (hV : Good V) :
    A a U V = ∫ s in Icc (0:ℝ) (1/a), U s * ∫ t in Icc (0:ℝ) (1/a), kA a (s, t) * V t := by
  unfold A
  rw [SA, setIntegral_prod _ (by simpa [SA] using integrableOn_A (a := a) hU hV)]
  refine setIntegral_congr_fun measurableSet_Icc (fun s _ => ?_)
  rw [← integral_const_mul]; congr 1; ext t; ring

lemma B_iter_left {U v : ℝ → ℝ} (hU : Good U) (hv : Good v) :
    B a U v = ∫ s in Icc (0:ℝ) (1/a), U s * ∫ t in Icc (0:ℝ) 1, kB a (s, t) * v t := by
  unfold B
  rw [SB, setIntegral_prod _ (by simpa [SB] using integrableOn_B (a := a) hU hv)]
  refine setIntegral_congr_fun measurableSet_Icc (fun s _ => ?_)
  rw [← integral_const_mul]; congr 1; ext t; ring

lemma B_iter_right {U v : ℝ → ℝ} (hU : Good U) (hv : Good v) :
    B a U v = ∫ t in Icc (0:ℝ) 1, v t * ∫ s in Icc (0:ℝ) (1/a), kB a (s, t) * U s := by
  unfold B SB
  rw [← setIntegral_prod_swap]
  have hint : IntegrableOn (fun z : ℝ × ℝ => kB a z.swap * (U z.swap.1 * v z.swap.2))
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (1/a)) (volume.prod volume) := by
    obtain ⟨C, hC⟩ := integrand_bdd (abs_kB_le a) hU hv
    exact integrableOn_rect (((measurable_kB a).comp measurable_swap).mul
      ((hU.meas.comp (measurable_fst.comp measurable_swap)).mul
        (hv.meas.comp (measurable_snd.comp measurable_swap)))) (fun p => hC p.swap) _ _ _ _
  rw [setIntegral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
  rw [← integral_const_mul]; congr 1; ext s
  simp only [Prod.swap_prod_mk]; ring

/-! ## Block evaluation and L¹ bounds -/

lemma A_block {f g : ℝ → ℝ} {P Q : Set ℝ} (hf : ∀ x, x ∉ P → f x = 0) (hg : ∀ x, x ∉ Q → g x = 0)
    (c : ℝ) (hk : ∀ s ∈ P, ∀ t ∈ Q, kA a (s, t) = c) :
    A a f g = c * ((∫ s in Icc (0:ℝ) (1/a), f s) * ∫ t in Icc (0:ℝ) (1/a), g t) := by
  unfold A SA
  have : ∀ p ∈ Icc (0:ℝ) (1/a) ×ˢ Icc (0:ℝ) (1/a), kA a p * (f p.1 * g p.2) = c * (f p.1 * g p.2) := by
    intro p _
    by_cases h1 : p.1 ∈ P
    · by_cases h2 : p.2 ∈ Q
      · rw [show p = (p.1, p.2) from rfl, hk _ h1 _ h2]
      · rw [hg _ h2]; ring
    · rw [hf _ h1]; ring
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) this, integral_const_mul,
    setIntegral_prod_mul]

lemma B_block {f g : ℝ → ℝ} {P Q : Set ℝ} (hf : ∀ x, x ∉ P → f x = 0) (hg : ∀ x, x ∉ Q → g x = 0)
    (c : ℝ) (hk : ∀ s ∈ P, ∀ t ∈ Q, kB a (s, t) = c) :
    B a f g = c * ((∫ s in Icc (0:ℝ) (1/a), f s) * ∫ t in Icc (0:ℝ) 1, g t) := by
  unfold B SB
  have : ∀ p ∈ Icc (0:ℝ) (1/a) ×ˢ Icc (0:ℝ) 1, kB a p * (f p.1 * g p.2) = c * (f p.1 * g p.2) := by
    intro p _
    by_cases h1 : p.1 ∈ P
    · by_cases h2 : p.2 ∈ Q
      · rw [show p = (p.1, p.2) from rfl, hk _ h1 _ h2]
      · rw [hg _ h2]; ring
    · rw [hf _ h1]; ring
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) this, integral_const_mul,
    setIntegral_prod_mul]

lemma A_abs_le {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) :
    |A a f g| ≤ (∫ s in Icc (0:ℝ) (1/a), |f s|) * ∫ t in Icc (0:ℝ) (1/a), |g t| := by
  unfold A SA
  rw [← setIntegral_prod_mul]
  have hi := integrableOn_A (a := a) hf hg
  calc |∫ p in Icc (0:ℝ) (1/a) ×ˢ Icc (0:ℝ) (1/a), kA a p * (f p.1 * g p.2) ∂(volume.prod volume)|
      ≤ ∫ p in Icc (0:ℝ) (1/a) ×ˢ Icc (0:ℝ) (1/a), |kA a p * (f p.1 * g p.2)| ∂(volume.prod volume) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p in Icc (0:ℝ) (1/a) ×ˢ Icc (0:ℝ) (1/a), |f p.1| * |g p.2| ∂(volume.prod volume) := by
        apply setIntegral_mono_on hi.abs
        · obtain ⟨C, hC⟩ := integrand_bdd (k := fun _ => 1) (fun _ => by simp) hf hg
          exact integrableOn_rect ((hf.meas.comp measurable_fst).abs.mul (hg.meas.comp measurable_snd).abs)
            (fun p => by simpa [abs_mul] using hC p) _ _ _ _
        · exact measurableSet_Icc.prod measurableSet_Icc
        · intro p _
          rw [abs_mul, abs_mul]
          have := abs_kA_le a p
          nlinarith [abs_nonneg (f p.1), abs_nonneg (g p.2), mul_nonneg (abs_nonneg (f p.1)) (abs_nonneg (g p.2))]

lemma B_abs_le {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) :
    |B a f g| ≤ (∫ s in Icc (0:ℝ) (1/a), |f s|) * ∫ t in Icc (0:ℝ) 1, |g t| := by
  unfold B SB
  rw [← setIntegral_prod_mul]
  have hi := integrableOn_B (a := a) hf hg
  calc |∫ p in Icc (0:ℝ) (1/a) ×ˢ Icc (0:ℝ) 1, kB a p * (f p.1 * g p.2) ∂(volume.prod volume)|
      ≤ ∫ p in Icc (0:ℝ) (1/a) ×ˢ Icc (0:ℝ) 1, |kB a p * (f p.1 * g p.2)| ∂(volume.prod volume) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p in Icc (0:ℝ) (1/a) ×ˢ Icc (0:ℝ) 1, |f p.1| * |g p.2| ∂(volume.prod volume) := by
        apply setIntegral_mono_on hi.abs
        · obtain ⟨C, hC⟩ := integrand_bdd (k := fun _ => 1) (fun _ => by simp) hf hg
          exact integrableOn_rect ((hf.meas.comp measurable_fst).abs.mul (hg.meas.comp measurable_snd).abs)
            (fun p => by simpa [abs_mul] using hC p) _ _ _ _
        · exact measurableSet_Icc.prod measurableSet_Icc
        · intro p _
          rw [abs_mul, abs_mul]
          have := abs_kB_le a p
          nlinarith [abs_nonneg (f p.1), abs_nonneg (g p.2), mul_nonneg (abs_nonneg (f p.1)) (abs_nonneg (g p.2))]

end Axay34
