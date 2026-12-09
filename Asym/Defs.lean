/-
  Asym.Defs — the continuum model for ax + ay = z in ξ-units
  (asymptotic/PROOF_ASYMPTOTIC.md, §1).

  μ : red density of the multiples of a,  q : of the non-multiples,  r = μ/a + (1 - 1/a) q.
  RR r ω = ∫₀^ω r(ξ) r(ω-ξ) dξ,   BB r ω = RR (1-r) ω,   Q r ω = ∫₀^ω r.
  Sums ω ≤ 1 are coloured μ(aω) (coupled), sums ω > 1 by a free colour ρ(ω).
  J a μ q ρ = ∫₀^a cost.
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open MeasureTheory Set

noncomputable section

namespace Asym

/-- a colour density: measurable with values in `[0,1]` -/
structure Col (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1

variable {f g μ q ρ r : ℝ → ℝ} {a ω : ℝ}

lemma Col.compl (h : Col f) : Col (fun x => 1 - f x) :=
  ⟨measurable_const.sub h.meas, fun x => by linarith [h.le_one x], fun x => by linarith [h.nonneg x]⟩

lemma Col.abs_le (h : Col f) (x : ℝ) : |f x| ≤ 1 :=
  _root_.abs_le.2 ⟨by linarith [h.nonneg x], h.le_one x⟩

/-- `x y ∈ [0,1] → x y ≤ 1` -/
lemma mul_le_one_of {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 := by
  nlinarith

/-- red density of all summands -/
def rd (a : ℝ) (μ q : ℝ → ℝ) (x : ℝ) : ℝ := μ x / a + (1 - 1 / a) * q x

lemma one_sub_inv_nonneg (ha : 1 ≤ a) : 0 ≤ 1 - 1 / a := by
  have ha0 : 0 < a := by linarith
  rw [sub_nonneg, div_le_one ha0]; exact ha

lemma Col.rd (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) : Col (rd a μ q) := by
  have ha0 : 0 < a := by linarith
  have h1 := one_sub_inv_nonneg ha
  refine ⟨(hμ.meas.div_const a).add (measurable_const.mul hq.meas), fun x => ?_, fun x => ?_⟩
  · unfold Asym.rd
    have := hμ.nonneg x; have := hq.nonneg x
    positivity
  · unfold Asym.rd
    have e1 : μ x / a ≤ 1 / a := by gcongr; exact hμ.le_one x
    have e2 : (1 - 1 / a) * q x ≤ (1 - 1 / a) * 1 := mul_le_mul_of_nonneg_left (hq.le_one x) h1
    linarith

/-! ## The objects -/

def RR (r : ℝ → ℝ) (ω : ℝ) : ℝ := ∫ ξ in (0:ℝ)..ω, r ξ * r (ω - ξ)
def BB (r : ℝ → ℝ) (ω : ℝ) : ℝ := RR (fun x => 1 - r x) ω
def Q (r : ℝ → ℝ) (ω : ℝ) : ℝ := ∫ ξ in (0:ℝ)..ω, r ξ

/-- cost density of the sum `ω` -/
def cost (a : ℝ) (μ ρ r : ℝ → ℝ) (ω : ℝ) : ℝ :=
  if ω ≤ 1 then μ (a * ω) * RR r ω + (1 - μ (a * ω)) * BB r ω
  else ρ ω * RR r ω + (1 - ρ ω) * BB r ω

/-- the normalised number of monochromatic solutions (`= a² M`) -/
def J (a : ℝ) (μ q ρ : ℝ → ℝ) : ℝ := ∫ ω in (0:ℝ)..a, cost a μ ρ (rd a μ q) ω

/-! ## Integrability helpers -/

lemma ii_of_bound {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (u v : ℝ) :
    IntervalIntegrable f volume u v := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable ?_
  · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · exact Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC x)

lemma ii_of_bound_on {f : ℝ → ℝ} (hf : Measurable f) {C u v : ℝ} (huv : u ≤ v)
    (hC : ∀ x ∈ Icc u v, |f x| ≤ C) : IntervalIntegrable f volume u v := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le huv]
  refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable ?_
  · rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · exact ae_restrict_of_forall_mem measurableSet_Ioc
      (fun x hx => by simpa [Real.norm_eq_abs] using hC x (Ioc_subset_Icc_self hx))

lemma meas_conv (hr : Measurable r) (ω : ℝ) : Measurable (fun ξ => r ξ * r (ω - ξ)) :=
  hr.mul (hr.comp (measurable_const.sub measurable_id))

lemma abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one_of hx (abs_nonneg _) hy

lemma ii_conv (hr : Col r) (ω u v : ℝ) :
    IntervalIntegrable (fun ξ => r ξ * r (ω - ξ)) volume u v :=
  ii_of_bound (meas_conv hr.meas ω) (fun _ => abs_mul_le_one (hr.abs_le _) (hr.abs_le _)) u v

lemma ii_col (hr : Col r) (u v : ℝ) : IntervalIntegrable r volume u v :=
  ii_of_bound hr.meas (fun ξ => hr.abs_le ξ) u v

/-! ## Measurability of parametric integrals -/

lemma measurable_setIntegral_Ioc {F : ℝ → ℝ → ℝ}
    (hF : Measurable (fun p : ℝ × ℝ => F p.2 p.1)) (lo hi : ℝ → ℝ)
    (hlo : Measurable lo) (hhi : Measurable hi) :
    Measurable (fun ω => ∫ ξ in Ioc (lo ω) (hi ω), F ξ ω) := by
  set G : ℝ × ℝ → ℝ := fun p => if lo p.1 < p.2 ∧ p.2 ≤ hi p.1 then F p.2 p.1 else 0 with hGdef
  have hG : Measurable G := by
    refine Measurable.ite ?_ hF measurable_const
    exact (measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hhi.comp measurable_fst))
  have hm : Measurable (fun ω => ∫ ξ, G (ω, ξ)) :=
    (StronglyMeasurable.integral_prod_right' (f := G) hG.stronglyMeasurable).measurable
  have e : ∀ ω, ∫ ξ in Ioc (lo ω) (hi ω), F ξ ω = ∫ ξ, G (ω, ξ) := by
    intro ω
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
    funext ξ
    simp only [hGdef, indicator, Set.mem_Ioc]
  simp_rw [e]
  exact hm

lemma measurable_pint {F : ℝ → ℝ → ℝ} (hF : Measurable (fun p : ℝ × ℝ => F p.2 p.1)) :
    Measurable (fun ω => ∫ ξ in (0:ℝ)..ω, F ξ ω) := by
  have h1 := measurable_setIntegral_Ioc hF (fun _ => (0:ℝ)) id measurable_const measurable_id
  have h2 := measurable_setIntegral_Ioc hF id (fun _ => (0:ℝ)) measurable_id measurable_const
  exact h1.sub h2

lemma measurable_RR (hr : Col r) : Measurable (RR r) := by
  unfold RR
  exact measurable_pint (F := fun ξ ω => r ξ * r (ω - ξ))
    ((hr.meas.comp measurable_snd).mul (hr.meas.comp (measurable_fst.sub measurable_snd)))

lemma measurable_BB (hr : Col r) : Measurable (BB r) := measurable_RR hr.compl

lemma measurable_cost (hμ : Col μ) (hρ : Col ρ) (hr : Col r) : Measurable (cost a μ ρ r) := by
  unfold cost
  have hμa : Measurable (fun ω => μ (a * ω)) := hμ.meas.comp (measurable_const_mul a)
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
  · exact (hμa.mul (measurable_RR hr)).add ((measurable_const.sub hμa).mul (measurable_BB hr))
  · exact (hρ.meas.mul (measurable_RR hr)).add ((measurable_const.sub hρ.meas).mul (measurable_BB hr))

/-! ## Elementary bounds -/

lemma RR_nonneg (hr : Col r) (hω : 0 ≤ ω) : 0 ≤ RR r ω :=
  intervalIntegral.integral_nonneg hω (fun _ _ => mul_nonneg (hr.nonneg _) (hr.nonneg _))

lemma RR_le (hr : Col r) (hω : 0 ≤ ω) : RR r ω ≤ ω := by
  have h : RR r ω ≤ ∫ ξ in (0:ℝ)..ω, (1:ℝ) :=
    intervalIntegral.integral_mono_on hω (ii_conv hr ω 0 ω) intervalIntegrable_const
      (fun _ _ => mul_le_one_of (hr.le_one _) (hr.nonneg _) (hr.le_one _))
  simpa using h

lemma BB_nonneg (hr : Col r) (hω : 0 ≤ ω) : 0 ≤ BB r ω := RR_nonneg hr.compl hω
lemma BB_le (hr : Col r) (hω : 0 ≤ ω) : BB r ω ≤ ω := RR_le hr.compl hω

lemma Q_nonneg (hr : Col r) (hω : 0 ≤ ω) : 0 ≤ Q r ω :=
  intervalIntegral.integral_nonneg hω (fun _ _ => hr.nonneg _)

lemma Q_le (hr : Col r) (hω : 0 ≤ ω) : Q r ω ≤ ω := by
  have h : Q r ω ≤ ∫ ξ in (0:ℝ)..ω, (1:ℝ) :=
    intervalIntegral.integral_mono_on hω (ii_col hr 0 ω) intervalIntegrable_const
      (fun _ _ => hr.le_one _)
  simpa using h

/-- a convex combination of `RR` and `BB` lies between their minimum and `ω` -/
lemma mix_ge_min {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : min x y ≤ c * x + (1 - c) * y := by
  have h1 : min x y ≤ x := min_le_left _ _
  have h2 : min x y ≤ y := min_le_right _ _
  nlinarith

lemma mix_le_max {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : c * x + (1 - c) * y ≤ max x y := by
  have h1 : x ≤ max x y := le_max_left _ _
  have h2 : y ≤ max x y := le_max_right _ _
  nlinarith

lemma cost_ge_min (hμ : Col μ) (hρ : Col ρ) (ω : ℝ) :
    min (RR r ω) (BB r ω) ≤ cost a μ ρ r ω := by
  unfold cost
  split_ifs
  · exact mix_ge_min (hμ.nonneg _) (hμ.le_one _)
  · exact mix_ge_min (hρ.nonneg _) (hρ.le_one _)

lemma cost_nonneg (hμ : Col μ) (hρ : Col ρ) (hr : Col r) (hω : 0 ≤ ω) : 0 ≤ cost a μ ρ r ω :=
  le_trans (le_min (RR_nonneg hr hω) (BB_nonneg hr hω)) (cost_ge_min hμ hρ ω)

lemma cost_le (hμ : Col μ) (hρ : Col ρ) (hr : Col r) (hω : 0 ≤ ω) : cost a μ ρ r ω ≤ ω := by
  have hm : max (RR r ω) (BB r ω) ≤ ω := max_le (RR_le hr hω) (BB_le hr hω)
  refine le_trans ?_ hm
  unfold cost
  split_ifs
  · exact mix_le_max (hμ.nonneg _) (hμ.le_one _)
  · exact mix_le_max (hρ.nonneg _) (hρ.le_one _)

lemma ii_cost (hμ : Col μ) (hρ : Col ρ) (hr : Col r) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (cost a μ ρ r) volume u v :=
  ii_of_bound_on (measurable_cost hμ hρ hr) huv (fun x hx => by
    rw [abs_of_nonneg (cost_nonneg hμ hρ hr (le_trans hu hx.1))]
    exact le_trans (cost_le hμ hρ hr (le_trans hu hx.1)) hx.2)

end Asym

namespace Asym

/-- measurability of `ω ↦ ∫_u^v F ω ξ dξ` for jointly measurable `F` -/
lemma measurable_int_const {F : ℝ → ℝ → ℝ} (hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2))
    (u v : ℝ) : Measurable (fun ω => ∫ ξ in u..v, F ω ξ) := by
  have h1 := measurable_setIntegral_Ioc (F := fun ξ ω => F ω ξ) (by simpa using hF)
    (fun _ => u) (fun _ => v) measurable_const measurable_const
  have h2 := measurable_setIntegral_Ioc (F := fun ξ ω => F ω ξ) (by simpa using hF)
    (fun _ => v) (fun _ => u) measurable_const measurable_const
  exact h1.sub h2

end Asym
