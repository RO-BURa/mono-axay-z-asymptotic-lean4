/-
  Asym.Gap.Bridge — the ±1 form of the continuum functional (ξ-units).
  Written with AI Assistant (2026-12-11) for the gap a = 5..63.

  With `G = 1 − 2r` (signed colour of the summands) and `h = 1 − 2c` (signed colour of the sum),
    cost = (ω + C(ω))/4 + h(ω)·P(ω)/2,
  where `P(ω) = ∫₀^ω G` and `C(ω) = ∫₀^ω G(ξ)G(ω−ξ)`.  Hence
    J = a²/8 + (1/4)∫₀^a C + (1/2)∫₀^a h·P.
  In the units `s = ξ/a²` of proof_a5_127_v2.md this is `J = (a⁴/4)·F`.
-/
import Asym.Ident
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a ω : ℝ}

/-- signed colour of the summands -/
def Gpm (r : ℝ → ℝ) (ξ : ℝ) : ℝ := 1 - 2 * r ξ

/-- `P(ω) = ∫₀^ω G = ω − 2Q(ω)` -/
def Ppm (r : ℝ → ℝ) (ω : ℝ) : ℝ := ω - 2 * Q r ω

/-- `C(ω) = ∫₀^ω G(ξ) G(ω − ξ)` -/
def Cpm (r : ℝ → ℝ) (ω : ℝ) : ℝ := ∫ ξ in (0:ℝ)..ω, Gpm r ξ * Gpm r (ω - ξ)

/-- signed colour of the sum `ω` -/
def hpm (a : ℝ) (μ ρ : ℝ → ℝ) (ω : ℝ) : ℝ := if ω ≤ 1 then 1 - 2 * μ (a * ω) else 1 - 2 * ρ ω

lemma RR_add_BB (hr : Col r) (ω : ℝ) : RR r ω + BB r ω = (ω + Cpm r ω) / 2 := by
  unfold BB RR Cpm Gpm
  have h1 : IntervalIntegrable (fun ξ => r ξ * r (ω - ξ)) volume 0 ω := ii_conv hr ω 0 ω
  have h2 : IntervalIntegrable (fun ξ => (1 - r ξ) * (1 - r (ω - ξ))) volume 0 ω :=
    ii_conv hr.compl ω 0 ω
  rw [← intervalIntegral.integral_add h1 h2]
  have e : ∀ ξ, r ξ * r (ω - ξ) + (1 - r ξ) * (1 - r (ω - ξ))
      = (1 + (1 - 2 * r ξ) * (1 - 2 * r (ω - ξ))) / 2 := by intro ξ; ring
  simp_rw [e]
  have hc : IntervalIntegrable (fun ξ => (1 - 2 * r ξ) * (1 - 2 * r (ω - ξ))) volume 0 ω := by
    refine ii_of_bound ((measurable_const.sub (measurable_const.mul hr.meas)).mul
      (measurable_const.sub (measurable_const.mul (hr.meas.comp (measurable_const.sub measurable_id)))))
      (C := 1) (fun ξ => ?_) 0 ω
    have a1 : |1 - 2 * r ξ| ≤ 1 := abs_le.2 ⟨by linarith [hr.le_one ξ], by linarith [hr.nonneg ξ]⟩
    have a2 : |1 - 2 * r (ω - ξ)| ≤ 1 :=
      abs_le.2 ⟨by linarith [hr.le_one (ω - ξ)], by linarith [hr.nonneg (ω - ξ)]⟩
    exact abs_mul_le_one a1 a2
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const hc]
  simp

lemma cost_pm (hr : Col r) (ω : ℝ) :
    cost a μ ρ r ω = (ω + Cpm r ω) / 4 + hpm a μ ρ ω * Ppm r ω / 2 := by
  have h1 := RR_sub_BB hr ω
  have h2 := RR_add_BB hr ω
  have eR : RR r ω = ((ω + Cpm r ω) / 2 + (2 * Q r ω - ω)) / 2 := by linarith
  have eB : BB r ω = ((ω + Cpm r ω) / 2 - (2 * Q r ω - ω)) / 2 := by linarith
  unfold cost hpm Ppm
  split_ifs <;> rw [eR, eB] <;> ring


lemma Gpm_abs (hr : Col r) (x : ℝ) : |Gpm r x| ≤ 1 := by
  unfold Gpm; exact abs_le.2 ⟨by linarith [hr.le_one x], by linarith [hr.nonneg x]⟩

lemma Gpm_meas (hr : Col r) : Measurable (Gpm r) :=
  measurable_const.sub (measurable_const.mul hr.meas)

lemma Cpm_eq (hr : Col r) (ω : ℝ) : Cpm r ω = 2 * (RR r ω + BB r ω) - ω := by
  rw [RR_add_BB hr]; ring

lemma measurable_Cpm (hr : Col r) : Measurable (Cpm r) := by
  have : Cpm r = fun ω => 2 * (RR r ω + BB r ω) - ω := funext (Cpm_eq hr)
  rw [this]
  exact (measurable_const.mul ((measurable_RR hr).add (measurable_BB hr))).sub measurable_id

lemma Ppm_eq_int (hr : Col r) (ω : ℝ) : Ppm r ω = ∫ ξ in (0:ℝ)..ω, Gpm r ξ := by
  unfold Ppm Gpm Q
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((ii_col hr 0 ω).const_mul 2), intervalIntegral.integral_const_mul]
  simp

lemma continuous_Ppm (hr : Col r) : Continuous (Ppm r) := by
  unfold Ppm; exact continuous_id.sub (continuous_const.mul (continuous_Q hr))

lemma ii_Cpm (hr : Col r) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (Cpm r) volume u v := by
  refine ii_of_bound_on (measurable_Cpm hr) huv (C := 3 * v) (fun ω hω => ?_)
  have h0 : 0 ≤ ω := hu.trans hω.1
  rw [Cpm_eq hr]
  have := RR_nonneg hr h0; have := RR_le hr h0; have := BB_nonneg hr h0; have := BB_le hr h0
  have := hω.2
  rw [abs_le]; constructor <;> linarith

/-- **the ±1 form of `J`** -/
theorem J_pm (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) :
    J a μ q ρ = a ^ 2 / 8 + (1 / 4) * (∫ ω in (0:ℝ)..a, Cpm (rd a μ q) ω)
      + (1 / 2) * ∫ ω in (0:ℝ)..a, hpm a μ ρ ω * Ppm (rd a μ q) ω := by
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha hμ hq
  have ha0 : (0:ℝ) ≤ a := by linarith
  have hc : IntervalIntegrable (cost a μ ρ r) volume 0 a := ii_cost hμ hρ hr le_rfl ha0
  have h1 : IntervalIntegrable (fun ω => (ω + Cpm r ω) / 4) volume 0 a :=
    ((continuous_id.intervalIntegrable 0 a).add (ii_Cpm hr le_rfl ha0)).div_const 4
  have h2 : IntervalIntegrable (fun ω => hpm a μ ρ ω * Ppm r ω) volume 0 a := by
    have e : (fun ω => hpm a μ ρ ω * Ppm r ω) = fun ω => 2 * (cost a μ ρ r ω - (ω + Cpm r ω) / 4) := by
      funext ω; rw [cost_pm hr]; ring
    rw [e]; exact (hc.sub h1).const_mul 2
  unfold J
  rw [← hrdef]
  have e2 : (fun ω => cost a μ ρ r ω) = fun ω => (ω + Cpm r ω) / 4 + (1 / 2) * (hpm a μ ρ ω * Ppm r ω) := by
    funext ω; rw [cost_pm hr]; ring
  rw [e2, intervalIntegral.integral_add h1 (h2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div,
    intervalIntegral.integral_add (f := fun x : ℝ => x) (continuous_id.intervalIntegrable 0 a)
      (ii_Cpm hr le_rfl ha0)]
  rw [integral_id]
  ring


/-- `G` extended by `0` on the negatives -/
def Gpz (r : ℝ → ℝ) (x : ℝ) : ℝ := if 0 ≤ x then Gpm r x else 0

lemma Gpz_meas (hr : Col r) : Measurable (Gpz r) :=
  Measurable.ite measurableSet_Ici (Gpm_meas hr) measurable_const

lemma Gpz_abs (hr : Col r) (x : ℝ) : |Gpz r x| ≤ 1 := by
  unfold Gpz; split_ifs
  · exact Gpm_abs hr x
  · simp

lemma Cpm_eq_full (hr : Col r) {ω a : ℝ} (h0 : 0 ≤ ω) (ha : ω ≤ a) :
    Cpm r ω = ∫ ξ in (0:ℝ)..a, Gpm r ξ * Gpz r (ω - ξ) := by
  have hint : ∀ u v, IntervalIntegrable (fun ξ => Gpm r ξ * Gpz r (ω - ξ)) volume u v := fun u v =>
    ii_of_bound ((Gpm_meas hr).mul ((Gpz_meas hr).comp (measurable_const.sub measurable_id)))
      (fun ξ => abs_mul_le_one (Gpm_abs hr ξ) (Gpz_abs hr _)) u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 ω) (hint ω a)]
  have e1 : ∫ ξ in (0:ℝ)..ω, Gpm r ξ * Gpz r (ω - ξ) = Cpm r ω := by
    unfold Cpm
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [Set.uIcc_of_le h0] at hξ
    simp only [Gpz, show 0 ≤ ω - ξ by linarith [hξ.2], if_true]
  have e2 : ∫ ξ in ω..a, Gpm r ξ * Gpz r (ω - ξ) = 0 := by
    rw [intervalIntegral.integral_of_le ha]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℝ)) (fun ξ hξ => by
      simp only [Gpz, show ¬ (0 ≤ ω - ξ) by linarith [hξ.1], if_false, mul_zero])]
    simp
  rw [e1, e2, add_zero]

lemma int_Gpz_shift (hr : Col r) {ξ a : ℝ} (hξ : 0 ≤ ξ) (hξa : ξ ≤ a) :
    ∫ ω in (0:ℝ)..a, Gpz r (ω - ξ) = Ppm r (a - ξ) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => Gpz r x) ξ, zero_sub]
  have hii : ∀ u v, IntervalIntegrable (Gpz r) volume u v := fun u v =>
    ii_of_bound (Gpz_meas hr) (Gpz_abs hr) u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii (-ξ) 0) (hii 0 (a - ξ))]
  have e1 : ∫ x in (-ξ)..0, Gpz r x = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [setIntegral_congr_ae measurableSet_Ioc (g := fun _ => (0:ℝ)) ?_]
    · simp
    · have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [this] with x hx hmem
      have : x < 0 := lt_of_le_of_ne hmem.2 hx
      simp [Gpz, not_le.2 this]
  have e2 : ∫ x in (0:ℝ)..(a - ξ), Gpz r x = Ppm r (a - ξ) := by
    rw [Ppm_eq_int hr]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp [Gpz, hx.1]
  rw [e1, e2, zero_add]

/-- **P-form of the quadratic term**: `∫₀^a C = ∫₀^a G(ξ) P(a − ξ)` -/
theorem int_Cpm (hr : Col r) {a : ℝ} (ha : 0 ≤ a) :
    ∫ ω in (0:ℝ)..a, Cpm r ω = ∫ ξ in (0:ℝ)..a, Gpm r ξ * Ppm r (a - ξ) := by
  have step1 : ∫ ω in (0:ℝ)..a, Cpm r ω
      = ∫ ω in (0:ℝ)..a, ∫ ξ in (0:ℝ)..a, Gpm r ξ * Gpz r (ω - ξ) := by
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [Set.uIcc_of_le ha] at hω
    exact Cpm_eq_full hr hω.1 hω.2
  rw [step1, intervalIntegral_intervalIntegral_swap]
  · apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [Set.uIcc_of_le ha] at hξ
    simp only
    rw [intervalIntegral.integral_const_mul, int_Gpz_shift hr hξ.1 hξ.2]
  · refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      refine ENNReal.mul_ne_top ?_ ?_ <;>
        · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    · exact (((Gpm_meas hr).comp measurable_snd).mul
        ((Gpz_meas hr).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun p => by
        simpa [Real.norm_eq_abs, Function.uncurry] using
          abs_mul_le_one (Gpm_abs hr p.2) (Gpz_abs hr (p.1 - p.2)))

/-- **the P-form of `J`** (ξ-units). In the units `s = ξ/a²` this reads `J = (a⁴/4)·F` with
  `F = ε²/2 + ∫₀^ε G(s)P(ε−s) + 2∫₀^ε g0(at)P(t)` of proof_a5_127_v2.md, §1. -/
theorem J_Pform (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) :
    J a μ q ρ = a ^ 2 / 8 + (1 / 4) * (∫ ξ in (0:ℝ)..a, Gpm (rd a μ q) ξ * Ppm (rd a μ q) (a - ξ))
      + (1 / 2) * ∫ ω in (0:ℝ)..a, hpm a μ ρ ω * Ppm (rd a μ q) ω := by
  rw [J_pm hμ hq hρ ha, int_Cpm (Col.rd ha hμ hq) (by linarith)]

end Asym
