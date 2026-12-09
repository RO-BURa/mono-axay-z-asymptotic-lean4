/-
  Asym.Kernel — tools for Lemma C (PROOF_ASYMPTOTIC.md §4):
  the outer blue-pair kernel `Gk`, its two iterated integrals and Fubini,
  and the pointwise lower bounds for the cost on the tiny window and on the middle window.
-/
import Asym.Ident

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-- outer blue pairs `(ζ, ω−ζ)` with `ζ < ω − B` -/
def Gk (r : ℝ → ℝ) (B ω ζ : ℝ) : ℝ := if ζ < ω - B then (1 - r ζ) * (1 - r (ω - ζ)) else 0

lemma Gk_meas (hr : Col r) (B : ℝ) : Measurable (fun p : ℝ × ℝ => Gk r B p.1 p.2) := by
  unfold Gk
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_snd (measurable_fst.sub measurable_const)
  · exact (measurable_const.sub (hr.meas.comp measurable_snd)).mul
      (measurable_const.sub (hr.meas.comp (measurable_fst.sub measurable_snd)))

lemma Gk_abs (hr : Col r) (B ω ζ : ℝ) : |Gk r B ω ζ| ≤ 1 := by
  unfold Gk; split_ifs
  · exact abs_mul_le_one (by simpa using hr.compl.abs_le ζ) (by simpa using hr.compl.abs_le (ω - ζ))
  · simp

lemma Gk_nonneg (hr : Col r) (B ω ζ : ℝ) : 0 ≤ Gk r B ω ζ := by
  unfold Gk; split_ifs
  · exact mul_nonneg (by linarith [hr.le_one ζ]) (by linarith [hr.le_one (ω - ζ)])
  · exact le_rfl

lemma ii_Gk_ζ (hr : Col r) (B ω u v : ℝ) : IntervalIntegrable (fun ζ => Gk r B ω ζ) volume u v :=
  ii_of_bound ((Gk_meas hr B).comp (measurable_const.prodMk measurable_id)) (fun ζ => Gk_abs hr B ω ζ) u v

lemma ii_Gk_ω (hr : Col r) (B ζ u v : ℝ) : IntervalIntegrable (fun ω => Gk r B ω ζ) volume u v :=
  ii_of_bound ((Gk_meas hr B).comp (measurable_id.prodMk measurable_const)) (fun ω => Gk_abs hr B ω ζ) u v

/-- integrating the kernel in `ζ` gives the outer blue pairs of the sum `ω` -/
lemma Gk_int_left (hr : Col r) {B Bp ω : ℝ} (h0 : B ≤ ω) (h1 : ω - B ≤ Bp) :
    ∫ ζ in (0:ℝ)..Bp, Gk r B ω ζ = ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_Gk_ζ hr B ω 0 (ω - B))
    (ii_Gk_ζ hr B ω (ω - B) Bp)]
  have hz : ∫ ζ in (ω - B)..Bp, Gk r B ω ζ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro ζ hζ
    rw [Set.uIcc_of_le h1] at hζ
    simp only [Gk]; rw [if_neg (by linarith [hζ.1])]
  rw [hz, add_zero]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(Set.countable_singleton (ω - B)).ae_notMem volume] with ζ hζ hmem
  rw [Set.uIoc_of_le (by linarith)] at hmem
  have hne : ζ ≠ ω - B := by simpa using hζ
  have hlt : ζ < ω - B := lt_of_le_of_ne hmem.2 hne
  simp only [Gk, if_pos hlt]

/-- integrating the kernel in `ω` -/
lemma Gk_int_right (hr : Col r) {B C ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : B + ζ ≤ C) :
    ∫ ω in B..C, Gk r B ω ζ = (1 - r ζ) * ∫ u in B..(C - ζ), (1 - r u) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_Gk_ω hr B ζ B (B + ζ))
    (ii_Gk_ω hr B ζ (B + ζ) C)]
  have hz : ∫ ω in B..(B + ζ), Gk r B ω ζ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro ω hω
    rw [Set.uIcc_of_le (by linarith)] at hω
    simp only [Gk]; rw [if_neg (by linarith [hω.2])]
  rw [hz, zero_add]
  have e1 : ∫ ω in (B + ζ)..C, Gk r B ω ζ = ∫ ω in (B + ζ)..C, (1 - r ζ) * (1 - r (ω - ζ)) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun ω hω => ?_)
    rw [Set.uIoc_of_le h1] at hω
    simp only [Gk]; rw [if_pos (by linarith [hω.1])]
  rw [e1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun u => 1 - r u) ζ]
  congr 2; ring

/-- Fubini for the kernel on a rectangle -/
lemma Gk_swap (hr : Col r) (B C Bp : ℝ) :
    ∫ ω in B..C, ∫ ζ in (0:ℝ)..Bp, Gk r B ω ζ = ∫ ζ in (0:ℝ)..Bp, ∫ ω in B..C, Gk r B ω ζ := by
  apply intervalIntegral_intervalIntegral_swap
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ ?_ <;>
      · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · exact (Gk_meas hr B).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun p => by
      simpa [Real.norm_eq_abs, Function.uncurry] using Gk_abs hr B p.1 p.2)

lemma measurable_int_Gk (hr : Col r) (B Bp : ℝ) :
    Measurable (fun ω => ∫ ζ in (0:ℝ)..Bp, Gk r B ω ζ) := by
  have hF : Measurable (fun p : ℝ × ℝ => Gk r B p.1 p.2) := Gk_meas hr B
  have h1 := measurable_setIntegral_Ioc (F := fun ζ ω => Gk r B ω ζ)
    (by simpa using hF) (fun _ => (0:ℝ)) (fun _ => Bp) measurable_const measurable_const
  have h2 := measurable_setIntegral_Ioc (F := fun ζ ω => Gk r B ω ζ)
    (by simpa using hF) (fun _ => Bp) (fun _ => (0:ℝ)) measurable_const measurable_const
  exact h1.sub h2

lemma abs_int_Gk_le (hr : Col r) (B ω : ℝ) {Bp : ℝ} (hBp : 0 ≤ Bp) :
    |∫ ζ in (0:ℝ)..Bp, Gk r B ω ζ| ≤ Bp := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Bp) (C := 1)
    (f := fun ζ => Gk r B ω ζ) (fun ζ _ => by simpa [Real.norm_eq_abs] using Gk_abs hr B ω ζ)
  simpa [Real.norm_eq_abs, abs_of_nonneg hBp] using h

/-! ## Pointwise lower bounds for the cost -/

/-- tiny window: `ω ∈ [0, τ] ⊆ [0, 1]` -/
lemma cost_ge_tiny (hμ : Col μ) (hρ : Col ρ) (hr : Col r) {τ ω : ℝ}
    (hτ1 : τ ≤ 1) (hω0 : 0 ≤ ω) (hωτ : ω ≤ τ) :
    μ (a * ω) * ω - 2 * (τ - Q r τ) ≤ cost a μ ρ r ω := by
  have hω1 : ω ≤ 1 := hωτ.trans hτ1
  unfold cost; rw [if_pos hω1]
  have hm0 := hμ.nonneg (a * ω); have hm1 := hμ.le_one (a * ω)
  have hBB := BB_nonneg hr hω0
  have hRR := RR_ge hr hω0
  have hbl := blue_mono hr hωτ
  have hbl0 : 0 ≤ τ - Q r τ := by have := Q_le hr (hω0.trans hωτ); linarith
  have h1 : 0 ≤ (1 - μ (a * ω)) * BB r ω := mul_nonneg (by linarith) hBB
  have h2 : μ (a * ω) * (ω - 2 * (τ - Q r τ)) ≤ μ (a * ω) * RR r ω :=
    mul_le_mul_of_nonneg_left (by linarith) hm0
  nlinarith

/-- middle window: `ω ∈ [B, 2B − 4e]` (Lemma C, step C3) -/
lemma cost_ge_outer (hμ : Col μ) (hρ : Col ρ) (hr : Col r) {B e ω : ℝ}
    (hB : 0 ≤ B) (he1 : B - Q r B ≤ e) (hω1 : B ≤ ω) (hω2 : ω ≤ 2 * B - 4 * e) :
    2 * ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ)) ≤ cost a μ ρ r ω := by
  have hωB : 0 ≤ ω - B := by linarith
  have he0 : 0 ≤ e := by have := Q_le hr hB; linarith
  have hω0 : 0 ≤ ω := hB.trans hω1
  -- the outer pairs are few: ≤ 2e
  have hout : ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ)) ≤ e := by
    have h1 : ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ))
        ≤ ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) :=
      intervalIntegral.integral_mono_on hωB (ii_conv hr.compl ω 0 (ω - B))
        ((intervalIntegrable_const).sub (ii_col hr 0 (ω - B)))
        (fun ζ _ => by
          have := hr.nonneg ζ; have := hr.le_one ζ; have := hr.nonneg (ω - ζ)
          nlinarith)
    have h2 : ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) = (ω - B) - Q r (ω - B) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr 0 (ω - B))]
      simp [Q]
    have h3 := blue_mono hr (show ω - B ≤ B by linarith)
    linarith
  have hBBo : 2 * ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ)) ≤ BB r ω :=
    RR_ge_two hr.compl hωB (by linarith)
  have hRR : 2 * e ≤ RR r ω := by
    have h1 := RR_ge hr hω0
    have h2 := Q_mono hr hω1
    linarith
  exact le_trans (le_min (by linarith) hBBo) (cost_ge_min hμ hρ ω)

end Asym
