/-
  Asym.Upper — the matching upper bound and the limit in the continuum model.

  The colouring "first half red":  μ = q = 1[ξ ≤ 1/2]  (multiples and non-multiples alike),
  large sums ω > 1 red, has  J = 1/(8a²):  blue pairs never sum below 1, red pairs never sum
  above 1, so only the coupled red sums ω ≤ 1/(2a) are monochromatic, and RR(ω) = ω there.

  With `asymptotic_rate` this gives, for a ≥ 65536,
        1 − 800/a  ≤  8a² · J_min(a)  ≤  1,      hence   lim_{a→∞} 8a² J_min(a) = 1.
-/
import Asym.LemmaS3

open MeasureTheory Set

noncomputable section

namespace Asym

/-- red on `(−∞, 1/2]`, blue after -/
def half (x : ℝ) : ℝ := if x ≤ 1 / 2 then 1 else 0

lemma Col_half : Col half := by
  refine ⟨Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const, fun x => ?_, fun x => ?_⟩
  · unfold half; split_ifs <;> norm_num
  · unfold half; split_ifs <;> norm_num

lemma Col_one : Col (fun _ : ℝ => (1:ℝ)) :=
  ⟨measurable_const, fun _ => zero_le_one, fun _ => le_rfl⟩

/-- two blue summands are both `> 1/2`: no blue pair sums to `ω ≤ 1` -/
lemma BB_half {ω : ℝ} (hω : ω ≤ 1) : BB half ω = 0 := by
  unfold BB RR
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
  · simp
  intro ξ _
  simp only [half]
  split_ifs with h1 h2 <;> first | (exfalso; linarith) | norm_num

/-- two red summands are both `≤ 1/2`: no red pair sums to `ω > 1` -/
lemma RR_half {ω : ℝ} (hω : 1 < ω) : RR half ω = 0 := by
  unfold RR
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
  · simp
  intro ξ _
  simp only [half]
  split_ifs with h1 h2 <;> first | (exfalso; linarith) | norm_num

lemma cost_half {a : ℝ} (ha : 1 ≤ a) {ω : ℝ} (hω0 : 0 ≤ ω) :
    cost a half (fun _ => 1) half ω ≤ if ω ≤ 1 / (2 * a) then ω else 0 := by
  have ha0 : 0 < a := by linarith
  have hc : 1 / (2 * a) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  unfold cost
  by_cases h1 : ω ≤ 1
  · rw [if_pos h1, BB_half h1, mul_zero, add_zero]
    by_cases h2 : ω ≤ 1 / (2 * a)
    · rw [if_pos h2]
      have e : half (a * ω) = 1 := by
        unfold half; rw [if_pos]
        rw [le_div_iff₀ (by positivity)] at h2; linarith
      rw [e, one_mul]; exact RR_le Col_half hω0
    · rw [if_neg h2]
      have e : half (a * ω) = 0 := by
        unfold half; rw [if_neg]
        intro h; apply h2; rw [le_div_iff₀ (by positivity)]; linarith
      rw [e, zero_mul]
  · have h1' : 1 < ω := not_le.mp h1
    rw [if_neg h1, if_neg (show ¬ ω ≤ 1 / (2 * a) by intro h; linarith), RR_half h1']
    simp

/-- **the upper bound**: `J(first half red) ≤ 1/(8a²)` -/
theorem J_half {a : ℝ} (ha : 1 ≤ a) : J a half half (fun _ => 1) ≤ 1 / (8 * a ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hr : rd a half half = half := by funext x; unfold rd; ring
  have hc0 : (0:ℝ) ≤ 1 / (2 * a) := by positivity
  have hc1 : 1 / (2 * a) ≤ a := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  unfold J; rw [hr]
  have hi : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      IntervalIntegrable (cost a half (fun _ => 1) half) volume u v :=
    fun u v hu huv => ii_cost Col_half Col_one Col_half hu huv
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / (2 * a)) le_rfl hc0)
    (hi (1 / (2 * a)) a hc0 hc1)]
  have h1 : ∫ ω in (0:ℝ)..(1 / (2 * a)), cost a half (fun _ => 1) half ω
      ≤ (1 / (2 * a)) ^ 2 / 2 := by
    have h := intervalIntegral.integral_mono_on hc0 (hi 0 (1 / (2 * a)) le_rfl hc0)
      intervalIntegral.intervalIntegrable_id
      (fun ω hω => by have := cost_half ha hω.1; rwa [if_pos hω.2] at this)
    rw [integral_id] at h; linarith
  have h2 : ∫ ω in (1 / (2 * a))..a, cost a half (fun _ => 1) half ω = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun ω hω => ?_)
    rw [Set.uIoc_of_le hc1] at hω
    have h := cost_half ha (show 0 ≤ ω by linarith [hω.1])
    rw [if_neg (not_le.mpr hω.1)] at h
    exact le_antisymm h (cost_nonneg Col_half Col_one Col_half (by linarith [hω.1]))
  rw [h2, add_zero]
  have e : (1 / (2 * a)) ^ 2 / 2 = 1 / (8 * a ^ 2) := by field_simp; ring
  linarith

/-! ## The limit -/

/-- `J_min(a)`: the infimum of `J` over all colourings -/
def Jmin (a : ℝ) : ℝ := sInf {x | ∃ μ q ρ : ℝ → ℝ, Col μ ∧ Col q ∧ Col ρ ∧ x = J a μ q ρ}

/-- **two-sided bound**: `(1 − 800/a)/(8a²) ≤ J_min(a) ≤ 1/(8a²)` for `a ≥ 65536` -/
theorem Jmin_bounds {a : ℝ} (ha : 65536 ≤ a) :
    (1 - 800 / a) / (8 * a ^ 2) ≤ Jmin a ∧ Jmin a ≤ 1 / (8 * a ^ 2) := by
  have hne : {x | ∃ μ q ρ : ℝ → ℝ, Col μ ∧ Col q ∧ Col ρ ∧ x = J a μ q ρ}.Nonempty :=
    ⟨_, half, half, fun _ => 1, Col_half, Col_half, Col_one, rfl⟩
  constructor
  · apply le_csInf hne
    rintro x ⟨μ, q, ρ, hμ, hq, hρ, rfl⟩
    exact asymptotic_rate ha hμ hq hρ
  · have hbdd : BddBelow {x | ∃ μ q ρ : ℝ → ℝ, Col μ ∧ Col q ∧ Col ρ ∧ x = J a μ q ρ} :=
      ⟨0, by rintro x ⟨μ, q, ρ, hμ, hq, hρ, rfl⟩; exact J_nonneg hμ hq hρ (by linarith)⟩
    exact le_trans (csInf_le hbdd ⟨half, half, fun _ => 1, Col_half, Col_half, Col_one, rfl⟩)
      (J_half (by linarith))

/-- **The asymptotic theorem in the continuum model**:  `8a² · J_min(a) → 1`  as `a → ∞`. -/
theorem Jmin_limit : Filter.Tendsto (fun a => 8 * a ^ 2 * Jmin a) Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun a : ℝ => 1 - 800 / a) Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (800:ℝ))).div_atTop Filter.tendsto_id
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [Filter.eventually_ge_atTop 65536] with a ha
    have h := (Jmin_bounds ha).1
    have ha0 : 0 < 8 * a ^ 2 := by positivity
    rw [div_le_iff₀ ha0] at h; linarith
  · filter_upwards [Filter.eventually_ge_atTop 65536] with a ha
    have h := (Jmin_bounds ha).2
    have ha0 : 0 < 8 * a ^ 2 := by positivity
    rw [le_div_iff₀ ha0] at h; linarith

end Asym
