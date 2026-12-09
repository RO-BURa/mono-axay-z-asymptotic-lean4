/-
  Asym.Ident — basic identities (PROOF_ASYMPTOTIC.md §2):
  (I1) two-colour cancellation  RR − BB = 2Q − ω,
  (I5) both orders: ω ≥ 2b ⇒ RR(ω) ≥ 2 ∫₀ᵇ r(ξ) r(ω−ξ),
  monotonicity / Lipschitz bounds for Q, and lower bounds for J from sub-intervals.
-/
import Asym.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a ω b : ℝ}

lemma ii_rev (hr : Col r) (ω u v : ℝ) : IntervalIntegrable (fun ξ => r (ω - ξ)) volume u v :=
  ii_of_bound (hr.meas.comp (measurable_const.sub measurable_id)) (fun _ => hr.abs_le _) u v

/-- **(I1)** two-colour cancellation: `RR − BB = 2Q − ω`. -/
theorem RR_sub_BB (hr : Col r) (ω : ℝ) : RR r ω - BB r ω = 2 * Q r ω - ω := by
  unfold BB RR Q
  have h1 : IntervalIntegrable (fun ξ => r ξ * r (ω - ξ)) volume 0 ω := ii_conv hr ω 0 ω
  have h2 : IntervalIntegrable (fun ξ => (1 - r ξ) * (1 - r (ω - ξ))) volume 0 ω :=
    ii_conv hr.compl ω 0 ω
  rw [← intervalIntegral.integral_sub h1 h2]
  have e : ∀ ξ, r ξ * r (ω - ξ) - (1 - r ξ) * (1 - r (ω - ξ)) = (r ξ + r (ω - ξ)) - 1 := by
    intro ξ; ring
  simp_rw [e]
  have hr1 : IntervalIntegrable r volume 0 ω := ii_col hr 0 ω
  have hr2 : IntervalIntegrable (fun ξ => r (ω - ξ)) volume 0 ω := ii_rev hr ω 0 ω
  rw [intervalIntegral.integral_sub (hr1.add hr2) intervalIntegrable_const,
    intervalIntegral.integral_add hr1 hr2, intervalIntegral.integral_comp_sub_left
      (fun x => r x)]
  simp only [sub_self, sub_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

lemma RR_ge (hr : Col r) (hω : 0 ≤ ω) : 2 * Q r ω - ω ≤ RR r ω := by
  have := RR_sub_BB hr ω; have := BB_nonneg hr hω; linarith

lemma BB_ge (hr : Col r) (hω : 0 ≤ ω) : ω - 2 * Q r ω ≤ BB r ω := by
  have := RR_sub_BB hr ω; have := RR_nonneg hr hω; linarith

/-- the half-red criterion: `Q ω ≤ ω/2 ⇒ min (RR, BB) = RR` -/
lemma min_eq_RR (hr : Col r) (h : 2 * Q r ω ≤ ω) : min (RR r ω) (BB r ω) = RR r ω := by
  apply min_eq_left; have := RR_sub_BB hr ω; linarith

/-! ## Q: increments -/

lemma Q_sub (hr : Col r) (u v : ℝ) : Q r v - Q r u = ∫ ξ in u..v, r ξ := by
  unfold Q
  rw [intervalIntegral.integral_interval_sub_left (ii_col hr 0 v) (ii_col hr 0 u)]

lemma Q_mono (hr : Col r) {u v : ℝ} (huv : u ≤ v) : Q r u ≤ Q r v := by
  have h := Q_sub hr u v
  have : 0 ≤ ∫ ξ in u..v, r ξ := intervalIntegral.integral_nonneg huv (fun _ _ => hr.nonneg _)
  linarith

lemma Q_lip (hr : Col r) {u v : ℝ} (huv : u ≤ v) : Q r v - Q r u ≤ v - u := by
  rw [Q_sub hr u v]
  have h : ∫ ξ in u..v, r ξ ≤ ∫ ξ in u..v, (1:ℝ) :=
    intervalIntegral.integral_mono_on huv (ii_col hr u v) intervalIntegrable_const
      (fun _ _ => hr.le_one _)
  simpa using h

/-- blue mass is nondecreasing: `u ≤ v ⇒ u − Q u ≤ v − Q v` -/
lemma blue_mono (hr : Col r) {u v : ℝ} (huv : u ≤ v) : u - Q r u ≤ v - Q r v := by
  have := Q_lip hr huv; linarith

lemma continuous_Q (hr : Col r) : Continuous (Q r) := by
  unfold Q
  exact intervalIntegral.continuous_primitive (fun u v => ii_col hr u v) 0

/-! ## (I5) both orders -/

lemma conv_tail (hr : Col r) (ω b : ℝ) :
    ∫ ξ in (ω - b)..ω, r ξ * r (ω - ξ) = ∫ ξ in (0:ℝ)..b, r ξ * r (ω - ξ) := by
  have h := intervalIntegral.integral_comp_sub_left (fun ξ => r ξ * r (ω - ξ))
    (a := 0) (b := b) ω
  simp only [sub_zero, sub_sub_cancel] at h
  rw [← h]
  congr 1; funext u; ring

/-- **(I5)** if `0 ≤ b` and `2b ≤ ω` then `RR(ω) ≥ 2 ∫₀ᵇ r(ξ) r(ω−ξ)`. -/
theorem RR_ge_two (hr : Col r) (_hb : 0 ≤ b) (hω : 2 * b ≤ ω) :
    2 * ∫ ξ in (0:ℝ)..b, r ξ * r (ω - ξ) ≤ RR r ω := by
  unfold RR
  have hi := ii_conv hr ω
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b ω),
    ← intervalIntegral.integral_add_adjacent_intervals (hi b (ω - b)) (hi (ω - b) ω),
    conv_tail hr ω b]
  have hmid : 0 ≤ ∫ ξ in b..(ω - b), r ξ * r (ω - ξ) :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => mul_nonneg (hr.nonneg _) (hr.nonneg _))
  linarith

/-! ## Lower bounds for J from sub-intervals -/

lemma J_split (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hva : v ≤ a) :
    J a μ q ρ = (∫ ω in (0:ℝ)..u, cost a μ ρ (rd a μ q) ω)
      + (∫ ω in u..v, cost a μ ρ (rd a μ q) ω) + ∫ ω in v..a, cost a μ ρ (rd a μ q) ω := by
  have hr := Col.rd ha hμ hq
  unfold J
  rw [intervalIntegral.integral_add_adjacent_intervals (ii_cost hμ hρ hr le_rfl hu)
      (ii_cost hμ hρ hr hu huv),
    intervalIntegral.integral_add_adjacent_intervals (ii_cost hμ hρ hr le_rfl (hu.trans huv))
      (ii_cost hμ hρ hr (hu.trans huv) hva)]

lemma int_cost_nonneg (hμ : Col μ) (hρ : Col ρ) (hr : Col r) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) : 0 ≤ ∫ ω in u..v, cost a μ ρ r ω :=
  intervalIntegral.integral_nonneg huv (fun _ hω => cost_nonneg hμ hρ hr (hu.trans hω.1))

/-- `J ≥ ∫ᵤᵛ g` whenever `g ≤ cost` on `[u,v] ⊆ [0,a]` -/
theorem J_ge (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hva : v ≤ a) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume u v)
    (hc : ∀ ω ∈ Icc u v, g ω ≤ cost a μ ρ (rd a μ q) ω) :
    ∫ ω in u..v, g ω ≤ J a μ q ρ := by
  have hr := Col.rd ha hμ hq
  rw [J_split hμ hq hρ ha hu huv hva]
  have h1 := int_cost_nonneg (a := a) hμ hρ hr le_rfl hu
  have h3 := int_cost_nonneg (a := a) hμ hρ hr (hu.trans huv) hva
  have h2 : ∫ ω in u..v, g ω ≤ ∫ ω in u..v, cost a μ ρ (rd a μ q) ω :=
    intervalIntegral.integral_mono_on huv hg (ii_cost hμ hρ hr hu huv) hc
  linarith

/-- two disjoint windows -/
theorem J_ge_two (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a)
    {u₁ v₁ u₂ v₂ : ℝ} (h0 : 0 ≤ u₁) (h1 : u₁ ≤ v₁) (h2 : v₁ ≤ u₂) (h3 : u₂ ≤ v₂) (h4 : v₂ ≤ a)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : IntervalIntegrable g₁ volume u₁ v₁)
    (hg₂ : IntervalIntegrable g₂ volume u₂ v₂)
    (hc₁ : ∀ ω ∈ Icc u₁ v₁, g₁ ω ≤ cost a μ ρ (rd a μ q) ω)
    (hc₂ : ∀ ω ∈ Icc u₂ v₂, g₂ ω ≤ cost a μ ρ (rd a μ q) ω) :
    (∫ ω in u₁..v₁, g₁ ω) + (∫ ω in u₂..v₂, g₂ ω) ≤ J a μ q ρ := by
  have hr := Col.rd ha hμ hq
  have hv₁ : 0 ≤ v₁ := h0.trans h1
  rw [J_split hμ hq hρ ha hv₁ (h2.trans h3) h4]
  have hA : ∫ ω in u₁..v₁, g₁ ω ≤ ∫ ω in (0:ℝ)..v₁, cost a μ ρ (rd a μ q) ω := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_cost hμ hρ hr le_rfl h0)
      (ii_cost hμ hρ hr h0 h1)]
    have := int_cost_nonneg (a := a) hμ hρ hr le_rfl h0
    have := intervalIntegral.integral_mono_on h1 hg₁ (ii_cost hμ hρ hr h0 h1) hc₁
    linarith
  have hB : ∫ ω in u₂..v₂, g₂ ω ≤ ∫ ω in v₁..v₂, cost a μ ρ (rd a μ q) ω := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_cost hμ hρ hr hv₁ h2)
      (ii_cost hμ hρ hr (hv₁.trans h2) h3)]
    have := int_cost_nonneg (a := a) hμ hρ hr hv₁ h2
    have := intervalIntegral.integral_mono_on h3 hg₂ (ii_cost hμ hρ hr (hv₁.trans h2) h3) hc₂
    linarith
  have := int_cost_nonneg (a := a) hμ hρ hr (h0.trans (h1.trans (h2.trans h3))) h4
  linarith

end Asym
