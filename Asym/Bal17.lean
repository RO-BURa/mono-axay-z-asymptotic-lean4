/-
  Asym.Bal17 — **Lemma R₂**: Lemma R (LemmaR.lean) with free windows.

  Multiples in `(α, β)` with `α ≤ β ≤ 2α` and `2β ≤ a`.  The red ones put weight on the coupled
  sums `ω = x/a ∈ [α/a, β/a]`, where we assume `RR ≥ θω`; the blue ones pair up into blue sums in
  `[2α, 2β]`, where we assume `RR ≥ (β − α)/a²`.  With `M`, `N` the red and blue mass of the
  multiples (`M + N = β − α`):

      J ≥ θα·M/a² + N²/a²,   hence   J ≥ min(θα(β − α − s), s²)/a²   for every s ≥ 0.

  Lemma R is the case `α = L/4`, `β = L/2`, `θ = 1/2`.  The new freedom (windows of constant
  size, any `θ > 0`) is what lowers the threshold of Theorem G4 (Bal20).
-/
import Asym.Bal16

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 4000000 in
/-- **Lemma R₂** (free windows) -/
theorem lemmaR2 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) {α β θ s : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hβ2 : β ≤ 2 * α) (hβa : 2 * β ≤ a) (hθ : 0 ≤ θ) (hs : 0 ≤ s)
    (hR1 : ∀ ω ∈ Icc (α / a) (β / a), θ * ω ≤ RR (rd a μ q) ω)
    (hR2 : ∀ ω ∈ Icc (2 * α) (2 * β), (β - α) / a ^ 2 ≤ RR (rd a μ q) ω) :
    min (θ * α * (β - α - s)) (s ^ 2) / a ^ 2 ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha hμ hq
  -- the indicator of blue multiples in the open interval (α, β)
  set νA : ℝ → ℝ := fun x => if α < x ∧ x < β then 1 - μ x else 0 with hνA
  have hνA_m : Measurable νA :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)) (measurable_const.sub hμ.meas) measurable_const
  have hνA0 : ∀ x, 0 ≤ νA x := by
    intro x; simp only [hνA]; split_ifs
    · linarith [hμ.le_one x]
    · exact le_rfl
  have hνA1 : ∀ x, νA x ≤ 1 := by
    intro x; simp only [hνA]; split_ifs
    · linarith [hμ.nonneg x]
    · norm_num
  have hνAc : Col νA := ⟨hνA_m, hνA0, hνA1⟩
  have hνA_le : ∀ x, νA x ≤ 1 - μ x := by
    intro x; simp only [hνA]; split_ifs
    · exact le_rfl
    · linarith [hμ.le_one x]
  have hνA_out1 : ∀ x, x ≤ α → νA x = 0 := by
    intro x hx; simp only [hνA]; rw [if_neg (by intro h; linarith [h.1])]
  have hνA_out2 : ∀ x, β ≤ x → νA x = 0 := by
    intro x hx; simp only [hνA]; rw [if_neg (by intro h; linarith [h.2])]
  set NA := ∫ x in α..β, (1 - μ x) with hNA
  set MA := ∫ x in α..β, μ x with hMA
  have hsum : MA + NA = β - α := by
    rw [hMA, hNA, ← intervalIntegral.integral_add (ii_col hμ _ _)
      (intervalIntegrable_const.sub (ii_col hμ _ _))]
    simp only [add_sub_cancel, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hNA_eq : ∫ x in α..β, νA x = NA := by
    rw [hNA]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton β).ae_notMem volume] with x hx hmem
    rw [Set.uIoc_of_le hαβ] at hmem
    have hne : x ≠ β := by simpa using hx
    simp only [hνA]; rw [if_pos ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩]
  -- window 1: the coupled sums ω ∈ [α/a, β/a]
  have hw1ab : α / a ≤ β / a := div_le_div_of_nonneg_right hαβ ha0.le
  have hw1b : β / a ≤ 1 := by rw [div_le_one ha0]; linarith
  set g₁ : ℝ → ℝ := fun ω => μ (a * ω) * (θ * ω) with hg₁
  have hg₁c : ∀ ω ∈ Icc (α / a) (β / a), g₁ ω ≤ cost a μ ρ r ω := by
    intro ω hω
    have hω0 : 0 ≤ ω := le_trans (by positivity) hω.1
    have hω1 : ω ≤ 1 := hω.2.trans hw1b
    have hRR := hR1 ω hω
    unfold cost; rw [if_pos hω1]
    have hm0 := hμ.nonneg (a * ω); have hm1 := hμ.le_one (a * ω)
    have hBB := BB_nonneg hr hω0
    have h1 : μ (a * ω) * (θ * ω) ≤ μ (a * ω) * RR r ω := mul_le_mul_of_nonneg_left hRR hm0
    have h2 : 0 ≤ (1 - μ (a * ω)) * BB r ω := mul_nonneg (by linarith) hBB
    simp only [hg₁]; linarith
  have hg₁i : ∀ u v, IntervalIntegrable g₁ volume u v := fun u v =>
    (ii_of_bound (hμ.meas.comp (measurable_const_mul a)) (fun x => hμ.abs_le _) u v).mul_continuousOn
      (continuous_const.mul continuous_id).continuousOn
  have hI1 : (θ * α / a ^ 2) * MA ≤ ∫ ω in (α / a)..(β / a), g₁ ω := by
    have hs := intervalIntegral.smul_integral_comp_mul_left (fun x => μ x * (θ * (x / a))) a
      (a := α / a) (b := β / a)
    have e1 : a * (α / a) = α := by field_simp
    have e2 : a * (β / a) = β := by field_simp
    have e3 : ∀ x, μ (a * x) * (θ * (a * x / a)) = g₁ x := by
      intro x; simp only [hg₁]; congr 2; field_simp
    simp only [e1, e2, e3, smul_eq_mul] at hs
    have hlow : ∫ x in α..β, μ x * (θ * (α / a)) ≤ ∫ x in α..β, μ x * (θ * (x / a)) := by
      apply intervalIntegral.integral_mono_on hαβ ((ii_col hμ _ _).mul_const _)
        ((ii_col hμ _ _).mul_continuousOn
          (continuous_const.mul (continuous_id.div_const a)).continuousOn)
      intro x hx
      apply mul_le_mul_of_nonneg_left _ (hμ.nonneg x)
      have hx1 : α ≤ x := hx.1
      have : α / a ≤ x / a := div_le_div_of_nonneg_right hx1 ha0.le
      exact mul_le_mul_of_nonneg_left this hθ
    rw [intervalIntegral.integral_mul_const] at hlow
    have e4 : (θ * α / a ^ 2) * MA = (1 / a) * (MA * (θ * (α / a))) := by
      field_simp
    rw [e4]
    have : ∫ ω in (α / a)..(β / a), g₁ ω = (1 / a) * ∫ x in α..β, μ x * (θ * (x / a)) := by
      rw [← hs]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  -- window 2: sums ω ∈ [2α, 2β]
  set g₂ : ℝ → ℝ := fun ω => (1 / a ^ 2) * ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) with hg₂
  have hconv_le : ∀ ω, 0 ≤ ω → ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) ≤ β - α := by
    intro ω hω
    by_cases hωL : ω ≤ α
    · have : ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro ξ hξ; rw [Set.uIcc_of_le hω] at hξ
        simp only; rw [hνA_out1 ξ (by linarith [hξ.2]), zero_mul]
      rw [this]; linarith
    · push_neg at hωL
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii_conv hνAc ω 0 α)
        (ii_conv hνAc ω α ω)]
      have h1 : ∫ ξ in (0:ℝ)..α, νA ξ * νA (ω - ξ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro ξ hξ; rw [Set.uIcc_of_le hα.le] at hξ
        simp only; rw [hνA_out1 ξ hξ.2, zero_mul]
      have h2 : ∫ ξ in α..ω, νA ξ * νA (ω - ξ) ≤ ∫ ξ in α..ω, νA ξ := by
        apply intervalIntegral.integral_mono_on hωL.le (ii_conv hνAc ω _ _) (ii_col hνAc _ _)
        intro ξ _; have := hνA0 ξ; have := hνA1 (ω - ξ); have := hνA0 (ω - ξ); nlinarith
      have h3 : ∫ ξ in α..ω, νA ξ ≤ β - α := by
        by_cases hω2 : ω ≤ β
        · have : ∫ ξ in α..ω, νA ξ ≤ ∫ ξ in α..ω, (1:ℝ) :=
            intervalIntegral.integral_mono_on hωL.le (ii_col hνAc _ _) intervalIntegrable_const
              (fun ξ _ => hνA1 ξ)
          simp at this; linarith
        · push_neg at hω2
          rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col hνAc α β)
            (ii_col hνAc β ω)]
          have : ∫ ξ in β..ω, νA ξ = 0 := by
            rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
            intro ξ hξ; rw [Set.uIcc_of_le hω2.le] at hξ; exact hνA_out2 ξ hξ.1
          have h4 : ∫ ξ in α..β, νA ξ ≤ ∫ ξ in α..β, (1:ℝ) :=
            intervalIntegral.integral_mono_on hαβ (ii_col hνAc _ _) intervalIntegrable_const
              (fun ξ _ => hνA1 ξ)
          simp at h4; linarith
      linarith
  have hg₂c : ∀ ω ∈ Icc (2 * α) (2 * β), g₂ ω ≤ cost a μ ρ r ω := by
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have hconv0 : 0 ≤ ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) :=
      intervalIntegral.integral_nonneg hω0 (fun ξ _ => mul_nonneg (hνA0 _) (hνA0 _))
    -- BB ≥ g₂
    have hBB : g₂ ω ≤ BB r ω := by
      simp only [hg₂]; unfold BB RR
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hω0 ((ii_conv hνAc ω 0 ω).const_mul _)
        (ii_conv hr.compl ω 0 ω)
      intro ξ _
      have k1 : νA ξ / a ≤ 1 - r ξ := le_trans (by gcongr; exact hνA_le ξ)
        (one_sub_rd_ge ha hμ hq ξ)
      have k2 : νA (ω - ξ) / a ≤ 1 - r (ω - ξ) := le_trans (by gcongr; exact hνA_le (ω - ξ))
        (one_sub_rd_ge ha hμ hq (ω - ξ))
      have e : 1 / a ^ 2 * (νA ξ * νA (ω - ξ)) = (νA ξ / a) * (νA (ω - ξ) / a) := by
        field_simp
      rw [e]
      exact mul_le_mul k1 k2 (by have := hνA0 (ω - ξ); positivity) (by linarith [hr.le_one ξ])
    -- RR ≥ g₂
    have hRR : g₂ ω ≤ RR r ω := by
      have hc := hconv_le ω hω0
      have h2 : g₂ ω ≤ (β - α) / a ^ 2 := by
        simp only [hg₂]
        have h3 : (1 / a ^ 2) * ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) ≤ (1 / a ^ 2) * (β - α) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        have e : (1 / a ^ 2) * (β - α) = (β - α) / a ^ 2 := by ring
        linarith
      exact h2.trans (hR2 ω hω)
    exact le_trans (le_min hRR hBB) (cost_ge_min hμ hρ ω)
  have hg₂i : IntervalIntegrable g₂ volume (2 * α) (2 * β) := by
    refine ii_of_bound_on ?_ (by linarith) (C := β - α) (fun ω hω => ?_)
    · exact (measurable_pint (F := fun ξ ω => νA ξ * νA (ω - ξ))
        ((hνA_m.comp measurable_snd).mul (hνA_m.comp (measurable_fst.sub measurable_snd)))).const_mul _
    · have hω0 : 0 ≤ ω := by linarith [hω.1]
      have hconv0 : 0 ≤ ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) :=
        intervalIntegral.integral_nonneg hω0 (fun ξ _ => mul_nonneg (hνA0 _) (hνA0 _))
      have hc := hconv_le ω hω0
      have : 1 / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      simp only [hg₂]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
  have hI2 : NA ^ 2 / a ^ 2 ≤ ∫ ω in (2 * α)..(2 * β), g₂ ω := by
    -- restrict the inner integral to (α, β), then Fubini
    have hA : ∀ ω ∈ uIcc (2 * α) (2 * β),
        g₂ ω = (1 / a ^ 2) * ∫ ξ in α..β, νA ξ * νA (ω - ξ) := by
      intro ω hω
      rw [Set.uIcc_of_le (by linarith)] at hω
      simp only [hg₂]; congr 1
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii_conv hνAc ω 0 α)
          (ii_conv hνAc ω α ω),
        ← intervalIntegral.integral_add_adjacent_intervals (ii_conv hνAc ω α β)
          (ii_conv hνAc ω β ω)]
      have h1 : ∫ ξ in (0:ℝ)..α, νA ξ * νA (ω - ξ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro ξ hξ; rw [Set.uIcc_of_le hα.le] at hξ
        simp only; rw [hνA_out1 ξ hξ.2, zero_mul]
      have h3 : ∫ ξ in β..ω, νA ξ * νA (ω - ξ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro ξ hξ; rw [Set.uIcc_of_le (by linarith [hω.1])] at hξ
        simp only; rw [hνA_out2 ξ hξ.1, zero_mul]
      rw [h1, h3]; ring
    rw [intervalIntegral.integral_congr hA, intervalIntegral.integral_const_mul,
      intervalIntegral_intervalIntegral_swap]
    · have hin : ∀ ξ ∈ uIcc α β, ∫ ω in (2 * α)..(2 * β), νA ξ * νA (ω - ξ) = νA ξ * NA := by
        intro ξ hξ
        rw [Set.uIcc_of_le hαβ] at hξ
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
          (fun u => νA u) ξ]
        congr 1
        rw [← hNA_eq,
          ← intervalIntegral.integral_add_adjacent_intervals (ii_col hνAc (2 * α - ξ) α)
            (ii_col hνAc α (2 * β - ξ)),
          ← intervalIntegral.integral_add_adjacent_intervals (ii_col hνAc α β)
            (ii_col hνAc β (2 * β - ξ))]
        have z1 : ∫ u in (2 * α - ξ)..α, νA u = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
          intro u hu; rw [Set.uIcc_of_le (by linarith [hξ.1])] at hu
          exact hνA_out1 u hu.2
        have z2 : ∫ u in β..(2 * β - ξ), νA u = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
          intro u hu; rw [Set.uIcc_of_le (by linarith [hξ.2])] at hu
          exact hνA_out2 u hu.1
        rw [z1, z2]; ring
      rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_mul_const, hNA_eq]
      rw [div_eq_mul_inv, one_div]; nlinarith [sq_nonneg NA]
    · refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
      · rw [Measure.volume_eq_prod, Measure.prod_prod]
        refine ENNReal.mul_ne_top ?_ ?_ <;>
          · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      · exact ((hνA_m.comp measurable_snd).mul
          (hνA_m.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall (fun p => by
          simpa [Real.norm_eq_abs, Function.uncurry] using
            abs_mul_le_one (hνAc.abs_le p.2) (hνAc.abs_le (p.1 - p.2)))
  -- assemble
  have hβa2 : β / a ≤ 2 * α := by
    rw [div_le_iff₀ ha0]; nlinarith
  have hJ := J_ge_two hμ hq hρ ha (u₁ := α / a) (v₁ := β / a) (u₂ := 2 * α) (v₂ := 2 * β)
    (by positivity) hw1ab hβa2 (by linarith) hβa (hg₁i _ _) hg₂i hg₁c hg₂c
  have hNA0 : 0 ≤ NA := intervalIntegral.integral_nonneg hαβ
    (fun x _ => by linarith [hμ.le_one x])
  have hMA0 : 0 ≤ MA := intervalIntegral.integral_nonneg hαβ (fun x _ => hμ.nonneg x)
  have hfin : min (θ * α * (β - α - s)) (s ^ 2) / a ^ 2
      ≤ (θ * α / a ^ 2) * MA + NA ^ 2 / a ^ 2 := by
    have ha2 : 0 < a ^ 2 := by positivity
    have e : (θ * α / a ^ 2) * MA + NA ^ 2 / a ^ 2 = (θ * α * MA + NA ^ 2) / a ^ 2 := by ring
    rw [e]
    apply div_le_div_of_nonneg_right _ ha2.le
    have hθα : 0 ≤ θ * α := mul_nonneg hθ hα.le
    rcases le_total s NA with h | h
    · have h1 : s ^ 2 ≤ NA ^ 2 := pow_le_pow_left₀ hs h 2
      have h2 := min_le_right (θ * α * (β - α - s)) (s ^ 2)
      nlinarith [mul_nonneg hθα hMA0]
    · have h1 : β - α - s ≤ MA := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hθα
      have h3 := min_le_left (θ * α * (β - α - s)) (s ^ 2)
      nlinarith [sq_nonneg NA]
  linarith

end Asym
