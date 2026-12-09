/-
  Asym.LemmaR — **Lemma R** (PROOF_ASYMPTOTIC.md §6): "red on a long initial segment" is expensive.

  If a ≥ 64, L ∈ [a/16, a/8], Blue_q[0,L] ≤ L/32 and Blue_q[0,1/16] ≤ 1/1024, then J ≥ L²/(64a²).
  Multiples in A = [L/4, L/2]: the red ones make the tiny coupled sums ζ/a red (RR ≈ ζ/a),
  the blue ones pair up into blue sums in [L/2, L] where RR ≈ ω is large.
-/
import Asym.LemmaH

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ : ℝ → ℝ} {a : ℝ}

/-- blue mass of `r` is at most `ω/a` plus blue mass of `q` -/
lemma blue_rd_le (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) {ω : ℝ} (hω : 0 ≤ ω) :
    ω - Q (rd a μ q) ω ≤ ω / a + (ω - Q q ω) := by
  have ha0 : 0 < a := by linarith
  have hr := Col.rd ha hμ hq
  have e1 : ω - Q (rd a μ q) ω = ∫ ξ in (0:ℝ)..ω, (1 - rd a μ q ξ) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr 0 ω),
      intervalIntegral.integral_const]; simp [Q]
  have e2 : ω / a + (ω - Q q ω) = ∫ ξ in (0:ℝ)..ω, (1 / a + (1 - q ξ)) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
        (intervalIntegrable_const.sub (ii_col hq 0 ω)),
      intervalIntegral.integral_sub intervalIntegrable_const (ii_col hq 0 ω),
      intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp [Q]; ring
  rw [e1, e2]
  apply intervalIntegral.integral_mono_on hω (intervalIntegrable_const.sub (ii_col hr 0 ω))
    (intervalIntegrable_const.add (intervalIntegrable_const.sub (ii_col hq 0 ω)))
  intro ξ _
  unfold rd
  have h1 := hμ.nonneg ξ; have h2 := hq.le_one ξ; have h3 := hq.nonneg ξ
  have h4 : 0 ≤ μ ξ / a := by positivity
  have h5 : q ξ / a ≤ 1 / a := by gcongr
  have e : (1 - 1 / a) * q ξ = q ξ - q ξ / a := by ring
  linarith

set_option maxHeartbeats 4000000 in
theorem lemmaR (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 64 ≤ a) {L : ℝ}
    (hL1 : a / 16 ≤ L) (hL2 : L ≤ a / 8)
    (hblL : L - Q q L ≤ L / 32) (hbl16 : 1 / 16 - Q q (1 / 16) ≤ 1 / 1024) :
    L ^ 2 / (64 * a ^ 2) ≤ J a μ q ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  have hL0 : 0 < L := by linarith
  -- the indicator of blue multiples in the open interval (L/4, L/2)
  set νA : ℝ → ℝ := fun x => if L / 4 < x ∧ x < L / 2 then 1 - μ x else 0 with hνA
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
  have hνA_out1 : ∀ x, x ≤ L / 4 → νA x = 0 := by
    intro x hx; simp only [hνA]; rw [if_neg (by intro h; linarith [h.1])]
  have hνA_out2 : ∀ x, L / 2 ≤ x → νA x = 0 := by
    intro x hx; simp only [hνA]; rw [if_neg (by intro h; linarith [h.2])]
  set NA := ∫ x in (L / 4)..(L / 2), (1 - μ x) with hNA
  set MA := ∫ x in (L / 4)..(L / 2), μ x with hMA
  have hsum : MA + NA = L / 4 := by
    rw [hMA, hNA, ← intervalIntegral.integral_add (ii_col hμ _ _)
      (intervalIntegrable_const.sub (ii_col hμ _ _))]
    simp only [add_sub_cancel, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  have hNA_eq : ∫ x in (L / 4)..(L / 2), νA x = NA := by
    rw [hNA]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (L / 2)).ae_notMem volume] with x hx hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hne : x ≠ L / 2 := by simpa using hx
    simp only [hνA]; rw [if_pos ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩]
  -- window 1: tiny coupled sums ω ∈ [L/(4a), L/(2a)]
  have hw1a : 1 / 64 ≤ L / (4 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hw1b : L / (2 * a) ≤ 1 / 16 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hw1ab : L / (4 * a) ≤ L / (2 * a) := by
    apply div_le_div_of_nonneg_left hL0.le (by positivity); linarith
  set g₁ : ℝ → ℝ := fun ω => μ (a * ω) * (ω / 2) with hg₁
  have hg₁c : ∀ ω ∈ Icc (L / (4 * a)) (L / (2 * a)), g₁ ω ≤ cost a μ ρ r ω := by
    intro ω hω
    have hω0 : 0 ≤ ω := by linarith [hω.1]
    have hω1 : ω ≤ 1 := by linarith [hω.2]
    have hbl := blue_rd_le ha1 hμ hq hω0
    have hbq := blue_mono hq (show ω ≤ 1 / 16 by linarith [hω.2])
    have hRR : ω / 2 ≤ RR r ω := by
      have := RR_ge hr hω0
      have : ω / a ≤ ω / 64 := by gcongr
      linarith [hω.1]
    unfold cost; rw [if_pos hω1]
    have hm0 := hμ.nonneg (a * ω); have hm1 := hμ.le_one (a * ω)
    have hBB := BB_nonneg hr hω0
    have h1 : μ (a * ω) * (ω / 2) ≤ μ (a * ω) * RR r ω := mul_le_mul_of_nonneg_left hRR hm0
    have h2 : 0 ≤ (1 - μ (a * ω)) * BB r ω := mul_nonneg (by linarith) hBB
    simp only [hg₁]; linarith
  have hg₁i : ∀ u v, IntervalIntegrable g₁ volume u v := fun u v =>
    (ii_of_bound (hμ.meas.comp (measurable_const_mul a)) (fun x => hμ.abs_le _) u v).mul_continuousOn
      (continuous_id.div_const 2).continuousOn
  have hI1 : (L / (8 * a ^ 2)) * MA ≤ ∫ ω in (L / (4 * a))..(L / (2 * a)), g₁ ω := by
    have hs := intervalIntegral.smul_integral_comp_mul_left (fun x => μ x * (x / a / 2)) a
      (a := L / (4 * a)) (b := L / (2 * a))
    have e1 : a * (L / (4 * a)) = L / 4 := by field_simp
    have e2 : a * (L / (2 * a)) = L / 2 := by field_simp
    have e3 : ∀ x, μ (a * x) * (a * x / a / 2) = g₁ x := by
      intro x; simp only [hg₁]; congr 1; field_simp
    simp only [e1, e2, e3, smul_eq_mul] at hs
    have hlow : ∫ x in (L / 4)..(L / 2), μ x * ((L / 4) / a / 2)
        ≤ ∫ x in (L / 4)..(L / 2), μ x * (x / a / 2) := by
      apply intervalIntegral.integral_mono_on (by linarith) ((ii_col hμ _ _).mul_const _)
        ((ii_col hμ _ _).mul_continuousOn ((continuous_id.div_const a).div_const 2).continuousOn)
      intro x hx
      apply mul_le_mul_of_nonneg_left _ (hμ.nonneg x)
      show L / 4 / a / 2 ≤ x / a / 2
      have hx1 : L / 4 ≤ x := hx.1
      gcongr
    rw [intervalIntegral.integral_mul_const] at hlow
    have e4 : (L / (8 * a ^ 2)) * MA = (1 / a) * (MA * (L / 4 / a / 2)) := by
      field_simp; ring
    rw [e4]
    have : ∫ ω in (L / (4 * a))..(L / (2 * a)), g₁ ω = (1 / a) * ∫ x in (L / 4)..(L / 2), μ x * (x / a / 2) := by
      rw [← hs]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  -- window 2: sums ω ∈ [L/2, L]
  set g₂ : ℝ → ℝ := fun ω => (1 / a ^ 2) * ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) with hg₂
  have hconv_le : ∀ ω, 0 ≤ ω → ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) ≤ L / 4 := by
    intro ω hω
    by_cases hωL : ω ≤ L / 4
    · have : ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro ξ hξ; rw [Set.uIcc_of_le hω] at hξ
        simp only; rw [hνA_out1 ξ (by linarith [hξ.2]), zero_mul]
      rw [this]; linarith
    · push_neg at hωL
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii_conv hνAc ω 0 (L / 4))
        (ii_conv hνAc ω (L / 4) ω)]
      have h1 : ∫ ξ in (0:ℝ)..(L / 4), νA ξ * νA (ω - ξ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro ξ hξ; rw [Set.uIcc_of_le (by linarith)] at hξ
        simp only; rw [hνA_out1 ξ hξ.2, zero_mul]
      have h2 : ∫ ξ in (L / 4)..ω, νA ξ * νA (ω - ξ) ≤ ∫ ξ in (L / 4)..ω, νA ξ := by
        apply intervalIntegral.integral_mono_on hωL.le (ii_conv hνAc ω _ _) (ii_col hνAc _ _)
        intro ξ _; have := hνA0 ξ; have := hνA1 (ω - ξ); have := hνA0 (ω - ξ); nlinarith
      have h3 : ∫ ξ in (L / 4)..ω, νA ξ ≤ L / 4 := by
        by_cases hω2 : ω ≤ L / 2
        · have : ∫ ξ in (L / 4)..ω, νA ξ ≤ ∫ ξ in (L / 4)..ω, (1:ℝ) :=
            intervalIntegral.integral_mono_on hωL.le (ii_col hνAc _ _) intervalIntegrable_const
              (fun ξ _ => hνA1 ξ)
          simp at this; linarith
        · push_neg at hω2
          rw [← intervalIntegral.integral_add_adjacent_intervals (ii_col hνAc (L / 4) (L / 2))
            (ii_col hνAc (L / 2) ω)]
          have : ∫ ξ in (L / 2)..ω, νA ξ = 0 := by
            rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
            intro ξ hξ; rw [Set.uIcc_of_le hω2.le] at hξ; exact hνA_out2 ξ hξ.1
          have h4 : ∫ ξ in (L / 4)..(L / 2), νA ξ ≤ ∫ ξ in (L / 4)..(L / 2), (1:ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (ii_col hνAc _ _) intervalIntegrable_const
              (fun ξ _ => hνA1 ξ)
          simp at h4; linarith
      linarith
  have hg₂c : ∀ ω ∈ Icc (L / 2) L, g₂ ω ≤ cost a μ ρ r ω := by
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
        (one_sub_rd_ge ha1 hμ hq ξ)
      have k2 : νA (ω - ξ) / a ≤ 1 - r (ω - ξ) := le_trans (by gcongr; exact hνA_le (ω - ξ))
        (one_sub_rd_ge ha1 hμ hq (ω - ξ))
      have e : 1 / a ^ 2 * (νA ξ * νA (ω - ξ)) = (νA ξ / a) * (νA (ω - ξ) / a) := by
        field_simp
      rw [e]
      exact mul_le_mul k1 k2 (by have := hνA0 (ω - ξ); positivity) (by linarith [hr.le_one ξ])
    -- RR ≥ g₂
    have hRR : g₂ ω ≤ RR r ω := by
      have hbl := blue_rd_le ha1 hμ hq hω0
      have hbq := blue_mono hq hω.2
      have h1 := RR_ge hr hω0
      have : ω / a ≤ ω / 64 := by gcongr
      have hRRω : ω / 2 ≤ RR r ω := by linarith [hω.1]
      have hc := hconv_le ω hω0
      have : g₂ ω ≤ ∫ ξ in (0:ℝ)..ω, νA ξ * νA (ω - ξ) := by
        simp only [hg₂]
        have : 1 / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        nlinarith
      linarith [hω.1]
    exact le_trans (le_min hRR hBB) (cost_ge_min hμ hρ ω)
  have hg₂i : IntervalIntegrable g₂ volume (L / 2) L := by
    refine ii_of_bound_on ?_ (by linarith) (C := L) (fun ω hω => ?_)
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
  have hI2 : NA ^ 2 / a ^ 2 ≤ ∫ ω in (L / 2)..L, g₂ ω := by
    -- restrict the inner integral to A, then Fubini
    have hA : ∀ ω ∈ uIcc (L / 2) L, g₂ ω = (1 / a ^ 2) * ∫ ξ in (L / 4)..(L / 2), νA ξ * νA (ω - ξ) := by
      intro ω hω
      rw [Set.uIcc_of_le (by linarith)] at hω
      simp only [hg₂]; congr 1
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii_conv hνAc ω 0 (L / 4))
          (ii_conv hνAc ω (L / 4) ω),
        ← intervalIntegral.integral_add_adjacent_intervals (ii_conv hνAc ω (L / 4) (L / 2))
          (ii_conv hνAc ω (L / 2) ω)]
      have h1 : ∫ ξ in (0:ℝ)..(L / 4), νA ξ * νA (ω - ξ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro ξ hξ; rw [Set.uIcc_of_le (by linarith)] at hξ
        simp only; rw [hνA_out1 ξ hξ.2, zero_mul]
      have h3 : ∫ ξ in (L / 2)..ω, νA ξ * νA (ω - ξ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
        intro ξ hξ; rw [Set.uIcc_of_le hω.1] at hξ
        simp only; rw [hνA_out2 ξ hξ.1, zero_mul]
      rw [h1, h3]; ring
    rw [intervalIntegral.integral_congr hA, intervalIntegral.integral_const_mul,
      intervalIntegral_intervalIntegral_swap]
    · have hin : ∀ ξ ∈ uIcc (L / 4) (L / 2), ∫ ω in (L / 2)..L, νA ξ * νA (ω - ξ) = νA ξ * NA := by
        intro ξ hξ
        rw [Set.uIcc_of_le (by linarith)] at hξ
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
          (fun u => νA u) ξ]
        congr 1
        rw [← hNA_eq,
          ← intervalIntegral.integral_add_adjacent_intervals (ii_col hνAc (L / 2 - ξ) (L / 4))
            (ii_col hνAc (L / 4) (L - ξ)),
          ← intervalIntegral.integral_add_adjacent_intervals (ii_col hνAc (L / 4) (L / 2))
            (ii_col hνAc (L / 2) (L - ξ))]
        have z1 : ∫ u in (L / 2 - ξ)..(L / 4), νA u = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]; · simp
          intro u hu; rw [Set.uIcc_of_le (by linarith [hξ.1])] at hu
          exact hνA_out1 u hu.2
        have z2 : ∫ u in (L / 2)..(L - ξ), νA u = 0 := by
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
  have hJ := J_ge_two hμ hq hρ ha1 (u₁ := L / (4 * a)) (v₁ := L / (2 * a)) (u₂ := L / 2) (v₂ := L)
    (by positivity) hw1ab (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    (by linarith) (by linarith) (hg₁i _ _) hg₂i hg₁c hg₂c
  have hNA0 : 0 ≤ NA := intervalIntegral.integral_nonneg (by linarith)
    (fun x _ => by linarith [hμ.le_one x])
  have hMA0 : 0 ≤ MA := intervalIntegral.integral_nonneg (by linarith) (fun x _ => hμ.nonneg x)
  have hfin : L ^ 2 / (64 * a ^ 2) ≤ (L / (8 * a ^ 2)) * MA + NA ^ 2 / a ^ 2 := by
    have ha2 : 0 < a ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have e1 : ((L / (8 * a ^ 2)) * MA + NA ^ 2 / a ^ 2) * (64 * a ^ 2) = 8 * L * MA + 64 * NA ^ 2 := by
      field_simp; ring
    rw [e1]
    rcases le_total (L / 8) NA with h | h
    · have h1 : L ^ 2 ≤ 64 * NA ^ 2 := by nlinarith [mul_le_mul h h (by positivity) hNA0]
      nlinarith [mul_nonneg hL0.le hMA0]
    · have h1 : L ^ 2 ≤ 8 * L * MA := by
        nlinarith [mul_le_mul_of_nonneg_left (show L / 8 ≤ MA by linarith) hL0.le]
      nlinarith [sq_nonneg NA]
  linarith

end Asym
