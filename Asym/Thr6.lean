/-
  Asym.Thr6 — the matching upper bound for the second-order term.

  The "shifted half colouring": non-multiples red on (−∞, 1/2), multiples red on (−∞, 1/2 − δ),
  large sums red.  It is a threshold colouring, and

      8a² J  ≤  (1 − 2δ)² + (8a + 16) δ²,      so with δ = 1/(4a+10):   8a² J ≤ 1 − 1/(2a+5).

  With `threshold_second_order` this gives, for a ≥ 8192,

      1 − 1/(2a) − 1.001/a²  ≤  8a² · J_min(threshold colourings)  ≤  1 − 1/(2a+5),

  hence  a · (1 − 8a² J_min,thr(a)) → 1/2,  and  8a² J_min(a) ≤ 1 − 1/(2a+5)  for all colourings.
-/
import Asym.Thr5
import Asym.Upper

open MeasureTheory Set

noncomputable section

namespace Asym

/-- red (value 1) strictly below `c`, blue from `c` on -/
def lowInd (c x : ℝ) : ℝ := if x < c then 1 else 0

lemma Col_lowInd (c : ℝ) : Col (lowInd c) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const, fun x => ?_, fun x => ?_⟩
  · unfold lowInd; split_ifs <;> norm_num
  · unfold lowInd; split_ifs <;> norm_num

lemma Thr_lowInd (a : ℝ) : Thr (lowInd (1 / 2)) a (1 / 2) :=
  ⟨fun x _ hx => by unfold lowInd; rw [if_pos hx],
   fun x hx _ => by unfold lowInd; rw [if_neg (not_lt.mpr hx)]⟩

variable {a δ : ℝ}

/-- the summand density of the shifted half colouring -/
def rS (a δ : ℝ) : ℝ → ℝ := rd a (lowInd (1 / 2 - δ)) (lowInd (1 / 2))

lemma rS_lo (ha : 1 ≤ a) (hδ : 0 < δ) {x : ℝ} (hx : x < 1 / 2 - δ) : rS a δ x = 1 := by
  have ha0 : a ≠ 0 := by positivity
  unfold rS rd lowInd
  rw [if_pos hx, if_pos (by linarith)]; field_simp; ring

lemma rS_mid_ge (ha : 1 ≤ a) {x : ℝ} (hx : x < 1 / 2) : 1 - 1 / a ≤ rS a δ x := by
  unfold rS rd lowInd
  rw [if_pos hx]
  have : 0 ≤ (if x < 1 / 2 - δ then (1:ℝ) else 0) / a := by
    apply div_nonneg _ (by linarith); split_ifs <;> norm_num
  linarith

lemma rS_hi {x : ℝ} (hx : 1 / 2 ≤ x) (hδ : 0 < δ) : rS a δ x = 0 := by
  unfold rS rd lowInd
  rw [if_neg (by linarith), if_neg (not_lt.mpr hx)]; ring

lemma Col_rS (ha : 1 ≤ a) : Col (rS a δ) := Col.rd ha (Col_lowInd _) (Col_lowInd _)

/-- `1 − r ≤ (1/a)·1[x ≥ c₀]` below `1/2` -/
lemma one_sub_rS_le (ha : 1 ≤ a) (hδ : 0 < δ) {x : ℝ} (hx : x < 1 / 2) :
    1 - rS a δ x ≤ (1 / a) * (if x < 1 / 2 - δ then 0 else 1) := by
  split_ifs with h
  · rw [rS_lo ha hδ h]; norm_num
  · have := rS_mid_ge (δ := δ) ha hx; linarith

/-- the blue mass below `t ≤ 1/2` is at most `(1/a) (t − c₀)₊` -/
lemma int_blue_rS (ha : 1 ≤ a) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 1 / 2) :
    ∫ x in (0:ℝ)..t, (1 - rS a δ x) ≤ (1 / a) * max (t - (1 / 2 - δ)) 0 := by
  have hr := Col_rS (δ := δ) ha
  have hii : IntervalIntegrable (fun x => 1 - rS a δ x) volume 0 t :=
    intervalIntegrable_const.sub (ii_col hr 0 t)
  rcases le_total t (1 / 2 - δ) with h | h
  · -- no blue at all
    have : ∫ x in (0:ℝ)..t, (1 - rS a δ x) ≤ ∫ x in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht0 hii intervalIntegrable_const
      intro x hx
      rw [rS_lo ha hδ (by linarith [hx.2])]; norm_num
    rw [max_eq_right (by linarith)]; simpa using this
  · rw [max_eq_left (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_const.sub (ii_col hr 0 (1 / 2 - δ)))
        (intervalIntegrable_const.sub (ii_col hr (1 / 2 - δ) t))]
    have h1 : ∫ x in (0:ℝ)..(1 / 2 - δ), (1 - rS a δ x) ≤ ∫ x in (0:ℝ)..(1 / 2 - δ), (0:ℝ) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith)
        (intervalIntegrable_const.sub (ii_col hr _ _)) intervalIntegrable_const
      intro x hx
      rw [rS_lo ha hδ hx.2]; norm_num
    have h2 : ∫ x in (1 / 2 - δ)..t, (1 - rS a δ x) ≤ ∫ x in (1 / 2 - δ)..t, (1 / a) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo h
        (intervalIntegrable_const.sub (ii_col hr _ _)) intervalIntegrable_const
      intro x hx
      have := rS_mid_ge (δ := δ) ha (show x < 1 / 2 by linarith [hx.2]); linarith
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, sub_zero] at h1 h2
    linarith

/-- **blue pairs of the shifted half colouring** for `ω ∈ [1/2, 1]` -/
lemma BB_rS_le (ha : 1 ≤ a) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {ω : ℝ} (h1 : 1 / 2 ≤ ω)
    (h2 : ω ≤ 1) :
    BB (rS a δ) ω ≤ (2 / a) * max (ω - (1 - δ)) 0 + (1 - ω) / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hr := Col_rS (δ := δ) ha
  set F : ℝ → ℝ := fun ξ => (1 - rS a δ ξ) * (1 - rS a δ (ω - ξ)) with hF
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v => ii_conv hr.compl ω u v
  have hBB : BB (rS a δ) ω = ∫ ξ in (0:ℝ)..ω, F ξ := rfl
  rw [hBB, ← intervalIntegral.integral_add_adjacent_intervals (hFi 0 (ω - 1 / 2))
      (hFi (ω - 1 / 2) ω),
    ← intervalIntegral.integral_add_adjacent_intervals (hFi (ω - 1 / 2) (1 / 2)) (hFi (1 / 2) ω)]
  have ht0 : 0 ≤ ω - 1 / 2 := by linarith
  have ht1 : ω - 1 / 2 ≤ 1 / 2 := by linarith
  have hmax : max (ω - 1 / 2 - (1 / 2 - δ)) 0 = max (ω - (1 - δ)) 0 := by ring_nf
  -- (A) left piece
  have hA : ∫ ξ in (0:ℝ)..(ω - 1 / 2), F ξ ≤ (1 / a) * max (ω - (1 - δ)) 0 := by
    have k : ∫ ξ in (0:ℝ)..(ω - 1 / 2), F ξ ≤ ∫ ξ in (0:ℝ)..(ω - 1 / 2), (1 - rS a δ ξ) :=
      intervalIntegral.integral_mono_on ht0 (hFi _ _) (intervalIntegrable_const.sub (ii_col hr _ _))
        (fun ξ _ => by
          simp only [hF]
          have := hr.nonneg ξ; have := hr.le_one ξ; have := hr.nonneg (ω - ξ)
          nlinarith)
    have := int_blue_rS ha hδ hδ1 ht0 ht1
    rw [hmax] at this; linarith
  -- (C) right piece, by the reflection ξ ↦ ω − ξ
  have hC : ∫ ξ in (1 / 2)..ω, F ξ ≤ (1 / a) * max (ω - (1 - δ)) 0 := by
    have e : ∫ ξ in (1 / 2)..ω, F ξ = ∫ u in (0:ℝ)..(ω - 1 / 2), F (ω - u) := by
      rw [intervalIntegral.integral_comp_sub_left F ω]; congr 1 <;> ring
    rw [e]
    have k : ∫ u in (0:ℝ)..(ω - 1 / 2), F (ω - u) ≤ ∫ u in (0:ℝ)..(ω - 1 / 2), (1 - rS a δ u) := by
      apply intervalIntegral.integral_mono_on ht0
      · have hFm : Measurable F := hr.compl.meas.mul
          (hr.compl.meas.comp (measurable_const.sub measurable_id))
        have hFb : ∀ ξ, |F ξ| ≤ 1 := fun ξ =>
          abs_mul_le_one (hr.compl.abs_le _) (hr.compl.abs_le _)
        exact ii_of_bound (C := 1) (hFm.comp (measurable_const.sub measurable_id))
          (fun u => hFb (ω - u)) _ _
      · exact intervalIntegrable_const.sub (ii_col hr _ _)
      intro u _
      simp only [hF]
      have e2 : ω - (ω - u) = u := by ring
      rw [e2]
      have := hr.nonneg u; have := hr.le_one u; have := hr.nonneg (ω - u); have := hr.le_one (ω - u)
      nlinarith
    have := int_blue_rS ha hδ hδ1 ht0 ht1
    rw [hmax] at this; linarith
  -- (B) middle piece: both summands below 1/2
  have hB : ∫ ξ in (ω - 1 / 2)..(1 / 2), F ξ ≤ (1 - ω) / a ^ 2 := by
    have k : ∫ ξ in (ω - 1 / 2)..(1 / 2), F ξ ≤ ∫ ξ in (ω - 1 / 2)..(1 / 2), (1 / a ^ 2) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht1 (hFi _ _) intervalIntegrable_const
      intro ξ hξ
      simp only [hF]
      have k1 := rS_mid_ge (δ := δ) ha (show ξ < 1 / 2 from hξ.2)
      have k2 := rS_mid_ge (δ := δ) ha (show ω - ξ < 1 / 2 by linarith [hξ.1])
      have e : (1 : ℝ) / a ^ 2 = (1 / a) * (1 / a) := by ring
      rw [e]
      exact mul_le_mul (by linarith) (by linarith) (by linarith [hr.le_one (ω - ξ)])
        (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at k
    have e : (1 / 2 - (ω - 1 / 2)) * (1 / a ^ 2) = (1 - ω) / a ^ 2 := by ring
    linarith
  have e2 : (2 / a) * max (ω - (1 - δ)) 0 = (1 / a) * max (ω - (1 - δ)) 0
      + (1 / a) * max (ω - (1 - δ)) 0 := by ring
  linarith

/-- **the shifted half colouring**: `J ≤ (1/2 − δ)²/(2a²) + δ²/a + 2δ²/a²` -/
theorem J_shift (ha : 4 ≤ a) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    J a (lowInd (1 / 2 - δ)) (lowInd (1 / 2)) (fun _ => 1)
      ≤ (1 / 2 - δ) ^ 2 / (2 * a ^ 2) + δ ^ 2 / a + 2 * δ ^ 2 / a ^ 2 := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set c₀ := 1 / 2 - δ with hc₀
  have hr := Col_rS (δ := δ) ha1
  have hμ := Col_lowInd c₀
  have hρ := Col_one
  have hrd : rd a (lowInd c₀) (lowInd (1 / 2)) = rS a δ := rfl
  have hc0a : 0 ≤ c₀ / a := div_nonneg (by linarith) ha0.le
  have hca : c₀ / a ≤ 2 * c₀ := by
    rw [div_le_iff₀ ha0]; nlinarith
  unfold J; rw [hrd]
  have ii : ∀ u v : ℝ, 0 ≤ u → u ≤ v → IntervalIntegrable (cost a (lowInd c₀) (fun _ => 1) (rS a δ)) volume u v :=
    fun u v hu huv => ii_cost hμ hρ hr hu huv
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (c₀ / a) le_rfl hc0a)
      (ii (c₀ / a) a hc0a (by nlinarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (c₀ / a) (2 * c₀) hc0a hca)
      (ii (2 * c₀) a (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (2 * c₀) 1 (by linarith) (by linarith))
      (ii 1 a (by linarith) (by linarith))]
  -- I1: tiny sums, cost ≤ ω
  have I1 : ∫ ω in (0:ℝ)..(c₀ / a), cost a (lowInd c₀) (fun _ => 1) (rS a δ) ω ≤ (c₀ / a) ^ 2 / 2 := by
    have h := intervalIntegral.integral_mono_on hc0a (ii 0 (c₀ / a) le_rfl hc0a)
      intervalIntegral.intervalIntegrable_id (fun ω hω => cost_le hμ hρ hr hω.1)
    rw [integral_id] at h; linarith
  -- I2: no monochromatic pairs between c₀/a and 2c₀
  have I2 : ∫ ω in (c₀ / a)..(2 * c₀), cost a (lowInd c₀) (fun _ => 1) (rS a δ) ω ≤ 0 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hca (ii _ _ hc0a hca)
      (intervalIntegrable_const (c := (0:ℝ))) (fun ω hω => by
        have hω1 : ω ≤ 1 := by linarith [hω.2]
        unfold cost; rw [if_pos hω1]
        have hμ0 : lowInd c₀ (a * ω) = 0 := by
          have k : c₀ < a * ω := by rw [mul_comm]; exact (div_lt_iff₀ ha0).mp hω.1
          unfold lowInd; rw [if_neg (by linarith)]
        rw [hμ0]
        have hBB : BB (rS a δ) ω = 0 := by
          unfold BB RR
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
          · simp
          intro ξ hξ
          rw [Set.uIcc_of_le (by linarith [hω.1, hc0a])] at hξ
          simp only
          rcases lt_or_ge ξ c₀ with h | h
          · rw [rS_lo ha1 hδ0 h]; ring
          · rw [rS_lo ha1 hδ0 (show ω - ξ < c₀ by linarith [hω.2])]; ring
        rw [hBB]; simp)
    simpa using h
  -- I3: the trade-off window [2c₀, 1]
  have hc12 : 1 / 2 ≤ 2 * c₀ := by linarith
  have I3 : ∫ ω in (2 * c₀)..1, cost a (lowInd c₀) (fun _ => 1) (rS a δ) ω
      ≤ δ ^ 2 / a + 2 * δ ^ 2 / a ^ 2 := by
    have hg : Continuous (fun ω : ℝ => (2 / a) * max (ω - (1 - δ)) 0 + (1 - ω) / a ^ 2) := by
      fun_prop
    have h := intervalIntegral.integral_mono_on (by linarith : 2 * c₀ ≤ 1)
      (ii _ _ (by linarith) (by linarith)) (hg.intervalIntegrable _ _) (fun ω hω => by
        have hω1 : ω ≤ 1 := hω.2
        unfold cost; rw [if_pos hω1]
        have hμ0 : lowInd c₀ (a * ω) = 0 := by
          unfold lowInd; rw [if_neg]; nlinarith [hω.1]
        rw [hμ0, zero_mul, zero_add, sub_zero, one_mul]
        exact BB_rS_le ha1 hδ0 hδ (by linarith [hω.1]) hω1)
    have e1 : ∫ ω in (2 * c₀)..1, ((2 / a) * max (ω - (1 - δ)) 0 + (1 - ω) / a ^ 2)
        = (2 / a) * (1 * (1 - (1 - δ)) ^ 2 / 2) + (1 / a ^ 2) * ((1 - 2 * c₀) ^ 2 / 2) := by
      have hc1 : Continuous (fun ω : ℝ => (2 / a) * max (1 * (ω - (1 - δ))) 0) := by fun_prop
      have hc2 : Continuous (fun ω : ℝ => (1 - ω) / a ^ 2) := by fun_prop
      have e0 : (fun ω : ℝ => (2 / a) * max (ω - (1 - δ)) 0 + (1 - ω) / a ^ 2)
          = fun ω => (2 / a) * max (1 * (ω - (1 - δ))) 0 + (1 - ω) / a ^ 2 := by
        funext ω; rw [one_mul]
      rw [e0, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, int_ramp zero_le_one (by linarith) (by linarith)]
      congr 1
      rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x => x) 1,
        integral_id]
      ring
    rw [e1] at h
    have e2 : (2 / a) * (1 * (1 - (1 - δ)) ^ 2 / 2) + (1 / a ^ 2) * ((1 - 2 * c₀) ^ 2 / 2)
        = δ ^ 2 / a + 2 * δ ^ 2 / a ^ 2 := by rw [hc₀]; field_simp; ring
    linarith
  -- I4: large sums are red and no red pair sums above 1
  have I4 : ∫ ω in (1:ℝ)..a, cost a (lowInd c₀) (fun _ => 1) (rS a δ) ω ≤ 0 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : (1:ℝ) ≤ a)
      (ii _ _ (by norm_num) (by linarith)) (intervalIntegrable_const (c := (0:ℝ))) (fun ω hω => by
        unfold cost; rw [if_neg (not_le.mpr hω.1)]
        have hRR : RR (rS a δ) ω = 0 := by
          unfold RR
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
          · simp
          intro ξ _
          simp only
          rcases lt_or_ge ξ (1 / 2) with h | h
          · rw [rS_hi (show 1 / 2 ≤ ω - ξ by linarith [hω.1]) hδ0]; ring
          · rw [rS_hi h hδ0]; ring
        rw [hRR]; simp)
    simpa using h
  have e3 : (c₀ / a) ^ 2 / 2 = (1 / 2 - δ) ^ 2 / (2 * a ^ 2) := by rw [hc₀]; field_simp
  linarith

/-- with `δ = 1/(4a+10)`: `8a²J ≤ 1 − 1/(2a+5)` -/
theorem J_shift_opt (ha : 4 ≤ a) :
    8 * a ^ 2 * J a (lowInd (1 / 2 - 1 / (4 * a + 10))) (lowInd (1 / 2)) (fun _ => 1)
      ≤ 1 - 1 / (2 * a + 5) := by
  have ha0 : 0 < a := by linarith
  have hδ0 : (0:ℝ) < 1 / (4 * a + 10) := by positivity
  have hδ : 1 / (4 * a + 10) ≤ (1:ℝ) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h := J_shift ha hδ0 hδ
  have h8 := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 8 * a ^ 2)
  have e : 8 * a ^ 2 * ((1 / 2 - 1 / (4 * a + 10)) ^ 2 / (2 * a ^ 2)
      + (1 / (4 * a + 10)) ^ 2 / a + 2 * (1 / (4 * a + 10)) ^ 2 / a ^ 2) = 1 - 1 / (2 * a + 5) := by
    field_simp; ring
  linarith

/-! ## The second-order term within threshold colourings -/

/-- colourings whose non-multiples form a threshold (either orientation) -/
def ThrClass (a : ℝ) : Set ℝ :=
  {x | ∃ μ q ρ : ℝ → ℝ, Col μ ∧ Col q ∧ Col ρ ∧
      (∃ B, Thr q a B ∨ Thr (fun y => 1 - q y) a B) ∧ x = J a μ q ρ}

/-- the minimum of `J` over threshold colourings -/
def JminThr (a : ℝ) : ℝ := sInf (ThrClass a)

/-- **two-sided second-order bound** in the threshold class, `a ≥ 8192` -/
theorem JminThr_bounds (ha : 8192 ≤ a) :
    1 - 1 / (2 * a) - 1001 / (1000 * a ^ 2) ≤ 8 * a ^ 2 * JminThr a
      ∧ 8 * a ^ 2 * JminThr a ≤ 1 - 1 / (2 * a + 5) := by
  have ha0 : 0 < a := by linarith
  have h8 : 0 < 8 * a ^ 2 := by positivity
  have hmem : J a (lowInd (1 / 2 - 1 / (4 * a + 10))) (lowInd (1 / 2)) (fun _ => 1) ∈ ThrClass a :=
    ⟨_, _, _, Col_lowInd _, Col_lowInd _, Col_one, ⟨1 / 2, Or.inl (Thr_lowInd a)⟩, rfl⟩
  have hne : (ThrClass a).Nonempty := ⟨_, hmem⟩
  have hbdd : BddBelow (ThrClass a) :=
    ⟨0, by rintro x ⟨μ, q, ρ, hμ, hq, hρ, _, rfl⟩; exact J_nonneg hμ hq hρ (by linarith)⟩
  constructor
  · have hlow : (1 - 1 / (2 * a) - 1001 / (1000 * a ^ 2)) / (8 * a ^ 2) ≤ JminThr a := by
      apply le_csInf hne
      rintro x ⟨μ, q, ρ, hμ, hq, hρ, ⟨B, hB⟩, rfl⟩
      rw [div_le_iff₀ h8]
      rcases hB with hB | hB
      · have := threshold_second_order hμ hq hρ ha hB; linarith
      · have := threshold_second_order_blue hμ hq hρ ha hB; linarith
    rw [div_le_iff₀ h8] at hlow; linarith
  · have := csInf_le hbdd hmem
    have h2 := J_shift_opt (a := a) (by linarith)
    have : 8 * a ^ 2 * JminThr a ≤ 8 * a ^ 2 * J a (lowInd (1 / 2 - 1 / (4 * a + 10)))
        (lowInd (1 / 2)) (fun _ => 1) := mul_le_mul_of_nonneg_left this h8.le
    linarith

/-- **the second-order term** in the threshold class: `a (1 − 8a² J_min,thr(a)) → 1/2` -/
theorem JminThr_second_order :
    Filter.Tendsto (fun a => a * (1 - 8 * a ^ 2 * JminThr a)) Filter.atTop (nhds (1 / 2)) := by
  have hlow : Filter.Tendsto (fun a : ℝ => a / (2 * a + 5)) Filter.atTop (nhds (1 / 2)) := by
    have e : ∀ a : ℝ, 0 < a → a / (2 * a + 5) = 1 / (2 + 5 / a) := by
      intro a ha; field_simp
    have h : Filter.Tendsto (fun a : ℝ => 1 / (2 + 5 / a)) Filter.atTop (nhds (1 / 2)) := by
      have h1 : Filter.Tendsto (fun a : ℝ => 5 / a) Filter.atTop (nhds 0) :=
        (tendsto_const_nhds (x := (5:ℝ))).div_atTop Filter.tendsto_id
      have h2 := (tendsto_const_nhds (x := (2:ℝ))).add h1
      simp only [add_zero] at h2
      exact (tendsto_const_nhds (x := (1:ℝ))).div h2 (by norm_num)
    exact h.congr' (by
      filter_upwards [Filter.eventually_gt_atTop 0] with a ha
      exact (e a ha).symm)
  have hup : Filter.Tendsto (fun a : ℝ => 1 / 2 + 1001 / (1000 * a)) Filter.atTop (nhds (1 / 2)) := by
    have h1 : Filter.Tendsto (fun a : ℝ => 1001 / (1000 * a)) Filter.atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := (1001:ℝ))).div_atTop
        (Filter.tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 1000))
      simpa using this
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
  · filter_upwards [Filter.eventually_ge_atTop 8192] with a ha
    have h := (JminThr_bounds ha).2
    have ha0 : 0 < a := by linarith
    have e : a / (2 * a + 5) = a * (1 - (1 - 1 / (2 * a + 5))) := by field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) ha0.le
  · filter_upwards [Filter.eventually_ge_atTop 8192] with a ha
    have h := (JminThr_bounds ha).1
    have ha0 : 0 < a := by linarith
    have e : 1 / 2 + 1001 / (1000 * a) = a * (1 - (1 - 1 / (2 * a) - 1001 / (1000 * a ^ 2))) := by
      field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) ha0.le

/-- the general upper bound improves to `8a² J_min ≤ 1 − 1/(2a+5)` -/
theorem Jmin_upper_second (ha : 4 ≤ a) : 8 * a ^ 2 * Jmin a ≤ 1 - 1 / (2 * a + 5) := by
  have ha0 : 0 < a := by linarith
  have hbdd : BddBelow {x | ∃ μ q ρ : ℝ → ℝ, Col μ ∧ Col q ∧ Col ρ ∧ x = J a μ q ρ} :=
    ⟨0, by rintro x ⟨μ, q, ρ, hμ, hq, hρ, rfl⟩; exact J_nonneg hμ hq hρ (by linarith)⟩
  have h : Jmin a ≤ J a (lowInd (1 / 2 - 1 / (4 * a + 10))) (lowInd (1 / 2)) (fun _ => 1) :=
    csInf_le hbdd ⟨lowInd (1 / 2 - 1 / (4 * a + 10)), lowInd (1 / 2), fun _ => 1,
      Col_lowInd _, Col_lowInd _, Col_one, rfl⟩
  have h2 := J_shift_opt ha
  have : 8 * a ^ 2 * Jmin a ≤ 8 * a ^ 2 * J a (lowInd (1 / 2 - 1 / (4 * a + 10)))
      (lowInd (1 / 2)) (fun _ => 1) := mul_le_mul_of_nonneg_left h (by positivity)
  linarith

end Asym
