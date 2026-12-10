/-
  Asym.Thr1 — Proposition T (threshold colourings; SECOND_ORDER.md §2, paper Prop. 9.2), part 1:
  a threshold density of the non-multiples, and pointwise lower bounds for the cost on the
  five windows used in the proof.
-/
import Asym.Swap

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a B : ℝ}

/-- the non-multiples are red on `[0,B)` and blue on `[B,a]` -/
def Thr (q : ℝ → ℝ) (a B : ℝ) : Prop :=
  (∀ x, 0 ≤ x → x < B → q x = 1) ∧ (∀ x, B ≤ x → x ≤ a → q x = 0)

lemma Thr.one_sub_rd (ht : Thr q a B) (ha : 1 ≤ a) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < B) :
    1 - rd a μ q x = (1 - μ x) / a := by
  have ha0 : a ≠ 0 := by positivity
  unfold rd; rw [ht.1 x h0 h1]; field_simp; ring

lemma Thr.rd_hi (ht : Thr q a B) {x : ℝ} (h0 : B ≤ x) (h1 : x ≤ a) : rd a μ q x = μ x / a := by
  unfold rd; rw [ht.2 x h0 h1]; ring

lemma Thr.rd_lo_ge (ht : Thr q a B) (hμ : Col μ) (ha : 1 ≤ a) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < B) :
    1 - 1 / a ≤ rd a μ q x := by
  have e := ht.one_sub_rd (μ := μ) ha h0 h1
  have : (1 - μ x) / a ≤ 1 / a := by gcongr; linarith [hμ.nonneg x]
  linarith

lemma Thr.rd_hi_le (ht : Thr q a B) (hμ : Col μ) (ha : 1 ≤ a) {x : ℝ} (h0 : B ≤ x) (h1 : x ≤ a) :
    rd a μ q x ≤ 1 / a := by
  rw [ht.rd_hi h0 h1]; gcongr; exact hμ.le_one x

/-! ## Pointwise bounds -/

/-- tiny coupled sums, keeping the factor `μ(aω)` -/
lemma cost_ge_tiny_mu (hμ : Col μ) (hr : Col r) {τ ω : ℝ}
    (hτ1 : τ ≤ 1) (hω0 : 0 ≤ ω) (hωτ : ω ≤ τ) :
    μ (a * ω) * (ω - 2 * (τ - Q r τ)) ≤ cost a μ ρ r ω := by
  have hω1 : ω ≤ 1 := hωτ.trans hτ1
  unfold cost; rw [if_pos hω1]
  have hm0 := hμ.nonneg (a * ω); have hm1 := hμ.le_one (a * ω)
  have hBB := BB_nonneg hr hω0
  have hRR := RR_ge hr hω0
  have hbl := blue_mono hr hωτ
  have h1 : 0 ≤ (1 - μ (a * ω)) * BB r ω := mul_nonneg (by linarith) hBB
  have h2 : μ (a * ω) * (ω - 2 * (τ - Q r τ)) ≤ μ (a * ω) * RR r ω :=
    mul_le_mul_of_nonneg_left (by linarith) hm0
  linarith

/-- **(I4)** on the symmetric window `[ω − B, B]` -/
lemma RR_ge_window (hr : Col r) {B ω : ℝ} (h1 : B ≤ ω) (h2 : ω ≤ 2 * B) :
    2 * (Q r B - Q r (ω - B)) - (2 * B - ω) ≤ RR r ω := by
  have hωB : 0 ≤ ω - B := by linarith
  have hsub : ∫ ξ in (ω - B)..B, r ξ * r (ω - ξ) ≤ RR r ω := by
    unfold RR
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_conv hr ω 0 (ω - B))
        (ii_conv hr ω (ω - B) ω),
      ← intervalIntegral.integral_add_adjacent_intervals (ii_conv hr ω (ω - B) B)
        (ii_conv hr ω B ω)]
    have n1 : 0 ≤ ∫ ξ in (0:ℝ)..(ω - B), r ξ * r (ω - ξ) :=
      intervalIntegral.integral_nonneg hωB (fun _ _ => mul_nonneg (hr.nonneg _) (hr.nonneg _))
    have n2 : 0 ≤ ∫ ξ in B..ω, r ξ * r (ω - ξ) :=
      intervalIntegral.integral_nonneg h1 (fun _ _ => mul_nonneg (hr.nonneg _) (hr.nonneg _))
    linarith
  have hii : IntervalIntegrable (fun ξ => r ξ + r (ω - ξ) - 1) volume (ω - B) B :=
    ((ii_col hr _ _).add (ii_rev hr ω _ _)).sub intervalIntegrable_const
  have hlow : ∫ ξ in (ω - B)..B, (r ξ + r (ω - ξ) - 1) ≤ ∫ ξ in (ω - B)..B, r ξ * r (ω - ξ) :=
    intervalIntegral.integral_mono_on (by linarith) hii (ii_conv hr ω _ _) (fun ξ _ => by
      nlinarith [hr.nonneg ξ, hr.le_one ξ, hr.nonneg (ω - ξ), hr.le_one (ω - ξ)])
  have hval : ∫ ξ in (ω - B)..B, (r ξ + r (ω - ξ) - 1)
      = 2 * (Q r B - Q r (ω - B)) - (2 * B - ω) := by
    rw [intervalIntegral.integral_sub ((ii_col hr _ _).add (ii_rev hr ω _ _))
        intervalIntegrable_const,
      intervalIntegral.integral_add (ii_col hr _ _) (ii_rev hr ω _ _),
      intervalIntegral.integral_comp_sub_left (fun x => r x) ω, intervalIntegral.integral_const,
      ← Q_sub hr, sub_sub_cancel, ← Q_sub hr]
    simp only [smul_eq_mul, mul_one]
    ring
  linarith

/-- middle sums `ω ∈ [B, 2B]`: the outer blue pairs, minus the overlap with `RR` -/
lemma cost_ge_mid (hμ : Col μ) (hρ : Col ρ) (hr : Col r) {B ω : ℝ}
    (h1 : B ≤ ω) (h2 : ω ≤ 2 * B) :
    2 * (∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ)))
        - max (2 * (B - Q r B) - (2 * B - ω)) 0 ≤ cost a μ ρ r ω := by
  have hωB : 0 ≤ ω - B := by linarith
  have hBBo : 2 * (∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ))) ≤ BB r ω :=
    RR_ge_two hr.compl hωB (by linarith)
  have hout : ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ)) ≤ (ω - B) - Q r (ω - B) := by
    have h1' : ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) * (1 - r (ω - ζ))
        ≤ ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) :=
      intervalIntegral.integral_mono_on hωB (ii_conv hr.compl ω 0 (ω - B))
        ((intervalIntegrable_const).sub (ii_col hr 0 (ω - B)))
        (fun ζ _ => by
          have := hr.nonneg ζ; have := hr.le_one ζ; have := hr.nonneg (ω - ζ)
          nlinarith)
    have h2' : ∫ ζ in (0:ℝ)..(ω - B), (1 - r ζ) = (ω - B) - Q r (ω - B) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr 0 (ω - B))]
      simp [Q]
    linarith
  have hRR := RR_ge_window hr h1 h2
  have hm1 := le_max_left (2 * (B - Q r B) - (2 * B - ω)) 0
  have hm2 := le_max_right (2 * (B - Q r B) - (2 * B - ω)) 0
  refine le_trans (le_min ?_ ?_) (cost_ge_min hμ hρ ω) <;> linarith

/-- blue pairs above the threshold -/
lemma Thr.BB_ge (ht : Thr q a B) (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {ω : ℝ}
    (hB : 0 ≤ B) (h1 : 2 * B ≤ ω) (h2 : ω - B ≤ a) :
    (1 - 1 / a) ^ 2 * (ω - 2 * B) ≤ BB (rd a μ q) ω := by
  have hr := Col.rd ha hμ hq
  have hc := one_sub_inv_nonneg ha
  have hω0 : 0 ≤ ω := by linarith
  have hsub : ∫ ξ in B..(ω - B), (1 - rd a μ q ξ) * (1 - rd a μ q (ω - ξ)) ≤ BB (rd a μ q) ω := by
    unfold BB RR
    have hi := ii_conv hr.compl ω
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 B) (hi B ω),
      ← intervalIntegral.integral_add_adjacent_intervals (hi B (ω - B)) (hi (ω - B) ω)]
    have n1 : 0 ≤ ∫ ξ in (0:ℝ)..B, (1 - rd a μ q ξ) * (1 - rd a μ q (ω - ξ)) :=
      intervalIntegral.integral_nonneg hB (fun ξ _ => mul_nonneg (by linarith [hr.le_one ξ])
        (by linarith [hr.le_one (ω - ξ)]))
    have n2 : 0 ≤ ∫ ξ in (ω - B)..ω, (1 - rd a μ q ξ) * (1 - rd a μ q (ω - ξ)) :=
      intervalIntegral.integral_nonneg (by linarith) (fun ξ _ => mul_nonneg
        (by linarith [hr.le_one ξ]) (by linarith [hr.le_one (ω - ξ)]))
    linarith
  have hlow : ∫ ξ in B..(ω - B), (1 - 1 / a) ^ 2
      ≤ ∫ ξ in B..(ω - B), (1 - rd a μ q ξ) * (1 - rd a μ q (ω - ξ)) := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (ii_conv hr.compl ω _ _)
    intro ξ hξ
    have k1 := ht.rd_hi_le hμ ha hξ.1 (by linarith [hξ.2])
    have k2 := ht.rd_hi_le hμ ha (x := ω - ξ) (by linarith [hξ.2]) (by linarith [hξ.1])
    have e : (1 - 1 / a) ^ 2 = (1 - 1 / a) * (1 - 1 / a) := by ring
    rw [e]
    exact mul_le_mul (by linarith) (by linarith) hc (by linarith [hr.le_one ξ])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have : (ω - B - B) * (1 - 1 / a) ^ 2 = (1 - 1 / a) ^ 2 * (ω - 2 * B) := by ring
  linarith

/-- coupled sums above `2B`: a blue multiple `aω` pays the blue pairs -/
lemma Thr.cost_ge_coupled (ht : Thr q a B) (hμ : Col μ) (hq : Col q) (_hρ : Col ρ) (ha : 1 ≤ a)
    {ω : ℝ} (hB : 0 ≤ B) (h1 : 2 * B ≤ ω) (h2 : ω ≤ 1) (h3 : ω - B ≤ a) :
    (1 - μ (a * ω)) * ((1 - 1 / a) ^ 2 * (ω - 2 * B)) ≤ cost a μ ρ (rd a μ q) ω := by
  have hr := Col.rd ha hμ hq
  have hω0 : 0 ≤ ω := by linarith
  unfold cost; rw [if_pos h2]
  have hm0 := hμ.nonneg (a * ω); have hm1 := hμ.le_one (a * ω)
  have hBB := ht.BB_ge hμ hq ha hB h1 h3
  have hRR := RR_nonneg hr hω0
  have k1 : 0 ≤ μ (a * ω) * RR (rd a μ q) ω := mul_nonneg hm0 hRR
  have k2 : (1 - μ (a * ω)) * ((1 - 1 / a) ^ 2 * (ω - 2 * B))
      ≤ (1 - μ (a * ω)) * BB (rd a μ q) ω := mul_le_mul_of_nonneg_left hBB (by linarith)
  linarith

/-- free sums `ω ∈ [2aB, a]`: red multiples `ω − y` pair with red `y ∈ [0, δ]` -/
lemma Thr.cost_ge_free (ht : Thr q a B) (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 2 ≤ a)
    {δ ω : ℝ} (hδ0 : 0 ≤ δ) (hδB : δ < B) (h1 : 2 * a * B ≤ ω) (h2 : ω ≤ a) :
    2 * (1 - 1 / a) * ((1 / a) * ∫ y in (0:ℝ)..δ, μ (ω - y)) ≤ cost a μ ρ (rd a μ q) ω := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hr := Col.rd ha1 hμ hq
  have hc := one_sub_inv_nonneg ha1
  have hB0 : 0 < B := by linarith
  have hω2B : 2 * B ≤ ω := by nlinarith
  have hRR2 := RR_ge_two hr hδ0 (show 2 * δ ≤ ω by linarith)
  have hpt : ∀ y ∈ Icc (0:ℝ) δ, (1 - 1 / a) * ((1 / a) * μ (ω - y))
      ≤ rd a μ q y * rd a μ q (ω - y) := by
    intro y hy
    have k1 := ht.rd_lo_ge hμ ha1 hy.1 (by linarith [hy.2])
    have k2 : rd a μ q (ω - y) = μ (ω - y) / a :=
      ht.rd_hi (by nlinarith [hy.2]) (by linarith [hy.1])
    rw [k2]
    have : (1 / a) * μ (ω - y) = μ (ω - y) / a := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right k1 (div_nonneg (hμ.nonneg _) ha0.le)
  have hii : IntervalIntegrable (fun y => μ (ω - y)) volume 0 δ := ii_rev hμ ω 0 δ
  have hint : ∫ y in (0:ℝ)..δ, (1 - 1 / a) * ((1 / a) * μ (ω - y))
      ≤ ∫ y in (0:ℝ)..δ, rd a μ q y * rd a μ q (ω - y) :=
    intervalIntegral.integral_mono_on hδ0 ((hii.const_mul _).const_mul _) (ii_conv hr ω _ _) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  -- the target is at most `2δ/a`, and `BB` is much larger
  have hμint : ∫ y in (0:ℝ)..δ, μ (ω - y) ≤ δ := by
    have := intervalIntegral.integral_mono_on hδ0 hii intervalIntegrable_const
      (fun y _ => hμ.le_one (ω - y))
    simpa using this
  have hBB := ht.BB_ge hμ hq ha1 hB0.le hω2B (by linarith)
  have hBBbig : 2 * (1 - 1 / a) * ((1 / a) * ∫ y in (0:ℝ)..δ, μ (ω - y))
      ≤ BB (rd a μ q) ω := by
    have k1 : 2 * (1 - 1 / a) * ((1 / a) * ∫ y in (0:ℝ)..δ, μ (ω - y))
        ≤ 2 * (1 - 1 / a) * ((1 / a) * δ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hμint (by positivity)
    have k2 : 2 * (1 - 1 / a) * ((1 / a) * δ) ≤ (1 - 1 / a) ^ 2 * (ω - 2 * B) := by
      have e1 : (1 - 1 / a) = (a - 1) / a := by field_simp
      rw [e1]
      have hq1 : 0 ≤ (a - 1) / a := by rw [← e1]; exact hc
      have k3 : 2 * δ / a ≤ (a - 1) / a * (ω - 2 * B) := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right ha0]
        nlinarith
      calc 2 * ((a - 1) / a) * ((1 / a) * δ) = (a - 1) / a * (2 * δ / a) := by ring
        _ ≤ (a - 1) / a * ((a - 1) / a * (ω - 2 * B)) := mul_le_mul_of_nonneg_left k3 hq1
        _ = ((a - 1) / a) ^ 2 * (ω - 2 * B) := by ring
    linarith
  refine le_trans (le_min (by linarith) hBBbig) (cost_ge_min hμ hρ ω)

end Asym
