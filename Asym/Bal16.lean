/-
  Asym.Bal16 — the exact value, part 5: the colouring `g*` attains `a/D`, so

      J_min(a) = a/(8a³ + 4a² − 2a + 1)        for every real a ≥ 32768.

  `g*`: non-multiples red on `(−∞, B)`, multiples red on `(−∞, A)` and on the tail `[T₀, ∞)`,
  `T₀ = a(1 − τ)`, large sums red.  The tail turns the blue sums `ω ∈ [1 − τ, 1]` (whose
  `z = aω` lies in the tail) red; they cost `RR(ω)` instead of `BB(ω)`, and the tail itself adds
  the outer red pairs `∫_{T₀}^a (2/a)(ω − T₀) = aτ²`.  For `A = 4a³/D`, `B = (4a³ + 2a²)/D`,
  `τ = 1/D` the total is exactly `a/D`.
-/
import Asym.Bal15

open MeasureTheory Set

noncomputable section

namespace Asym

variable {a A B : ℝ}

/-- multiples red below `A` and from `T₀` on -/
def muT (A T₀ x : ℝ) : ℝ := if x < A ∨ T₀ ≤ x then 1 else 0

lemma Col_muT (A T₀ : ℝ) : Col (muT A T₀) := by
  refine ⟨Measurable.ite ((measurableSet_lt measurable_id measurable_const).union
    (measurableSet_le measurable_const measurable_id)) measurable_const measurable_const,
    fun x => ?_, fun x => ?_⟩
  · unfold muT; split_ifs <;> norm_num
  · unfold muT; split_ifs <;> norm_num

lemma muT_lt {T₀ x : ℝ} (hx : x < T₀) : muT A T₀ x = lowInd A x := by
  unfold muT lowInd
  by_cases h : x < A
  · rw [if_pos (Or.inl h), if_pos h]
  · rw [if_neg (by rintro (h' | h') <;> [exact h h'; linarith]), if_neg h]

lemma rT_lt {T₀ x : ℝ} (hx : x < T₀) :
    rd a (muT A T₀) (lowInd B) x = rd a (lowInd A) (lowInd B) x := by
  unfold rd; rw [muT_lt hx]

lemma rT_top (ha : 1 ≤ a) {T₀ x : ℝ} (hx : B ≤ x) : rd a (muT A T₀) (lowInd B) x ≤ 1 / a := by
  have ha0 : 0 < a := by linarith
  unfold rd lowInd
  rw [if_neg (not_lt.mpr hx)]
  have := (Col_muT A T₀).le_one x
  have : muT A T₀ x / a ≤ 1 / a := div_le_div_of_nonneg_right this ha0.le
  linarith

lemma RR_congr_lt {r r' : ℝ → ℝ} {ω T₀ : ℝ} (h0 : 0 ≤ ω) (hω : ω < T₀)
    (h : ∀ x, 0 ≤ x → x < T₀ → r x = r' x) : RR r ω = RR r' ω := by
  unfold RR
  apply intervalIntegral.integral_congr
  intro ξ hξ
  rw [uIcc_of_le h0] at hξ
  simp only
  rw [h ξ hξ.1 (by linarith [hξ.2]), h (ω - ξ) (by linarith [hξ.2]) (by linarith [hξ.1])]

lemma BB_congr_lt {r r' : ℝ → ℝ} {ω T₀ : ℝ} (h0 : 0 ≤ ω) (hω : ω < T₀)
    (h : ∀ x, 0 ≤ x → x < T₀ → r x = r' x) : BB r ω = BB r' ω := by
  unfold BB
  exact RR_congr_lt h0 hω (fun x hx0 hx => congrArg (fun t => 1 - t) (h x hx0 hx))

/-- the outer red pairs through the tail: `RR(ω) ≤ (2/a)(ω − T₀)` for `T₀ ≤ ω ≤ 2T₀` -/
lemma RRT_tail (ha : 1 ≤ a) (hAB : A < B) {T₀ ω : ℝ} (h2B : 2 * B ≤ T₀) (h1 : T₀ ≤ ω)
    (h2 : ω ≤ 2 * T₀) : RR (rd a (muT A T₀) (lowInd B)) ω ≤ 2 / a * (ω - T₀) := by
  have ha0 : 0 < a := by linarith
  set r := rd a (muT A T₀) (lowInd B) with hrdef
  have hr : Col r := Col.rd ha (Col_muT _ _) (Col_lowInd _)
  have rhi : ∀ {x : ℝ}, B ≤ x → x < T₀ → r x = 0 := fun h1 h2 => by
    rw [hrdef, rT_lt h2]; exact r2_hi hAB h1
  have rtop : ∀ {x : ℝ}, B ≤ x → r x ≤ 1 / a := fun hx => rT_top ha hx
  set F : ℝ → ℝ := fun ξ => r ξ * r (ω - ξ) with hF
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v => ii_conv hr ω u v
  have hRR : RR r ω = ∫ ξ in (0:ℝ)..ω, F ξ := rfl
  have hu0 : 0 ≤ ω - T₀ := by linarith
  have hu1 : ω - T₀ ≤ T₀ := by linarith
  rw [hRR, ← intervalIntegral.integral_add_adjacent_intervals (hFi 0 (ω - T₀)) (hFi (ω - T₀) ω),
    ← intervalIntegral.integral_add_adjacent_intervals (hFi (ω - T₀) T₀) (hFi T₀ ω)]
  have k1 : ∫ ξ in (0:ℝ)..(ω - T₀), F ξ ≤ ∫ ξ in (0:ℝ)..(ω - T₀), (1 / a) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hu0 (hFi _ _) intervalIntegrable_const
    intro ξ hξ
    simp only [hF]
    have h1' := rtop (show B ≤ ω - ξ by linarith [hξ.2])
    have := hr.nonneg ξ; have := hr.le_one ξ; have := hr.nonneg (ω - ξ)
    nlinarith
  have k2 : ∫ ξ in (ω - T₀)..T₀, F ξ ≤ ∫ ξ in (ω - T₀)..T₀, (0:ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hu1 (hFi _ _) intervalIntegrable_const
    intro ξ hξ
    simp only [hF]
    rcases le_or_gt B ξ with hb | hb
    · rw [rhi hb hξ.2]; ring_nf; rfl
    · rw [rhi (show B ≤ ω - ξ by linarith) (show ω - ξ < T₀ by linarith [hξ.1])]; ring_nf; rfl
  have k3 : ∫ ξ in T₀..ω, F ξ ≤ ∫ ξ in T₀..ω, (1 / a) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo h1 (hFi _ _) intervalIntegrable_const
    intro ξ hξ
    simp only [hF]
    have h1' := rtop (show B ≤ ξ by linarith [hξ.1])
    have := hr.nonneg ξ; have := hr.nonneg (ω - ξ); have := hr.le_one (ω - ξ)
    nlinarith
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at k1 k2 k3
  have e : (ω - T₀ - 0) * (1 / a) + (ω - T₀) * (1 / a) = 2 / a * (ω - T₀) := by ring
  linarith

/-- **the colouring with a red tail**: an explicit upper bound for `J` -/
theorem J_star (ha : 2 ≤ a) (hA : 0 < A) (hAB : A < B) {τ : ℝ} (hτ : 0 ≤ τ)
    (hABτ : A + B ≤ 1 - τ) (h2B : 1 ≤ 2 * B) (h2BT : 2 * B ≤ a * (1 - τ))
    (hT2 : a ≤ 2 * (a * (1 - τ))) :
    J a (muT A (a * (1 - τ))) (lowInd B) (fun _ => 1)
      ≤ A ^ 2 / (2 * a ^ 2) + (B - A) ^ 2 / (2 * a ^ 2) + (1 - τ - A - B) ^ 2 / a
        + ((B - A) ^ 2 - (2 * B - 1 + τ) ^ 2) / (2 * a ^ 2)
        + (1 - 1 / a) ^ 2 * (2 * B - 1 + τ) ^ 2 / 2 + a * τ ^ 2 := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set T₀ := a * (1 - τ) with hT₀
  set r := rd a (muT A T₀) (lowInd B) with hrdef
  set r₂ := rd a (lowInd A) (lowInd B) with hr₂def
  have hr : Col r := Col.rd ha1 (Col_muT _ _) (Col_lowInd _)
  have hr₂ : Col r₂ := Col.rd ha1 (Col_lowInd _) (Col_lowInd _)
  have rlo : ∀ {x : ℝ}, x < A → r₂ x = 1 := fun hx => r2_lo ha1 hAB hx
  have rhi : ∀ {x : ℝ}, B ≤ x → r₂ x = 0 := fun hx => r2_hi hAB hx
  have hμ := Col_muT A T₀
  have hρ := Col_one
  have heq : ∀ x, 0 ≤ x → x < T₀ → r x = r₂ x := fun x _ hx => rT_lt hx
  have hAa : 0 ≤ A / a := by positivity
  have hA2A : A / a ≤ 2 * A := by rw [div_le_iff₀ ha0]; nlinarith
  have hT₀a : T₀ ≤ a := by rw [hT₀]; nlinarith
  unfold J
  have ii : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      IntervalIntegrable (cost a (muT A T₀) (fun _ => 1) r) volume u v :=
    fun u v hu huv => ii_cost hμ hρ hr hu huv
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (A / a) le_rfl hAa)
      (ii (A / a) a hAa (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (A / a) (2 * A) hAa hA2A)
      (ii (2 * A) a (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (2 * A) (A + B) (by linarith) (by linarith))
      (ii (A + B) a (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (A + B) (1 - τ) (by linarith) hABτ)
      (ii (1 - τ) a (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (1 - τ) (2 * B) (by linarith) (by linarith))
      (ii (2 * B) a (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (2 * B) T₀ (by linarith) h2BT)
      (ii T₀ a (by linarith) hT₀a)]
  -- the colour of a coupled sum
  have hμ0 : ∀ ω, A / a ≤ ω → ω < 1 - τ → muT A T₀ (a * ω) = 0 := by
    intro ω h1 h2
    have k : A ≤ a * ω := by rw [mul_comm]; exact (div_le_iff₀ ha0).mp h1
    have k2 : a * ω < T₀ := by rw [hT₀]; exact mul_lt_mul_of_pos_left h2 ha0
    unfold muT; rw [if_neg (by rintro (h | h) <;> linarith)]
  have hμ1 : ∀ ω, 1 - τ ≤ ω → muT A T₀ (a * ω) = 1 := by
    intro ω h1
    have k : T₀ ≤ a * ω := by rw [hT₀]; exact mul_le_mul_of_nonneg_left h1 ha0.le
    unfold muT; rw [if_pos (Or.inr k)]
  have hcostB : ∀ ω, A / a ≤ ω → ω < 1 - τ → cost a (muT A T₀) (fun _ => 1) r ω = BB r ω := by
    intro ω h1 h2
    unfold cost; rw [if_pos (by linarith), hμ0 ω h1 h2]; ring
  have hcostR : ∀ ω, 1 - τ ≤ ω → cost a (muT A T₀) (fun _ => 1) r ω = RR r ω := by
    intro ω h1
    unfold cost
    split_ifs
    · rw [hμ1 ω h1]; ring
    · ring
  -- I1: tiny sums, cost ≤ ω
  have I1 : ∫ ω in (0:ℝ)..(A / a), cost a (muT A T₀) (fun _ => 1) r ω ≤ (A / a) ^ 2 / 2 := by
    have h := intervalIntegral.integral_mono_on hAa (ii 0 (A / a) le_rfl hAa)
      intervalIntegral.intervalIntegrable_id (fun ω hω => cost_le hμ hρ hr hω.1)
    rw [integral_id] at h; linarith
  -- I2: no blue pairs below `2A`
  have I2 : ∫ ω in (A / a)..(2 * A), cost a (muT A T₀) (fun _ => 1) r ω ≤ 0 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hA2A (ii _ _ hAa hA2A)
      (intervalIntegrable_const (c := (0:ℝ))) (fun ω hω => by
        rw [hcostB ω hω.1.le (by linarith [hω.2]),
          BB_congr_lt (by linarith [hω.1]) (by linarith [hω.2]) heq]
        have hBB : BB r₂ ω = 0 := by
          unfold BB RR
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
          · simp
          intro ξ _
          simp only
          rcases lt_or_ge ξ A with h | h
          · rw [rlo h]; ring
          · rw [rlo (show ω - ξ < A by linarith [hω.2])]; ring
        rw [hBB])
    simpa using h
  -- I3: `[2A, A + B]`
  have I3 : ∫ ω in (2 * A)..(A + B), cost a (muT A T₀) (fun _ => 1) r ω
      ≤ (B - A) ^ 2 / (2 * a ^ 2) := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : 2 * A ≤ A + B)
      (ii _ _ (by linarith) (by linarith))
      ((by fun_prop : Continuous fun ω : ℝ => 1 / a ^ 2 * ω + (-(2 * A) / a ^ 2)).intervalIntegrable _ _)
      (fun ω hω => by
        rw [hcostB ω (by linarith [hω.1]) (by linarith [hω.2]),
          BB_congr_lt (by linarith [hω.1]) (by linarith [hω.2]) heq]
        have := BB2_lo ha1 hA hAB hω.1.le hω.2.le
        have e : (ω - 2 * A) / a ^ 2 = 1 / a ^ 2 * ω + (-(2 * A) / a ^ 2) := by ring
        linarith)
    rw [int_affine] at h
    have e : 1 / a ^ 2 * ((A + B) ^ 2 - (2 * A) ^ 2) / 2 + -(2 * A) / a ^ 2 * (A + B - 2 * A)
        = (B - A) ^ 2 / (2 * a ^ 2) := by field_simp; ring
    linarith
  -- I4: `[A + B, 1 − τ]`, blue sums
  have I4 : ∫ ω in (A + B)..(1 - τ), cost a (muT A T₀) (fun _ => 1) r ω
      ≤ (1 - τ - A - B) ^ 2 / a + ((B - A) ^ 2 - (2 * B - 1 + τ) ^ 2) / (2 * a ^ 2) := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hABτ (ii _ _ (by linarith) hABτ)
      ((by fun_prop : Continuous fun ω : ℝ =>
        (2 / a - 1 / a ^ 2) * ω + (-(2 / a) * (A + B) + 2 * B / a ^ 2)).intervalIntegrable _ _)
      (fun ω hω => by
        rw [hcostB ω (by linarith [hω.1]) hω.2,
          BB_congr_lt (by linarith [hω.1]) (by linarith [hω.2]) heq]
        have := BB2_mid ha1 hA hAB hω.1.le (by linarith [hω.2])
        have e : 2 / a * (ω - A - B) + (2 * B - ω) / a ^ 2
            = (2 / a - 1 / a ^ 2) * ω + (-(2 / a) * (A + B) + 2 * B / a ^ 2) := by ring
        linarith)
    rw [int_affine] at h
    have e : (2 / a - 1 / a ^ 2) * ((1 - τ) ^ 2 - (A + B) ^ 2) / 2
        + (-(2 / a) * (A + B) + 2 * B / a ^ 2) * (1 - τ - (A + B))
        = (1 - τ - A - B) ^ 2 / a + ((B - A) ^ 2 - (2 * B - 1 + τ) ^ 2) / (2 * a ^ 2) := by
      field_simp; ring
    linarith
  -- I5: `[1 − τ, 2B]`, red sums (the tail turns `[1 − τ, 1]` red)
  have I5 : ∫ ω in (1 - τ)..(2 * B), cost a (muT A T₀) (fun _ => 1) r ω
      ≤ (1 - 1 / a) ^ 2 * (2 * B - 1 + τ) ^ 2 / 2 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : 1 - τ ≤ 2 * B)
      (ii _ _ (by linarith) (by linarith))
      ((by fun_prop : Continuous fun ω : ℝ =>
        (-(1 - 1 / a) ^ 2) * ω + (1 - 1 / a) ^ 2 * (2 * B)).intervalIntegrable _ _)
      (fun ω hω => by
        rw [hcostR ω hω.1.le, RR_congr_lt (by linarith [hω.1]) (by linarith [hω.2]) heq]
        have := RR2_hi ha1 hA hAB (ω := ω) (by linarith [hω.1]) hω.2.le
        have e : (1 - 1 / a) ^ 2 * (2 * B - ω) = (-(1 - 1 / a) ^ 2) * ω + (1 - 1 / a) ^ 2 * (2 * B) := by
          ring
        linarith)
    rw [int_affine] at h
    have e : (-(1 - 1 / a) ^ 2) * ((2 * B) ^ 2 - (1 - τ) ^ 2) / 2 + (1 - 1 / a) ^ 2 * (2 * B) * (2 * B - (1 - τ))
        = (1 - 1 / a) ^ 2 * (2 * B - 1 + τ) ^ 2 / 2 := by ring
    linarith
  -- I6: no red pairs in `(2B, T₀)`
  have I6 : ∫ ω in (2 * B)..T₀, cost a (muT A T₀) (fun _ => 1) r ω ≤ 0 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo h2BT (ii _ _ (by linarith) h2BT)
      (intervalIntegrable_const (c := (0:ℝ))) (fun ω hω => by
        rw [hcostR ω (by linarith [hω.1]), RR_congr_lt (by linarith [hω.1]) hω.2 heq]
        have hRR : RR r₂ ω = 0 := by
          unfold RR
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
          · simp
          intro ξ _
          simp only
          rcases lt_or_ge ξ B with h | h
          · rw [rhi (show B ≤ ω - ξ by linarith [hω.1])]; ring
          · rw [rhi h]; ring
        rw [hRR])
    simpa using h
  -- I7: the outer red pairs through the tail
  have I7 : ∫ ω in T₀..a, cost a (muT A T₀) (fun _ => 1) r ω ≤ a * τ ^ 2 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hT₀a (ii _ _ (by linarith) hT₀a)
      ((by fun_prop : Continuous fun ω : ℝ => 2 / a * ω + (-(2 / a) * T₀)).intervalIntegrable _ _)
      (fun ω hω => by
        rw [hcostR ω (by
          have : 1 - τ ≤ T₀ := by rw [hT₀]; nlinarith
          linarith [hω.1])]
        have := RRT_tail ha1 hAB (T₀ := T₀) h2BT hω.1.le (by linarith [hω.2])
        have e : 2 / a * (ω - T₀) = 2 / a * ω + (-(2 / a) * T₀) := by ring
        linarith)
    rw [int_affine] at h
    have e : 2 / a * (a ^ 2 - T₀ ^ 2) / 2 + -(2 / a) * T₀ * (a - T₀) = a * τ ^ 2 := by
      rw [hT₀]; field_simp; ring
    linarith
  have e1 : (A / a) ^ 2 / 2 = A ^ 2 / (2 * a ^ 2) := by field_simp
  linarith

/-- **`g*` attains `a/D`**: `A = 4a³/D`, `B = (4a³ + 2a²)/D`, tail from `a(1 − 1/D)` -/
theorem J_star_opt (ha : 2 ≤ a) :
    J a (muT (4 * a ^ 3 / Dst a) (a * (1 - 1 / Dst a))) (lowInd ((4 * a ^ 3 + 2 * a ^ 2) / Dst a))
        (fun _ => 1) ≤ a / Dst a := by
  have ha0 : 0 < a := by linarith
  have hDv : Dst a = 8 * a ^ 3 + 4 * a ^ 2 - 2 * a + 1 := rfl
  generalize Dst a = D at hDv ⊢
  have hD : 0 < D := by rw [hDv]; nlinarith
  have hD8 : 8 ≤ D := by rw [hDv]; nlinarith
  set A := 4 * a ^ 3 / D with hA
  set B := (4 * a ^ 3 + 2 * a ^ 2) / D with hB
  set τ := 1 / D with hτ
  have hA0 : 0 < A := by rw [hA]; positivity
  have hAB : A < B := by rw [hA, hB]; exact div_lt_div_of_pos_right (by nlinarith) hD
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hABτ : A + B ≤ 1 - τ := by
    rw [hA, hB, hτ, ← add_div, le_sub_iff_add_le, ← add_div, div_le_one hD, hDv]; nlinarith
  have h2B : 1 ≤ 2 * B := by
    rw [hB, mul_div_assoc', le_div_iff₀ hD, hDv]; nlinarith
  have hτ1 : τ ≤ 1 / 2 := by
    rw [hτ, div_le_div_iff₀ hD (by norm_num)]; linarith
  have hτ8 : τ ≤ 1 / 8 := by
    rw [hτ, div_le_div_iff₀ hD (by norm_num)]; linarith
  have h2BT : 2 * B ≤ a * (1 - τ) := by
    have hB1 : 2 * B ≤ 9 / 8 := by
      rw [hB, mul_div_assoc', div_le_iff₀ hD, hDv]; nlinarith
    have : 7 / 8 * a ≤ a * (1 - τ) := by nlinarith
    linarith
  have hT2 : a ≤ 2 * (a * (1 - τ)) := by nlinarith
  have h := J_star ha hA0 hAB hτ0 hABτ h2B h2BT hT2
  have e : A ^ 2 / (2 * a ^ 2) + (B - A) ^ 2 / (2 * a ^ 2) + (1 - τ - A - B) ^ 2 / a
        + ((B - A) ^ 2 - (2 * B - 1 + τ) ^ 2) / (2 * a ^ 2)
        + (1 - 1 / a) ^ 2 * (2 * B - 1 + τ) ^ 2 / 2 + a * τ ^ 2 = a / D := by
    have hDne := hD.ne'
    rw [hA, hB, hτ]; field_simp; rw [hDv]; ring
  rw [e] at h
  exact h

/-- the upper bound for the minimum: `J_min(a) ≤ a/D` (`a ≥ 2`) -/
theorem Jmin_upper_exact (ha : 2 ≤ a) : Jmin a ≤ a / Dst a := by
  have hbdd : BddBelow {x | ∃ μ q ρ : ℝ → ℝ, Col μ ∧ Col q ∧ Col ρ ∧ x = J a μ q ρ} :=
    ⟨0, by rintro x ⟨μ, q, ρ, hμ, hq, hρ, rfl⟩; exact J_nonneg hμ hq hρ (by linarith)⟩
  have h : Jmin a ≤ J a (muT (4 * a ^ 3 / Dst a) (a * (1 - 1 / Dst a)))
      (lowInd ((4 * a ^ 3 + 2 * a ^ 2) / Dst a)) (fun _ => 1) :=
    csInf_le hbdd ⟨_, _, fun _ => 1, Col_muT _ _, Col_lowInd _, Col_one, rfl⟩
  exact h.trans (J_star_opt ha)

/-- **the exact value of the continuum minimum**: for every real `a ≥ 32768`,
  `J_min(a) = a/(8a³ + 4a² − 2a + 1)` -/
theorem Jmin_exact (ha : 32768 ≤ a) : Jmin a = a / Dst a := by
  apply le_antisymm (Jmin_upper_exact (by linarith))
  have hne : {x | ∃ μ q ρ : ℝ → ℝ, Col μ ∧ Col q ∧ Col ρ ∧ x = J a μ q ρ}.Nonempty :=
    ⟨_, half, half, fun _ => 1, Col_half, Col_half, Col_one, rfl⟩
  apply le_csInf hne
  rintro x ⟨μ, q, ρ, hμ, hq, hρ, rfl⟩
  exact J_exact hμ hq hρ ha

/-- the same, unfolded: `8a² J_min(a) = 8a³/(8a³ + 4a² − 2a + 1)` -/
theorem Jmin_exact' (ha : 32768 ≤ a) :
    8 * a ^ 2 * Jmin a = 8 * a ^ 3 / (8 * a ^ 3 + 4 * a ^ 2 - 2 * a + 1) := by
  rw [Jmin_exact ha]
  have hD := Dst_pos (a := a) (by linarith)
  unfold Dst at hD ⊢
  field_simp

end Asym
