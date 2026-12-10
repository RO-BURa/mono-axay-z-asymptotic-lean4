/-
  Asym.Bal11 — the matching upper bound for the third-order term, and the two-sided result.

  The "two-threshold colouring": multiples red on (−∞, A), non-multiples red on (−∞, B), large
  sums red.  For `A = 2a²/D'`, `B = (2a² + a)/D'`, `D' = 4a² + 2a − 1`:

      J = 1/(2D'),   i.e.   8a² J = 4a²/(4a² + 2a − 1) = 1 − 1/(2a) + 1/(2a²) − 3/(8a³) + …

  (only `≤` is proved).  With `J_third_order` (Bal10):

      1 − 1/(2a) + 1/(2a²) − 2/a³ ≤ 8a² J_min(a) ≤ 4a²/(4a² + 2a − 1)      (a ≥ 32768),
      a² (8a² J_min(a) − 1 + 1/(2a)) → 1/2.
-/
import Asym.Bal10

open MeasureTheory Set

noncomputable section

namespace Asym

variable {a A B : ℝ}

/-! ## The summand density -/

lemma r2_lo (ha : 1 ≤ a) (hAB : A < B) {x : ℝ} (hx : x < A) :
    rd a (lowInd A) (lowInd B) x = 1 := by
  have ha0 : a ≠ 0 := by positivity
  unfold rd lowInd
  rw [if_pos hx, if_pos (by linarith)]; field_simp; ring

lemma r2_mid {x : ℝ} (h1 : A ≤ x) (h2 : x < B) :
    rd a (lowInd A) (lowInd B) x = 1 - 1 / a := by
  unfold rd lowInd
  rw [if_neg (not_lt.mpr h1), if_pos h2]; ring

lemma r2_hi (hAB : A < B) {x : ℝ} (hx : B ≤ x) : rd a (lowInd A) (lowInd B) x = 0 := by
  unfold rd lowInd
  rw [if_neg (by linarith), if_neg (not_lt.mpr hx)]; ring

/-! ## Pair counts on the four windows -/

/-- `BB(ω) ≤ (ω − 2A)/a²` for `2A ≤ ω ≤ A + B` -/
lemma BB2_lo (ha : 1 ≤ a) (hA : 0 < A) (hAB : A < B) {ω : ℝ} (h1 : 2 * A ≤ ω) (h2 : ω ≤ A + B) :
    BB (rd a (lowInd A) (lowInd B)) ω ≤ (ω - 2 * A) / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  set r := rd a (lowInd A) (lowInd B) with hrdef
  have rlo : ∀ {x : ℝ}, x < A → r x = 1 := fun hx => r2_lo ha hAB hx
  have rmid : ∀ {x : ℝ}, A ≤ x → x < B → r x = 1 - 1 / a := fun h1 h2 => r2_mid h1 h2
  have rhi : ∀ {x : ℝ}, B ≤ x → r x = 0 := fun hx => r2_hi hAB hx
  have hr : Col r := Col.rd ha (Col_lowInd _) (Col_lowInd _)
  set F : ℝ → ℝ := fun ξ => (1 - r ξ) * (1 - r (ω - ξ)) with hF
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v => ii_conv hr.compl ω u v
  have hBB : BB r ω = ∫ ξ in (0:ℝ)..ω, F ξ := rfl
  rw [hBB, ← intervalIntegral.integral_add_adjacent_intervals (hFi 0 A) (hFi A ω),
    ← intervalIntegral.integral_add_adjacent_intervals (hFi A (ω - A)) (hFi (ω - A) ω)]
  have k1 : ∫ ξ in (0:ℝ)..A, F ξ ≤ ∫ ξ in (0:ℝ)..A, (0:ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hA.le (hFi _ _) intervalIntegrable_const
    intro ξ hξ
    simp only [hF]; rw [rlo hξ.2]; ring_nf; rfl
  have k3 : ∫ ξ in (ω - A)..ω, F ξ ≤ ∫ ξ in (ω - A)..ω, (0:ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hFi _ _) intervalIntegrable_const
    intro ξ hξ
    simp only [hF]; rw [rlo (show ω - ξ < A by linarith [hξ.1])]; ring_nf; rfl
  have k2 : ∫ ξ in A..(ω - A), F ξ ≤ ∫ ξ in A..(ω - A), (1 / a ^ 2) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hFi _ _) intervalIntegrable_const
    intro ξ hξ
    simp only [hF]
    rw [rmid hξ.1.le (by linarith [hξ.2]), rmid (by linarith [hξ.2]) (by linarith [hξ.1])]
    have : (1 - (1 - 1 / a)) * (1 - (1 - 1 / a)) = 1 / a ^ 2 := by field_simp; ring
    rw [this]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at k1 k2 k3
  have e : (ω - A - A) * (1 / a ^ 2) = (ω - 2 * A) / a ^ 2 := by ring
  linarith

/-- the blue mass of `[0, t]`, `A ≤ t ≤ B`, is at most `(t − A)/a` -/
lemma blue2_le (ha : 1 ≤ a) (hA : 0 < A) (hAB : A < B) {t : ℝ} (h1 : A ≤ t) (h2 : t ≤ B) :
    ∫ x in (0:ℝ)..t, (1 - rd a (lowInd A) (lowInd B) x) ≤ (t - A) / a := by
  have hr : Col (rd a (lowInd A) (lowInd B)) := Col.rd ha (Col_lowInd _) (Col_lowInd _)
  have hii : ∀ u v, IntervalIntegrable (fun x => 1 - rd a (lowInd A) (lowInd B) x) volume u v :=
    fun u v => intervalIntegrable_const.sub (ii_col hr u v)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 A) (hii A t)]
  have k1 : ∫ x in (0:ℝ)..A, (1 - rd a (lowInd A) (lowInd B) x) ≤ ∫ x in (0:ℝ)..A, (0:ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hA.le (hii _ _) intervalIntegrable_const
    intro x hx
    rw [r2_lo ha hAB hx.2]; norm_num
  have k2 : ∫ x in A..t, (1 - rd a (lowInd A) (lowInd B) x) ≤ ∫ x in A..t, (1 / a) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo h1 (hii _ _) intervalIntegrable_const
    intro x hx
    rw [r2_mid hx.1.le (by linarith [hx.2])]; ring_nf; rfl
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at k1 k2
  have e : (t - A) * (1 / a) = (t - A) / a := by ring
  linarith

/-- `BB(ω) ≤ (2/a)(ω − A − B) + (2B − ω)/a²` for `A + B ≤ ω ≤ 2B` -/
lemma BB2_mid (ha : 1 ≤ a) (hA : 0 < A) (hAB : A < B) {ω : ℝ} (h1 : A + B ≤ ω) (h2 : ω ≤ 2 * B) :
    BB (rd a (lowInd A) (lowInd B)) ω ≤ 2 / a * (ω - A - B) + (2 * B - ω) / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  set r := rd a (lowInd A) (lowInd B) with hrdef
  have rlo : ∀ {x : ℝ}, x < A → r x = 1 := fun hx => r2_lo ha hAB hx
  have rmid : ∀ {x : ℝ}, A ≤ x → x < B → r x = 1 - 1 / a := fun h1 h2 => r2_mid h1 h2
  have rhi : ∀ {x : ℝ}, B ≤ x → r x = 0 := fun hx => r2_hi hAB hx
  have hr : Col r := Col.rd ha (Col_lowInd _) (Col_lowInd _)
  set F : ℝ → ℝ := fun ξ => (1 - r ξ) * (1 - r (ω - ξ)) with hF
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v => ii_conv hr.compl ω u v
  have hBB : BB r ω = ∫ ξ in (0:ℝ)..ω, F ξ := rfl
  have ht0 : 0 ≤ ω - B := by linarith
  have htB : ω - B ≤ B := by linarith
  rw [hBB, ← intervalIntegral.integral_add_adjacent_intervals (hFi 0 (ω - B)) (hFi (ω - B) ω),
    ← intervalIntegral.integral_add_adjacent_intervals (hFi (ω - B) B) (hFi B ω)]
  have hblue := blue2_le ha hA hAB (t := ω - B) (by linarith) htB
  -- left piece
  have hL : ∫ ξ in (0:ℝ)..(ω - B), F ξ ≤ (ω - B - A) / a := by
    have k : ∫ ξ in (0:ℝ)..(ω - B), F ξ ≤ ∫ ξ in (0:ℝ)..(ω - B), (1 - r ξ) :=
      intervalIntegral.integral_mono_on ht0 (hFi _ _) (intervalIntegrable_const.sub (ii_col hr _ _))
        (fun ξ _ => by
          simp only [hF]
          have := hr.nonneg ξ; have := hr.le_one ξ; have := hr.nonneg (ω - ξ)
          nlinarith)
    linarith
  -- right piece, by reflection
  have hR : ∫ ξ in B..ω, F ξ ≤ (ω - B - A) / a := by
    have e : ∫ ξ in B..ω, F ξ = ∫ u in (0:ℝ)..(ω - B), F (ω - u) := by
      rw [intervalIntegral.integral_comp_sub_left F ω]; congr 1 <;> ring
    rw [e]
    have k : ∫ u in (0:ℝ)..(ω - B), F (ω - u) ≤ ∫ u in (0:ℝ)..(ω - B), (1 - r u) := by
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
    linarith
  -- middle piece: both summands in (A, B)
  have hM : ∫ ξ in (ω - B)..B, F ξ ≤ (2 * B - ω) / a ^ 2 := by
    have k : ∫ ξ in (ω - B)..B, F ξ ≤ ∫ ξ in (ω - B)..B, (1 / a ^ 2) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo htB (hFi _ _) intervalIntegrable_const
      intro ξ hξ
      simp only [hF]
      rw [rmid (by linarith [hξ.1]) hξ.2, rmid (by linarith [hξ.2]) (by linarith [hξ.1])]
      have : (1 - (1 - 1 / a)) * (1 - (1 - 1 / a)) = 1 / a ^ 2 := by field_simp; ring
      rw [this]
    rw [intervalIntegral.integral_const, smul_eq_mul] at k
    have e : (B - (ω - B)) * (1 / a ^ 2) = (2 * B - ω) / a ^ 2 := by ring
    linarith
  have e : 2 / a * (ω - A - B) = (ω - B - A) / a + (ω - B - A) / a := by ring
  linarith

/-- `RR(ω) ≤ (1 − 1/a)² (2B − ω)` for `A + B ≤ ω ≤ 2B` -/
lemma RR2_hi (ha : 1 ≤ a) (hA : 0 < A) (hAB : A < B) {ω : ℝ} (h1 : A + B ≤ ω) (h2 : ω ≤ 2 * B) :
    RR (rd a (lowInd A) (lowInd B)) ω ≤ (1 - 1 / a) ^ 2 * (2 * B - ω) := by
  set r := rd a (lowInd A) (lowInd B) with hrdef
  have rlo : ∀ {x : ℝ}, x < A → r x = 1 := fun hx => r2_lo ha hAB hx
  have rmid : ∀ {x : ℝ}, A ≤ x → x < B → r x = 1 - 1 / a := fun h1 h2 => r2_mid h1 h2
  have rhi : ∀ {x : ℝ}, B ≤ x → r x = 0 := fun hx => r2_hi hAB hx
  have hr : Col r := Col.rd ha (Col_lowInd _) (Col_lowInd _)
  set F : ℝ → ℝ := fun ξ => r ξ * r (ω - ξ) with hF
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v => ii_conv hr ω u v
  have hRR : RR r ω = ∫ ξ in (0:ℝ)..ω, F ξ := rfl
  have hA0 : 0 ≤ ω - B := by linarith
  have htB : ω - B ≤ B := by linarith
  rw [hRR, ← intervalIntegral.integral_add_adjacent_intervals (hFi 0 (ω - B)) (hFi (ω - B) ω),
    ← intervalIntegral.integral_add_adjacent_intervals (hFi (ω - B) B) (hFi B ω)]
  have k1 : ∫ ξ in (0:ℝ)..(ω - B), F ξ ≤ ∫ ξ in (0:ℝ)..(ω - B), (0:ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hA0 (hFi _ _) intervalIntegrable_const
    intro ξ hξ
    simp only [hF]; rw [rhi (show B ≤ ω - ξ by linarith [hξ.2])]; ring_nf; rfl
  have k3 : ∫ ξ in B..ω, F ξ ≤ ∫ ξ in B..ω, (0:ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hFi _ _) intervalIntegrable_const
    intro ξ hξ
    simp only [hF]; rw [rhi hξ.1.le]; ring_nf; rfl
  have k2 : ∫ ξ in (ω - B)..B, F ξ ≤ ∫ ξ in (ω - B)..B, (1 - 1 / a) ^ 2 := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo htB (hFi _ _) intervalIntegrable_const
    intro ξ hξ
    simp only [hF]
    rw [rmid (by linarith [hξ.1]) hξ.2, rmid (by linarith [hξ.2]) (by linarith [hξ.1])]
    ring_nf; rfl
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at k1 k2 k3
  have e : (B - (ω - B)) * (1 - 1 / a) ^ 2 = (1 - 1 / a) ^ 2 * (2 * B - ω) := by ring
  linarith

/-! ## The value of the two-threshold colouring -/

/-- **the two-threshold colouring**: an explicit upper bound for `J` -/
theorem J_two (ha : 2 ≤ a) (hA : 0 < A) (hAB : A < B) (hAB1 : A + B ≤ 1) (h2B : 1 ≤ 2 * B)
    (h2Ba : 2 * B ≤ a) :
    J a (lowInd A) (lowInd B) (fun _ => 1)
      ≤ A ^ 2 / (2 * a ^ 2) + (B - A) ^ 2 / (2 * a ^ 2) + (1 - A - B) ^ 2 / a
        + ((B - A) ^ 2 - (2 * B - 1) ^ 2) / (2 * a ^ 2) + (1 - 1 / a) ^ 2 * (2 * B - 1) ^ 2 / 2 := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set r := rd a (lowInd A) (lowInd B) with hrdef
  have rlo : ∀ {x : ℝ}, x < A → r x = 1 := fun hx => r2_lo ha1 hAB hx
  have rmid : ∀ {x : ℝ}, A ≤ x → x < B → r x = 1 - 1 / a := fun h1 h2 => r2_mid h1 h2
  have rhi : ∀ {x : ℝ}, B ≤ x → r x = 0 := fun hx => r2_hi hAB hx
  have hr : Col r := Col.rd ha1 (Col_lowInd _) (Col_lowInd _)
  have hμ := Col_lowInd A
  have hρ := Col_one
  have hAa : 0 ≤ A / a := by positivity
  have hA2A : A / a ≤ 2 * A := by rw [div_le_iff₀ ha0]; nlinarith
  unfold J
  have ii : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      IntervalIntegrable (cost a (lowInd A) (fun _ => 1) r) volume u v :=
    fun u v hu huv => ii_cost hμ hρ hr hu huv
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (A / a) le_rfl hAa)
      (ii (A / a) a hAa (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (A / a) (2 * A) hAa hA2A)
      (ii (2 * A) a (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (2 * A) (A + B) (by linarith) (by linarith))
      (ii (A + B) a (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (A + B) 1 (by linarith) hAB1)
      (ii 1 a (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii 1 (2 * B) (by norm_num) h2B)
      (ii (2 * B) a (by linarith) h2Ba)]
  -- the colour of a coupled sum above `A/a` is blue
  have hμ0 : ∀ ω, A / a ≤ ω → lowInd A (a * ω) = 0 := by
    intro ω hω
    have k : A ≤ a * ω := by rw [mul_comm]; exact (div_le_iff₀ ha0).mp hω
    unfold lowInd; rw [if_neg (not_lt.mpr k)]
  have hcostB : ∀ ω, A / a ≤ ω → ω ≤ 1 → cost a (lowInd A) (fun _ => 1) r ω = BB r ω := by
    intro ω h1 h2
    unfold cost; rw [if_pos h2, hμ0 ω h1]; ring
  have hcostR : ∀ ω, 1 < ω → cost a (lowInd A) (fun _ => 1) r ω = RR r ω := by
    intro ω h1
    unfold cost; rw [if_neg (not_le.mpr h1)]; ring
  -- I1: tiny sums, cost ≤ ω
  have I1 : ∫ ω in (0:ℝ)..(A / a), cost a (lowInd A) (fun _ => 1) r ω ≤ (A / a) ^ 2 / 2 := by
    have h := intervalIntegral.integral_mono_on hAa (ii 0 (A / a) le_rfl hAa)
      intervalIntegral.intervalIntegrable_id (fun ω hω => cost_le hμ hρ hr hω.1)
    rw [integral_id] at h; linarith
  -- I2: no blue pairs below `2A`
  have I2 : ∫ ω in (A / a)..(2 * A), cost a (lowInd A) (fun _ => 1) r ω ≤ 0 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hA2A (ii _ _ hAa hA2A)
      (intervalIntegrable_const (c := (0:ℝ))) (fun ω hω => by
        rw [hcostB ω hω.1.le (by linarith [hω.2])]
        have hBB : BB r ω = 0 := by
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
  have I3 : ∫ ω in (2 * A)..(A + B), cost a (lowInd A) (fun _ => 1) r ω ≤ (B - A) ^ 2 / (2 * a ^ 2) := by
    have h := intervalIntegral.integral_mono_on (by linarith : 2 * A ≤ A + B)
      (ii _ _ (by linarith) (by linarith))
      ((by fun_prop : Continuous fun ω : ℝ => 1 / a ^ 2 * ω + (-(2 * A) / a ^ 2)).intervalIntegrable _ _)
      (fun ω hω => by
        rw [hcostB ω (by linarith [hω.1]) (by linarith [hω.2])]
        have := BB2_lo ha1 hA hAB hω.1 hω.2
        have e : (ω - 2 * A) / a ^ 2 = 1 / a ^ 2 * ω + (-(2 * A) / a ^ 2) := by ring
        linarith)
    rw [int_affine] at h
    have e : 1 / a ^ 2 * ((A + B) ^ 2 - (2 * A) ^ 2) / 2 + -(2 * A) / a ^ 2 * (A + B - 2 * A)
        = (B - A) ^ 2 / (2 * a ^ 2) := by field_simp; ring
    linarith
  -- I4: `[A + B, 1]`
  have I4 : ∫ ω in (A + B)..1, cost a (lowInd A) (fun _ => 1) r ω
      ≤ (1 - A - B) ^ 2 / a + ((B - A) ^ 2 - (2 * B - 1) ^ 2) / (2 * a ^ 2) := by
    have h := intervalIntegral.integral_mono_on hAB1 (ii _ _ (by linarith) hAB1)
      ((by fun_prop : Continuous fun ω : ℝ =>
        (2 / a - 1 / a ^ 2) * ω + (-(2 / a) * (A + B) + 2 * B / a ^ 2)).intervalIntegrable _ _)
      (fun ω hω => by
        rw [hcostB ω (by linarith [hω.1]) hω.2]
        have := BB2_mid ha1 hA hAB hω.1 (by linarith [hω.2])
        have e : 2 / a * (ω - A - B) + (2 * B - ω) / a ^ 2
            = (2 / a - 1 / a ^ 2) * ω + (-(2 / a) * (A + B) + 2 * B / a ^ 2) := by ring
        linarith)
    rw [int_affine] at h
    have e : (2 / a - 1 / a ^ 2) * (1 ^ 2 - (A + B) ^ 2) / 2
        + (-(2 / a) * (A + B) + 2 * B / a ^ 2) * (1 - (A + B))
        = (1 - A - B) ^ 2 / a + ((B - A) ^ 2 - (2 * B - 1) ^ 2) / (2 * a ^ 2) := by
      field_simp; ring
    linarith
  -- I5: `[1, 2B]`, red free sums
  have I5 : ∫ ω in (1:ℝ)..(2 * B), cost a (lowInd A) (fun _ => 1) r ω
      ≤ (1 - 1 / a) ^ 2 * (2 * B - 1) ^ 2 / 2 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo h2B (ii _ _ (by norm_num) h2B)
      ((by fun_prop : Continuous fun ω : ℝ =>
        (-(1 - 1 / a) ^ 2) * ω + (1 - 1 / a) ^ 2 * (2 * B)).intervalIntegrable _ _)
      (fun ω hω => by
        rw [hcostR ω hω.1]
        have := RR2_hi ha1 hA hAB (ω := ω) (by linarith [hω.1]) hω.2.le
        have e : (1 - 1 / a) ^ 2 * (2 * B - ω) = (-(1 - 1 / a) ^ 2) * ω + (1 - 1 / a) ^ 2 * (2 * B) := by
          ring
        linarith)
    rw [int_affine] at h
    have e : (-(1 - 1 / a) ^ 2) * ((2 * B) ^ 2 - 1 ^ 2) / 2 + (1 - 1 / a) ^ 2 * (2 * B) * (2 * B - 1)
        = (1 - 1 / a) ^ 2 * (2 * B - 1) ^ 2 / 2 := by ring
    linarith
  -- I6: no red pairs above `2B`
  have I6 : ∫ ω in (2 * B)..a, cost a (lowInd A) (fun _ => 1) r ω ≤ 0 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo h2Ba (ii _ _ (by linarith) h2Ba)
      (intervalIntegrable_const (c := (0:ℝ))) (fun ω hω => by
        rw [hcostR ω (by linarith [hω.1])]
        have hRR : RR r ω = 0 := by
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
  have e1 : (A / a) ^ 2 / 2 = A ^ 2 / (2 * a ^ 2) := by field_simp
  linarith

/-- `D'(a) = 4a² + 2a − 1` -/
def Dp (a : ℝ) : ℝ := 4 * a ^ 2 + 2 * a - 1

/-- **the matching upper bound for the third-order term**: with `A = 2a²/D'`, `B = (2a² + a)/D'`,
  `J ≤ 1/(2D')`, i.e. `8a² J ≤ 4a²/(4a² + 2a − 1)` -/
theorem J_two_opt (ha : 2 ≤ a) :
    8 * a ^ 2 * J a (lowInd (2 * a ^ 2 / Dp a)) (lowInd ((2 * a ^ 2 + a) / Dp a)) (fun _ => 1)
      ≤ 4 * a ^ 2 / Dp a := by
  have ha0 : 0 < a := by linarith
  have hD : 0 < Dp a := by unfold Dp; nlinarith
  set A := 2 * a ^ 2 / Dp a with hA
  set B := (2 * a ^ 2 + a) / Dp a with hB
  have hA0 : 0 < A := by rw [hA]; positivity
  have hAB : A < B := by rw [hA, hB]; exact div_lt_div_of_pos_right (by linarith) hD
  have hAB1 : A + B ≤ 1 := by
    rw [hA, hB, ← add_div, div_le_one hD]; unfold Dp; linarith
  have h2B : 1 ≤ 2 * B := by
    rw [hB, mul_div_assoc', le_div_iff₀ hD]; unfold Dp; linarith
  have h2Ba : 2 * B ≤ a := by
    rw [hB, mul_div_assoc', div_le_iff₀ hD]; unfold Dp; nlinarith
  have h := J_two ha hA0 hAB hAB1 h2B h2Ba
  have h8 := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 8 * a ^ 2)
  have e : 8 * a ^ 2 * (A ^ 2 / (2 * a ^ 2) + (B - A) ^ 2 / (2 * a ^ 2) + (1 - A - B) ^ 2 / a
        + ((B - A) ^ 2 - (2 * B - 1) ^ 2) / (2 * a ^ 2) + (1 - 1 / a) ^ 2 * (2 * B - 1) ^ 2 / 2)
      = 4 * a ^ 2 / Dp a := by
    have hD' := hD.ne'
    rw [hA, hB]; field_simp; unfold Dp; ring
  linarith

/-- the upper bound for the minimum: `8a² J_min(a) ≤ 4a²/(4a² + 2a − 1)` (`a ≥ 2`) -/
theorem Jmin_upper_third (ha : 2 ≤ a) : 8 * a ^ 2 * Jmin a ≤ 4 * a ^ 2 / (4 * a ^ 2 + 2 * a - 1) := by
  have ha0 : 0 < a := by linarith
  have hbdd : BddBelow {x | ∃ μ q ρ : ℝ → ℝ, Col μ ∧ Col q ∧ Col ρ ∧ x = J a μ q ρ} :=
    ⟨0, by rintro x ⟨μ, q, ρ, hμ, hq, hρ, rfl⟩; exact J_nonneg hμ hq hρ (by linarith)⟩
  have h : Jmin a ≤ J a (lowInd (2 * a ^ 2 / Dp a)) (lowInd ((2 * a ^ 2 + a) / Dp a)) (fun _ => 1) :=
    csInf_le hbdd ⟨lowInd (2 * a ^ 2 / Dp a), lowInd ((2 * a ^ 2 + a) / Dp a), fun _ => 1,
      Col_lowInd _, Col_lowInd _, Col_one, rfl⟩
  have h2 := J_two_opt ha
  have h3 : 8 * a ^ 2 * Jmin a ≤ 8 * a ^ 2 * J a (lowInd (2 * a ^ 2 / Dp a))
      (lowInd ((2 * a ^ 2 + a) / Dp a)) (fun _ => 1) := mul_le_mul_of_nonneg_left h (by positivity)
  have hDp : Dp a = 4 * a ^ 2 + 2 * a - 1 := rfl
  rw [hDp] at h2 h3
  linarith

/-- **two-sided bound, third order**:
  `1 − 1/(2a) + 1/(2a²) − 2/a³ ≤ 8a² J_min(a) ≤ 4a²/(4a² + 2a − 1)` for `a ≥ 32768` -/
theorem Jmin_third_bounds (ha : 32768 ≤ a) :
    1 - 1 / (2 * a) + 1 / (2 * a ^ 2) - 2 / a ^ 3 ≤ 8 * a ^ 2 * Jmin a
      ∧ 8 * a ^ 2 * Jmin a ≤ 4 * a ^ 2 / (4 * a ^ 2 + 2 * a - 1) := by
  have ha0 : 0 < a := by linarith
  have h8 : 0 < 8 * a ^ 2 := by positivity
  have hne : {x | ∃ μ q ρ : ℝ → ℝ, Col μ ∧ Col q ∧ Col ρ ∧ x = J a μ q ρ}.Nonempty :=
    ⟨_, half, half, fun _ => 1, Col_half, Col_half, Col_one, rfl⟩
  constructor
  · have hlow : (1 - 1 / (2 * a) + 1 / (2 * a ^ 2) - 2 / a ^ 3) / (8 * a ^ 2) ≤ Jmin a := by
      apply le_csInf hne
      rintro x ⟨μ, q, ρ, hμ, hq, hρ, rfl⟩
      rw [div_le_iff₀ h8]
      have := J_third_order hμ hq hρ ha; linarith
    rw [div_le_iff₀ h8] at hlow; linarith
  · exact Jmin_upper_third (by linarith)

/-- **the third-order term**: `a² (8a² J_min(a) − 1 + 1/(2a)) → 1/2` -/
theorem Jmin_third_order :
    Filter.Tendsto (fun a => a ^ 2 * (8 * a ^ 2 * Jmin a - (1 - 1 / (2 * a)))) Filter.atTop
      (nhds (1 / 2)) := by
  -- lower function: 1/2 − 2/a
  have hlow : Filter.Tendsto (fun a : ℝ => 1 / 2 - 2 / a) Filter.atTop (nhds (1 / 2)) := by
    have h1 : Filter.Tendsto (fun a : ℝ => 2 / a) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (2:ℝ))).div_atTop Filter.tendsto_id
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h1
  -- upper function: a(4a − 1)/(2(4a² + 2a − 1)) = (4 − 1/a)/(8 + 4/a − 2/a²)
  have hup : Filter.Tendsto (fun a : ℝ => (4 - 1 / a) / (8 + 4 / a - 2 / a ^ 2)) Filter.atTop
      (nhds (1 / 2)) := by
    have h1 : Filter.Tendsto (fun a : ℝ => 1 / a) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1:ℝ))).div_atTop Filter.tendsto_id
    have h2 : Filter.Tendsto (fun a : ℝ => 4 / a) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (4:ℝ))).div_atTop Filter.tendsto_id
    have h3 : Filter.Tendsto (fun a : ℝ => 2 / a ^ 2) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (2:ℝ))).div_atTop
        (Filter.tendsto_pow_atTop (n := 2) (by norm_num) : Filter.Tendsto (fun a : ℝ => a ^ 2)
          Filter.atTop Filter.atTop)
    have hn := (tendsto_const_nhds (x := (4:ℝ))).sub h1
    have hd := ((tendsto_const_nhds (x := (8:ℝ))).add h2).sub h3
    simp only [sub_zero, add_zero] at hn hd
    have := hn.div hd (by norm_num)
    convert this using 2; norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
  · filter_upwards [Filter.eventually_ge_atTop 32768] with a ha
    have h := (Jmin_third_bounds ha).1
    have ha0 : 0 < a := by linarith
    have e : 1 / 2 - 2 / a = a ^ 2 * ((1 - 1 / (2 * a) + 1 / (2 * a ^ 2) - 2 / a ^ 3) - (1 - 1 / (2 * a))) := by
      field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 32768] with a ha
    have h := (Jmin_third_bounds ha).2
    have hDp : Dp a = 4 * a ^ 2 + 2 * a - 1 := rfl
    rw [← hDp] at h
    have ha0 : 0 < a := by linarith
    have hD : 0 < Dp a := by unfold Dp; nlinarith
    have hD' := hD.ne'
    have hden : 8 + 4 / a - 2 / a ^ 2 ≠ 0 := by
      have : 2 / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have : 0 ≤ 4 / a := by positivity
      linarith
    have e : (4 - 1 / a) / (8 + 4 / a - 2 / a ^ 2)
        = a ^ 2 * (4 * a ^ 2 / Dp a - (1 - 1 / (2 * a))) := by
      rw [div_eq_iff hden]; field_simp; unfold Dp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Asym
