/-
  Asym.DiscBound — the discrete–continuum comparison (PROOF_ASYMPTOTIC.md §1.3, Lemma 0).

  For n = A²m and the step colouring (μ, q, ρ) of `Asym.DiscStep`:
        m² · J(μ, q, ρ)  ≤  monoTriples A n col + 3n.
  J = ∫ BB + ∫ c·(2Q − ω).  On each block (resp. each sum cell) the integrand is bounded by
  its value at the block end, where Q is exact; the discrete sums of `mono_decomp` are then
  matched block by block.  The errors are A² per block (term 1) and 2A per sum (term 2).
-/
import Asym.DiscStep

open MeasureTheory Set Finset

noncomputable section

namespace Asym

variable {A m : ℕ} {col : ℕ → Bool}

/-- splitting `[0, A]` into the `m` blocks -/
lemma int_blocks (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : ∀ u v, IntervalIntegrable f volume u v) :
    ∫ x in (0:ℝ)..A, f x
      = ∑ k ∈ range m, ∫ x in ((k:ℝ) * A / m)..(((k:ℝ) + 1) * A / m), f x := by
  have hm0 : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun k : ℕ => (k:ℝ) * A / m) (n := m) (fun k _ => hf _ _)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_div] at h
  rw [show (m:ℝ) * A / m = A by field_simp] at h
  exact h.symm

/-- splitting `[0, A]` into the `A m` sum cells -/
lemma int_cells (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : ∀ u v, IntervalIntegrable f volume u v) :
    ∫ x in (0:ℝ)..A, f x = ∑ s ∈ range (A * m), ∫ x in ((s:ℝ) / m)..(((s:ℝ) + 1) / m), f x := by
  have hm0 : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun s : ℕ => (s:ℝ) / m) (n := A * m) (fun k _ => hf _ _)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, Nat.cast_mul] at h
  rw [show (A:ℝ) * m / m = A by field_simp] at h
  exact h.symm

lemma sum_range_blocks (A m : ℕ) (φ : ℕ → ℝ) :
    ∑ i ∈ range (A * m), φ i = ∑ k ∈ range m, ∑ j ∈ range A, φ (A * k + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show A * (m + 1) = A * m + A by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma rb_le_one (hA : 1 ≤ A) (k : ℕ) : rb A col (k + 1) ≤ 1 := by
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  have h := rb_mul (col := col) hA k
  have h2 := sum_range_fr_le col (A * k) A
  nlinarith

lemma rb_nonneg (hA : 1 ≤ A) (k : ℕ) : 0 ≤ rb A col (k + 1) := by
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  have h := rb_mul (col := col) hA k
  have h2 := sum_range_fr_nonneg col (A * k) A
  nlinarith

lemma cS_abs (ω : ℝ) : |cS A m col ω| ≤ 1 := by
  unfold cS; rw [abs_of_nonneg (fr_nonneg _ _)]; exact fr_le_one _ _

/-! ## Term 1: the blue pairs -/

theorem term1 (hA : 1 ≤ A) (hm : 1 ≤ m) :
    (m:ℝ) ^ 2 * ∫ ω in (0:ℝ)..A, BB (rd A (muS A m col) (qS A m col)) ω
      ≤ ∑ i ∈ range (A * m), (1 - fr col (i + 1)) * Gs col (A * m - (i + 1))
        + (A:ℝ) ^ 2 * m := by
  set r := rd A (muS A m col) (qS A m col) with hr_def
  have hr : Col r := col_rd_step hA m col
  have hb : Col (fun x => 1 - r x) := hr.compl
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hF : ∫ ω in (0:ℝ)..A, BB r ω
      = ∫ ξ in (0:ℝ)..A, (1 - r ξ) * Q (fun x => 1 - r x) (A - ξ) :=
    int_RR_tri hb hA0.le
  have hcQ : Continuous (fun ξ => Q (fun x => 1 - r x) (A - ξ)) :=
    (continuous_Q hb).comp (continuous_const.sub continuous_id)
  have hi : ∀ u v, IntervalIntegrable (fun ξ => (1 - r ξ) * Q (fun x => 1 - r x) (A - ξ))
      volume u v := fun u v => (ii_col hb u v).mul_continuousOn hcQ.continuousOn
  rw [hF, int_blocks hm hi, Finset.mul_sum]
  -- the discrete side, block by block
  rw [sum_range_blocks A m (fun i => (1 - fr col (i + 1)) * Gs col (A * m - (i + 1)))]
  have hAm : (A:ℝ) ^ 2 * m = ∑ k ∈ range m, (A:ℝ) ^ 2 := by simp; ring
  rw [hAm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  simp only [Finset.mem_range] at hk
  -- continuum block: bound by the value at the left end
  have hle : (k:ℝ) * A / m ≤ ((k:ℝ) + 1) * A / m := by gcongr; linarith
  have hbl : ∫ ξ in ((k:ℝ) * A / m)..(((k:ℝ) + 1) * A / m),
        (1 - r ξ) * Q (fun x => 1 - r x) (A - ξ)
      ≤ (A / m) * ((1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (A - k * A / m)) := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun ξ => (1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (A - ξ)) ?_]
    · have h := intervalIntegral.integral_mono_on hle
        ((intervalIntegrable_const (μ := volume)).mul_continuousOn hcQ.continuousOn)
        (intervalIntegrable_const (c := (1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (A - k * A / m)))
        (fun ξ hξ => mul_le_mul_of_nonneg_left
          (Q_mono hb (by linarith [hξ.1])) (by linarith [rb_le_one (col := col) hA k]))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      have e : ((k:ℝ) + 1) * A / m - k * A / m = A / m := by ring
      rw [e] at h
      exact h
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hle] at hξ
    show (1 - r ξ) * _ = _
    rw [hr_def, rd_on_block hA hm hξ.1 hξ.2]
  -- the value at the block end
  have hQ : Q (fun x => 1 - r x) (A - k * A / m) = Gs col (A * (m - k)) / m := by
    have e : (A:ℝ) - k * A / m = ((m - k : ℕ) : ℝ) * A / m := by
      rw [Nat.cast_sub hk.le]; field_simp
    rw [e, hr_def, Qb_blk hA hm]
  have hblock : (A:ℝ) * (1 - rb A col (k + 1)) = ∑ j ∈ range A, (1 - fr col (A * k + j + 1)) := by
    rw [mul_sub, mul_one, rb_mul hA, Finset.sum_sub_distrib]; simp
  -- the discrete block
  have hdisc : (∑ j ∈ range A, (1 - fr col (A * k + j + 1))) * Gs col (A * (m - k))
      ≤ ∑ j ∈ range A, (1 - fr col (A * k + j + 1)) * Gs col (A * m - (A * k + j + 1))
        + (A:ℝ) ^ 2 := by
    have h1 : ∀ j ∈ range A, (1 - fr col (A * k + j + 1)) * Gs col (A * (m - k))
        ≤ (1 - fr col (A * k + j + 1)) * Gs col (A * m - (A * k + j + 1))
          + (1 - fr col (A * k + j + 1)) * A := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hkm : A * k + j + 1 ≤ A * m := by
        have : A * (k + 1) ≤ A * m := Nat.mul_le_mul_left A hk
        nlinarith
      have hle' : A * m - (A * k + j + 1) ≤ A * (m - k) := by
        rw [Nat.mul_sub]; omega
      have hG := Gs_le_add col hle'
      have hd : ((A * (m - k) - (A * m - (A * k + j + 1)) : ℕ) : ℝ) ≤ A := by
        have : A * (m - k) - (A * m - (A * k + j + 1)) ≤ A := by rw [Nat.mul_sub]; omega
        exact_mod_cast this
      have hg0 : 0 ≤ 1 - fr col (A * k + j + 1) := by linarith [fr_le_one col (A * k + j + 1)]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hg0
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib] at h2
    rw [Finset.sum_mul]
    have h3 : ∑ j ∈ range A, (1 - fr col (A * k + j + 1)) * (A:ℝ) ≤ (A:ℝ) ^ 2 := by
      rw [← Finset.sum_mul]
      have := sum_range_gr_le col (A * k) A
      have := sum_range_gr_nonneg col (A * k) A
      nlinarith
    linarith
  -- combine
  have hcomb : (m:ℝ) ^ 2 * ((A / m) * ((1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (A - k * A / m)))
      = (∑ j ∈ range A, (1 - fr col (A * k + j + 1))) * Gs col (A * (m - k)) := by
    rw [hQ, ← hblock]; field_simp
  have hm2 : (0:ℝ) ≤ (m:ℝ) ^ 2 := by positivity
  calc (m:ℝ) ^ 2 * ∫ ξ in ((k:ℝ) * A / m)..(((k:ℝ) + 1) * A / m),
          (1 - r ξ) * Q (fun x => 1 - r x) (A - ξ)
      ≤ (m:ℝ) ^ 2 * ((A / m) * ((1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (A - k * A / m))) :=
        mul_le_mul_of_nonneg_left hbl hm2
    _ = (∑ j ∈ range A, (1 - fr col (A * k + j + 1))) * Gs col (A * (m - k)) := hcomb
    _ ≤ _ := hdisc

/-! ## Term 2: the colour of the sums -/

theorem term2 (hA : 1 ≤ A) (hm : 1 ≤ m) :
    (m:ℝ) ^ 2 * ∫ ω in (0:ℝ)..A,
        cS A m col ω * (2 * Q (rd A (muS A m col) (qS A m col)) ω - ω)
      ≤ ∑ s ∈ range (A * m), fr col (A * (s + 1)) * (2 * Fs col s - s)
        + 2 * (A:ℝ) * (A * m) := by
  set r := rd A (muS A m col) (qS A m col) with hr_def
  have hr : Col r := col_rd_step hA m col
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hc2 : Continuous (fun ω => 2 * Q r ω - ω) :=
    (continuous_const.mul (continuous_Q hr)).sub continuous_id
  have hcS : ∀ u v, IntervalIntegrable (cS A m col) volume u v :=
    fun u v => ii_of_bound (C := 1) (measurable_cS A m col) (fun ω => cS_abs ω) u v
  have hi : ∀ u v, IntervalIntegrable (fun ω => cS A m col ω * (2 * Q r ω - ω)) volume u v :=
    fun u v => (hcS u v).mul_continuousOn hc2.continuousOn
  rw [int_cells hm hi, Finset.mul_sum]
  have hAm : 2 * (A:ℝ) * (A * m) = ∑ s ∈ range (A * m), 2 * (A:ℝ) := by
    simp; ring
  rw [hAm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s hs
  simp only [Finset.mem_range] at hs
  have hle : (s:ℝ) / m ≤ ((s:ℝ) + 1) / m := by gcongr; linarith
  -- the cell integral
  have hcell : ∫ ω in ((s:ℝ) / m)..(((s:ℝ) + 1) / m), cS A m col ω * (2 * Q r ω - ω)
      ≤ (1 / m) * (fr col (A * (s + 1)) * (2 * Q r ((s + 1) / m) - s / m)) := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun ω => fr col (A * (s + 1)) * (2 * Q r ω - ω)) ?_]
    · have h := intervalIntegral.integral_mono_on hle
        ((intervalIntegrable_const (μ := volume)).mul_continuousOn hc2.continuousOn)
        (intervalIntegrable_const (c := fr col (A * (s + 1)) * (2 * Q r ((s + 1) / m) - s / m)))
        (fun ω hω => mul_le_mul_of_nonneg_left
          (by linarith [Q_mono hr hω.2, hω.1]) (fr_nonneg _ _))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      have e : ((s:ℝ) + 1) / m - s / m = 1 / m := by ring
      rw [e] at h
      exact h
    refine Filter.Eventually.of_forall (fun ω hω => ?_)
    rw [Set.uIoc_of_le hle] at hω
    show cS A m col ω * _ = _
    rw [cS_on_cell hm hω.1 hω.2]
  -- red mass up to the next block end
  have hQ : (m:ℝ) * Q r ((s + 1) / m) ≤ Fs col s + A := by
    have hdm := Nat.div_add_mod (s + A) A
    have hmod := Nat.mod_lt (s + A) (show 0 < A by omega)
    set k := (s + A) / A with hk
    have hk1 : s + 1 ≤ A * k := by omega
    have hk2 : A * k ≤ s + A := by omega
    have h1 : Q r ((s + 1) / m) ≤ Q r ((k:ℝ) * A / m) := by
      apply Q_mono hr
      have : ((s:ℝ) + 1) ≤ (k:ℝ) * A := by
        have : (s + 1 : ℕ) ≤ k * A := by rw [mul_comm]; exact hk1
        exact_mod_cast this
      gcongr
    rw [hr_def, Q_blk hA hm k] at h1
    have h2 := Fs_le_add col (show s ≤ A * k by omega)
    have h3 : ((A * k - s : ℕ) : ℝ) ≤ A := by
      have : A * k - s ≤ A := by omega
      exact_mod_cast this
    rw [← hr_def] at h1
    have h4 : (m:ℝ) * Q r ((s + 1) / m) ≤ Fs col (A * k) := by
      have := mul_le_mul_of_nonneg_left h1 hm0.le
      rwa [mul_div_cancel₀ _ hm0.ne'] at this
    linarith
  have hf0 := fr_nonneg col (A * (s + 1))
  have hf1 := fr_le_one col (A * (s + 1))
  have hm2 : (0:ℝ) ≤ (m:ℝ) ^ 2 := by positivity
  calc (m:ℝ) ^ 2 * ∫ ω in ((s:ℝ) / m)..(((s:ℝ) + 1) / m), cS A m col ω * (2 * Q r ω - ω)
      ≤ (m:ℝ) ^ 2 * ((1 / m) * (fr col (A * (s + 1)) * (2 * Q r ((s + 1) / m) - s / m))) :=
        mul_le_mul_of_nonneg_left hcell hm2
    _ = fr col (A * (s + 1)) * (2 * ((m:ℝ) * Q r ((s + 1) / m)) - s) := by
        field_simp
    _ ≤ fr col (A * (s + 1)) * (2 * (Fs col s + A) - s) :=
        mul_le_mul_of_nonneg_left (by linarith) hf0
    _ ≤ fr col (A * (s + 1)) * (2 * Fs col s - s) + 2 * (A:ℝ) := by
        nlinarith

/-! ## The comparison -/

/-- **Lemma 0 (discrete → continuum)** for `n = A²m`:  `m² J ≤ #mono + 3A²m`. -/
theorem disc_reduction (hA : 1 ≤ A) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (m:ℝ) ^ 2 * J A (muS A m col) (qS A m col) (rhoS A m col)
      ≤ (monoTriples A (A * A * m) col : ℝ) + 3 * ((A:ℝ) ^ 2 * m) := by
  set r := rd A (muS A m col) (qS A m col) with hr_def
  have hr : Col r := col_rd_step hA m col
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  -- J = ∫ BB + ∫ c (2Q − ω)
  have hc2 : Continuous (fun ω => 2 * Q r ω - ω) :=
    (continuous_const.mul (continuous_Q hr)).sub continuous_id
  have hcS : IntervalIntegrable (cS A m col) volume 0 A :=
    ii_of_bound (C := 1) (measurable_cS A m col) (fun ω => cS_abs ω) 0 A
  have hBB : IntervalIntegrable (BB r) volume 0 A :=
    ii_of_bound_on (measurable_BB hr) hA0.le (C := A) (fun ω hω => by
      rw [abs_of_nonneg (BB_nonneg hr hω.1)]; exact (BB_le hr hω.1).trans hω.2)
  have hJ : J A (muS A m col) (qS A m col) (rhoS A m col)
      = (∫ ω in (0:ℝ)..A, BB r ω) + ∫ ω in (0:ℝ)..A, cS A m col ω * (2 * Q r ω - ω) := by
    unfold J
    rw [← intervalIntegral.integral_add hBB (hcS.mul_continuousOn hc2.continuousOn)]
    apply intervalIntegral.integral_congr
    intro ω _
    exact cost_step hA m col ω
  have h1 := term1 (col := col) hA hm
  have h2 := term2 (col := col) hA hm
  rw [← hr_def] at h1 h2
  have hdec := mono_decomp hA (A * A * m) col
  have hN : A * A * m / A = A * m := by
    rw [mul_assoc]; exact Nat.mul_div_cancel_left (A * m) (by omega)
  rw [hN] at hdec
  rw [hJ, mul_add, hdec]
  linarith

end Asym
