/-
  Asym.DiscRev — the comparison in the other direction, for the upper bound.

  For n = A²m and the step colouring (μ, q, ρ) of `Asym.DiscStep`:
        monoTriples A n col  ≤  m² · J(μ, q, ρ) + 4n.
  Same proof as `disc_reduction`, with each block (resp. sum cell) bounded by the value at its
  other end: A² per block (term 1) and 2A + 1 per sum (term 2).

  Also: `J` does not change if `μ`, `q` change on a countable set and `ρ` changes only on
  `ω ≤ 1` (`J_congr_ctbl`).
-/
import Asym.DiscBound

open MeasureTheory Set Finset

noncomputable section

namespace Asym

/-! ## `J` does not see countable sets -/

lemma RR_congr_ctbl {r r' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable) (h : ∀ x ∉ S, r x = r' x)
    (ω : ℝ) : RR r ω = RR r' ω := by
  unfold RR
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hS.ae_notMem volume, (hS.image (fun s => ω - s)).ae_notMem volume]
    with ξ h1 h2 _
  have h3 : ω - ξ ∉ S := fun hmem => h2 ⟨ω - ξ, hmem, sub_sub_cancel ω ξ⟩
  rw [h ξ h1, h (ω - ξ) h3]

lemma BB_congr_ctbl {r r' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable) (h : ∀ x ∉ S, r x = r' x)
    (ω : ℝ) : BB r ω = BB r' ω := by
  unfold BB
  exact RR_congr_ctbl hS (fun x hx => by rw [h x hx]) ω

/-- **`J` is unchanged** if `μ` and `q` change on a countable set and `ρ` only on `ω ≤ 1` -/
theorem J_congr_ctbl {μ q ρ μ' q' ρ' : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) {S : Set ℝ}
    (hS : S.Countable) (hμ : ∀ x ∉ S, μ x = μ' x) (hq : ∀ x ∉ S, q x = q' x)
    (hρ : ∀ ω, 1 < ω → ρ ω = ρ' ω) :
    J a μ q ρ = J a μ' q' ρ' := by
  have hr : ∀ x ∉ S, rd a μ q x = rd a μ' q' x := by
    intro x hx; unfold rd; rw [hμ x hx, hq x hx]
  unfold J
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(hS.image (fun s => s / a)).ae_notMem volume] with ω hω _
  have hω' : a * ω ∉ S := fun hmem => hω ⟨a * ω, hmem, mul_div_cancel_left₀ ω ha⟩
  unfold cost
  rw [RR_congr_ctbl hS hr ω, BB_congr_ctbl hS hr ω]
  split_ifs with h
  · rw [hμ _ hω']
  · rw [hρ ω (not_le.mp h)]

variable {A m : ℕ} {col : ℕ → Bool}

/-! ## Term 1, the other direction -/

theorem term1_rev (hA : 1 ≤ A) (hm : 1 ≤ m) :
    ∑ i ∈ range (A * m), (1 - fr col (i + 1)) * Gs col (A * m - (i + 1))
      ≤ (m:ℝ) ^ 2 * (∫ ω in (0:ℝ)..A, BB (rd A (muS A m col) (qS A m col)) ω)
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
  rw [sum_range_blocks A m (fun i => (1 - fr col (i + 1)) * Gs col (A * m - (i + 1)))]
  have hAm : (A:ℝ) ^ 2 * m = ∑ k ∈ range m, (A:ℝ) ^ 2 := by simp; ring
  rw [hAm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  simp only [Finset.mem_range] at hk
  have hle : (k:ℝ) * A / m ≤ ((k:ℝ) + 1) * A / m := by gcongr; linarith
  -- continuum block: bounded below by the value at the right end
  have hbl : (A / m) * ((1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (A - ((k:ℝ) + 1) * A / m))
      ≤ ∫ ξ in ((k:ℝ) * A / m)..(((k:ℝ) + 1) * A / m),
        (1 - r ξ) * Q (fun x => 1 - r x) (A - ξ) := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun ξ => (1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (A - ξ)) ?_]
    · have h := intervalIntegral.integral_mono_on hle
        (intervalIntegrable_const
          (c := (1 - rb A col (k + 1)) * Q (fun x => 1 - r x) (A - ((k:ℝ) + 1) * A / m)))
        ((intervalIntegrable_const (μ := volume)).mul_continuousOn hcQ.continuousOn)
        (fun ξ hξ => mul_le_mul_of_nonneg_left
          (Q_mono hb (by linarith [hξ.2])) (by linarith [rb_le_one (col := col) hA k]))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      have e : ((k:ℝ) + 1) * A / m - k * A / m = A / m := by ring
      rw [e] at h
      exact h
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hle] at hξ
    show (1 - r ξ) * _ = _
    rw [hr_def, rd_on_block hA hm hξ.1 hξ.2]
  -- the value at the block end
  have hQ : Q (fun x => 1 - r x) (A - ((k:ℝ) + 1) * A / m) = Gs col (A * (m - (k + 1))) / m := by
    have e : (A:ℝ) - ((k:ℝ) + 1) * A / m = ((m - (k + 1) : ℕ) : ℝ) * A / m := by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp
    rw [e, hr_def, Qb_blk hA hm]
  have hblock : (A:ℝ) * (1 - rb A col (k + 1)) = ∑ j ∈ range A, (1 - fr col (A * k + j + 1)) := by
    rw [mul_sub, mul_one, rb_mul hA, Finset.sum_sub_distrib]; simp
  -- the discrete block
  have hdisc : ∑ j ∈ range A, (1 - fr col (A * k + j + 1)) * Gs col (A * m - (A * k + j + 1))
      ≤ (∑ j ∈ range A, (1 - fr col (A * k + j + 1))) * Gs col (A * (m - (k + 1)))
        + (A:ℝ) ^ 2 := by
    have h1 : ∀ j ∈ range A, (1 - fr col (A * k + j + 1)) * Gs col (A * m - (A * k + j + 1))
        ≤ (1 - fr col (A * k + j + 1)) * Gs col (A * (m - (k + 1)))
          + (1 - fr col (A * k + j + 1)) * A := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have e1 : A * (k + 1) = A * k + A := by ring
      have hkm : A * (k + 1) ≤ A * m := Nat.mul_le_mul_left A hk
      have hle' : A * (m - (k + 1)) ≤ A * m - (A * k + j + 1) := by
        rw [Nat.mul_sub]; omega
      have hG := Gs_le_add col hle'
      have hd : ((A * m - (A * k + j + 1) - A * (m - (k + 1)) : ℕ) : ℝ) ≤ A := by
        have : A * m - (A * k + j + 1) - A * (m - (k + 1)) ≤ A := by rw [Nat.mul_sub]; omega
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
  have hcomb : (m:ℝ) ^ 2 * ((A / m) * ((1 - rb A col (k + 1))
        * Q (fun x => 1 - r x) (A - ((k:ℝ) + 1) * A / m)))
      = (∑ j ∈ range A, (1 - fr col (A * k + j + 1))) * Gs col (A * (m - (k + 1))) := by
    rw [hQ, ← hblock]; field_simp
  have hm2 : (0:ℝ) ≤ (m:ℝ) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left hbl hm2
  calc ∑ j ∈ range A, (1 - fr col (A * k + j + 1)) * Gs col (A * m - (A * k + j + 1))
      ≤ (∑ j ∈ range A, (1 - fr col (A * k + j + 1))) * Gs col (A * (m - (k + 1)))
          + (A:ℝ) ^ 2 := hdisc
    _ ≤ (m:ℝ) ^ 2 * (∫ ξ in ((k:ℝ) * A / m)..(((k:ℝ) + 1) * A / m),
          (1 - r ξ) * Q (fun x => 1 - r x) (A - ξ)) + (A:ℝ) ^ 2 := by
        rw [← hcomb]; linarith

/-! ## Term 2, the other direction -/

theorem term2_rev (hA : 1 ≤ A) (hm : 1 ≤ m) :
    ∑ s ∈ range (A * m), fr col (A * (s + 1)) * (2 * Fs col s - s)
      ≤ (m:ℝ) ^ 2 * (∫ ω in (0:ℝ)..A,
          cS A m col ω * (2 * Q (rd A (muS A m col) (qS A m col)) ω - ω))
        + (2 * (A:ℝ) + 1) * (A * m) := by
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
  have hAm : (2 * (A:ℝ) + 1) * (A * m) = ∑ s ∈ range (A * m), (2 * (A:ℝ) + 1) := by
    simp; ring
  rw [hAm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s hs
  simp only [Finset.mem_range] at hs
  have hle : (s:ℝ) / m ≤ ((s:ℝ) + 1) / m := by gcongr; linarith
  -- the cell integral, bounded below
  have hcell : (1 / m) * (fr col (A * (s + 1)) * (2 * Q r (s / m) - (s + 1) / m))
      ≤ ∫ ω in ((s:ℝ) / m)..(((s:ℝ) + 1) / m), cS A m col ω * (2 * Q r ω - ω) := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun ω => fr col (A * (s + 1)) * (2 * Q r ω - ω)) ?_]
    · have h := intervalIntegral.integral_mono_on hle
        (intervalIntegrable_const (c := fr col (A * (s + 1)) * (2 * Q r (s / m) - (s + 1) / m)))
        ((intervalIntegrable_const (μ := volume)).mul_continuousOn hc2.continuousOn)
        (fun ω hω => mul_le_mul_of_nonneg_left
          (by linarith [Q_mono hr hω.1, hω.2]) (fr_nonneg _ _))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      have e : ((s:ℝ) + 1) / m - s / m = 1 / m := by ring
      rw [e] at h
      exact h
    refine Filter.Eventually.of_forall (fun ω hω => ?_)
    rw [Set.uIoc_of_le hle] at hω
    show cS A m col ω * _ = _
    rw [cS_on_cell hm hω.1 hω.2]
  -- red mass up to the previous block end
  have hQ : Fs col s - A ≤ (m:ℝ) * Q r (s / m) := by
    have hdm := Nat.div_add_mod s A
    have hmod := Nat.mod_lt s (show 0 < A by omega)
    set k := s / A with hk
    have hk1 : A * k ≤ s := by omega
    have h1 : Q r ((k:ℝ) * A / m) ≤ Q r (s / m) := by
      apply Q_mono hr
      have : (k:ℝ) * A ≤ s := by
        have : k * A ≤ s := by rw [mul_comm]; exact hk1
        exact_mod_cast this
      gcongr
    rw [hr_def, Q_blk hA hm k] at h1
    have h2 := Fs_le_add col hk1
    have h3 : ((s - A * k : ℕ) : ℝ) ≤ A := by
      have : s - A * k ≤ A := by omega
      exact_mod_cast this
    rw [← hr_def] at h1
    have h4 : Fs col (A * k) ≤ (m:ℝ) * Q r (s / m) := by
      have := mul_le_mul_of_nonneg_left h1 hm0.le
      rwa [mul_div_cancel₀ _ hm0.ne'] at this
    linarith
  have hf0 := fr_nonneg col (A * (s + 1))
  have hf1 := fr_le_one col (A * (s + 1))
  have hm2 : (0:ℝ) ≤ (m:ℝ) ^ 2 := by positivity
  have hval : (m:ℝ) ^ 2 * ((1 / m) * (fr col (A * (s + 1)) * (2 * Q r (s / m) - (s + 1) / m)))
      = fr col (A * (s + 1)) * (2 * ((m:ℝ) * Q r (s / m)) - (s + 1)) := by
    field_simp
  have h5 : fr col (A * (s + 1)) * (2 * Fs col s - 2 * ((m:ℝ) * Q r (s / m)) + 1)
      ≤ fr col (A * (s + 1)) * (2 * A + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hf0
  have h6 : fr col (A * (s + 1)) * (2 * A + 1) ≤ 2 * A + 1 := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left hcell hm2
  calc fr col (A * (s + 1)) * (2 * Fs col s - s)
      = fr col (A * (s + 1)) * (2 * ((m:ℝ) * Q r (s / m)) - (s + 1))
        + fr col (A * (s + 1)) * (2 * Fs col s - 2 * ((m:ℝ) * Q r (s / m)) + 1) := by ring
    _ ≤ (m:ℝ) ^ 2 * (∫ ω in ((s:ℝ) / m)..(((s:ℝ) + 1) / m), cS A m col ω * (2 * Q r ω - ω))
        + (2 * (A:ℝ) + 1) := by
        rw [← hval]; linarith

/-! ## The comparison -/

/-- **Lemma 0, the other direction**, for `n = A²m`:  `#mono ≤ m² J + 4A²m`. -/
theorem disc_reduction_rev (hA : 1 ≤ A) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (monoTriples A (A * A * m) col : ℝ)
      ≤ (m:ℝ) ^ 2 * J A (muS A m col) (qS A m col) (rhoS A m col) + 4 * ((A:ℝ) ^ 2 * m) := by
  set r := rd A (muS A m col) (qS A m col) with hr
  have hrc : Col r := col_rd_step hA m col
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  have hA1 : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hc2 : Continuous (fun ω => 2 * Q r ω - ω) :=
    (continuous_const.mul (continuous_Q hrc)).sub continuous_id
  have hcS : IntervalIntegrable (cS A m col) volume 0 A :=
    ii_of_bound (C := 1) (measurable_cS A m col) (fun ω => cS_abs ω) 0 A
  have hBB : IntervalIntegrable (BB r) volume 0 A :=
    ii_of_bound_on (measurable_BB hrc) hA0.le (C := A) (fun ω hω => by
      rw [abs_of_nonneg (BB_nonneg hrc hω.1)]; exact (BB_le hrc hω.1).trans hω.2)
  have hJ : J A (muS A m col) (qS A m col) (rhoS A m col)
      = (∫ ω in (0:ℝ)..A, BB r ω) + ∫ ω in (0:ℝ)..A, cS A m col ω * (2 * Q r ω - ω) := by
    unfold J
    rw [← intervalIntegral.integral_add hBB (hcS.mul_continuousOn hc2.continuousOn)]
    apply intervalIntegral.integral_congr
    intro ω _
    exact cost_step hA m col ω
  have h1 := term1_rev (col := col) hA hm
  have h2 := term2_rev (col := col) hA hm
  rw [← hr] at h1 h2
  have hdec := mono_decomp hA (A * A * m) col
  have hN : A * A * m / A = A * m := by
    rw [mul_assoc]; exact Nat.mul_div_cancel_left (A * m) (by omega)
  rw [hN] at hdec
  rw [hJ, mul_add, hdec]
  have hAA : (2 * (A:ℝ) + 1) * (A * m) ≤ 3 * ((A:ℝ) ^ 2 * m) := by
    nlinarith [mul_nonneg (mul_nonneg hA0.le hm0.le) (sub_nonneg.2 hA1)]
  linarith

end Asym
