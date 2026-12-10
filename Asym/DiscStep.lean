/-
  Asym.DiscStep — colour densities of a colouring of [1, n], n = A²m  (position ξ = x/m).

    block k (k ≥ 1)  = positions ξ ∈ ((k−1)A/m, kA/m]  = integers (k−1)A + 1, …, kA;
    μ(ξ) = colour of the multiple kA of the block of ξ,
    q(ξ) = average colour of the A − 1 non-multiples of that block,
    ρ(ω) = colour of the sum z = A⌈mω⌉.

  Then r = μ/A + (1 − 1/A) q is the block average, Q_r(kA/m) = F(kA)/m at the block ends,
  the colour of the sum ω is f(A⌈mω⌉) in both regimes (so cost = BB + c·(2Q − ω)),
  and ∫₀^X RR = ∫₀^X r(ξ) Q(X − ξ) dξ (Fubini on the triangle).
-/
import Asym.DiscCount
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory Set Finset

noncomputable section

namespace Asym

/-- block index (1-based) of the position `ξ` -/
def blk (A m : ℕ) (ξ : ℝ) : ℕ := ⌈(m:ℝ) * ξ / A⌉₊

/-- colour of the multiple of `A` in the block of `ξ` -/
def muS (A m : ℕ) (col : ℕ → Bool) (ξ : ℝ) : ℝ := fr col (A * blk A m ξ)

/-- total colour of the non-multiples of block `k` -/
def nonmul (A : ℕ) (col : ℕ → Bool) (k : ℕ) : ℝ := ∑ j ∈ range (A - 1), fr col (A * (k - 1) + j + 1)

/-- average colour of the non-multiples in the block of `ξ` -/
def qS (A m : ℕ) (col : ℕ → Bool) (ξ : ℝ) : ℝ := nonmul A col (blk A m ξ) / ((A:ℝ) - 1)

/-- colour of the sum `z = A ⌈mω⌉` -/
def rhoS (A m : ℕ) (col : ℕ → Bool) (ω : ℝ) : ℝ := fr col (A * ⌈(m:ℝ) * ω⌉₊)

/-- average colour of block `k` -/
def rb (A : ℕ) (col : ℕ → Bool) (k : ℕ) : ℝ := (∑ j ∈ range A, fr col (A * (k - 1) + j + 1)) / A

variable {A m : ℕ} {col : ℕ → Bool}

lemma measurable_blk (A m : ℕ) : Measurable (blk A m) := by
  unfold blk
  exact ((measurable_const.mul measurable_id).div_const _).nat_ceil

lemma col_muS (A m : ℕ) (col : ℕ → Bool) : Col (muS A m col) := by
  refine ⟨?_, fun _ => fr_nonneg _ _, fun _ => fr_le_one _ _⟩
  exact (measurable_from_nat (f := fun k => fr col (A * k))).comp (measurable_blk A m)

lemma col_rhoS (A m : ℕ) (col : ℕ → Bool) : Col (rhoS A m col) := by
  refine ⟨?_, fun _ => fr_nonneg _ _, fun _ => fr_le_one _ _⟩
  exact (measurable_from_nat (f := fun k => fr col (A * k))).comp
    ((measurable_const.mul measurable_id).nat_ceil)

lemma col_qS (A m : ℕ) (col : ℕ → Bool) : Col (qS A m col) := by
  refine ⟨(measurable_from_nat (f := fun k => nonmul A col k / ((A:ℝ) - 1))).comp
    (measurable_blk A m), fun ξ => ?_, fun ξ => ?_⟩
  · unfold qS nonmul
    rcases le_or_gt A 1 with h | h
    · have : A - 1 = 0 := by omega
      rw [this]; simp
    · have h1 : (0:ℝ) < (A:ℝ) - 1 := by
        have : (2:ℝ) ≤ A := by exact_mod_cast h
        linarith
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => fr_nonneg _ _)) h1.le
  · unfold qS nonmul
    rcases le_or_gt A 1 with h | h
    · have : A - 1 = 0 := by omega
      rw [this]; simp
    · have h1 : (0:ℝ) < (A:ℝ) - 1 := by
        have : (2:ℝ) ≤ A := by exact_mod_cast h
        linarith
      rw [div_le_one h1]
      have h2 : ∑ j ∈ range (A - 1), fr col (A * (blk A m ξ - 1) + j + 1)
          ≤ ∑ j ∈ range (A - 1), (1:ℝ) := Finset.sum_le_sum (fun _ _ => fr_le_one _ _)
      have h3 : ((A - 1 : ℕ) : ℝ) = (A:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      simpa [h3] using h2

/-- the summand colour is the block average -/
lemma rd_blk (hA : 1 ≤ A) {k : ℕ} (hk : 1 ≤ k) :
    fr col (A * k) / A + (1 - 1 / (A:ℝ)) * (nonmul A col k / ((A:ℝ) - 1)) = rb A col k := by
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold rb nonmul
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ]
  have e : (A' + 1) * k' + A' + 1 = (A' + 1) * (k' + 1) := by ring
  rw [e]
  set S := ∑ j ∈ range A', fr col ((A' + 1) * k' + j + 1) with hS
  set F := fr col ((A' + 1) * (k' + 1)) with hF
  have key : (1 - 1 / ((A' + 1 : ℕ) : ℝ)) * (S / (((A' + 1 : ℕ) : ℝ) - 1))
      = S / ((A' + 1 : ℕ) : ℝ) := by
    push_cast
    rw [add_sub_cancel_right]
    rcases Nat.eq_zero_or_pos A' with h | h
    · subst h; simp [hS]
    · have hA' : (0:ℝ) < A' := by exact_mod_cast h
      field_simp
      ring
  rw [key]
  ring

lemma blk_eq (hA : 1 ≤ A) (hm : 1 ≤ m) {k : ℕ} {ξ : ℝ}
    (h1 : (k:ℝ) * A / m < ξ) (h2 : ξ ≤ ((k:ℝ) + 1) * A / m) : blk A m ξ = k + 1 := by
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  unfold blk
  rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
  constructor
  · rw [lt_div_iff₀ hA0]
    rw [div_lt_iff₀ hm0] at h1
    linarith
  · rw [div_le_iff₀ hA0]
    rw [le_div_iff₀ hm0] at h2
    push_cast
    linarith

lemma blk_pos (hA : 1 ≤ A) (hm : 1 ≤ m) {ξ : ℝ} (hξ : 0 < ξ) : 1 ≤ blk A m ξ := by
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  unfold blk
  exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))

/-- the summand colour `r` of the step colouring -/
lemma rd_step (hA : 1 ≤ A) (hm : 1 ≤ m) {ξ : ℝ} (hξ : 0 < ξ) :
    rd A (muS A m col) (qS A m col) ξ = rb A col (blk A m ξ) := by
  unfold rd muS qS
  exact rd_blk hA (blk_pos hA hm hξ)

lemma rd_on_block (hA : 1 ≤ A) (hm : 1 ≤ m) {k : ℕ} {ξ : ℝ}
    (h1 : (k:ℝ) * A / m < ξ) (h2 : ξ ≤ ((k:ℝ) + 1) * A / m) :
    rd A (muS A m col) (qS A m col) ξ = rb A col (k + 1) := by
  have hξ : 0 < ξ := lt_of_le_of_lt (by positivity) h1
  rw [rd_step hA hm hξ, blk_eq hA hm h1 h2]

lemma col_rd_step (hA : 1 ≤ A) (m : ℕ) (col : ℕ → Bool) :
    Col (rd A (muS A m col) (qS A m col)) :=
  Col.rd (by exact_mod_cast hA) (col_muS A m col) (col_qS A m col)

lemma rb_mul (hA : 1 ≤ A) (k : ℕ) :
    (A:ℝ) * rb A col (k + 1) = ∑ j ∈ range A, fr col (A * k + j + 1) := by
  have hA0 : (A:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold rb; simp only [Nat.add_sub_cancel]
  field_simp

/-- **the red mass at the block ends** -/
lemma Q_blk (hA : 1 ≤ A) (hm : 1 ≤ m) (k : ℕ) :
    Q (rd A (muS A m col) (qS A m col)) ((k:ℝ) * A / m) = Fs col (A * k) / m := by
  have hr := col_rd_step hA m col
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  induction k with
  | zero => simp [Q, Fs]
  | succ k ih =>
    have hstep : Q (rd A (muS A m col) (qS A m col)) (((k + 1 : ℕ) : ℝ) * A / m)
        - Q (rd A (muS A m col) (qS A m col)) ((k:ℝ) * A / m)
        = (A / m) * rb A col (k + 1) := by
      rw [Q_sub hr]
      have hle : (k:ℝ) * A / m ≤ ((k + 1 : ℕ) : ℝ) * A / m := by
        gcongr; push_cast; linarith
      rw [intervalIntegral.integral_congr_ae (g := fun _ => rb A col (k + 1)) ?_]
      · rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
      rw [Set.uIoc_of_le hle] at hξ
      exact rd_on_block hA hm hξ.1 (by have := hξ.2; push_cast at this ⊢; exact this)
    have e1 : Fs col (A * (k + 1)) = Fs col (A * k) + A * rb A col (k + 1) := by
      rw [rb_mul hA, show A * (k + 1) = A * k + A by ring, Fs_add]
    rw [e1]
    rw [ih] at hstep
    field_simp
    field_simp at hstep
    linarith

/-- the blue mass at the block ends -/
lemma Qb_blk (hA : 1 ≤ A) (hm : 1 ≤ m) (k : ℕ) :
    Q (fun x => 1 - rd A (muS A m col) (qS A m col) x) ((k:ℝ) * A / m) = Gs col (A * k) / m := by
  rw [Q_compl _ (col_rd_step hA m col), Q_blk hA hm k, Gs_eq]
  push_cast
  ring

/-! ## The colour of the sums -/

/-- colour of the sum `ω`: `f(A⌈mω⌉)` -/
def cS (A m : ℕ) (col : ℕ → Bool) (ω : ℝ) : ℝ := fr col (A * ⌈(m:ℝ) * ω⌉₊)

lemma measurable_cS (A m : ℕ) (col : ℕ → Bool) : Measurable (cS A m col) :=
  (measurable_from_nat (f := fun k => fr col (A * k))).comp
    ((measurable_const.mul measurable_id).nat_ceil)

/-- **cost of the step colouring**: `cost = BB + c·(2Q − ω)` -/
lemma cost_step (hA : 1 ≤ A) (m : ℕ) (col : ℕ → Bool) (ω : ℝ) :
    cost A (muS A m col) (rhoS A m col) (rd A (muS A m col) (qS A m col)) ω
      = BB (rd A (muS A m col) (qS A m col)) ω
        + cS A m col ω * (2 * Q (rd A (muS A m col) (qS A m col)) ω - ω) := by
  have hA0 : (A:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrb := RR_sub_BB (col_rd_step hA m col) ω
  have hc : (if ω ≤ 1 then muS A m col (A * ω) else rhoS A m col ω) = cS A m col ω := by
    split_ifs
    · unfold muS blk cS
      rw [show (m:ℝ) * ((A:ℝ) * ω) / A = m * ω by field_simp]
    · rfl
  unfold cost
  split_ifs with h
  · rw [if_pos h] at hc; rw [hc]; linear_combination (cS A m col ω) * hrb
  · rw [if_neg h] at hc; rw [← hc]; linear_combination (rhoS A m col ω) * hrb

/-- on the sum cell `(s/m, (s+1)/m]` the sum colour is `f(A(s+1))` -/
lemma cS_on_cell (hm : 1 ≤ m) {s : ℕ} {ω : ℝ} (h1 : (s:ℝ) / m < ω) (h2 : ω ≤ ((s:ℝ) + 1) / m) :
    cS A m col ω = fr col (A * (s + 1)) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  unfold cS
  congr 2
  rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
  constructor
  · rw [div_lt_iff₀ hm0] at h1; linarith
  · rw [le_div_iff₀ hm0] at h2; push_cast; linarith

/-! ## Fubini on the triangle -/

/-- pairs `(ξ, ω − ξ)` with `ξ ≤ ω` -/
def Tk (r : ℝ → ℝ) (ω ξ : ℝ) : ℝ := if ξ ≤ ω then r ξ * r (ω - ξ) else 0

variable {r : ℝ → ℝ}

lemma Tk_meas (hr : Col r) : Measurable (fun p : ℝ × ℝ => Tk r p.1 p.2) := by
  unfold Tk
  refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
  exact (hr.meas.comp measurable_snd).mul (hr.meas.comp (measurable_fst.sub measurable_snd))

lemma Tk_abs (hr : Col r) (ω ξ : ℝ) : |Tk r ω ξ| ≤ 1 := by
  unfold Tk; split_ifs
  · exact abs_mul_le_one (hr.abs_le ξ) (hr.abs_le (ω - ξ))
  · simp

lemma ii_Tk_ξ (hr : Col r) (ω u v : ℝ) : IntervalIntegrable (fun ξ => Tk r ω ξ) volume u v :=
  ii_of_bound ((Tk_meas hr).comp (measurable_const.prodMk measurable_id))
    (fun ξ => Tk_abs hr ω ξ) u v

lemma ii_Tk_ω (hr : Col r) (ξ u v : ℝ) : IntervalIntegrable (fun ω => Tk r ω ξ) volume u v :=
  ii_of_bound ((Tk_meas hr).comp (measurable_id.prodMk measurable_const))
    (fun ω => Tk_abs hr ω ξ) u v

lemma Tk_int_ξ (hr : Col r) {X ω : ℝ} (hω0 : 0 ≤ ω) (hωX : ω ≤ X) :
    ∫ ξ in (0:ℝ)..X, Tk r ω ξ = RR r ω := by
  have hi := ii_Tk_ξ hr ω
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ω) (hi ω X)]
  have h2 : ∫ ξ in ω..X, Tk r ω ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hωX] at hξ
    simp only [Tk]; rw [if_neg (by linarith [hξ.1])]
  rw [h2, add_zero]
  unfold RR
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
  rw [Set.uIoc_of_le hω0] at hξ
  simp only [Tk]; rw [if_pos hξ.2]

lemma Tk_int_ω (hr : Col r) {X ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξX : ξ ≤ X) :
    ∫ ω in (0:ℝ)..X, Tk r ω ξ = r ξ * Q r (X - ξ) := by
  have hi := ii_Tk_ω hr ξ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ξ) (hi ξ X)]
  have h1 : ∫ ω in (0:ℝ)..ξ, Tk r ω ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    filter_upwards [(Set.countable_singleton ξ).ae_notMem volume] with ω hω hmem
    rw [Set.uIoc_of_le hξ0] at hmem
    have hne : ω ≠ ξ := by simpa using hω
    have hlt : ω < ξ := lt_of_le_of_ne hmem.2 hne
    simp only [Tk]; rw [if_neg (by linarith)]
  have h2 : ∫ ω in ξ..X, Tk r ω ξ = ∫ ω in ξ..X, r ξ * r (ω - ξ) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun ω hω => ?_)
    rw [Set.uIoc_of_le hξX] at hω
    simp only [Tk]; rw [if_pos hω.1.le]
  rw [h1, h2, zero_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => r x) ξ, sub_self]
  rfl

lemma Tk_swap (hr : Col r) (X : ℝ) :
    ∫ ω in (0:ℝ)..X, ∫ ξ in (0:ℝ)..X, Tk r ω ξ = ∫ ξ in (0:ℝ)..X, ∫ ω in (0:ℝ)..X, Tk r ω ξ := by
  apply intervalIntegral_intervalIntegral_swap
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ ?_ <;>
      · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · exact (Tk_meas hr).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun p => by
      simpa [Real.norm_eq_abs, Function.uncurry] using Tk_abs hr p.1 p.2)

/-- **Fubini on the triangle**: `∫₀^X RR = ∫₀^X r(ξ) Q(X − ξ) dξ` -/
theorem int_RR_tri (hr : Col r) {X : ℝ} (hX : 0 ≤ X) :
    ∫ ω in (0:ℝ)..X, RR r ω = ∫ ξ in (0:ℝ)..X, r ξ * Q r (X - ξ) := by
  have e1 : ∫ ω in (0:ℝ)..X, RR r ω = ∫ ω in (0:ℝ)..X, ∫ ξ in (0:ℝ)..X, Tk r ω ξ := by
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [Set.uIcc_of_le hX] at hω
    exact (Tk_int_ξ hr hω.1 hω.2).symm
  rw [e1, Tk_swap hr X]
  apply intervalIntegral.integral_congr
  intro ξ hξ
  rw [Set.uIcc_of_le hX] at hξ
  exact Tk_int_ω hr hξ.1 hξ.2

end Asym
