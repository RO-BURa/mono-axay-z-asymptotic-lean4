/-
  Asym.DiscCount — the discrete problem for a general integer a ≥ 1.

    monoTriples a n col = #{(x, y, z) ∈ [1, n]³ : a x + a y = z, x, y, z of one colour}.

  With f = red indicator, g = 1 − f, N = ⌊n/a⌋ and the cubic cancellation
        [u = v = w] = (1 − u)(1 − v) + w (u + v − 1)      (u, v, w ∈ {0, 1}),
  the count becomes a sum of two "quadratic" sums (`mono_decomp`):
        Σ_{x ≤ N} g(x) G(N − x)  +  Σ_{s ≤ N} f(a s) (2 F(s − 1) − (s − 1)),
  where F, G count the red / blue numbers in [1, t].
-/
import Asym.Upper

open Finset

noncomputable section

namespace Asym

/-- ordered monochromatic solutions `(x, y, z) ∈ [1, n]³` of `a x + a y = z` -/
def monoTriples (a n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => a * t.1 + a * t.2.1 = t.2.2 ∧ col t.1 = col t.2.1 ∧ col t.2.1 = col t.2.2)).card

/-- the solutions as pairs `(x, y)`; `z = a(x + y)` is determined -/
def solP (a n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter (fun p => a * (p.1 + p.2) ≤ n)

def monoPairs (a n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((solP a n).filter (fun p => col p.1 = col p.2 ∧ col p.2 = col (a * (p.1 + p.2)))).card

lemma monoTriples_eq {a : ℕ} (ha : 1 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    monoTriples a n col = monoPairs a n col := by
  unfold monoTriples monoPairs solP
  symm
  apply Finset.card_bij (fun p _ => (p.1, p.2, a * (p.1 + p.2)))
  · intro p hp
    simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, h⟩, c1, c2⟩ := hp
    refine ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨?_, h⟩⟩, by ring, c1, c2⟩
    exact Nat.mul_pos (by omega) (by omega)
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  · intro t ht
    simp only [mem_filter, mem_product, mem_Icc] at ht
    obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩, hz, d1, d2⟩ := ht
    have hz' : a * (t.1 + t.2.1) = t.2.2 := by rw [mul_add]; exact hz
    refine ⟨(t.1, t.2.1), ?_, ?_⟩
    · simp only [mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, by rw [hz']; exact c2⟩, d1, by rw [hz']; exact d2⟩
    · ext
      · rfl
      · rfl
      · exact hz'

/-- more room, more solutions -/
lemma monoTriples_mono (a : ℕ) {n n' : ℕ} (h : n' ≤ n) (col : ℕ → Bool) :
    monoTriples a n' col ≤ monoTriples a n col := by
  unfold monoTriples
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro t ht
  simp only [mem_product, mem_Icc] at ht ⊢
  omega

/-! ## Counting functions -/

/-- red indicator -/
def fr (col : ℕ → Bool) (k : ℕ) : ℝ := if col k then 1 else 0

lemma fr_nonneg (col : ℕ → Bool) (k : ℕ) : 0 ≤ fr col k := by
  unfold fr; split_ifs <;> norm_num

lemma fr_le_one (col : ℕ → Bool) (k : ℕ) : fr col k ≤ 1 := by
  unfold fr; split_ifs <;> norm_num

/-- number of red integers in `[1, t]` -/
def Fs (col : ℕ → Bool) (t : ℕ) : ℝ := ∑ i ∈ range t, fr col (i + 1)

/-- number of blue integers in `[1, t]` -/
def Gs (col : ℕ → Bool) (t : ℕ) : ℝ := ∑ i ∈ range t, (1 - fr col (i + 1))

lemma Fs_add (col : ℕ → Bool) (t c : ℕ) :
    Fs col (t + c) = Fs col t + ∑ j ∈ range c, fr col (t + j + 1) := by
  unfold Fs; rw [Finset.sum_range_add]

lemma Gs_add (col : ℕ → Bool) (t c : ℕ) :
    Gs col (t + c) = Gs col t + ∑ j ∈ range c, (1 - fr col (t + j + 1)) := by
  unfold Gs; rw [Finset.sum_range_add]

lemma sum_range_fr_le (col : ℕ → Bool) (t c : ℕ) :
    ∑ j ∈ range c, fr col (t + j + 1) ≤ c := by
  have h : ∑ j ∈ range c, fr col (t + j + 1) ≤ ∑ j ∈ range c, (1:ℝ) :=
    Finset.sum_le_sum (fun j _ => fr_le_one col _)
  simpa using h

lemma sum_range_gr_le (col : ℕ → Bool) (t c : ℕ) :
    ∑ j ∈ range c, (1 - fr col (t + j + 1)) ≤ c := by
  have h : ∑ j ∈ range c, (1 - fr col (t + j + 1)) ≤ ∑ j ∈ range c, (1:ℝ) :=
    Finset.sum_le_sum (fun j _ => by have := fr_nonneg col (t + j + 1); linarith)
  simpa using h

lemma sum_range_fr_nonneg (col : ℕ → Bool) (t c : ℕ) :
    0 ≤ ∑ j ∈ range c, fr col (t + j + 1) :=
  Finset.sum_nonneg (fun _ _ => fr_nonneg col _)

lemma sum_range_gr_nonneg (col : ℕ → Bool) (t c : ℕ) :
    0 ≤ ∑ j ∈ range c, (1 - fr col (t + j + 1)) :=
  Finset.sum_nonneg (fun j _ => by have := fr_le_one col (t + j + 1); linarith)

/-- `F` grows by at most one per step -/
lemma Fs_le_add (col : ℕ → Bool) {t t' : ℕ} (h : t ≤ t') : Fs col t' ≤ Fs col t + (t' - t : ℕ) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fs_add, Nat.add_sub_cancel_left]
  linarith [sum_range_fr_le col t c]

lemma Gs_le_add (col : ℕ → Bool) {t t' : ℕ} (h : t ≤ t') : Gs col t' ≤ Gs col t + (t' - t : ℕ) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Gs_add, Nat.add_sub_cancel_left]
  linarith [sum_range_gr_le col t c]

lemma Fs_mono (col : ℕ → Bool) {t t' : ℕ} (h : t ≤ t') : Fs col t ≤ Fs col t' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fs_add]; linarith [sum_range_fr_nonneg col t c]

lemma Gs_mono (col : ℕ → Bool) {t t' : ℕ} (h : t ≤ t') : Gs col t ≤ Gs col t' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Gs_add]; linarith [sum_range_gr_nonneg col t c]

lemma Gs_eq (col : ℕ → Bool) (t : ℕ) : Gs col t = t - Fs col t := by
  unfold Gs Fs; rw [Finset.sum_sub_distrib]; simp

/-! ## Reindexing -/

lemma sum_Icc_range (N : ℕ) (φ : ℕ → ℝ) : ∑ x ∈ Icc 1 N, φ x = ∑ i ∈ range N, φ (i + 1) := by
  apply Finset.sum_nbij' (fun x => x - 1) (fun i => i + 1)
  · intro x hx; simp only [mem_Icc] at hx; simp only [mem_range]; omega
  · intro i hi; simp only [mem_range] at hi; simp only [mem_Icc]; omega
  · intro x hx; simp only [mem_Icc] at hx; omega
  · intro i _; omega
  · intro x hx; simp only [mem_Icc] at hx; congr 1; omega

/-- the pair sum as an iterated sum -/
lemma sum_solP {a : ℕ} (ha : 0 < a) (n : ℕ) (φ : ℕ → ℕ → ℝ) :
    ∑ p ∈ solP a n, φ p.1 p.2 = ∑ x ∈ Icc 1 (n / a), ∑ y ∈ Icc 1 (n / a - x), φ x y := by
  unfold solP
  rw [Finset.sum_filter, Finset.sum_product]
  have hN : n / a ≤ n := Nat.div_le_self n a
  symm
  rw [Finset.sum_subset (Icc_subset_Icc_right hN) ?_]
  · apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter]
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    ext y
    simp only [mem_filter, mem_Icc]
    have key : a * (x + y) ≤ n ↔ x + y ≤ n / a := by
      rw [Nat.le_div_iff_mul_le ha, mul_comm]
    rw [key]
    omega
  · intro x hx1 hx
    simp only [mem_Icc, not_and, not_le] at hx hx1
    have : n / a - x = 0 := by
      have := hx hx1.1; omega
    rw [this]; simp

/-- regrouping a triangle by the value of the sum `s = x + y` -/
lemma sum_regroup (N : ℕ) (φ : ℕ → ℕ → ℝ) :
    ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 (N - x), φ x (x + y)
      = ∑ s ∈ Icc 1 N, ∑ x ∈ Icc 1 (s - 1), φ x s := by
  have h1 : ∀ x, ∑ y ∈ Icc 1 (N - x), φ x (x + y) = ∑ s ∈ Icc (x + 1) N, φ x s := by
    intro x
    apply Finset.sum_nbij' (fun y => x + y) (fun s => s - x)
    · intro y hy; simp only [mem_Icc] at hy ⊢; omega
    · intro s hs; simp only [mem_Icc] at hs ⊢; omega
    · intro y _; omega
    · intro s hs; simp only [mem_Icc] at hs; omega
    · intro y _; rfl
  simp_rw [h1]
  apply Finset.sum_comm'
  intro x s
  simp only [mem_Icc]
  omega

/-- reflection `x ↦ s − x` on `[1, s − 1]` -/
lemma sum_reflect (s : ℕ) (φ : ℕ → ℝ) :
    ∑ x ∈ Icc 1 (s - 1), φ (s - x) = ∑ x ∈ Icc 1 (s - 1), φ x := by
  apply Finset.sum_nbij' (fun x => s - x) (fun x => s - x)
  · intro x hx; simp only [mem_Icc] at hx ⊢; omega
  · intro x hx; simp only [mem_Icc] at hx ⊢; omega
  · intro x hx; simp only [mem_Icc] at hx; omega
  · intro x hx; simp only [mem_Icc] at hx; omega
  · intro x _; rfl

/-! ## The decomposition -/

/-- the cubic cancellation -/
lemma mono_ind (u v w : Bool) :
    (if u = v ∧ v = w then (1:ℝ) else 0)
      = (1 - (if u then 1 else 0)) * (1 - (if v then 1 else 0))
        + (if w then 1 else 0) * ((if u then 1 else 0) + (if v then 1 else 0) - 1) := by
  cases u <;> cases v <;> cases w <;> norm_num

/-- **the count as two quadratic sums** (`N = ⌊n/a⌋`) -/
theorem mono_decomp {a : ℕ} (ha : 1 ≤ a) (n : ℕ) (col : ℕ → Bool) :
    (monoTriples a n col : ℝ)
      = ∑ i ∈ range (n / a), (1 - fr col (i + 1)) * Gs col (n / a - (i + 1))
        + ∑ s ∈ range (n / a), fr col (a * (s + 1)) * (2 * Fs col s - s) := by
  rw [monoTriples_eq ha, monoPairs, ← Finset.sum_boole]
  rw [sum_solP (φ := fun x y => if col x = col y ∧ col y = col (a * (x + y)) then (1:ℝ) else 0)
    (by omega)]
  set N := n / a with hN
  have e1 : ∀ x y, (if col x = col y ∧ col y = col (a * (x + y)) then (1:ℝ) else 0)
      = (1 - fr col x) * (1 - fr col y) + fr col (a * (x + y)) * (fr col x + fr col y - 1) := by
    intro x y; unfold fr; exact mono_ind _ _ _
  simp_rw [e1, Finset.sum_add_distrib]
  congr 1
  · -- blue pairs
    rw [sum_Icc_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, sum_Icc_range]
    rfl
  · -- the sums s = x + y
    have e2 : ∀ x ∈ Icc 1 N, ∑ y ∈ Icc 1 (N - x), fr col (a * (x + y)) * (fr col x + fr col y - 1)
        = ∑ y ∈ Icc 1 (N - x),
            (fun x s => fr col (a * s) * (fr col x + fr col (s - x) - 1)) x (x + y) := by
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl e2, sum_regroup N
      (fun x s => fr col (a * s) * (fr col x + fr col (s - x) - 1)), sum_Icc_range]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Nat.add_sub_cancel]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hr := sum_reflect (s + 1) (fun x => fr col x)
    simp only [Nat.add_sub_cancel] at hr
    rw [hr, sum_Icc_range]
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    unfold Fs
    push_cast
    ring

end Asym
