/-
  Axay34.CellSum3 — bookkeeping for the cell inequality, a = 3 (ported; AI Assistant): the sum over all cell pairs of the
  per-pair lower bounds equals a²·(C + Σ Qsp x x), and Σ Qsp x x is the certificate's xᵀQx.
-/
import Axay34.CellMain3

open MeasureTheory Set Finset Axay34.Cell

noncomputable section

namespace Axay34.A3.Cl

/-! ## Sparse per-pair matrices -/

def δn (a b : ℕ) : ℚ := if a = b then 1 else 0

def Mpair (τ c d k l : ℕ) : ℚ :=
  δn (k % 43) c * δn (l % 43) d * (crossQ τ c d * wQ (k / 43) * inQ τ (l / 43))
    + δn (k % 43) c * δn (l % 43) c * dgC τ c d (k / 43) (l / 43)
    + δn (k % 43) d * δn (l % 43) d * dgD τ c d (k / 43) (l / 43)

/-! ### Collapsing sums over the 43 cells (over ℚ) -/

lemma sumM_delta {a : ℕ} (ha : a < 43) (f : ℕ → ℚ) :
    ∑ c ∈ range 43, δn a c * f c = f a := by
  simp only [δn, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [mem_range.mpr ha]

lemma sumM_delta' {a : ℕ} (ha : a < 43) (f : ℕ → ℚ) :
    ∑ c ∈ range 43, f c * δn a c = f a := by
  rw [← sumM_delta ha f]
  exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)

lemma Mpair_sum (τ k l : ℕ) :
    ∑ c ∈ range 43, ∑ d ∈ range 43, Mpair τ c d k l
      = crossQ τ (k % 43) (l % 43) * wQ (k / 43) * inQ τ (l / 43)
        + if k % 43 = l % 43 then
            (∑ d ∈ range 43, dgC τ (k % 43) d (k / 43) (l / 43))
              + ∑ c ∈ range 43, dgD τ c (k % 43) (k / 43) (l / 43)
          else 0 := by
  have hk := Nat.mod_lt k (by norm_num : 43 > 0)
  have hl := Nat.mod_lt l (by norm_num : 43 > 0)
  unfold Mpair
  simp only [Finset.sum_add_distrib]
  -- part 1
  have p1 : ∑ c ∈ range 43, ∑ d ∈ range 43,
      δn (k % 43) c * δn (l % 43) d * (crossQ τ c d * wQ (k / 43) * inQ τ (l / 43))
      = crossQ τ (k % 43) (l % 43) * wQ (k / 43) * inQ τ (l / 43) := by
    have : ∀ c ∈ range 43, ∑ d ∈ range 43,
        δn (k % 43) c * δn (l % 43) d * (crossQ τ c d * wQ (k / 43) * inQ τ (l / 43))
        = δn (k % 43) c * (crossQ τ c (l % 43) * wQ (k / 43) * inQ τ (l / 43)) := by
      intro c _
      rw [← sumM_delta hl (fun d => δn (k % 43) c * (crossQ τ c d * wQ (k / 43) * inQ τ (l / 43)))]
      exact Finset.sum_congr rfl (fun d _ => by ring)
    rw [Finset.sum_congr rfl this, sumM_delta hk]
  -- part 2
  have p2 : ∑ c ∈ range 43, ∑ d ∈ range 43,
      δn (k % 43) c * δn (l % 43) c * dgC τ c d (k / 43) (l / 43)
      = if k % 43 = l % 43 then ∑ d ∈ range 43, dgC τ (k % 43) d (k / 43) (l / 43) else 0 := by
    have : ∀ c ∈ range 43, ∑ d ∈ range 43,
        δn (k % 43) c * δn (l % 43) c * dgC τ c d (k / 43) (l / 43)
        = δn (k % 43) c * (δn (l % 43) c * ∑ d ∈ range 43, dgC τ c d (k / 43) (l / 43)) := by
      intro c _
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d _ => by ring)
    rw [Finset.sum_congr rfl this, sumM_delta hk]
    by_cases h : k % 43 = l % 43
    · rw [if_pos h]; unfold δn; rw [if_pos h.symm, one_mul]
    · rw [if_neg h]; unfold δn; rw [if_neg (fun h' => h h'.symm), zero_mul]
  -- part 3
  have p3 : ∑ c ∈ range 43, ∑ d ∈ range 43,
      δn (k % 43) d * δn (l % 43) d * dgD τ c d (k / 43) (l / 43)
      = if k % 43 = l % 43 then ∑ c ∈ range 43, dgD τ c (k % 43) (k / 43) (l / 43) else 0 := by
    rw [Finset.sum_comm]
    have : ∀ d ∈ range 43, ∑ c ∈ range 43,
        δn (k % 43) d * δn (l % 43) d * dgD τ c d (k / 43) (l / 43)
        = δn (k % 43) d * (δn (l % 43) d * ∑ c ∈ range 43, dgD τ c d (k / 43) (l / 43)) := by
      intro d _
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _ => by ring)
    rw [Finset.sum_congr rfl this, sumM_delta hk]
    by_cases h : k % 43 = l % 43
    · rw [if_pos h]; unfold δn; rw [if_pos h.symm, one_mul]
    · rw [if_neg h]; unfold δn; rw [if_neg (fun h' => h h'.symm), zero_mul]
  rw [p1, p2, p3]
  split_ifs <;> ring

theorem Mpair_total {k l : ℕ} :
    ∑ τ ∈ range 3, ∑ c ∈ range 43, ∑ d ∈ range 43, Mpair τ c d k l = 9 * Qsp k l := by
  simp only [Mpair_sum]
  unfold Qsp
  ring

/-! ### Collapsing sums over the 86 cell means (over ℝ) -/

lemma sumM2_delta {e : ℕ} (he : e < 43) (F : ℕ → ℝ) :
    ∑ k ∈ range 86, ((δn (k % 43) e : ℚ) : ℝ) * F k = F e + F (43 + e) := by
  rw [show range 86 = range (43 + 43) from rfl, Finset.sum_range_add]
  have h1 : ∀ k ∈ range 43, ((δn (k % 43) e : ℚ) : ℝ) * F k = if k = e then F k else 0 := by
    intro k hk
    rw [Nat.mod_eq_of_lt (mem_range.mp hk)]
    unfold δn; split_ifs <;> simp
  have h2 : ∀ k ∈ range 43, ((δn ((43 + k) % 43) e : ℚ) : ℝ) * F (43 + k)
      = if k = e then F (43 + k) else 0 := by
    intro k hk
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.mp hk)]
    unfold δn; split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [mem_range.mpr he]

lemma dsum_delta {e1 e2 : ℕ} (h1 : e1 < 43) (h2 : e2 < 43) (K : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    ∑ k ∈ range 86, ∑ l ∈ range 86,
        ((δn (k % 43) e1 : ℚ) : ℝ) * ((δn (l % 43) e2 : ℚ) : ℝ) * K (k / 43) (l / 43) * x k * x l
      = K 0 0 * x e1 * x e2 + K 0 1 * x e1 * x (43 + e2) + K 1 0 * x (43 + e1) * x e2
        + K 1 1 * x (43 + e1) * x (43 + e2) := by
  have d1 : e1 / 43 = 0 := Nat.div_eq_of_lt h1
  have d1' : (43 + e1) / 43 = 1 := by omega
  have d2 : e2 / 43 = 0 := Nat.div_eq_of_lt h2
  have d2' : (43 + e2) / 43 = 1 := by omega
  calc ∑ k ∈ range 86, ∑ l ∈ range 86,
        ((δn (k % 43) e1 : ℚ) : ℝ) * ((δn (l % 43) e2 : ℚ) : ℝ) * K (k / 43) (l / 43) * x k * x l
      = ∑ k ∈ range 86, ((δn (k % 43) e1 : ℚ) : ℝ) *
          ∑ l ∈ range 86, ((δn (l % 43) e2 : ℚ) : ℝ) * (K (k / 43) (l / 43) * x k * x l) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring)
    _ = ∑ k ∈ range 86, ((δn (k % 43) e1 : ℚ) : ℝ) *
          (K (k / 43) 0 * x k * x e2 + K (k / 43) 1 * x k * x (43 + e2)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [sumM2_delta h2, d2, d2']
    _ = _ := by
        rw [sumM2_delta h1, d1, d1']
        ring

/-- the per-pair lower bound as a constant plus a quadratic form in the 86 cell means -/
theorem LB_matrix (τ : ℕ) {c d : ℕ} (hc : c < 43) (hd : d < 43) (x : ℕ → ℝ) :
    LBval τ c d (x c) (x (43 + c)) (x d) (x (43 + d))
      = (constPart τ c d : ℝ)
        + ∑ k ∈ range 86, ∑ l ∈ range 86, (Mpair τ c d k l : ℝ) * x k * x l := by
  have s1 := dsum_delta hc hd (fun r q => ((crossQ τ c d : ℚ) : ℝ) * ((wQ r : ℚ) : ℝ) * ((inQ τ q : ℚ) : ℝ)) x
  have s2 := dsum_delta hc hc (fun r1 r2 => ((dgC τ c d r1 r2 : ℚ) : ℝ)) x
  have s3 := dsum_delta hd hd (fun q1 q2 => ((dgD τ c d q1 q2 : ℚ) : ℝ)) x
  beta_reduce at s1 s2 s3
  have e : ∀ k l, (Mpair τ c d k l : ℝ) * x k * x l
      = ((δn (k % 43) c : ℚ) : ℝ) * ((δn (l % 43) d : ℚ) : ℝ)
          * (((crossQ τ c d : ℚ) : ℝ) * ((wQ (k / 43) : ℚ) : ℝ) * ((inQ τ (l / 43) : ℚ) : ℝ)) * x k * x l
        + ((δn (k % 43) c : ℚ) : ℝ) * ((δn (l % 43) c : ℚ) : ℝ)
          * ((dgC τ c d (k / 43) (l / 43) : ℚ) : ℝ) * x k * x l
        + ((δn (k % 43) d : ℚ) : ℝ) * ((δn (l % 43) d : ℚ) : ℝ)
          * ((dgD τ c d (k / 43) (l / 43) : ℚ) : ℝ) * x k * x l := by
    intro k l
    unfold Mpair; push_cast; ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [s1, s2, s3]
  unfold LBval constPart dgC dgD inQ wQ
  by_cases hτ : τ = 0
  · subst hτ; simp; push_cast; ring
  · simp [hτ]; push_cast; ring

end Axay34.A3.Cl
