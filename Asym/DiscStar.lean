/-
  Asym.DiscStar — the discrete upper bound for the exact constant.

  `colThr A K₁ K₂ K_B`: the multiple `A k` is red iff `k ≤ K₁` or `k > K₂`, and a non-multiple
  in block `k` (the integers `A(k − 1) + 1, …, Ak`) is red iff `k ≤ K_B`.  Off the block ends
  (a countable set) its step colouring is the threshold triple
        μ = muT (K₁A/m) (K₂A/m),   q = lowInd (K_B A/m),   ρ = 1 on ω > 1.
  For `m = D t`, `D = 8A³ + 4A² − 2A + 1`, the thresholds `K₁ = 4A²t`, `K₂ = (D − 1)t`,
  `K_B = (4A² + 2A)t` are exactly those of `g*` (`colStar`), so `J_star_opt` and
  `disc_reduction_rev` give `#mono ≤ (A²Dt)²/(A³D) + 4A²Dt`.  Rounding `n` up to a multiple of
  `A²D`, and using the first-half colouring for `n ≤ 4A²D`:

        M_A(n) ≤ n²/(A³D) + 7n          for every integer A ≥ 2 and every n   (`Mmin_upper_exact`),

  and with `Mmin_lower_exact_64`:  n²/(A³D) − 4n ≤ M_A(n) ≤ n²/(A³D) + 7n  for A ≥ 64.
-/
import Asym.Bal24
import Asym.DiscRev

open MeasureTheory Set Finset

noncomputable section

namespace Asym

/-! ## Colourings with thresholds at block ends -/

/-- multiples `A k` red iff `k ≤ K₁` or `K₂ < k`; a non-multiple `x` (block `x/A + 1`) red iff
  `x/A < K_B` -/
def colThr (A K₁ K₂ KB : ℕ) (x : ℕ) : Bool :=
  if A ∣ x then decide (x / A ≤ K₁ ∨ K₂ < x / A) else decide (x / A < KB)

/-- the block ends `k A/m` -/
def ends (A m : ℕ) : Set ℝ := Set.range (fun k : ℕ => (k:ℝ) * A / m)

lemma ends_countable (A m : ℕ) : (ends A m).Countable := Set.countable_range _

variable {A m K₁ K₂ KB : ℕ}

lemma fr_colThr_mul (hA : 1 ≤ A) (k : ℕ) :
    fr (colThr A K₁ K₂ KB) (A * k) = if k ≤ K₁ ∨ K₂ < k then 1 else 0 := by
  have hk : A * k / A = k := Nat.mul_div_cancel_left k (by omega)
  have hd : A ∣ A * k := dvd_mul_right A k
  unfold fr colThr
  rw [if_pos hd, hk]
  simp only [decide_eq_true_eq]

lemma fr_colThr_non (hA : 1 ≤ A) {c j : ℕ} (hj : j + 1 < A) :
    fr (colThr A K₁ K₂ KB) (A * c + j + 1) = if c < KB then 1 else 0 := by
  have hA0 : 0 < A := by omega
  have e : A * c + j + 1 = A * c + (j + 1) := by ring
  have hdiv : (A * c + j + 1) / A = c := by
    rw [e, Nat.mul_add_div hA0, Nat.div_eq_of_lt hj, add_zero]
  have hnd : ¬ A ∣ A * c + j + 1 := by
    rw [e, Nat.dvd_add_right (dvd_mul_right A c)]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  unfold fr colThr
  rw [if_neg hnd, hdiv]
  simp only [decide_eq_true_eq]

lemma nonmul_colThr (hA : 2 ≤ A) (k : ℕ) :
    nonmul A (colThr A K₁ K₂ KB) k = if k - 1 < KB then (A:ℝ) - 1 else 0 := by
  unfold nonmul
  have h : ∀ j ∈ range (A - 1), fr (colThr A K₁ K₂ KB) (A * (k - 1) + j + 1)
      = if k - 1 < KB then 1 else 0 := by
    intro j hj
    simp only [Finset.mem_range] at hj
    exact fr_colThr_non (by omega) (by omega)
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hc : ((A - 1 : ℕ) : ℝ) = (A:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hc]
  split_ifs <;> ring

/-- off the block ends, a positive position lies strictly inside its block -/
lemma blk_inside (hA : 1 ≤ A) (hm : 1 ≤ m) {ξ : ℝ} (hξ : 0 < ξ) (hE : ξ ∉ ends A m) :
    ((blk A m ξ : ℝ) - 1 < (m:ℝ) * ξ / A) ∧ ((m:ℝ) * ξ / A < blk A m ξ) := by
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hu : 0 ≤ (m:ℝ) * ξ / A := by positivity
  unfold blk
  refine ⟨by linarith [Nat.ceil_lt_add_one hu], lt_of_le_of_ne (Nat.le_ceil _) ?_⟩
  intro h
  apply hE
  refine ⟨⌈(m:ℝ) * ξ / A⌉₊, ?_⟩
  simp only
  rw [← h]
  field_simp

/-- a nonpositive position off the block ends is negative, in block `0` -/
lemma blk_neg (hA : 1 ≤ A) (hm : 1 ≤ m) {ξ : ℝ} (hξ : ξ ≤ 0) (hE : ξ ∉ ends A m) :
    ξ < 0 ∧ blk A m ξ = 0 := by
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_⟩
  · rcases hξ.lt_or_eq with h | h
    · exact h
    · exfalso; exact hE ⟨0, by simp [h]⟩
  · unfold blk
    apply Nat.ceil_eq_zero.mpr
    rw [div_le_iff₀ hA0]
    nlinarith

/-- inside block `k`: `u < K ↔ k ≤ K` -/
lemma lt_cast_iff {u : ℝ} {k K : ℕ} (h1 : (k:ℝ) - 1 < u) (h2 : u < k) : u < K ↔ k ≤ K := by
  constructor
  · intro h
    by_contra hc
    have hc' : K + 1 ≤ k := by omega
    have : (K:ℝ) + 1 ≤ k := by exact_mod_cast hc'
    linarith
  · intro h
    have : (k:ℝ) ≤ K := by exact_mod_cast h
    linarith

/-- inside block `k`: `K ≤ u ↔ K < k` -/
lemma cast_le_iff {u : ℝ} {k K : ℕ} (h1 : (k:ℝ) - 1 < u) (h2 : u < k) : (K:ℝ) ≤ u ↔ K < k := by
  constructor
  · intro h
    have : (K:ℝ) < k := lt_of_le_of_lt h h2
    exact_mod_cast this
  · intro h
    have hc' : K + 1 ≤ k := h
    have : (K:ℝ) + 1 ≤ k := by exact_mod_cast hc'
    linarith

lemma muS_colThr (hA : 1 ≤ A) (hm : 1 ≤ m) {ξ : ℝ} (hE : ξ ∉ ends A m) :
    muS A m (colThr A K₁ K₂ KB) ξ = muT ((K₁:ℝ) * A / m) ((K₂:ℝ) * A / m) ξ := by
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  unfold muS
  rw [fr_colThr_mul hA]
  unfold muT
  rcases le_or_gt ξ 0 with hξ | hξ
  · obtain ⟨hξ', hb⟩ := blk_neg hA hm hξ hE
    have h0 : (0:ℝ) ≤ (K₁:ℝ) * A / m := by positivity
    rw [hb, if_pos (Or.inl (Nat.zero_le _)), if_pos (Or.inl (by linarith))]
  · obtain ⟨h1, h2⟩ := blk_inside hA hm hξ hE
    have e1 : ξ < (K₁:ℝ) * A / m ↔ (m:ℝ) * ξ / A < K₁ := by
      rw [div_lt_iff₀ hA0, lt_div_iff₀ hm0]; constructor <;> intro h <;> linarith
    have e2 : (K₂:ℝ) * A / m ≤ ξ ↔ (K₂:ℝ) ≤ (m:ℝ) * ξ / A := by
      rw [le_div_iff₀ hA0, div_le_iff₀ hm0]; constructor <;> intro h <;> linarith
    rw [lt_cast_iff h1 h2] at e1
    rw [cast_le_iff h1 h2] at e2
    by_cases hc : blk A m ξ ≤ K₁ ∨ K₂ < blk A m ξ
    · rw [if_pos hc, if_pos]
      rcases hc with hc | hc
      · exact Or.inl (e1.mpr hc)
      · exact Or.inr (e2.mpr hc)
    · rw [if_neg hc, if_neg]
      rintro (h | h)
      · exact hc (Or.inl (e1.mp h))
      · exact hc (Or.inr (e2.mp h))

lemma qS_colThr (hA : 2 ≤ A) (hm : 1 ≤ m) (hKB : 1 ≤ KB) {ξ : ℝ} (hE : ξ ∉ ends A m) :
    qS A m (colThr A K₁ K₂ KB) ξ = lowInd ((KB:ℝ) * A / m) ξ := by
  have hA1 : 1 ≤ A := by omega
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA1
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hA2 : (A:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ A := by exact_mod_cast hA
    linarith
  unfold qS
  rw [nonmul_colThr hA]
  unfold lowInd
  rcases le_or_gt ξ 0 with hξ | hξ
  · obtain ⟨hξ', hb⟩ := blk_neg hA1 hm hξ hE
    have h0 : (0:ℝ) ≤ (KB:ℝ) * A / m := by positivity
    rw [hb, if_pos (by omega), if_pos (by linarith)]
    exact div_self hA2
  · obtain ⟨h1, h2⟩ := blk_inside hA1 hm hξ hE
    have hk1 : 1 ≤ blk A m ξ := blk_pos hA1 hm hξ
    have e1 : ξ < (KB:ℝ) * A / m ↔ (m:ℝ) * ξ / A < KB := by
      rw [div_lt_iff₀ hA0, lt_div_iff₀ hm0]; constructor <;> intro h <;> linarith
    rw [lt_cast_iff h1 h2] at e1
    by_cases hc : blk A m ξ ≤ KB
    · rw [if_pos (by omega), if_pos (e1.mpr hc)]
      exact div_self hA2
    · rw [if_neg (by omega), if_neg (fun h => hc (e1.mp h))]
      simp

lemma rhoS_colThr (hA : 1 ≤ A) (hm : 1 ≤ m) (hK₂ : K₂ ≤ m) {ω : ℝ} (hω : 1 < ω) :
    rhoS A m (colThr A K₁ K₂ KB) ω = 1 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  unfold rhoS
  rw [fr_colThr_mul hA, if_pos (Or.inr ?_)]
  have h1 : (m:ℝ) < m * ω := by nlinarith
  have h2 : (m:ℝ) * ω ≤ ⌈(m:ℝ) * ω⌉₊ := Nat.le_ceil _
  have h3 : (m:ℝ) < ⌈(m:ℝ) * ω⌉₊ := lt_of_lt_of_le h1 h2
  have h4 : m < ⌈(m:ℝ) * ω⌉₊ := by exact_mod_cast h3
  omega

/-- the step colouring of `colThr` has the value of the threshold triple -/
theorem J_colThr (hA : 2 ≤ A) (hm : 1 ≤ m) (hKB : 1 ≤ KB) (hK₂ : K₂ ≤ m) :
    J A (muS A m (colThr A K₁ K₂ KB)) (qS A m (colThr A K₁ K₂ KB))
        (rhoS A m (colThr A K₁ K₂ KB))
      = J A (muT ((K₁:ℝ) * A / m) ((K₂:ℝ) * A / m)) (lowInd ((KB:ℝ) * A / m)) (fun _ => 1) := by
  have hA1 : 1 ≤ A := by omega
  have hA0 : (A:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact J_congr_ctbl hA0 (ends_countable A m) (fun x hx => muS_colThr hA1 hm hx)
    (fun x hx => qS_colThr hA hm hKB hx) (fun ω hω => rhoS_colThr hA1 hm hK₂ hω)

/-! ## The discrete `g*` -/

/-- `D(A) = 8A³ + 4A² − 2A + 1` as a natural number -/
def Dn (A : ℕ) : ℕ := 8 * A ^ 3 + 4 * A ^ 2 + 1 - 2 * A

lemma two_le_four_sq (A : ℕ) : 2 * A ≤ 4 * A ^ 2 := by
  have := Nat.le_self_pow (n := 2) (by norm_num) A
  omega

lemma Dn_cast (A : ℕ) : ((Dn A : ℕ) : ℝ) = Dst A := by
  have h : 2 * A ≤ 8 * A ^ 3 + 4 * A ^ 2 + 1 := by have := two_le_four_sq A; omega
  unfold Dn Dst
  rw [Nat.cast_sub h]; push_cast; ring

lemma Dn_pos (A : ℕ) : 1 ≤ Dn A := by
  unfold Dn
  have := two_le_four_sq A
  omega

/-- the discrete `g*` for `m = D t`: multiples `A k` red for `k ≤ 4A²t` and `k > (D − 1)t`,
  non-multiples red in the blocks `k ≤ (4A² + 2A)t` -/
def colStar (A t : ℕ) : ℕ → Bool :=
  colThr A (4 * A ^ 2 * t) ((Dn A - 1) * t) ((4 * A ^ 2 + 2 * A) * t)

/-- **the step colouring of the discrete `g*` is `g*`**, so its value is at most `a/D` -/
theorem J_colStar {t : ℕ} (hA : 2 ≤ A) (ht : 1 ≤ t) :
    J A (muS A (Dn A * t) (colStar A t)) (qS A (Dn A * t) (colStar A t))
        (rhoS A (Dn A * t) (colStar A t)) ≤ (A:ℝ) / Dst A := by
  have hD := Dn_pos A
  have hm : 1 ≤ Dn A * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hKB : 1 ≤ (4 * A ^ 2 + 2 * A) * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hK₂ : (Dn A - 1) * t ≤ Dn A * t := Nat.mul_le_mul_right t (Nat.sub_le _ _)
  unfold colStar
  rw [J_colThr hA hm hKB hK₂]
  have hAr : (2:ℝ) ≤ A := by exact_mod_cast hA
  have hDr : ((Dn A : ℕ) : ℝ) = Dst A := Dn_cast A
  have hDpos : 0 < Dst (A:ℝ) := Dst_pos (by linarith)
  have htr : (0:ℝ) < t := by exact_mod_cast ht
  have hDne : Dst (A:ℝ) ≠ 0 := hDpos.ne'
  have htne : (t:ℝ) ≠ 0 := htr.ne'
  have e1 : ((4 * A ^ 2 * t : ℕ) : ℝ) * A / ((Dn A * t : ℕ) : ℝ) = 4 * (A:ℝ) ^ 3 / Dst A := by
    push_cast; rw [hDr]; field_simp
  have e2 : (((Dn A - 1) * t : ℕ) : ℝ) * A / ((Dn A * t : ℕ) : ℝ) = (A:ℝ) * (1 - 1 / Dst A) := by
    rw [Nat.cast_mul, Nat.cast_sub hD]; push_cast; rw [hDr]; field_simp
  have e3 : (((4 * A ^ 2 + 2 * A) * t : ℕ) : ℝ) * A / ((Dn A * t : ℕ) : ℝ)
      = (4 * (A:ℝ) ^ 3 + 2 * (A:ℝ) ^ 2) / Dst A := by
    push_cast; rw [hDr]; field_simp
  rw [e1, e2, e3]
  exact J_star_opt hAr

/-- the count of the discrete `g*` for `n = A²Dt` -/
theorem mono_colStar {t : ℕ} (hA : 2 ≤ A) (ht : 1 ≤ t) :
    (monoTriples A (A * A * (Dn A * t)) (colStar A t) : ℝ)
      ≤ ((A * A * (Dn A * t) : ℕ) : ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A)
        + 4 * ((A * A * (Dn A * t) : ℕ) : ℝ) := by
  have hm : 1 ≤ Dn A * t := Nat.one_le_iff_ne_zero.mpr (by have := Dn_pos A; positivity)
  have h1 := disc_reduction_rev (by omega : 1 ≤ A) hm (colStar A t)
  have h2 := J_colStar hA ht
  have hm2 : (0:ℝ) ≤ ((Dn A * t : ℕ) : ℝ) ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hm2
  have hAr : (2:ℝ) ≤ A := by exact_mod_cast hA
  have hDpos : 0 < Dst (A:ℝ) := Dst_pos (by linarith)
  have hA0 : (A:ℝ) ≠ 0 := by positivity
  have hDne : Dst (A:ℝ) ≠ 0 := hDpos.ne'
  have e : ((Dn A * t : ℕ) : ℝ) ^ 2 * ((A:ℝ) / Dst A)
      = ((A * A * (Dn A * t) : ℕ) : ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) := by
    push_cast; field_simp
  have e' : 4 * ((A:ℝ) ^ 2 * ((Dn A * t : ℕ) : ℝ)) = 4 * ((A * A * (Dn A * t) : ℕ) : ℝ) := by
    push_cast; ring
  linarith

/-! ## The upper bound for every `n` -/

lemma Mmin_le_mono {A n : ℕ} (col : ℕ → Bool) : Mmin A n ≤ monoTriples A n col :=
  Nat.sInf_le ⟨col, rfl⟩

/-- **the discrete upper bound for the exact constant**: for every integer `A ≥ 2` and every
  `n`, `M_A(n) ≤ n²/(A³D(A)) + 7n` -/
theorem Mmin_upper_exact {A : ℕ} (hA : 2 ≤ A) (n : ℕ) :
    (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n := by
  have hA1 : 1 ≤ A := by omega
  have hAr : (2:ℝ) ≤ A := by exact_mod_cast hA
  have hA0 : (0:ℝ) < A := by linarith
  have hDpos : 0 < Dst (A:ℝ) := Dst_pos (by linarith)
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hX : 0 < (A:ℝ) ^ 3 * Dst A := by positivity
  have hD := Dn_pos A
  have hNpos : 0 < A * A * Dn A := by positivity
  have hNr : ((A * A * Dn A : ℕ) : ℝ) = (A:ℝ) ^ 2 * Dst A := by
    push_cast; rw [Dn_cast]; ring
  by_cases hsmall : n ≤ 4 * (A * A * Dn A)
  · -- small `n`: the first-half colouring
    have h1 : (Mmin A n : ℝ) ≤ monoTriples A n (colHalf A n) := by
      exact_mod_cast Mmin_le_mono (colHalf A n)
    have h2 := disc_upper hA1 n
    have hnr : (n:ℝ) ≤ 4 * ((A:ℝ) ^ 2 * Dst A) := by
      rw [← hNr]; exact_mod_cast hsmall
    set c : ℝ := 4 * (A:ℝ) ^ 2 - 2 * A + 1 with hc
    have hc0 : 0 ≤ c := by nlinarith
    have hpoly : c ≤ (A:ℝ) ^ 4 := by
      have h4 : (0:ℝ) ≤ (A:ℝ) ^ 2 - 4 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg (A:ℝ)) h4]
    have hdiff : (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A)
        = (n:ℝ) ^ 2 * c / (8 * (A:ℝ) ^ 6 * Dst A) := by
      have hDne : Dst (A:ℝ) ≠ 0 := hDpos.ne'
      rw [hc]; field_simp; unfold Dst; ring
    have s1 : (n:ℝ) ^ 2 * c ≤ (n:ℝ) * (4 * ((A:ℝ) ^ 2 * Dst A)) * c := by
      have := mul_le_mul_of_nonneg_left hnr (mul_nonneg hn0 hc0)
      nlinarith
    have s2 : (n:ℝ) * (4 * ((A:ℝ) ^ 2 * Dst A)) * c ≤ (n:ℝ) * (4 * ((A:ℝ) ^ 2 * Dst A)) * (A:ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    have s3 : (n:ℝ) ^ 2 * c / (8 * (A:ℝ) ^ 6 * Dst A) ≤ (n:ℝ) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · -- large `n`: round up to a multiple of `A²D` and use the discrete `g*`
    push_neg at hsmall
    set N := A * A * Dn A with hN
    obtain ⟨q, hq⟩ : ∃ q, n / N = q := ⟨_, rfl⟩
    have hdm := Nat.div_add_mod n N
    have hmod := Nat.mod_lt n hNpos
    rw [hq] at hdm
    obtain ⟨r, hr⟩ : ∃ r, n % N = r := ⟨_, rfl⟩
    rw [hr] at hdm hmod
    set t := q + 1 with ht
    have ht1 : 1 ≤ t := by omega
    have e : A * A * (Dn A * t) = N * q + N := by rw [ht, hN]; ring
    have hn' : n ≤ A * A * (Dn A * t) := by omega
    have hn'2 : A * A * (Dn A * t) ≤ n + N := by omega
    have h1 : (Mmin A n : ℝ) ≤ monoTriples A n (colStar A t) := by
      exact_mod_cast Mmin_le_mono (colStar A t)
    have h2 : (monoTriples A n (colStar A t) : ℝ)
        ≤ monoTriples A (A * A * (Dn A * t)) (colStar A t) := by
      exact_mod_cast monoTriples_mono A hn' (colStar A t)
    have h3 := mono_colStar hA ht1
    set n' := A * A * (Dn A * t) with hn'def
    have hr : (n':ℝ) ≤ n + N := by exact_mod_cast hn'2
    have hNn : 4 * (N:ℝ) < n := by exact_mod_cast hsmall
    have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have hn'0 : (0:ℝ) ≤ n' := Nat.cast_nonneg n'
    have h_sq : (n':ℝ) ^ 2 ≤ ((n:ℝ) + N) ^ 2 := pow_le_pow_left₀ hn'0 hr 2
    have h_div : (n':ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) ≤ ((n:ℝ) + N) ^ 2 / ((A:ℝ) ^ 3 * Dst A) :=
      div_le_div_of_nonneg_right h_sq hX.le
    have h_exp : ((n:ℝ) + N) ^ 2 / ((A:ℝ) ^ 3 * Dst A)
        = (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + (2 * n + N) / A := by
      rw [hNr]; field_simp; ring
    have h_small : (2 * (n:ℝ) + N) / A ≤ 9 / 8 * n := by
      rw [div_le_iff₀ hA0]
      nlinarith [mul_le_mul_of_nonneg_left hAr hn0]
    linarith

/-- **the conjecture for every integer `A ≥ 64`**:
  `n²/(A³D(A)) − 4n ≤ M_A(n) ≤ n²/(A³D(A)) + 7n`, `D(A) = 8A³ + 4A² − 2A + 1` -/
theorem Mmin_exact_64 {A : ℕ} (hA : 64 ≤ A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 4 * n ≤ Mmin A n
      ∧ (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n :=
  ⟨Mmin_lower_exact_64 hA n, Mmin_upper_exact (by omega) n⟩

end Asym
