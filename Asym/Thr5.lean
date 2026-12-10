/-
  Asym.Thr5 — Proposition T, part 5: assembly.

  **Theorem (`threshold_second_order`).** Let `a ≥ 8192`. If the non-multiples are coloured by a
  threshold (`q = 1` on `[0,B)` and `0` on `[B,a]`, or the reverse), then for every `μ`, `ρ`

      1 − 1/(2a) − 1.001/a²  ≤  8a² J(μ, q, ρ).

  Together with `J(g*) = a/D(a)` this pins the second-order term `−1/(2a)` of `8a² J_min`
  within threshold colourings (paper, Proposition 9.2; the matching upper bound is Thr6).
-/
import Asym.Thr4

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ : ℝ → ℝ} {a B : ℝ}

/-- the three first windows, before choosing the main case -/
lemma Thr.windows123 (ht : Thr q a B) (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 8 ≤ a)
    (hB1 : 1 / 3 ≤ B) (hB2 : B ≤ a / 16)
    {t5 t6 W : ℝ} (h5 : 2 * B ≤ t5) (h56 : t5 ≤ t6) (h6 : t6 ≤ a)
    (hW : W ≤ (∫ ω in (2 * B)..t5, cost a μ ρ (rd a μ q) ω)
      + ∫ ω in t6..a, cost a μ ρ (rd a μ q) ω) :
    ((1 / a) * (∫ x in (0:ℝ)..B, μ x * (x / a)) - B / a * (2 * (B / a - Q (rd a μ q) (B / a))))
      + (B / a - 2 * (2 * B / a - Q (rd a μ q) (2 * B / a)))
          * (Q (rd a μ q) (2 * B) - Q (rd a μ q) B)
      + (2 * (∫ ζ in (0:ℝ)..B, (1 - rd a μ q ζ) * (B - ζ))
          - 2 * (Q (rd a μ q) (2 * B) - Q (rd a μ q) B) * (B - Q (rd a μ q) B)
          - 2 * (B - Q (rd a μ q) B) ^ 2)
      + W ≤ J a μ q ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  have hB0 : 0 < B := by linarith
  set τ₁ := B / a with hτ₁
  set τ₂ := 2 * B / a with hτ₂
  have hτ₁0 : 0 ≤ τ₁ := by positivity
  have hτ12 : τ₁ ≤ τ₂ := by rw [hτ₁, hτ₂]; gcongr; linarith
  have hτ2B : τ₂ ≤ B := by rw [hτ₂, div_le_iff₀ ha0]; nlinarith
  have hτ21 : τ₂ ≤ 1 := by rw [hτ₂, div_le_iff₀ ha0]; linarith
  have haτ₁ : a * τ₁ = B := by rw [hτ₁]; field_simp
  have haτ₂ : a * τ₂ = 2 * B := by rw [hτ₂]; field_simp
  have hJ := J_ge_windows hμ hq hρ ha1 hτ₁0 hτ12 hτ2B (show B ≤ 2 * B by linarith) h5 h56 h6
  -- W1
  have hW1 : (1 / a) * (∫ x in (0:ℝ)..B, μ x * (x / a)) - τ₁ * (2 * (τ₁ - Q r τ₁))
      ≤ ∫ ω in (0:ℝ)..τ₁, cost a μ ρ r ω := by
    rw [← haτ₁, ← int_W1 hμ ha0 hτ₁0]
    apply intervalIntegral.integral_mono_on hτ₁0
      ((ii_mu_mul_id hμ hτ₁0).sub intervalIntegrable_const) (ii_cost hμ hρ hr le_rfl hτ₁0)
    intro ω hω
    exact cost_ge_tiny hμ hρ hr (hτ₁.symm ▸ (by linarith : τ₁ ≤ 1)) hω.1 hω.2
  -- W2
  set K := τ₁ - 2 * (τ₂ - Q r τ₂) with hK
  have hW2 : K * (Q r (2 * B) - Q r B) ≤ ∫ ω in τ₁..τ₂, cost a μ ρ r ω := by
    have hii : IntervalIntegrable (fun ω => μ (a * ω)) volume τ₁ τ₂ :=
      ii_of_bound (C := 1) (hμ.meas.comp (measurable_const_mul a)) (fun _ => hμ.abs_le _) _ _
    have hmono := intervalIntegral.integral_mono_on hτ12 (hii.mul_const K)
      (ii_cost hμ hρ hr hτ₁0 hτ12) (fun ω hω => by
        have k := cost_ge_tiny_mu (a := a) (ρ := ρ) hμ hr hτ21 (hτ₁0.trans hω.1) hω.2
        have k2 : μ (a * ω) * K ≤ μ (a * ω) * (ω - 2 * (τ₂ - Q r τ₂)) :=
          mul_le_mul_of_nonneg_left (by rw [hK]; linarith [hω.1]) (hμ.nonneg _)
        linarith)
    rw [intervalIntegral.integral_mul_const, int_mu_scaled ha0, haτ₁, haτ₂,
      ← ht.red_eq hμ hq ha1 le_rfl (by linarith) (by linarith)] at hmono
    linarith
  -- W3
  have hW3 := W3_bound hμ hq hρ ha1 hB0.le (by linarith) (by
    have k1 := ht.blue_eq hμ hq ha1 hB0.le le_rfl
    have k2 : ∫ x in (0:ℝ)..B, (1 - μ x) ≤ B := by
      have := intervalIntegral.integral_mono_on hB0.le
        (intervalIntegrable_const.sub (ii_col hμ 0 B)) intervalIntegrable_const
        (fun x _ => by linarith [hμ.nonneg x] : ∀ x ∈ Icc (0:ℝ) B, 1 - μ x ≤ 1)
      simpa using this
    have k3 : (1 / a) * ∫ x in (0:ℝ)..B, (1 - μ x) ≤ B / 8 := by
      have : (1 / a) * ∫ x in (0:ℝ)..B, (1 - μ x) ≤ (1 / a) * B :=
        mul_le_mul_of_nonneg_left k2 (by positivity)
      have : (1 / a) * B ≤ B / 8 := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left hB0.le (by norm_num) ha
      linarith
    rw [← hrdef] at k1; rw [k1]; linarith)
  rw [← hrdef] at hW3
  linarith

/-- the main case `m ≤ B/4` -/
theorem Thr.core (ht : Thr q a B) (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 8 ≤ a)
    (hB1 : 1 / 3 ≤ B) (hB2 : B ≤ a / 16)
    (hm : ∫ x in (0:ℝ)..B, (1 - μ x) ≤ B / 4)
    {t5 t6 W : ℝ} (h5 : 2 * B ≤ t5) (h56 : t5 ≤ t6) (h6 : t6 ≤ a)
    (hW : W ≤ (∫ ω in (2 * B)..t5, cost a μ ρ (rd a μ q) ω)
      + ∫ ω in t6..a, cost a μ ρ (rd a μ q) ω) :
    B ^ 2 / (a * (2 * a + 1)) - 2 * (B / (2 * a + 1)) ^ 2 * (1 + 2 / (a - 3 / 2)) / a ^ 2 + W
      ≤ J a μ q ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hB0 : 0 < B := by linarith
  have hJ := ht.windows123 hμ hq hρ ha hB1 hB2 h5 h56 h6 hW
  set m := ∫ x in (0:ℝ)..B, (1 - μ x) with hmdef
  have hm0 : 0 ≤ m := intervalIntegral.integral_nonneg hB0.le (fun x _ => by linarith [hμ.le_one x])
  -- threshold values
  have he : B - Q (rd a μ q) B = (1 / a) * m := ht.blue_eq hμ hq ha1 hB0.le le_rfl
  have he1 : B / a - Q (rd a μ q) (B / a) = (1 / a) * ∫ x in (0:ℝ)..(B / a), (1 - μ x) :=
    ht.blue_eq hμ hq ha1 (by positivity) (by rw [div_le_iff₀ ha0]; nlinarith)
  have hτ2B : 2 * B / a ≤ B := by rw [div_le_iff₀ ha0]; nlinarith
  have he2 : 2 * B / a - Q (rd a μ q) (2 * B / a) ≤ B - Q (rd a μ q) B := blue_mono hr hτ2B
  have hs2 : 0 ≤ Q (rd a μ q) (2 * B) - Q (rd a μ q) B := by
    have := Q_mono hr (show B ≤ 2 * B by linarith); linarith
  have hw := ht.blue_weight_eq hμ hq ha1 hB0.le
  -- the R₂ terms are nonnegative in the main case
  have hR2 : 0 ≤ (B / a - 2 * (2 * B / a - Q (rd a μ q) (2 * B / a)))
      * (Q (rd a μ q) (2 * B) - Q (rd a μ q) B)
      - 2 * (Q (rd a μ q) (2 * B) - Q (rd a μ q) B) * (B - Q (rd a μ q) B) := by
    have k : 0 ≤ B / a - 2 * (2 * B / a - Q (rd a μ q) (2 * B / a)) - 2 * (B - Q (rd a μ q) B) := by
      have : (1 / a) * m ≤ (1 / a) * (B / 4) := mul_le_mul_of_nonneg_left hm (by positivity)
      have e3 : (1 / a) * (B / 4) = B / a / 4 := by ring
      linarith
    nlinarith
  -- the λ-trick
  have hlt := lam_trick hμ ha hB0 hm
  rw [← hmdef] at hlt
  have hsplit : ∫ x in (0:ℝ)..B, (μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (B - x))
      = (1 / a) * (∫ x in (0:ℝ)..B, μ x * (x / a))
        + 2 * ((1 / a) * ∫ ζ in (0:ℝ)..B, (1 - μ ζ) * (B - ζ)) := by
    have i1 : IntervalIntegrable (fun x => μ x * x / a ^ 2) volume 0 B :=
      ((ii_col hμ 0 B).mul_continuousOn (continuous_id.continuousOn)).div_const _
    have i2 : IntervalIntegrable (fun x => 2 / a * (1 - μ x) * (B - x)) volume 0 B :=
      (((intervalIntegrable_const.sub (ii_col hμ 0 B)).const_mul (2 / a)).mul_continuousOn
        (by fun_prop))
    rw [intervalIntegral.integral_add i1 i2]
    have e1 : ∫ x in (0:ℝ)..B, μ x * x / a ^ 2 = (1 / a) * ∫ x in (0:ℝ)..B, μ x * (x / a) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro x _; simp only; field_simp
    have e2 : ∫ x in (0:ℝ)..B, 2 / a * (1 - μ x) * (B - x)
        = 2 * ((1 / a) * ∫ ζ in (0:ℝ)..B, (1 - μ ζ) * (B - ζ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro x _; simp only; ring
    rw [e1, e2]
  rw [hsplit] at hlt
  -- the final algebra
  have ha32 : 0 < a - 3 / 2 := by linarith
  have hne1 : a - 3 / 2 ≠ 0 := ne_of_gt ha32
  have hne2 : 2 * a - 3 ≠ 0 := by intro h; linarith
  have hne3 : 2 * a + 1 ≠ 0 := by intro h; linarith
  have hne4 : a ≠ 0 := ne_of_gt ha0
  set ms := B / (2 * a + 1) with hms
  have hsq : 0 ≤ ((a - 3 / 2) * (m - ms) - 2 * ms) ^ 2 / ((a - 3 / 2) * a ^ 2) := by positivity
  have hid : B ^ 2 / (2 * a ^ 2) + (2 * a + 1) / a ^ 2 * m ^ 2 / 2 - (2 * a + 1) / a ^ 2 * ms * m
      - 2 * ((1 / a) * m) ^ 2
      - (B ^ 2 / (a * (2 * a + 1)) - 2 * ms ^ 2 * (1 + 2 / (a - 3 / 2)) / a ^ 2)
      = ((a - 3 / 2) * (m - ms) - 2 * ms) ^ 2 / ((a - 3 / 2) * a ^ 2) := by
    have e32 : a - 3 / 2 = (2 * a - 3) / 2 := by ring
    rw [hms, e32]; field_simp; ring
  rw [he, he1, hw] at hJ
  rw [he] at hR2
  have hX : B / a * (2 * ((1 / a) * ∫ x in (0:ℝ)..(B / a), (1 - μ x)))
      = 2 * B / a ^ 2 * ∫ x in (0:ℝ)..(B / a), (1 - μ x) := by ring
  rw [hX] at hJ
  linarith

/-- too many blue multiples below the threshold -/
theorem Thr.many_blue (ht : Thr q a B) (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 512 ≤ a)
    (hB1 : 1 / 3 ≤ B) (hB2 : B ≤ a / 16)
    (hm : B / 4 < ∫ x in (0:ℝ)..B, (1 - μ x)) :
    B ^ 2 / (32 * a) ≤ J a μ q ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hB0 : 0 < B := by linarith
  have hJ := ht.windows123 (W := 0) hμ hq hρ (by linarith) hB1 hB2 (t5 := 2 * B) (t6 := a) le_rfl
    (by linarith) le_rfl (by simp)
  set m := ∫ x in (0:ℝ)..B, (1 - μ x) with hmdef
  have hmB : m ≤ B := by
    have := intervalIntegral.integral_mono_on hB0.le
      (intervalIntegrable_const.sub (ii_col hμ 0 B)) intervalIntegrable_const
      (fun x _ => by linarith [hμ.nonneg x] : ∀ x ∈ Icc (0:ℝ) B, 1 - μ x ≤ 1)
    simpa using this
  have hbt := bathtub hμ hB0.le hmB
  rw [← hmdef] at hbt
  have hw := ht.blue_weight_eq hμ hq ha1 hB0.le
  have he : B - Q (rd a μ q) B = (1 / a) * m := ht.blue_eq hμ hq ha1 hB0.le le_rfl
  have hτ₁ : 0 ≤ B / a := by positivity
  have he1 : B / a - Q (rd a μ q) (B / a) ≤ B / a := by
    have := Q_nonneg hr hτ₁; linarith
  have he10 : 0 ≤ B / a - Q (rd a μ q) (B / a) := by have := Q_le hr hτ₁; linarith
  have hτ₂ : 0 ≤ 2 * B / a := by positivity
  have he2 : 2 * B / a - Q (rd a μ q) (2 * B / a) ≤ 2 * B / a := by
    have := Q_nonneg hr hτ₂; linarith
  have he20 : 0 ≤ 2 * B / a - Q (rd a μ q) (2 * B / a) := by have := Q_le hr hτ₂; linarith
  have hs2 : Q (rd a μ q) (2 * B) - Q (rd a μ q) B = (1 / a) * ∫ x in B..(2 * B), μ x :=
    ht.red_eq hμ hq ha1 le_rfl (by linarith) (by linarith)
  have hs2le : (1 / a) * ∫ x in B..(2 * B), μ x ≤ B / a := by
    have := intervalIntegral.integral_mono_on (show B ≤ 2 * B by linarith) (ii_col hμ B (2 * B))
      intervalIntegrable_const (fun x _ => hμ.le_one x)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) ha0.le
  have hs20 : 0 ≤ (1 / a) * ∫ x in B..(2 * B), μ x :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) (fun x _ => hμ.nonneg x))
  have hμx : 0 ≤ (1 / a) * ∫ x in (0:ℝ)..B, μ x * (x / a) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hB0.le
      (fun x hx => mul_nonneg (hμ.nonneg x) (div_nonneg hx.1 ha0.le)))
  have hma : (1 / a) * m ≤ B / a := by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hmB ha0.le
  have hm0 : 0 ≤ m := intervalIntegral.integral_nonneg hB0.le (fun x _ => by linarith [hμ.le_one x])
  have hma0 : 0 ≤ (1 / a) * m := mul_nonneg (by positivity) hm0
  rw [he, hs2, hw] at hJ
  -- crude bounds on the error terms
  have k1 : B / a * (2 * (B / a - Q (rd a μ q) (B / a))) ≤ 2 * (B / a) ^ 2 := by nlinarith
  have k2 : -(4 * (B / a) ^ 2) ≤ (B / a - 2 * (2 * B / a - Q (rd a μ q) (2 * B / a)))
      * ((1 / a) * ∫ x in B..(2 * B), μ x) := by
    have e : 2 * B / a = 2 * (B / a) := by ring
    rw [e] at he2 ⊢
    nlinarith
  have k3 : 2 * ((1 / a) * ∫ x in B..(2 * B), μ x) * ((1 / a) * m) ≤ 2 * (B / a) ^ 2 := by
    have := mul_le_mul hs2le hma hma0 hτ₁; nlinarith
  have k4 : 2 * ((1 / a) * m) ^ 2 ≤ 2 * (B / a) ^ 2 := by
    nlinarith
  have k5 : B ^ 2 / (16 * a) ≤ 2 * ((1 / a) * ∫ ζ in (0:ℝ)..B, (1 - μ ζ) * (B - ζ)) := by
    have : (B / 4) ^ 2 ≤ m ^ 2 := by nlinarith
    have k6 : m ^ 2 / 2 ≤ ∫ ζ in (0:ℝ)..B, (1 - μ ζ) * (B - ζ) := hbt
    have e : 2 * ((1 / a) * ∫ ζ in (0:ℝ)..B, (1 - μ ζ) * (B - ζ))
        = (2 / a) * ∫ ζ in (0:ℝ)..B, (1 - μ ζ) * (B - ζ) := by ring
    rw [e]
    have : B ^ 2 / (16 * a) = (2 / a) * ((B / 4) ^ 2 / 2) := by field_simp; ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have k7 : 10 * (B / a) ^ 2 ≤ B ^ 2 / (32 * a) := by
    have e : 10 * (B / a) ^ 2 = B ^ 2 * 10 / a ^ 2 := by ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg B) ha0.le) (show (0:ℝ) ≤ a - 320 by linarith)]
  have e5 : B ^ 2 / (32 * a) = B ^ 2 / (16 * a) - B ^ 2 / (32 * a) := by ring
  linarith

/-! ## The numerical endgame -/

lemma final_numeric (ha : 8192 ≤ a) :
    1 - 1 / (2 * a) - 1001 / (1000 * a ^ 2)
      ≤ 2 * a / (2 * a + 1) * (1 - 2 * (1 + 2 / (a - 3 / 2)) / (a * (2 * a + 1)))
        - 1 / (4 * a ^ 2 * (1 - 1 / a) ^ 2 * (1 - 1 / (2 * a)) ^ 2) := by
  have ha0 : 0 < a := by linarith
  have ha32 : 0 < a - 3 / 2 := by linarith
  -- (i)
  have i1 : 1 - 1 / (2 * a) + 2499 / (10000 * a ^ 2) ≤ 2 * a / (2 * a + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have e : (1 - 1 / (2 * a) + 2499 / (10000 * a ^ 2)) * (2 * a + 1)
        = 2 * a - 2 / (10000 * a) + 2499 / (10000 * a ^ 2) := by field_simp; ring
    rw [e]
    have : 2499 / (10000 * a ^ 2) ≤ 2 / (10000 * a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  -- (ii)
  have i2 : 2 * (1 + 2 / (a - 3 / 2)) / (a * (2 * a + 1)) ≤ 10003 / (10000 * a ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : 2 / (a - 3 / 2) ≤ 1 / 4000 := by
      rw [div_le_div_iff₀ ha32 (by norm_num)]; linarith
    have : 0 ≤ 2 / (a - 3 / 2) := by positivity
    nlinarith
  have i2' : 0 ≤ 2 * (1 + 2 / (a - 3 / 2)) / (a * (2 * a + 1)) := by positivity
  -- (iii)
  have i3 : 1 / (4 * a ^ 2 * (1 - 1 / a) ^ 2 * (1 - 1 / (2 * a)) ^ 2) ≤ 2501 / (10000 * a ^ 2) := by
    set y := (1 - 1 / a) * (1 - 1 / (2 * a)) with hy
    have hy1 : 1 - 3 / (2 * a) ≤ y := by
      rw [hy]
      have : 0 ≤ 1 / a * (1 / (2 * a)) := by positivity
      have e : (1 - 1 / a) * (1 - 1 / (2 * a)) = 1 - 3 / (2 * a) + 1 / a * (1 / (2 * a)) := by
        field_simp; ring
      linarith
    have hy2 : 3 / (2 * a) ≤ 3 / 16384 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hy3 : (16381 : ℝ) / 16384 ≤ y := by linarith
    have hy0 : 0 < y := by linarith
    have e : 4 * a ^ 2 * (1 - 1 / a) ^ 2 * (1 - 1 / (2 * a)) ^ 2 = 4 * a ^ 2 * y ^ 2 := by
      rw [hy]; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((16381 : ℝ) / 16384) ^ 2 ≤ y ^ 2 := by nlinarith
    nlinarith
  have hc1 : 2 * a / (2 * a + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hc0 : 0 ≤ 2 * a / (2 * a + 1) := by positivity
  have key : 2 * a / (2 * a + 1) * (1 - 2 * (1 + 2 / (a - 3 / 2)) / (a * (2 * a + 1)))
      ≥ 2 * a / (2 * a + 1) - 2 * (1 + 2 / (a - 3 / 2)) / (a * (2 * a + 1)) := by
    nlinarith
  have hfin : 1 - 1 / (2 * a) - 1001 / (1000 * a ^ 2)
      ≤ 1 - 1 / (2 * a) + 2499 / (10000 * a ^ 2) - 10003 / (10000 * a ^ 2)
        - 2501 / (10000 * a ^ 2) := by
    have e : 1 - 1 / (2 * a) + 2499 / (10000 * a ^ 2) - 10003 / (10000 * a ^ 2)
        - 2501 / (10000 * a ^ 2) = 1 - 1 / (2 * a) - 10005 / (10000 * a ^ 2) := by ring
    rw [e]
    have : 10005 / (10000 * a ^ 2) ≤ 1001 / (1000 * a ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  linarith

/-! ## Far cases -/

lemma Thr.Q_lo (ht : Thr q a B) {t : ℝ} (h0 : 0 ≤ t) (htB : t ≤ B) : Q q t = t := by
  unfold Q
  have : ∫ x in (0:ℝ)..t, q x = ∫ x in (0:ℝ)..t, (1:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton B).ae_notMem volume] with x hx hmem
    rw [Set.uIoc_of_le h0] at hmem
    have hxB : x < B := lt_of_le_of_ne (hmem.2.trans htB) (by simpa using hx)
    exact ht.1 x (le_of_lt hmem.1) hxB
  rw [this]; simp

lemma Thr.Q_small (ht : Thr q a B) (hq : Col q) (hB : B ≤ 1 / 1024) {t : ℝ} (h0 : 0 ≤ t)
    (hta : t ≤ a) : Q q t ≤ 1 / 1024 := by
  set B' := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hB'1 : B' ≤ 1 / 1024 := max_le hB (by norm_num)
  rcases le_total t B' with h | h
  · have := Q_le hq h0; linarith
  · have hz : ∫ x in B'..t, q x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
      · simp
      intro x hx
      rw [Set.uIcc_of_le h] at hx
      exact ht.2 x ((le_max_left B 0).trans hx.1) (hx.2.trans hta)
    have := Q_sub hq B' t
    have := Q_le hq hB'0
    linarith

/-- every threshold position away from `[1/2 − 1/80, a/16]` costs more than `1/(8a²)` -/
theorem Thr.far (ht : Thr q a B) (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 8192 ≤ a)
    (hB : B < 1 / 2 - 1 / 80 ∨ a / 16 < B) : 1 ≤ 8 * a ^ 2 * J a μ q ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  set L := a / 16 with hL
  have hfinR : L ^ 2 / (64 * a ^ 2) ≤ J a μ q ρ → 1 ≤ 8 * a ^ 2 * J a μ q ρ := by
    intro h
    have e : L ^ 2 / (64 * a ^ 2) = 1 / 16384 := by rw [hL]; field_simp; ring
    rw [e] at h; nlinarith
  rcases hB with hB | hB
  · rcases le_or_gt B (1 / 1024) with hs | hs
    · -- almost everything blue: swap and use Lemma R
      have hR := lemmaR (a := a) (μ := fun y => 1 - μ y) (q := fun y => 1 - q y)
        (ρ := fun y => 1 - ρ y) hμ.swap hq.swap hρ.swap (by linarith) (L := L) le_rfl
        (by rw [hL]; linarith)
        (by rw [Q_compl q hq]; have := ht.Q_small hq hs (t := L) (by positivity) (by rw [hL]; linarith)
            rw [hL] at this ⊢; nlinarith)
        (by rw [Q_compl q hq]; have := ht.Q_small hq hs (t := 1 / 16) (by norm_num) (by linarith)
            linarith)
      rw [J_swap (ne_of_gt ha0)] at hR
      exact hfinR hR
    · -- an intermediate threshold: Lemma H with e = 1/a
      have hB1 : B < 1 := by linarith
      have hbl : B - Q (rd a μ q) B ≤ 1 / a := by
        rw [ht.blue_eq hμ hq ha1 (by linarith) le_rfl]
        have : ∫ x in (0:ℝ)..B, (1 - μ x) ≤ 1 := by
          have := intervalIntegral.integral_mono_on (by linarith : (0:ℝ) ≤ B)
            (intervalIntegrable_const.sub (ii_col hμ 0 B)) intervalIntegrable_const
            (fun x _ => by linarith [hμ.nonneg x] : ∀ x ∈ Icc (0:ℝ) B, 1 - μ x ≤ 1)
          simp at this; linarith
        calc (1 / a) * ∫ x in (0:ℝ)..B, (1 - μ x) ≤ (1 / a) * 1 :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 / a := by ring
      have hrd : Q (rd a μ q) 1 - Q (rd a μ q) B ≤ 1 / a := by
        rw [ht.red_eq hμ hq ha1 le_rfl hB1.le (by linarith)]
        have : ∫ x in B..1, μ x ≤ 1 := by
          have := intervalIntegral.integral_mono_on hB1.le (ii_col hμ B 1) intervalIntegrable_const
            (fun x _ => hμ.le_one x)
          simp at this; linarith
        calc (1 / a) * ∫ x in B..1, μ x ≤ (1 / a) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 / a := by ring
      have h1a : 1 / a ≤ 1 / 8192 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
      have hmin : 4 * (1 / a) ≤ min B (1 / 2 - B - 1 / a) := by
        apply le_min <;> linarith
      have hY : 0 < 1 - (2 * B + 4 * (1 / a)) - B / a := by
        have : B / a ≤ 1 / 8192 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; nlinarith
        linarith
      have hH := lemmaH hμ hq hρ ha1 (by linarith) (by positivity) hbl hrd hmin hY
      have hθ : 1 / 1024 ≤ min B (1 / 2 - B - 1 / a) := by
        apply le_min (by linarith)
        have : 1 / a ≤ 1 / 8192 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
        linarith
      have hΛ : 1 / 80 ≤ 1 - (2 * B + 4 * (1 / a)) - B / a := by
        have : 4 * (1 / a) + B / a ≤ 1 / 80 := by
          have : 1 / a ≤ 1 / 8192 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
          have : B / a ≤ 1 / 8192 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; nlinarith
          linarith
        linarith
      have h1 : 1 / (8 * a ^ 2) ≤ (min B (1 / 2 - B - 1 / a)) ^ 2 / 2 := by
        have : (1 / 1024 : ℝ) ^ 2 ≤ (min B (1 / 2 - B - 1 / a)) ^ 2 := by
          apply pow_le_pow_left₀ (by norm_num) hθ
        have : 1 / (8 * a ^ 2) ≤ (1 / 1024 : ℝ) ^ 2 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have h2 : 1 / (8 * a ^ 2) ≤ 2 * (1 / a) * (1 - (2 * B + 4 * (1 / a)) - B / a) := by
        have : 2 * (1 / a) * (1 / 80) ≤ 2 * (1 / a) * (1 - (2 * B + 4 * (1 / a)) - B / a) :=
          mul_le_mul_of_nonneg_left hΛ (by positivity)
        have : 1 / (8 * a ^ 2) ≤ 2 * (1 / a) * (1 / 80) := by
          rw [div_le_iff₀ (by positivity)]
          have e : 2 * (1 / a) * (1 / 80) * (8 * a ^ 2) = a / 5 := by field_simp; ring
          rw [e]; linarith
        linarith
      have := le_trans (le_min h1 h2) hH
      have e : 8 * a ^ 2 * (1 / (8 * a ^ 2)) = 1 := by field_simp
      nlinarith
  · -- a long red initial segment: Lemma R
    have hR := lemmaR hμ hq hρ (by linarith) (L := L) le_rfl (by rw [hL]; linarith)
      (by rw [ht.Q_lo (by positivity) (by linarith)]
          have : 0 ≤ L / 32 := by positivity
          linarith)
      (by rw [ht.Q_lo (by norm_num) (by linarith)]; norm_num)
    exact hfinR hR

/-! ## The theorem -/

set_option maxHeartbeats 1000000 in
/-- **Proposition T** (threshold colourings of the non-multiples, red first) -/
theorem threshold_second_order_explicit (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 8192 ≤ a)
    (ht : Thr q a B) :
    2 * a / (2 * a + 1) * (1 - 2 * (1 + 2 / (a - 3 / 2)) / (a * (2 * a + 1)))
        - 1 / (4 * a ^ 2 * (1 - 1 / a) ^ 2 * (1 - 1 / (2 * a)) ^ 2)
      ≤ 8 * a ^ 2 * J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  set c := 2 * a / (2 * a + 1) * (1 - 2 * (1 + 2 / (a - 3 / 2)) / (a * (2 * a + 1))) with hc
  set h := 16 * a ^ 2 * (1 - 1 / a) ^ 2 * (1 - 1 / (2 * a)) ^ 2 with hh
  have hh0 : 0 < h := by
    have : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one ha0]; linarith
    have : 0 < 1 - 1 / (2 * a) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
    positivity
  have hκ : 2 * (1 + 2 / (a - 3 / 2)) / (a * (2 * a + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 2 / (a - 3 / 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have k : (8192:ℝ) * 1 ≤ a * (2 * a + 1) :=
      mul_le_mul ha (by linarith) zero_le_one (by linarith)
    linarith
  have hc0 : 0 ≤ c := by
    rw [hc]; apply mul_nonneg (by positivity); linarith
  have hc1 : c ≤ 1 := by
    rw [hc]
    have : 2 * a / (2 * a + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have : 0 ≤ 2 * (1 + 2 / (a - 3 / 2)) / (a * (2 * a + 1)) := by
      have : 0 ≤ 2 / (a - 3 / 2) := div_nonneg (by norm_num) (by linarith)
      positivity
    calc 2 * a / (2 * a + 1) * (1 - 2 * (1 + 2 / (a - 3 / 2)) / (a * (2 * a + 1)))
        ≤ 1 * 1 := mul_le_mul (by assumption) (by linarith) (by linarith) zero_le_one
      _ = 1 := by ring
  have e4h : 1 / (4 * a ^ 2 * (1 - 1 / a) ^ 2 * (1 - 1 / (2 * a)) ^ 2) = 4 / h := by
    rw [hh]; field_simp; ring
  rw [e4h]
  have hle1 : c - 4 / h ≤ 1 := by
    have : 0 ≤ 4 / h := by positivity
    linarith
  -- far cases
  by_cases hfar : B < 1 / 2 - 1 / 80 ∨ a / 16 < B
  · exact le_trans hle1 (ht.far hμ hq hρ ha hfar)
  push Not at hfar
  obtain ⟨hB1, hB2⟩ := hfar
  have hB0 : 0 < B := by linarith
  by_cases hmany : B / 4 < ∫ x in (0:ℝ)..B, (1 - μ x)
  · have hJ := ht.many_blue hμ hq hρ (by linarith) (by linarith) hB2 hmany
    have : 1 ≤ 8 * a ^ 2 * J a μ q ρ := by
      have k : 8 * a ^ 2 * (B ^ 2 / (32 * a)) = a * B ^ 2 / 4 := by field_simp; ring
      have hB2' : (1 / 2 - 1 / 80 : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB1 2
      have k2 : (8192 : ℝ) * (1 / 2 - 1 / 80) ^ 2 ≤ a * B ^ 2 :=
        mul_le_mul ha hB2' (by norm_num) (by linarith)
      have k3 : 8 * a ^ 2 * (B ^ 2 / (32 * a)) ≤ 8 * a ^ 2 * J a μ q ρ :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
      rw [k] at k3
      norm_num at k2
      linarith
    linarith
  push Not at hmany
  -- main case
  have hκ' : 8 * a ^ 2 * (B ^ 2 / (a * (2 * a + 1))
      - 2 * (B / (2 * a + 1)) ^ 2 * (1 + 2 / (a - 3 / 2)) / a ^ 2) = c * (4 * B ^ 2) := by
    rw [hc]; field_simp; ring
  rcases le_or_gt (1 / 2) B with hBh | hBh
  · have hJ := ht.core hμ hq hρ (by linarith) (by linarith) hB2 hmany (t5 := 2 * B) (t6 := a)
      (W := 0) le_rfl (by linarith) le_rfl (by simp)
    have : c * (4 * B ^ 2) ≤ 8 * a ^ 2 * J a μ q ρ := by
      rw [← hκ']
      have := mul_le_mul_of_nonneg_left hJ (by positivity : (0:ℝ) ≤ 8 * a ^ 2)
      linarith
    have : c ≤ c * (4 * B ^ 2) := by
      have h2B : (1:ℝ) ≤ 2 * B := by linarith
      have : (1:ℝ) ≤ 4 * B ^ 2 := by
        have := one_le_pow₀ (n := 2) h2B
        nlinarith
      exact le_mul_of_one_le_right hc0 this
    have : 0 ≤ 4 / h := by positivity
    linarith
  · have hH := ht.half_red_deficit hμ hq hρ (by linarith) (by linarith) hBh
    have h2aB1 : (1:ℝ) ≤ 2 * a * B := by
      calc (1:ℝ) ≤ 2 * 8192 * (1 / 2 - 1 / 80) := by norm_num
        _ ≤ 2 * a * B := by gcongr
    have h2aB2 : 2 * a * B ≤ a := by
      have : 2 * a * B ≤ 2 * a * (1 / 2) := by gcongr
      linarith
    have hJ := ht.core hμ hq hρ (by linarith) (by linarith) hB2 hmany (t5 := 1) (t6 := 2 * a * B)
      (by linarith) h2aB1 h2aB2 hH
    set δ := 1 / 2 - B with hδ
    have eH : 8 * a ^ 2 * ((1 - 1 / a) ^ 2 * (2 * δ - δ / a) ^ 2 / 2) = h * δ ^ 2 := by
      rw [hh]; field_simp; ring
    have e4 : 4 * B ^ 2 = (1 - 2 * δ) ^ 2 := by rw [hδ]; ring
    have hmain : c * (1 - 2 * δ) ^ 2 + h * δ ^ 2 ≤ 8 * a ^ 2 * J a μ q ρ := by
      rw [← e4, ← hκ', ← eH]
      have := mul_le_mul_of_nonneg_left hJ (by positivity : (0:ℝ) ≤ 8 * a ^ 2)
      linarith
    have hsq : c - 4 * c ^ 2 / h ≤ c * (1 - 2 * δ) ^ 2 + h * δ ^ 2 := by
      have e : c * (1 - 2 * δ) ^ 2 + h * δ ^ 2 - (c - 4 * c ^ 2 / h)
          = (h * δ - 2 * c) ^ 2 / h + 4 * c * δ ^ 2 := by field_simp; ring
      have : 0 ≤ (h * δ - 2 * c) ^ 2 / h + 4 * c * δ ^ 2 := by positivity
      linarith
    have : 4 * c ^ 2 / h ≤ 4 / h := by
      apply div_le_div_of_nonneg_right _ hh0.le
      have := pow_le_one₀ (n := 2) hc0 hc1
      linarith
    linarith

/-- **Proposition T**, clean form: `8a²J ≥ 1 − 1/(2a) − 1.001/a²` for red-first thresholds -/
theorem threshold_second_order (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 8192 ≤ a)
    (ht : Thr q a B) :
    1 - 1 / (2 * a) - 1001 / (1000 * a ^ 2) ≤ 8 * a ^ 2 * J a μ q ρ :=
  le_trans (final_numeric ha) (threshold_second_order_explicit hμ hq hρ ha ht)

/-- blue-first thresholds, by the colour swap -/
theorem threshold_second_order_blue (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 8192 ≤ a)
    (ht : Thr (fun y => 1 - q y) a B) :
    1 - 1 / (2 * a) - 1001 / (1000 * a ^ 2) ≤ 8 * a ^ 2 * J a μ q ρ := by
  have h := threshold_second_order (μ := fun y => 1 - μ y) (ρ := fun y => 1 - ρ y)
    hμ.swap hq.swap hρ.swap ha ht
  rwa [J_swap (by linarith)] at h

end Asym
