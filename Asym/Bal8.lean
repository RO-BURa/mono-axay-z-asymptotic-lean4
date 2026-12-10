/-
  Asym.Bal8 — the third-order term, part 1 (SECOND_ORDER.md §7): two new estimates.

  * `red_above`: at a balanced point `c` the red mass in `[c, 2c]` equals the blue mass
    `β = c − Q(c)` below `c`; its linear cost pays the error `E₃` and, in addition, `β²`.
  * `phi3_excess`: the multiples' trade-off with the extra term `(N(c)/a)² ≤ β²`
    (blue multiples below `c` force red mass above `c`) has minimum `c²(a+1)/(a²(2a+3))`.
-/
import Asym.Bal7

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-- **bathtub**: a density on `[c, c + L]` with mass `M ≤ L` satisfies `M² ≤ 2 ∫ f(s)(s − c)` -/
lemma bathtub_sq {f : ℝ → ℝ} (hf : Col f) {c L : ℝ} (hL : 0 ≤ L)
    (hM : ∫ s in c..(c + L), f s ≤ L) :
    (∫ s in c..(c + L), f s) ^ 2 ≤ 2 * ∫ s in c..(c + L), f s * (s - c) := by
  set M := ∫ s in c..(c + L), f s with hMdef
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith) (fun s _ => hf.nonneg s)
  have hi : ∀ u v, IntervalIntegrable (fun s => f s * (s - c)) volume u v := fun u v =>
    (ii_col hf u v).mul_continuousOn (by fun_prop : Continuous fun s : ℝ => s - c).continuousOn
  have hlin : ∀ u v, IntervalIntegrable (fun s => M - (s - c)) volume u v := fun u v =>
    (by fun_prop : Continuous fun s : ℝ => M - (s - c)).intervalIntegrable u v
  -- below `c + M`:  f(s)(s − c) ≥ M f(s) − (M − (s − c))
  have h1 : ∫ s in c..(c + M), (M * f s - (M - (s - c))) ≤ ∫ s in c..(c + M), f s * (s - c) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (((ii_col hf _ _).const_mul M).sub (hlin _ _)) (hi _ _)
    intro s hs
    have h0 := hf.nonneg s
    have h1 := hf.le_one s
    have e : f s * (s - c) - (M * f s - (M - (s - c))) = (M - (s - c)) * (1 - f s) := by ring
    have : 0 ≤ (M - (s - c)) * (1 - f s) := mul_nonneg (by linarith [hs.2]) (by linarith)
    linarith
  -- above `c + M`:  f(s)(s − c) ≥ M f(s)
  have h2 : ∫ s in (c + M)..(c + L), M * f s ≤ ∫ s in (c + M)..(c + L), f s * (s - c) := by
    apply intervalIntegral.integral_mono_on (by linarith) ((ii_col hf _ _).const_mul M) (hi _ _)
    intro s hs
    have h0 := hf.nonneg s
    have : M * f s ≤ (s - c) * f s := mul_le_mul_of_nonneg_right (by linarith [hs.1]) h0
    linarith
  have h3 : ∫ s in c..(c + M), (M - (s - c)) = M ^ 2 / 2 := by
    have e := intervalIntegral.integral_comp_sub_right (fun t => M - t) c (a := c) (b := c + M)
    rw [e, show c - c = (0:ℝ) by ring, show c + M - c = M by ring,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hi c (c + M)) (hi (c + M) (c + L))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (ii_col hf c (c + M)) (ii_col hf (c + M) (c + L))
  rw [← hMdef] at hsplit2
  have e1 : ∫ s in c..(c + M), (M * f s - (M - (s - c)))
      = M * (∫ s in c..(c + M), f s) - ∫ s in c..(c + M), (M - (s - c)) := by
    rw [intervalIntegral.integral_sub ((ii_col hf _ _).const_mul M) (hlin _ _),
      intervalIntegral.integral_const_mul]
  have e2 : ∫ s in (c + M)..(c + L), M * f s = M * ∫ s in (c + M)..(c + L), f s :=
    intervalIntegral.integral_const_mul _ _
  rw [e1, h3] at h1
  rw [e2] at h2
  nlinarith

/-- **red mass above a balanced point**: with `β = c − Q(c)` and `T = 2β`,
  `2T (c − Q(2c − T)) + β² ≤ 2 ∫_c^{2c} r(s)(s − c)` -/
lemma red_above (hr : Col r) {c : ℝ} (hc : 0 < c) (hbal : Q r (2 * c) = c)
    (hβ : c - Q r c ≤ c / 8) :
    2 * (2 * (c - Q r c)) * (c - Q r (2 * c - 2 * (c - Q r c))) + (c - Q r c) ^ 2
      ≤ 2 * ∫ s in c..(2 * c), r s * (s - c) := by
  set β := c - Q r c with hβdef
  set T := 2 * β with hT
  have hβ0 : 0 ≤ β := by have := Q_le hr hc.le; linarith
  have hTc : T ≤ c := by linarith
  have hi : ∀ u v, IntervalIntegrable (fun s => r s * (s - c)) volume u v := fun u v =>
    (ii_col hr u v).mul_continuousOn (by fun_prop : Continuous fun s : ℝ => s - c).continuousOn
  set mf := c - Q r (2 * c - T) with hmf
  have hmf0 : 0 ≤ mf := by
    have := Q_mono hr (show 2 * c - T ≤ 2 * c by linarith); rw [hbal] at this; linarith
  have hfar_int : ∫ s in (2 * c - T)..(2 * c), r s = mf := by
    rw [← Q_sub hr, hbal]
  have hnear_int : ∫ s in c..(2 * c - T), r s = β - mf := by
    rw [← Q_sub hr]; rw [hβdef, hmf]; ring
  -- near part: bathtub on `[c, 2c − T]`
  have hL : 0 ≤ c - T := by linarith
  have hcL : c + (c - T) = 2 * c - T := by ring
  have hnear : (β - mf) ^ 2 ≤ 2 * ∫ s in c..(2 * c - T), r s * (s - c) := by
    have hb := bathtub_sq hr (c := c) hL (by
      rw [hcL, hnear_int]; linarith)
    rw [hcL, hnear_int] at hb
    exact hb
  -- far part: distance at least `c − T`
  have hfar : (c - T) * mf ≤ ∫ s in (2 * c - T)..(2 * c), r s * (s - c) := by
    rw [← hfar_int, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) ((ii_col hr _ _).const_mul _) (hi _ _)
    intro s hs
    have := hr.nonneg s
    have : (c - T) * r s ≤ (s - c) * r s := mul_le_mul_of_nonneg_right (by linarith [hs.1]) this
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi c (2 * c - T)) (hi (2 * c - T) (2 * c))
  have hkey : 0 ≤ mf * (mf + 2 * c - 10 * β) := mul_nonneg hmf0 (by linarith)
  nlinarith

/-- `∫₀^c min(x/a², (2/a)(c − x) + 2u/a²) = c²(a+1)/(a²(2a+3)) + u²/a²`, `u = c/(2a+3)` -/
lemma int_min_phi3 (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in (0:ℝ)..c, min (x / a ^ 2) (2 / a * (c - x) + 2 * (c / (2 * a + 3)) / a ^ 2)
      = c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3)) + (c / (2 * a + 3)) ^ 2 / a ^ 2 := by
  have h3 : 0 < 2 * a + 3 := by linarith
  set u := c / (2 * a + 3) with hu
  set s := c - u with hs
  have hu0 : 0 ≤ u := by positivity
  have hsu : s = (2 * a + 2) * u := by rw [hs, hu]; field_simp; ring
  have hs0 : 0 ≤ s := by rw [hsu]; positivity
  have hsc : s ≤ c := by linarith
  have hkey : ∀ x, 2 / a * (c - x) + 2 * u / a ^ 2 - x / a ^ 2 = (2 * a + 1) * (s - x) / a ^ 2 := by
    intro x
    have hc' : c = (2 * a + 3) * u := by rw [hu]; field_simp
    rw [hsu, hc']; field_simp; ring
  have hcont : Continuous (fun x : ℝ => min (x / a ^ 2) (2 / a * (c - x) + 2 * u / a ^ 2)) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 s)
    (hcont.intervalIntegrable s c)]
  have l1 : ∫ x in (0:ℝ)..s, min (x / a ^ 2) (2 / a * (c - x) + 2 * u / a ^ 2)
      = ∫ x in (0:ℝ)..s, x / a ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hs0] at hx
    simp only
    apply min_eq_left
    have := hkey x
    have : 0 ≤ (2 * a + 1) * (s - x) / a ^ 2 := by
      apply div_nonneg _ (by positivity); exact mul_nonneg (by linarith) (by linarith [hx.2])
    linarith
  have l2 : ∫ x in s..c, min (x / a ^ 2) (2 / a * (c - x) + 2 * u / a ^ 2)
      = ∫ x in s..c, (2 / a * (c - x) + 2 * u / a ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hsc] at hx
    simp only
    apply min_eq_right
    have := hkey x
    have : (2 * a + 1) * (s - x) / a ^ 2 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hx.1])
    linarith
  rw [l1, l2]
  have i1 : ∫ x in (0:ℝ)..s, x / a ^ 2 = s ^ 2 / (2 * a ^ 2) := by
    rw [intervalIntegral.integral_div, integral_id]; ring
  have i2 : ∫ x in s..c, (2 / a * (c - x) + 2 * u / a ^ 2) = u ^ 2 / a + 2 * u ^ 2 / a ^ 2 := by
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ => 2 / a * (c - x)).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x) c, integral_id]
    have e : c - s = u := by rw [hs]; ring
    rw [show c - c = (0:ℝ) by ring, e]
    ring
  rw [i1, i2]
  have hc' : c = (2 * a + 3) * u := by rw [hu]; field_simp
  rw [hsu, hc']
  field_simp
  ring

/-- **the multiples' trade-off with the forced red mass**: for `0 ≤ T₁ ≤ c`,
  `Φ₀ + (N(c)/a)² ≥ c²(a+1)/(a²(2a+3)) + ((2/a)(c − T₁) − T₁/a²) ∫₀^{T₁} (1 − μ)` -/
theorem phi3_excess (hμ : Col μ) (ha : 0 < a) {c T₁ : ℝ} (hc : 0 ≤ c) (hT0 : 0 ≤ T₁)
    (hTc : T₁ ≤ c) :
    c ^ 2 * (a + 1) / (a ^ 2 * (2 * a + 3))
        + (2 / a * (c - T₁) - T₁ / a ^ 2) * ∫ x in (0:ℝ)..T₁, (1 - μ x)
      ≤ (∫ x in (0:ℝ)..c, (μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (c - x)))
        + ((1 / a) * ∫ x in (0:ℝ)..c, (1 - μ x)) ^ 2 := by
  have h3 : 0 < 2 * a + 3 := by linarith
  set u := c / (2 * a + 3) with hu
  set lam := 2 * u / a ^ 2 with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hν : ∀ u v, IntervalIntegrable (fun x => 1 - μ x) volume u v := fun u v =>
    intervalIntegrable_const.sub (ii_col hμ u v)
  set Nc := ∫ x in (0:ℝ)..c, (1 - μ x) with hNc
  -- `(N/a)² ≥ λN − u²/a²`
  have hsq : lam * Nc - u ^ 2 / a ^ 2 ≤ ((1 / a) * Nc) ^ 2 := by
    have e : ((1 / a) * Nc) ^ 2 - (lam * Nc - u ^ 2 / a ^ 2) = ((1 / a) * Nc - u / a) ^ 2 := by
      rw [hlam]; field_simp; ring
    have := sq_nonneg ((1 / a) * Nc - u / a)
    linarith
  set F : ℝ → ℝ := fun x => μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (c - x) with hF
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v =>
    ((ii_col hμ u v).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x / a ^ 2).continuousOn
      |>.congr (by intro x _; simp only; ring)).add
      (((hν u v).const_mul (2 / a)).mul_continuousOn (by fun_prop))
  set Fl : ℝ → ℝ := fun x => F x + lam * (1 - μ x) with hFl
  have hFli : ∀ u v, IntervalIntegrable Fl volume u v := fun u v =>
    (hFi u v).add ((hν u v).const_mul lam)
  have hint : ∫ x in (0:ℝ)..c, Fl x = (∫ x in (0:ℝ)..c, F x) + lam * Nc := by
    simp only [hFl]
    rw [intervalIntegral.integral_add (hFi _ _) ((hν _ _).const_mul lam),
      intervalIntegral.integral_const_mul]
  have hmc : Continuous (fun x : ℝ => min (x / a ^ 2) (2 / a * (c - x) + lam)) := by fun_prop
  set gT := 2 / a * (c - T₁) - T₁ / a ^ 2 with hgT
  -- on `[0, T₁]`: `Fl ≥ min + (1 − μ) gT`
  have hlo : (∫ x in (0:ℝ)..T₁, min (x / a ^ 2) (2 / a * (c - x) + lam))
      + gT * ∫ x in (0:ℝ)..T₁, (1 - μ x) ≤ ∫ x in (0:ℝ)..T₁, Fl x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hmc.intervalIntegrable _ _) ((hν _ _).const_mul _)]
    apply intervalIntegral.integral_mono_on hT0
      ((hmc.intervalIntegrable _ _).add ((hν _ _).const_mul _)) (hFli _ _)
    intro x hx
    have hm0 := hμ.nonneg x
    have hm1 := hμ.le_one x
    have hgx : gT ≤ 2 / a * (c - x) + lam - x / a ^ 2 := by
      have e : 2 / a * (c - x) - x / a ^ 2 - gT = (T₁ - x) * (2 / a + 1 / a ^ 2) := by
        rw [hgT]; ring
      have : 0 ≤ (T₁ - x) * (2 / a + 1 / a ^ 2) :=
        mul_nonneg (by linarith [hx.2]) (by positivity)
      linarith
    have hmin : min (x / a ^ 2) (2 / a * (c - x) + lam) ≤ x / a ^ 2 := min_le_left _ _
    have hFl' : Fl x = x / a ^ 2 + (1 - μ x) * (2 / a * (c - x) + lam - x / a ^ 2) := by
      simp only [hFl, hF]; ring
    rw [hFl']
    have : (1 - μ x) * gT ≤ (1 - μ x) * (2 / a * (c - x) + lam - x / a ^ 2) :=
      mul_le_mul_of_nonneg_left hgx (by linarith)
    linarith
  -- on `[T₁, c]`: `Fl ≥ min` (a convex combination)
  have hhi : ∫ x in T₁..c, min (x / a ^ 2) (2 / a * (c - x) + lam) ≤ ∫ x in T₁..c, Fl x := by
    apply intervalIntegral.integral_mono_on hTc (hmc.intervalIntegrable _ _) (hFli _ _)
    intro x _
    have hm0 := hμ.nonneg x
    have hm1 := hμ.le_one x
    have e : Fl x = μ x * (x / a ^ 2) + (1 - μ x) * (2 / a * (c - x) + lam) := by
      simp only [hFl, hF]; ring
    rw [e]
    have k1 : μ x * min (x / a ^ 2) (2 / a * (c - x) + lam) ≤ μ x * (x / a ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hm0
    have k2 : (1 - μ x) * min (x / a ^ 2) (2 / a * (c - x) + lam)
        ≤ (1 - μ x) * (2 / a * (c - x) + lam) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    linarith
  have hsplitF := intervalIntegral.integral_add_adjacent_intervals (hFli 0 T₁) (hFli T₁ c)
  have hsplitm := intervalIntegral.integral_add_adjacent_intervals
    (hmc.intervalIntegrable (μ := volume) 0 T₁) (hmc.intervalIntegrable (μ := volume) T₁ c)
  have hmin := int_min_phi3 ha hc
  rw [← hu] at hmin
  have hlam' : 2 * u / a ^ 2 = lam := rfl
  rw [hlam'] at hmin
  rw [hmin] at hsplitm
  linarith

end Asym
