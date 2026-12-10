/-
  Asym.Thr4 — Proposition T, part 4: values of the window terms for a threshold density,
  the pointwise-minimum ("λ-trick") bound for the multiples, and a bathtub bound.
-/
import Asym.Thr3

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ : ℝ → ℝ} {a B : ℝ}

/-! ## Values for a threshold density -/

lemma Thr.blue_eq (ht : Thr q a B) (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {t : ℝ}
    (h0 : 0 ≤ t) (htB : t ≤ B) :
    t - Q (rd a μ q) t = (1 / a) * ∫ x in (0:ℝ)..t, (1 - μ x) := by
  have hr := Col.rd ha hμ hq
  have e1 : t - Q (rd a μ q) t = ∫ x in (0:ℝ)..t, (1 - rd a μ q x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr 0 t)]; simp [Q]
  rw [e1, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(Set.countable_singleton B).ae_notMem volume] with x hx hmem
  rw [Set.uIoc_of_le h0] at hmem
  have hxB : x < B := lt_of_le_of_ne (hmem.2.trans htB) (by simpa using hx)
  rw [ht.one_sub_rd ha (le_of_lt hmem.1) hxB]; ring

lemma Thr.red_eq (ht : Thr q a B) (hμ : Col μ) (hq : Col q) (ha : 1 ≤ a) {u v : ℝ}
    (h0 : B ≤ u) (h1 : u ≤ v) (h2 : v ≤ a) :
    Q (rd a μ q) v - Q (rd a μ q) u = (1 / a) * ∫ x in u..v, μ x := by
  have hr := Col.rd ha hμ hq
  rw [Q_sub hr, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le h1] at hx
  simp only
  rw [ht.rd_hi (h0.trans hx.1) (hx.2.trans h2)]; ring

lemma Thr.blue_weight_eq (ht : Thr q a B) (_hμ : Col μ) (_hq : Col q) (ha : 1 ≤ a) (hB : 0 ≤ B) :
    ∫ ζ in (0:ℝ)..B, (1 - rd a μ q ζ) * (B - ζ)
      = (1 / a) * ∫ ζ in (0:ℝ)..B, (1 - μ ζ) * (B - ζ) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(Set.countable_singleton B).ae_notMem volume] with x hx hmem
  rw [Set.uIoc_of_le hB] at hmem
  have hxB : x < B := lt_of_le_of_ne hmem.2 (by simpa using hx)
  rw [ht.one_sub_rd ha (le_of_lt hmem.1) hxB]; ring

/-! ## Integrals of a ramp -/

/-- `∫_u^v max(c(x − x₀), 0) = c (v − x₀)²/2` when `u ≤ x₀ ≤ v`, `c ≥ 0` -/
lemma int_ramp {c x₀ u v : ℝ} (hc : 0 ≤ c) (h1 : u ≤ x₀) (h2 : x₀ ≤ v) :
    ∫ x in u..v, max (c * (x - x₀)) 0 = c * (v - x₀) ^ 2 / 2 := by
  have hcont : Continuous (fun x : ℝ => max (c * (x - x₀)) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable u x₀)
    (hcont.intervalIntegrable x₀ v)]
  have z : ∫ x in u..x₀, max (c * (x - x₀)) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro x hx
    rw [Set.uIcc_of_le h1] at hx
    simp only
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc (by linarith [hx.2]))
  have l : ∫ x in x₀..v, max (c * (x - x₀)) 0 = ∫ x in x₀..v, c * (x - x₀) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le h2] at hx
    simp only
    exact max_eq_left (mul_nonneg hc (by linarith [hx.1]))
  rw [z, l, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
  ring

/-! ## The bathtub bound -/

/-- `∫₀^B ν(x)(B − x) ≥ m²/2` for a density `ν = 1 − μ` of mass `m ≤ B` -/
lemma bathtub (hμ : Col μ) (hB : 0 ≤ B) (hmB : ∫ x in (0:ℝ)..B, (1 - μ x) ≤ B) :
    (∫ x in (0:ℝ)..B, (1 - μ x)) ^ 2 / 2 ≤ ∫ x in (0:ℝ)..B, (1 - μ x) * (B - x) := by
  set m := ∫ x in (0:ℝ)..B, (1 - μ x) with hm
  have hm0 : 0 ≤ m := intervalIntegral.integral_nonneg hB (fun x _ => by linarith [hμ.le_one x])
  have hν : ∀ u v, IntervalIntegrable (fun x => 1 - μ x) volume u v := fun u v =>
    intervalIntegrable_const.sub (ii_col hμ u v)
  have hpt : ∀ x ∈ Icc (0:ℝ) B,
      m * (1 - μ x) - max (1 * (x - (B - m))) 0 ≤ (1 - μ x) * (B - x) := by
    intro x _
    have k0 := hμ.nonneg x; have k1 := hμ.le_one x
    rcases le_total (x - (B - m)) 0 with h | h
    · rw [max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_left (by linarith)]; nlinarith
  have hint := intervalIntegral.integral_mono_on hB
    (((hν 0 B).const_mul m).sub ((by fun_prop : Continuous fun x : ℝ => max (1 * (x - (B - m))) 0).intervalIntegrable _ _))
    ((hν 0 B).mul_continuousOn (by fun_prop)) hpt
  rw [intervalIntegral.integral_sub ((hν 0 B).const_mul m)
      ((by fun_prop : Continuous fun x : ℝ => max (1 * (x - (B - m))) 0).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, int_ramp zero_le_one (by linarith) (by linarith)] at hint
  rw [← hm] at hint
  nlinarith

/-! ## The pointwise minimum for the multiples (λ-trick) -/

/-- With `m = ∫₀^B (1 − μ)`, `c = (2a+1)/a²`, `m* = B/(2a+1)` and `m ≤ B/4`:
`B²/(2a²) + c m²/2 − c m* m ≤ ∫₀^B [μ x x/a² + (2/a)(1 − μ x)(B − x)] − (2B/a²) ∫₀^{B/a} (1 − μ)`. -/
lemma lam_trick (hμ : Col μ) (ha : 8 ≤ a) (hB : 0 < B)
    (hm : ∫ x in (0:ℝ)..B, (1 - μ x) ≤ B / 4) :
    B ^ 2 / (2 * a ^ 2)
        + (2 * a + 1) / a ^ 2 * (∫ x in (0:ℝ)..B, (1 - μ x)) ^ 2 / 2
        - (2 * a + 1) / a ^ 2 * (B / (2 * a + 1)) * (∫ x in (0:ℝ)..B, (1 - μ x))
      ≤ (∫ x in (0:ℝ)..B, (μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (B - x)))
        - 2 * B / a ^ 2 * ∫ x in (0:ℝ)..(B / a), (1 - μ x) := by
  have ha0 : 0 < a := by linarith
  set m := ∫ x in (0:ℝ)..B, (1 - μ x) with hmdef
  set c := (2 * a + 1) / a ^ 2 with hc
  set ms := B / (2 * a + 1) with hms
  set lam := c * (m - ms) with hlam
  set x₀ := B - m with hx₀
  have hm0 : 0 ≤ m := intervalIntegral.integral_nonneg hB.le (fun x _ => by linarith [hμ.le_one x])
  have hc0 : 0 < c := by positivity
  have hBa : B / a ≤ B / 8 := div_le_div_of_nonneg_left hB.le (by norm_num) ha
  have hBa0 : 0 ≤ B / a := by positivity
  have hx0a : B / a ≤ x₀ := by linarith
  have hx0B : x₀ ≤ B := by linarith
  have hcms : c * ms = B / a ^ 2 := by
    rw [hc, hms]; field_simp
  have hν : ∀ u v, IntervalIntegrable (fun x => 1 - μ x) volume u v := fun u v =>
    intervalIntegrable_const.sub (ii_col hμ u v)
  set F : ℝ → ℝ := fun x => μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (B - x) with hF
  have hFi : ∀ u v, IntervalIntegrable F volume u v := fun u v =>
    ((ii_col hμ u v).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x / a ^ 2).continuousOn
      |>.congr (by intro x _; simp only; ring)).add
      (((hν u v).const_mul (2 / a)).mul_continuousOn (by fun_prop))
  -- the bound on λ
  have hlamB : lam ≤ c * (B / 4) := by
    rw [hlam]; apply mul_le_mul_of_nonneg_left _ hc0.le
    have : 0 ≤ ms := by positivity
    linarith
  have hlam2 : c * (B / 4) ≤ 2 / a * (B - B / a) - 2 * B / a ^ 2 - (B / a) / a ^ 2 := by
    rw [hc]
    have e : 2 / a * (B - B / a) - 2 * B / a ^ 2 - (B / a) / a ^ 2
        = B * (8 * a ^ 2 - 16 * a - 4) / (4 * a ^ 3) := by field_simp; ring
    have e2 : (2 * a + 1) / a ^ 2 * (B / 4) = B * (2 * a ^ 2 + a) / (4 * a ^ 3) := by
      field_simp
    rw [e, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hB.le
    nlinarith
  -- pointwise on [0, B/a]
  have hp1 : ∀ x ∈ Icc (0:ℝ) (B / a),
      x / a ^ 2 ≤ F x - 2 * B / a ^ 2 * (1 - μ x) - lam * (1 - μ x) := by
    intro x hx
    simp only [hF]
    have k0 := hμ.nonneg x; have k1 := hμ.le_one x
    have hbr : 0 ≤ 2 / a * (B - x) - 2 * B / a ^ 2 - lam - x / a ^ 2 := by
      have t1 : 2 / a * (B - B / a) ≤ 2 / a * (B - x) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [hx.2]
      have t2 : x / a ^ 2 ≤ (B / a) / a ^ 2 := by
        apply div_le_div_of_nonneg_right hx.2 (by positivity)
      linarith
    have e : μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (B - x) - 2 * B / a ^ 2 * (1 - μ x)
        - lam * (1 - μ x) - x / a ^ 2
        = (1 - μ x) * (2 / a * (B - x) - 2 * B / a ^ 2 - lam - x / a ^ 2) := by ring
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - μ x) hbr]
  -- pointwise on [B/a, B]
  have hp2 : ∀ x ∈ Icc (B / a) B,
      x / a ^ 2 - max (c * (x - x₀)) 0 ≤ F x - lam * (1 - μ x) := by
    intro x _
    simp only [hF]
    have k0 := hμ.nonneg x; have k1 := hμ.le_one x
    have hid : 2 / a * (B - x) - x / a ^ 2 - lam = -(c * (x - x₀)) := by
      rw [hlam, hx₀, hc, hms]; field_simp; ring
    have e : μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (B - x) - lam * (1 - μ x) - x / a ^ 2
        = (1 - μ x) * (2 / a * (B - x) - x / a ^ 2 - lam) := by ring
    rcases le_total (c * (x - x₀)) 0 with h | h
    · rw [max_eq_right h]
      have : 0 ≤ (1 - μ x) * (2 / a * (B - x) - x / a ^ 2 - lam) :=
        mul_nonneg (by linarith) (by rw [hid]; linarith)
      linarith
    · rw [max_eq_left h]
      have : -(c * (x - x₀)) ≤ (1 - μ x) * (2 / a * (B - x) - x / a ^ 2 - lam) := by
        rw [hid]; nlinarith
      linarith
  -- integrate
  have hcont1 : Continuous (fun x : ℝ => x / a ^ 2) := by fun_prop
  have hI1 := intervalIntegral.integral_mono_on hBa0 (hcont1.intervalIntegrable _ _)
    (((hFi 0 (B / a)).sub ((hν 0 (B / a)).const_mul (2 * B / a ^ 2))).sub
      ((hν 0 (B / a)).const_mul lam)) hp1
  have hI2 := intervalIntegral.integral_mono_on (by linarith : B / a ≤ B)
    ((hcont1.intervalIntegrable _ _).sub
      ((by fun_prop : Continuous fun x : ℝ => max (c * (x - x₀)) 0).intervalIntegrable _ _))
    ((hFi (B / a) B).sub ((hν (B / a) B).const_mul lam)) hp2
  rw [intervalIntegral.integral_sub ((hFi 0 (B / a)).sub ((hν 0 (B / a)).const_mul (2 * B / a ^ 2)))
      ((hν 0 (B / a)).const_mul lam),
    intervalIntegral.integral_sub (hFi 0 (B / a)) ((hν 0 (B / a)).const_mul (2 * B / a ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI1
  rw [intervalIntegral.integral_sub (hFi (B / a) B) ((hν (B / a) B).const_mul lam),
    intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => max (c * (x - x₀)) 0).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, int_ramp hc0.le hx0a hx0B] at hI2
  have hsplitF := intervalIntegral.integral_add_adjacent_intervals (hFi 0 (B / a)) (hFi (B / a) B)
  have hsplitν := intervalIntegral.integral_add_adjacent_intervals (hν 0 (B / a)) (hν (B / a) B)
  have hx2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont1.intervalIntegrable (μ := volume) 0 (B / a))
    (hcont1.intervalIntegrable (μ := volume) (B / a) B)
  have hxval : ∫ x in (0:ℝ)..B, x / a ^ 2 = B ^ 2 / (2 * a ^ 2) := by
    rw [intervalIntegral.integral_div, integral_id]; ring
  rw [← hmdef] at hsplitν
  have hBx : (B - x₀) = m := by rw [hx₀]; ring
  rw [hBx] at hI2
  -- assemble
  have hlm : lam * m = lam * (∫ x in (0:ℝ)..(B / a), (1 - μ x))
      + lam * (∫ x in (B / a)..B, (1 - μ x)) := by rw [← hsplitν]; ring
  have key : B ^ 2 / (2 * a ^ 2) - c * m ^ 2 / 2 + lam * m
      ≤ (∫ x in (0:ℝ)..B, F x) - 2 * B / a ^ 2 * ∫ x in (0:ℝ)..(B / a), (1 - μ x) := by
    linarith
  have hfin : B ^ 2 / (2 * a ^ 2) + c * m ^ 2 / 2 - c * ms * m
      = B ^ 2 / (2 * a ^ 2) - c * m ^ 2 / 2 + lam * m := by
    rw [hlam]; ring
  rw [hfin]
  exact key

end Asym
