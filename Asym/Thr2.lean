/-
  Asym.Thr2 — Proposition T, part 2: the five windows and their integrals.

  Windows (threshold `q = 1_[0,B)`, `δ = 1/2 − B`):
    W1 = [0, B/a], W2 = [B/a, 2B/a]  (tiny coupled sums),
    W3 = [B, 2B]                      (middle sums),
    W4 = [2B, 1], W5 = [2aB, a]       (half-red deficit, only when `B < 1/2`).
-/
import Asym.Thr1

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a B : ℝ}

/-- `J` dominates the cost integrals over five disjoint windows -/
lemma J_ge_windows (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a)
    {t1 t2 t3 t4 t5 t6 : ℝ} (h0 : 0 ≤ t1) (h1 : t1 ≤ t2) (h2 : t2 ≤ t3) (h3 : t3 ≤ t4)
    (h4 : t4 ≤ t5) (h5 : t5 ≤ t6) (h6 : t6 ≤ a) :
    (∫ ω in (0:ℝ)..t1, cost a μ ρ (rd a μ q) ω) + (∫ ω in t1..t2, cost a μ ρ (rd a μ q) ω)
      + (∫ ω in t3..t4, cost a μ ρ (rd a μ q) ω) + (∫ ω in t4..t5, cost a μ ρ (rd a μ q) ω)
      + (∫ ω in t6..a, cost a μ ρ (rd a μ q) ω) ≤ J a μ q ρ := by
  have hr := Col.rd ha hμ hq
  have ii : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      IntervalIntegrable (cost a μ ρ (rd a μ q)) volume u v :=
    fun u v hu huv => ii_cost hμ hρ hr hu huv
  unfold J
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 t1 le_rfl h0)
      (ii t1 a h0 (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii t1 t2 h0 h1)
      (ii t2 a (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii t2 t3 (by linarith) h2)
      (ii t3 a (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii t3 t4 (by linarith) h3)
      (ii t4 a (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii t4 t5 (by linarith) h4)
      (ii t5 a (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii t5 t6 (by linarith) h5)
      (ii t6 a (by linarith) h6)]
  have g1 : 0 ≤ ∫ ω in t2..t3, cost a μ ρ (rd a μ q) ω :=
    int_cost_nonneg hμ hρ hr (by linarith) h2
  have g2 : 0 ≤ ∫ ω in t5..t6, cost a μ ρ (rd a μ q) ω :=
    int_cost_nonneg hμ hρ hr (by linarith) h5
  linarith

/-! ## W1 and W2: tiny coupled sums -/

lemma ii_mu_mul_id (hμ : Col μ) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    IntervalIntegrable (fun ω => μ (a * ω) * ω) volume 0 τ :=
  ii_of_bound_on ((hμ.meas.comp (measurable_const_mul a)).mul measurable_id) hτ0
    (fun ω hω => by
      simp only [Pi.mul_apply, Function.comp_apply, id_eq]
      rw [abs_mul, abs_of_nonneg hω.1]
      calc |μ (a * ω)| * ω ≤ 1 * τ := mul_le_mul (hμ.abs_le _) hω.2 hω.1 zero_le_one
        _ = τ := one_mul τ)

/-- `∫₀^τ (μ(aω)ω − c) = (1/a)∫₀^{aτ} μ(x) x/a − τc` -/
lemma int_W1 (hμ : Col μ) (ha : 0 < a) {τ : ℝ} (hτ0 : 0 ≤ τ) (c : ℝ) :
    ∫ ω in (0:ℝ)..τ, (μ (a * ω) * ω - c)
      = (1 / a) * (∫ x in (0:ℝ)..(a * τ), μ x * (x / a)) - τ * c := by
  rw [intervalIntegral.integral_sub (ii_mu_mul_id hμ hτ0) intervalIntegrable_const,
    intervalIntegral.integral_const]
  have hs := intervalIntegral.smul_integral_comp_mul_left (fun x => μ x * (x / a)) a
    (a := 0) (b := τ)
  simp only [mul_zero, smul_eq_mul] at hs
  have e : ∀ x, μ (a * x) * (a * x / a) = μ (a * x) * x := by
    intro x; congr 1; field_simp
  simp only [e] at hs
  rw [← hs]; simp only [smul_eq_mul, sub_zero]; field_simp

/-- `∫ᵤᵛ μ(aω) dω = (1/a) ∫_{au}^{av} μ` -/
lemma int_mu_scaled (ha : 0 < a) (u v : ℝ) :
    ∫ ω in u..v, μ (a * ω) = (1 / a) * ∫ x in (a * u)..(a * v), μ x := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => μ x) (ne_of_gt ha), smul_eq_mul,
    one_div]

/-! ## W3: middle sums -/

/-- `∫_B^{2B} (2e − (2B − ω))₊ = 2e²` -/
lemma int_pos_part (_hB : 0 ≤ B) {e : ℝ} (he0 : 0 ≤ e) (he : 2 * e ≤ B) :
    ∫ ω in B..(2 * B), max (2 * e - (2 * B - ω)) 0 = 2 * e ^ 2 := by
  have hc : Continuous (fun ω : ℝ => max (2 * e - (2 * B - ω)) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable B (2 * B - 2 * e))
    (hc.intervalIntegrable (2 * B - 2 * e) (2 * B))]
  have z : ∫ ω in B..(2 * B - 2 * e), max (2 * e - (2 * B - ω)) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro ω hω
    rw [Set.uIcc_of_le (by linarith)] at hω
    simp only
    exact max_eq_right (by linarith [hω.2])
  have l : ∫ ω in (2 * B - 2 * e)..(2 * B), max (2 * e - (2 * B - ω)) 0
      = ∫ ω in (2 * B - 2 * e)..(2 * B), (ω - (2 * B - 2 * e)) := by
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [Set.uIcc_of_le (by linarith)] at hω
    simp only
    rw [max_eq_left (by linarith [hω.1])]; ring
  rw [z, l, intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
  ring

/-- the middle window: `∫_B^{2B} cost ≥ 2∫₀^B (1−r)(B−ζ) − 2 s₂ e − 2e²` -/
lemma W3_bound (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) (hB : 0 ≤ B)
    (_h2Ba : 2 * B ≤ a) (he : 2 * (B - Q (rd a μ q) B) ≤ B) :
    2 * (∫ ζ in (0:ℝ)..B, (1 - rd a μ q ζ) * (B - ζ))
        - 2 * (Q (rd a μ q) (2 * B) - Q (rd a μ q) B) * (B - Q (rd a μ q) B)
        - 2 * (B - Q (rd a μ q) B) ^ 2
      ≤ ∫ ω in B..(2 * B), cost a μ ρ (rd a μ q) ω := by
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha hμ hq
  set e := B - Q r B with hedef
  set s₂ := Q r (2 * B) - Q r B with hs₂
  have he0 : 0 ≤ e := by have := Q_le hr hB; linarith
  have hs₂0 : 0 ≤ s₂ := by have := Q_mono hr (show B ≤ 2 * B by linarith); linarith
  -- pointwise
  set g : ℝ → ℝ := fun ω => 2 * (∫ ζ in (0:ℝ)..B, Gk r B ω ζ) - max (2 * e - (2 * B - ω)) 0
    with hg
  have hgc : ∀ ω ∈ Icc B (2 * B), g ω ≤ cost a μ ρ r ω := by
    intro ω hω
    simp only [hg]
    rw [Gk_int_left hr hω.1 (by linarith [hω.2])]
    exact cost_ge_mid hμ hρ hr hω.1 hω.2
  have hgi : IntervalIntegrable g volume B (2 * B) := by
    have h1 : IntervalIntegrable (fun ω => 2 * ∫ ζ in (0:ℝ)..B, Gk r B ω ζ) volume B (2 * B) :=
      ii_of_bound (C := 2 * B) ((measurable_int_Gk hr B B).const_mul 2) (fun ω => by
        rw [abs_mul, abs_two]; have := abs_int_Gk_le hr B ω hB; linarith) _ _
    have h2 : Continuous (fun ω : ℝ => max (2 * e - (2 * B - ω)) 0) := by fun_prop
    exact h1.sub (h2.intervalIntegrable _ _)
  have hmono := intervalIntegral.integral_mono_on (show B ≤ 2 * B by linarith) hgi
    (ii_cost hμ hρ hr hB (by linarith)) hgc
  -- the integral of g
  have hval : ∫ ω in B..(2 * B), g ω
      = 2 * (∫ ζ in (0:ℝ)..B, (1 - r ζ) * ∫ u in B..(2 * B - ζ), (1 - r u)) - 2 * e ^ 2 := by
    simp only [hg]
    have h1 : IntervalIntegrable (fun ω => 2 * ∫ ζ in (0:ℝ)..B, Gk r B ω ζ) volume B (2 * B) :=
      ii_of_bound (C := 2 * B) ((measurable_int_Gk hr B B).const_mul 2) (fun ω => by
        rw [abs_mul, abs_two]; have := abs_int_Gk_le hr B ω hB; linarith) _ _
    have h2 : Continuous (fun ω : ℝ => max (2 * e - (2 * B - ω)) 0) := by fun_prop
    rw [intervalIntegral.integral_sub h1 (h2.intervalIntegrable _ _),
      int_pos_part hB he0 he, intervalIntegral.integral_const_mul, Gk_swap hr B (2 * B) B]
    congr 2
    apply intervalIntegral.integral_congr
    intro ζ hζ
    rw [Set.uIcc_of_le hB] at hζ
    exact Gk_int_right hr hζ.1 (by linarith [hζ.2])
  -- the inner integral is at least `(B − ζ) − s₂`
  have hin : ∀ ζ ∈ Icc (0:ℝ) B, (1 - r ζ) * ((B - ζ) - s₂)
      ≤ (1 - r ζ) * ∫ u in B..(2 * B - ζ), (1 - r u) := by
    intro ζ hζ
    apply mul_le_mul_of_nonneg_left _ (by linarith [hr.le_one ζ])
    have e1 : ∫ u in B..(2 * B - ζ), (1 - r u) = (2 * B - ζ - B) - (Q r (2 * B - ζ) - Q r B) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr _ _),
        intervalIntegral.integral_const, ← Q_sub hr]
      simp
    have e2 := Q_mono hr (show 2 * B - ζ ≤ 2 * B by linarith [hζ.1])
    rw [e1]; linarith
  have hKc : Continuous (fun ζ => ∫ u in B..(2 * B - ζ), (1 - r u)) := by
    have hc := intervalIntegral.continuous_primitive
      (fun u v => (intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr u v)) B
    exact hc.comp (continuous_const.sub continuous_id)
  have hi1 : IntervalIntegrable (fun ζ => (1 - r ζ) * ((B - ζ) - s₂)) volume 0 B :=
    ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr 0 B)).mul_continuousOn
      (by fun_prop)
  have hi2 : IntervalIntegrable (fun ζ => (1 - r ζ) * ∫ u in B..(2 * B - ζ), (1 - r u))
      volume 0 B :=
    ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr 0 B)).mul_continuousOn
      hKc.continuousOn
  have hmono2 := intervalIntegral.integral_mono_on hB hi1 hi2 hin
  have hsplit : ∫ ζ in (0:ℝ)..B, (1 - r ζ) * ((B - ζ) - s₂)
      = (∫ ζ in (0:ℝ)..B, (1 - r ζ) * (B - ζ)) - s₂ * e := by
    have hi3 : IntervalIntegrable (fun ζ => (1 - r ζ) * (B - ζ)) volume 0 B :=
      ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr 0 B)).mul_continuousOn
        (by fun_prop)
    have hi4 : IntervalIntegrable (fun ζ => (1 - r ζ) * s₂) volume 0 B :=
      ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr 0 B)).mul_const s₂
    have e3 : (fun ζ => (1 - r ζ) * ((B - ζ) - s₂))
        = fun ζ => (1 - r ζ) * (B - ζ) - (1 - r ζ) * s₂ := by funext ζ; ring
    rw [e3, intervalIntegral.integral_sub hi3 hi4, intervalIntegral.integral_mul_const]
    have e4 : ∫ ζ in (0:ℝ)..B, (1 - r ζ) = e := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr 0 B)]
      simp [Q, hedef]
    rw [e4]; ring
  rw [hval] at hmono
  rw [hsplit] at hmono2
  nlinarith

end Asym
