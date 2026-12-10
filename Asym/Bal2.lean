/-
  Asym.Bal2 — Theorem G, part 2 (SECOND_ORDER.md §6.1 (B3) and §6.2 (d)).

  The balanced identity: if `Q(2c) = c`, `2c ≤ Y` and `P ≥ K := P(Y)` on `[0, 2c]`, then
    Q(Y)² − ∫₀^Y P₊ − ∫₀^Y (K − P)₊
      = Lin_c + 2cG + G² − ∫₀^{2c} P₋ − ∫_{2c}^Y P₊ − ∫_{2c}^Y (K − P)₊,
  `G = Q(Y) − c`,  `Lin_c = 2∫₀^c (1 − r)(c − s) + 2∫_c^{2c} r(s)(s − c)`.
  Plus the triangle bounds used for the far red mass.
-/
import Asym.Bal1

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-! ## `∫₀^X Q = ∫₀^X r(s)(X − s)` -/

/-- kernel `(t, s) ↦ r(s)·1[s ≤ t]` -/
def Lk (r : ℝ → ℝ) (t s : ℝ) : ℝ := if s ≤ t then r s else 0

lemma Lk_meas (hr : Col r) : Measurable (fun p : ℝ × ℝ => Lk r p.1 p.2) := by
  unfold Lk
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    (hr.meas.comp measurable_snd) measurable_const

lemma Lk_abs (hr : Col r) (t s : ℝ) : |Lk r t s| ≤ 1 := by
  unfold Lk; split_ifs
  · exact hr.abs_le s
  · simp

lemma int_Q (hr : Col r) {X : ℝ} (hX : 0 ≤ X) :
    ∫ t in (0:ℝ)..X, Q r t = ∫ s in (0:ℝ)..X, r s * (X - s) := by
  have hiS : ∀ t u v : ℝ, IntervalIntegrable (fun s => Lk r t s) volume u v := fun t u v =>
    ii_of_bound ((Lk_meas hr).comp (measurable_const.prodMk measurable_id))
      (fun s => Lk_abs hr t s) u v
  have hiT : ∀ s u v : ℝ, IntervalIntegrable (fun t => Lk r t s) volume u v := fun s u v =>
    ii_of_bound ((Lk_meas hr).comp (measurable_id.prodMk measurable_const))
      (fun t => Lk_abs hr t s) u v
  -- inner integral in s
  have h1 : ∀ t ∈ uIcc (0:ℝ) X, Q r t = ∫ s in (0:ℝ)..X, Lk r t s := by
    intro t ht
    rw [uIcc_of_le hX] at ht
    rw [← intervalIntegral.integral_add_adjacent_intervals (hiS t 0 t) (hiS t t X)]
    have z : ∫ s in t..X, Lk r t s = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
      · simp
      filter_upwards [(Set.countable_singleton t).ae_notMem volume] with s hs hmem
      rw [Set.uIoc_of_le ht.2] at hmem
      have : t < s := lt_of_le_of_ne hmem.1.le (fun h => hs (by simp [h]))
      simp only [Lk]; rw [if_neg (by linarith)]
    rw [z, add_zero]
    unfold Q
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [Lk]; rw [if_pos hs.2]
  rw [intervalIntegral.integral_congr h1]
  -- swap
  rw [intervalIntegral_intervalIntegral_swap]
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hX] at hs
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hiT s 0 s) (hiT s s X)]
    have z : ∫ t in (0:ℝ)..s, Lk r t s = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
      · simp
      filter_upwards [(Set.countable_singleton s).ae_notMem volume] with t ht hmem
      rw [Set.uIoc_of_le hs.1] at hmem
      have : t < s := lt_of_le_of_ne hmem.2 (fun h => ht (by simp [h]))
      simp only [Lk]; rw [if_neg (by linarith)]
    have l : ∫ t in s..X, Lk r t s = ∫ t in s..X, r s := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hs.2] at ht
      simp only [Lk]; rw [if_pos ht.1]
    rw [z, l, zero_add, intervalIntegral.integral_const, smul_eq_mul]; ring
  · refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      refine ENNReal.mul_ne_top ?_ ?_ <;>
        · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    · exact (Lk_meas hr).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun p => by
        simpa [Real.norm_eq_abs, Function.uncurry] using Lk_abs hr p.1 p.2)

/-! ## The linear cost -/

/-- the linear cost of the deviation from the threshold `1[0,c)` -/
def Lin (r : ℝ → ℝ) (c : ℝ) : ℝ :=
  2 * (∫ s in (0:ℝ)..c, (1 - r s) * (c - s)) + 2 * ∫ s in c..(2 * c), r s * (s - c)

lemma ii_r_mul (hr : Col r) (f : ℝ → ℝ) (hf : Continuous f) (u v : ℝ) :
    IntervalIntegrable (fun s => r s * f s) volume u v :=
  (ii_col hr u v).mul_continuousOn hf.continuousOn

/-- `∫₀^{2c} P = c² − Lin_c` when `Q(2c) = c` -/
lemma int_P_bal (hr : Col r) {c : ℝ} (hc : 0 ≤ c) (hbal : Q r (2 * c) = c) :
    ∫ t in (0:ℝ)..(2 * c), Pf r t = c ^ 2 - Lin r c := by
  have h2c : 0 ≤ 2 * c := by linarith
  have hQc : Continuous (Q r) := continuous_Q hr
  have hP : ∫ t in (0:ℝ)..(2 * c), Pf r t
      = 2 * (∫ s in (0:ℝ)..(2 * c), r s * (2 * c - s)) - (2 * c) ^ 2 / 2 := by
    unfold Pf
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun t => 2 * Q r t)).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun t : ℝ => t)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, int_Q hr h2c, integral_id]
    ring
  -- split ∫₀^{2c} r(s)(2c − s) at c
  have hs1 : ∫ s in (0:ℝ)..(2 * c), r s * (2 * c - s)
      = (∫ s in (0:ℝ)..c, r s * (2 * c - s)) + ∫ s in c..(2 * c), r s * (2 * c - s) :=
    (intervalIntegral.integral_add_adjacent_intervals (ii_r_mul hr (fun s => 2 * c - s) (by fun_prop) 0 c)
      (ii_r_mul hr _ (by fun_prop) c (2 * c))).symm
  have hA : ∫ s in (0:ℝ)..c, r s * (2 * c - s)
      = (∫ s in (0:ℝ)..c, r s * (c - s)) + c * ∫ s in (0:ℝ)..c, r s := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (ii_r_mul hr _ (by fun_prop) 0 c)
        ((ii_col hr 0 c).const_mul c)]
    apply intervalIntegral.integral_congr; intro s _; simp only; ring
  have hB : ∫ s in c..(2 * c), r s * (2 * c - s)
      = c * (∫ s in c..(2 * c), r s) - ∫ s in c..(2 * c), r s * (s - c) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_col hr c (2 * c)).const_mul c)
        (ii_r_mul hr _ (by fun_prop) c (2 * c))]
    apply intervalIntegral.integral_congr; intro s _; simp only; ring
  have hQ : (∫ s in (0:ℝ)..c, r s) + ∫ s in c..(2 * c), r s = c := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ii_col hr 0 c) (ii_col hr c (2 * c))]
    exact hbal
  have hL : ∫ s in (0:ℝ)..c, (1 - r s) * (c - s)
      = c ^ 2 / 2 - ∫ s in (0:ℝ)..c, r s * (c - s) := by
    have e : (fun s => (1 - r s) * (c - s)) = fun s => (c - s) - r s * (c - s) := by
      funext s; ring
    rw [e, intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun s : ℝ => c - s)).intervalIntegrable _ _)
        (ii_r_mul hr (fun s => c - s) (by fun_prop) 0 c),
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous (fun s : ℝ => s)).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [hP, hs1, hA, hB]
  unfold Lin
  rw [hL]
  have : c * (∫ s in (0:ℝ)..c, r s) + c * (∫ s in c..(2 * c), r s) = c * c := by
    rw [← mul_add, hQ]
  nlinarith [this]

/-- **(B3) the balanced identity** -/
theorem bal_identity (hr : Col r) {c Y : ℝ} (hc : 0 ≤ c) (_h2cY : 2 * c ≤ Y)
    (hbal : Q r (2 * c) = c) (hK : ∀ t ∈ Icc (0:ℝ) (2 * c), Pf r Y ≤ Pf r t) :
    Q r Y ^ 2 - (∫ t in (0:ℝ)..Y, max (Pf r t) 0) - (∫ t in (0:ℝ)..Y, max (Pf r Y - Pf r t) 0)
      = Lin r c + 2 * c * (Q r Y - c) + (Q r Y - c) ^ 2
        - (∫ t in (0:ℝ)..(2 * c), max (-Pf r t) 0) - (∫ t in (2 * c)..Y, max (Pf r t) 0)
        - (∫ t in (2 * c)..Y, max (Pf r Y - Pf r t) 0) := by
  have h2c : 0 ≤ 2 * c := by linarith
  have hPc := continuous_Pf hr
  have i1 : ∀ u v : ℝ, IntervalIntegrable (fun t => max (Pf r t) 0) volume u v :=
    fun u v => (hPc.max continuous_const).intervalIntegrable u v
  have i2 : ∀ u v : ℝ, IntervalIntegrable (fun t => max (Pf r Y - Pf r t) 0) volume u v :=
    fun u v => ((continuous_const.sub hPc).max continuous_const).intervalIntegrable u v
  have i3 : ∀ u v : ℝ, IntervalIntegrable (fun t => max (-Pf r t) 0) volume u v :=
    fun u v => (hPc.neg.max continuous_const).intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1 0 (2 * c)) (i1 (2 * c) Y),
    ← intervalIntegral.integral_add_adjacent_intervals (i2 0 (2 * c)) (i2 (2 * c) Y)]
  have z : ∫ t in (0:ℝ)..(2 * c), max (Pf r Y - Pf r t) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro t ht
    rw [uIcc_of_le h2c] at ht
    simp only
    exact max_eq_right (by linarith [hK t ht])
  have hpos : ∫ t in (0:ℝ)..(2 * c), max (Pf r t) 0
      = (∫ t in (0:ℝ)..(2 * c), Pf r t) + ∫ t in (0:ℝ)..(2 * c), max (-Pf r t) 0 := by
    rw [← intervalIntegral.integral_add (hPc.intervalIntegrable _ _) (i3 _ _)]
    apply intervalIntegral.integral_congr; intro t _; simp only
    rcases le_total 0 (Pf r t) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [z, hpos, int_P_bal hr hc hbal]
  ring

/-! ## Triangle bounds -/

/-- `∫_u^v max(A − k(t − u), 0) ≤ A²/(2k)` -/
lemma int_tri_le {A k u v : ℝ} (hA : 0 ≤ A) (hk : 0 < k) (huv : u ≤ v) :
    ∫ t in u..v, max (A - k * (t - u)) 0 ≤ A ^ 2 / (2 * k) := by
  have hcont : Continuous (fun t : ℝ => max (A - k * (t - u)) 0) := by fun_prop
  set w := u + A / k with hw
  have huw : u ≤ w := by have : 0 ≤ A / k := div_nonneg hA hk.le
                         linarith
  rcases le_total v w with hvw | hwv
  · -- the integrand is A − k(t − u) on [u, v]
    have l : ∫ t in u..v, max (A - k * (t - u)) 0 = ∫ t in u..v, (A - k * (t - u)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le huv] at ht
      simp only
      apply max_eq_left
      have : k * (t - u) ≤ k * (A / k) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hk.le
      rw [mul_div_cancel₀ _ hk.ne'] at this
      linarith
    have hval : ∫ t in u..v, (A - k * (t - u)) = A * (v - u) - k * (v - u) ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous (fun t : ℝ => k * (t - u))).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun x => x), integral_id, smul_eq_mul]
      ring
    rw [l, hval]
    have h0 : 0 ≤ (A - k * (v - u)) ^ 2 / (2 * k) := by positivity
    have e : A ^ 2 / (2 * k) - (A * (v - u) - k * (v - u) ^ 2 / 2)
        = (A - k * (v - u)) ^ 2 / (2 * k) := by field_simp; ring
    linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable u w)
      (hcont.intervalIntegrable w v)]
    have z : ∫ t in w..v, max (A - k * (t - u)) 0 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
      · simp
      intro t ht
      rw [uIcc_of_le hwv] at ht
      simp only
      apply max_eq_right
      have : k * (A / k) ≤ k * (t - u) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hk.le
      rw [mul_div_cancel₀ _ hk.ne'] at this
      linarith
    have l : ∫ t in u..w, max (A - k * (t - u)) 0 = ∫ t in u..w, (A - k * (t - u)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le huw] at ht
      simp only
      apply max_eq_left
      have : k * (t - u) ≤ k * (A / k) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hk.le
      rw [mul_div_cancel₀ _ hk.ne'] at this
      linarith
    rw [z, add_zero, l, intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous (fun t : ℝ => k * (t - u))).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x => x), integral_id, smul_eq_mul, hw]
    apply le_of_eq
    field_simp
    ring

/-- the mirrored triangle bound `∫_u^v max(A − k(v − t), 0) ≤ A²/(2k)` -/
lemma int_tri_le' {A k u v : ℝ} (hA : 0 ≤ A) (hk : 0 < k) (huv : u ≤ v) :
    ∫ t in u..v, max (A - k * (v - t)) 0 ≤ A ^ 2 / (2 * k) := by
  have e := intervalIntegral.integral_comp_sub_left (fun x => max (A - k * (x - u)) 0) (u + v)
    (a := u) (b := v)
  simp only [show u + v - u = v by ring, show u + v - v = u by ring] at e
  have e2 : (fun t => max (A - k * (u + v - t - u)) 0) = fun t => max (A - k * (v - t)) 0 := by
    funext t; ring_nf
  rw [e2] at e
  rw [e]
  exact int_tri_le hA hk huv

/-- **far red** (§6.2 (d)): with `g = (1 − 1/a) ∫_{2c}^Y q` and `Q(2c) = c`,
  `∫_{2c}^Y P₊ + ∫_{2c}^Y (K − P)₊ ≤ 4g²/(1 − 2/a)` -/
theorem far_red_bound (hμ : Col μ) (hq : Col q) (ha : 4 ≤ a) {c Y : ℝ} (h2cY : 2 * c ≤ Y)
    (hbal : Q (rd a μ q) (2 * c) = c) :
    (∫ t in (2 * c)..Y, max (Pf (rd a μ q) t) 0)
      + (∫ t in (2 * c)..Y, max (Pf (rd a μ q) Y - Pf (rd a μ q) t) 0)
      ≤ 4 * ((1 - 1 / a) * ∫ s in (2 * c)..Y, q s) ^ 2 / (1 - 2 / a) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  set g := (1 - 1 / a) * ∫ s in (2 * c)..Y, q s with hg
  have hk : 0 < 1 - 2 / a := by
    have : 2 / a ≤ 1 / 2 := by rw [div_le_iff₀ ha0]; linarith
    linarith
  have hc1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hg0 : 0 ≤ g := mul_nonneg hc1 (intervalIntegral.integral_nonneg h2cY (fun s _ => hq.nonneg s))
  -- the red mass of r on [u, v] ⊂ [2c, Y]
  have hred : ∀ u v, 2 * c ≤ u → u ≤ v → v ≤ Y → ∫ s in u..v, r s ≤ (v - u) / a + g := by
    intro u v hu huv hv
    have e : ∫ s in u..v, r s = (1 / a) * (∫ s in u..v, μ s) + (1 - 1 / a) * ∫ s in u..v, q s := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((ii_col hμ u v).const_mul _) ((ii_col hq u v).const_mul _)]
      apply intervalIntegral.integral_congr; intro s _; simp only [hrdef, rd]; ring
    have hμle : ∫ s in u..v, μ s ≤ v - u := by
      have := intervalIntegral.integral_mono_on huv (ii_col hμ u v) intervalIntegrable_const
        (fun s _ => hμ.le_one s)
      simpa using this
    have hqle : ∫ s in u..v, q s ≤ ∫ s in (2 * c)..Y, q s := int_sub_le hq hu huv hv
    rw [e]
    have : (1 / a) * (∫ s in u..v, μ s) ≤ (1 / a) * (v - u) :=
      mul_le_mul_of_nonneg_left hμle (by positivity)
    have : (1 - 1 / a) * (∫ s in u..v, q s) ≤ (1 - 1 / a) * ∫ s in (2 * c)..Y, q s :=
      mul_le_mul_of_nonneg_left hqle hc1
    rw [hg]
    have e2 : (v - u) / a = (1 / a) * (v - u) := by ring
    linarith
  have hb1 : ∫ t in (2 * c)..Y, max (Pf r t) 0 ≤ (2 * g) ^ 2 / (2 * (1 - 2 / a)) := by
    refine le_trans (intervalIntegral.integral_mono_on h2cY
      (((continuous_Pf hr).max continuous_const).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => max (2 * g - (1 - 2 / a) * (t - 2 * c)) 0)).intervalIntegrable _ _)
      (fun t ht => ?_)) (int_tri_le (by positivity) hk h2cY)
    apply max_le_max_right
    have h := hred (2 * c) t le_rfl ht.1 ht.2
    have hQ : Q r t = c + ∫ s in (2 * c)..t, r s := by
      have h' := Q_sub hr (2 * c) t; rw [hbal] at h'; linarith
    unfold Pf; rw [hQ]
    have : 2 * ((t - 2 * c) / a) = (2 / a) * (t - 2 * c) := by ring
    nlinarith
  have hb2 : ∫ t in (2 * c)..Y, max (Pf r Y - Pf r t) 0 ≤ (2 * g) ^ 2 / (2 * (1 - 2 / a)) := by
    refine le_trans (intervalIntegral.integral_mono_on h2cY
      (((continuous_const.sub (continuous_Pf hr)).max continuous_const).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => max (2 * g - (1 - 2 / a) * (Y - t)) 0)).intervalIntegrable _ _)
      (fun t ht => ?_)) (int_tri_le' (by positivity) hk h2cY)
    apply max_le_max_right
    have h := hred t Y ht.1 ht.2 le_rfl
    have hQ : Q r Y - Q r t = ∫ s in t..Y, r s := Q_sub hr t Y
    unfold Pf
    have : 2 * ((Y - t) / a) = (2 / a) * (Y - t) := by ring
    nlinarith
  have e : (2 * g) ^ 2 / (2 * (1 - 2 / a)) + (2 * g) ^ 2 / (2 * (1 - 2 / a))
      = 4 * g ^ 2 / (1 - 2 / a) := by field_simp; ring
  linarith

end Asym
