/-
  Asym.Bal5 — Theorem G, part 5 (SECOND_ORDER.md §6.2 (a), (f)): assembly of Proposition G′.

  For a balanced point `c` with small blue mass below `c` and small red non-multiple mass
  beyond `2c`, every error term is paid by the linear cost of the defect that causes it, and
    J ≥ c²/(a(2a+1)) + W₁ + Ext + (c/3)·B(c/2) + c·g
  (core); with the half-red deficit this gives Proposition G′.
-/
import Asym.Bal4

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-! ## Splitting the densities -/

lemma int_rd_split (hμ : Col μ) (hq : Col q) (u v : ℝ) :
    ∫ s in u..v, rd a μ q s = (1 / a) * (∫ s in u..v, μ s) + (1 - 1 / a) * ∫ s in u..v, q s := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((ii_col hμ _ _).const_mul _) ((ii_col hq _ _).const_mul _)]
  apply intervalIntegral.integral_congr; intro s _; simp only [rd]; ring

/-- blue mass of `r` on `[0, x]` -/
lemma blue_split (hμ : Col μ) (hq : Col q) (x : ℝ) :
    x - Q (rd a μ q) x
      = (1 / a) * (∫ s in (0:ℝ)..x, (1 - μ s)) + (1 - 1 / a) * ∫ s in (0:ℝ)..x, (1 - q s) := by
  unfold Q
  rw [int_rd_split hμ hq,
    intervalIntegral.integral_sub intervalIntegrable_const (ii_col hμ _ _),
    intervalIntegral.integral_sub intervalIntegrable_const (ii_col hq _ _),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma Lin_split (hμ : Col μ) (hq : Col q) (c : ℝ) :
    Lin (rd a μ q) c
      = 2 / a * (∫ s in (0:ℝ)..c, (1 - μ s) * (c - s))
        + 2 * (1 - 1 / a) * (∫ s in (0:ℝ)..c, (1 - q s) * (c - s))
        + 2 / a * (∫ s in c..(2 * c), μ s * (s - c))
        + 2 * (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c) := by
  have hν : ∀ f : ℝ → ℝ, Col f → ∀ u v, IntervalIntegrable (fun s => (1 - f s) * (c - s)) volume u v :=
    fun f hf u v => (intervalIntegrable_const.sub (ii_col hf u v)).mul_continuousOn
      (by fun_prop : Continuous fun s : ℝ => c - s).continuousOn
  have hπ : ∀ f : ℝ → ℝ, Col f → ∀ u v, IntervalIntegrable (fun s => f s * (s - c)) volume u v :=
    fun f hf u v => (ii_col hf u v).mul_continuousOn (by fun_prop : Continuous fun s : ℝ => s - c).continuousOn
  have e1 : ∫ s in (0:ℝ)..c, (1 - rd a μ q s) * (c - s)
      = (1 / a) * (∫ s in (0:ℝ)..c, (1 - μ s) * (c - s))
        + (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hν μ hμ _ _).const_mul _) ((hν q hq _ _).const_mul _)]
    apply intervalIntegral.integral_congr; intro s _; simp only [rd]; ring
  have e2 : ∫ s in c..(2 * c), rd a μ q s * (s - c)
      = (1 / a) * (∫ s in c..(2 * c), μ s * (s - c))
        + (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hπ μ hμ _ _).const_mul _) ((hπ q hq _ _).const_mul _)]
    apply intervalIntegral.integral_congr; intro s _; simp only [rd]; ring
  unfold Lin; rw [e1, e2]; ring

/-! ## Two weighted-mass bounds -/

/-- `∫₀^c (1 − q)(c − s) ≥ (c/2) ∫₀^{c/2} (1 − q)` -/
lemma weight_lo (hq : Col q) {c : ℝ} (hc : 0 ≤ c) :
    (c / 2) * ∫ s in (0:ℝ)..(c / 2), (1 - q s) ≤ ∫ s in (0:ℝ)..c, (1 - q s) * (c - s) := by
  have hi : ∀ u v, IntervalIntegrable (fun s => (1 - q s) * (c - s)) volume u v := fun u v =>
    (intervalIntegrable_const.sub (ii_col hq u v)).mul_continuousOn
      (by fun_prop : Continuous fun s : ℝ => c - s).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (c / 2)) (hi (c / 2) c)]
  have h2 : 0 ≤ ∫ s in (c / 2)..c, (1 - q s) * (c - s) :=
    intervalIntegral.integral_nonneg (by linarith) (fun s hs =>
      mul_nonneg (by linarith [hq.le_one s]) (by linarith [hs.2]))
  have h1 : (c / 2) * ∫ s in (0:ℝ)..(c / 2), (1 - q s) ≤ ∫ s in (0:ℝ)..(c / 2), (1 - q s) * (c - s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((intervalIntegrable_const.sub (ii_col hq _ _)).const_mul _) (hi _ _)
    intro s hs
    have := hq.le_one s
    nlinarith [hs.2]
  linarith

/-- `∫_c^{2c} f(s)(s − c) ≥ (c − T) ∫_{2c−T}^{2c} f` for a density `f`, `0 ≤ T ≤ c` -/
lemma weight_hi {f : ℝ → ℝ} (hf : Col f) {c T : ℝ} (hT0 : 0 ≤ T) (hTc : T ≤ c) :
    (c - T) * ∫ s in (2 * c - T)..(2 * c), f s ≤ ∫ s in c..(2 * c), f s * (s - c) := by
  have hi : ∀ u v, IntervalIntegrable (fun s => f s * (s - c)) volume u v := fun u v =>
    (ii_col hf u v).mul_continuousOn (by fun_prop : Continuous fun s : ℝ => s - c).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi c (2 * c - T)) (hi (2 * c - T) (2 * c))]
  have h1 : 0 ≤ ∫ s in c..(2 * c - T), f s * (s - c) :=
    intervalIntegral.integral_nonneg (by linarith) (fun s hs =>
      mul_nonneg (hf.nonneg s) (by linarith [hs.1]))
  have h2 : (c - T) * ∫ s in (2 * c - T)..(2 * c), f s ≤ ∫ s in (2 * c - T)..(2 * c), f s * (s - c) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) ((ii_col hf _ _).const_mul _) (hi _ _)
    intro s hs
    have := hf.nonneg s
    nlinarith [hs.1]
  linarith

/-! ## Arithmetic helpers (kept outside the big context) -/

lemma div_le_div12 {a x : ℝ} (ha : 12 ≤ a) (hx : 0 ≤ x) : x / a ≤ x / 12 :=
  div_le_div_of_nonneg_left hx (by norm_num) ha

lemma coef_le {a c T T₁ : ℝ} (ha : 12 ≤ a) (hc : 0 < c) (hT : 0 ≤ T) (hTT₁ : T ≤ T₁)
    (hT₁ : T₁ ≤ c / 4) : 2 * (c / a) * (1 / a) + 2 * T * (1 / a) ≤ 2 / a * (c - T₁) - T₁ / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  set t := 1 / a with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 12 := by rw [ht, div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have e1 : c / a = c * t := by rw [ht]; ring
  have e2 : 2 / a = 2 * t := by rw [ht]; ring
  have e3 : T₁ / a ^ 2 = T₁ * t ^ 2 := by rw [ht]; field_simp
  rw [e1, e2, e3]
  have hT₁0 : 0 ≤ T₁ := hT.trans hTT₁
  nlinarith [mul_nonneg ht0.le hT₁0, mul_nonneg ht0.le hc.le, mul_nonneg ht0.le hT]

lemma two_c_div_le {a c : ℝ} (ha : 12 ≤ a) (hc : 0 ≤ c) : 2 * (c / a) ≤ c / 6 := by
  have := div_le_div12 ha hc
  linarith

lemma far_coef {a c g G : ℝ} (ha : 12 ≤ a) (hc : 0 ≤ c) (hg0 : 0 ≤ g) (hg : g ≤ c / 8)
    (hgG : g ≤ G) : c * g + 4 * g ^ 2 / (1 - 2 / a) ≤ 2 * c * G + G ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hk2 : 5 / 6 ≤ 1 - 2 / a := by
    have : 2 / a ≤ 1 / 6 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
    linarith
  have h1 : 4 * g ^ 2 / (1 - 2 / a) ≤ 4 * g ^ 2 / (5 / 6) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hk2
  have h2 : 4 * g ^ 2 / (5 / 6) ≤ c * g := by
    have : g ^ 2 ≤ g * (c / 8) := by nlinarith
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have h3 : 2 * c * g ≤ 2 * c * G := mul_le_mul_of_nonneg_left hgG (by positivity)
  nlinarith [sq_nonneg G]

/-! ## The core inequality -/

/-- **core of Proposition G′** -/
theorem bal_core (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c v : ℝ}
    (hc : 2 / 5 ≤ c) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8)
    (hv1 : c / a ≤ v) (hv2 : v ≤ 1) :
    c ^ 2 / (a * (2 * a + 1))
        + (∫ ω in v..1, (1 - μ (a * ω)) * max (-Pf (rd a μ q) ω) 0)
        + (∫ ω in (a / 2)..(2 * (a / 2)), min (RRe (rd a μ q) (a / 2) ω) (BBe (rd a μ q) (a / 2) ω))
        + (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
        + c * ((1 - 1 / a) * ∫ s in (2 * c)..(a / 2), q s)
      ≤ J a μ q ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  set Y := a / 2 with hYdef
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hak : 1 / a ≤ 1 / 12 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  set G := Q r Y - c with hGdef
  set g := (1 - 1 / a) * ∫ s in (2 * c)..Y, q s with hgdef
  set β := c - Q r c with hβdef
  set T := 2 * β with hT
  have hβ0 : 0 ≤ β := by have := Q_le hr hc0.le; linarith
  have hT0 : 0 ≤ T := by linarith
  have hTc4 : T ≤ c / 4 := by linarith
  have h2cY : 2 * c ≤ Y := by
    have := Q_nonneg hr (show (0:ℝ) ≤ Y by rw [hYdef]; positivity)
    rw [hGdef] at hY; linarith
  have hG0 : 0 ≤ G := by have := Q_mono hr h2cY; linarith
  have hgG : g ≤ G := by
    have e := int_rd_split hμ hq (2 * c) Y (a := a)
    have h1 : Q r Y - Q r (2 * c) = ∫ s in (2 * c)..Y, r s := Q_sub hr _ _
    have hμ0 : 0 ≤ ∫ s in (2 * c)..Y, μ s := intervalIntegral.integral_nonneg h2cY (fun s _ => hμ.nonneg s)
    have : 0 ≤ (1 / a) * ∫ s in (2 * c)..Y, μ s := mul_nonneg (by positivity) hμ0
    rw [hGdef, hgdef]; rw [← hrdef] at e; linarith
  have hg0 : 0 ≤ g := mul_nonneg hk1 (intervalIntegral.integral_nonneg h2cY (fun s _ => hq.nonneg s))
  -- (B1), (B2), (B3)
  have hsplit := J_ge_split hμ hq hρ ha1 (u := c / a) (v := v) (by positivity) hv1 hv2
  have hhalf := E_ge_half_ext hr (Y := Y) (by rw [hYdef]; positivity)
  have h2Y : 2 * Y = a := by rw [hYdef]; ring
  rw [h2Y] at hhalf
  have hK : ∀ t ∈ Icc (0:ℝ) (2 * c), Pf r Y ≤ Pf r t := by
    intro t ht
    have := Q_nonneg hr ht.1
    unfold Pf
    have : 2 * Q r Y - Y ≤ -(2 * c) := by rw [hGdef] at hY; linarith
    linarith [ht.2]
  have hid := bal_identity hr hc0.le h2cY hbal hK
  have hfar := far_red_bound hμ hq (by linarith) h2cY hbal
  -- the P₋ errors
  have hTc : T ≤ c := by linarith
  have hE2 := E2_bound hr hT0 hTc (le_of_eq rfl)
  have hE3 := E3_bound hr hT0 hTc hbal (le_of_eq rfl)
  have hPm : ∫ t in (0:ℝ)..(2 * c), max (-Pf r t) 0
      = (∫ t in (0:ℝ)..c, max (-Pf r t) 0) + ∫ t in c..(2 * c), max (-Pf r t) 0 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((continuous_Pf hr).neg.max continuous_const).intervalIntegrable 0 c)
      (((continuous_Pf hr).neg.max continuous_const).intervalIntegrable c (2 * c))).symm
  -- tiny sums
  have hW0 := W0_bound hμ hr ha1 hc0.le
  -- the linear cost
  have hLin := Lin_split hμ hq c (a := a)
  rw [← hrdef] at hLin
  -- Φ₀ and its excess
  set N : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, (1 - μ s) with hN
  set Bq : ℝ → ℝ := fun x => (1 - 1 / a) * ∫ s in (0:ℝ)..x, (1 - q s) with hBq
  set T₁ := max T (c / a) with hT₁
  have hT₁0 : 0 ≤ T₁ := le_trans hT0 (le_max_left _ _)
  have hT₁c : T₁ ≤ c / 4 := max_le hTc4 (by have := div_le_div12 ha hc0.le; linarith)
  have hts : T₁ ≤ 2 * a * c / (2 * a + 1) := by
    refine hT₁c.trans ?_
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hc0, ha]
  have hexc := phi0_excess hμ ha0 hc0.le hT₁0 hts
  have hΦ : (1 / a) * (∫ x in (0:ℝ)..c, μ x * (x / a)) + 2 / a * (∫ s in (0:ℝ)..c, (1 - μ s) * (c - s))
      = ∫ x in (0:ℝ)..c, (μ x * x / a ^ 2 + 2 / a * (1 - μ x) * (c - x)) := by
    have i1 : IntervalIntegrable (fun x => μ x * x / a ^ 2) volume 0 c :=
      ((ii_col hμ 0 c).mul_continuousOn (by fun_prop : Continuous fun x : ℝ => x / a ^ 2).continuousOn
        |>.congr (by intro x _; simp only; ring))
    have i2 : IntervalIntegrable (fun x => 2 / a * (1 - μ x) * (c - x)) volume 0 c :=
      (((intervalIntegrable_const.sub (ii_col hμ 0 c)).const_mul (2 / a)).mul_continuousOn
        (by fun_prop : Continuous fun x : ℝ => c - x).continuousOn)
    rw [intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1
    · apply intervalIntegral.integral_congr; intro x _; simp only; field_simp
    · apply intervalIntegral.integral_congr; intro x _; simp only; ring
  -- blue masses
  have hbcA : c / a - Q r (c / a) = (1 / a) * N (c / a) + Bq (c / a) := blue_split hμ hq _
  have hbT : T - Q r T = (1 / a) * N T + Bq T := blue_split hμ hq _
  have hNmono : ∀ x y, 0 ≤ x → x ≤ y → N x ≤ N y := by
    intro x y hx hxy
    simp only [hN]
    exact int_sub_le (μ := fun s => 1 - μ s) hμ.compl (le_refl 0) hx hxy
  have hBmono : ∀ x y, 0 ≤ x → x ≤ y → Bq x ≤ Bq y := by
    intro x y hx hxy
    simp only [hBq]
    exact mul_le_mul_of_nonneg_left (int_sub_le (μ := fun s => 1 - q s) hq.compl (le_refl 0) hx hxy) hk1
  have hN0 : ∀ x, 0 ≤ x → 0 ≤ N x := fun x hx =>
    intervalIntegral.integral_nonneg hx (fun s _ => by linarith [hμ.le_one s])
  have hB0 : ∀ x, 0 ≤ x → 0 ≤ Bq x := fun x hx =>
    mul_nonneg hk1 (intervalIntegral.integral_nonneg hx (fun s _ => by linarith [hq.le_one s]))
  -- (i) blue multiples near 0: paid by the excess of Φ₀
  have habs1 : 2 * (c / a) * ((1 / a) * N (c / a)) + 2 * T * ((1 / a) * N T)
      ≤ (2 / a * (c - T₁) - T₁ / a ^ 2) * N T₁ := by
    have n1 := hNmono (c / a) T₁ (by positivity) (le_max_right _ _)
    have n2 := hNmono T T₁ hT0 (le_max_left _ _)
    have n0 := hN0 (c / a) (by positivity)
    have n0' := hN0 T hT0
    have hcoef := coef_le ha hc0 hT0 (le_max_left T (c / a)) hT₁c
    have hNT : 0 ≤ N T₁ := hN0 T₁ hT₁0
    have m1 : 2 * (c / a) * (1 / a) * N (c / a) ≤ 2 * (c / a) * (1 / a) * N T₁ :=
      mul_le_mul_of_nonneg_left n1 (by positivity)
    have m2 : 2 * T * (1 / a) * N T ≤ 2 * T * (1 / a) * N T₁ :=
      mul_le_mul_of_nonneg_left n2 (by positivity)
    have m3 := mul_le_mul_of_nonneg_right hcoef hNT
    have e1 : 2 * (c / a) * ((1 / a) * N (c / a)) = 2 * (c / a) * (1 / a) * N (c / a) := by ring
    have e2 : 2 * T * ((1 / a) * N T) = 2 * T * (1 / a) * N T := by ring
    have e3 : (2 * (c / a) * (1 / a) + 2 * T * (1 / a)) * N T₁
        = 2 * (c / a) * (1 / a) * N T₁ + 2 * T * (1 / a) * N T₁ := by ring
    linarith
  -- (ii) blue non-multiples near 0: paid by L_β
  have hwlo := weight_lo hq hc0.le
  have habs2 : 2 * (c / a) * Bq (c / a) + 2 * T * Bq T + (c / 3) * Bq (c / 2)
      ≤ 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s) := by
    have b1 := hBmono (c / a) (c / 2) (by positivity) (by have := div_le_div12 ha hc0.le; linarith)
    have b2 := hBmono T (c / 2) hT0 (by linarith)
    have b0 := hB0 (c / a) (by positivity)
    have b0' := hB0 T hT0
    have hBc : 0 ≤ Bq (c / 2) := hB0 _ (by positivity)
    have hL : c * Bq (c / 2) ≤ 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s) := by
      simp only [hBq]
      have := mul_le_mul_of_nonneg_left hwlo hk1
      have e : 2 * (1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s)
          = 2 * ((1 - 1 / a) * ∫ s in (0:ℝ)..c, (1 - q s) * (c - s)) := by ring
      have e2 : c * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))
          = 2 * ((1 - 1 / a) * ((c / 2) * ∫ s in (0:ℝ)..(c / 2), (1 - q s))) := by ring
      rw [e, e2]; linarith
    have hca := two_c_div_le ha hc0.le
    have m1 : 2 * (c / a) * Bq (c / a) ≤ 2 * (c / a) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_left b1 (by positivity)
    have m2 : 2 * (c / a) * Bq (c / 2) ≤ (c / 6) * Bq (c / 2) := mul_le_mul_of_nonneg_right hca hBc
    have m3 : 2 * T * Bq T ≤ 2 * T * Bq (c / 2) := mul_le_mul_of_nonneg_left b2 (by positivity)
    have m4 : 2 * T * Bq (c / 2) ≤ (c / 2) * Bq (c / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hBc
    linarith
  -- (iii) red near 2c: paid by L_μ + L_γ
  have hred2c : c - Q r (2 * c - T)
      = (1 / a) * (∫ s in (2 * c - T)..(2 * c), μ s) + (1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s := by
    have h1 : Q r (2 * c) - Q r (2 * c - T) = ∫ s in (2 * c - T)..(2 * c), r s := Q_sub hr _ _
    rw [hrdef, int_rd_split hμ hq] at h1; rw [← hrdef] at h1
    rw [hbal] at h1; linarith
  have habs3 : 2 * T * (c - Q r (2 * c - T))
      ≤ 2 / a * (∫ s in c..(2 * c), μ s * (s - c)) + 2 * (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c) := by
    rw [hred2c]
    have w1 := weight_hi hμ hT0 hTc
    have w2 := weight_hi hq hT0 hTc
    have m1 : 0 ≤ ∫ s in (2 * c - T)..(2 * c), μ s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hμ.nonneg s)
    have m2 : 0 ≤ ∫ s in (2 * c - T)..(2 * c), q s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hq.nonneg s)
    have hTT : T ≤ c - T := by linarith
    have k1 : 2 * T * ((1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s)
        ≤ 2 / a * ((c - T) * ∫ s in (2 * c - T)..(2 * c), μ s) := by
      have h := mul_le_mul_of_nonneg_right hTT
        (show 0 ≤ 2 * (1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s by positivity)
      have e1 : 2 * T * ((1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s)
          = T * (2 * (1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s) := by ring
      have e2 : 2 / a * ((c - T) * ∫ s in (2 * c - T)..(2 * c), μ s)
          = (c - T) * (2 * (1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s) := by ring
      linarith
    have k2 : 2 * T * ((1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s)
        ≤ 2 * (1 - 1 / a) * ((c - T) * ∫ s in (2 * c - T)..(2 * c), q s) := by
      have h := mul_le_mul_of_nonneg_right hTT
        (show 0 ≤ 2 * (1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s by positivity)
      have e1 : 2 * T * ((1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s)
          = T * (2 * (1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s) := by ring
      have e2 : 2 * (1 - 1 / a) * ((c - T) * ∫ s in (2 * c - T)..(2 * c), q s)
          = (c - T) * (2 * (1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s) := by ring
      linarith
    have k3 : 2 / a * ((c - T) * ∫ s in (2 * c - T)..(2 * c), μ s) ≤ 2 / a * ∫ s in c..(2 * c), μ s * (s - c) :=
      mul_le_mul_of_nonneg_left w1 (by positivity)
    have k4 : 2 * (1 - 1 / a) * ((c - T) * ∫ s in (2 * c - T)..(2 * c), q s)
        ≤ 2 * (1 - 1 / a) * ∫ s in c..(2 * c), q s * (s - c) :=
      mul_le_mul_of_nonneg_left w2 (by positivity)
    have e : 2 * T * ((1 / a) * (∫ s in (2 * c - T)..(2 * c), μ s)
        + (1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s)
        = 2 * T * ((1 / a) * ∫ s in (2 * c - T)..(2 * c), μ s)
          + 2 * T * ((1 - 1 / a) * ∫ s in (2 * c - T)..(2 * c), q s) := by ring
    linarith
  -- (iv) far red: 2cG + G² − 4g²/(1 − 2/a) ≥ c g
  have habs4 := far_coef ha hc0.le hg0 hg hgG
  -- assemble
  have hE1 : 2 * (c / a) * (c / a - Q r (c / a))
      = 2 * (c / a) * ((1 / a) * N (c / a)) + 2 * (c / a) * Bq (c / a) := by rw [hbcA]; ring
  have hE2' : 2 * T * (T - Q r T) = 2 * T * ((1 / a) * N T) + 2 * T * Bq T := by rw [hbT]; ring
  have hEa : E (2 * Y) r = E a r := by rw [h2Y]
  have hW0' := hW0
  rw [hE1] at hW0'
  have hE2'' := hE2; rw [hE2'] at hE2''
  have hΦx := hexc; rw [← hΦ] at hΦx
  rw [← hGdef] at hid
  rw [← hgdef] at hfar
  rw [← hrdef] at hsplit hfar
  rw [h2Y]
  simp only [hN, hBq] at habs1 habs2 hW0' hE2''
  linarith only [hhalf, hsplit, hEa, hid, hfar, hE2'', hE3, hPm, hW0', hLin, hΦx, habs1, habs2,
    habs3, habs4]

/-! ## Proposition G′ -/

/-- **Proposition G′, `c ≥ 1/2`**: `J ≥ c²/(a(2a+1))` -/
theorem prop_G_ge (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c : ℝ}
    (hc : 1 / 2 ≤ c) (hca : c ≤ a) (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8) :
    c ^ 2 / (a * (2 * a + 1)) ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
  have hcore := bal_core hμ hq hρ ha (c := c) (v := 1) (by linarith) hbal hY hβ hg
    (by rw [div_le_one ha0]; exact hca) le_rfl
  have hY0 : 0 ≤ a / 2 := by positivity
  have hext : 0 ≤ ∫ ω in (a / 2)..(2 * (a / 2)),
      min (RRe (rd a μ q) (a / 2) ω) (BBe (rd a μ q) (a / 2) ω) :=
    intervalIntegral.integral_nonneg (by linarith) (fun ω hω =>
      le_min (RRe_nonneg hr hY0 hω.1 hω.2) (RRe_nonneg hr.compl hY0 hω.1 hω.2))
  have hb1 : 0 ≤ (c / 3) * ((1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s)) :=
    mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg (by linarith) (fun s _ => by linarith [hq.le_one s])))
  have hb2 : 0 ≤ c * ((1 - 1 / a) * ∫ s in (2 * c)..(a / 2), q s) := by
    have h2c : 2 * c ≤ a / 2 := by
      have := Q_nonneg hr hY0; linarith
    exact mul_nonneg (by linarith) (mul_nonneg (one_sub_inv_nonneg ha1)
      (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s)))
  simp only [intervalIntegral.integral_same, add_zero] at hcore
  linarith

/-- **Proposition G′, `c < 1/2`**: `J ≥ c²/(a(2a+1)) + (1 − 2/a)(2δ − δ/a)²/2`, `δ = 1/2 − c` -/
theorem prop_G_lt (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 12 ≤ a) {c : ℝ}
    (hc : 2 / 5 ≤ c) (hc2 : c < 1 / 2) (hδ : 1 / 2 - c ≤ c / 12)
    (hbal : Q (rd a μ q) (2 * c) = c)
    (hY : 4 * c + 2 * (Q (rd a μ q) (a / 2) - c) ≤ a / 2)
    (hβ : c - Q (rd a μ q) c ≤ c / 8)
    (hg : (1 - 1 / a) * (∫ s in (2 * c)..(a / 2), q s) ≤ c / 8)
    (hext : ∀ ω ∈ Icc (2 * a * c) a, RRe (rd a μ q) (a / 2) ω ≤ BBe (rd a μ q) (a / 2) ω) :
    c ^ 2 / (a * (2 * a + 1)) + (1 - 2 / a) * (2 * (1 / 2 - c) - (1 / 2 - c) / a) ^ 2 / 2
      ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hc0 : 0 < c := by linarith
  have hk1 : 0 ≤ 1 - 1 / a := one_sub_inv_nonneg ha1
  have hcore := bal_core hμ hq hρ ha (c := c) (v := 2 * c) hc hbal hY hβ hg
    (by have := div_le_div12 ha hc0.le; linarith) (by linarith)
  have hH := H_bound hμ hq (by linarith) (by linarith) hc2 hbal hext
  set δ := 1 / 2 - c with hδdef
  set g := (1 - 1 / a) * ∫ s in (2 * c)..(a / 2), q s with hgdef
  set Bd := (1 - 1 / a) * ∫ s in (0:ℝ)..δ, (1 - q s) with hBd
  set Bc := (1 - 1 / a) * ∫ s in (0:ℝ)..(c / 2), (1 - q s) with hBc
  have hδ0 : 0 < δ := by linarith
  have hg0 : 0 ≤ g := by
    have hr : Col (rd a μ q) := Col.rd ha1 hμ hq
    have h2c : 2 * c ≤ a / 2 := by
      have := Q_nonneg hr (show (0:ℝ) ≤ a / 2 by positivity); linarith
    exact mul_nonneg hk1 (intervalIntegral.integral_nonneg h2c (fun s _ => hq.nonneg s))
  have hBd0 : 0 ≤ Bd := mul_nonneg hk1 (intervalIntegral.integral_nonneg hδ0.le
    (fun s _ => by linarith [hq.le_one s]))
  have hBdc : Bd ≤ Bc := mul_le_mul_of_nonneg_left
    (int_sub_le (μ := fun s => 1 - q s) hq.compl le_rfl hδ0.le (by linarith)) hk1
  have hw : 0 ≤ 2 * δ - δ / a := by
    have : δ / a ≤ δ := by rw [div_le_iff₀ ha0]; nlinarith
    linarith
  have hw2 : 2 * δ - δ / a ≤ 2 * δ := by have : 0 ≤ δ / a := by positivity
                                         linarith
  have k1 : 2 * g * (2 * δ - δ / a) ≤ c * g := by
    have : 2 * (2 * δ - δ / a) ≤ c := by linarith
    nlinarith
  have k2 : 2 * Bd * (2 * δ - δ / a) ≤ (c / 3) * Bc := by
    have h1 : 2 * Bd * (2 * δ - δ / a) ≤ 2 * Bc * (2 * δ) := by
      have := mul_le_mul hBdc hw2 hw (by linarith)
      nlinarith
    have h2 : 2 * Bc * (2 * δ) ≤ (c / 3) * Bc := by
      have hBc0 : 0 ≤ Bc := le_trans hBd0 hBdc
      nlinarith
    linarith
  have e : 2 * (g + Bd) * (2 * δ - δ / a) = 2 * g * (2 * δ - δ / a) + 2 * Bd * (2 * δ - δ / a) := by
    ring
  linarith

end Asym
