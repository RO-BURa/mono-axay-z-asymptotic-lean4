/-
  Asym.Gap.Case4a — case 4a of proof_a5_127_v2.md (§8): the last zero `y` lies below `ε²`
  and `ρ = P(ε²) ≥ ε²/3`. Two lower bounds: the top mass of `P3`, and the pairing of §6 with
  the bound `U(s) ≥ (1/a)(ar − N − 2s)` in place of `U(s) ≥ y − 2s`.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Case4b

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym

namespace Rel

variable {a : ℝ}

/-- bathtub, any mass: `0 ≤ f ≤ 2` gives `∫(x − u) f ≥ (∫f)²/4` -/
lemma bathtub2 {f : ℝ → ℝ} (hf : ∀ u v, IntervalIntegrable f volume u v) (hf0 : ∀ x, 0 ≤ f x)
    (hf2 : ∀ x, f x ≤ 2) {u v : ℝ} (huv : u ≤ v) :
    (∫ x in u..v, f x) ^ 2 / 4 ≤ ∫ x in u..v, (x - u) * f x := by
  set m := ∫ x in u..v, f x with hm
  rw [← int_tail hf u v]
  have hm0 : 0 ≤ m := integral_nonneg huv (fun x _ => hf0 x)
  have hm2 : m ≤ 2 * (v - u) := by
    have := integral_mono_on huv (hf u v) (intervalIntegrable_const (c := (2:ℝ))) (fun x _ => hf2 x)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hc2 : Continuous (fun s => ∫ t in s..v, f t) := by
    refine (intervalIntegral.continuous_primitive hf v).neg.congr (fun s => ?_)
    exact (integral_symm v s).symm
  set c := u + m / 2 with hc
  have huc : u ≤ c := by linarith
  have hcv : c ≤ v := by linarith
  have hi := hc2.intervalIntegrable (μ := volume)
  rw [← integral_add_adjacent_intervals (hi u c) (hi c v)]
  have p2 : 0 ≤ ∫ s in c..v, (∫ t in s..v, f t) :=
    integral_nonneg hcv (fun s hs => integral_nonneg hs.2 (fun t _ => hf0 t))
  have p1 : ∫ s in u..c, (m + 2 * u + (-2) * s) ≤ ∫ s in u..c, (∫ t in s..v, f t) := by
    refine integral_mono_on huc ((by fun_prop : Continuous fun s : ℝ => m + 2 * u + (-2) * s).intervalIntegrable u c)
      (hi u c) (fun s hs => ?_)
    have e := integral_add_adjacent_intervals (hf u s) (hf s v)
    have := integral_mono_on hs.1 (hf u s) (intervalIntegrable_const (c := (2:ℝ))) (fun x _ => hf2 x)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  rw [int_lin] at p1
  have : (m + 2 * u) * (c - u) + (-2) * ((c ^ 2 - u ^ 2) / 2) = m ^ 2 / 4 := by rw [hc]; ring
  linarith

variable (g : Rel)

lemma Pen1_ge_gen (ha : 1 ≤ a) {Y κ u0 : ℝ} (hu0 : u0 ≤ 1 / a / 2)
    (hU : ∀ s, 0 ≤ s → s ≤ u0 → Y - κ * s ≤ U a g s) {u : ℝ} (hu0' : 0 ≤ u) (hu : u ≤ u0) :
    ∫ s in (0:ℝ)..u, 2 * (Y - κ * s) * (1 - G a g s * σ a g s) ≤ Pen1 a g := by
  have hf : ∀ u v, IntervalIntegrable (fun s => 2 * U a g s * (1 - G a g s * σ a g s)) volume u v :=
    fun u v => (ii_w g ha u v).continuousOn_mul
      ((continuous_const.mul (continuous_U g ha)).continuousOn)
  unfold Pen1
  rw [← integral_add_adjacent_intervals (hf 0 u) (hf u (1 / a / 2))]
  have h2 : 0 ≤ ∫ s in u..(1 / a / 2), 2 * U a g s * (1 - G a g s * σ a g s) :=
    integral_nonneg (by linarith) (fun s hs =>
      mul_nonneg (mul_nonneg two_pos.le (U_nonneg g ha hs.2)) (w_nonneg g ha s))
  have h1 : ∫ s in (0:ℝ)..u, 2 * (Y - κ * s) * (1 - G a g s * σ a g s)
      ≤ ∫ s in (0:ℝ)..u, 2 * U a g s * (1 - G a g s * σ a g s) :=
    integral_mono_on hu0'
      ((ii_w g ha _ _).continuousOn_mul
        (show Continuous (fun s : ℝ => 2 * (Y - κ * s)) by fun_prop).continuousOn) (hf _ _)
      (fun s hs => mul_le_mul_of_nonneg_right
        (by linarith [hU s hs.1 (hs.2.trans hu)]) (w_nonneg g ha s))
  linarith

/-- the pairing of §6 from any linear lower bound `U(s) ≥ Y − κ s` near `0` -/
theorem pairing_gen (ha : 1 ≤ a) (H : PenLower a) {Y κ u0 : ℝ} (hκ : 1 ≤ a * κ)
    (hu0 : u0 ≤ 1 / a / 2) (hU : ∀ s, 0 ≤ s → s ≤ u0 → Y - κ * s ≤ U a g s)
    {T : ℝ} (hT0 : 0 ≤ T) (haT : a * T ≤ u0) :
    2 * T ^ 2 + (2 * Y - T * (2 * a * κ + 2)) * mu a g (a * T) - 2 * (mu a g (a * T)) ^ 2
      ≤ F a g := by
  have ha0 : 0 < a := by linarith
  have hκ0 : 0 ≤ κ := by
    by_contra h; push_neg at h; nlinarith
  set M := mu a g (a * T) with hM
  have hu0' : 0 ≤ a * T := by positivity
  have hM0 : 0 ≤ M := mu_nonneg g ha hu0'
  have hTu : T ≤ a * T := by nlinarith
  have hPen := Pen1_ge_gen g ha hu0 hU hu0' haT
  have hPL := H g
  have hP3nn : 0 ≤ P3 a g := by
    unfold P3
    exact mul_nonneg two_pos.le (integral_nonneg (by positivity)
      (fun t _ => mul_nonneg (abs_nonneg _) (v_nonneg g _ _)))
  have hiy : IntervalIntegrable (fun s => 2 * (Y - κ * s) * (1 - G a g s * σ a g s)) volume 0 (a * T) :=
    (ii_w g ha _ _).continuousOn_mul
      (show Continuous (fun s : ℝ => 2 * (Y - κ * s)) by fun_prop).continuousOn
  rcases le_or_gt T M with hTM | hMT
  · have hb : (2 * Y - 2 * κ * (a * T)) * M
        ≤ ∫ s in (0:ℝ)..(a * T), 2 * (Y - κ * s) * (1 - G a g s * σ a g s) := by
      rw [hM, mu, ← intervalIntegral.integral_const_mul]
      exact integral_mono_on hu0' ((ii_w g ha _ _).const_mul _) hiy
        (fun s hs => mul_le_mul_of_nonneg_right
          (by nlinarith [hs.2, mul_le_mul_of_nonneg_left hs.2 hκ0]) (w_nonneg g ha s))
    have : (2 * Y - T * (2 * a * κ + 2)) * M ≤ (2 * Y - 2 * κ * (a * T)) * M := by
      have : T * (2 * a * κ + 2) ≥ 2 * κ * (a * T) := by nlinarith
      nlinarith
    nlinarith [mul_le_mul hTM hTM hT0 hM0]
  · have hT1 : a * T ≤ 1 / a := by
      have : 0 < 1 / a := one_div_pos.mpr ha0
      linarith
    have h3 := P3_ge_mid g ha hT0 hT1 hMT
    have hmx : ∀ u v, IntervalIntegrable (fun s => max (T - s) 0 * (1 - G a g s * σ a g s)) volume u v :=
      fun u v => (ii_w g ha _ _).continuousOn_mul
        (show Continuous (fun s : ℝ => max (T - s) 0) by fun_prop).continuousOn
    have hsw : ∀ u v, IntervalIntegrable (fun s => s * (1 - G a g s * σ a g s)) volume u v :=
      fun u v => (ii_w g ha _ _).continuousOn_mul continuous_id.continuousOn
    have hsplit : ∫ s in (0:ℝ)..(a * T), max (T - s) 0 * (1 - G a g s * σ a g s)
        = ∫ s in (0:ℝ)..T, (T - s) * (1 - G a g s * σ a g s) := by
      rw [← integral_add_adjacent_intervals (hmx 0 T) (hmx T (a * T))]
      have e1 : ∫ s in (0:ℝ)..T, max (T - s) 0 * (1 - G a g s * σ a g s)
          = ∫ s in (0:ℝ)..T, (T - s) * (1 - G a g s * σ a g s) := by
        refine integral_congr (fun s hs => ?_)
        rw [uIcc_of_le hT0] at hs
        simp only [max_eq_left (show (0:ℝ) ≤ T - s by linarith [hs.2])]
      have e2 : ∫ s in T..(a * T), max (T - s) 0 * (1 - G a g s * σ a g s) = 0 := by
        rw [integral_congr (g := fun _ => (0:ℝ)) (fun s hs => by
          rw [uIcc_of_le hTu] at hs
          simp only [max_eq_right (show T - s ≤ 0 by linarith [hs.1]), zero_mul])]
        simp
      rw [e1, e2, add_zero]
    have hcomb : ∫ s in (0:ℝ)..(a * T), (2 * Y - T * (2 * a * κ + 2)) * (1 - G a g s * σ a g s)
        ≤ ∫ s in (0:ℝ)..(a * T), (2 * (Y - κ * s) * (1 - G a g s * σ a g s)
            - 4 * (max (T - s) 0 * (1 - G a g s * σ a g s))
            - 2 / a * (s * (1 - G a g s * σ a g s))) := by
      refine integral_mono_on hu0' ((ii_w g ha _ _).const_mul _)
        ((hiy.sub ((hmx _ _).const_mul 4)).sub ((hsw _ _).const_mul _)) (fun s hs => ?_)
      have hw := w_nonneg g ha s
      have hsa : 2 / a * s ≤ 2 * T := by
        rw [div_mul_eq_mul_div, div_le_iff₀ ha0]; nlinarith [hs.2]
      have hks : κ * s ≤ κ * (a * T) := mul_le_mul_of_nonneg_left hs.2 hκ0
      have hk : 2 * Y - T * (2 * a * κ + 2) ≤ 2 * (Y - κ * s) - 4 * max (T - s) 0 - 2 / a * s := by
        rcases le_total s T with hsT | hsT
        · rw [max_eq_left (by linarith)]
          have h1 : 2 / a * s ≤ 2 * s := by
            have : 2 / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
            nlinarith [hs.1]
          have hkey : T - s ≤ a * κ * T - κ * s := by
            rcases le_total κ 1 with hk1 | hk1
            · nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hs.1, mul_nonneg (sub_nonneg.mpr hκ) hT0]
            · have : (κ - 1) * s ≤ (κ - 1) * T := mul_le_mul_of_nonneg_left hsT (by linarith)
              nlinarith [mul_nonneg (mul_nonneg hκ0 (by linarith : (0:ℝ) ≤ a - 1)) hT0]
          nlinarith
        · rw [max_eq_right (by linarith)]; nlinarith [hs.2]
      nlinarith [mul_le_mul_of_nonneg_right hk hw]
    rw [intervalIntegral.integral_const_mul,
      integral_sub (hiy.sub ((hmx _ _).const_mul 4)) ((hsw _ _).const_mul _),
      integral_sub hiy ((hmx _ _).const_mul 4),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsplit] at hcomb
    have hMdef : M = ∫ s in (0:ℝ)..(a * T), (1 - G a g s * σ a g s) := rfl
    rw [← hMdef] at hcomb
    linarith

/-- the continuity argument of case 2 from any linear lower bound `U(s) ≥ Y − κ s` -/
theorem case2_gen (ha : 1 ≤ a) (H : PenLower a) {Y κ u0 : ℝ} (hκ : 1 ≤ a * κ)
    (hu0 : u0 ≤ 1 / a / 2) (hU : ∀ s, 0 ≤ s → s ≤ u0 → Y - κ * s ≤ U a g s) (hY0 : 0 ≤ Y)
    (hYu : a * (2 * Y / (2 * a * κ + 2)) ≤ u0)
    (hbig : Fst a * ((2 * a * κ + 2) ^ 2 + 16) < 8 * Y ^ 2) : Fst a ≤ F a g := by
  have ha0 : 0 < a := by linarith
  have hκ0 : 0 ≤ κ := by
    by_contra h; push_neg at h; nlinarith
  by_contra hlt
  push_neg at hlt
  set K := 2 * a * κ + 2 with hK
  have hK0 : 0 < K := by positivity
  set T1 := 2 * Y / K with hT1
  have hT10 : 0 ≤ T1 := by positivity
  have hT1K : T1 * K = 2 * Y := by rw [hT1]; field_simp
  have hmuc := continuous_mu g ha
  have hψc : ContinuousOn (fun T => mu a g (a * T) - (2 * Y - T * K) / 4) (Icc 0 T1) :=
    ((hmuc.comp (continuous_const.mul continuous_id)).sub (by fun_prop)).continuousOn
  have hψ0 : (fun T => mu a g (a * T) - (2 * Y - T * K) / 4) 0 ≤ 0 := by
    simp only [mul_zero, zero_mul, sub_zero]
    have : mu a g 0 = 0 := by simp [mu]
    rw [this]; linarith
  have hψ1 : 0 ≤ (fun T => mu a g (a * T) - (2 * Y - T * K) / 4) T1 := by
    simp only [hT1K, sub_self, zero_div, sub_zero]
    exact mu_nonneg g ha (by positivity)
  obtain ⟨T', hT', hψT'⟩ := intermediate_value_Icc hT10 hψc ⟨hψ0, hψ1⟩
  have haT : a * T' ≤ u0 := (mul_le_mul_of_nonneg_left hT'.2 ha0.le).trans hYu
  have hp := pairing_gen g ha H hκ hu0 hU hT'.1 haT
  have hM : mu a g (a * T') = (2 * Y - T' * K) / 4 := by simp only at hψT'; linarith
  rw [hM] at hp
  have key : 64 * Y ^ 2 ≤ (K ^ 2 + 16) * ((2 * Y - T' * K) ^ 2 + 16 * T' ^ 2) := by
    nlinarith [sq_nonneg (2 * Y * K - T' * (K ^ 2 + 16))]
  have hX : 8 * Fst a < (2 * Y - T' * K) ^ 2 + 16 * T' ^ 2 := by
    have : 8 * Fst a * (K ^ 2 + 16) < ((2 * Y - T' * K) ^ 2 + 16 * T' ^ 2) * (K ^ 2 + 16) := by
      nlinarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  nlinarith

/-- case 4a, the linear lower bound for `U` on `[0, ε/4]`: with `N = ∫_{2ε/3}^{ε} g0`,
  `U(s) ≥ ε²/3 − εN − 2εs` -/
lemma U_ge4a (ha : 5 ≤ a) {y : ℝ} (hy : IsLastZero a g y) (hyL : y ≤ (1 / a) ^ 2) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / a / 4) :
    (1 / a) ^ 2 / 3 - (1 / a) * (∫ x in (2 / 3 * (1 / a))..(1 / a), g.g0 x) - 2 * (1 / a) * s
      ≤ U a g s := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hdiv : ∀ x : ℝ, x / a = x * (1 / a) := fun x => by ring
  unfold U
  set e := 1 / a with he
  have he0 : 0 < e := by positivity
  have he5 : e ≤ 1 / 5 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) ha
  set N := ∫ x in (2 / 3 * e)..e, g.g0 x with hN
  have hNlb : -(e - 2 / 3 * e) ≤ N := int_g0_ge g (by linarith)
  -- `D = P(e − s) − P(s)` split at `2e/3`
  have hsplit : P a g (e - s) - P a g s
      = (∫ x in s..(2 / 3 * e), G a g x) + ∫ x in (2 / 3 * e)..(e - s), G a g x := by
    rw [P_sub g ha1, integral_add_adjacent_intervals (ii_G g ha1 _ _) (ii_G g ha1 _ _)]
  have h1 : (∫ x in s..(2 / 3 * e), G a g x) ≤ 2 / 3 * e - s := by
    have := integral_mono_on (by linarith : s ≤ 2 / 3 * e) (ii_G g ha1 _ _)
      (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => (abs_le.mp (G_abs g ha1 x)).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    exact this
  have hl : 0 ≤ 1 - e := by linarith
  have hii : IntervalIntegrable (fun x => g.g0 x * e + (1 - e)) volume (2 / 3 * e) (e - s) :=
    ((ii_g0 g _ _).mul_const e).add intervalIntegrable_const
  have h2 : (∫ x in (2 / 3 * e)..(e - s), G a g x)
      ≤ ∫ x in (2 / 3 * e)..(e - s), (g.g0 x * e + (1 - e)) := by
    refine integral_mono_on (by linarith) (ii_G g ha1 _ _) hii (fun x _ => ?_)
    have hb := (abs_le.mp (g.b1 x)).2
    have : (1 - e) * g.g1 x ≤ 1 - e := by nlinarith
    show g.g0 x / a + (1 - 1 / a) * g.g1 x ≤ g.g0 x * e + (1 - e)
    rw [hdiv, ← he]; linarith
  have h3 : (∫ x in (2 / 3 * e)..(e - s), (g.g0 x * e + (1 - e)))
      = (∫ x in (2 / 3 * e)..(e - s), g.g0 x) * e + (1 - e) * (e - s - 2 / 3 * e) := by
    rw [intervalIntegral.integral_add ((ii_g0 g _ _).mul_const e) intervalIntegrable_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h4 : (∫ x in (2 / 3 * e)..(e - s), g.g0 x) = N - ∫ x in (e - s)..e, g.g0 x := by
    rw [hN, ← integral_add_adjacent_intervals (ii_g0 g (2 / 3 * e) (e - s)) (ii_g0 g (e - s) e)]
    ring
  have h5 : -(e - (e - s)) ≤ ∫ x in (e - s)..e, g.g0 x := int_g0_ge g (by linarith)
  set I := ∫ x in (e - s)..e, g.g0 x with hI
  have h5' : -(e * s) ≤ e * I := by nlinarith
  have hDup : P a g (e - s) - P a g s ≤ e - 2 * s - e ^ 2 / 3 + e * N + 2 * e * s := by
    rw [hsplit]
    have := h2.trans_eq (h3.trans (by rw [h4]))
    nlinarith
  -- `D ≥ −s`
  have hPe : 0 ≤ P a g (e - s) := P_nonneg_after g hy (by nlinarith) (by linarith)
  have hPs : P a g s ≤ s := by
    have := (abs_le.mp ((absP_le g ha1 s).trans (le_of_eq (abs_of_nonneg hs0)))).2; exact this
  have hDlo : -(P a g (e - s) - P a g s) ≤ s := by linarith
  have hNe : -(e ^ 2 / 3) ≤ e * N := by nlinarith
  have hes : 0 ≤ e * s := by positivity
  rcases abs_cases (P a g (e - s) - P a g s) with ⟨hab, _⟩ | ⟨hab, _⟩
  · rw [hab]; nlinarith
  · rw [hab]; nlinarith

/-- case 4a, the top mass of `P3`: if `ρ = P(ε²) ≥ ε²/3` then `P3 ≥ (ε²/3 + εN)²/2` -/
lemma P3_top (ha : 5 ≤ a) (hρ : (1 / a) ^ 2 / 3 ≤ P a g ((1 / a) ^ 2)) :
    ((1 / a) ^ 2 / 3 + (1 / a) * (∫ x in (2 / 3 * (1 / a))..(1 / a), g.g0 x)) ^ 2 / 2
      ≤ P3 a g := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  unfold P3
  set e := 1 / a with he
  have hae : a * e = 1 := by rw [he]; field_simp
  have he0 : 0 < e := by positivity
  set L := e ^ 2 with hL
  set t0 := 2 / 3 * L with ht0
  have hL0 : 0 ≤ L := by positivity
  have ht0L : t0 ≤ L := by linarith
  set f : ℝ → ℝ := fun t => 1 + g.g0 (a * t) with hf
  have hfm : Measurable f := measurable_const.add (g.m0.comp (measurable_const_mul a))
  have hf0 : ∀ t, 0 ≤ f t := fun t => by
    show 0 ≤ 1 + g.g0 (a * t); linarith [(abs_le.mp (g.b0 (a * t))).1]
  have hf2 : ∀ t, f t ≤ 2 := fun t => by
    show 1 + g.g0 (a * t) ≤ 2; linarith [(abs_le.mp (g.b0 (a * t))).2]
  have hfi : ∀ u v, IntervalIntegrable f volume u v := fun u v =>
    ii_of_bound hfm (C := 2) (fun t => abs_le.mpr ⟨by linarith [hf0 t], hf2 t⟩) u v
  -- the mass of `f` on `[t0, L]`
  have hm : (∫ t in t0..L, f t) = L / 3 + e * (∫ x in (2 / 3 * e)..e, g.g0 x) := by
    show (∫ t in t0..L, (1 + g.g0 (a * t))) = _
    rw [intervalIntegral.integral_add (f := fun _ => (1:ℝ)) (g := fun t => g.g0 (a * t))
      intervalIntegrable_const
      (ii_of_bound (g.m0.comp (measurable_const_mul a)) (fun t => g.b0 (a * t)) t0 L),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_comp_mul_left (fun x => g.g0 x) ha0.ne', smul_eq_mul]
    have e1 : a * t0 = 2 / 3 * e := by rw [ht0, hL]; linear_combination (2 / 3 * e) * hae
    have e2 : a * L = e := by rw [hL]; linear_combination e * hae
    rw [e1, e2, inv_eq_one_div, ← he, ht0]; ring
  have hb := bathtub2 hfi hf0 hf2 ht0L
  rw [hm] at hb
  -- the integrand dominates `(t − t0) f` on `[t0, L]`
  have hii := ii_h g ha1
  have hlow : (∫ t in t0..L, (t - t0) * f t)
      ≤ ∫ t in t0..L, |P a g t| * (1 + g.g0 (a * t) * σ a g t) := by
    refine integral_mono_on ht0L
      ((hfi t0 L).continuousOn_mul (continuous_id.sub continuous_const).continuousOn)
      (hii t0 L) (fun t ht => ?_)
    have hlip := P_lip g ha1 t L
    have hPt : t - t0 ≤ P a g t := by
      rw [abs_of_nonneg (by linarith [ht.2] : (0:ℝ) ≤ L - t)] at hlip
      have := (abs_le.mp hlip).2
      linarith
    rcases lt_or_ge 0 (P a g t) with hp | hp
    · have hs : σ a g t = 1 := Real.sign_of_pos hp
      rw [hs, mul_one, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right hPt (hf0 t)
    · have h1 : (t - t0) * f t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf0 t)
      exact h1.trans (mul_nonneg (abs_nonneg _) (v_nonneg g _ _))
  have hpos : 0 ≤ ∫ t in (0:ℝ)..t0, |P a g t| * (1 + g.g0 (a * t) * σ a g t) :=
    integral_nonneg (by positivity) (fun t _ => mul_nonneg (abs_nonneg _) (v_nonneg g _ _))
  rw [← integral_add_adjacent_intervals (hii 0 t0) (hii t0 L)]
  have : L / 3 = (1 / a) ^ 2 / 3 := by rw [hL, he]
  rw [← this]
  nlinarith

/-- **case 4a**: the last zero lies below `ε²` and `ρ = P(ε²) ≥ ε²/3` -/
theorem case4a (ha : 5 ≤ a) (H : PenLower a) {y : ℝ} (hy : IsLastZero a g y)
    (hyL : y ≤ (1 / a) ^ 2) (hρ : (1 / a) ^ 2 ≤ 3 * P a g ((1 / a) ^ 2)) : Fst a ≤ F a g := by
  have ha1 : (1:ℝ) ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hPen1 : 0 ≤ Pen1 a g := by
    unfold Pen1
    exact integral_nonneg (by positivity) (fun s hs =>
      mul_nonneg (mul_nonneg zero_le_two (U_nonneg g ha1 hs.2)) (w_nonneg g ha1 s))
  have hPL := H g
  have hP3 := P3_top g ha (by linarith)
  have hFst := Fst_le ha1
  have hUb := fun s (hs0 : 0 ≤ s) (hs : s ≤ 1 / a / 4) => U_ge4a g ha hy hyL hs0 hs
  have hK : 2 * a * (2 * (1 / a)) + 2 = 6 := by field_simp; ring
  have hae : a * (1 / a) = 1 := by field_simp
  set e := 1 / a with he
  have he0 : 0 < e := by positivity
  have he5 : e ≤ 1 / 5 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) ha
  set N := ∫ x in (2 / 3 * e)..e, g.g0 x with hN
  have hNlb : -(e - 2 / 3 * e) ≤ N := int_g0_ge g (by linarith)
  have hNub : N ≤ e - 2 / 3 * e := by
    have := integral_mono_on (by linarith : 2 / 3 * e ≤ e) (ii_g0 g _ _)
      (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => (abs_le.mp (g.b0 x)).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    exact this
  set m := e ^ 2 / 3 + e * N with hm
  have hm0 : 0 ≤ m := by nlinarith
  by_cases hA : 2 * Fst a ≤ m ^ 2
  · linarith
  push_neg at hA
  have he6 : 0 < e ^ 3 := by positivity
  have hm3 : m < e ^ 3 := by nlinarith
  set Y := e ^ 2 / 3 - e * N with hY
  have hYlo : 7 / 15 * e ^ 2 ≤ Y := by nlinarith
  have hYhi : Y ≤ 2 / 3 * e ^ 2 := by nlinarith
  refine case2_gen g ha1 H (κ := 2 * e) (u0 := e / 4) (by rw [he]; nlinarith) (by linarith)
    (fun s hs0 hs => hUb s hs0 hs) (by nlinarith) ?_ ?_
  · rw [hK]
    have : a * Y ≤ 2 / 3 * e := by
      have := mul_le_mul_of_nonneg_left hYhi ha0.le
      have e2 : a * (2 / 3 * e ^ 2) = 2 / 3 * e := by linear_combination (2 / 3 * e) * hae
      linarith
    linarith
  · rw [hK]
    have h1 : 52 * Fst a ≤ 26 * e ^ 6 := by linarith
    have h2 : 26 * e ^ 6 ≤ 26 / 25 * e ^ 4 := by
      have : e ^ 2 ≤ 1 / 25 := by nlinarith
      nlinarith [pow_pos he0 4]
    have h3 : 8 * (7 / 15 * e ^ 2) ^ 2 ≤ 8 * Y ^ 2 := by
      have : 0 ≤ 7 / 15 * e ^ 2 := by positivity
      nlinarith
    nlinarith [pow_pos he0 4]

end Rel

end Asym
