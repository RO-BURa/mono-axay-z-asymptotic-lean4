/-
  Asym.Gap.FOC — every minimiser satisfies the first-order conditions almost everywhere
  (proof_a5_127_v2.md §2.3).
  `F` is a quadratic form in `(g0, g1)`; along an admissible direction `h` the minimality of `g`
  forces the linear part `L(h) ≥ 0`. Computing `L(h) = 2∫₀^ε H·k + 2∫₀^ε h0(at)P(t)` with the
  convolution symmetry and an exchange of the order of integration, and choosing `h` to push
  `g` towards `−sign k` (resp. `−sign d0`) where it is not there yet, gives `L(h) < 0` unless the
  conditions hold almost everywhere.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Case3a
import Asym.Gap.LemmaA

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym

/-- exchange of the order of integration: `∫₀ᶜ f(t) ∫₀ᵗ φ = ∫₀ᶜ φ(r) ∫_r^c f` -/
lemma tri_swap {f φ : ℝ → ℝ} (hf : Measurable f) (hφ : Measurable φ) {C : ℝ} (hC0 : 0 ≤ C)
    (hbf : ∀ x, |f x| ≤ C) (hbφ : ∀ x, |φ x| ≤ C) (c : ℝ) :
    ∫ t in (0:ℝ)..c, f t * (∫ s in (0:ℝ)..t, φ s)
      = ∫ r in (0:ℝ)..c, φ r * (∫ t in r..c, f t) := by
  have hif := fun u v => ii_of_bound hf hbf u v
  have hiφ := fun u v => ii_of_bound hφ hbφ u v
  set Φ : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, φ s with hΦ
  set Ψ : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, f s with hΨ
  have hACΦ : AbsolutelyContinuousOnInterval Φ 0 c :=
    (hiφ 0 c).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hACΨ : AbsolutelyContinuousOnInterval Ψ 0 c :=
    (hif 0 c).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hp := hACΦ.integral_mul_deriv_eq_deriv_mul hACΨ
  have hd1 : ∫ x in (0:ℝ)..c, Φ x * deriv Ψ x = ∫ x in (0:ℝ)..c, f x * Φ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hif 0 c).ae_hasDerivAt_integral] with x hx hxI
    rw [(hx (uIoc_subset_uIcc hxI) 0 (by simp)).deriv]; ring
  have hd2 : ∫ x in (0:ℝ)..c, deriv Φ x * Ψ x = ∫ x in (0:ℝ)..c, φ x * Ψ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hiφ 0 c).ae_hasDerivAt_integral] with x hx hxI
    rw [(hx (uIoc_subset_uIcc hxI) 0 (by simp)).deriv]
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  rw [hd1, hd2, hΦ0, zero_mul, sub_zero] at hp
  have hΨc : Continuous Ψ := (prim_lip hf hbf hC0).continuous
  have hr : ∀ r, (∫ t in r..c, f t) = Ψ c - Ψ r := fun r => by
    simp only [hΨ]; rw [integral_interval_sub_left (hif 0 c) (hif 0 r)]
  have hrw : (∫ r in (0:ℝ)..c, φ r * (∫ t in r..c, f t))
      = ∫ r in (0:ℝ)..c, (Ψ c * φ r - φ r * Ψ r) :=
    integral_congr (fun r _ => by rw [hr]; ring)
  rw [hrw, intervalIntegral.integral_sub ((hiφ 0 c).const_mul _)
    ((hiφ 0 c).mul_continuousOn hΨc.continuousOn), intervalIntegral.integral_const_mul]
  show ∫ t in (0:ℝ)..c, f t * Φ t = _
  rw [hp]; simp only [hΦ]; ring

/-- bounded measurable functions -/
def BM (u : ℝ → ℝ) : Prop := Measurable u ∧ ∃ C, ∀ x, |u x| ≤ C

namespace BM

lemma ii {u : ℝ → ℝ} (h : BM u) (x y : ℝ) : IntervalIntegrable u volume x y := by
  obtain ⟨hm, C, hC⟩ := h; exact ii_of_bound hm hC x y

lemma add_mul {u v : ℝ → ℝ} (hu : BM u) (hv : BM v) (t : ℝ) : BM (fun x => u x + t * v x) := by
  obtain ⟨hmu, Cu, hCu⟩ := hu; obtain ⟨hmv, Cv, hCv⟩ := hv
  refine ⟨hmu.add (hmv.const_mul t), Cu + |t| * Cv, fun x => ?_⟩
  calc |u x + t * v x| ≤ |u x| + |t * v x| := abs_add_le _ _
    _ ≤ Cu + |t| * Cv := by
        rw [abs_mul]; exact add_le_add (hCu x) (mul_le_mul_of_nonneg_left (hCv x) (abs_nonneg t))

lemma comp_mul {u : ℝ → ℝ} (hu : BM u) (c : ℝ) : BM (fun x => u (c * x)) := by
  obtain ⟨hm, C, hC⟩ := hu; exact ⟨hm.comp (measurable_const_mul c), C, fun x => hC _⟩

lemma lin {u0 u1 : ℝ → ℝ} (h0 : BM u0) (h1 : BM u1) (p q : ℝ) :
    BM (fun x => u0 x * p + q * u1 x) := by
  obtain ⟨hm0, C0, hC0⟩ := h0; obtain ⟨hm1, C1, hC1⟩ := h1
  refine ⟨(hm0.mul_const p).add (hm1.const_mul q), C0 * |p| + |q| * C1, fun x => ?_⟩
  calc |u0 x * p + q * u1 x| ≤ |u0 x * p| + |q * u1 x| := abs_add_le _ _
    _ ≤ C0 * |p| + |q| * C1 := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hC0 x) (abs_nonneg p))
          (mul_le_mul_of_nonneg_left (hC1 x) (abs_nonneg q))

lemma nonneg_bound {u : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |u x| ≤ C) : 0 ≤ C :=
  (abs_nonneg _).trans (hC 0)

lemma prim_cont {u : ℝ → ℝ} (h : BM u) : Continuous (fun t => ∫ s in (0:ℝ)..t, u s) := by
  obtain ⟨hm, C, hC⟩ := h; exact (prim_lip hm hC (nonneg_bound hC)).continuous

end BM

/-! ## the push towards `−sign` -/

lemma measurable_rsign : Measurable Real.sign := by
  have : Real.sign = fun r => if r < 0 then (-1:ℝ) else if 0 < r then 1 else 0 := by
    funext r; rfl
  rw [this]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

lemma abs_rsign_le (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

/-- the push direction: `−sign k − u` on `[0, c]` -/
def push (c : ℝ) (k u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Icc (0:ℝ) c).indicator (fun x => -Real.sign (k x) - u x) x

lemma push_meas {c : ℝ} {k u : ℝ → ℝ} (hk : Measurable k) (hu : Measurable u) :
    Measurable (push c k u) :=
  ((measurable_rsign.comp hk).neg.sub hu).indicator measurableSet_Icc

lemma push_bound {c : ℝ} {k u : ℝ → ℝ} (hu : ∀ x, |u x| ≤ 1) (x : ℝ) : |push c k u x| ≤ 2 := by
  unfold push
  by_cases hx : x ∈ Icc (0:ℝ) c
  · rw [indicator_of_mem hx]
    calc |-Real.sign (k x) - u x| ≤ |Real.sign (k x)| + |u x| := by
          rw [show -Real.sign (k x) - u x = -(Real.sign (k x) + u x) by ring, abs_neg]
          exact abs_add_le _ _
      _ ≤ 2 := by linarith [abs_rsign_le (k x), hu x]
  · rw [indicator_of_notMem hx]; norm_num

lemma push_BM {c : ℝ} {k u : ℝ → ℝ} (hk : Measurable k) (hu : Measurable u)
    (hb : ∀ x, |u x| ≤ 1) : BM (push c k u) := ⟨push_meas hk hu, 2, push_bound hb⟩

lemma push_adm {c : ℝ} {k u : ℝ → ℝ} (hb : ∀ x, |u x| ≤ 1) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |u x + t * push c k u x| ≤ 1 := by
  intro t ht x
  unfold push
  by_cases hx : x ∈ Icc (0:ℝ) c
  · rw [indicator_of_mem hx]
    have e : u x + t * (-Real.sign (k x) - u x) = (1 - t) * u x + t * (-Real.sign (k x)) := by ring
    rw [e]
    calc |(1 - t) * u x + t * (-Real.sign (k x))|
        ≤ |(1 - t) * u x| + |t * (-Real.sign (k x))| := abs_add_le _ _
      _ = (1 - t) * |u x| + t * |Real.sign (k x)| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith [ht.2] : (0:ℝ) ≤ 1 - t),
            abs_of_nonneg ht.1]
      _ ≤ (1 - t) * 1 + t * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hb x) (by linarith [ht.2]))
          (mul_le_mul_of_nonneg_left (abs_rsign_le _) ht.1)
      _ = 1 := by ring
  · rw [indicator_of_notMem hx, mul_zero, add_zero]; exact hb x

lemma sgn_le {k u : ℝ} (hu : |u| ≤ 1) : (-Real.sign k - u) * k ≤ 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [Real.sign_of_neg hk]; nlinarith
  · rw [hk]; simp
  · rw [Real.sign_of_pos hk]; nlinarith

lemma sgn_lt {k u : ℝ} (hu : |u| ≤ 1) (hk : k ≠ 0) (hne : u ≠ -Real.sign k) :
    (-Real.sign k - u) * k < 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  rcases lt_or_gt_of_ne hk with hk | hk
  · rw [Real.sign_of_neg hk] at hne ⊢
    have : u < 1 := lt_of_le_of_ne h2 (by intro h; exact hne (by rw [h]; norm_num))
    nlinarith
  · rw [Real.sign_of_pos hk] at hne ⊢
    have : -1 < u := lt_of_le_of_ne h1 (fun h => hne h.symm)
    nlinarith

/-- unless `u = −sign k` almost everywhere on `[0, c]` where `k ≠ 0`, pushing strictly lowers
`∫ push · k` below zero -/
lemma push_neg_int {c : ℝ} (hc : 0 < c) {k u : ℝ → ℝ} (hk : Measurable k) (hu : Measurable u)
    (hb : ∀ x, |u x| ≤ 1) (hki : IntervalIntegrable (fun x => push c k u x * k x) volume 0 c)
    (hnot : ¬ ∀ᵐ x, 0 ≤ x → x ≤ c → k x ≠ 0 → u x = -Real.sign (k x)) :
    ∫ x in (0:ℝ)..c, push c k u x * k x < 0 := by
  set f : ℝ → ℝ := fun x => -(push c k u x * k x) with hf
  have hpt : ∀ x, 0 ≤ f x := fun x => by
    simp only [hf, push]
    by_cases hx : x ∈ Icc (0:ℝ) c
    · rw [indicator_of_mem hx]; linarith [sgn_le (k := k x) (hb x)]
    · rw [indicator_of_notMem hx]; simp
  have hfi : IntervalIntegrable f volume 0 c := hki.neg
  have hpos : 0 < ∫ x in (0:ℝ)..c, f x := by
    rw [integral_pos_iff_support_of_nonneg_ae' (Filter.Eventually.of_forall hpt) hfi]
    refine ⟨hc, ?_⟩
    rw [ae_iff] at hnot
    have hsub : {x | ¬(0 ≤ x → x ≤ c → k x ≠ 0 → u x = -Real.sign (k x))} \ {0}
        ⊆ Function.support f ∩ Ioc 0 c := by
      intro x hx
      simp only [mem_diff, mem_setOf_eq, mem_singleton_iff, not_imp] at hx
      obtain ⟨⟨h0, hcx, hk0, hne⟩, hx0⟩ := hx
      have hxI : x ∈ Icc (0:ℝ) c := ⟨h0, hcx⟩
      refine ⟨?_, lt_of_le_of_ne h0 (Ne.symm hx0), hcx⟩
      simp only [Function.mem_support, hf, push, indicator_of_mem hxI]
      have := sgn_lt (hb x) hk0 hne
      linarith
    calc (0 : ENNReal) < volume {x | ¬(0 ≤ x → x ≤ c → k x ≠ 0 → u x = -Real.sign (k x))} :=
          pos_iff_ne_zero.mpr hnot
      _ = volume ({x | ¬(0 ≤ x → x ≤ c → k x ≠ 0 → u x = -Real.sign (k x))} \ {0}) :=
          (measure_sdiff_null (measure_singleton 0)).symm
      _ ≤ _ := measure_mono hsub
  have : ∫ x in (0:ℝ)..c, f x = -∫ x in (0:ℝ)..c, push c k u x * k x := by
    simp only [hf]; exact intervalIntegral.integral_neg
  linarith

namespace Rel

variable {a : ℝ}

/-- `G` of a pair of functions -/
def Gq (a : ℝ) (u0 u1 : ℝ → ℝ) (s : ℝ) : ℝ := u0 s / a + (1 - 1 / a) * u1 s

/-- `P` of a pair of functions -/
def Pq (a : ℝ) (u0 u1 : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, Gq a u0 u1 s

/-- the bilinear form behind `F` -/
def Bq (a : ℝ) (u0 u1 v0 v1 : ℝ → ℝ) : ℝ :=
  (∫ s in (0:ℝ)..(1 / a), Gq a u0 u1 s * Pq a v0 v1 (1 / a - s))
    + 2 * ∫ t in (0:ℝ)..(1 / a), u0 (a * t) * Pq a v0 v1 t

lemma F_eq_Bq (g : Rel) : F a g = (1 / a) ^ 2 / 2 + Bq a g.g0 g.g1 g.g0 g.g1 := by
  simp only [F, Bq, P, G, Gq, Pq]; ring

lemma Gq_BM {u0 u1 : ℝ → ℝ} (h0 : BM u0) (h1 : BM u1) : BM (Gq a u0 u1) := by
  have he : Gq a u0 u1 = fun x => u0 x * (1 / a) + (1 - 1 / a) * u1 x := by
    funext x; simp only [Gq]; ring
  rw [he]; exact BM.lin h0 h1 (1 / a) (1 - 1 / a)

lemma Pq_cont {u0 u1 : ℝ → ℝ} (h0 : BM u0) (h1 : BM u1) : Continuous (Pq a u0 u1) :=
  BM.prim_cont (Gq_BM h0 h1)

lemma Gq_add (u0 u1 w0 w1 : ℝ → ℝ) (t s : ℝ) :
    Gq a (fun x => u0 x + t * w0 x) (fun x => u1 x + t * w1 x) s
      = Gq a u0 u1 s + t * Gq a w0 w1 s := by
  simp only [Gq]; ring

lemma Pq_add {u0 u1 w0 w1 : ℝ → ℝ} (hu0 : BM u0) (hu1 : BM u1) (hw0 : BM w0) (hw1 : BM w1)
    (t x : ℝ) :
    Pq a (fun x => u0 x + t * w0 x) (fun x => u1 x + t * w1 x) x
      = Pq a u0 u1 x + t * Pq a w0 w1 x := by
  simp only [Pq, Gq_add]
  rw [intervalIntegral.integral_add ((Gq_BM hu0 hu1).ii 0 x) (((Gq_BM hw0 hw1).ii 0 x).const_mul t),
    intervalIntegral.integral_const_mul]

lemma Bq_add_left {u0 u1 w0 w1 v0 v1 : ℝ → ℝ} (hu0 : BM u0) (hu1 : BM u1) (hw0 : BM w0)
    (hw1 : BM w1) (hv0 : BM v0) (hv1 : BM v1) (t : ℝ) :
    Bq a (fun x => u0 x + t * w0 x) (fun x => u1 x + t * w1 x) v0 v1
      = Bq a u0 u1 v0 v1 + t * Bq a w0 w1 v0 v1 := by
  have hPc : Continuous (fun s => Pq a v0 v1 (1 / a - s)) :=
    (Pq_cont hv0 hv1).comp (continuous_const.sub continuous_id)
  have hPc' : Continuous (Pq a v0 v1) := Pq_cont hv0 hv1
  simp only [Bq, Gq_add]
  have e1 : (∫ s in (0:ℝ)..(1 / a), (Gq a u0 u1 s + t * Gq a w0 w1 s) * Pq a v0 v1 (1 / a - s))
      = (∫ s in (0:ℝ)..(1 / a), Gq a u0 u1 s * Pq a v0 v1 (1 / a - s))
        + t * ∫ s in (0:ℝ)..(1 / a), Gq a w0 w1 s * Pq a v0 v1 (1 / a - s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (ii_mulC (Gq_BM hu0 hu1).ii hPc 0 _) ((ii_mulC (Gq_BM hw0 hw1).ii hPc 0 _).const_mul t)]
    exact integral_congr (fun s _ => by ring)
  have e2 : (∫ s in (0:ℝ)..(1 / a), (u0 (a * s) + t * w0 (a * s)) * Pq a v0 v1 s)
      = (∫ s in (0:ℝ)..(1 / a), u0 (a * s) * Pq a v0 v1 s)
        + t * ∫ s in (0:ℝ)..(1 / a), w0 (a * s) * Pq a v0 v1 s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (ii_mulC (hu0.comp_mul a).ii hPc' 0 _) ((ii_mulC (hw0.comp_mul a).ii hPc' 0 _).const_mul t)]
    exact integral_congr (fun s _ => by ring)
  rw [e1, e2]; ring

lemma Bq_add_right {u0 u1 w0 w1 v0 v1 : ℝ → ℝ} (hu0 : BM u0) (hu1 : BM u1) (hw0 : BM w0)
    (hw1 : BM w1) (hv0 : BM v0) (hv1 : BM v1) (t : ℝ) :
    Bq a v0 v1 (fun x => u0 x + t * w0 x) (fun x => u1 x + t * w1 x)
      = Bq a v0 v1 u0 u1 + t * Bq a v0 v1 w0 w1 := by
  have hPu : Continuous (fun s => Pq a u0 u1 (1 / a - s)) :=
    (Pq_cont hu0 hu1).comp (continuous_const.sub continuous_id)
  have hPw : Continuous (fun s => Pq a w0 w1 (1 / a - s)) :=
    (Pq_cont hw0 hw1).comp (continuous_const.sub continuous_id)
  simp only [Bq, Pq_add hu0 hu1 hw0 hw1]
  have e1 : (∫ s in (0:ℝ)..(1 / a), Gq a v0 v1 s * (Pq a u0 u1 (1 / a - s) + t * Pq a w0 w1 (1 / a - s)))
      = (∫ s in (0:ℝ)..(1 / a), Gq a v0 v1 s * Pq a u0 u1 (1 / a - s))
        + t * ∫ s in (0:ℝ)..(1 / a), Gq a v0 v1 s * Pq a w0 w1 (1 / a - s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (ii_mulC (Gq_BM hv0 hv1).ii hPu 0 _) ((ii_mulC (Gq_BM hv0 hv1).ii hPw 0 _).const_mul t)]
    exact integral_congr (fun s _ => by ring)
  have e2 : (∫ s in (0:ℝ)..(1 / a), v0 (a * s) * (Pq a u0 u1 s + t * Pq a w0 w1 s))
      = (∫ s in (0:ℝ)..(1 / a), v0 (a * s) * Pq a u0 u1 s)
        + t * ∫ s in (0:ℝ)..(1 / a), v0 (a * s) * Pq a w0 w1 s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (ii_mulC (hv0.comp_mul a).ii (Pq_cont hu0 hu1) 0 _)
      ((ii_mulC (hv0.comp_mul a).ii (Pq_cont hw0 hw1) 0 _).const_mul t)]
    exact integral_congr (fun s _ => by ring)
  rw [e1, e2]; ring

lemma BM_g0 (g : Rel) : BM g.g0 := ⟨g.m0, 1, g.b0⟩
lemma BM_g1 (g : Rel) : BM g.g1 := ⟨g.m1, 1, g.b1⟩

/-- the perturbed colouring `g + t h` -/
def pert (g : Rel) (h0 h1 : ℝ → ℝ) (hm0 : Measurable h0) (hm1 : Measurable h1) (t : ℝ)
    (hb0 : ∀ x, |g.g0 x + t * h0 x| ≤ 1) (hb1 : ∀ x, |g.g1 x + t * h1 x| ≤ 1) : Rel where
  g0 := fun x => g.g0 x + t * h0 x
  g1 := fun x => g.g1 x + t * h1 x
  m0 := g.m0.add (hm0.const_mul t)
  m1 := g.m1.add (hm1.const_mul t)
  b0 := hb0
  b1 := hb1

lemma F_pert (g : Rel) {h0 h1 : ℝ → ℝ} (hh0 : BM h0) (hh1 : BM h1) (t : ℝ)
    (hb0 : ∀ x, |g.g0 x + t * h0 x| ≤ 1) (hb1 : ∀ x, |g.g1 x + t * h1 x| ≤ 1) :
    F a (pert g h0 h1 hh0.1 hh1.1 t hb0 hb1)
      = F a g + t * (Bq a g.g0 g.g1 h0 h1 + Bq a h0 h1 g.g0 g.g1) + t ^ 2 * Bq a h0 h1 h0 h1 := by
  rw [F_eq_Bq, F_eq_Bq]
  show (1 / a) ^ 2 / 2 + Bq a (fun x => g.g0 x + t * h0 x) (fun x => g.g1 x + t * h1 x)
      (fun x => g.g0 x + t * h0 x) (fun x => g.g1 x + t * h1 x) = _
  have hv0 := (BM_g0 g).add_mul hh0 t
  have hv1 := (BM_g1 g).add_mul hh1 t
  rw [Bq_add_left (BM_g0 g) (BM_g1 g) hh0 hh1 hv0 hv1,
    Bq_add_right (BM_g0 g) (BM_g1 g) hh0 hh1 (BM_g0 g) (BM_g1 g),
    Bq_add_right (BM_g0 g) (BM_g1 g) hh0 hh1 hh0 hh1]
  ring

/-- along an admissible direction the linear part of `F` at a minimiser is nonnegative -/
theorem lin_nonneg {g : Rel} (hmin : IsMin a g) {h0 h1 : ℝ → ℝ} (hh0 : BM h0) (hh1 : BM h1)
    (hb0 : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |g.g0 x + t * h0 x| ≤ 1)
    (hb1 : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |g.g1 x + t * h1 x| ≤ 1) :
    0 ≤ Bq a g.g0 g.g1 h0 h1 + Bq a h0 h1 g.g0 g.g1 := by
  set L := Bq a g.g0 g.g1 h0 h1 + Bq a h0 h1 g.g0 g.g1 with hL
  set Q := Bq a h0 h1 h0 h1 with hQ
  have key : ∀ t, 0 < t → t ≤ 1 → 0 ≤ L + t * Q := by
    intro t ht0 ht1
    have hm := hmin (pert g h0 h1 hh0.1 hh1.1 t (hb0 t ⟨ht0.le, ht1⟩) (hb1 t ⟨ht0.le, ht1⟩))
    rw [F_pert g hh0 hh1] at hm
    have h2 : 0 ≤ t * (L + t * Q) := by nlinarith
    exact (mul_nonneg_iff_of_pos_left ht0).mp h2
  by_contra hneg; push_neg at hneg
  have hA : 0 < |Q| + 1 := by positivity
  set t := min 1 (-L / (2 * (|Q| + 1))) with ht
  have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t * (2 * (|Q| + 1)) ≤ -L := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h1 : t * Q ≤ t * |Q| := mul_le_mul_of_nonneg_left (le_abs_self Q) ht0.le
  have := key t ht0 ht1
  nlinarith [abs_nonneg Q]

lemma continuous_tail (g : Rel) (a : ℝ) : Continuous (fun x => ∫ u in (a * x)..1, g.g0 u) := by
  have hi := (BM_g0 g).ii
  have e : (fun x => ∫ u in (a * x)..1, g.g0 u)
      = fun x => (∫ u in (0:ℝ)..1, g.g0 u) - ∫ u in (0:ℝ)..(a * x), g.g0 u := by
    funext x; rw [integral_interval_sub_left (hi 0 1) (hi 0 (a * x))]
  rw [e]
  exact continuous_const.sub ((BM_g0 g).prim_cont.comp (continuous_const.mul continuous_id))

lemma continuous_k (ha : 1 ≤ a) (g : Rel) : Continuous (k a g) := by
  unfold k
  exact ((continuous_P g ha).comp (continuous_const.sub continuous_id)).add
    (continuous_const.mul (continuous_tail g a))

/-- the linear part of `F` at `g` in the direction `h` -/
theorem lin_formula (ha : 1 ≤ a) (g : Rel) {h0 h1 : ℝ → ℝ} (hh0 : BM h0) (hh1 : BM h1) :
    Bq a g.g0 g.g1 h0 h1 + Bq a h0 h1 g.g0 g.g1
      = 2 * (∫ s in (0:ℝ)..(1 / a), Gq a h0 h1 s * k a g s)
        + 2 * ∫ t in (0:ℝ)..(1 / a), h0 (a * t) * P a g t := by
  have ha0 : 0 < a := by linarith
  have he0 : 0 ≤ 1 / a := by positivity
  have hGh := Gq_BM (a := a) hh0 hh1
  obtain ⟨Ch, hCh⟩ := hGh.2
  set C := max 1 Ch with hC
  have hC0 : 0 ≤ C := le_max_of_le_left zero_le_one
  have hPP : ∀ t, P a g t = Pq a g.g0 g.g1 t := fun t => rfl
  have hcs : (∫ s in (0:ℝ)..(1 / a), Gq a g.g0 g.g1 s * Pq a h0 h1 (1 / a - s))
      = ∫ s in (0:ℝ)..(1 / a), Gq a h0 h1 s * Pq a g.g0 g.g1 (1 / a - s) :=
    conv_symm (f1 := G a g) (f2 := Gq a h0 h1) (G_meas g) hGh.1 hC0
      (fun x => (G_abs g ha x).trans (le_max_left _ _)) (fun x => (hCh x).trans (le_max_right _ _))
      he0
  have htri : (∫ t in (0:ℝ)..(1 / a), g.g0 (a * t) * Pq a h0 h1 t)
      = ∫ r in (0:ℝ)..(1 / a), Gq a h0 h1 r * ∫ t in r..(1 / a), g.g0 (a * t) :=
    tri_swap (f := fun t => g.g0 (a * t)) (φ := Gq a h0 h1) (g.m0.comp (measurable_const_mul a))
      hGh.1 hC0 (fun x => (g.b0 _).trans (le_max_left _ _))
      (fun x => (hCh x).trans (le_max_right _ _)) (1 / a)
  have hJ : ∀ r, (∫ t in r..(1 / a), g.g0 (a * t)) = (1 / a) * ∫ u in (a * r)..1, g.g0 u := by
    intro r
    rw [intervalIntegral.integral_comp_mul_left (fun u => g.g0 u) (ne_of_gt ha0),
      show a * (1 / a) = 1 by field_simp, smul_eq_mul, one_div]
  have hPc : Continuous (fun s => Pq a g.g0 g.g1 (1 / a - s)) :=
    (continuous_P g ha).comp (continuous_const.sub continuous_id)
  have hTc : Continuous (fun r => (1 / a) * ∫ u in (a * r)..1, g.g0 u) :=
    continuous_const.mul (continuous_tail g a)
  have hk : (∫ s in (0:ℝ)..(1 / a), Gq a h0 h1 s * k a g s)
      = (∫ s in (0:ℝ)..(1 / a), Gq a h0 h1 s * Pq a g.g0 g.g1 (1 / a - s))
        + ∫ r in (0:ℝ)..(1 / a), Gq a h0 h1 r * ∫ t in r..(1 / a), g.g0 (a * t) := by
    simp only [hJ]
    rw [← intervalIntegral.integral_add (Rel.ii_mulC hGh.ii hPc 0 _) (Rel.ii_mulC hGh.ii hTc 0 _)]
    refine integral_congr (fun s _ => ?_)
    simp only [k, hPP]; ring
  rw [hk]
  simp only [Bq, hPP]
  rw [hcs, htri]
  ring

/-- **every minimiser satisfies the first-order conditions almost everywhere** (for `a > 1`) -/
theorem minFOCae (ha : 1 < a) : MinFOCae a := by
  intro g hmin
  have ha1 : 1 ≤ a := ha.le
  have ha0 : 0 < a := by linarith
  have he : 0 < 1 / a := by positivity
  have he1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha1
  have hlam : 0 < 1 - 1 / a := by
    have : 1 / a < 1 := by rw [div_lt_one ha0]; exact ha
    linarith
  have hz : BM (fun _ : ℝ => (0:ℝ)) := ⟨measurable_const, 0, fun _ => by simp⟩
  have hz_adm : ∀ u : ℝ → ℝ, (∀ x, |u x| ≤ 1) →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |u x + t * (fun _ : ℝ => (0:ℝ)) x| ≤ 1 := by
    intro u hu t _ x; simpa using hu x
  have hkc := continuous_k ha1 g
  constructor
  · -- the `g1` conditions
    by_contra hnot
    set h1 := push (1 / a) (k a g) g.g1 with hh1def
    have hh1 : BM h1 := push_BM hkc.measurable g.m1 g.b1
    have hL := lin_nonneg hmin hz hh1 (hz_adm g.g0 g.b0) (push_adm g.b1)
    rw [lin_formula ha1 g hz hh1] at hL
    have hneg := push_neg_int he hkc.measurable g.m1 g.b1 (Rel.ii_mulC hh1.ii hkc 0 _) hnot
    have e1 : (∫ s in (0:ℝ)..(1 / a), Gq a (fun _ => 0) h1 s * k a g s)
        = (1 - 1 / a) * ∫ s in (0:ℝ)..(1 / a), h1 s * k a g s := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_congr (fun s _ => by simp only [Gq]; ring)
    have e2 : (∫ t in (0:ℝ)..(1 / a), (fun _ : ℝ => (0:ℝ)) (a * t) * P a g t) = 0 := by simp
    rw [e1, e2] at hL
    nlinarith [mul_neg_of_pos_of_neg hlam hneg]
  · -- the `g0` conditions
    by_contra hnot
    have hite_m : Measurable (fun x => if x ≤ 1 / a then k a g x else 0) :=
      Measurable.ite (p := fun x => x ≤ 1 / a) (measurableSet_le measurable_id measurable_const)
        hkc.measurable measurable_const
    have hPd : Continuous (fun u => P a g (u / a)) :=
      (continuous_P g ha1).comp (continuous_id.div_const a)
    have hd0m : Measurable (d0 a g) := by
      have : d0 a g = fun x => (if x ≤ 1 / a then k a g x else 0) + P a g (x / a) := by
        funext x; rfl
      rw [this]; exact hite_m.add hPd.measurable
    set φ := push 1 (d0 a g) g.g0 with hφdef
    have hφ : BM φ := push_BM hd0m g.m0 g.b0
    have hL := lin_nonneg hmin hφ hz (push_adm g.b0) (hz_adm g.g1 g.b1)
    rw [lin_formula ha1 g hφ hz] at hL
    -- the `k` part lives on `[0, ε]`
    have hφk : IntervalIntegrable (fun x => φ x * k a g x) volume 0 (1 / a) :=
      Rel.ii_mulC hφ.ii hkc 0 _
    have hA : IntervalIntegrable (fun x => φ x * (if x ≤ 1 / a then k a g x else 0)) volume 0 (1 / a) := by
      refine (intervalIntegrable_congr (fun x hx => ?_)).mp hφk
      rw [uIoc_of_le he.le] at hx
      simp only [if_pos hx.2]
    have hB : IntervalIntegrable (fun x => φ x * (if x ≤ 1 / a then k a g x else 0)) volume (1 / a) 1 := by
      refine (intervalIntegrable_congr (fun x hx => ?_)).mp (intervalIntegrable_const (c := (0:ℝ)))
      rw [uIoc_of_le he1] at hx
      simp only [if_neg (not_le.mpr hx.1), mul_zero]
    have hite : (∫ x in (0:ℝ)..1, φ x * (if x ≤ 1 / a then k a g x else 0))
        = ∫ x in (0:ℝ)..(1 / a), φ x * k a g x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hA hB]
      have h1 : (∫ x in (0:ℝ)..(1 / a), φ x * (if x ≤ 1 / a then k a g x else 0))
          = ∫ x in (0:ℝ)..(1 / a), φ x * k a g x := by
        refine integral_congr (fun x hx => ?_)
        rw [uIcc_of_le he.le] at hx
        simp only [if_pos hx.2]
      have h2 : (∫ x in (1 / a)..1, φ x * (if x ≤ 1 / a then k a g x else 0)) = 0 := by
        have : (∫ x in (1 / a)..1, φ x * (if x ≤ 1 / a then k a g x else 0))
            = ∫ x in (1 / a)..1, (0:ℝ) := by
          refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun x hx => ?_))
          rw [uIoc_of_le he1] at hx
          simp only [if_neg (not_le.mpr hx.1), mul_zero]
        rw [this]; simp
      rw [h1, h2, add_zero]
    have hφP : IntervalIntegrable (fun x => φ x * P a g (x / a)) volume 0 1 :=
      Rel.ii_mulC hφ.ii hPd 0 1
    have hd0i : IntervalIntegrable (fun x => φ x * d0 a g x) volume 0 1 := by
      have : (fun x => φ x * d0 a g x)
          = fun x => φ x * (if x ≤ 1 / a then k a g x else 0) + φ x * P a g (x / a) := by
        funext x; simp only [d0]; ring
      rw [this]; exact (hA.trans hB).add hφP
    have hneg := push_neg_int one_pos hd0m g.m0 g.b0 hd0i hnot
    have e3 : (∫ x in (0:ℝ)..1, φ x * d0 a g x)
        = (∫ x in (0:ℝ)..(1 / a), φ x * k a g x) + ∫ x in (0:ℝ)..1, φ x * P a g (x / a) := by
      rw [← hite, ← intervalIntegral.integral_add (hA.trans hB) hφP]
      exact integral_congr (fun x _ => by simp only [d0]; ring)
    have e1 : (∫ s in (0:ℝ)..(1 / a), Gq a φ (fun _ => 0) s * k a g s)
        = (1 / a) * ∫ s in (0:ℝ)..(1 / a), φ s * k a g s := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_congr (fun s _ => by simp only [Gq]; ring)
    have e2 : (∫ t in (0:ℝ)..(1 / a), φ (a * t) * P a g t)
        = (1 / a) * ∫ u in (0:ℝ)..1, φ u * P a g (u / a) := by
      have hc : (∫ t in (0:ℝ)..(1 / a), φ (a * t) * P a g t)
          = ∫ t in (0:ℝ)..(1 / a), (fun u => φ u * P a g (u / a)) (a * t) :=
        integral_congr (fun t _ => by simp only; rw [mul_div_cancel_left₀ t (ne_of_gt ha0)])
      rw [hc, intervalIntegral.integral_comp_mul_left (fun u => φ u * P a g (u / a)) (ne_of_gt ha0),
        mul_zero, show a * (1 / a) = 1 by field_simp, smul_eq_mul, one_div]
    rw [e1, e2] at hL
    rw [e3] at hneg
    nlinarith [mul_neg_of_pos_of_neg he hneg]

end Rel

end Asym
