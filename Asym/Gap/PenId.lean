/-
  Asym.Gap.PenId — the penalty inequality `Pen1 + P3 ≤ F` (proof_a5_127_v2.md §2.1,
  report 8.11), proved with the verification function `W` along the path
  `s ↦ (P(s), P(ε − s))` and the fundamental theorem of calculus for absolutely continuous
  functions. This removes the hypothesis `PenLower` for every real `a ≥ 1`.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Far

open MeasureTheory Set intervalIntegral Filter Topology Asymptotics

noncomputable section

namespace Asym

/-- `F2(x) = (x₊)²`, a `C¹` function with derivative `2x₊` -/
def F2 (x : ℝ) : ℝ := (max x 0) ^ 2

lemma hasDerivAt_F2 (x : ℝ) : HasDerivAt F2 (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have e : F2 =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [F2, max_eq_right (mem_Iio.mp hy).le]
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq e
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, smul_zero, sub_zero]
    have hF0 : F2 0 = 0 := by simp [F2]
    rw [hF0]
    simp only [sub_zero]
    refine isLittleO_iff.mpr (fun c hc => ?_)
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have h1 : |max h 0| ≤ |h| := by
      rcases le_total h 0 with k | k
      · rw [max_eq_right k]; simp
      · rw [max_eq_left k]
    simp only [F2, Real.norm_eq_abs, abs_pow]
    calc |max h 0| ^ 2 ≤ |h| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = |h| * |h| := sq _
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)
  · have e : F2 =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [F2, max_eq_left (mem_Ioi.mp hy).le]
    rw [max_eq_left h.le]
    have := hasDerivAt_pow 2 x
    simp only [Nat.cast_ofNat] at this
    rw [show (2:ℝ) * x = 2 * x ^ (2 - 1) by ring]
    exact this.congr_of_eventuallyEq e

/-- the derivative of `W` along the path plus the integrand, written out -/
def Sx (e s u v d w p m A dp dm dA : ℝ) : ℝ :=
  (e - 2 * A - 2 * |v| + d * v - w * u) +
  (-2 * (s - 2 * A) + (e - 2 * s) * (1 - 2 * dA)
    + 2 * (2 * max (p - v) 0 * (dp - w) - 2 * max (-v) 0 * (-w)
      + 2 * max (m + v) 0 * (dm + w) - 2 * max v 0 * w)
    - 2 * u * d + d * v + u * w)

lemma Sx_pos {e s u v d w : ℝ} (hu : 0 < u) (hd : |d| ≤ 1) (hw : |w| ≤ 1) :
    2 * (e - 2 * s - |v - u|) * (1 - d) ≤ Sx e s u v d w u 0 u d 0 d := by
  have hd' := abs_le.mp hd
  have hw' := abs_le.mp hw
  unfold Sx
  simp only [zero_add, add_zero]
  rcases le_total v u with h1 | h1 <;> rcases le_total v 0 with h2 | h2
  · rw [abs_of_nonpos (by linarith : v - u ≤ 0), abs_of_nonpos h2, max_eq_left (by linarith : (0:ℝ) ≤ u - v),
      max_eq_left (by linarith : (0:ℝ) ≤ -v), max_eq_right h2]
    nlinarith [mul_nonneg hu.le (by linarith : (0:ℝ) ≤ 1 - w)]
  · rw [abs_of_nonpos (by linarith : v - u ≤ 0), abs_of_nonneg h2, max_eq_left (by linarith : (0:ℝ) ≤ u - v),
      max_eq_right (by linarith : -v ≤ 0), max_eq_left h2]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u - v) (by linarith : (0:ℝ) ≤ 1 - w)]
  · linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ v - u), abs_of_nonneg h2, max_eq_right (by linarith : u - v ≤ 0),
      max_eq_right (by linarith : -v ≤ 0), max_eq_left h2]
    nlinarith

lemma Sx_neg {e s u v d w : ℝ} (hu : u < 0) (hd : |d| ≤ 1) (hw : |w| ≤ 1) :
    2 * (e - 2 * s - |v - u|) * (1 + d) ≤ Sx e s u v d w 0 (-u) (-u) 0 (-d) (-d) := by
  have hd' := abs_le.mp hd
  have hw' := abs_le.mp hw
  unfold Sx
  simp only [zero_sub]
  rcases le_total u v with h1 | h1 <;> rcases le_total 0 v with h2 | h2
  · rw [abs_of_nonneg (by linarith : 0 ≤ v - u), abs_of_nonneg h2, max_eq_left (by linarith : (0:ℝ) ≤ -u + v),
      max_eq_right (by linarith : -v ≤ 0), max_eq_left h2]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ -u) (by linarith : (0:ℝ) ≤ 1 + w)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ v - u), abs_of_nonpos h2, max_eq_left (by linarith : (0:ℝ) ≤ -u + v),
      max_eq_left (by linarith : (0:ℝ) ≤ -v), max_eq_right h2]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ v - u) (by linarith : (0:ℝ) ≤ 1 + w)]
  · linarith
  · rw [abs_of_nonpos (by linarith : v - u ≤ 0), abs_of_nonpos h2, max_eq_right (by linarith : -u + v ≤ 0),
      max_eq_left (by linarith : (0:ℝ) ≤ -v), max_eq_right h2]
    nlinarith

lemma Sx_zero {e s v w : ℝ} :
    2 * (e - 2 * s - |v - 0|) * (1 - 0) ≤ Sx e s 0 v 0 w 0 0 0 0 0 0 := by
  unfold Sx; simp; nlinarith [abs_nonneg v]

lemma lip_max0 : LipschitzWith 1 (fun x : ℝ => max x 0) :=
  LipschitzWith.of_dist_le_mul (fun x y => by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]; exact abs_max_sub_max_le_abs x y 0)

lemma lip_abs : LipschitzWith 1 (fun x : ℝ => |x|) :=
  LipschitzWith.of_dist_le_mul (fun x y => by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]; exact abs_abs_sub_abs_le_abs_sub x y)

lemma ac_F2 {f : ℝ → ℝ} {x y : ℝ} (hf : AbsolutelyContinuousOnInterval f x y) :
    AbsolutelyContinuousOnInterval (fun t => F2 (f t)) x y := by
  have hm : AbsolutelyContinuousOnInterval (fun t => max (f t) 0) x y :=
    lip_max0.comp_absolutelyContinuousOnInterval hf
  have := hm.fun_mul hm
  refine this.congr ?_
  intro t _; simp [F2, sq]

/-- the derivative of the path functional, from the derivatives of its parts -/
lemma Psi_hasDeriv {u v p m A : ℝ → ℝ} {d w dp dm dA e s : ℝ} (hu : HasDerivAt u d s)
    (hv : HasDerivAt v w s) (hp : HasDerivAt p dp s) (hm : HasDerivAt m dm s)
    (hA : HasDerivAt A dA s) :
    HasDerivAt (fun t => (e - 2 * t) * (t - 2 * A t)
        + 2 * (F2 (p t - v t) - F2 (-v t) + F2 (m t + v t) - F2 (v t))
        - u t ^ 2 + u t * v t)
      (Sx e s (u s) (v s) d w (p s) (m s) (A s) dp dm dA
        - (e - 2 * A s - 2 * |v s| + d * v s - w * u s)) s := by
  have h1 : HasDerivAt (fun t => (e - 2 * t) * (t - 2 * A t))
      ((-2) * (s - 2 * A s) + (e - 2 * s) * (1 - 2 * dA)) s := by
    have ha : HasDerivAt (fun t => e - 2 * t) (-2) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).const_sub e
    have hb : HasDerivAt (fun t => t - 2 * A t) (1 - 2 * dA) s :=
      (hasDerivAt_id s).sub (hA.const_mul 2)
    exact ha.mul hb
  have h2 := ((hasDerivAt_F2 (p s - v s)).comp s (hp.sub hv))
  have h3 := ((hasDerivAt_F2 (-v s)).comp s hv.neg)
  have h4 := ((hasDerivAt_F2 (m s + v s)).comp s (hm.add hv))
  have h5 := ((hasDerivAt_F2 (v s)).comp s hv)
  have h6 := hu.pow 2
  have h7 := hu.mul hv
  have := ((h1.add ((((h2.sub h3).add h4).sub h5).const_mul 2)).sub h6).add h7
  convert this using 1
  · funext t; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply,
      Function.comp]
  · unfold Sx; simp only [Nat.cast_ofNat]; ring

namespace Rel

variable {a : ℝ} (g : Rel)

lemma lip_P (ha : 1 ≤ a) : LipschitzWith 1 (P a g) :=
  LipschitzWith.of_dist_le_mul (fun x y => by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]; exact P_lip g ha y x)

lemma lip_Pr (ha : 1 ≤ a) (c : ℝ) : LipschitzWith 1 (fun t => P a g (c - t)) :=
  LipschitzWith.of_dist_le_mul (fun x y => by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    have := P_lip g ha (c - y) (c - x)
    rwa [show c - x - (c - y) = -(x - y) by ring, abs_neg] at this)

/-- the verification function `W` along the path `s ↦ (P(s), P(ε − s))` -/
def Psi (a : ℝ) (g : Rel) (t : ℝ) : ℝ :=
  (1 / a - 2 * t) * (t - 2 * |P a g t|)
    + 2 * (F2 (max (P a g t) 0 - P a g (1 / a - t)) - F2 (-P a g (1 / a - t))
      + F2 (max (-P a g t) 0 + P a g (1 / a - t)) - F2 (P a g (1 / a - t)))
    - P a g t ^ 2 + P a g t * P a g (1 / a - t)

lemma Psi_zero : Psi a g 0 = 0 := by
  simp [Psi, P_zero, F2]

lemma F2_nonpos {x : ℝ} (hx : x ≤ 0) : F2 x = 0 := by simp [F2, max_eq_right hx]

lemma Psi_half : Psi a g (1 / a / 2) = 0 := by
  have e1 : 1 / a - 1 / a / 2 = 1 / a / 2 := by ring
  have e2 : 1 / a - 2 * (1 / a / 2) = 0 := by ring
  simp only [Psi, e1, e2, zero_mul, zero_add]
  set u := P a g (1 / a / 2)
  rcases le_total 0 u with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -u ≤ 0), sub_self, zero_add,
      F2_nonpos (by linarith : -u ≤ 0), F2_nonpos (le_refl 0)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith : (0:ℝ) ≤ -u), zero_sub, neg_add_cancel,
      F2_nonpos h, F2_nonpos (le_refl 0)]
    ring

lemma ac_Psi (ha : 1 ≤ a) (x y : ℝ) : AbsolutelyContinuousOnInterval (Psi a g) x y := by
  have hu : AbsolutelyContinuousOnInterval (P a g) x y :=
    (lip_P g ha).lipschitzOnWith.absolutelyContinuousOnInterval
  have hv : AbsolutelyContinuousOnInterval (fun t => P a g (1 / a - t)) x y :=
    (lip_Pr g ha _).lipschitzOnWith.absolutelyContinuousOnInterval
  have hl : ∀ α β : ℝ, AbsolutelyContinuousOnInterval (fun t => α + β * t) x y := fun α β =>
    (by fun_prop : ContDiff ℝ 1 (fun t : ℝ => α + β * t)).contDiffOn.absolutelyContinuousOnInterval
  have hA : AbsolutelyContinuousOnInterval (fun t => |P a g t|) x y :=
    lip_abs.comp_absolutelyContinuousOnInterval hu
  have hp : AbsolutelyContinuousOnInterval (fun t => max (P a g t) 0) x y :=
    lip_max0.comp_absolutelyContinuousOnInterval hu
  have hm : AbsolutelyContinuousOnInterval (fun t => max (-P a g t) 0) x y :=
    lip_max0.comp_absolutelyContinuousOnInterval hu.neg
  have t1 := (hl (1 / a) (-2)).fun_mul ((hl 0 1).sub (hA.const_mul 2))
  have t2 := ((((ac_F2 (hp.sub hv)).sub (ac_F2 hv.neg)).add (ac_F2 (hm.add hv))).sub
    (ac_F2 hv)).const_mul 2
  have t3 := hu.fun_mul hu
  have t4 := hu.fun_mul hv
  refine ((t1.add t2).sub t3).add t4 |>.congr ?_
  intro t _
  simp only [Psi, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-- the integrand of the folded functional `ε²/2 + ∫GP(ε−·) − 2∫|P|` on `[0, ε/2]` -/
def Ifold (a : ℝ) (g : Rel) (s : ℝ) : ℝ :=
  1 / a - 2 * |P a g s| - 2 * |P a g (1 / a - s)| + G a g s * P a g (1 / a - s)
    + G a g (1 / a - s) * P a g s

/-- **the pointwise inequality**: integrand + `dW/ds` dominates the `Pen1` integrand a.e. -/
lemma deriv_Psi_ae (ha : 1 ≤ a) :
    ∀ᵐ s, s ∈ uIcc 0 (1 / a / 2) →
      2 * U a g s * (1 - G a g s * σ a g s) ≤ Ifold a g s + deriv (Psi a g) s := by
  have ha0 : 0 < a := by linarith
  set e := 1 / a with he
  have he0 : 0 < e := by positivity
  have hLeb := (ii_G g ha 0 e).ae_hasDerivAt_integral
  have hRef0 := (measurePreserving_add_left volume e).quasiMeasurePreserving.ae hLeb
  have hRef := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (by norm_num : (-1:ℝ) ≠ 0)).ae hRef0
  have hpac : AbsolutelyContinuousOnInterval (fun t => max (P a g t) 0) 0 (e / 2) :=
    lip_max0.comp_absolutelyContinuousOnInterval
      ((lip_P g ha).lipschitzOnWith.absolutelyContinuousOnInterval)
  filter_upwards [hLeb, hRef, hpac.ae_differentiableAt] with s h1 h2 h3 hs
  rw [uIcc_of_le (by linarith)] at hs
  have hsI : s ∈ uIcc 0 e := by rw [uIcc_of_le he0.le]; exact ⟨hs.1, by linarith [hs.2]⟩
  have hsI' : e - s ∈ uIcc 0 e := by rw [uIcc_of_le he0.le]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hu : HasDerivAt (P a g) (G a g s) s := h1 hsI 0 (by simp)
  have hes : e + (-1:ℝ) • s = e - s := by rw [smul_eq_mul]; ring
  simp only [hes] at h2
  have hv0 : HasDerivAt (P a g) (G a g (e - s)) (e - s) := h2 hsI' 0 (by simp)
  have hv : HasDerivAt (fun t => P a g (e - t)) (-G a g (e - s)) s := by
    have := hv0.comp s ((hasDerivAt_id s).const_sub e)
    rw [mul_neg_one] at this
    exact this
  have hd := G_abs g ha s
  have hw : |-G a g (e - s)| ≤ 1 := by rw [abs_neg]; exact G_abs g ha _
  have hcont := (continuous_P g ha).continuousAt (x := s)
  rcases lt_trichotomy (P a g s) 0 with hneg | hzero | hpos
  · have hev : ∀ᶠ t in 𝓝 s, P a g t < 0 := hcont.preimage_mem_nhds (Iio_mem_nhds hneg)
    have hp : HasDerivAt (fun t => max (P a g t) 0) 0 s :=
      (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
        (hev.mono fun t ht => max_eq_right ht.le)
    have hm : HasDerivAt (fun t => max (-P a g t) 0) (-G a g s) s :=
      hu.neg.congr_of_eventuallyEq (hev.mono fun t ht => max_eq_left (by linarith))
    have hA : HasDerivAt (fun t => |P a g t|) (-G a g s) s :=
      hu.neg.congr_of_eventuallyEq (hev.mono fun t ht => abs_of_neg ht)
    have hΨ : HasDerivAt (Psi a g) _ s := Psi_hasDeriv (e := e) hu hv hp hm hA
    rw [hΨ.deriv]
    have key := Sx_neg (e := e) (s := s) (v := P a g (e - s)) hneg hd hw
    have hσ : σ a g s = -1 := Real.sign_of_neg hneg
    simp only [U, Ifold, hσ]
    rw [max_eq_right hneg.le, max_eq_left (by linarith : (0:ℝ) ≤ -P a g s), abs_of_neg hneg] at *
    refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_)) <;> ring
  · have hmin : IsLocalMin (fun t => max (P a g t) 0) s :=
      Filter.Eventually.of_forall (fun t => by simp only [hzero, max_self]; exact le_max_right _ _)
    have hp : HasDerivAt (fun t => max (P a g t) 0) 0 s := by
      have := (h3 (by rw [uIcc_of_le (by linarith)]; exact hs)).hasDerivAt
      rwa [hmin.deriv_eq_zero] at this
    have hm' : HasDerivAt (fun t => max (-P a g t) 0) (0 - G a g s) s :=
      (hp.sub hu).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        show max (-P a g t) 0 = max (P a g t) 0 - P a g t
        rcases le_total (P a g t) 0 with k | k
        · rw [max_eq_left (by linarith), max_eq_right k]; ring
        · rw [max_eq_right (by linarith), max_eq_left k]; ring)
    have hmin2 : IsLocalMin (fun t => max (-P a g t) 0) s :=
      Filter.Eventually.of_forall (fun t => by simp only [hzero, neg_zero, max_self]; exact le_max_right _ _)
    have hd0 : G a g s = 0 := by have := hmin2.hasDerivAt_eq_zero hm'; linarith
    have hm : HasDerivAt (fun t => max (-P a g t) 0) 0 s := by rw [hd0, sub_zero] at hm'; exact hm'
    have hA : HasDerivAt (fun t => |P a g t|) 0 s := by
      have := hp.add hm
      rw [add_zero] at this
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        show |P a g t| = max (P a g t) 0 + max (-P a g t) 0
        rcases le_total (P a g t) 0 with k | k
        · rw [abs_of_nonpos k, max_eq_right k, max_eq_left (by linarith)]; ring
        · rw [abs_of_nonneg k, max_eq_left k, max_eq_right (by linarith)]; ring)
    have hu0 : HasDerivAt (P a g) 0 s := by rw [hd0] at hu; exact hu
    have hΨ : HasDerivAt (Psi a g) _ s := Psi_hasDeriv (e := e) hu0 hv hp hm hA
    rw [hΨ.deriv]
    have key := Sx_zero (e := e) (s := s) (v := P a g (e - s)) (w := -G a g (e - s))
    have hσ : σ a g s = 0 := by simp [σ, hzero]
    simp only [U, Ifold, hσ, hzero, hd0, max_self, neg_zero, abs_zero] at *
    refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_)) <;> ring
  · have hev : ∀ᶠ t in 𝓝 s, 0 < P a g t := hcont.preimage_mem_nhds (Ioi_mem_nhds hpos)
    have hp : HasDerivAt (fun t => max (P a g t) 0) (G a g s) s :=
      hu.congr_of_eventuallyEq (hev.mono fun t ht => max_eq_left ht.le)
    have hm : HasDerivAt (fun t => max (-P a g t) 0) 0 s :=
      (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
        (hev.mono fun t ht => max_eq_right (by linarith))
    have hA : HasDerivAt (fun t => |P a g t|) (G a g s) s :=
      hu.congr_of_eventuallyEq (hev.mono fun t ht => abs_of_pos ht)
    have hΨ : HasDerivAt (Psi a g) _ s := Psi_hasDeriv (e := e) hu hv hp hm hA
    rw [hΨ.deriv]
    have key := Sx_pos (e := e) (s := s) (v := P a g (e - s)) hpos hd hw
    have hσ : σ a g s = 1 := Real.sign_of_pos hpos
    simp only [U, Ifold, hσ]
    rw [max_eq_left hpos.le, max_eq_right (by linarith : -P a g s ≤ 0), abs_of_pos hpos] at *
    refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_)) <;> ring

lemma ii_Gr (ha : 1 ≤ a) (c x y : ℝ) : IntervalIntegrable (fun s => G a g (c - s)) volume x y :=
  ii_of_bound ((G_meas g).comp (measurable_const.sub measurable_id)) (fun s => G_abs g ha _) x y

/-- the folded form: `ε²/2 + ∫₀^ε G P(ε−·) − 2∫₀^ε |P| = ∫₀^{ε/2} Ifold` -/
lemma int_Ifold (ha : 1 ≤ a) :
    ∫ s in (0:ℝ)..(1 / a / 2), Ifold a g s
      = (1 / a) ^ 2 / 2 + (∫ s in (0:ℝ)..(1 / a), G a g s * P a g (1 / a - s))
        - 2 * ∫ s in (0:ℝ)..(1 / a), |P a g s| := by
  set e := 1 / a with he
  have hPc := continuous_P g ha
  have hc1 : Continuous (fun s => |P a g s|) := hPc.abs
  have hc2 : Continuous (fun s => |P a g (e - s)|) := (hPc.comp (continuous_const.sub continuous_id)).abs
  have hc3 : Continuous (fun s => P a g (e - s)) := hPc.comp (continuous_const.sub continuous_id)
  have i1 : ∀ x y, IntervalIntegrable (fun s => G a g s * P a g (e - s)) volume x y := fun x y =>
    (ii_G g ha x y).mul_continuousOn hc3.continuousOn
  have i2 : ∀ x y, IntervalIntegrable (fun s => G a g (e - s) * P a g s) volume x y := fun x y =>
    (ii_Gr g ha e x y).mul_continuousOn hPc.continuousOn
  -- the reflected halves
  have r1 : ∫ s in (0:ℝ)..(e / 2), |P a g (e - s)| = ∫ s in (e / 2)..e, |P a g s| := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => |P a g x|) e]
    congr 1 <;> ring
  have r2 : ∫ s in (0:ℝ)..(e / 2), G a g (e - s) * P a g s
      = ∫ s in (e / 2)..e, G a g s * P a g (e - s) := by
    have := intervalIntegral.integral_comp_sub_left (fun x => G a g x * P a g (e - x)) e
      (a := 0) (b := e / 2)
    simp only [sub_sub_cancel, sub_zero] at this
    rw [this]; congr 1; ring
  have s1 := integral_add_adjacent_intervals (hc1.intervalIntegrable (μ := volume) 0 (e / 2))
    (hc1.intervalIntegrable (μ := volume) (e / 2) e)
  have s2 := integral_add_adjacent_intervals (i1 0 (e / 2)) (i1 (e / 2) e)
  have expand : ∫ s in (0:ℝ)..(e / 2), Ifold a g s
      = e * (e / 2) - 2 * (∫ s in (0:ℝ)..(e / 2), |P a g s|)
        - 2 * (∫ s in (0:ℝ)..(e / 2), |P a g (e - s)|)
        + (∫ s in (0:ℝ)..(e / 2), G a g s * P a g (e - s))
        + (∫ s in (0:ℝ)..(e / 2), G a g (e - s) * P a g s) := by
    simp only [Ifold, ← he]
    rw [intervalIntegral.integral_add _ (i2 _ _), intervalIntegral.integral_add _ (i1 _ _),
      intervalIntegral.integral_sub _ ((hc2.intervalIntegrable _ _).const_mul 2),
      intervalIntegral.integral_sub intervalIntegrable_const ((hc1.intervalIntegrable _ _).const_mul 2),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · ring
    · exact (intervalIntegrable_const.sub ((hc1.intervalIntegrable _ _).const_mul 2))
    · exact ((intervalIntegrable_const.sub ((hc1.intervalIntegrable _ _).const_mul 2)).sub
        ((hc2.intervalIntegrable _ _).const_mul 2))
    · exact (((intervalIntegrable_const.sub ((hc1.intervalIntegrable _ _).const_mul 2)).sub
        ((hc2.intervalIntegrable _ _).const_mul 2)).add (i1 _ _))
  rw [expand, r1, r2, ← s1, ← s2]
  ring

/-- **`Pen1` is at most the folded functional** -/
theorem Pen1_le_fold (ha : 1 ≤ a) :
    Pen1 a g ≤ (1 / a) ^ 2 / 2 + (∫ s in (0:ℝ)..(1 / a), G a g s * P a g (1 / a - s))
        - 2 * ∫ s in (0:ℝ)..(1 / a), |P a g s| := by
  have ha0 : 0 < a := by linarith
  have hh : (0:ℝ) ≤ 1 / a / 2 := by positivity
  rw [← int_Ifold g ha]
  have hac := ac_Psi g ha 0 (1 / a / 2)
  have hD := hac.intervalIntegrable_deriv
  have hFTC := hac.integral_deriv_eq_sub
  rw [Psi_zero, Psi_half, sub_zero] at hFTC
  have hPc := continuous_P g ha
  have hc3 : Continuous (fun s => P a g (1 / a - s)) := hPc.comp (continuous_const.sub continuous_id)
  have hiI : IntervalIntegrable (Ifold a g) volume 0 (1 / a / 2) := by
    unfold Ifold
    exact ((((intervalIntegrable_const.sub ((hPc.abs.intervalIntegrable _ _).const_mul 2)).sub
      ((hc3.abs.intervalIntegrable _ _).const_mul 2)).add
      ((ii_G g ha _ _).mul_continuousOn hc3.continuousOn)).add
      ((ii_Gr g ha _ _ _).mul_continuousOn hPc.continuousOn))
  have hiU : IntervalIntegrable (fun s => 2 * U a g s * (1 - G a g s * σ a g s)) volume 0 (1 / a / 2) :=
    (ii_w g ha _ _).continuousOn_mul ((continuous_U g ha).const_mul 2).continuousOn
  have hmono := intervalIntegral.integral_mono_ae_restrict hh hiU (hiI.add hD)
    ((ae_restrict_iff' measurableSet_Icc).mpr (by
      filter_upwards [deriv_Psi_ae g ha] with s hs hsI
      exact hs (by rw [uIcc_of_le hh]; exact hsI)))
  rw [intervalIntegral.integral_add hiI hD, hFTC, add_zero] at hmono
  exact hmono

/-- **the penalty inequality** `Pen1 + P3 ≤ F` for every relaxed colouring -/
theorem penLower_of_ge_one (ha : 1 ≤ a) : PenLower a := by
  intro g
  have ha0 : 0 < a := by linarith
  have hP1 := Pen1_le_fold g ha
  set e := 1 / a with he
  have he0 : 0 < e := by positivity
  have hee : e ^ 2 ≤ e := by
    have : e ≤ 1 := by rw [he]; exact div_le_one_of_le₀ ha ha0.le
    nlinarith
  have hPc := continuous_P g ha
  have hgm : ∀ x y, IntervalIntegrable (fun t => g.g0 (a * t) * P a g t) volume x y := fun x y =>
    (ii_of_bound (g.m0.comp (measurable_const_mul a)) (fun t => g.b0 (a * t)) x y).mul_continuousOn
      hPc.continuousOn
  have hiA := fun x y => (hPc.abs.intervalIntegrable (μ := volume) x y)
  -- the head `[0, ε²]`: `g0 P = |P|(1 + g0σ) − |P|`
  have hhead : (∫ t in (0:ℝ)..(e ^ 2), g.g0 (a * t) * P a g t)
      = (∫ t in (0:ℝ)..(e ^ 2), |P a g t| * (1 + g.g0 (a * t) * σ a g t))
        - ∫ t in (0:ℝ)..(e ^ 2), |P a g t| := by
    rw [← intervalIntegral.integral_sub (ii_h g ha _ _) (hiA _ _)]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    show g.g0 (a * t) * P a g t = |P a g t| * (1 + g.g0 (a * t) * σ a g t) - |P a g t|
    have : σ a g t * |P a g t| = P a g t := by
      unfold σ
      rcases lt_trichotomy (P a g t) 0 with k | k | k
      · rw [Real.sign_of_neg k, abs_of_neg k]; ring
      · rw [k]; simp
      · rw [Real.sign_of_pos k, abs_of_pos k]; ring
    rw [show g.g0 (a * t) * P a g t = g.g0 (a * t) * (σ a g t * |P a g t|) by rw [this]]; ring
  -- the tail `[ε², ε]`: `g0 P ≥ −|P|`
  have htail : -(∫ t in (e ^ 2)..e, |P a g t|) ≤ ∫ t in (e ^ 2)..e, g.g0 (a * t) * P a g t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hee (hiA _ _).neg (hgm _ _) (fun t _ => ?_)
    have h1 := abs_le.mp (g.b0 (a * t))
    have : |g.g0 (a * t) * P a g t| ≤ |P a g t| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (g.b0 _)
    linarith [neg_abs_le (g.g0 (a * t) * P a g t)]
  have hsplit := integral_add_adjacent_intervals (hgm 0 (e ^ 2)) (hgm (e ^ 2) e)
  have hsplitA := integral_add_adjacent_intervals (hiA 0 (e ^ 2)) (hiA (e ^ 2) e)
  unfold F P3
  linarith

end Rel

end Asym
