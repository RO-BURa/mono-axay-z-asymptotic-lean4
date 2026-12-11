/-
  Asym.Gap.One — the relaxed bound for `a = 1` (Schur triples `x + y = z`).
  For `a = 1`, `G = g0`, `P(t) = ∫₀ᵗ g0`, and with `c = P(1)`
        F = 1/2 + ∫₀¹ g0(s) P(1 − s) ds + c².
  At a minimiser the first-order condition reads `g0 = −sign u` with `u(x) = P(1 − x) + c`, so
  `F = 1/2 − ∫₀¹ |u|`.  The pair `u`, `v(x) = P(x) + c = u(1 − x)` solves the sign system of
  `Asym.Gap.OneSys`, which gives `|u| + |v| ≤ 3|c|` and `|c| ≤ 1/11`; with `∫|u| = ∫|v|` this is
  `F ≥ 1/2 − 3/22 = 4/11 = F*(1)`.
  Written with AI Assistant (2026-12-12).
-/
import Asym.Gap.OneSys

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym

namespace Rel

/-- **the `g0` first-order condition** holds for every `a ≥ 1` -/
theorem foc0 {a : ℝ} (ha1 : 1 ≤ a) {g : Rel} (hmin : IsMin a g) :
    ∀ᵐ x, 0 ≤ x → x ≤ 1 → d0 a g x ≠ 0 → g.g0 x = -Real.sign (d0 a g x) := by
  have ha0 : 0 < a := by linarith
  have he : 0 < 1 / a := by positivity
  have he1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha1
  have hz : BM (fun _ : ℝ => (0:ℝ)) := ⟨measurable_const, 0, fun _ => by simp⟩
  have hz_adm : ∀ u : ℝ → ℝ, (∀ x, |u x| ≤ 1) →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |u x + t * (fun _ : ℝ => (0:ℝ)) x| ≤ 1 := by
    intro u hu t _ x; simpa using hu x
  have hkc := continuous_k ha1 g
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

/-! ## `a = 1` -/

lemma G_one (g : Rel) (s : ℝ) : G 1 g s = g.g0 s := by simp [G]

lemma G_one' (g : Rel) : G 1 g = g.g0 := funext (G_one g)

lemma P_one_sub (g : Rel) (x y : ℝ) : P 1 g y - P 1 g x = ∫ s in x..y, g.g0 s := by
  rw [P_sub g le_rfl, G_one']

lemma d0_one (g : Rel) {x : ℝ} (hx1 : x ≤ 1) : d0 1 g x = P 1 g (1 - x) + P 1 g 1 := by
  unfold d0 k
  rw [if_pos (by simpa using hx1)]
  have h := P_one_sub g x 1
  simp only [div_one, one_mul]
  linarith

/-- `∫₀¹ g0·P = P(1)²/2` -/
lemma int_g0P (g : Rel) : ∫ t in (0:ℝ)..1, g.g0 t * P 1 g t = (P 1 g 1) ^ 2 / 2 := by
  have hii := ii_G g (a := 1) le_rfl 0 1
  have hAC : AbsolutelyContinuousOnInterval (P 1 g) 0 1 :=
    hii.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hp := hAC.integral_mul_deriv_eq_deriv_mul hAC
  have hd : ∀ᵐ x, x ∈ Set.uIoc (0:ℝ) 1 → deriv (P 1 g) x = g.g0 x := by
    filter_upwards [hii.ae_hasDerivAt_integral] with x hx hxI
    have h := hx (uIoc_subset_uIcc hxI) 0 (by simp)
    have e : (fun u => ∫ s in (0:ℝ)..u, G 1 g s) = P 1 g := rfl
    rw [e] at h
    rw [h.deriv, G_one]
  have h1 : ∫ x in (0:ℝ)..1, P 1 g x * deriv (P 1 g) x = ∫ x in (0:ℝ)..1, g.g0 x * P 1 g x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with x hx hxI
    rw [hx hxI]; ring
  have h2 : ∫ x in (0:ℝ)..1, deriv (P 1 g) x * P 1 g x = ∫ x in (0:ℝ)..1, g.g0 x * P 1 g x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with x hx hxI
    rw [hx hxI]
  rw [h1, h2, P_zero] at hp
  linarith

lemma F_one (g : Rel) :
    F 1 g = 1 / 2 + (∫ s in (0:ℝ)..1, g.g0 s * P 1 g (1 - s)) + (P 1 g 1) ^ 2 := by
  unfold F
  simp only [div_one, one_pow, one_mul, G_one]
  rw [int_g0P]
  ring

/-- **the relaxed bound at a minimiser for `a = 1`** -/
theorem one_min (g : Rel) (hmin : IsMin 1 g) : 4 / 11 ≤ F 1 g := by
  set c := P 1 g 1 with hc
  have hfoc := foc0 le_rfl hmin
  have hPc := continuous_P g (a := 1) le_rfl
  have hP0 : P 1 g 0 = 0 := P_zero (a := 1) g
  set u : ℝ → ℝ := fun x => P 1 g (1 - x) + c with hu
  set v : ℝ → ℝ := fun x => P 1 g x + c with hv
  have hdu : ∀ x, 0 ≤ x → x ≤ 1 → d0 1 g x = u x := fun x _ hx1 => d0_one g hx1
  have hrefl := (volume.measurePreserving_sub_left (1:ℝ)).quasiMeasurePreserving.ae hfoc
  have hgu : ∀ᵐ x, 0 ≤ x → x ≤ 1 → g.g0 x * u x = -|u x| := by
    filter_upwards [hfoc] with x hx h0 h1
    rcases lt_trichotomy (u x) 0 with h | h | h
    · rw [hx h0 h1 (by rw [hdu x h0 h1]; exact h.ne), hdu x h0 h1, Real.sign_of_neg h,
        abs_of_neg h]; ring
    · rw [h]; simp
    · rw [hx h0 h1 (by rw [hdu x h0 h1]; exact h.ne'), hdu x h0 h1, Real.sign_of_pos h,
        abs_of_pos h]; ring
  have S : One.Sys u v (fun t => -g.g0 (1 - t)) g.g0 := by
    refine ⟨(hPc.comp (continuous_const.sub continuous_id)).add continuous_const,
      hPc.add continuous_const, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y _ _ _
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left
        (fun s => g.g0 s) 1, ← P_one_sub g]
      simp only [hu]; ring
    · intro x y _ _ _
      rw [← P_one_sub g]; simp only [hv]; ring
    · filter_upwards [hrefl] with t ht hmem hpos
      have h0 : 0 ≤ 1 - t := by linarith [hmem.2]
      have h1 : 1 - t ≤ 1 := by linarith [hmem.1]
      have hd : d0 1 g (1 - t) = v t := by
        rw [d0_one g h1, sub_sub_cancel]
      rw [ht h0 h1 (by rw [hd]; exact hpos.ne'), hd, Real.sign_of_pos hpos]; ring
    · filter_upwards [hrefl] with t ht hmem hneg
      have h0 : 0 ≤ 1 - t := by linarith [hmem.2]
      have h1 : 1 - t ≤ 1 := by linarith [hmem.1]
      have hd : d0 1 g (1 - t) = v t := by
        rw [d0_one g h1, sub_sub_cancel]
      rw [ht h0 h1 (by rw [hd]; exact hneg.ne), hd, Real.sign_of_neg hneg]; ring
    · filter_upwards [hfoc] with t ht hmem hpos
      rw [ht hmem.1 hmem.2 (by rw [hdu t hmem.1 hmem.2]; exact hpos.ne'), hdu t hmem.1 hmem.2,
        Real.sign_of_pos hpos]
    · filter_upwards [hfoc] with t ht hmem hneg
      rw [ht hmem.1 hmem.2 (by rw [hdu t hmem.1 hmem.2]; exact hneg.ne), hdu t hmem.1 hmem.2,
        Real.sign_of_neg hneg]; ring
  have hu0 : u 0 = 2 * c := by simp only [hu, sub_zero]; ring
  have hv0 : v 0 = c := by simp only [hv, hP0, zero_add]
  have hu1 : u 1 = c := by simp only [hu, sub_self, hP0, zero_add]
  have hv1 : v 1 = 2 * c := by simp only [hv]; ring
  -- `|c| ≤ 1/11`
  have hc11 : |c| ≤ 1 / 11 := by
    rcases lt_trichotomy c 0 with h | h | h
    · have := One.traj S.rot.rot (c := -c) (by linarith) (by simp only [hu0]; ring)
        (by simp only [hv0]) (by simp only [hu1]) (by simp only [hv1]; ring)
      rw [abs_of_neg h]; linarith
    · rw [h]; norm_num
    · have := One.traj S h hu0 hv0 hu1 hv1
      rw [abs_of_pos h]; linarith
  -- `|u| + |v| ≤ 3|c|`
  have hH : ∀ x ∈ Icc (0:ℝ) 1, |u x| + |v x| ≤ 3 * |c| := by
    intro x hx
    have := One.H_le S hx.1 hx.2
    rw [hu1, hv1, abs_mul, abs_two] at this; linarith
  have hcu : Continuous (fun x => |u x|) := continuous_abs.comp S.cu
  have hcv : Continuous (fun x => |v x|) := continuous_abs.comp S.cv
  have hsym : ∫ x in (0:ℝ)..1, |u x| = ∫ x in (0:ℝ)..1, |v x| := by
    have := intervalIntegral.integral_comp_sub_left (fun x => |v x|) (a := (0:ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self] at this
    rw [← this]
  have hsum : (∫ x in (0:ℝ)..1, |u x|) + ∫ x in (0:ℝ)..1, |v x| ≤ 3 * |c| := by
    rw [← intervalIntegral.integral_add (hcu.intervalIntegrable _ _) (hcv.intervalIntegrable _ _)]
    have := intervalIntegral.integral_mono_on (zero_le_one' ℝ)
      ((hcu.add hcv).intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume) (c := 3 * |c|)) hH
    simpa using this
  -- `F = 1/2 − ∫|u|`
  have hg0i : IntervalIntegrable g.g0 volume 0 1 := ii_of_bound g.m0 g.b0 0 1
  have hgPi : IntervalIntegrable (fun s => g.g0 s * P 1 g (1 - s)) volume 0 1 :=
    Rel.ii_mulC (fun u v => ii_of_bound g.m0 g.b0 u v)
      (hPc.comp (continuous_const.sub continuous_id)) 0 1
  have hgu_int : ∫ s in (0:ℝ)..1, g.g0 s * u s = -∫ s in (0:ℝ)..1, |u s| := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hgu] with x hx hxI
    rw [uIoc_of_le zero_le_one] at hxI
    exact hx hxI.1.le hxI.2
  have hsplit : ∫ s in (0:ℝ)..1, g.g0 s * u s
      = (∫ s in (0:ℝ)..1, g.g0 s * P 1 g (1 - s)) + c * c := by
    have e : (fun s => g.g0 s * u s) = fun s => g.g0 s * P 1 g (1 - s) + c * g.g0 s := by
      funext s; simp only [hu]; ring
    rw [e, intervalIntegral.integral_add hgPi (hg0i.const_mul c),
      intervalIntegral.integral_const_mul, ← P_one_sub g, hP0, sub_zero]
  rw [F_one]
  have habs : 0 ≤ |c| := abs_nonneg c
  nlinarith [sq_abs c]

/-- **the relaxed bound for `a = 1`** -/
theorem relBound_one : RelBound 1 := by
  intro g'
  obtain ⟨m, hm⟩ := exists_isMin (a := 1) le_rfl
  have h := one_min m hm
  have e : Fst 1 = 4 / 11 := by unfold Fst Dg; norm_num
  rw [e]; exact h.trans (hm g')

end Rel

/-- **the discrete lower bound for `a = 1`**: `M₁(n) ≥ n²/11 − 4n` -/
theorem Mmin_lower_one (n : ℕ) : (n:ℝ) ^ 2 / 11 - 4 * n ≤ Mmin 1 n := by
  have H : ContBound ((1:ℕ):ℝ) := by
    rw [Nat.cast_one]; exact contBound_of_relBound le_rfl Rel.relBound_one
  have h := Mmin_lower_of_cont le_rfl H n
  have e : ((1:ℕ):ℝ) ^ 3 * Dg ((1:ℕ):ℝ) = 11 := by unfold Dg; norm_num
  rw [e] at h; exact h

end Asym
