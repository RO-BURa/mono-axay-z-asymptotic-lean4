/-
  Asym.Gap.LemmaA — Lemma A of proof_a5_127_v2.md §3 (report §8.15):
  switching g1 to +1 on (Y, ε] does not increase F, when the tail of g0 is −1 there.
  General tools: Lipschitz primitives, ∫₀ᶜ(∫₀ᵗ f) = ∫₀ᶜ (c − s) f(s), and the convolution symmetry
  ∫₀ᶜ f₁(s) F₂(c − s) ds = ∫₀ᶜ f₂(s) F₁(c − s) ds.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.Pair
import Mathlib.MeasureTheory.Group.Prod

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym

/-- the primitive of a bounded function is Lipschitz -/
lemma prim_lip {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hC0 : 0 ≤ C) :
    LipschitzWith (Real.toNNReal C) (fun t => ∫ s in (0:ℝ)..t, f s) := by
  refine LipschitzWith.of_dist_le_mul (fun u v => ?_)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hC0]
  have hi := fun u v => ii_of_bound hm hC u v
  rw [integral_interval_sub_left (hi 0 u) (hi 0 v)]
  have := norm_integral_le_of_norm_le_const (a := v) (b := u) (C := C) (f := f)
    (fun x _ => by simpa [Real.norm_eq_abs] using hC x)
  simpa [Real.norm_eq_abs] using this

/-- `∫₀ᶜ (∫₀ᵗ f) dt = ∫₀ᶜ (c − s) f(s) ds` -/
lemma int_prim {f : ℝ → ℝ} (hf : ∀ u v, IntervalIntegrable f volume u v) (T : ℝ) :
    ∫ t in (0:ℝ)..T, (∫ s in (0:ℝ)..t, f s) = ∫ s in (0:ℝ)..T, (T - s) * f s := by
  have hAC : AbsolutelyContinuousOnInterval (fun t => ∫ s in (0:ℝ)..t, f s) 0 T :=
    (hf 0 T).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hlip : LipschitzWith 1 (fun t : ℝ => t - T) :=
    LipschitzWith.of_dist_le_mul (fun u v => by simp [Real.dist_eq])
  have gAC : AbsolutelyContinuousOnInterval (fun t : ℝ => t - T) 0 T :=
    hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hp := hAC.integral_mul_deriv_eq_deriv_mul gAC
  have hd : ∀ x, deriv (fun t : ℝ => t - T) x = 1 := fun x => by simp
  simp only [hd, mul_one, integral_same, zero_mul, sub_self, mul_zero, sub_zero, zero_sub] at hp
  rw [hp]
  have hcongr : ∫ x in (0:ℝ)..T, deriv (fun t => ∫ s in (0:ℝ)..t, f s) x * (x - T)
      = ∫ x in (0:ℝ)..T, -((T - x) * f x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hf 0 T).ae_hasDerivAt_integral] with x hx hxI
    have hxI' : x ∈ uIcc 0 T := uIoc_subset_uIcc hxI
    rw [(hx hxI' 0 (by simp)).deriv]; ring
  rw [hcongr, intervalIntegral.integral_neg, neg_neg]

/-- convolution symmetry -/
lemma conv_symm {f1 f2 : ℝ → ℝ} (hm1 : Measurable f1) (hm2 : Measurable f2) {C : ℝ} (hC0 : 0 ≤ C)
    (hb1 : ∀ x, |f1 x| ≤ C) (hb2 : ∀ x, |f2 x| ≤ C) {c : ℝ} (hc : 0 ≤ c) :
    ∫ s in (0:ℝ)..c, f1 s * (∫ r in (0:ℝ)..(c - s), f2 r)
      = ∫ s in (0:ℝ)..c, f2 s * (∫ r in (0:ℝ)..(c - s), f1 r) := by
  have hi1 := fun u v => ii_of_bound hm1 hb1 u v
  have hi2 := fun u v => ii_of_bound hm2 hb2 u v
  set F1 : ℝ → ℝ := fun t => ∫ r in (0:ℝ)..t, f1 r with hF1
  set F2 : ℝ → ℝ := fun t => ∫ r in (0:ℝ)..t, f2 r with hF2
  have hL2 : LipschitzWith (Real.toNNReal C) F2 := prim_lip hm2 hb2 hC0
  have hAC1 : AbsolutelyContinuousOnInterval F1 0 c :=
    (hi1 0 c).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hφlip : LipschitzWith (Real.toNNReal C) (fun s => F2 (c - s)) := by
    refine LipschitzWith.of_dist_le_mul (fun u v => ?_)
    have := hL2.dist_le_mul (c - u) (c - v)
    rw [Real.dist_eq, Real.dist_eq] at this ⊢
    rwa [show (c - u) - (c - v) = -(u - v) by ring, abs_neg] at this
  have hAC2 : AbsolutelyContinuousOnInterval (fun s => F2 (c - s)) 0 c :=
    hφlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hp := hAC1.integral_mul_deriv_eq_deriv_mul hAC2
  have hF10 : F1 0 = 0 := by simp [hF1]
  have hF20 : F2 (c - c) = 0 := by simp [hF2]
  rw [hF10, hF20, mul_zero, zero_mul, sub_zero, zero_sub] at hp
  have hd1 : ∫ x in (0:ℝ)..c, deriv F1 x * F2 (c - x) = ∫ x in (0:ℝ)..c, f1 x * F2 (c - x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hi1 0 c).ae_hasDerivAt_integral] with x hx hxI
    rw [(hx (uIoc_subset_uIcc hxI) 0 (by simp)).deriv]
  have hae2 := (hi2 0 c).ae_hasDerivAt_integral
  have hae2' : ∀ᵐ s, (c - s) ∈ uIcc 0 c → ∀ d ∈ uIcc 0 c,
      HasDerivAt (fun x => ∫ r in d..x, f2 r) (f2 (c - s)) (c - s) :=
    (quasiMeasurePreserving_sub_left (volume : Measure ℝ) c).tendsto_ae.eventually hae2
  have hd2 : ∫ x in (0:ℝ)..c, F1 x * deriv (fun s => F2 (c - s)) x
      = ∫ x in (0:ℝ)..c, -(F1 x * f2 (c - x)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae2'] with s hs hsI
    rw [uIoc_of_le hc] at hsI
    have hcs : c - s ∈ uIcc 0 c := by
      rw [uIcc_of_le hc]; exact ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
    have h1 : HasDerivAt F2 (f2 (c - s)) (c - s) := hs hcs 0 (by simp)
    have h2 : HasDerivAt (fun s => F2 (c - s)) (f2 (c - s) * (-1)) s :=
      h1.comp s ((hasDerivAt_id s).const_sub c)
    rw [h2.deriv]; ring
  rw [hd1, hd2, intervalIntegral.integral_neg] at hp
  -- `∫ f1·F2(c − ·) = ∫ F1·f2(c − ·)`, then reflect
  have hrefl := intervalIntegral.integral_comp_sub_left (a := 0) (b := c)
    (fun x => f2 x * F1 (c - x)) c
  simp only [sub_sub_cancel, sub_self, sub_zero] at hrefl
  show ∫ s in (0:ℝ)..c, f1 s * F2 (c - s) = ∫ s in (0:ℝ)..c, f2 s * F1 (c - s)
  rw [← hrefl]
  have : ∫ x in (0:ℝ)..c, f1 x * F2 (c - x) = ∫ x in (0:ℝ)..c, F1 x * f2 (c - x) := by linarith
  rw [this]
  exact integral_congr (fun x _ => by ring)

namespace Rel

/-- `g1 := +1` on `(Y, E]` -/
def setG1 (g : Rel) (Y E : ℝ) : Rel where
  g0 := g.g0
  g1 := fun x => if x ∈ Ioc Y E then 1 else g.g1 x
  m0 := g.m0
  m1 := Measurable.ite measurableSet_Ioc measurable_const g.m1
  b0 := g.b0
  b1 := fun x => by
    split_ifs
    · norm_num
    · exact g.b1 x

variable {a : ℝ} (g : Rel)

lemma setG1_g0 (Y E : ℝ) : (g.setG1 Y E).g0 = g.g0 := rfl

lemma ii_mulC {f h : ℝ → ℝ} (hf : ∀ u v, IntervalIntegrable f volume u v) (hh : Continuous h)
    (u v : ℝ) : IntervalIntegrable (fun x => f x * h x) volume u v :=
  (hf u v).mul_continuousOn hh.continuousOn

/-- **Lemma A.** If `g0(a t) = −1` on `(Y, 1/a]`, then switching `g1` to `+1` on `(Y, 1/a]`
does not increase `F`. -/
theorem lemmaA (ha : 1 ≤ a) (Y : ℝ) (hg0 : ∀ᵐ t, Y < t → t ≤ 1 / a → g.g0 (a * t) = -1) :
    F a (g.setG1 Y (1 / a)) ≤ F a g := by
  set g' := g.setG1 Y (1 / a) with hg'
  set E := 1 / a with hEdef
  have ha0 : 0 < a := by linarith
  have hE : 0 ≤ E := by positivity
  set δ : ℝ → ℝ := fun s => G a g' s - G a g s with hδ
  have hδm : Measurable δ := (G_meas g').sub (G_meas g)
  have hδb : ∀ x, |δ x| ≤ 2 := fun x => by
    have h1 := G_abs g' ha x; have h2 := G_abs g ha x
    calc |δ x| ≤ |G a g' x| + |G a g x| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hδi := fun u v => ii_of_bound hδm hδb u v
  have hGi := fun u v => ii_G g ha u v
  have hG'i := fun u v => ii_G g' ha u v
  have hδ0 : ∀ s, 0 ≤ δ s := fun s => by
    simp only [hδ, G, hg', setG1]
    have hb := abs_le.mp (g.b1 s)
    have h1a : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
    split_ifs
    · nlinarith
    · simp
  have hδY : ∀ s, s ≤ Y → δ s = 0 := fun s hs => by
    simp only [hδ, G, hg', setG1]
    rw [if_neg (fun h => by linarith [h.1])]; ring
  set D : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, δ s with hD
  have hDP : ∀ t, D t = P a g' t - P a g t := fun t => by
    simp only [hD, hδ, P]; exact intervalIntegral.integral_sub (hG'i 0 t) (hGi 0 t)
  have hDc : Continuous D := by
    have : D = fun t => P a g' t - P a g t := funext hDP
    rw [this]; exact (continuous_P g' ha).sub (continuous_P g ha)
  have hD0 : ∀ t, 0 ≤ t → 0 ≤ D t := fun t ht =>
    intervalIntegral.integral_nonneg ht (fun s _ => hδ0 s)
  have hDY : ∀ t, 0 ≤ t → t ≤ Y → D t = 0 := fun t ht htY => by
    simp only [hD]
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun s hs => by
      rw [uIcc_of_le ht] at hs; exact hδY s (hs.2.trans htY))]
    simp
  -- continuity of the shifted functions
  have cP : Continuous (fun s => P a g (E - s)) := (continuous_P g ha).comp (continuous_sub_left E)
  have cP' : Continuous (fun s => P a g' (E - s)) :=
    (continuous_P g' ha).comp (continuous_sub_left E)
  have cD : Continuous (fun s => D (E - s)) := hDc.comp (continuous_sub_left E)
  have hg0i : ∀ u v, IntervalIntegrable (fun t => g.g0 (a * t)) volume u v :=
    fun u v => ii_of_bound (g.m0.comp (measurable_const_mul a)) (fun x => g.b0 _) u v
  -- quadratic part
  have q1 : (∫ s in (0:ℝ)..E, G a g' s * P a g' (E - s)) - ∫ s in (0:ℝ)..E, G a g s * P a g (E - s)
      = (∫ s in (0:ℝ)..E, δ s * P a g' (E - s)) + ∫ s in (0:ℝ)..E, G a g s * D (E - s) := by
    rw [← intervalIntegral.integral_sub (ii_mulC hG'i cP' 0 E) (ii_mulC hGi cP 0 E),
      ← intervalIntegral.integral_add (ii_mulC hδi cP' 0 E) (ii_mulC hGi cD 0 E)]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [hδ, hDP]; ring
  have q2 : (∫ s in (0:ℝ)..E, G a g s * D (E - s)) = ∫ s in (0:ℝ)..E, δ s * P a g (E - s) :=
    conv_symm (G_meas g) hδm (by norm_num : (0:ℝ) ≤ 2)
      (fun x => (G_abs g ha x).trans (by norm_num)) hδb hE
  have q3 : (∫ s in (0:ℝ)..E, δ s * P a g (E - s))
      = (∫ s in (0:ℝ)..E, δ s * P a g' (E - s)) - ∫ s in (0:ℝ)..E, δ s * D (E - s) := by
    rw [← intervalIntegral.integral_sub (ii_mulC hδi cP' 0 E) (ii_mulC hδi cD 0 E)]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [hDP]; ring
  -- linear part
  have l1 : (∫ t in (0:ℝ)..E, g'.g0 (a * t) * P a g' t) - ∫ t in (0:ℝ)..E, g.g0 (a * t) * P a g t
      = -∫ t in (0:ℝ)..E, D t := by
    rw [setG1_g0, ← intervalIntegral.integral_sub (ii_mulC hg0i (continuous_P g' ha) 0 E)
      (ii_mulC hg0i (continuous_P g ha) 0 E), ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hg0] with t hgt ht
    rw [uIoc_of_le hE] at ht
    show g.g0 (a * t) * P a g' t - g.g0 (a * t) * P a g t = -D t
    rw [← mul_sub, ← hDP]
    rcases le_or_gt t Y with htY | htY
    · rw [hDY t ht.1.le htY]; simp
    · rw [hgt htY ht.2]; ring
  have l2 : (∫ t in (0:ℝ)..E, D t) = ∫ s in (0:ℝ)..E, (E - s) * δ s := int_prim hδi E
  -- assemble
  have hdiff : F a g - F a g' = ∫ s in (0:ℝ)..E,
      δ s * (2 * (E - s) + D (E - s) - 2 * P a g' (E - s)) := by
    have hsplit : (∫ s in (0:ℝ)..E, δ s * (2 * (E - s) + D (E - s) - 2 * P a g' (E - s)))
        = 2 * (∫ s in (0:ℝ)..E, (E - s) * δ s) + (∫ s in (0:ℝ)..E, δ s * D (E - s))
          - 2 * ∫ s in (0:ℝ)..E, δ s * P a g' (E - s) := by
      have i1 : IntervalIntegrable (fun s => (E - s) * δ s) volume 0 E :=
        (hδi 0 E).continuousOn_mul (continuous_const.sub continuous_id).continuousOn
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (i1.const_mul 2) (ii_mulC hδi cD 0 E),
        ← intervalIntegral.integral_sub ((i1.const_mul 2).add (ii_mulC hδi cD 0 E))
          ((ii_mulC hδi cP' 0 E).const_mul 2)]
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      ring
    rw [hsplit]
    simp only [F]
    rw [← hEdef]
    linarith [q1, q2, q3, l1, l2]
  have hnn : 0 ≤ F a g - F a g' := by
    rw [hdiff]
    refine intervalIntegral.integral_nonneg hE (fun s hs => ?_)
    have hs0 : 0 ≤ E - s := by linarith [hs.2]
    have hP'le : P a g' (E - s) ≤ E - s := by
      have := P_lip g' ha 0 (E - s)
      rw [P_zero, sub_zero, sub_zero, abs_of_nonneg hs0] at this
      exact (le_abs_self _).trans this
    exact mul_nonneg (hδ0 s) (by linarith [hD0 (E - s) hs0])
  linarith

end Rel

end Asym
