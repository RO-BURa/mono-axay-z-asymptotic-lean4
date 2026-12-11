/-
  Asym.Gap.LemmaB — Lemma B of proof_a5_127_v2.md §3 (report §8.15):
  comparison with the colouring whose `g0` is `+1` on `(Y, ε]`.
  F(g) ≥ F(g_b) − 2∫₀^ε δ(s) (P(s/a) − Δ₀(ε − s))₊ ds,  δ = G_b − G,  Δ₀(z) = z − P_b(z).
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.LemmaA

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym
namespace Rel

/-- `g0 := +1` on `(Y, E]` -/
def setG0 (g : Rel) (Y E : ℝ) : Rel where
  g0 := fun x => if x ∈ Ioc Y E then 1 else g.g0 x
  g1 := g.g1
  m0 := Measurable.ite measurableSet_Ioc measurable_const g.m0
  m1 := g.m1
  b0 := fun x => by
    split_ifs
    · norm_num
    · exact g.b0 x
  b1 := g.b1

variable {a : ℝ} (g : Rel)

lemma setG0_g1 (Y E : ℝ) : (g.setG0 Y E).g1 = g.g1 := rfl

lemma setG0_G_of_not (Y E : ℝ) {s : ℝ} (hs : s ∉ Ioc Y E) : G a (g.setG0 Y E) s = G a g s := by
  simp only [G, setG0, if_neg hs]

lemma setG0_P_of_le (ha : 1 ≤ a) (Y E : ℝ) {t : ℝ} (ht : 0 ≤ t) (htY : t ≤ Y) :
    P a (g.setG0 Y E) t = P a g t := by
  simp only [P]
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [uIcc_of_le ht] at hs
  exact setG0_G_of_not g Y E (fun h => by linarith [h.1, hs.2])

/-- **Lemma B** (one-sided form). -/
theorem lemmaB (ha : 1 ≤ a) {Y : ℝ} (hY : (1 / a) ^ 2 ≤ Y)
    (hg0 : ∀ᵐ t, Y < t → t ≤ 1 / a → g.g0 (a * t) = -1) :
    F a (g.setG0 Y (1 / a)) - 2 * ∫ s in (0:ℝ)..(1 / a),
      (G a (g.setG0 Y (1 / a)) s - G a g s) *
        max (P a g (s / a) - ((1 / a - s) - P a (g.setG0 Y (1 / a)) (1 / a - s))) 0
      ≤ F a g := by
  set gb := g.setG0 Y (1 / a) with hgb
  set E := 1 / a with hEdef
  have ha0 : 0 < a := by linarith
  have hE : 0 ≤ E := by positivity
  have haE : a * E = 1 := by rw [hEdef]; field_simp
  set δ : ℝ → ℝ := fun s => G a gb s - G a g s with hδ
  have hδm : Measurable δ := (G_meas gb).sub (G_meas g)
  have hδb : ∀ x, |δ x| ≤ 2 := fun x => by
    have h1 := G_abs gb ha x; have h2 := G_abs g ha x
    calc |δ x| ≤ |G a gb x| + |G a g x| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hδi := fun u v => ii_of_bound hδm hδb u v
  have hGi := fun u v => ii_G g ha u v
  have hGbi := fun u v => ii_G gb ha u v
  have hδa : ∀ x, gb.g0 x - g.g0 x = a * δ x := fun x => by
    simp only [hδ, G, hgb, setG0]; field_simp; ring
  have hδ0 : ∀ s, 0 ≤ δ s := fun s => by
    have hb := abs_le.mp (g.b0 s)
    have h := hδa s
    simp only [hgb, setG0] at h
    split_ifs at h
    · nlinarith
    · nlinarith
  have hδout : ∀ s, s ∉ Ioc Y E → δ s = 0 := fun s hs => by
    simp only [hδ]; rw [setG0_G_of_not g Y E hs]; ring
  set D : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, δ s with hD
  have hDP : ∀ t, D t = P a gb t - P a g t := fun t => by
    simp only [hD, hδ, P]; exact intervalIntegral.integral_sub (hGbi 0 t) (hGi 0 t)
  have hDc : Continuous D := by
    have : D = fun t => P a gb t - P a g t := funext hDP
    rw [this]; exact (continuous_P gb ha).sub (continuous_P g ha)
  have hD0 : ∀ t, 0 ≤ t → 0 ≤ D t := fun t ht =>
    intervalIntegral.integral_nonneg ht (fun s _ => hδ0 s)
  have hDY : ∀ t, 0 ≤ t → t ≤ Y → D t = 0 := fun t ht htY => by
    rw [hDP, setG0_P_of_le g ha Y E ht htY]; ring
  have cP : Continuous (fun s => P a g (E - s)) := (continuous_P g ha).comp (continuous_sub_left E)
  have cPb : Continuous (fun s => P a gb (E - s)) :=
    (continuous_P gb ha).comp (continuous_sub_left E)
  have cD : Continuous (fun s => D (E - s)) := hDc.comp (continuous_sub_left E)
  have cPa : Continuous (fun s => P a g (s / a)) :=
    (continuous_P g ha).comp (continuous_id.div_const a)
  have hg0i : ∀ (h : Rel) u v, IntervalIntegrable (fun t => h.g0 (a * t)) volume u v :=
    fun h u v => ii_of_bound (h.m0.comp (measurable_const_mul a)) (fun x => h.b0 _) u v
  -- quadratic part
  have q1 : (∫ s in (0:ℝ)..E, G a gb s * P a gb (E - s)) - ∫ s in (0:ℝ)..E, G a g s * P a g (E - s)
      = (∫ s in (0:ℝ)..E, δ s * P a gb (E - s)) + ∫ s in (0:ℝ)..E, G a g s * D (E - s) := by
    rw [← intervalIntegral.integral_sub (ii_mulC hGbi cPb 0 E) (ii_mulC hGi cP 0 E),
      ← intervalIntegral.integral_add (ii_mulC hδi cPb 0 E) (ii_mulC hGi cD 0 E)]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [hδ, hDP]; ring
  have q2 : (∫ s in (0:ℝ)..E, G a g s * D (E - s)) = ∫ s in (0:ℝ)..E, δ s * P a g (E - s) :=
    conv_symm (G_meas g) hδm (by norm_num : (0:ℝ) ≤ 2)
      (fun x => (G_abs g ha x).trans (by norm_num)) hδb hE
  have q3 : (∫ s in (0:ℝ)..E, δ s * P a g (E - s))
      = (∫ s in (0:ℝ)..E, δ s * P a gb (E - s)) - ∫ s in (0:ℝ)..E, δ s * D (E - s) := by
    rw [← intervalIntegral.integral_sub (ii_mulC hδi cPb 0 E) (ii_mulC hδi cD 0 E)]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [hDP]; ring
  -- linear part
  have l1 : (∫ t in (0:ℝ)..E, gb.g0 (a * t) * P a gb t) - ∫ t in (0:ℝ)..E, g.g0 (a * t) * P a g t
      = (∫ t in (0:ℝ)..E, a * (δ (a * t) * P a g (a * t / a))) - ∫ t in (0:ℝ)..E, D t := by
    rw [← intervalIntegral.integral_sub (ii_mulC (hg0i gb) (continuous_P gb ha) 0 E)
      (ii_mulC (hg0i g) (continuous_P g ha) 0 E)]
    have i1 : IntervalIntegrable (fun t => a * (δ (a * t) * P a g (a * t / a))) volume 0 E := by
      have : (fun t => a * (δ (a * t) * P a g (a * t / a)))
          = fun t => (a * δ (a * t)) * P a g t := by
        funext t; rw [mul_div_cancel_left₀ _ ha0.ne']; ring
      rw [this]
      exact ii_mulC (fun u v => (ii_of_bound (hδm.comp (measurable_const_mul a)) (fun x => hδb _)
        u v).const_mul a) (continuous_P g ha) 0 E
    rw [← intervalIntegral.integral_sub i1 (hDc.intervalIntegrable 0 E)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hg0] with t hgt ht
    rw [uIoc_of_le hE] at ht
    show gb.g0 (a * t) * P a gb t - g.g0 (a * t) * P a g t
      = a * (δ (a * t) * P a g (a * t / a)) - D t
    rw [mul_div_cancel_left₀ _ ha0.ne', show P a gb t = P a g t + D t by rw [hDP]; ring]
    have key : gb.g0 (a * t) * D t = -D t := by
      rcases le_or_gt t Y with htY | htY
      · rw [hDY t ht.1.le htY]; simp
      · have hat : E < a * t := by
          have : a * Y < a * t := mul_lt_mul_of_pos_left htY ha0
          have : E ≤ a * Y := by
            have h2 : a * (1 / a) ^ 2 = E := by rw [hEdef]; field_simp
            rw [← h2]; exact mul_le_mul_of_nonneg_left hY ha0.le
          linarith
        have : gb.g0 (a * t) = g.g0 (a * t) := by
          simp only [hgb, setG0]; rw [if_neg (fun h => by linarith [h.2])]
        rw [this, hgt htY ht.2]; ring
    have h2 := hδa (a * t)
    linear_combination key + P a g t * h2
  -- substitution x = a t
  have l2 : (∫ t in (0:ℝ)..E, a * (δ (a * t) * P a g (a * t / a)))
      = ∫ x in (0:ℝ)..E, δ x * P a g (x / a) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => δ x * P a g (x / a)) ha0.ne', smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul, mul_zero, haE]
    have hEle : E ≤ 1 := by rw [hEdef, div_le_one ha0]; exact ha
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := E) (ii_mulC hδi cPa 0 E)
      (ii_mulC hδi cPa E 1)]
    have : (∫ x in E..1, δ x * P a g (x / a)) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
      · simp
      · refine Filter.Eventually.of_forall (fun x hx => ?_)
        rw [uIoc_of_le hEle] at hx
        rw [hδout x (fun h => by linarith [h.2, hx.1])]; simp
    rw [this, add_zero]
  have l3 : (∫ t in (0:ℝ)..E, D t) = ∫ s in (0:ℝ)..E, (E - s) * δ s := int_prim hδi E
  -- assemble: F g = F gb + ∫ δ [2(E−s) − 2Pb(E−s) + D(E−s) − 2P(s/a)]
  have i1 : IntervalIntegrable (fun s => (E - s) * δ s) volume 0 E :=
    (hδi 0 E).continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  have hdiff : F a g - F a gb = ∫ s in (0:ℝ)..E,
      δ s * (2 * (E - s) - 2 * P a gb (E - s) + D (E - s) - 2 * P a g (s / a)) := by
    have hsplit : (∫ s in (0:ℝ)..E,
        δ s * (2 * (E - s) - 2 * P a gb (E - s) + D (E - s) - 2 * P a g (s / a)))
        = 2 * (∫ s in (0:ℝ)..E, (E - s) * δ s) - 2 * (∫ s in (0:ℝ)..E, δ s * P a gb (E - s))
          + (∫ s in (0:ℝ)..E, δ s * D (E - s)) - 2 * ∫ s in (0:ℝ)..E, δ s * P a g (s / a) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (i1.const_mul 2) ((ii_mulC hδi cPb 0 E).const_mul 2),
        ← intervalIntegral.integral_add ((i1.const_mul 2).sub ((ii_mulC hδi cPb 0 E).const_mul 2))
          (ii_mulC hδi cD 0 E),
        ← intervalIntegral.integral_sub (((i1.const_mul 2).sub
          ((ii_mulC hδi cPb 0 E).const_mul 2)).add (ii_mulC hδi cD 0 E))
          ((ii_mulC hδi cPa 0 E).const_mul 2)]
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      ring
    rw [hsplit]
    simp only [F]
    rw [← hEdef]
    linarith [q1, q2, q3, l1, l2, l3]
  -- lower bound of the integrand
  have hcp : Continuous (fun s => max (P a g (s / a) - ((E - s) - P a gb (E - s))) 0) :=
    (cPa.sub ((continuous_const.sub continuous_id).sub cPb)).max continuous_const
  have hge : (∫ s in (0:ℝ)..E,
      δ s * (2 * (E - s) - 2 * P a gb (E - s) + D (E - s) - 2 * P a g (s / a)))
      ≥ ∫ s in (0:ℝ)..E, -(2 * (δ s * max (P a g (s / a) - ((E - s) - P a gb (E - s))) 0)) := by
    refine intervalIntegral.integral_mono_on hE ((ii_mulC hδi hcp 0 E).const_mul 2).neg
      (ii_mulC hδi ((((continuous_const.mul (continuous_sub_left E)).sub
        (continuous_const.mul cPb)).add cD).sub (continuous_const.mul cPa)) 0 E)
      (fun s hs => ?_)
    have hs0 : 0 ≤ E - s := by linarith [hs.2]
    have hm := le_max_left (P a g (s / a) - ((E - s) - P a gb (E - s))) 0
    have := hD0 (E - s) hs0
    nlinarith [hδ0 s]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hge
  linarith

lemma setG0_G_one {Y E : ℝ} (hg1 : ∀ s, Y < s → s ≤ E → g.g1 s = 1) {s : ℝ} (hs : s ∈ Ioc Y E) :
    G a (g.setG0 Y E) s = 1 := by
  have ha : a ≠ 0 ∨ a = 0 := by tauto
  simp only [G, setG0, if_pos hs, hg1 s hs.1 hs.2]; ring

lemma setG0_P_lin (ha : 1 ≤ a) {Y E : ℝ} (hg1 : ∀ s, Y < s → s ≤ E → g.g1 s = 1)
    {z : ℝ} (hYz : Y ≤ z) (hzE : z ≤ E) :
    P a (g.setG0 Y E) z = P a (g.setG0 Y E) Y + (z - Y) := by
  rw [← sub_eq_iff_eq_add', P_sub _ ha]
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (1:ℝ))]
  · simp
  · refine Filter.Eventually.of_forall (fun s hs => ?_)
    rw [uIoc_of_le hYz] at hs
    exact setG0_G_one g hg1 ⟨hs.1, hs.2.trans hzE⟩

lemma sign_absP (p : ℝ) : |p| * (1 + Real.sign p) = 2 * max p 0 := by
  rcases lt_trichotomy p 0 with h | h | h
  · rw [Real.sign_of_neg h, max_eq_right h.le]; ring
  · subst h; simp
  · rw [Real.sign_of_pos h, max_eq_left h.le, abs_of_pos h]; ring

lemma max_sub_max {p d : ℝ} (hd : 0 ≤ d) : max p 0 - max (p - d) 0 = min (max p 0) d := by
  rcases le_total p 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith : p - d ≤ 0), min_eq_left hd]; ring
  · rw [max_eq_left h]
    rcases le_total p d with h2 | h2
    · rw [max_eq_right (by linarith : p - d ≤ 0), min_eq_left h2]; ring
    · rw [max_eq_left (by linarith : 0 ≤ p - d), min_eq_right h2]; ring

/-- **Φ_Y lower bound** (proof_a5_127_v2 §3 Corollary): with `g1 = +1` on `(Y, ε]`,
the tail `g0 = −1` there, `ε² ≤ Y ≤ ε/2` and the penalty inequality,
F ≥ ∫₀^Y 2(Y − s − P(Y) + P(s))(1 − Gσ) + 2∫₀^{Y/a}|P|(1 + g0(at)σ)
      + 4∫_{Y/a}^{ε²} min(P₊(t), Δ₀(ε − at)),  Δ₀(z) = min(z,Y) − P(min(z,Y)). -/
theorem phiY (ha : 1 ≤ a) (H : PenLower a) {Y : ℝ} (hY : (1 / a) ^ 2 ≤ Y) (hY2 : Y ≤ 1 / a / 2)
    (hg1 : ∀ s, Y < s → s ≤ 1 / a → g.g1 s = 1)
    (hg0 : ∀ᵐ t, Y < t → t ≤ 1 / a → g.g0 (a * t) = -1) :
    (∫ s in (0:ℝ)..Y, 2 * (Y - s - P a g Y + P a g s) * (1 - G a g s * σ a g s))
      + 2 * (∫ t in (0:ℝ)..(Y / a), |P a g t| * (1 + g.g0 (a * t) * σ a g t))
      + 4 * (∫ t in (Y / a)..((1 / a) ^ 2), min (max (P a g t) 0)
          (min (1 / a - a * t) Y - P a g (min (1 / a - a * t) Y)))
      ≤ F a g := by
  set gb := g.setG0 Y (1 / a) with hgb
  set E := 1 / a with hEdef
  have ha0 : 0 < a := by linarith
  have hE : 0 ≤ E := by positivity
  have hE2Y : E ^ 2 ≤ Y := hY
  have hY0 : 0 ≤ Y := (sq_nonneg _).trans hY
  have hYE : Y ≤ E := by linarith
  have hYa : Y / a ≤ E ^ 2 := by
    have h : E ^ 2 * a = E := by rw [hEdef]; field_simp
    rw [div_le_iff₀ ha0, h]; exact hYE
  have hYa0 : 0 ≤ Y / a := div_nonneg hY0 ha0.le
  have hB := lemmaB g ha hY hg0
  have hPen := H gb
  -- P_b agrees with P up to Y
  have hPb : ∀ t, 0 ≤ t → t ≤ Y → P a gb t = P a g t := fun t ht htY =>
    setG0_P_of_le g ha Y E ht htY
  have hσb : ∀ t, 0 ≤ t → t ≤ Y → σ a gb t = σ a g t := fun t ht htY => by
    simp only [σ, hPb t ht htY]
  have hGb : ∀ s, s ≤ Y → G a gb s = G a g s := fun s hs =>
    setG0_G_of_not g Y E (fun h => by linarith [h.1])
  have hlin := fun z (h1 : Y ≤ z) (h2 : z ≤ E) => setG0_P_lin g ha hg1 h1 h2
  -- Pen1 of g_b
  have hPen1 : (∫ s in (0:ℝ)..Y, 2 * (Y - s - P a g Y + P a g s) * (1 - G a g s * σ a g s))
      ≤ Pen1 a gb := by
    have hc : ∀ s ∈ uIcc 0 Y, 2 * U a gb s * (1 - G a gb s * σ a gb s)
        = 2 * (Y - s - P a g Y + P a g s) * (1 - G a g s * σ a g s) := by
      intro s hs
      rw [uIcc_of_le hY0] at hs
      have hU : U a gb s = Y - s - P a g Y + P a g s := by
        simp only [U]
        rw [← hEdef, hlin (E - s) (by linarith [hs.2]) (by linarith [hs.1]), hPb Y hY0 le_rfl,
          hPb s hs.1 hs.2]
        have hlip := P_lip g ha s Y
        rw [abs_of_nonneg (show 0 ≤ Y - s by linarith [hs.2])] at hlip
        have h3 := (abs_le.mp hlip).1
        rw [abs_of_nonneg (by linarith : 0 ≤ P a g Y + (E - s - Y) - P a g s)]; ring
      rw [hU, hGb s hs.2, hσb s hs.1 hs.2]
    have i0 : ∀ u v, IntervalIntegrable (fun s => 2 * U a gb s * (1 - G a gb s * σ a gb s)) volume u v :=
      fun u v => (ii_w gb ha u v).continuousOn_mul ((continuous_U gb ha).const_smul 2 |>.congr
        (fun s => by simp [smul_eq_mul])).continuousOn
    simp only [Pen1]
    rw [← hEdef, ← intervalIntegral.integral_add_adjacent_intervals (b := Y) (i0 0 Y) (i0 Y (E / 2)),
      ← intervalIntegral.integral_congr hc]
    have : 0 ≤ ∫ s in Y..(E / 2), 2 * U a gb s * (1 - G a gb s * σ a gb s) :=
      intervalIntegral.integral_nonneg hY2 (fun s hs =>
        mul_nonneg (mul_nonneg (by norm_num) (U_nonneg gb ha hs.2)) (w_nonneg gb ha s))
    linarith
  -- P3 of g_b
  have hP3 : 2 * (∫ t in (0:ℝ)..(Y / a), |P a g t| * (1 + g.g0 (a * t) * σ a g t))
      + 4 * (∫ t in (Y / a)..(E ^ 2), max (P a g t) 0) = P3 a gb := by
    simp only [P3]
    rw [← hEdef, ← intervalIntegral.integral_add_adjacent_intervals (b := Y / a)
      (ii_h gb ha 0 (Y / a)) (ii_h gb ha (Y / a) (E ^ 2))]
    have h1 : (∫ t in (0:ℝ)..(Y / a), |P a gb t| * (1 + gb.g0 (a * t) * σ a gb t))
        = ∫ t in (0:ℝ)..(Y / a), |P a g t| * (1 + g.g0 (a * t) * σ a g t) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le hYa0] at ht
      have htY : t ≤ Y := ht.2.trans (by rw [div_le_iff₀ ha0]; nlinarith)
      have hat : a * t ≤ Y := by rw [← le_div_iff₀' ha0]; exact ht.2
      have : gb.g0 (a * t) = g.g0 (a * t) := by
        simp only [hgb, setG0]; rw [if_neg (fun h => by linarith [h.1])]
      rw [this, hPb t ht.1 htY, hσb t ht.1 htY]
    have h2 : (∫ t in (Y / a)..(E ^ 2), |P a gb t| * (1 + gb.g0 (a * t) * σ a gb t))
        = 2 * ∫ t in (Y / a)..(E ^ 2), max (P a g t) 0 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun t ht => ?_))
      rw [uIoc_of_le hYa] at ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have htY : t ≤ Y := ht.2.trans hE2Y
      have hat : a * t ∈ Ioc Y E := by
        constructor
        · rw [← div_lt_iff₀' ha0]; exact ht.1
        · have := mul_le_mul_of_nonneg_left ht.2 ha0.le
          calc a * t ≤ a * E ^ 2 := this
            _ = E := by rw [hEdef]; field_simp
      have : gb.g0 (a * t) = 1 := by simp only [hgb, setG0]; rw [if_pos hat]
      rw [this, one_mul, hPb t ht0 htY, hσb t ht0 htY]
      simp only [σ]; rw [sign_absP]
    rw [h1, h2]; ring
  -- the Lemma B correction
  set φ : ℝ → ℝ := fun s => max (P a g (s / a) - ((E - s) - P a gb (E - s))) 0 with hφ
  have hφc : Continuous φ := ((continuous_P g ha).comp (continuous_id.div_const a)).sub
    ((continuous_const.sub continuous_id).sub ((continuous_P gb ha).comp (continuous_sub_left E)))
    |>.max continuous_const
  set δ : ℝ → ℝ := fun s => G a gb s - G a g s with hδ
  have hδb : ∀ x, |δ x| ≤ 2 := fun x => by
    have h1 := G_abs gb ha x; have h2 := G_abs g ha x
    calc |δ x| ≤ |G a gb x| + |G a g x| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hδi : ∀ u v, IntervalIntegrable δ volume u v :=
    fun u v => ii_of_bound (f := δ) ((G_meas gb).sub (G_meas g)) hδb u v
  have hδle : ∀ s, δ s ≤ 2 / a := fun s => by
    simp only [hδ, G, hgb, setG0]
    have hb := abs_le.mp (g.b0 s)
    split_ifs
    · rw [div_add' _ _ _ ha0.ne', div_add' _ _ _ ha0.ne', div_sub_div_same, div_le_div_iff_of_pos_right ha0]
      linarith
    · simp; positivity
  have hcorr : (∫ s in (0:ℝ)..E, δ s * φ s) ≤ 2 * ∫ t in (Y / a)..(E ^ 2), φ (a * t) := by
    have hz : (∫ s in (0:ℝ)..Y, δ s * φ s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun s hs => by
        rw [uIcc_of_le hY0] at hs
        simp only [hδ]; rw [hGb s hs.2]; ring)]
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Y) (ii_mulC hδi hφc 0 Y)
      (ii_mulC hδi hφc Y E), hz, zero_add]
    have hm : (∫ s in Y..E, δ s * φ s) ≤ ∫ s in Y..E, 2 / a * φ s :=
      intervalIntegral.integral_mono_on hYE (ii_mulC hδi hφc Y E)
        (hφc.intervalIntegrable Y E |>.const_mul _) (fun s _ =>
          mul_le_mul_of_nonneg_right (hδle s) (le_max_right _ _))
    have hsub : (∫ t in (Y / a)..(E ^ 2), φ (a * t)) = a⁻¹ * ∫ s in Y..E, φ s := by
      rw [intervalIntegral.integral_comp_mul_left φ ha0.ne', smul_eq_mul]
      congr 2
      · field_simp
      · rw [hEdef]; field_simp
    rw [hsub, intervalIntegral.integral_const_mul] at *
    rw [hsub]
    calc _ ≤ 2 / a * ∫ s in Y..E, φ s := hm
      _ = 2 * (a⁻¹ * ∫ s in Y..E, φ s) := by ring
  -- φ(a t) in terms of g only
  have hφa : ∀ t ∈ uIcc (Y / a) (E ^ 2), max (P a g t) 0 - φ (a * t)
      = min (max (P a g t) 0) (min (E - a * t) Y - P a g (min (E - a * t) Y)) := by
    intro t ht
    rw [uIcc_of_le hYa] at ht
    have hat0 : 0 ≤ E - a * t := by
      have := mul_le_mul_of_nonneg_left ht.2 ha0.le
      have h2 : a * E ^ 2 = E := by rw [hEdef]; field_simp
      linarith
    have hΔ : (E - a * t) - P a gb (E - a * t) = min (E - a * t) Y - P a g (min (E - a * t) Y) := by
      rcases le_total (E - a * t) Y with h | h
      · rw [min_eq_left h, hPb _ hat0 h]
      · rw [min_eq_right h, hlin _ h (by linarith [mul_nonneg ha0.le (hYa0.trans ht.1)]),
          hPb Y hY0 le_rfl]; ring
    simp only [hφ]
    rw [mul_div_cancel_left₀ _ ha0.ne', hΔ]
    apply max_sub_max
    have := P_lip g ha 0 (min (E - a * t) Y)
    rw [P_zero, sub_zero, sub_zero, abs_of_nonneg (le_min hat0 hY0)] at this
    linarith [le_abs_self (P a g (min (E - a * t) Y))]
  have hfin : (∫ t in (Y / a)..(E ^ 2), max (P a g t) 0) - ∫ t in (Y / a)..(E ^ 2), φ (a * t)
      = ∫ t in (Y / a)..(E ^ 2), min (max (P a g t) 0)
          (min (E - a * t) Y - P a g (min (E - a * t) Y)) := by
    rw [← intervalIntegral.integral_sub
      (((continuous_P g ha).max continuous_const).intervalIntegrable (Y / a) (E ^ 2))
      (f := fun t => max (P a g t) 0) (g := fun t => φ (a * t))
      ((hφc.comp (continuous_const_mul a)).intervalIntegrable (Y / a) (E ^ 2))]
    exact intervalIntegral.integral_congr hφa
  have hB' : F a gb - 2 * (∫ s in (0:ℝ)..E, δ s * φ s) ≤ F a g := hB
  linarith

end Rel

end Asym
