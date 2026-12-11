/-
  Asym.Gap.Rel — the relaxed ±1 problem of proof_a5_127_v2.md, §1, in the units `s = ξ/a²`.
  Written with AI Assistant (2026-12-11).

  A relaxed colouring is a pair `g0, g1` of measurable functions with values in `[−1, 1]`
  (`g0` lives on `[0, 1]`, `g1` on `[0, ε]`, `ε = 1/a`). With
    G = g0/a + (1 − 1/a)·g1,   P(t) = ∫₀ᵗ G,
    F = ε²/2 + ∫₀^ε G(s)·P(ε − s) ds + 2∫₀^ε g0(a t)·P(t) dt,
  every colouring `(μ, q, ρ)` of the repository gives a relaxed colouring with `J = (a⁴/4)·F`.
  So `F ≥ F* = 4/(a³D)` for all relaxed colourings gives `ContBound a`.
-/
import Asym.Gap.Bridge
import Asym.Gap.Disc

open MeasureTheory Set

noncomputable section

namespace Asym

/-- a relaxed colouring -/
structure Rel where
  g0 : ℝ → ℝ
  g1 : ℝ → ℝ
  m0 : Measurable g0
  m1 : Measurable g1
  b0 : ∀ x, |g0 x| ≤ 1
  b1 : ∀ x, |g1 x| ≤ 1

namespace Rel

variable (a : ℝ) (g : Rel)

/-- `G = g0/a + λ g1` -/
def G (s : ℝ) : ℝ := g.g0 s / a + (1 - 1 / a) * g.g1 s

/-- `P(t) = ∫₀ᵗ G` -/
def P (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, G a g s

/-- the relaxed functional -/
def F : ℝ := (1 / a) ^ 2 / 2 + (∫ s in (0:ℝ)..(1 / a), G a g s * P a g (1 / a - s))
  + 2 * ∫ t in (0:ℝ)..(1 / a), g.g0 (a * t) * P a g t

/-- `F* = 4/(a³D)` -/
def Fst : ℝ := 4 / (a ^ 3 * Dg a)

end Rel

/-- the continuous bound in relaxed form -/
def RelBound (a : ℝ) : Prop := ∀ g : Rel, Rel.Fst a ≤ Rel.F a g

lemma abs_one_sub_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |1 - 2 * x| ≤ 1 :=
  abs_le.2 ⟨by linarith, by linarith⟩

/-- the relaxed colouring of a colouring `(μ, q, ρ)` -/
def toRel (a : ℝ) {μ q ρ : ℝ → ℝ} (hμ : Col μ) (hq : Col q) (hρ : Col ρ) : Rel where
  g0 u := if u ≤ 1 / a then 1 - 2 * μ (a ^ 2 * u) else 1 - 2 * ρ (a * u)
  g1 s := 1 - 2 * q (a ^ 2 * s)
  m0 := Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_const.sub (measurable_const.mul (hμ.meas.comp (measurable_const_mul _))))
    (measurable_const.sub (measurable_const.mul (hρ.meas.comp (measurable_const_mul _))))
  m1 := measurable_const.sub (measurable_const.mul (hq.meas.comp (measurable_const_mul _)))
  b0 u := by
    split_ifs
    · exact abs_one_sub_two (hμ.nonneg _) (hμ.le_one _)
    · exact abs_one_sub_two (hρ.nonneg _) (hρ.le_one _)
  b1 s := abs_one_sub_two (hq.nonneg _) (hq.le_one _)


section scaling

variable {a : ℝ} {μ q ρ : ℝ → ℝ} (hμ : Col μ) (hq : Col q) (hρ : Col ρ)

lemma Gpm_scale (ha : 0 < a) {s : ℝ} (hs : s ≤ 1 / a) :
    Gpm (rd a μ q) (a ^ 2 * s) = Rel.G a (toRel a hμ hq hρ) s := by
  simp only [Gpm, rd, Rel.G, toRel, hs, if_true]
  field_simp
  ring

lemma int_scale (ha : 0 < a) (f : ℝ → ℝ) (t : ℝ) :
    ∫ ξ in (0:ℝ)..(a ^ 2 * t), f ξ = a ^ 2 * ∫ s in (0:ℝ)..t, f (a ^ 2 * s) := by
  have hc : a ^ 2 ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left f hc, mul_zero, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hc, one_mul]

lemma Ppm_scale (ha : 1 ≤ a) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / a) :
    Ppm (rd a μ q) (a ^ 2 * t) = a ^ 2 * Rel.P a (toRel a hμ hq hρ) t := by
  have ha0 : 0 < a := by linarith
  rw [Ppm_eq_int (Col.rd ha hμ hq), int_scale ha0]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht0] at hs
  exact Gpm_scale hμ hq hρ ha0 (hs.2.trans ht)

lemma hpm_scale (ha : 0 < a) (t : ℝ) :
    hpm a μ ρ (a ^ 2 * t) = (toRel a hμ hq hρ).g0 (a * t) := by
  have e : (a ^ 2 * t ≤ 1) ↔ (a * t ≤ 1 / a) := by
    rw [le_div_iff₀ ha]; constructor <;> intro h <;> nlinarith
  simp only [hpm, toRel]
  by_cases h : a ^ 2 * t ≤ 1
  · rw [if_pos h, if_pos (e.1 h)]; ring_nf
  · rw [if_neg h, if_neg (fun h' => h (e.2 h'))]; ring_nf

/-- **`J = (a⁴/4)·F`** -/
theorem J_eq_F (ha : 1 ≤ a) :
    J a μ q ρ = a ^ 4 / 4 * Rel.F a (toRel a hμ hq hρ) := by
  have ha0 : 0 < a := by linarith
  have hsq : a ^ 2 * (1 / a) = a := by field_simp
  rw [J_Pform hμ hq hρ ha]
  have e1 : ∫ ξ in (0:ℝ)..a, Gpm (rd a μ q) ξ * Ppm (rd a μ q) (a - ξ)
      = a ^ 4 * ∫ s in (0:ℝ)..(1 / a), Rel.G a (toRel a hμ hq hρ) s
          * Rel.P a (toRel a hμ hq hρ) (1 / a - s) := by
    have h := int_scale ha0 (fun ξ => Gpm (rd a μ q) ξ * Ppm (rd a μ q) (a - ξ)) (1 / a)
    rw [hsq] at h
    rw [h, show a ^ 4 = a ^ 2 * a ^ 2 by ring, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by positivity)] at hs
    simp only
    rw [Gpm_scale hμ hq hρ ha0 hs.2, show a - a ^ 2 * s = a ^ 2 * (1 / a - s) by field_simp,
      Ppm_scale hμ hq hρ ha (by linarith [hs.2]) (by linarith [hs.1])]
    ring
  have e2 : ∫ ω in (0:ℝ)..a, hpm a μ ρ ω * Ppm (rd a μ q) ω
      = a ^ 4 * ∫ t in (0:ℝ)..(1 / a), (toRel a hμ hq hρ).g0 (a * t)
          * Rel.P a (toRel a hμ hq hρ) t := by
    have h := int_scale ha0 (fun ω => hpm a μ ρ ω * Ppm (rd a μ q) ω) (1 / a)
    rw [hsq] at h
    rw [h, show a ^ 4 = a ^ 2 * a ^ 2 by ring, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by positivity)] at ht
    simp only
    rw [hpm_scale hμ hq hρ ha0, Ppm_scale hμ hq hρ ha ht.1 ht.2]
    ring
  rw [e1, e2]
  unfold Rel.F
  field_simp
  ring

/-- the relaxed bound gives the continuous bound -/
theorem contBound_of_relBound (ha : 1 ≤ a) (H : RelBound a) : ContBound a := by
  intro μ q ρ hμ hq hρ
  have ha0 : 0 < a := by linarith
  rw [J_eq_F hμ hq hρ ha]
  have h := H (toRel a hμ hq hρ)
  unfold Rel.Fst at h
  have hD := Dg_pos ha
  have : a / Dg a = a ^ 4 / 4 * (4 / (a ^ 3 * Dg a)) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end scaling

end Asym
