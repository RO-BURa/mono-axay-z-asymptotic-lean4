/-
  Axay34.Equiv — the cell-coordinate functional `Axay34.F a` equals the relaxed functional
  `Asym.Rel.F a` of the relaxed problem (units s = ξ/a²):

      F a g0 g1 = Rel.F a g        (a ≥ 1).

  So a lower bound F a g0 g1 ≥ F* for every relaxed colouring gives `RelBound a`.
  Written with AI Assistant.
-/
import Axay34.Defs
import Asym.Gap.Rel

open MeasureTheory Set

noncomputable section

namespace Axay34

variable {a : ℝ}

lemma setInt_Icc_eq_interval {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) :
    ∫ x in Icc u v, f x = ∫ x in u..v, f x := by
  rw [intervalIntegral.integral_of_le huv, integral_Icc_eq_integral_Ioc]

lemma inner_A (V : ℝ → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1/a) :
    ∫ t in Icc (0:ℝ) (1/a), kA a (s, t) * V t = ∫ t in (0:ℝ)..(1/a - s), V t := by
  have hcongr : ∫ t in Icc (0:ℝ) (1/a), kA a (s, t) * V t
      = ∫ t in Icc (0:ℝ) (1/a), (Icc (0:ℝ) (1/a - s)).indicator V t := by
    refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    obtain ⟨ht0, ht1⟩ := ht
    simp only [kA]
    by_cases h : s + t ≤ 1/a
    · have hm : t ∈ Icc (0:ℝ) (1/a - s) := ⟨ht0, by linarith⟩
      rw [if_pos h, one_mul, indicator_of_mem hm]
    · have hm : t ∉ Icc (0:ℝ) (1/a - s) := fun hm => h (by linarith [hm.2])
      rw [if_neg h, zero_mul, indicator_of_notMem hm]
  rw [hcongr, setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc, max_self,
    min_eq_right (by linarith), setInt_Icc_eq_interval (by linarith)]

lemma inner_B (ha : 0 < a) (U : ℝ → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ s in Icc (0:ℝ) (1/a), kB a (s, t) * U s = ∫ s in (0:ℝ)..(t/a), U s := by
  have hta : t / a ≤ 1 / a := div_le_div_of_nonneg_right ht1 ha.le
  have hta0 : 0 ≤ t / a := div_nonneg ht0 ha.le
  have hcongr : ∫ s in Icc (0:ℝ) (1/a), kB a (s, t) * U s
      = ∫ s in Icc (0:ℝ) (1/a), (Ico (0:ℝ) (t/a)).indicator U s := by
    refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
    obtain ⟨hs0, hs1⟩ := hs
    simp only [kB]
    by_cases h : a * s < t
    · have hmem : s ∈ Ico (0:ℝ) (t/a) := ⟨hs0, by rw [lt_div_iff₀ ha]; linarith⟩
      rw [if_pos h, one_mul, indicator_of_mem hmem]
    · have hmem : s ∉ Ico (0:ℝ) (t/a) := fun hmem => h (by
        have h2 := hmem.2; rw [lt_div_iff₀ ha] at h2; linarith)
      rw [if_neg h, zero_mul, indicator_of_notMem hmem]
  have hset : Icc (0:ℝ) (1/a) ∩ Ico (0:ℝ) (t/a) = Ico (0:ℝ) (t/a) := by
    ext s; simp only [mem_inter_iff, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, h1, h2⟩
  rw [hcongr, setIntegral_indicator measurableSet_Ico, hset, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hta0]

/-- A as a one-dimensional integral -/
lemma A_interval {U V : ℝ → ℝ} (hU : Good U) (hV : Good V) (ha : 0 < a) :
    A a U V = ∫ s in (0:ℝ)..(1/a), U s * ∫ t in (0:ℝ)..(1/a - s), V t := by
  rw [A_iter hU hV, ← setInt_Icc_eq_interval (by positivity)]
  refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
  rw [inner_A V hs.1 hs.2]

/-- B as a one-dimensional integral -/
lemma B_interval {U v : ℝ → ℝ} (hU : Good U) (hv : Good v) (ha : 0 < a) :
    B a U v = ∫ t in (0:ℝ)..1, v t * ∫ s in (0:ℝ)..(t/a), U s := by
  rw [B_iter_right hU hv, ← setInt_Icc_eq_interval zero_le_one]
  refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
  rw [inner_B ha U ht.1 ht.2]

/-- the bridge to the relaxed functional -/
theorem F_eq_RelF (ha : 1 ≤ a) (g : Asym.Rel) : F a g.g0 g.g1 = Asym.Rel.F a g := by
  have ha0 : 0 < a := by linarith
  have hg0 : Good g.g0 := good_of_bound g.m0 g.b0
  have hg1 : Good g.g1 := good_of_bound g.m1 g.b1
  have hG : Good (Gc a g.g0 g.g1) := good_Gc hg0 hg1
  have eG : ∀ s, Gc a g.g0 g.g1 s = a * Asym.Rel.G a g s := by
    intro s; simp only [Gc, Asym.Rel.G]; field_simp
  have eP : ∀ y, (∫ s in (0:ℝ)..y, Gc a g.g0 g.g1 s) = a * Asym.Rel.P a g y := by
    intro y
    simp only [Asym.Rel.P, ← intervalIntegral.integral_const_mul, eG]
  have hAe : A a (Gc a g.g0 g.g1) (Gc a g.g0 g.g1)
      = a ^ 2 * ∫ s in (0:ℝ)..(1/a), Asym.Rel.G a g s * Asym.Rel.P a g (1/a - s) := by
    rw [A_interval hG hG ha0, ← intervalIntegral.integral_const_mul]
    congr 1; ext s; rw [eP, eG]; ring
  have hBe : B a (Gc a g.g0 g.g1) g.g0
      = a ^ 2 * ∫ t in (0:ℝ)..(1/a), g.g0 (a * t) * Asym.Rel.P a g t := by
    rw [B_interval hG hg0 ha0]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun t => g.g0 t * Asym.Rel.P a g (t / a)) (c := a) (a := 0) (b := 1/a) ha0.ne'
    simp only [mul_zero, mul_one_div_cancel ha0.ne', smul_eq_mul] at hsub
    have e1 : ∀ x, g.g0 (a * x) * Asym.Rel.P a g (a * x / a) = g.g0 (a * x) * Asym.Rel.P a g x := by
      intro x; rw [mul_div_cancel_left₀ x ha0.ne']
    simp only [e1] at hsub
    rw [hsub]
    have e2 : (∫ t in (0:ℝ)..1, g.g0 t * ∫ s in (0:ℝ)..(t/a), Gc a g.g0 g.g1 s)
        = a * ∫ t in (0:ℝ)..1, g.g0 t * Asym.Rel.P a g (t / a) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; rw [eP]; ring
    rw [e2]; field_simp
  unfold F Asym.Rel.F
  rw [hAe, hBe]
  field_simp
  ring

/-- consequence: a lower bound for F gives `RelBound a` -/
theorem relBound_of_F (ha : 1 ≤ a)
    (H : ∀ g0 g1 : ℝ → ℝ, Measurable g0 → Measurable g1 → (∀ x, |g0 x| ≤ 1) → (∀ x, |g1 x| ≤ 1) →
      Asym.Rel.Fst a ≤ F a g0 g1) : Asym.RelBound a := by
  intro g
  rw [← F_eq_RelF ha g]
  exact H _ _ g.m0 g.m1 g.b0 g.b1

end Axay34
