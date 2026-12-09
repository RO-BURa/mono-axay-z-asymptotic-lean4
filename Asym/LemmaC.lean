/-
  Asym.LemmaC — **Lemma C** (PROOF_ASYMPTOTIC.md §4): charging at a red-first threshold B.

  If  a ≥ 4,  0 < B ≤ a/2,  Blue_r[0,B] ≤ e,  Red_r[B,2B] ≤ e  and  40e ≤ B,  then
        J ≥ (B − 5e)² / (a(2a+1)).
-/
import Asym.Kernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ : ℝ → ℝ} {a : ℝ}

/-- `∫₀^{ζ*} x/a + ∫_{ζ*}^{B''} 2(B''−x) = B''²/(2a+1)` with `ζ* = 2aB''/(2a+1)` -/
lemma final_integral (ha : 0 < a) (Bpp : ℝ) :
    (∫ x in (0:ℝ)..(2 * a * Bpp / (2 * a + 1)), x / a)
      + (∫ x in (2 * a * Bpp / (2 * a + 1))..Bpp, 2 * (Bpp - x)) = Bpp ^ 2 / (2 * a + 1) := by
  have h2a : (2 * a + 1) ≠ 0 := by positivity
  have e1 : ∫ x in (0:ℝ)..(2 * a * Bpp / (2 * a + 1)), x / a
      = (2 * a * Bpp / (2 * a + 1)) ^ 2 / 2 / a := by
    rw [intervalIntegral.integral_div, integral_id]; ring
  have e2 : ∫ x in (2 * a * Bpp / (2 * a + 1))..Bpp, 2 * (Bpp - x)
      = 2 * ((Bpp - 2 * a * Bpp / (2 * a + 1)) * Bpp
        - (Bpp ^ 2 - (2 * a * Bpp / (2 * a + 1)) ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
  rw [e1, e2]; field_simp; ring

/-- a convex combination of two numbers that are both `≥ t` is `≥ t` -/
lemma mix_ge {c X Y t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hX : t ≤ X) (hY : t ≤ Y) :
    t ≤ c * X + (1 - c) * Y := by nlinarith

/-- `1 − r ≥ (1 − μ)/a` -/
lemma one_sub_rd_ge (ha : 1 ≤ a) (hμ : Col μ) (hq : Col q) (x : ℝ) :
    (1 - μ x) / a ≤ 1 - rd a μ q x := by
  have ha0 : 0 < a := by linarith
  unfold rd
  have h1 := one_sub_inv_nonneg ha
  have h2 : (1 - 1 / a) * q x ≤ (1 - 1 / a) * 1 := mul_le_mul_of_nonneg_left (hq.le_one x) h1
  have e : (1 - μ x) / a = 1 / a - μ x / a := by ring
  linarith

theorem lemmaC (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 4 ≤ a) {B e : ℝ}
    (hB : 0 < B) (hBa : B ≤ a / 2)
    (he1 : B - Q (rd a μ q) B ≤ e) (he2 : Q (rd a μ q) (2 * B) - Q (rd a μ q) B ≤ e)
    (he : 40 * e ≤ B) :
    (B - 5 * e) ^ 2 / (a * (2 * a + 1)) ≤ J a μ q ρ := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha1 hμ hq
  have he0 : 0 ≤ e := by have := Q_le hr hB.le; linarith
  set Bp := B - 4 * e with hBp
  set Bpp := B - 5 * e with hBpp
  set τ := Bp / a with hτdef
  set zs := 2 * a * Bpp / (2 * a + 1) with hzs
  have hBp0 : 0 < Bp := by linarith
  have hτ0 : 0 ≤ τ := div_nonneg hBp0.le ha0.le
  have hτa : a * τ = Bp := by rw [hτdef]; field_simp
  have hτB4 : τ ≤ B / 4 := by
    rw [hτdef, div_le_iff₀ ha0]; nlinarith
  have hτ1 : τ ≤ 1 := by rw [hτdef, div_le_one ha0]; linarith
  have hτBp : τ ≤ Bp := by linarith
  have hB2 : 2 * B - 4 * e ≤ a := by linarith
  have hzsBpp : zs ≤ Bpp := by
    rw [hzs, div_le_iff₀ (by positivity)]; nlinarith
  have h7 : 7 * B ≤ 8 * Bpp := by linarith
  have hτzs : τ ≤ zs := by
    rw [hzs, hτdef, div_le_div_iff₀ ha0 (by positivity)]
    have k1 : Bp * (2 * a + 1) ≤ B * (2 * a + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have k2 : B * (2 * a + 1) ≤ B * (7 / 4 * a ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hB.le
    have k3 : B * (7 / 4 * a ^ 2) ≤ 2 * a * Bpp * a := by
      nlinarith [mul_nonneg (sq_nonneg a) (by linarith : (0:ℝ) ≤ 8 * Bpp - 7 * B)]
    linarith
  have hzs_def : ∀ x, x ≤ zs → x / a ≤ 2 * (Bpp - x) := by
    intro x hx
    rw [hzs, le_div_iff₀ (by positivity)] at hx
    rw [div_le_iff₀ ha0]; nlinarith
  have hzs_def' : ∀ x, zs ≤ x → 2 * (Bpp - x) ≤ x / a := by
    intro x hx
    rw [hzs, div_le_iff₀ (by positivity)] at hx
    rw [le_div_iff₀ ha0]; nlinarith
  -- Kf ζ = ∫_B^{2B−4e−ζ} (1 − r)
  set Kf : ℝ → ℝ := fun ζ => ∫ u in B..(2 * B - 4 * e - ζ), (1 - r u) with hKf
  have hKf_cont : Continuous Kf := by
    have hc := intervalIntegral.continuous_primitive
      (fun u v => (intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr u v)) B
    exact hc.comp (continuous_const.sub continuous_id)
  have hKf0 : ∀ ζ ∈ Icc 0 Bp, 0 ≤ Kf ζ := by
    intro ζ hζ
    exact intervalIntegral.integral_nonneg (by linarith [hζ.2])
      (fun u _ => by linarith [hr.le_one u])
  have hKf1 : ∀ ζ ∈ Icc 0 Bp, Bpp - ζ ≤ Kf ζ := by
    intro ζ hζ
    have e1 : Kf ζ = (2 * B - 4 * e - ζ - B) - (Q r (2 * B - 4 * e - ζ) - Q r B) := by
      simp only [hKf]
      rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr _ _),
        intervalIntegral.integral_const, ← Q_sub hr]
      simp
    have e2 := Q_mono hr (show 2 * B - 4 * e - ζ ≤ 2 * B by linarith [hζ.1])
    rw [e1]; linarith
  -- the two windows
  set g₁ : ℝ → ℝ := fun ω => μ (a * ω) * ω - 2 * (τ - Q r τ) with hg₁
  set g₂ : ℝ → ℝ := fun ω => 2 * ∫ ζ in (0:ℝ)..Bp, Gk r B ω ζ with hg₂
  have hmuω : IntervalIntegrable (fun ω => μ (a * ω) * ω) volume 0 τ :=
    ii_of_bound_on ((hμ.meas.comp (measurable_const_mul a)).mul measurable_id) hτ0
      (fun ω hω => by
        simp only [Pi.mul_apply, Function.comp_apply, id_eq]
        rw [abs_mul, abs_of_nonneg hω.1]
        calc |μ (a * ω)| * ω ≤ 1 * τ :=
              mul_le_mul (hμ.abs_le _) hω.2 hω.1 zero_le_one
          _ = τ := one_mul τ)
  have hg₁i : IntervalIntegrable g₁ volume 0 τ := hmuω.sub intervalIntegrable_const
  have hg₂b : ∀ ω, |g₂ ω| ≤ 2 * Bp := fun ω => by
    rw [hg₂]; dsimp only; rw [abs_mul, abs_two]
    have := abs_int_Gk_le hr B ω hBp0.le; linarith
  have hg₂i : IntervalIntegrable g₂ volume B (2 * B - 4 * e) :=
    ii_of_bound ((measurable_int_Gk hr B Bp).const_mul 2) hg₂b _ _
  have hJ := J_ge_two hμ hq hρ ha1 (u₁ := 0) (v₁ := τ) (u₂ := B) (v₂ := 2 * B - 4 * e)
    le_rfl hτ0 (by linarith) (by linarith) hB2 hg₁i hg₂i
    (fun ω hω => cost_ge_tiny hμ hρ hr hτ1 hω.1 hω.2)
    (fun ω hω => by
      simp only [hg₂]
      rw [Gk_int_left hr hω.1 (by linarith [hω.2])]
      exact cost_ge_outer hμ hρ hr hB.le he1 hω.1 hω.2)
  -- (L1) the tiny window
  have hL1 : ∫ ω in (0:ℝ)..τ, g₁ ω
      = (1 / a) * (∫ x in (0:ℝ)..Bp, μ x * (x / a)) - 2 * τ * (τ - Q r τ) := by
    simp only [hg₁]
    rw [intervalIntegral.integral_sub hmuω intervalIntegrable_const, intervalIntegral.integral_const]
    have hs := intervalIntegral.smul_integral_comp_mul_left (fun x => μ x * (x / a)) a
      (a := 0) (b := τ)
    simp only [mul_zero, hτa, smul_eq_mul] at hs
    have e : ∀ x, μ (a * x) * (a * x / a) = μ (a * x) * x := by
      intro x; congr 1; field_simp
    simp only [e] at hs
    rw [← hs]; simp only [smul_eq_mul, sub_zero]; field_simp
  -- (L2) the middle window, via Fubini
  have hL2 : ∫ ω in B..(2 * B - 4 * e), g₂ ω = 2 * ∫ ζ in (0:ℝ)..Bp, (1 - r ζ) * Kf ζ := by
    simp only [hg₂]
    rw [intervalIntegral.integral_const_mul, Gk_swap hr B (2 * B - 4 * e) Bp]
    congr 1
    apply intervalIntegral.integral_congr
    intro ζ hζ
    rw [Set.uIcc_of_le hBp0.le] at hζ
    simp only [hKf]
    rw [Gk_int_right hr hζ.1 (by linarith [hζ.2])]
  -- integrability of the pieces
  have hKfi : ∀ u v, IntervalIntegrable (fun ζ => (1 - r ζ) * Kf ζ) volume u v := fun u v =>
    ((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr u v)).mul_continuousOn
      hKf_cont.continuousOn
  have hμx : ∀ u v, IntervalIntegrable (fun x => μ x * (x / a)) volume u v := fun u v =>
    (ii_col hμ u v).mul_continuousOn (continuous_id.div_const a).continuousOn
  have hbl : τ - Q r τ = ∫ ζ in (0:ℝ)..τ, (1 - r ζ) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii_col hr 0 τ),
      intervalIntegral.integral_const]
    simp [Q]
  -- (L3) pointwise bounds
  have hP1 : ∫ x in (0:ℝ)..τ, (1 / a) * (x / a)
      ≤ ∫ x in (0:ℝ)..τ, ((1 / a) * (μ x * (x / a)) + 2 * ((1 - r x) * (Kf x - τ))) := by
    apply intervalIntegral.integral_mono_on hτ0
    · exact (continuous_const.mul (continuous_id.div_const a)).intervalIntegrable _ _
    · exact ((hμx 0 τ).const_mul (1 / a)).add
        ((((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr 0 τ)).mul_continuousOn
          (hKf_cont.sub continuous_const).continuousOn).const_mul 2)
    intro x hx
    have hxB : x ∈ Icc 0 Bp := ⟨hx.1, hx.2.trans hτBp⟩
    have hK := hKf1 x hxB
    have hKτ : 0 ≤ Kf x - τ := by linarith [hx.2]
    have h1r := one_sub_rd_ge ha1 hμ hq x
    have hmix : x / a ≤ μ x * (x / a) + (1 - μ x) * (2 * (Kf x - τ)) := by
      apply mix_ge (hμ.nonneg x) (hμ.le_one x) le_rfl
      have : x / a ≤ τ / a := by gcongr; exact hx.2
      have : τ / a ≤ τ := by rw [div_le_iff₀ ha0]; nlinarith
      linarith [hx.2, h7, hτB4]
    have h3 : (1 - μ x) / a * (Kf x - τ) ≤ (1 - r x) * (Kf x - τ) :=
      mul_le_mul_of_nonneg_right h1r hKτ
    have e : (1 / a) * (μ x * (x / a) + (1 - μ x) * (2 * (Kf x - τ)))
        = (1 / a) * (μ x * (x / a)) + 2 * ((1 - μ x) / a * (Kf x - τ)) := by ring
    have h4 : (1 / a) * (x / a) ≤ (1 / a) * (μ x * (x / a) + (1 - μ x) * (2 * (Kf x - τ))) :=
      mul_le_mul_of_nonneg_left hmix (by positivity)
    linarith
  have hP2 : (∫ x in τ..zs, (1 / a) * (x / a)) + (∫ x in zs..Bpp, (1 / a) * (2 * (Bpp - x)))
      ≤ ∫ x in τ..Bp, ((1 / a) * (μ x * (x / a)) + 2 * ((1 - r x) * Kf x)) := by
    have hF : ∀ u v, IntervalIntegrable
        (fun x => (1 / a) * (μ x * (x / a)) + 2 * ((1 - r x) * Kf x)) volume u v :=
      fun u v => ((hμx u v).const_mul (1 / a)).add ((hKfi u v).const_mul 2)
    have hpt : ∀ x ∈ Icc τ Bp, (1 / a) * (μ x * (x / a) + (1 - μ x) * (2 * Kf x))
        ≤ (1 / a) * (μ x * (x / a)) + 2 * ((1 - r x) * Kf x) := by
      intro x hx
      have hK0 := hKf0 x ⟨hτ0.trans hx.1, hx.2⟩
      have h1r := one_sub_rd_ge ha1 hμ hq x
      have h3 : (1 - μ x) / a * Kf x ≤ (1 - r x) * Kf x := mul_le_mul_of_nonneg_right h1r hK0
      have e : (1 / a) * (μ x * (x / a) + (1 - μ x) * (2 * Kf x))
          = (1 / a) * (μ x * (x / a)) + 2 * ((1 - μ x) / a * Kf x) := by ring
      linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF τ zs) (hF zs Bp),
      ← intervalIntegral.integral_add_adjacent_intervals (hF zs Bpp) (hF Bpp Bp)]
    have hA : ∫ x in τ..zs, (1 / a) * (x / a)
        ≤ ∫ x in τ..zs, ((1 / a) * (μ x * (x / a)) + 2 * ((1 - r x) * Kf x)) := by
      apply intervalIntegral.integral_mono_on hτzs
      · exact (continuous_const.mul (continuous_id.div_const a)).intervalIntegrable _ _
      · exact hF _ _
      intro x hx
      have hxB : x ∈ Icc τ Bp := ⟨hx.1, hx.2.trans (hzsBpp.trans (by linarith))⟩
      refine le_trans ?_ (hpt x hxB)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mix_ge (hμ.nonneg x) (hμ.le_one x) le_rfl
      have := hKf1 x ⟨hτ0.trans hxB.1, hxB.2⟩
      have := hzs_def x hx.2
      linarith
    have hB' : ∫ x in zs..Bpp, (1 / a) * (2 * (Bpp - x))
        ≤ ∫ x in zs..Bpp, ((1 / a) * (μ x * (x / a)) + 2 * ((1 - r x) * Kf x)) := by
      apply intervalIntegral.integral_mono_on hzsBpp
      · exact (continuous_const.mul (continuous_const.mul
          (continuous_const.sub continuous_id))).intervalIntegrable _ _
      · exact hF _ _
      intro x hx
      have hxB : x ∈ Icc τ Bp := ⟨hτzs.trans hx.1, hx.2.trans (by linarith)⟩
      refine le_trans ?_ (hpt x hxB)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mix_ge (hμ.nonneg x) (hμ.le_one x) (hzs_def' x hx.1)
      have := hKf1 x ⟨hτ0.trans hxB.1, hxB.2⟩
      linarith
    have hC : 0 ≤ ∫ x in Bpp..Bp, ((1 / a) * (μ x * (x / a)) + 2 * ((1 - r x) * Kf x)) := by
      apply intervalIntegral.integral_nonneg (by linarith)
      intro x hx
      have hxB : x ∈ Icc τ Bp := ⟨hτzs.trans (hzsBpp.trans hx.1), hx.2⟩
      have hK0 := hKf0 x ⟨hτ0.trans hxB.1, hxB.2⟩
      have := hμ.nonneg x
      have hx0 : 0 ≤ x := hτ0.trans hxB.1
      have : 0 ≤ 1 - r x := by linarith [hr.le_one x]
      positivity
    linarith
  -- assemble
  have hsplit1 : ∫ x in (0:ℝ)..Bp, μ x * (x / a)
      = (∫ x in (0:ℝ)..τ, μ x * (x / a)) + ∫ x in τ..Bp, μ x * (x / a) :=
    (intervalIntegral.integral_add_adjacent_intervals (hμx 0 τ) (hμx τ Bp)).symm
  have hsplit2 : ∫ ζ in (0:ℝ)..Bp, (1 - r ζ) * Kf ζ
      = (∫ ζ in (0:ℝ)..τ, (1 - r ζ) * Kf ζ) + ∫ ζ in τ..Bp, (1 - r ζ) * Kf ζ :=
    (intervalIntegral.integral_add_adjacent_intervals (hKfi 0 τ) (hKfi τ Bp)).symm
  have hP1' : ∫ x in (0:ℝ)..τ, ((1 / a) * (μ x * (x / a)) + 2 * ((1 - r x) * (Kf x - τ)))
      = (1 / a) * (∫ x in (0:ℝ)..τ, μ x * (x / a)) + 2 * (∫ x in (0:ℝ)..τ, (1 - r x) * Kf x)
        - 2 * τ * ∫ x in (0:ℝ)..τ, (1 - r x) := by
    have e : ∀ x, (1 / a) * (μ x * (x / a)) + 2 * ((1 - r x) * (Kf x - τ))
        = ((1 / a) * (μ x * (x / a)) + 2 * ((1 - r x) * Kf x)) - (2 * τ) * (1 - r x) := by
      intro x; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (((hμx 0 τ).const_mul (1 / a)).add ((hKfi 0 τ).const_mul 2))
        (((intervalIntegrable_const (c := (1:ℝ))).sub (ii_col hr 0 τ)).const_mul (2 * τ)),
      intervalIntegral.integral_add ((hμx 0 τ).const_mul (1 / a)) ((hKfi 0 τ).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hP2' : ∫ x in τ..Bp, ((1 / a) * (μ x * (x / a)) + 2 * ((1 - r x) * Kf x))
      = (1 / a) * (∫ x in τ..Bp, μ x * (x / a)) + 2 * ∫ x in τ..Bp, (1 - r x) * Kf x := by
    rw [intervalIntegral.integral_add ((hμx τ Bp).const_mul (1 / a)) ((hKfi τ Bp).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hfin := final_integral ha0 Bpp
  have hlin1 : ∫ x in (0:ℝ)..τ, (1 / a) * (x / a) = (1 / a) * ∫ x in (0:ℝ)..τ, x / a :=
    intervalIntegral.integral_const_mul _ _
  have hlin2 : ∫ x in τ..zs, (1 / a) * (x / a) = (1 / a) * ∫ x in τ..zs, x / a :=
    intervalIntegral.integral_const_mul _ _
  have hlin3 : ∫ x in zs..Bpp, (1 / a) * (2 * (Bpp - x)) = (1 / a) * ∫ x in zs..Bpp, 2 * (Bpp - x) :=
    intervalIntegral.integral_const_mul _ _
  have hadd : (∫ x in (0:ℝ)..τ, x / a) + (∫ x in τ..zs, x / a) = ∫ x in (0:ℝ)..zs, x / a :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_id.div_const a).intervalIntegrable _ _)
      ((continuous_id.div_const a).intervalIntegrable _ _)
  have hgoal : (B - 5 * e) ^ 2 / (a * (2 * a + 1)) = (1 / a) * (Bpp ^ 2 / (2 * a + 1)) := by
    rw [hBpp]; field_simp
  rw [hgoal, ← hfin, ← hadd, mul_add, mul_add]
  rw [hL1, hL2, hbl, hsplit1, hsplit2, mul_add, mul_add] at hJ
  linarith [hP1, hP2, hP1', hP2', hlin1, hlin2, hlin3]

end Asym
