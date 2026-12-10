/-
  Asym.Bal1 — Theorem G (second order for all colourings), part 1
  (SECOND_ORDER.md §6.1, tools (B1) and (B2)).

  (B1) the exact splitting  c·RR + (1−c)·BB = min(RR,BB) + c·P₊ + (1−c)·P₋,  P = RR − BB = 2Q − ω,
       hence  J ≥ E_a(r) + ∫₀^u μ(aω) P₊ + ∫_v^1 (1 − μ(aω)) P₋   (0 ≤ u ≤ v ≤ 1 ≤ a);
  (B2) the half-square bound of Lemma S, keeping the outer pairs on [Y, 2Y]:
       E_{2Y}(r) ≥ Q(Y)² − ∫₀^Y P₊ − ∫₀^Y (K − P)₊ + ∫_Y^{2Y} min(RRe, BBe).
-/
import Asym.Thr6

open MeasureTheory Set

noncomputable section

namespace Asym

variable {μ q ρ r : ℝ → ℝ} {a : ℝ}

/-! ## (B1) the exact splitting -/

lemma cost_split (hr : Col r) {ω : ℝ} (hω : ω ≤ 1) :
    cost a μ ρ r ω = min (RR r ω) (BB r ω) + μ (a * ω) * max (Pf r ω) 0
      + (1 - μ (a * ω)) * max (-Pf r ω) 0 := by
  have hP : Pf r ω = RR r ω - BB r ω := by have h := RR_sub_BB hr ω; unfold Pf; linarith
  unfold cost; rw [if_pos hω, hP]
  rcases le_total (RR r ω) (BB r ω) with hle | hle
  · rw [min_eq_left hle, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right hle, max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma measurable_min_RR_BB (hr : Col r) : Measurable (fun ω => min (RR r ω) (BB r ω)) :=
  (measurable_RR hr).min (measurable_BB hr)

lemma ii_min_RR_BB (hr : Col r) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun ω => min (RR r ω) (BB r ω)) volume u v := by
  refine ii_of_bound_on (measurable_min_RR_BB hr) huv (C := v) (fun ω hω => ?_)
  have h0 : 0 ≤ min (RR r ω) (BB r ω) :=
    le_min (RR_nonneg hr (hu.trans hω.1)) (BB_nonneg hr (hu.trans hω.1))
  have h1 : min (RR r ω) (BB r ω) ≤ ω := (min_le_left _ _).trans (RR_le hr (hu.trans hω.1))
  rw [abs_of_nonneg h0]; linarith [hω.2]

lemma ii_mu_pos (hμ : Col μ) (hr : Col r) (u v : ℝ) :
    IntervalIntegrable (fun ω => μ (a * ω) * max (Pf r ω) 0) volume u v := by
  have hc : Continuous (fun ω => max (Pf r ω) 0) := (continuous_Pf hr).max continuous_const
  have hm : Measurable (fun ω => μ (a * ω)) := hμ.meas.comp (measurable_const_mul a)
  exact (ii_of_bound (C := 1) hm (fun _ => hμ.abs_le _) u v).mul_continuousOn hc.continuousOn

lemma ii_nu_neg (hμ : Col μ) (hr : Col r) (u v : ℝ) :
    IntervalIntegrable (fun ω => (1 - μ (a * ω)) * max (-Pf r ω) 0) volume u v := by
  have hc : Continuous (fun ω => max (-Pf r ω) 0) := (continuous_Pf hr).neg.max continuous_const
  have hm : Measurable (fun ω => 1 - μ (a * ω)) :=
    measurable_const.sub (hμ.meas.comp (measurable_const_mul a))
  exact (ii_of_bound (C := 1) hm (fun _ => (hμ.compl).abs_le _) u v).mul_continuousOn
    hc.continuousOn

/-- **(B1)**: `J ≥ E_a(r) + W₀ + W₁` with `W₀ = ∫₀^u μ(aω) P₊`, `W₁ = ∫_v^1 (1 − μ(aω)) P₋` -/
theorem J_ge_split (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) {u v : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    E a (rd a μ q) + (∫ ω in (0:ℝ)..u, μ (a * ω) * max (Pf (rd a μ q) ω) 0)
      + (∫ ω in v..1, (1 - μ (a * ω)) * max (-Pf (rd a μ q) ω) 0) ≤ J a μ q ρ := by
  set r := rd a μ q with hrdef
  have hr : Col r := Col.rd ha hμ hq
  have iic : ∀ x y : ℝ, 0 ≤ x → x ≤ y → IntervalIntegrable (cost a μ ρ r) volume x y :=
    fun x y hx hxy => ii_cost hμ hρ hr hx hxy
  have iim : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      IntervalIntegrable (fun ω => min (RR r ω) (BB r ω)) volume x y :=
    fun x y hx hxy => ii_min_RR_BB hr hx hxy
  have hv0 : 0 ≤ v := hu0.trans huv
  -- split both integrals at u, v, 1
  have hJ : J a μ q ρ = (∫ ω in (0:ℝ)..u, cost a μ ρ r ω) + (∫ ω in u..v, cost a μ ρ r ω)
      + (∫ ω in v..1, cost a μ ρ r ω) + ∫ ω in (1:ℝ)..a, cost a μ ρ r ω := by
    unfold J
    rw [← intervalIntegral.integral_add_adjacent_intervals (iic 0 u le_rfl hu0)
        (iic u a hu0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (iic u v hu0 huv)
        (iic v a hv0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (iic v 1 hv0 hv1)
        (iic 1 a (by norm_num) ha)]
    ring
  have hE : E a r = (∫ ω in (0:ℝ)..u, min (RR r ω) (BB r ω))
      + (∫ ω in u..v, min (RR r ω) (BB r ω)) + (∫ ω in v..1, min (RR r ω) (BB r ω))
      + ∫ ω in (1:ℝ)..a, min (RR r ω) (BB r ω) := by
    unfold E
    rw [← intervalIntegral.integral_add_adjacent_intervals (iim 0 u le_rfl hu0)
        (iim u a hu0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (iim u v hu0 huv)
        (iim v a hv0 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (iim v 1 hv0 hv1)
        (iim 1 a (by norm_num) ha)]
    ring
  have h1 : (∫ ω in (0:ℝ)..u, min (RR r ω) (BB r ω))
      + (∫ ω in (0:ℝ)..u, μ (a * ω) * max (Pf r ω) 0) ≤ ∫ ω in (0:ℝ)..u, cost a μ ρ r ω := by
    rw [← intervalIntegral.integral_add (iim 0 u le_rfl hu0) (ii_mu_pos hμ hr 0 u)]
    apply intervalIntegral.integral_mono_on hu0 ((iim 0 u le_rfl hu0).add (ii_mu_pos hμ hr 0 u))
      (iic 0 u le_rfl hu0)
    intro ω hω
    rw [cost_split hr (by linarith [hω.2])]
    have : 0 ≤ (1 - μ (a * ω)) * max (-Pf r ω) 0 :=
      mul_nonneg (by linarith [hμ.le_one (a * ω)]) (le_max_right _ _)
    linarith
  have h2 : (∫ ω in u..v, min (RR r ω) (BB r ω)) ≤ ∫ ω in u..v, cost a μ ρ r ω :=
    intervalIntegral.integral_mono_on huv (iim u v hu0 huv) (iic u v hu0 huv)
      (fun ω _ => cost_ge_min hμ hρ ω)
  have h3 : (∫ ω in v..1, min (RR r ω) (BB r ω))
      + (∫ ω in v..1, (1 - μ (a * ω)) * max (-Pf r ω) 0) ≤ ∫ ω in v..1, cost a μ ρ r ω := by
    rw [← intervalIntegral.integral_add (iim v 1 hv0 hv1) (ii_nu_neg hμ hr v 1)]
    apply intervalIntegral.integral_mono_on hv1 ((iim v 1 hv0 hv1).add (ii_nu_neg hμ hr v 1))
      (iic v 1 hv0 hv1)
    intro ω hω
    rw [cost_split hr hω.2]
    have : 0 ≤ μ (a * ω) * max (Pf r ω) 0 := mul_nonneg (hμ.nonneg _) (le_max_right _ _)
    linarith
  have h4 : (∫ ω in (1:ℝ)..a, min (RR r ω) (BB r ω)) ≤ ∫ ω in (1:ℝ)..a, cost a μ ρ r ω :=
    intervalIntegral.integral_mono_on ha (iim 1 a (by norm_num) ha) (iic 1 a (by norm_num) ha)
      (fun ω _ => cost_ge_min hμ hρ ω)
  rw [hJ, hE]
  linarith

/-! ## (B2) the half-square bound with the outer pairs -/

/-- outer pairs at a sum `ω ∈ [Y, 2Y]` (one part above `Y`): full count minus square count -/
def RRe (r : ℝ → ℝ) (Y ω : ℝ) : ℝ := RR r ω - ∫ ξ in (0:ℝ)..Y, Hk r Y ω ξ

/-- the same for blue pairs -/
def BBe (r : ℝ → ℝ) (Y ω : ℝ) : ℝ := RRe (fun x => 1 - r x) Y ω

lemma measurable_RRe (hr : Col r) (Y : ℝ) : Measurable (RRe r Y) :=
  (measurable_RR hr).sub (measurable_int_const (F := fun ω ξ => Hk r Y ω ξ) (Hk_meas hr Y) 0 Y)

lemma ii_min_RRe (hr : Col r) {Y : ℝ} (hY : 0 ≤ Y) :
    IntervalIntegrable (fun ω => min (RRe r Y ω) (BBe r Y ω)) volume Y (2 * Y) := by
  refine ii_of_bound_on ((measurable_RRe hr Y).min (measurable_RRe hr.compl Y))
    (by linarith) (C := 3 * Y) (fun ω hω => ?_)
  have hω0 : 0 ≤ ω := by linarith [hω.1]
  have b1 := abs_int_Hk_le hr Y ω hY
  have b2 := abs_int_Hk_le hr.compl Y ω hY
  have r0 := RR_nonneg hr hω0
  have r1 := RR_le hr hω0
  have s0 := BB_nonneg hr hω0
  have s1 := BB_le hr hω0
  have e1 : RRe r Y ω = RR r ω - ∫ ξ in (0:ℝ)..Y, Hk r Y ω ξ := rfl
  have e2 : BBe r Y ω = BB r ω - ∫ ξ in (0:ℝ)..Y, Hk (fun x => 1 - r x) Y ω ξ := rfl
  rw [abs_le] at b1 b2 ⊢
  constructor
  · have : -(3 * Y) ≤ RRe r Y ω := by rw [e1]; linarith [hω.2]
    have : -(3 * Y) ≤ BBe r Y ω := by rw [e2]; linarith [hω.2]
    exact le_min (by assumption) (by assumption)
  · exact (min_le_left _ _).trans (by rw [e1]; linarith [hω.2])

/-- **(B2)**: the half-square bound of Lemma S, keeping the outer pairs on `[Y, 2Y]` -/
theorem E_ge_half_ext (hq : Col q) {Y : ℝ} (hY : 0 ≤ Y) :
    Q q Y ^ 2 - (∫ t in (0:ℝ)..Y, max (Pf q t) 0)
      - (∫ t in (0:ℝ)..Y, max (Pf q Y - Pf q t) 0)
      + (∫ ω in Y..(2 * Y), min (RRe q Y ω) (BBe q Y ω)) ≤ E (2 * Y) q := by
  have hsq := Hk_square hq hY
  set RRk : ℝ → ℝ := fun ω => ∫ ξ in (0:ℝ)..Y, Hk q Y ω ξ with hRRk
  have hRRk_m : Measurable RRk :=
    measurable_int_const (F := fun ω ξ => Hk q Y ω ξ) (Hk_meas hq Y) 0 Y
  have hRRk_i : ∀ u v, IntervalIntegrable RRk volume u v :=
    fun u v => ii_of_bound hRRk_m (fun ω => abs_int_Hk_le hq Y ω hY) u v
  have hPc := continuous_Pf hq
  have hA_c : Continuous (fun t => max (Pf q t) 0) := hPc.max continuous_const
  have hB_c : Continuous (fun ω => max (Pf q Y - Pf q (ω - Y)) 0) :=
    (continuous_const.sub (hPc.comp (continuous_sub_right Y))).max continuous_const
  have hY2 : Y ≤ 2 * Y := by linarith
  have hext_i := ii_min_RRe hq hY
  have hE : E (2 * Y) q = (∫ ω in (0:ℝ)..Y, min (RR q ω) (BB q ω))
      + ∫ ω in Y..(2 * Y), min (RR q ω) (BB q ω) := by
    unfold E
    rw [intervalIntegral.integral_add_adjacent_intervals (ii_min_RR_BB hq le_rfl hY)
      (ii_min_RR_BB hq hY hY2)]
  have hlow : ∫ ω in (0:ℝ)..Y, min (RR q ω) (BB q ω)
      = ∫ ω in (0:ℝ)..Y, (RRk ω - max (Pf q ω) 0) := by
    apply intervalIntegral.integral_congr
    intro ω hω
    rw [Set.uIcc_of_le hY] at hω
    simp only [hRRk]
    rw [Hk_int_lo hq hω.1 hω.2]
    have := RR_sub_BB hq ω
    unfold Pf
    rcases le_total (RR q ω) (BB q ω) with h | h
    · rw [min_eq_left h, max_eq_right (show 2 * Q q ω - ω ≤ 0 by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (show 0 ≤ 2 * Q q ω - ω by linarith)]; linarith
  have hupp : ∫ ω in Y..(2 * Y), (RRk ω - max (Pf q Y - Pf q (ω - Y)) 0
        + min (RRe q Y ω) (BBe q Y ω))
      ≤ ∫ ω in Y..(2 * Y), min (RR q ω) (BB q ω) := by
    refine intervalIntegral.integral_mono_on hY2
      (((hRRk_i _ _).sub (hB_c.intervalIntegrable _ _)).add hext_i)
      (ii_min_RR_BB hq hY hY2) (fun ω hω => ?_)
    have e1 : RRe q Y ω = RR q ω - RRk ω := rfl
    have e2 : BBe q Y ω = BB q ω - ∫ ξ in (0:ℝ)..Y, Hk (fun x => 1 - q x) Y ω ξ := rfl
    have k1 : RRk ω = ∫ ξ in (ω - Y)..Y, q ξ * q (ω - ξ) := Hk_int_hi hq hω.1 hω.2
    have k2 : (∫ ξ in (0:ℝ)..Y, Hk (fun x => 1 - q x) Y ω ξ)
        = ∫ ξ in (ω - Y)..Y, (1 - q ξ) * (1 - q (ω - ξ)) := Hk_int_hi hq.compl hω.1 hω.2
    have hxy := RRh_sub_BBh hq Y ω
    have hPP : Pf q Y - Pf q (ω - Y) = 2 * (Q q Y - Q q (ω - Y)) - (2 * Y - ω) := by
      unfold Pf; ring
    rw [e2, k2]
    rw [e1, k1]
    set A := ∫ ξ in (ω - Y)..Y, q ξ * q (ω - ξ)
    set B := ∫ ξ in (ω - Y)..Y, (1 - q ξ) * (1 - q (ω - ξ))
    have hm1 := le_max_right (Pf q Y - Pf q (ω - Y)) 0
    have hm2 := le_max_left (Pf q Y - Pf q (ω - Y)) 0
    have hAB : A - B = Pf q Y - Pf q (ω - Y) := by rw [hPP]; linarith
    -- min(A + x, B + y) ≥ min(A, B) + min(x, y), and min(A, B) = A − (A − B)₊
    have key : A - max (Pf q Y - Pf q (ω - Y)) 0 + min (RR q ω - A) (BB q ω - B)
        ≤ min (RR q ω) (BB q ω) := by
      rcases le_total (RR q ω - A) (BB q ω - B) with h | h
      · rw [min_eq_left h]
        exact le_min (by linarith) (by linarith)
      · rw [min_eq_right h]
        exact le_min (by linarith) (by linarith)
    exact key
  have hshift : ∫ ω in Y..(2 * Y), max (Pf q Y - Pf q (ω - Y)) 0
      = ∫ t in (0:ℝ)..Y, max (Pf q Y - Pf q t) 0 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => max (Pf q Y - Pf q t) 0) Y, sub_self,
      show (2:ℝ) * Y - Y = Y by ring]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hRRk_i 0 Y) (hRRk_i Y (2 * Y))
  rw [intervalIntegral.integral_sub (hRRk_i _ _) (hA_c.intervalIntegrable _ _)] at hlow
  rw [intervalIntegral.integral_add ((hRRk_i _ _).sub (hB_c.intervalIntegrable _ _)) hext_i,
    intervalIntegral.integral_sub (hRRk_i _ _) (hB_c.intervalIntegrable _ _), hshift] at hupp
  rw [hE]
  linarith

end Asym
