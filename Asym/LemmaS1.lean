/-
  Asym.LemmaS1 — Lemma S, step 1 (PROOF_ASYMPTOTIC.md §3, elementary proof):
  keep only the pairs inside the half-square [0,Y]², Y = X/2.

    * sums ω ≤ Y lose nothing, and  min(RR,BB) = RR − P(ω)₊,  P(t) = 2Q(t) − t;
    * sums ω ∈ [Y,2Y]: the restricted counts satisfy  RRh − BBh = K − P(ω − Y),  K = P(Y);
    * Fubini on the square:  ∫₀^Y RR + ∫_Y^{2Y} RRh = Q(Y)².

  Consequence (`E_ge_half`):   E_{2Y}(q) ≥ Q(Y)² − ∫₀^Y P₊ − ∫₀^Y (K − P)₊.
-/
import Asym.Main

open MeasureTheory Set

noncomputable section

namespace Asym

variable {q r : ℝ → ℝ}

/-- `P(t) = 2Q(t) − t`: red minus blue mass on `[0,t]` -/
def Pf (q : ℝ → ℝ) (t : ℝ) : ℝ := 2 * Q q t - t

lemma Pf_lip (hq : Col q) {x y : ℝ} (hxy : x ≤ y) :
    Pf q y - Pf q x ≤ y - x ∧ Pf q x - Pf q y ≤ y - x := by
  have h1 := Q_mono hq hxy
  have h2 := Q_lip hq hxy
  unfold Pf; constructor <;> linarith

lemma continuous_Pf (hq : Col q) : Continuous (Pf q) := by
  unfold Pf
  exact (continuous_const.mul (continuous_Q hq)).sub continuous_id

/-! ## The half-square kernel -/

/-- pairs `(ξ, ω − ξ)` with both parts in `[0,Y]` (for `0 ≤ ξ ≤ Y`): `ω − Y < ξ ≤ ω` -/
def Hk (q : ℝ → ℝ) (Y ω ξ : ℝ) : ℝ := if ω - Y < ξ ∧ ξ ≤ ω then q ξ * q (ω - ξ) else 0

lemma Hk_meas (hq : Col q) (Y : ℝ) : Measurable (fun p : ℝ × ℝ => Hk q Y p.1 p.2) := by
  unfold Hk
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  · exact (hq.meas.comp measurable_snd).mul (hq.meas.comp (measurable_fst.sub measurable_snd))

lemma Hk_abs (hq : Col q) (Y ω ξ : ℝ) : |Hk q Y ω ξ| ≤ 1 := by
  unfold Hk; split_ifs
  · exact abs_mul_le_one (hq.abs_le ξ) (hq.abs_le (ω - ξ))
  · simp

lemma ii_Hk_ξ (hq : Col q) (Y ω u v : ℝ) :
    IntervalIntegrable (fun ξ => Hk q Y ω ξ) volume u v :=
  ii_of_bound ((Hk_meas hq Y).comp (measurable_const.prodMk measurable_id))
    (fun ξ => Hk_abs hq Y ω ξ) u v

lemma ii_Hk_ω (hq : Col q) (Y ξ u v : ℝ) :
    IntervalIntegrable (fun ω => Hk q Y ω ξ) volume u v :=
  ii_of_bound ((Hk_meas hq Y).comp (measurable_id.prodMk measurable_const))
    (fun ω => Hk_abs hq Y ω ξ) u v

lemma abs_int_Hk_le (hq : Col q) (Y ω : ℝ) (hY : 0 ≤ Y) :
    |∫ ξ in (0:ℝ)..Y, Hk q Y ω ξ| ≤ Y := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Y) (C := 1)
    (f := fun ξ => Hk q Y ω ξ) (fun ξ _ => by simpa [Real.norm_eq_abs] using Hk_abs hq Y ω ξ)
  simpa [Real.norm_eq_abs, abs_of_nonneg hY] using h

/-- for `ω ≤ Y` the kernel gives the full count `RR` -/
lemma Hk_int_lo (hq : Col q) {Y ω : ℝ} (hω0 : 0 ≤ ω) (hωY : ω ≤ Y) :
    ∫ ξ in (0:ℝ)..Y, Hk q Y ω ξ = RR q ω := by
  have hi := ii_Hk_ξ hq Y ω
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ω) (hi ω Y)]
  have h2 : ∫ ξ in ω..Y, Hk q Y ω ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hωY] at hξ
    simp only [Hk]; rw [if_neg (fun h => by linarith [h.2, hξ.1])]
  rw [h2, add_zero]
  unfold RR
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
  rw [Set.uIoc_of_le hω0] at hξ
  simp only [Hk]; rw [if_pos ⟨by linarith [hξ.1], hξ.2⟩]

/-- for `Y ≤ ω ≤ 2Y` the kernel gives the restricted count over `ξ ∈ [ω − Y, Y]` -/
lemma Hk_int_hi (hq : Col q) {Y ω : ℝ} (hYω : Y ≤ ω) (hω2 : ω ≤ 2 * Y) :
    ∫ ξ in (0:ℝ)..Y, Hk q Y ω ξ = ∫ ξ in (ω - Y)..Y, q ξ * q (ω - ξ) := by
  have hi := ii_Hk_ξ hq Y ω
  have hY0 : 0 ≤ ω - Y := by linarith
  have hY1 : ω - Y ≤ Y := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (ω - Y)) (hi (ω - Y) Y)]
  have h1 : ∫ ξ in (0:ℝ)..(ω - Y), Hk q Y ω ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
    rw [Set.uIoc_of_le hY0] at hξ
    simp only [Hk]; rw [if_neg (fun h => by linarith [h.1, hξ.2])]
  rw [h1, zero_add]
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun ξ hξ => ?_)
  rw [Set.uIoc_of_le hY1] at hξ
  simp only [Hk]; rw [if_pos ⟨hξ.1, by linarith [hξ.2]⟩]

/-- for `0 ≤ ξ ≤ Y`, integrating the kernel in `ω` gives `q(ξ) Q(Y)` -/
lemma Hk_int_ω (hq : Col q) {Y ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξY : ξ ≤ Y) :
    ∫ ω in (0:ℝ)..(2 * Y), Hk q Y ω ξ = q ξ * Q q Y := by
  have hi := ii_Hk_ω hq Y ξ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ξ) (hi ξ (2 * Y)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi ξ (ξ + Y)) (hi (ξ + Y) (2 * Y))]
  have h1 : ∫ ω in (0:ℝ)..ξ, Hk q Y ω ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    filter_upwards [(Set.countable_singleton ξ).ae_notMem volume] with ω hω hmem
    rw [Set.uIoc_of_le hξ0] at hmem
    have hne : ω ≠ ξ := by simpa using hω
    have hlt : ω < ξ := lt_of_le_of_ne hmem.2 hne
    simp only [Hk]; rw [if_neg (fun h => by linarith [h.2])]
  have h3 : ∫ ω in (ξ + Y)..(2 * Y), Hk q Y ω ξ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro ω hω
    rw [Set.uIcc_of_le (by linarith)] at hω
    simp only [Hk]; rw [if_neg (fun h => by linarith [h.1, hω.1])]
  have h2 : ∫ ω in ξ..(ξ + Y), Hk q Y ω ξ = ∫ ω in ξ..(ξ + Y), q ξ * q (ω - ξ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (ξ + Y)).ae_notMem volume] with ω hω hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hne : ω ≠ ξ + Y := by simpa using hω
    have hlt : ω < ξ + Y := lt_of_le_of_ne hmem.2 hne
    simp only [Hk]; rw [if_pos ⟨by linarith, hmem.1.le⟩]
  rw [h1, h2, h3, zero_add, add_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => q x) ξ, sub_self, add_sub_cancel_left]
  rfl

/-- Fubini for the kernel on a rectangle -/
lemma Hk_swap (hq : Col q) (Y A B : ℝ) :
    ∫ ω in (0:ℝ)..A, ∫ ξ in (0:ℝ)..B, Hk q Y ω ξ
      = ∫ ξ in (0:ℝ)..B, ∫ ω in (0:ℝ)..A, Hk q Y ω ξ := by
  apply intervalIntegral_intervalIntegral_swap
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_ne_top ?_ ?_ <;>
      · rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · exact (Hk_meas hq Y).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun p => by
      simpa [Real.norm_eq_abs, Function.uncurry] using Hk_abs hq Y p.1 p.2)

/-- **the square** `[0,Y]²`: `∫₀^{2Y} (restricted count) = Q(Y)²` -/
lemma Hk_square (hq : Col q) {Y : ℝ} (hY : 0 ≤ Y) :
    ∫ ω in (0:ℝ)..(2 * Y), ∫ ξ in (0:ℝ)..Y, Hk q Y ω ξ = Q q Y ^ 2 := by
  rw [Hk_swap hq Y (2 * Y) Y]
  have e : ∫ ξ in (0:ℝ)..Y, ∫ ω in (0:ℝ)..(2 * Y), Hk q Y ω ξ
      = ∫ ξ in (0:ℝ)..Y, q ξ * Q q Y := by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [Set.uIcc_of_le hY] at hξ
    exact Hk_int_ω hq hξ.1 hξ.2
  rw [e, intervalIntegral.integral_mul_const]
  unfold Q; ring

/-! ## The restricted counts on `[Y, 2Y]` -/

/-- restricting the pairs can only lower the count -/
lemma RRh_le (hr : Col r) {Y ω : ℝ} (hYω : Y ≤ ω) (hω2 : ω ≤ 2 * Y) :
    ∫ ξ in (ω - Y)..Y, r ξ * r (ω - ξ) ≤ RR r ω := by
  unfold RR
  apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
  · exact Filter.Eventually.of_forall (fun ξ => mul_nonneg (hr.nonneg _) (hr.nonneg _))
  · exact ii_conv hr ω 0 ω

/-- two-colour cancellation for the restricted counts -/
lemma RRh_sub_BBh (hr : Col r) (Y ω : ℝ) :
    (∫ ξ in (ω - Y)..Y, r ξ * r (ω - ξ)) - (∫ ξ in (ω - Y)..Y, (1 - r ξ) * (1 - r (ω - ξ)))
      = 2 * (Q r Y - Q r (ω - Y)) - (2 * Y - ω) := by
  have h1 : IntervalIntegrable (fun ξ => r ξ * r (ω - ξ)) volume (ω - Y) Y := ii_conv hr ω _ _
  have h2 : IntervalIntegrable (fun ξ => (1 - r ξ) * (1 - r (ω - ξ))) volume (ω - Y) Y :=
    ii_conv hr.compl ω _ _
  rw [← intervalIntegral.integral_sub h1 h2]
  have e : ∀ ξ, r ξ * r (ω - ξ) - (1 - r ξ) * (1 - r (ω - ξ)) = (r ξ + r (ω - ξ)) - 1 := by
    intro ξ; ring
  simp_rw [e]
  have hr1 : IntervalIntegrable r volume (ω - Y) Y := ii_col hr _ _
  have hr2 : IntervalIntegrable (fun ξ => r (ω - ξ)) volume (ω - Y) Y := ii_rev hr ω _ _
  have hrev : ∫ ξ in (ω - Y)..Y, r (ω - ξ) = Q r Y - Q r (ω - Y) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => r x), sub_sub_cancel, Q_sub hr]
  have hdir : ∫ ξ in (ω - Y)..Y, r ξ = Q r Y - Q r (ω - Y) := (Q_sub hr _ _).symm
  rw [intervalIntegral.integral_sub (hr1.add hr2) intervalIntegrable_const,
    intervalIntegral.integral_add hr1 hr2, hrev, hdir]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-! ## The half-square bound -/

/-- **Half-square bound** (Lemma S, step 1):
    `E_{2Y}(q) ≥ Q(Y)² − ∫₀^Y P₊ − ∫₀^Y (K − P)₊`,  `P = Pf q`, `K = P(Y)`. -/
theorem E_ge_half (hq : Col q) {Y : ℝ} (hY : 0 ≤ Y) :
    Q q Y ^ 2 - (∫ t in (0:ℝ)..Y, max (Pf q t) 0)
      - (∫ t in (0:ℝ)..Y, max (Pf q Y - Pf q t) 0) ≤ E (2 * Y) q := by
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
  have hmin_m : Measurable (fun ω => min (RR q ω) (BB q ω)) :=
    (measurable_RR hq).min (measurable_BB hq)
  have hmin_i : ∀ u v, 0 ≤ u → u ≤ v →
      IntervalIntegrable (fun ω => min (RR q ω) (BB q ω)) volume u v := by
    intro u v hu huv
    refine ii_of_bound_on hmin_m huv (C := v) (fun ω hω => ?_)
    have h0 : 0 ≤ min (RR q ω) (BB q ω) :=
      le_min (RR_nonneg hq (hu.trans hω.1)) (BB_nonneg hq (hu.trans hω.1))
    have h1 : min (RR q ω) (BB q ω) ≤ ω := (min_le_left _ _).trans (RR_le hq (hu.trans hω.1))
    rw [abs_of_nonneg h0]; linarith [hω.2]
  have hY2 : Y ≤ 2 * Y := by linarith
  -- split E at Y
  have hE : E (2 * Y) q = (∫ ω in (0:ℝ)..Y, min (RR q ω) (BB q ω))
      + ∫ ω in Y..(2 * Y), min (RR q ω) (BB q ω) := by
    unfold E
    rw [intervalIntegral.integral_add_adjacent_intervals (hmin_i 0 Y le_rfl hY)
      (hmin_i Y (2 * Y) hY hY2)]
  -- lower half: nothing is lost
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
  -- upper half: keep only the pairs in the square
  have hupp : ∫ ω in Y..(2 * Y), (RRk ω - max (Pf q Y - Pf q (ω - Y)) 0)
      ≤ ∫ ω in Y..(2 * Y), min (RR q ω) (BB q ω) := by
    refine intervalIntegral.integral_mono_on hY2 ((hRRk_i _ _).sub (hB_c.intervalIntegrable _ _))
      (hmin_i Y (2 * Y) hY hY2) (fun ω hω => ?_)
    simp only [hRRk]
    rw [Hk_int_hi hq hω.1 hω.2]
    have hx : ∫ ξ in (ω - Y)..Y, q ξ * q (ω - ξ) ≤ RR q ω := RRh_le hq hω.1 hω.2
    have hy : ∫ ξ in (ω - Y)..Y, (1 - q ξ) * (1 - q (ω - ξ)) ≤ BB q ω :=
      RRh_le hq.compl hω.1 hω.2
    have hxy := RRh_sub_BBh hq Y ω
    have hPP : Pf q Y - Pf q (ω - Y) = 2 * (Q q Y - Q q (ω - Y)) - (2 * Y - ω) := by
      unfold Pf; ring
    have hm1 := le_max_right (Pf q Y - Pf q (ω - Y)) 0
    have hm2 := le_max_left (Pf q Y - Pf q (ω - Y)) 0
    exact le_min (by linarith) (by linarith)
  -- assemble
  have hshift : ∫ ω in Y..(2 * Y), max (Pf q Y - Pf q (ω - Y)) 0
      = ∫ t in (0:ℝ)..Y, max (Pf q Y - Pf q t) 0 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => max (Pf q Y - Pf q t) 0) Y, sub_self,
      show (2:ℝ) * Y - Y = Y by ring]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hRRk_i 0 Y) (hRRk_i Y (2 * Y))
  rw [intervalIntegral.integral_sub (hRRk_i _ _) (hA_c.intervalIntegrable _ _)] at hlow
  rw [intervalIntegral.integral_sub (hRRk_i _ _) (hB_c.intervalIntegrable _ _), hshift] at hupp
  rw [hE]
  linarith

end Asym
