/-
  Asym.LemmaS3 — **Lemma S is proved** (elementary and quantitative: η = ε²/16), and with it
  the asymptotic lower bound holds without any hypothesis.

  Case K = P(Y) ≥ 0, M = Y − Q(Y) (blue mass of [0,Y]), h = max P − K, d = −min P:
     E ≥ Q(Y)² − ∫P₊ − ∫(K−P)₊ = M² − ∫(P−K)₊ − ∫(−P)₊        (LemmaS1)
       ≥ M² − [h(2M−2d) − h²] − [d(2M−2h) − d²] = (M−h−d)² + 2hd    (LemmaS2)
  while the red-first error at c = Q(Y) is ≤ 2M − 2h and the blue-first error at c = M is
  ≤ 2M − 2d.  If both were > 4r then (M−h−d)² + 2hd > r².   Case K < 0: swap the colours.
-/
import Asym.LemmaS2

open MeasureTheory Set

noncomputable section

namespace Asym

variable {q : ℝ → ℝ}

lemma Pf_Lip1 (hq : Col q) : Lip1 (Pf q) := fun _ _ hxy => Pf_lip hq hxy

lemma Pf_zero (q : ℝ → ℝ) : Pf q 0 = 0 := by simp [Pf, Q]

lemma RedFirst.unswap (hq : Col q) {Y c err : ℝ} (h : RedFirst (fun y => 1 - q y) Y c err) :
    BlueFirst q Y c err := by
  refine ⟨h.1, h.2.1, ?_⟩
  have := h.2.2
  simp only [Q_compl q hq] at this
  linarith

lemma BlueFirst.unswap (hq : Col q) {Y c err : ℝ} (h : BlueFirst (fun y => 1 - q y) Y c err) :
    RedFirst q Y c err := by
  refine ⟨h.1, h.2.1, ?_⟩
  have := h.2.2
  simp only [Q_compl q hq] at this
  linarith

/-- the pointwise identity behind `E ≥ M² − Φ` -/
lemma max_split {x K : ℝ} (hK : 0 ≤ K) :
    max x 0 + max (K - x) 0 = K + (max (x - K) 0 + max (-x) 0) := by
  rcases le_total x 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_left (show 0 ≤ K - x by linarith),
      max_eq_right (show x - K ≤ 0 by linarith), max_eq_left (show (0:ℝ) ≤ -x by linarith)]
    ring
  · rcases le_total x K with h2 | h2
    · rw [max_eq_left h1, max_eq_left (show 0 ≤ K - x by linarith),
        max_eq_right (show x - K ≤ 0 by linarith), max_eq_right (show -x ≤ (0:ℝ) by linarith)]
      ring
    · rw [max_eq_left h1, max_eq_right (show K - x ≤ 0 by linarith),
        max_eq_left (show 0 ≤ x - K by linarith), max_eq_right (show -x ≤ (0:ℝ) by linarith)]
      ring

/-- **Lemma S, quantitative form**, case `Q(Y) ≥ Y/2`:
    `E_{2Y}(q) ≤ r²` gives a red-first or a blue-first threshold on `[0,Y]` within `4r`. -/
theorem lemmaS_nonneg (hq : Col q) {Y r : ℝ} (hY : 0 < Y) (hK : 0 ≤ Pf q Y) (hr : 0 ≤ r)
    (hE : E (2 * Y) q ≤ r ^ 2) :
    ∃ c, RedFirst q Y c (4 * r) ∨ BlueFirst q Y c (4 * r) := by
  have hPc := continuous_Pf hq
  have hlip := Pf_Lip1 hq
  have hP0 := Pf_zero q
  have hMR0 : 0 ≤ Q q Y := Q_nonneg hq hY.le
  have hMRY : Q q Y ≤ Y := Q_le hq hY.le
  have hKdef : Pf q Y = 2 * Q q Y - Y := rfl
  have hLM : Y = Pf q Y + 2 * (Y - Q q Y) := by rw [hKdef]; ring
  -- extremes of P on [0, Y]
  obtain ⟨th, hth, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hY.le) hPc.continuousOn
  obtain ⟨td, htd, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hY.le) hPc.continuousOn
  have hmax' := isMaxOn_iff.1 hmax
  have hmin' := isMinOn_iff.1 hmin
  have hh0 : 0 ≤ Pf q th - Pf q Y := by
    have := hmax' Y (right_mem_Icc.2 hY.le); linarith
  have hd0 : 0 ≤ -Pf q td := by
    have := hmin' 0 (left_mem_Icc.2 hY.le); linarith
  -- the two one-sided excursion bounds
  have hlow := one_sided hPc hlip (L := Y) (K := Pf q Y) (M := Y - Q q Y)
    (h := Pf q th - Pf q Y) (d := -Pf q td) (th := th) (td := td)
    hP0 rfl hK hLM hh0 hth.1 hth.2 (by ring) (fun t ht => by linarith [hmin' t ht])
    htd.1 htd.2 (by ring)
  have hupp := one_sided_up hPc hlip (L := Y) (K := Pf q Y) (M := Y - Q q Y)
    (h := Pf q th - Pf q Y) (d := -Pf q td) (th := th) (td := td)
    hP0 rfl hK hLM hd0 (fun t ht => by linarith [hmax' t ht]) hth.1 hth.2 (by ring)
    htd.1 htd.2 (by ring)
  -- the half-square bound, rewritten as `E ≥ M² − Φ`
  have hEh := E_ge_half hq hY.le
  have hsplit : (∫ t in (0:ℝ)..Y, max (Pf q t) 0) + (∫ t in (0:ℝ)..Y, max (Pf q Y - Pf q t) 0)
      = Pf q Y * Y + ((∫ t in (0:ℝ)..Y, max (Pf q t - Pf q Y) 0)
        + ∫ t in (0:ℝ)..Y, max (-Pf q t) 0) := by
    have c1 : Continuous (fun t => max (Pf q t) 0) := hPc.max continuous_const
    have c2 : Continuous (fun t => max (Pf q Y - Pf q t) 0) :=
      (continuous_const.sub hPc).max continuous_const
    have c3 : Continuous (fun t => max (Pf q t - Pf q Y) 0) :=
      (hPc.sub continuous_const).max continuous_const
    have c4 : Continuous (fun t => max (-Pf q t) 0) := hPc.neg.max continuous_const
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (c3.intervalIntegrable _ _) (c4.intervalIntegrable _ _)]
    simp_rw [max_split hK]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((c3.intervalIntegrable _ _).add (c4.intervalIntegrable _ _)),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- name the quantities
  set M := Y - Q q Y with hM
  set h := Pf q th - Pf q Y with hhdef
  set d := -Pf q td with hddef
  have hKY : Q q Y ^ 2 - Pf q Y * Y = M ^ 2 := by rw [hM, hKdef]; ring
  have hfin : (M - h - d) ^ 2 + 2 * h * d ≤ r ^ 2 := by linarith
  -- errors of the two thresholds
  have hDR : Q q Y - Pf q (Q q Y) ≤ 2 * M - 2 * h := by
    have hA : Pf q Y + h ≤ th := by
      have := (hlip 0 th hth.1).1; rw [hP0] at this; linarith
    have hB : th + h ≤ Y := by have := (hlip th Y hth.2).2; linarith
    rcases le_total th (Q q Y) with h1 | h1
    · have := (hlip th (Q q Y) h1).2; linarith
    · have := (hlip (Q q Y) th h1).1; linarith
  have hDB : M + Pf q M ≤ 2 * M - 2 * d := by
    have hA : d ≤ td := by have := (hlip 0 td htd.1).2; rw [hP0] at this; linarith
    have hB : td + d ≤ 2 * M := by have := (hlip td Y htd.2).1; linarith
    rcases le_total td M with h1 | h1
    · have := (hlip td M h1).1; linarith
    · have := (hlip M td h1).2; linarith
  rcases le_or_gt (2 * M - 2 * h) (4 * r) with hA | hA
  · refine ⟨Q q Y, Or.inl ⟨hMR0, hMRY, ?_⟩⟩
    have : Pf q (Q q Y) = 2 * Q q (Q q Y) - Q q Y := rfl
    linarith
  rcases le_or_gt (2 * M - 2 * d) (4 * r) with hB | hB
  · refine ⟨M, Or.inr ⟨by linarith, by linarith, ?_⟩⟩
    have : Pf q M = 2 * Q q M - M := rfl
    linarith
  -- both errors > 4r is impossible
  exfalso
  rcases le_or_gt (h + d) (M - r) with hs | hs
  · have h1 : r ^ 2 ≤ (M - h - d) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hs) hr, sq_nonneg (M - r - h - d)]
    have h2 : h * d ≤ 0 := by nlinarith
    have h3 : h * d = 0 := le_antisymm h2 (mul_nonneg hh0 hd0)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [h4] at hfin
      nlinarith [mul_pos (show (0:ℝ) < M - d - r by linarith) (show (0:ℝ) < M - d + r by linarith)]
    · rw [h4] at hfin
      nlinarith [mul_pos (show (0:ℝ) < M - h - r by linarith) (show (0:ℝ) < M - h + r by linarith)]
  · have h5 : r < h := by linarith
    have h6 : r < d := by linarith
    nlinarith [mul_pos (sub_pos.2 h5) (sub_pos.2 h6), mul_nonneg hr (show (0:ℝ) ≤ h + d - 2 * r by linarith),
      sq_nonneg (M - h - d)]

/-- **Lemma S holds**, with the explicit `η = ε²/16`. -/
theorem lemmaS_explicit {ε X : ℝ} (hε : 0 < ε) (hX : 0 < X) (hq : Col q)
    (hE : E X q ≤ ε ^ 2 / 16 * X ^ 2) :
    ∃ c, RedFirst q (X / 2) c (ε * X) ∨ BlueFirst q (X / 2) c (ε * X) := by
  have hY : 0 < X / 2 := by positivity
  have hX2 : 2 * (X / 2) = X := by ring
  have hr : 0 ≤ ε * X / 4 := by positivity
  have hEr : E (2 * (X / 2)) q ≤ (ε * X / 4) ^ 2 := by
    rw [hX2]
    calc E X q ≤ ε ^ 2 / 16 * X ^ 2 := hE
      _ = (ε * X / 4) ^ 2 := by ring
  have h4 : 4 * (ε * X / 4) = ε * X := by ring
  rcases le_total 0 (Pf q (X / 2)) with hK | hK
  · obtain ⟨c, hc⟩ := lemmaS_nonneg hq hY hK hr hEr
    rw [h4] at hc
    exact ⟨c, hc⟩
  · have hK' : 0 ≤ Pf (fun y => 1 - q y) (X / 2) := by
      unfold Pf at hK ⊢; rw [Q_compl q hq]; linarith
    have hE' : E (2 * (X / 2)) (fun y => 1 - q y) ≤ (ε * X / 4) ^ 2 := by
      rw [E_swap]; exact hEr
    obtain ⟨c, hc⟩ := lemmaS_nonneg hq.swap hY hK' hr hE'
    rw [h4] at hc
    rcases hc with hc | hc
    · exact ⟨c, Or.inr (RedFirst.unswap hq hc)⟩
    · exact ⟨c, Or.inl (BlueFirst.unswap hq hc)⟩

theorem lemmaS_holds : LemmaS := by
  intro ε hε
  exact ⟨ε ^ 2 / 16, by positivity, fun X hX q hq hE => lemmaS_explicit hε hX hq hE⟩

/-- **Explicit threshold**: with `ε = min(τ/400, 1/32768)`, every `a ≥ max(16384, 128/τ, 2/ε)`
    has `J ≥ (1 − τ)/(8a²)` for all colourings (Lemma S with `η = ε²/16`). -/
theorem asymptotic_lower_explicit {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) {a : ℝ}
    (ha : max (max 16384 (128 / τ)) (2 / min (τ / 400) (1 / 32768)) ≤ a)
    {μ q ρ : ℝ → ℝ} (hμ : Col μ) (hq : Col q) (hρ : Col ρ) :
    (1 - τ) / (8 * a ^ 2) ≤ J a μ q ρ := by
  set ε := min (τ / 400) (1 / 32768) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have ha2 : 2 / ε ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha2
  have hηa : 1 / (4 * a ^ 2) ≤ ε ^ 2 / 16 := by
    have h1 : 2 ≤ a * ε := by rwa [div_le_iff₀ hε0] at ha2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact asymptotic_lower_core hτ0 hτ1 (η := ε ^ 2 / 16) (by positivity)
    (fun X hX q hq hE => lemmaS_explicit hε0 hX hq hE) (le_trans (le_max_left _ _) ha) hηa
    hμ hq hρ

/-- **Explicit rate**: for `a ≥ 2¹⁶ = 65536` and every colouring,  `8a²·J ≥ 1 − 800/a`. -/
theorem asymptotic_rate {a : ℝ} (ha : 65536 ≤ a) {μ q ρ : ℝ → ℝ}
    (hμ : Col μ) (hq : Col q) (hρ : Col ρ) :
    (1 - 800 / a) / (8 * a ^ 2) ≤ J a μ q ρ := by
  have ha0 : 0 < a := by linarith
  have hτ0 : 0 < 800 / a := by positivity
  have hτ1 : 800 / a < 1 / 10 := by
    rw [div_lt_div_iff₀ ha0 (by norm_num)]; linarith
  have hε : min (800 / a / 400) (1 / 32768) = 2 / a := by
    have e1 : 800 / a / 400 = 2 / a := by field_simp; ring
    rw [e1, min_eq_left]
    rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  apply asymptotic_lower_explicit hτ0 hτ1 _ hμ hq hρ
  rw [hε]
  have e2 : 128 / (800 / a) = 4 * a / 25 := by field_simp; ring
  have e3 : 2 / (2 / a) = a := by field_simp
  rw [e2, e3]
  exact max_le (max_le (by linarith) (by linarith)) le_rfl

/-- **The asymptotic lower bound, unconditionally**:
    for every `τ ∈ (0, 1/10)` there is `a₀` with `J ≥ (1 − τ)/(8a²)` for all `a ≥ a₀`
    and all colourings. -/
theorem asymptotic_lower_unconditional {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) :
    ∃ a₀ : ℝ, ∀ a : ℝ, a₀ ≤ a → ∀ μ q ρ : ℝ → ℝ, Col μ → Col q → Col ρ →
      (1 - τ) / (8 * a ^ 2) ≤ J a μ q ρ :=
  asymptotic_lower lemmaS_holds hτ0 hτ1

end Asym
