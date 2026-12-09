/-
  Asym.LemmaS2 — Lemma S, step 2: the excursion lemma (PROOF_ASYMPTOTIC.md §3).

  P 1-Lipschitz, P(0) = 0, P(L) = K ≥ 0, L = K + 2M.  Let K + h = P(t_h) = max P and
  −d = P(t_d) = min P on [0, L].  Then
        ∫₀^L (−P)₊ ≤ d(2M − 2h) − d²,          ∫₀^L (P − K)₊ ≤ h(2M − 2d) − h².
  The dip (−P)₊ lives in [0, 2M] outside the window [t_h − K − h, t_h + K + h] (P ≥ 0 there),
  so on at most 2M − 2h of length; it is a tent of height d on the piece that contains t_d.
  The second bound is the first one for the reflected path t ↦ K − P(L − t).
-/
import Asym.LemmaS1

open MeasureTheory Set

noncomputable section

namespace Asym

/-- 1-Lipschitz -/
def Lip1 (P : ℝ → ℝ) : Prop := ∀ x y, x ≤ y → P y - P x ≤ y - x ∧ P x - P y ≤ y - x

/-- a continuous function below a constant -/
lemma int_le_const' {f : ℝ → ℝ} (hf : Continuous f) {α β c : ℝ} (hαβ : α ≤ β)
    (hb : ∀ t ∈ Icc α β, f t ≤ c) : ∫ t in α..β, f t ≤ c * (β - α) := by
  have h := intervalIntegral.integral_mono_on hαβ (hf.intervalIntegrable (μ := volume) α β)
    intervalIntegrable_const hb
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- a capped tent: `f ≤ min(c, t − α, β − t)` on `[α, β]` with `β − α ≥ 2c` -/
lemma int_tent {f : ℝ → ℝ} (hf : Continuous f) {α β c : ℝ} (hc : 0 ≤ c)
    (hαβ : α + 2 * c ≤ β)
    (h1 : ∀ t ∈ Icc α β, f t ≤ c) (h2 : ∀ t ∈ Icc α β, f t ≤ t - α)
    (h3 : ∀ t ∈ Icc α β, f t ≤ β - t) :
    ∫ t in α..β, f t ≤ c * (β - α) - c ^ 2 := by
  have hi : ∀ u v, IntervalIntegrable f volume u v := fun u v => hf.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi α (α + c)) (hi (α + c) β),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (α + c) (β - c)) (hi (β - c) β)]
  have hL : ∫ t in α..(α + c), f t ≤ c ^ 2 / 2 := by
    have h := intervalIntegral.integral_mono_on (by linarith) (hi α (α + c))
      ((continuous_sub_right α).intervalIntegrable (μ := volume) α (α + c))
      (fun t ht => h2 t ⟨ht.1, by linarith [ht.2]⟩)
    have e : ∫ t in α..(α + c), (t - α) = c ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hM : ∫ t in (α + c)..(β - c), f t ≤ c * ((β - c) - (α + c)) :=
    int_le_const' hf (by linarith) (fun t ht => h1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hR : ∫ t in (β - c)..β, f t ≤ c ^ 2 / 2 := by
    have h := intervalIntegral.integral_mono_on (by linarith) (hi (β - c) β)
      ((continuous_sub_left β).intervalIntegrable (μ := volume) (β - c) β)
      (fun t ht => h3 t ⟨by linarith [ht.1], ht.2⟩)
    have e : ∫ t in (β - c)..β, (β - t) = c ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    linarith
  linarith

/-- **one-sided excursion bound** for the dip below `0` -/
theorem one_sided {P : ℝ → ℝ} (hPc : Continuous P) (hlip : Lip1 P)
    {L K M h d th td : ℝ} (hP0 : P 0 = 0) (hPL : P L = K) (hK : 0 ≤ K) (hLM : L = K + 2 * M)
    (hh : 0 ≤ h) (hth0 : 0 ≤ th) (hthL : th ≤ L) (hPth : P th = K + h)
    (hdmin : ∀ t ∈ Icc 0 L, -d ≤ P t) (htd0 : 0 ≤ td) (htdL : td ≤ L) (hPtd : P td = -d) :
    ∫ t in (0:ℝ)..L, max (-P t) 0 ≤ d * (2 * M - 2 * h) - d ^ 2 := by
  have hlc : Continuous (fun t => max (-P t) 0) := hPc.neg.max continuous_const
  have hi : ∀ u v, IntervalIntegrable (fun t => max (-P t) 0) volume u v :=
    fun u v => hlc.intervalIntegrable u v
  have hd0 : 0 ≤ d := by
    have := hdmin 0 ⟨le_rfl, by linarith⟩; linarith
  -- consequences of the Lipschitz bound at `0`, `t_h`, `L`
  have hA : K + h ≤ th := by have := (hlip 0 th hth0).1; linarith
  have hB : th + h ≤ L := by have := (hlip th L hthL).2; linarith
  set a₁ := th - K - h with ha₁
  set b₁ := th + K + h with hb₁
  -- pointwise bounds for the dip `(−P)₊`
  have l_d : ∀ t ∈ Icc 0 L, max (-P t) 0 ≤ d := fun t ht =>
    max_le (by linarith [hdmin t ht]) hd0
  have l_t : ∀ t, 0 ≤ t → max (-P t) 0 ≤ t := fun t ht =>
    max_le (by have := (hlip 0 t ht).2; linarith) ht
  have l_a : ∀ t, t ≤ th → max (-P t) 0 ≤ max (a₁ - t) 0 := fun t ht =>
    max_le_max (by have := (hlip t th ht).1; linarith) le_rfl
  have l_b : ∀ t, th ≤ t → max (-P t) 0 ≤ max (t - b₁) 0 := fun t ht =>
    max_le_max (by have := (hlip th t ht).2; linarith) le_rfl
  have l_M : ∀ t, t ≤ L → max (-P t) 0 ≤ max (2 * M - t) 0 := fun t ht =>
    max_le_max (by have := (hlip t L ht).1; linarith) le_rfl
  -- no dip in the window `[a₁, b₁]` around `t_h`, nor after `2M`
  have l_hole : ∀ t, a₁ ≤ t → t ≤ b₁ → max (-P t) 0 ≤ 0 := by
    intro t h1 h2
    rcases le_total t th with h3 | h3
    · have := l_a t h3; rwa [max_eq_right (show a₁ - t ≤ 0 by linarith)] at this
    · have := l_b t h3; rwa [max_eq_right (show t - b₁ ≤ 0 by linarith)] at this
  have l_end : ∀ t, 2 * M ≤ t → t ≤ L → max (-P t) 0 ≤ 0 := by
    intro t h1 h2
    have := l_M t h2; rwa [max_eq_right (show 2 * M - t ≤ 0 by linarith)] at this
  -- the deepest point `t_d` sits on one side of the window
  have hcase : 2 * d ≤ a₁ ∨ b₁ + 2 * d ≤ 2 * M := by
    rcases le_total td th with h1 | h1
    · left
      have e1 := (hlip td th h1).1
      have e2 := (hlip 0 td htd0).2
      rw [hPth, hPtd] at e1; rw [hP0, hPtd] at e2
      linarith
    · right
      have e1 := (hlip th td h1).2
      have e2 := (hlip td L htdL).1
      rw [hPth, hPtd] at e1; rw [hPL, hPtd] at e2
      linarith
  have ha₁0 : 0 ≤ a₁ := by linarith
  have ha₁b₁ : a₁ ≤ b₁ := by linarith
  have h2ML : 2 * M ≤ L := by linarith
  have hdK : 0 ≤ d * K := mul_nonneg hd0 hK
  have ea : d * a₁ = d * th - d * K - d * h := by rw [ha₁]; ring
  have eb : d * b₁ = d * th + d * K + d * h := by rw [hb₁]; ring
  -- the left piece `[0, a₁]`
  have I_left : ∫ t in (0:ℝ)..a₁, max (-P t) 0 ≤ d * a₁ := by
    have := int_le_const' hlc ha₁0 (fun t ht => l_d t ⟨ht.1, by linarith [ht.2]⟩)
    linarith
  have I_left' : 2 * d ≤ a₁ → ∫ t in (0:ℝ)..a₁, max (-P t) 0 ≤ d * a₁ - d ^ 2 := by
    intro h2d
    have := int_tent hlc hd0 (show (0:ℝ) + 2 * d ≤ a₁ by linarith)
      (fun t ht => l_d t ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => by have := l_t t ht.1; linarith)
      (fun t ht => by
        have := l_a t (by linarith [ht.2])
        rwa [max_eq_left (show 0 ≤ a₁ - t by linarith [ht.2])] at this)
    linarith
  rcases le_or_gt b₁ (2 * M) with hb | hb
  · -- four pieces `[0,a₁] [a₁,b₁] [b₁,2M] [2M,L]`
    have I_hole : ∫ t in a₁..b₁, max (-P t) 0 ≤ 0 := by
      have := int_le_const' hlc ha₁b₁ (fun t ht => l_hole t ht.1 ht.2); linarith
    have I_end : ∫ t in (2 * M)..L, max (-P t) 0 ≤ 0 := by
      have := int_le_const' hlc h2ML (fun t ht => l_end t ht.1 ht.2); linarith
    have I_right : ∫ t in b₁..(2 * M), max (-P t) 0 ≤ d * (2 * M - b₁) :=
      int_le_const' hlc hb (fun t ht => l_d t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have I_right' : b₁ + 2 * d ≤ 2 * M →
        ∫ t in b₁..(2 * M), max (-P t) 0 ≤ d * (2 * M - b₁) - d ^ 2 := by
      intro h2d
      exact int_tent hlc hd0 h2d
        (fun t ht => l_d t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (fun t ht => by
          have := l_b t (by linarith [ht.1])
          rwa [max_eq_left (show 0 ≤ t - b₁ by linarith [ht.1])] at this)
        (fun t ht => by
          have := l_M t (by linarith [ht.2])
          rwa [max_eq_left (show 0 ≤ 2 * M - t by linarith [ht.2])] at this)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a₁) (hi a₁ L),
      ← intervalIntegral.integral_add_adjacent_intervals (hi a₁ b₁) (hi b₁ L),
      ← intervalIntegral.integral_add_adjacent_intervals (hi b₁ (2 * M)) (hi (2 * M) L)]
    rcases hcase with hc | hc
    · have := I_left' hc; linarith
    · have := I_right' hc; linarith
  · -- the window reaches past `2M`: two pieces, and the dip is on the left
    have hc : 2 * d ≤ a₁ := by
      rcases hcase with hc | hc
      · exact hc
      · exfalso; linarith
    have I_rest : ∫ t in a₁..L, max (-P t) 0 ≤ 0 := by
      have := int_le_const' hlc (show a₁ ≤ L by linarith) (fun t ht => by
        rcases le_total t b₁ with h1 | h1
        · exact l_hole t ht.1 h1
        · exact l_end t (by linarith) ht.2)
      linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a₁) (hi a₁ L)]
    have h1 := I_left' hc
    have h2 : d * a₁ ≤ d * (2 * M - 2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) hd0
    linarith

/-- **one-sided excursion bound** for the bump above `K` (reflect `t ↦ L − t`) -/
theorem one_sided_up {P : ℝ → ℝ} (hPc : Continuous P) (hlip : Lip1 P)
    {L K M h d th td : ℝ} (hP0 : P 0 = 0) (hPL : P L = K) (hK : 0 ≤ K) (hLM : L = K + 2 * M)
    (hd : 0 ≤ d) (hhmax : ∀ t ∈ Icc 0 L, P t ≤ K + h) (hth0 : 0 ≤ th) (hthL : th ≤ L)
    (hPth : P th = K + h) (htd0 : 0 ≤ td) (htdL : td ≤ L) (hPtd : P td = -d) :
    ∫ t in (0:ℝ)..L, max (P t - K) 0 ≤ h * (2 * M - 2 * d) - h ^ 2 := by
  set P' : ℝ → ℝ := fun t => K - P (L - t) with hP'
  have hP'c : Continuous P' := continuous_const.sub (hPc.comp (continuous_sub_left L))
  have hlip' : Lip1 P' := by
    intro x y hxy
    have := hlip (L - y) (L - x) (by linarith)
    simp only [hP']
    constructor <;> linarith [this.1, this.2]
  have key := one_sided (P := P') hP'c hlip' (L := L) (K := K) (M := M) (h := d) (d := h)
    (th := L - td) (td := L - th)
    (by simp only [hP', sub_zero, hPL, sub_self])
    (by simp only [hP', sub_self, hP0, sub_zero])
    hK hLM hd (by linarith) (by linarith)
    (by simp only [hP', sub_sub_cancel, hPtd]; ring)
    (fun t ht => by
      simp only [hP']
      have := hhmax (L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith)
    (by linarith) (by linarith)
    (by simp only [hP', sub_sub_cancel, hPth]; ring)
  have e : ∫ t in (0:ℝ)..L, max (-P' t) 0 = ∫ t in (0:ℝ)..L, max (P t - K) 0 := by
    have h1 : ∀ t, max (-P' t) 0 = max (P (L - t) - K) 0 := by
      intro t; simp only [hP', neg_sub]
    simp_rw [h1]
    rw [intervalIntegral.integral_comp_sub_left (fun t => max (P t - K) 0) L, sub_self, sub_zero]
  rw [← e]; exact key

end Asym
