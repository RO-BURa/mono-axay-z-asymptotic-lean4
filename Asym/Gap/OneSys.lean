/-
  Asym.Gap.OneSys — a sign system on `[0, 1]`, used for the case `a = 1` (Schur triples).
  In integral form, `u' = sign v` and `v' = −sign u`: the point `(u, v)` runs clockwise round
  the square `|u| + |v| = const` at unit speed in each coordinate.
  * `phase`: from a point with `u ≥ 0`, `v > 0` the motion is `(u, v) + (t, −t)` until `v = 0`;
  * `Sys.rot`: the system is invariant under the quarter turn `(u, v) ↦ (−v, u)`;
  * `fwd`, `H_le`: `|u| + |v|` is constant from any point where it is positive, so
    `|u| + |v| ≤ |u 1| + |v 1|` on `[0, 1]`;
  * `traj`: from `(2c, c)` at time `0` to `(c, 2c)` at time `1` (`c > 0`) the point has to run
    round the square at least `11/12` of a turn, so `11 c ≤ 1`.
  Written with AI Assistant (2026-12-12).
-/
import Asym.Gap.Exist

open MeasureTheory Set intervalIntegral

noncomputable section

namespace Asym.One

/-- the sign system in integral form -/
structure Sys (u v a b : ℝ → ℝ) : Prop where
  cu : Continuous u
  cv : Continuous v
  iu : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → u y - u x = ∫ t in x..y, a t
  iv : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → v y - v x = ∫ t in x..y, b t
  a1 : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → 0 < v t → a t = 1
  a2 : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → v t < 0 → a t = -1
  b1 : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → 0 < u t → b t = -1
  b2 : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → u t < 0 → b t = 1

variable {u v a b : ℝ → ℝ}

/-- the quarter turn `(u, v) ↦ (−v, u)` -/
lemma Sys.rot (S : Sys u v a b) : Sys (fun x => -v x) u (fun t => -b t) a where
  cu := S.cv.neg
  cv := S.cu
  iu x y h0 h1 h2 := by rw [intervalIntegral.integral_neg, ← S.iv x y h0 h1 h2]; ring
  iv := S.iu
  a1 := by
    filter_upwards [S.b1] with t ht h1 h2
    rw [ht h1 h2]; norm_num
  a2 := by
    filter_upwards [S.b2] with t ht h1 h2
    rw [ht h1 h2]
  b1 := by
    filter_upwards [S.a2] with t ht h1 h2
    exact ht h1 (neg_pos.mp h2)
  b2 := by
    filter_upwards [S.a1] with t ht h1 h2
    exact ht h1 (neg_lt_zero.mp h2)

lemma ae_ne' (x : ℝ) : ∀ᵐ t : ℝ, t ≠ x := by
  filter_upwards [(Set.countable_singleton x).ae_notMem volume] with t ht
  simpa using ht

lemma phase_u (S : Sys u v a b) {p : ℝ} (hp : 0 ≤ p) {x : ℝ} (hpx : p ≤ x) (hx1 : x ≤ 1)
    (hpos : ∀ t, p ≤ t → t < x → 0 < v t) : u x = u p + (x - p) := by
  have h := S.iu p x hp hpx hx1
  have e : (∫ t in p..x, a t) = ∫ t in p..x, (1:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [S.a1, ae_ne' x] with t ht htx hmem
    rw [uIoc_of_le hpx] at hmem
    exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      (hpos t hmem.1.le (lt_of_le_of_ne hmem.2 htx))
  rw [e] at h
  simp at h
  linarith

lemma phase_v (S : Sys u v a b) {p : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u p) {x : ℝ} (hpx : p ≤ x)
    (hx1 : x ≤ 1) (hpos : ∀ t, p ≤ t → t < x → 0 < v t) : v x = v p - (x - p) := by
  have h := S.iv p x hp hpx hx1
  have e : (∫ t in p..x, b t) = ∫ t in p..x, (-1:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [S.b1] with t ht hmem
    rw [uIoc_of_le hpx] at hmem
    have hut := phase_u S hp hmem.1.le (hmem.2.trans hx1)
      (fun s h1 h2 => hpos s h1 (h2.trans_le hmem.2))
    exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩ (by rw [hut]; linarith [hmem.1])
  rw [e] at h
  simp at h
  linarith

/-- **one side of the square**: from `u ≥ 0`, `v > 0` the point moves by `(t, −t)` until
  `v = 0` -/
lemma phase (S : Sys u v a b) {p : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u p) (_hv : 0 < v p) {x : ℝ}
    (hpx : p ≤ x) (hx1 : x ≤ 1) (hxb : x ≤ p + v p) :
    u x = u p + (x - p) ∧ v x = v p - (x - p) := by
  have key : ∀ t, p ≤ t → t ≤ 1 → t < p + v p → 0 < v t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t0, ht0p, ht01, ht0b, hvt0⟩ := hcon
    set Z := {s | s ∈ Icc p t0 ∧ v s ≤ 0} with hZ
    have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_le S.cv continuous_const)
    have hZne : Z.Nonempty := ⟨t0, ⟨ht0p, le_rfl⟩, hvt0⟩
    have hZb : BddBelow Z := ⟨p, fun s hs => hs.1.1⟩
    have hT := hZc.csInf_mem hZne hZb
    set T := sInf Z with hTdef
    have hlow : ∀ s, p ≤ s → s < T → 0 < v s := by
      intro s hs1 hs2
      by_contra hc
      push Not at hc
      have : T ≤ s := csInf_le hZb ⟨⟨hs1, by linarith [hT.1.2]⟩, hc⟩
      linarith
    have hvT := phase_v S hp hu hT.1.1 (hT.1.2.trans ht01) hlow
    have : v T ≤ 0 := hT.2
    linarith [hT.1.2]
  exact ⟨phase_u S hp hpx hx1 (fun t h1 h2 => key t h1 (by linarith) (by linarith)),
    phase_v S hp hu hpx hx1 (fun t h1 h2 => key t h1 (by linarith) (by linarith))⟩

lemma loc_I (S : Sys u v a b) {p : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u p) (hv : 0 < v p) :
    ∀ x, p ≤ x → x ≤ 1 → x ≤ p + v p → |u x| + |v x| = |u p| + |v p| := by
  intro x h1 h2 h3
  obtain ⟨e1, e2⟩ := phase S hp hu hv h1 h2 h3
  rw [e1, e2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg hu,
    abs_of_pos hv]
  ring

/-- `|u| + |v|` is constant for a while to the right of a point where it is positive -/
lemma loc (S : Sys u v a b) {p : ℝ} (hp : 0 ≤ p) (hpos : 0 < |u p| + |v p|) :
    ∃ δ > 0, ∀ x, p ≤ x → x ≤ 1 → x ≤ p + δ → |u x| + |v x| = |u p| + |v p| := by
  have R1 := S.rot
  have R2 := S.rot.rot
  have R3 := S.rot.rot.rot
  rcases lt_trichotomy (v p) 0 with hv | hv | hv
  · rcases lt_or_ge 0 (u p) with hu | hu
    · refine ⟨u p, hu, fun x h1 h2 h3 => ?_⟩
      have := loc_I R1 hp (show 0 ≤ -v p by linarith) hu x h1 h2 h3
      simp only [abs_neg] at this; linarith
    · refine ⟨-v p, by linarith, fun x h1 h2 h3 => ?_⟩
      have := loc_I R2 hp (show 0 ≤ -u p by linarith) (show 0 < -v p by linarith) x h1 h2 h3
      simp only [abs_neg] at this; linarith
  · have hu0 : u p ≠ 0 := by
      intro h; rw [h, hv] at hpos; simp at hpos
    rcases lt_or_gt_of_ne hu0 with hu | hu
    · refine ⟨-u p, by linarith, fun x h1 h2 h3 => ?_⟩
      have := loc_I R3 hp (show 0 ≤ - -v p by rw [hv]; norm_num) (show 0 < -u p by linarith)
        x h1 h2 h3
      simp only [abs_neg, neg_neg] at this; linarith
    · refine ⟨u p, hu, fun x h1 h2 h3 => ?_⟩
      have := loc_I R1 hp (show 0 ≤ -v p by linarith) hu x h1 h2 h3
      simp only [abs_neg] at this; linarith
  · rcases le_or_gt 0 (u p) with hu | hu
    · exact ⟨v p, hv, loc_I S hp hu hv⟩
    · refine ⟨-u p, by linarith, fun x h1 h2 h3 => ?_⟩
      have := loc_I R3 hp (show 0 ≤ - -v p by linarith) (show 0 < -u p by linarith) x h1 h2 h3
      simp only [abs_neg, neg_neg] at this; linarith

/-- **`|u| + |v|` stays constant** from a point where it is positive -/
lemma fwd (S : Sys u v a b) {p : ℝ} (hp : 0 ≤ p) (hpos : 0 < |u p| + |v p|) :
    ∀ x, p ≤ x → x ≤ 1 → |u x| + |v x| = |u p| + |v p| := by
  intro x0 hx0 hx01
  by_contra hne
  set c := |u p| + |v p| with hc
  have hHc : Continuous (fun x => |u x| + |v x|) :=
    (continuous_abs.comp S.cu).add (continuous_abs.comp S.cv)
  set C := {t | t ∈ Icc p x0 ∧ ∀ s ∈ Icc p t, |u s| + |v s| = c} with hC
  have hpC : p ∈ C := by
    rw [hC]
    refine ⟨⟨le_rfl, hx0⟩, fun s hs => ?_⟩
    rw [show s = p from le_antisymm hs.2 hs.1]
  have hCne : C.Nonempty := ⟨p, hpC⟩
  have hCb : BddAbove C := ⟨x0, fun t ht => by rw [hC] at ht; exact ht.1.2⟩
  set T := sSup C with hTdef
  have hpT : p ≤ T := le_csSup hCb hpC
  have hTx : T ≤ x0 := csSup_le hCne (fun t ht => by rw [hC] at ht; exact ht.1.2)
  have hbelow : ∀ s, p ≤ s → s < T → |u s| + |v s| = c := by
    intro s hs1 hs2
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup hCne hs2
    rw [hC] at ht
    exact ht.2 s ⟨hs1, hst.le⟩
  have hTval : |u T| + |v T| = c := by
    rcases eq_or_lt_of_le hpT with h | h
    · rw [← h]
    · have hcl : T ∈ closure (Ico p T) := by
        rw [closure_Ico h.ne]; exact ⟨h.le, le_rfl⟩
      have hset : IsClosed {x | |u x| + |v x| = c} := isClosed_eq hHc continuous_const
      exact (hset.closure_subset_iff.mpr
        (show Ico p T ⊆ {x | |u x| + |v x| = c} from fun s hs => hbelow s hs.1 hs.2)) hcl
  have hTC : ∀ s ∈ Icc p T, |u s| + |v s| = c := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]; exact hTval
    · exact hbelow s hs.1 h
  have hTlt : T < x0 := by
    rcases eq_or_lt_of_le hTx with h | h
    · rw [h] at hTval; exact absurd hTval hne
    · exact h
  obtain ⟨δ, hδ, hloc⟩ := loc S (p := T) (by linarith) (by rw [hTval]; exact hpos)
  have ht'C : min x0 (T + δ) ∈ C := by
    rw [hC]
    refine ⟨⟨le_min hx0 (by linarith), min_le_left _ _⟩, fun s hs => ?_⟩
    rcases le_or_gt s T with h | h
    · exact hTC s ⟨hs.1, h⟩
    · rw [hloc s h.le (hs.2.trans ((min_le_left _ _).trans hx01))
        (hs.2.trans (min_le_right _ _)), hTval]
  have h1 := le_csSup hCb ht'C
  have h2 : T < min x0 (T + δ) := lt_min hTlt (by linarith)
  linarith

/-- `|u| + |v| ≤ |u 1| + |v 1|` on `[0, 1]` -/
lemma H_le (S : Sys u v a b) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |u x| + |v x| ≤ |u 1| + |v 1| := by
  rcases eq_or_lt_of_le (add_nonneg (abs_nonneg (u x)) (abs_nonneg (v x))) with h | h
  · rw [← h]; positivity
  · rw [fwd S hx0 h 1 hx1 le_rfl]

/-- **the trajectory**: from `(2c, c)` at `0` to `(c, 2c)` at `1` forces `11 c ≤ 1` -/
lemma traj (S : Sys u v a b) {c : ℝ} (hc : 0 < c) (hu0 : u 0 = 2 * c) (hv0 : v 0 = c)
    (hu1 : u 1 = c) (hv1 : v 1 = 2 * c) : 11 * c ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have R1 := S.rot
  have R2 := S.rot.rot
  have R3 := S.rot.rot.rot
  -- side 1: (2c, c) → (3c, 0) on [0, c]
  rcases le_or_gt 1 c with h1 | h1
  · have := (phase S le_rfl (by rw [hu0]; linarith) (by rw [hv0]; linarith) (x := 1) (by norm_num)
      le_rfl (by rw [hv0]; linarith)).2
    rw [hv0, hv1] at this; linarith
  have P1 := phase S le_rfl (by rw [hu0]; linarith) (by rw [hv0]; linarith) (x := c) hc.le h1.le
    (by rw [hv0]; linarith)
  rw [hu0, hv0] at P1
  have uc : u c = 3 * c := by linarith [P1.1]
  have vc : v c = 0 := by linarith [P1.2]
  -- side 2: (3c, 0) → (0, −3c) on [c, 4c]
  rcases le_or_gt 1 (4 * c) with h2 | h2
  · have := (phase R1 hc.le (show 0 ≤ -v c by rw [vc]; norm_num) (show 0 < u c by rw [uc]; linarith)
      (x := 1) h1.le le_rfl (show 1 ≤ c + u c by rw [uc]; linarith)).1
    rw [vc, hv1] at this; linarith
  have P2 := phase R1 hc.le (show 0 ≤ -v c by rw [vc]; norm_num) (show 0 < u c by rw [uc]; linarith)
    (x := 4 * c) (by linarith) h2.le (show 4 * c ≤ c + u c by rw [uc]; linarith)
  rw [uc, vc] at P2
  have u4 : u (4 * c) = 0 := by linarith [P2.2]
  have v4 : v (4 * c) = -3 * c := by linarith [P2.1]
  -- side 3: (0, −3c) → (−3c, 0) on [4c, 7c]
  rcases le_or_gt 1 (7 * c) with h3 | h3
  · have := (phase R2 (by linarith) (show 0 ≤ -u (4 * c) by rw [u4]; norm_num)
      (show 0 < -v (4 * c) by rw [v4]; linarith) (x := 1) h2.le le_rfl
      (show 1 ≤ 4 * c + -v (4 * c) by rw [v4]; linarith)).2
    rw [v4, hv1] at this; linarith
  have P3 := phase R2 (by linarith) (show 0 ≤ -u (4 * c) by rw [u4]; norm_num)
    (show 0 < -v (4 * c) by rw [v4]; linarith) (x := 7 * c) (by linarith) h3.le
    (show 7 * c ≤ 4 * c + -v (4 * c) by rw [v4]; linarith)
  rw [u4, v4] at P3
  have u7 : u (7 * c) = -3 * c := by linarith [P3.1]
  have v7 : v (7 * c) = 0 := by linarith [P3.2]
  -- side 4: (−3c, 0) → (0, 3c) on [7c, 10c]
  rcases le_or_gt 1 (10 * c) with h4 | h4
  · have := (phase R3 (by linarith) (show 0 ≤ - -v (7 * c) by rw [v7]; norm_num)
      (show 0 < -u (7 * c) by rw [u7]; linarith) (x := 1) h3.le le_rfl
      (show 1 ≤ 7 * c + -u (7 * c) by rw [u7]; linarith)).2
    rw [u7, hu1] at this; linarith
  have P4 := phase R3 (by linarith) (show 0 ≤ - -v (7 * c) by rw [v7]; norm_num)
    (show 0 < -u (7 * c) by rw [u7]; linarith) (x := 10 * c) (by linarith) h4.le
    (show 10 * c ≤ 7 * c + -u (7 * c) by rw [u7]; linarith)
  rw [u7, v7] at P4
  have u10 : u (10 * c) = 0 := by linarith [P4.2]
  have v10 : v (10 * c) = 3 * c := by linarith [P4.1]
  -- side 5: (0, 3c) → (c, 2c) on [10c, 11c]: too late
  have := (phase S (by linarith) (show 0 ≤ u (10 * c) by rw [u10]) (show 0 < v (10 * c) by
    rw [v10]; linarith) (x := 1) h4.le le_rfl (show 1 ≤ 10 * c + v (10 * c) by
    rw [v10]; linarith)).1
  rw [u10, hu1] at this
  linarith

end Asym.One
