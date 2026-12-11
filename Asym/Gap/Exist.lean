/-
  Asym.Gap.Exist — `F` has a minimiser over relaxed colourings (proof_a5_127_v2.md §2.3).
  1. `F` is Lipschitz in the primitives: if `∫₀ᵗ g_i` and `∫₀ᵗ g'_i` differ by at most `D` on
     `[0, 1]`, then `|F g − F g'| ≤ 8D`.
  2. Primitives of colourings are 1-Lipschitz on `[0, 1]` and vanish at `0`; that set is compact
     in the uniform norm (Arzelà–Ascoli). A colouring is recovered from a primitive as its
     derivative. So `F` attains its minimum.
  Written with AI Assistant (2026-12-11).
-/
import Asym.Gap.FOC
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.Rademacher

open MeasureTheory Set intervalIntegral
open scoped BoundedContinuousFunction

noncomputable section

namespace Asym

lemma int_bound {f : ℝ → ℝ} {c M : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ Icc (0:ℝ) c, |f x| ≤ M) :
    |∫ x in (0:ℝ)..c, f x| ≤ M * c := by
  have := norm_integral_le_of_norm_le_const (a := 0) (b := c) (C := M) (f := f)
    (fun x hx => by
      rw [uIoc_of_le hc] at hx
      simpa [Real.norm_eq_abs] using h x (Ioc_subset_Icc_self hx))
  simpa [Real.norm_eq_abs, abs_of_nonneg hc] using this

namespace Rel

variable {a : ℝ}

lemma Pq_eq {w0 w1 : ℝ → ℝ} (hw0 : BM w0) (hw1 : BM w1) (t : ℝ) :
    Pq a w0 w1 t = (∫ s in (0:ℝ)..t, w0 s) / a + (1 - 1 / a) * ∫ s in (0:ℝ)..t, w1 s := by
  simp only [Pq, Gq]
  rw [intervalIntegral.integral_add ((hw0.ii 0 t).div_const a) ((hw1.ii 0 t).const_mul _),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul]

lemma Pq_small (ha : 1 ≤ a) {w0 w1 : ℝ → ℝ} (hw0 : BM w0) (hw1 : BM w1) {D t : ℝ}
    (h0 : |∫ s in (0:ℝ)..t, w0 s| ≤ D) (h1 : |∫ s in (0:ℝ)..t, w1 s| ≤ D) :
    |Pq a w0 w1 t| ≤ D := by
  have ha0 : 0 < a := by linarith
  have hl : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one ha0]; exact ha
  rw [Pq_eq hw0 hw1]
  calc |(∫ s in (0:ℝ)..t, w0 s) / a + (1 - 1 / a) * ∫ s in (0:ℝ)..t, w1 s|
      ≤ |(∫ s in (0:ℝ)..t, w0 s) / a| + |(1 - 1 / a) * ∫ s in (0:ℝ)..t, w1 s| := abs_add_le _ _
    _ = |∫ s in (0:ℝ)..t, w0 s| * (1 / a) + (1 - 1 / a) * |∫ s in (0:ℝ)..t, w1 s| := by
        rw [abs_div, abs_of_pos ha0, abs_mul, abs_of_nonneg hl]; ring
    _ ≤ D * (1 / a) + (1 - 1 / a) * D :=
        add_le_add (mul_le_mul_of_nonneg_right h0 (by positivity))
          (mul_le_mul_of_nonneg_left h1 hl)
    _ = D := by ring

/-- difference of two colourings -/
def dif (u v : ℝ → ℝ) : ℝ → ℝ := fun x => u x + (-1) * v x

lemma F_sub (ha : 1 ≤ a) (g g' : Rel) :
    F a g - F a g' = Bq a g.g0 g.g1 (dif g.g0 g'.g0) (dif g.g1 g'.g1)
      + Bq a (dif g.g0 g'.g0) (dif g.g1 g'.g1) g'.g0 g'.g1 := by
  have hw0 : BM (dif g.g0 g'.g0) := (BM_g0 g).add_mul (BM_g0 g') (-1)
  have hw1 : BM (dif g.g1 g'.g1) := (BM_g1 g).add_mul (BM_g1 g') (-1)
  have r0 : (fun x => g'.g0 x + 1 * dif g.g0 g'.g0 x) = g.g0 := by funext x; simp [dif]
  have r1 : (fun x => g'.g1 x + 1 * dif g.g1 g'.g1 x) = g.g1 := by funext x; simp [dif]
  have e1 := Bq_add_right (a := a) (BM_g0 g') (BM_g1 g') hw0 hw1 (BM_g0 g) (BM_g1 g) 1
  have e2 := Bq_add_left (a := a) (BM_g0 g') (BM_g1 g') hw0 hw1 (BM_g0 g') (BM_g1 g') 1
  rw [r0, r1] at e1 e2
  rw [F_eq_Bq, F_eq_Bq]
  linarith

/-- **`F` is Lipschitz in the primitives** -/
theorem F_lip (ha : 1 ≤ a) (g g' : Rel) {D : ℝ}
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, |(∫ s in (0:ℝ)..t, g.g0 s) - ∫ s in (0:ℝ)..t, g'.g0 s| ≤ D)
    (h1 : ∀ t ∈ Icc (0:ℝ) 1, |(∫ s in (0:ℝ)..t, g.g1 s) - ∫ s in (0:ℝ)..t, g'.g1 s| ≤ D) :
    |F a g - F a g'| ≤ 8 * D := by
  have ha0 : 0 < a := by linarith
  have he0 : 0 ≤ 1 / a := by positivity
  have he1 : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have hD : 0 ≤ D := (abs_nonneg _).trans (h0 0 ⟨le_refl _, zero_le_one⟩)
  set w0 := dif g.g0 g'.g0 with hw0d
  set w1 := dif g.g1 g'.g1 with hw1d
  have hw0 : BM w0 := (BM_g0 g).add_mul (BM_g0 g') (-1)
  have hw1 : BM w1 := (BM_g1 g).add_mul (BM_g1 g') (-1)
  have hW : ∀ (u v : ℝ → ℝ), BM u → BM v → ∀ t,
      (∫ s in (0:ℝ)..t, dif u v s) = (∫ s in (0:ℝ)..t, u s) - ∫ s in (0:ℝ)..t, v s := by
    intro u v hu hv t
    simp only [dif]
    rw [intervalIntegral.integral_add (hu.ii 0 t) ((hv.ii 0 t).const_mul _),
      intervalIntegral.integral_const_mul]; ring
  have hW0 : ∀ t ∈ Icc (0:ℝ) 1, |∫ s in (0:ℝ)..t, w0 s| ≤ D := fun t ht => by
    rw [hw0d, hW _ _ (BM_g0 g) (BM_g0 g')]; exact h0 t ht
  have hW1 : ∀ t ∈ Icc (0:ℝ) 1, |∫ s in (0:ℝ)..t, w1 s| ≤ D := fun t ht => by
    rw [hw1d, hW _ _ (BM_g1 g) (BM_g1 g')]; exact h1 t ht
  have hPw : ∀ t ∈ Icc (0:ℝ) 1, |Pq a w0 w1 t| ≤ D := fun t ht =>
    Pq_small ha hw0 hw1 (hW0 t ht) (hW1 t ht)
  have hGr : ∀ (r : Rel) s, |Gq a r.g0 r.g1 s| ≤ 1 := fun r s => G_abs r ha s
  -- `|Bq u w| ≤ 3D`
  have bR : ∀ r : Rel, |Bq a r.g0 r.g1 w0 w1| ≤ 3 * D := by
    intro r
    have i1 : |∫ s in (0:ℝ)..(1 / a), Gq a r.g0 r.g1 s * Pq a w0 w1 (1 / a - s)| ≤ D * (1 / a) :=
      int_bound he0 (fun s hs => by
        rw [abs_mul]
        calc |Gq a r.g0 r.g1 s| * |Pq a w0 w1 (1 / a - s)| ≤ 1 * D :=
              mul_le_mul (hGr r s) (hPw _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
                (abs_nonneg _) zero_le_one
          _ = D := one_mul D)
    have i2 : |∫ t in (0:ℝ)..(1 / a), r.g0 (a * t) * Pq a w0 w1 t| ≤ D * (1 / a) :=
      int_bound he0 (fun t ht => by
        rw [abs_mul]
        calc |r.g0 (a * t)| * |Pq a w0 w1 t| ≤ 1 * D :=
              mul_le_mul (r.b0 _) (hPw _ ⟨ht.1, ht.2.trans he1⟩) (abs_nonneg _) zero_le_one
          _ = D := one_mul D)
    simp only [Bq]
    calc |(∫ s in (0:ℝ)..(1 / a), Gq a r.g0 r.g1 s * Pq a w0 w1 (1 / a - s))
          + 2 * ∫ t in (0:ℝ)..(1 / a), r.g0 (a * t) * Pq a w0 w1 t|
        ≤ |∫ s in (0:ℝ)..(1 / a), Gq a r.g0 r.g1 s * Pq a w0 w1 (1 / a - s)|
          + 2 * |∫ t in (0:ℝ)..(1 / a), r.g0 (a * t) * Pq a w0 w1 t| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_two]
      _ ≤ D * (1 / a) + 2 * (D * (1 / a)) := by linarith
      _ ≤ 3 * D := by nlinarith
  -- `|Bq w v| ≤ 5D`
  have bL : |Bq a w0 w1 g'.g0 g'.g1| ≤ 5 * D := by
    obtain ⟨Cw, hCw⟩ := (Gq_BM (a := a) hw0 hw1).2
    obtain ⟨Cw0, hCw0⟩ := hw0.2
    set C := max 1 (max Cw Cw0) with hC
    have hC0 : 0 ≤ C := le_max_of_le_left zero_le_one
    have hcs : (∫ s in (0:ℝ)..(1 / a), Gq a w0 w1 s * Pq a g'.g0 g'.g1 (1 / a - s))
        = ∫ s in (0:ℝ)..(1 / a), Gq a g'.g0 g'.g1 s * Pq a w0 w1 (1 / a - s) :=
      conv_symm (f1 := Gq a w0 w1) (f2 := G a g') (Gq_BM hw0 hw1).1 (G_meas g') hC0
        (fun x => (hCw x).trans ((le_max_left _ _).trans (le_max_right _ _)))
        (fun x => (G_abs g' ha x).trans (le_max_left _ _)) he0
    have htri : (∫ t in (0:ℝ)..(1 / a), w0 (a * t) * Pq a g'.g0 g'.g1 t)
        = ∫ r in (0:ℝ)..(1 / a), Gq a g'.g0 g'.g1 r * ∫ t in r..(1 / a), w0 (a * t) :=
      tri_swap (f := fun t => w0 (a * t)) (φ := Gq a g'.g0 g'.g1)
        (hw0.1.comp (measurable_const_mul a)) (G_meas g') hC0
        (fun x => (hCw0 _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (fun x => (G_abs g' ha x).trans (le_max_left _ _)) (1 / a)
    have hJ : ∀ r ∈ Icc (0:ℝ) (1 / a), |∫ t in r..(1 / a), w0 (a * t)| ≤ 2 * D := by
      intro r hr
      rw [intervalIntegral.integral_comp_mul_left (fun u => w0 u) (ne_of_gt ha0),
        show a * (1 / a) = 1 by field_simp, smul_eq_mul,
        ← integral_interval_sub_left (hw0.ii 0 1) (hw0.ii 0 (a * r))]
      have har : a * r ∈ Icc (0:ℝ) 1 := ⟨by nlinarith [hr.1],
        by have := mul_le_mul_of_nonneg_left hr.2 ha0.le; rwa [show a * (1 / a) = 1 by field_simp] at this⟩
      have q1 := hW0 1 ⟨zero_le_one, le_refl _⟩
      have q2 := hW0 (a * r) har
      rw [abs_mul, abs_inv, abs_of_pos ha0]
      have hia : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
      calc a⁻¹ * |(∫ s in (0:ℝ)..1, w0 s) - ∫ s in (0:ℝ)..(a * r), w0 s|
          ≤ 1 * (D + D) := mul_le_mul hia ((abs_sub _ _).trans (add_le_add q1 q2))
            (abs_nonneg _) zero_le_one
        _ = 2 * D := by ring
    have i1 : |∫ s in (0:ℝ)..(1 / a), Gq a g'.g0 g'.g1 s * Pq a w0 w1 (1 / a - s)| ≤ D * (1 / a) :=
      int_bound he0 (fun s hs => by
        rw [abs_mul]
        calc |Gq a g'.g0 g'.g1 s| * |Pq a w0 w1 (1 / a - s)| ≤ 1 * D :=
              mul_le_mul (hGr g' s) (hPw _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
                (abs_nonneg _) zero_le_one
          _ = D := one_mul D)
    have i2 : |∫ r in (0:ℝ)..(1 / a), Gq a g'.g0 g'.g1 r * ∫ t in r..(1 / a), w0 (a * t)|
        ≤ (2 * D) * (1 / a) :=
      int_bound he0 (fun r hr => by
        rw [abs_mul]
        calc |Gq a g'.g0 g'.g1 r| * |∫ t in r..(1 / a), w0 (a * t)| ≤ 1 * (2 * D) :=
              mul_le_mul (hGr g' r) (hJ r hr) (abs_nonneg _) zero_le_one
          _ = 2 * D := one_mul _)
    simp only [Bq]
    rw [hcs, htri]
    calc |(∫ s in (0:ℝ)..(1 / a), Gq a g'.g0 g'.g1 s * Pq a w0 w1 (1 / a - s))
          + 2 * ∫ r in (0:ℝ)..(1 / a), Gq a g'.g0 g'.g1 r * ∫ t in r..(1 / a), w0 (a * t)|
        ≤ |∫ s in (0:ℝ)..(1 / a), Gq a g'.g0 g'.g1 s * Pq a w0 w1 (1 / a - s)|
          + 2 * |∫ r in (0:ℝ)..(1 / a), Gq a g'.g0 g'.g1 r * ∫ t in r..(1 / a), w0 (a * t)| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_two]
      _ ≤ D * (1 / a) + 2 * ((2 * D) * (1 / a)) := by linarith
      _ ≤ 5 * D := by nlinarith
  rw [F_sub ha g g']
  calc |Bq a g.g0 g.g1 w0 w1 + Bq a w0 w1 g'.g0 g'.g1|
      ≤ |Bq a g.g0 g.g1 w0 w1| + |Bq a w0 w1 g'.g0 g'.g1| := abs_add_le _ _
    _ ≤ 3 * D + 5 * D := add_le_add (bR g) bL
    _ = 8 * D := by ring

/-! ## compactness of the primitives -/

/-- the unit interval as a type -/
abbrev I01 : Type := Icc (0:ℝ) 1

instance : CompactSpace I01 := isCompact_iff_compactSpace.mp isCompact_Icc

/-- the point `0` of `[0, 1]` -/
def z0 : I01 := ⟨0, le_refl _, zero_le_one⟩

/-- 1-Lipschitz functions on `[0, 1]` vanishing at `0` -/
def LipSet : Set (I01 →ᵇ ℝ) := {f | f z0 = 0 ∧ ∀ x y, dist (f x) (f y) ≤ dist x y}

lemma LipSet_lip {f : I01 →ᵇ ℝ} (hf : f ∈ LipSet) : LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul (fun x y => by simpa using hf.2 x y)

lemma isCompact_LipSet : IsCompact LipSet := by
  refine BoundedContinuousFunction.arzela_ascoli₂ (Icc (-1:ℝ) 1) isCompact_Icc LipSet ?_ ?_ ?_
  · have e : LipSet = {f : I01 →ᵇ ℝ | f z0 = 0} ∩
        ⋂ x : I01, ⋂ y : I01, {f : I01 →ᵇ ℝ | dist (f x) (f y) ≤ dist x y} := by
      ext f; simp only [LipSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    rw [e]
    refine IsClosed.inter (isClosed_eq (continuous_eval_const z0)
      continuous_const) (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
    exact isClosed_le ((continuous_eval_const x).dist
      (continuous_eval_const y)) continuous_const
  · intro f x hf
    have h := hf.2 x z0
    rw [hf.1, Real.dist_eq, sub_zero, Subtype.dist_eq, Real.dist_eq] at h
    have hx : |(x:ℝ) - (z0:ℝ)| ≤ 1 := by
      simp only [z0, sub_zero]; rw [abs_of_nonneg x.2.1]; exact x.2.2
    exact abs_le.mp (h.trans hx)
  · exact (LipschitzWith.uniformEquicontinuous (fun f : LipSet => ((f : I01 →ᵇ ℝ) : I01 → ℝ)) 1
      (fun f => LipSet_lip f.2)).equicontinuous

/-- extension of a function on `[0, 1]` to `ℝ` -/
def extI (f : I01 →ᵇ ℝ) (t : ℝ) : ℝ := f (projIcc 0 1 zero_le_one t)

lemma extI_lip {f : I01 →ᵇ ℝ} (hf : f ∈ LipSet) : LipschitzWith 1 (extI f) := by
  have := (LipSet_lip hf).comp (LipschitzWith.projIcc (zero_le_one' ℝ))
  rw [mul_one] at this
  exact this

/-- clamp to `[−1, 1]` -/
def clamp (x : ℝ) : ℝ := max (-1) (min 1 x)

lemma abs_clamp (x : ℝ) : |clamp x| ≤ 1 := by
  unfold clamp; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma clamp_of_abs {x : ℝ} (h : |x| ≤ 1) : clamp x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold clamp; rw [min_eq_right h2, max_eq_right h1]

/-- the colouring whose primitives are `f0`, `f1` -/
def relOf (f0 f1 : I01 →ᵇ ℝ) : Rel where
  g0 := fun x => clamp (deriv (extI f0) x)
  g1 := fun x => clamp (deriv (extI f1) x)
  m0 := measurable_const.max (measurable_const.min (measurable_deriv _))
  m1 := measurable_const.max (measurable_const.min (measurable_deriv _))
  b0 := fun x => abs_clamp _
  b1 := fun x => abs_clamp _

lemma prim_clamp {f : I01 →ᵇ ℝ} (hf : f ∈ LipSet) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ s in (0:ℝ)..t, clamp (deriv (extI f) s)) = f ⟨t, ht⟩ := by
  have hl := extI_lip hf
  have hc : ∀ s, clamp (deriv (extI f) s) = deriv (extI f) s := fun s => clamp_of_abs (by
    have := norm_deriv_le_of_lipschitz (x₀ := s) hl
    simpa [Real.norm_eq_abs] using this)
  simp only [hc]
  rw [(hl.lipschitzOnWith (s := uIcc 0 t)).absolutelyContinuousOnInterval.integral_deriv_eq_sub]
  have h0 : extI f 0 = 0 := by
    simp only [extI]; rw [projIcc_left]; exact hf.1
  have ht' : extI f t = f ⟨t, ht⟩ := by simp only [extI]; rw [projIcc_of_mem _ ht]
  rw [h0, ht', sub_zero]

/-- the primitive of a bounded measurable function, on `[0, 1]` -/
def primB {u : ℝ → ℝ} (hu : BM u) : I01 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => ∫ s in (0:ℝ)..(x:ℝ), u s,
    hu.prim_cont.comp continuous_subtypeVal⟩

lemma primB_apply {u : ℝ → ℝ} (hu : BM u) (x : I01) : primB hu x = ∫ s in (0:ℝ)..(x:ℝ), u s := rfl

lemma primB_mem {u : ℝ → ℝ} (hu : BM u) (hb : ∀ x, |u x| ≤ 1) : primB hu ∈ LipSet := by
  refine ⟨by simp [primB_apply, z0], fun x y => ?_⟩
  rw [primB_apply, primB_apply, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
  have := (prim_lip hu.1 hb zero_le_one).dist_le_mul (x:ℝ) y
  simpa [Real.dist_eq] using this

/-- **`F` attains its minimum** -/
theorem exists_isMin (ha : 1 ≤ a) : ∃ g : Rel, IsMin a g := by
  set K : Set ((I01 →ᵇ ℝ) × (I01 →ᵇ ℝ)) := LipSet ×ˢ LipSet with hK
  set Fh : (I01 →ᵇ ℝ) × (I01 →ᵇ ℝ) → ℝ := fun p => F a (relOf p.1 p.2) with hFh
  have hKc : IsCompact K := isCompact_LipSet.prod isCompact_LipSet
  have h0mem : (0 : I01 →ᵇ ℝ) ∈ LipSet := ⟨by simp, fun x y => by simp⟩
  have hKne : K.Nonempty := ⟨(0, 0), h0mem, h0mem⟩
  have hlip : LipschitzOnWith 8 Fh K := by
    refine LipschitzOnWith.of_dist_le_mul (fun p hp q hq => ?_)
    rw [Real.dist_eq]
    have hd : ∀ (f f' : I01 →ᵇ ℝ), f ∈ LipSet → f' ∈ LipSet → dist f f' ≤ dist p q →
        ∀ t ∈ Icc (0:ℝ) 1, |(∫ s in (0:ℝ)..t, clamp (deriv (extI f) s))
          - ∫ s in (0:ℝ)..t, clamp (deriv (extI f') s)| ≤ dist p q := by
      intro f f' hf hf' hle t ht
      rw [prim_clamp hf ht, prim_clamp hf' ht, ← Real.dist_eq]
      exact (BoundedContinuousFunction.dist_coe_le_dist _).trans hle
    have := F_lip ha (relOf p.1 p.2) (relOf q.1 q.2)
      (hd p.1 q.1 hp.1 hq.1 (le_max_left _ _)) (hd p.2 q.2 hp.2 hq.2 (le_max_right _ _))
    simpa [hFh] using this
  obtain ⟨p, hpK, hpmin⟩ := hKc.exists_isMinOn hKne hlip.continuousOn
  refine ⟨relOf p.1 p.2, fun g' => ?_⟩
  set q : (I01 →ᵇ ℝ) × (I01 →ᵇ ℝ) := (primB (BM_g0 g'), primB (BM_g1 g')) with hq
  have hqK : q ∈ K := ⟨primB_mem (BM_g0 g') g'.b0, primB_mem (BM_g1 g') g'.b1⟩
  have hle : Fh p ≤ Fh q := hpmin hqK
  have heq : |F a (relOf q.1 q.2) - F a g'| ≤ 8 * 0 := by
    refine F_lip ha _ _ (fun t ht => ?_) (fun t ht => ?_)
    · show |(∫ s in (0:ℝ)..t, clamp (deriv (extI q.1) s)) - _| ≤ 0
      rw [prim_clamp hqK.1 ht, primB_apply]; simp
    · show |(∫ s in (0:ℝ)..t, clamp (deriv (extI q.2) s)) - _| ≤ 0
      rw [prim_clamp hqK.2 ht, primB_apply]; simp
  have : F a (relOf q.1 q.2) = F a g' := by
    rw [mul_zero] at heq; exact sub_eq_zero.mp (abs_nonpos_iff.mp heq)
  calc F a (relOf p.1 p.2) = Fh p := rfl
    _ ≤ Fh q := hle
    _ = F a g' := this

end Rel

end Asym
