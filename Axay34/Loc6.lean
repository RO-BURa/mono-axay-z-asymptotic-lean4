/-
  Axay34.Loc6 — the generic local theorem: under the numerical hypotheses `LocHyp`,
  every admissible colouring with distA ≤ 2r has F(g) ≥ F(g*).  Written with AI Assistant.
-/
import Axay34.Loc5

open MeasureTheory Set

noncomputable section

namespace Axay34
namespace Loc

theorem local_generic {a p1 p2 q aL aR bL bR cL cR dL κa κb κc hf r : ℝ}
    (H : LocHyp a p1 p2 q aL aR bL bR cL cR dL κa κb κc hf r) {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1)
    (hd : distA a p1 p2 q g0 g1 ≤ 2 * r) :
    F a (gst0 p1 p2) (gst1 q) ≤ F a g0 g1 := by
  have ha2 := H.ha
  have ha : 0 < a := by linarith
  have hia : 1/a ≤ 1 := by rw [div_le_one ha]; linarith
  have hia0 : 0 < 1/a := by positivity
  have o := H.o
  have o0 := o.h0; have o1 := o.h1; have o2 := o.h2; have o3 := o.h3
  have z1 := H.z1; have z2 := H.z2; have z3 := H.z3; have z4 := H.z4; have z5 := H.z5
  have z6 := H.z6; have z7 := H.z7
  have y1 := H.y1; have y2 := H.y2; have y3 := H.y3; have y4 := H.y4; have y5 := H.y5
  have kA1 := H.kA1; have kA3 := H.kA3
  have aR1 : aR ≤ 1/a := by linarith
  have bR1 : bR ≤ 1/a := by linarith
  -- weights and functions
  have gw0 : Good (ww0 p1 p2 g0) := good_ww0 hg
  have gw1 : Good (ww1 q g1) := good_ww1 hg
  have gu0 : Good (uu0 p1 p2 g0) := good_uu0 hg
  have gu1 : Good (uu1 q g1) := good_uu1 hg
  have mw0 : ∀ x, 0 ≤ ww0 p1 p2 g0 x ∧ ww0 p1 p2 g0 x ≤ 1 := ww0_mem hg
  have mw1 : ∀ x, 0 ≤ ww1 q g1 x ∧ ww1 q g1 x ≤ 1 := ww1_mem hg
  have w0n : ∀ x, 0 ≤ ww0 p1 p2 g0 x := fun x => (mw0 x).1
  have w1n : ∀ x, 0 ≤ ww1 q g1 x := fun x => (mw1 x).1
  -- expansion
  have hexp := expansion_adm (a := a) ha hia o hg
  -- integrability
  have iw0 : IntegrableOn (ww0 p1 p2 g0) (Icc (0:ℝ) 1) := gint gw0 (vIcc 0 1)
  have iw1 : IntegrableOn (ww1 q g1) (Icc (0:ℝ) (1/a)) := gint gw1 (vIcc 0 (1/a))
  have ih0 : IntegrableOn (fun x => h0 a p1 p2 q x * ww0 p1 p2 g0 x) (Icc (0:ℝ) 1) :=
    int_hw (measurable_h0 a p1 p2 q) (h0_bdd a p1 p2 q) gw0
  have ih1 : IntegrableOn (fun x => h1 a p1 p2 q x * ww1 q g1 x) (Icc (0:ℝ) (1/a)) :=
    (int_hw (measurable_h1 a p1 p2 q) (h1_bdd a p1 p2 q) gw1).mono_set (Icc_subset_Icc le_rfl hia)
  -- splitting the linear part
  have sh0 := split7 ih0 z1 z2 z3 z4.le z5 z6 z7
  have sh1 := split5 ih1 y1 y2 y3 y4.le y5
  have sw0 := split7 iw0 z1 z2 z3 z4.le z5 z6 z7
  have sw1 := split5 iw1 y1 y2 y3 y4.le y5
  -- zone and far bounds
  have bAL := wzone_left z2 H.ka (ii_of_Icc iw0 z1 z2 (by linarith)) (ii_of_Icc ih0 z1 z2 (by linarith))
    mw0 H.hzaL
  have bAR := wzone_right z3 H.ka (ii_of_Icc iw0 (by linarith) z3 (by linarith))
    (ii_of_Icc ih0 (by linarith) z3 (by linarith)) mw0 H.hzaR
  have bCL := wzone_left z5 H.kc (ii_of_Icc iw0 (by linarith) z5 (by linarith))
    (ii_of_Icc ih0 (by linarith) z5 (by linarith)) mw0 H.hzcL
  have bCR := wzone_right z6 H.kc (ii_of_Icc iw0 (by linarith) z6 z7)
    (ii_of_Icc ih0 (by linarith) z6 z7) mw0 H.hzcR
  have bBL := wzone_left y2 H.kb (ii_of_Icc iw1 y1 y2 (by linarith)) (ii_of_Icc ih1 y1 y2 (by linarith))
    mw1 H.hzbL
  have bBR := wzone_right y3 H.kb (ii_of_Icc iw1 (by linarith) y3 (by linarith))
    (ii_of_Icc ih1 (by linarith) y3 (by linarith)) mw1 H.hzbR
  have bD := wfar (c := 0) y5 (ii_of_Icc iw1 (by linarith) y5 le_rfl)
    (ii_of_Icc ih1 (by linarith) y5 le_rfl) mw1 H.hzd
  have bF0a := wfar z1 (ii_of_Icc iw0 le_rfl z1 (by linarith)) (ii_of_Icc ih0 le_rfl z1 (by linarith))
    mw0 H.hf0a
  have bF0b := wfar z4.le (ii_of_Icc iw0 (by linarith) z4.le (by linarith))
    (ii_of_Icc ih0 (by linarith) z4.le (by linarith)) mw0 H.hf0b
  have bF0c := wfar z7 (ii_of_Icc iw0 (by linarith) z7 le_rfl) (ii_of_Icc ih0 (by linarith) z7 le_rfl)
    mw0 H.hf0c
  have bF1a := wfar y1 (ii_of_Icc iw1 le_rfl y1 (by linarith)) (ii_of_Icc ih1 le_rfl y1 (by linarith))
    mw1 H.hf1a
  have bF1b := wfar y4.le (ii_of_Icc iw1 (by linarith) y4.le (by linarith))
    (ii_of_Icc ih1 (by linarith) y4.le (by linarith)) mw1 H.hf1b
  -- nonnegativity of the masses
  have nAL := ii_nonneg z2 w0n; have nAR := ii_nonneg z3 w0n
  have nCL := ii_nonneg z5 w0n; have nCR := ii_nonneg z6 w0n
  have n0a := ii_nonneg z1 w0n; have n0b := ii_nonneg z4.le w0n; have n0c := ii_nonneg z7 w0n
  have nBL := ii_nonneg y2 w1n; have nBR := ii_nonneg y3 w1n; have nD := ii_nonneg y5 w1n
  have n1a := ii_nonneg y1 w1n; have n1b := ii_nonneg y4.le w1n
  -- total mass
  have habs0 : ∀ x, |uu0 p1 p2 g0 x| = ww0 p1 p2 g0 x := fun x => by
    rw [abs_uu0, abs_of_nonneg (w0n x)]
  have habs1 : ∀ x, |uu1 q g1 x| = ww1 q g1 x := fun x => by
    rw [abs_uu1, abs_of_nonneg (w1n x)]
  have hdist := distA_eq (p1 := p1) (p2 := p2) (q := q) a g0 g1
  have e0 : (∫ x in Icc (0:ℝ) 1, |ww0 p1 p2 g0 x|) = ∫ x in Icc (0:ℝ) 1, ww0 p1 p2 g0 x :=
    integral_congr_ae (ae_of_all _ (fun x => abs_of_nonneg (w0n x)))
  have e1 : (∫ x in Icc (0:ℝ) (1/a), |ww1 q g1 x|) = ∫ x in Icc (0:ℝ) (1/a), ww1 q g1 x :=
    integral_congr_ae (ae_of_all _ (fun x => abs_of_nonneg (w1n x)))
  rw [e0, e1, sw0, sw1] at hdist
  -- the pieces of u
  have sa : ∀ x, x ∉ Icc aL aR → (Icc aL aR).indicator (uu0 p1 p2 g0) x = 0 :=
    fun x hx => indicator_of_notMem hx _
  have sc : ∀ x, x ∉ Icc cL cR → (Icc cL cR).indicator (uu0 p1 p2 g0) x = 0 :=
    fun x hx => indicator_of_notMem hx _
  have sb : ∀ x, x ∉ Icc bL bR → (Icc bL bR).indicator (uu1 q g1) x = 0 :=
    fun x hx => indicator_of_notMem hx _
  have sd : ∀ x, x ∉ Icc dL (1/a) → (Icc dL (1/a)).indicator (uu1 q g1) x = 0 :=
    fun x hx => indicator_of_notMem hx _
  have ga : Good ((Icc aL aR).indicator (uu0 p1 p2 g0)) := gu0.indicator measurableSet_Icc
  have gc : Good ((Icc cL cR).indicator (uu0 p1 p2 g0)) := gu0.indicator measurableSet_Icc
  have gb : Good ((Icc bL bR).indicator (uu1 q g1)) := gu1.indicator measurableSet_Icc
  have gd : Good ((Icc dL (1/a)).indicator (uu1 q g1)) := gu1.indicator measurableSet_Icc
  obtain ⟨hQA, hQB⟩ := QN_eval ha.le ga gc gb gd sa sc sb sd (by linarith) (by linarith)
    H.kA1 H.kA2 H.kA3 H.kA4 H.kA5 H.kA6 H.kA7 H.kB1 H.kB2 H.kB3 H.kB4 H.kB5 H.kB6 H.kB7 H.kB8
  -- values of the near pieces
  have iu0 : IntegrableOn (uu0 p1 p2 g0) (Icc (0:ℝ) (1/a)) := gint gu0 (vIcc _ _)
  have iu0' : IntegrableOn (uu0 p1 p2 g0) (Icc (0:ℝ) 1) := gint gu0 (vIcc _ _)
  have iu1 : IntegrableOn (uu1 q g1) (Icc (0:ℝ) (1/a)) := gint gu1 (vIcc _ _)
  have hUa := val_gen (σ := -1) (τ := 1) (w := ww0 p1 p2 g0) iu0 z1 z2 z3 aR1
    (fun x _ h2 => by rw [uu0_eq, gst0_neg (Or.inl h2)])
    (fun x h1 h2 => by rw [uu0_eq, gst0_pos h1.le (by linarith)])
  have hUc := val_gen (σ := 1) (τ := -1) (w := ww0 p1 p2 g0) iu0' (by linarith) z5 z6 z7
    (fun x h1 h2 => by rw [uu0_eq, gst0_pos (by linarith) h2.le])
    (fun x h1 _ => by rw [uu0_eq, gst0_neg (Or.inr h1)])
  have hUb := val_gen (σ := -1) (τ := 1) (w := ww1 q g1) iu1 y1 y2 y3 bR1
    (fun x _ h2 => by rw [uu1_eq, gst1_neg h2])
    (fun x h1 h2 => by rw [uu1_eq, gst1_pos h1.le (by linarith)])
  -- norms
  obtain ⟨nm0N, nm0F⟩ := norms_gen gw0 habs0 z1 (by linarith : aL ≤ aR) z4 (by linarith : cL ≤ cR) z7
  obtain ⟨nm1N, nm1F⟩ := norms_gen gw1 habs1 y1 (by linarith : bL ≤ bR) y4 y5 le_rfl
  have spA := ii_add iw0 z1 z2 z3 (by linarith)
  have spC := ii_add iw0 (by linarith) z5 z6 z7
  have spB := ii_add iw1 y1 y2 y3 (by linarith)
  rw [spA, spC] at nm0N
  rw [sw0, spA, spC] at nm0F
  rw [spB] at nm1N
  rw [sw1, spB] at nm1F
  -- the near and far functions
  have g0N : Good (fun x => (Icc aL aR).indicator (uu0 p1 p2 g0) x + (Icc cL cR).indicator (uu0 p1 p2 g0) x) :=
    ga.add gc
  have g1N : Good (fun x => (Icc bL bR).indicator (uu1 q g1) x + (Icc dL (1/a)).indicator (uu1 q g1) x) :=
    gb.add gd
  have g0F : Good (fun x => uu0 p1 p2 g0 x - (Icc aL aR).indicator (uu0 p1 p2 g0) x
      - (Icc cL cR).indicator (uu0 p1 p2 g0) x) := (gu0.sub ga).sub gc
  have g1F : Good (fun x => uu1 q g1 x - (Icc bL bR).indicator (uu1 q g1) x
      - (Icc dL (1/a)).indicator (uu1 q g1) x) := (gu1.sub gb).sub gd
  have gUN := good_U a g0N g1N
  have gUF := good_U a g0F g1F
  have hsplit := Q_split (a := a) (u0 := uu0 p1 p2 g0) (u1 := uu1 q g1) gUN gUF g0N g0F
    (fun x => by unfold U; ring) (fun x => by ring)
  have lUN := norm_U_le ha2 hia g0N g1N
  have lUF := norm_U_le ha2 hia g0F g1F
  beta_reduce at lUN lUF
  rw [nm0N, nm1N] at lUN
  rw [nm0F, nm1F] at lUF
  have nn : ∀ (D : Set ℝ) (f : ℝ → ℝ), 0 ≤ ∫ x in D, |f x| := fun D f =>
    integral_nonneg (fun x => abs_nonneg _)
  set mN := (∫ x in aL..p1, ww0 p1 p2 g0 x) + (∫ x in p1..aR, ww0 p1 p2 g0 x)
    + (∫ x in cL..p2, ww0 p1 p2 g0 x) + (∫ x in p2..cR, ww0 p1 p2 g0 x)
    + (∫ x in bL..q, ww1 q g1 x) + (∫ x in q..bR, ww1 q g1 x) + (∫ x in dL..(1/a), ww1 q g1 x)
    with hmN
  set mF := (∫ x in (0:ℝ)..aL, ww0 p1 p2 g0 x) + (∫ x in aR..cL, ww0 p1 p2 g0 x)
    + (∫ x in cR..1, ww0 p1 p2 g0 x) + (∫ x in (0:ℝ)..bL, ww1 q g1 x) + (∫ x in bR..dL, ww1 q g1 x)
    with hmF
  have hmN0 : 0 ≤ mN := by rw [hmN]; linarith
  have hmF0 : 0 ≤ mF := by rw [hmF]; linarith
  have hm : mN + mF ≤ r := by rw [hmN, hmF]; linarith
  have err := alg_err (a := a) (mN := mN) (mF := mF) (nn _ _) (nn _ _) (nn _ _) (nn _ _)
    (by rw [hmN]; linarith) (by rw [hmF]; linarith)
    (by rw [nm0N, hmN]; linarith) (by rw [nm0F, hmF]; linarith)
    (A_abs_le gUN gUF) (A_abs_le gUF gUN) (B_abs_le gUN g0F) (B_abs_le gUF g0N)
    (A_abs_le gUF gUF) (B_abs_le gUF g0F)
  -- the linear part
  have hI : κa * (∫ x in aL..p1, ww0 p1 p2 g0 x) ^ 2 / 2 + κa * (∫ x in p1..aR, ww0 p1 p2 g0 x) ^ 2 / 2
      + κb * (∫ x in bL..q, ww1 q g1 x) ^ 2 / 2 + κb * (∫ x in q..bR, ww1 q g1 x) ^ 2 / 2
      + κc * (∫ x in cL..p2, ww0 p1 p2 g0 x) ^ 2 / 2 + κc * (∫ x in p2..cR, ww0 p1 p2 g0 x) ^ 2 / 2
      + hf * mF
      ≤ (∫ x in Icc (0:ℝ) 1, h0 a p1 p2 q x * ww0 p1 p2 g0 x)
        + ∫ x in Icc (0:ℝ) (1/a), h1 a p1 p2 q x * ww1 q g1 x := by
    rw [sh0, sh1, hmF]
    have : hf * ((∫ x in (0:ℝ)..aL, ww0 p1 p2 g0 x) + (∫ x in aR..cL, ww0 p1 p2 g0 x)
      + (∫ x in cR..1, ww0 p1 p2 g0 x) + (∫ x in (0:ℝ)..bL, ww1 q g1 x) + (∫ x in bR..dL, ww1 q g1 x))
      = hf * (∫ x in (0:ℝ)..aL, ww0 p1 p2 g0 x) + hf * (∫ x in aR..cL, ww0 p1 p2 g0 x)
      + hf * (∫ x in cR..1, ww0 p1 p2 g0 x) + hf * (∫ x in (0:ℝ)..bL, ww1 q g1 x)
      + hf * (∫ x in bR..dL, ww1 q g1 x) := by ring
    rw [this]
    linarith [bAL, bAR, bCL, bCR, bBL, bBR, bD, bF0a, bF0b, bF0c, bF1a, bF1b]
  have hUa' : (∫ x in Icc (0:ℝ) (1/a), (Icc aL aR).indicator (uu0 p1 p2 g0) x)
      = -(∫ x in aL..p1, ww0 p1 p2 g0 x) + ∫ x in p1..aR, ww0 p1 p2 g0 x := by rw [hUa]; ring
  have hUb' : (∫ x in Icc (0:ℝ) (1/a), (Icc bL bR).indicator (uu1 q g1) x)
      = -(∫ x in bL..q, ww1 q g1 x) + ∫ x in q..bR, ww1 q g1 x := by rw [hUb]; ring
  have hUc' : (∫ x in Icc (0:ℝ) 1, (Icc cL cR).indicator (uu0 p1 p2 g0) x)
      = (∫ x in cL..p2, ww0 p1 p2 g0 x) - ∫ x in p2..cR, ww0 p1 p2 g0 x := by rw [hUc]; ring
  have fin := alg_final ha2 H.ka H.kb H.kc nAL nAR nBL nBR nCL nCR hmN0 hmF0 hm
    hUa' hUb' hUc' hI (H.pd _ _ _) err H.rad
  rw [hexp, hsplit, hQA, hQB]
  linarith [fin]

end Loc
end Axay34
