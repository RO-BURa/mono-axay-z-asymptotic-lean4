/-
  Axay34.Loc2 — local lemma: the exact expansion of F around the optimal colouring,
     F(g) = F(g*) + ∫_[0,1] h0 w0 + ∫_[0,1/a] h1 w1 + (4/a²) Q(u),
  with u = (g* − g)/2, w = g*·u ∈ [0,1] (so |u| = w), Q(u) = A(U,U) + 2 B(U,u0), U = u0 + (a−1)u1.
  Written with AI Assistant.
-/
import Axay34.Loc1

open MeasureTheory Set

noncomputable section

namespace Axay34
namespace Loc

def U (a : ℝ) (u0 u1 : ℝ → ℝ) (x : ℝ) : ℝ := u0 x + (a - 1) * u1 x
def Qf (a : ℝ) (u0 u1 : ℝ → ℝ) : ℝ := A a (U a u0 u1) (U a u0 u1) + 2 * B a (U a u0 u1) u0

lemma good_U (a : ℝ) {u0 u1 : ℝ → ℝ} (g0 : Good u0) (g1 : Good u1) : Good (U a u0 u1) :=
  g0.add (g1.const_mul (a - 1))

section params
variable {a p1 p2 q : ℝ}

lemma linear_part (ha : 0 < a) (ha1 : 1/a ≤ 1) (o : Ord p1 q p2) {u0 u1 : ℝ → ℝ}
    (g0 : Good u0) (g1 : Good u1) :
    A a (U a u0 u1) (Gs a p1 p2 q) + B a (U a u0 u1) (gst0 p1 p2) + B a (Gs a p1 p2 q) u0
      = (∫ x in Icc (0:ℝ) 1, u0 x * ((Icc (0:ℝ) (1/a)).indicator (hA a p1 p2 q) x + psiE a p1 p2 q x))
        + (a - 1) * ∫ x in Icc (0:ℝ) (1/a), u1 x * hA a p1 p2 q x := by
  have hq0 : 0 ≤ q := o.h0.trans o.h1
  have gU := good_U a g0 g1
  have cI : IsCompact (Icc (0:ℝ) (1/a)) := isCompact_Icc
  have cI1 : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  have e1 : A a (U a u0 u1) (Gs a p1 p2 q)
      = ∫ s in Icc (0:ℝ) (1/a), U a u0 u1 s * PhiE a p1 p2 q (1/a - s) := by
    rw [A_iter gU (good_Gs a p1 p2 q)]
    exact setIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [profile_a ha o.h0 hq0 s hs])
  have e2 : B a (U a u0 u1) (gst0 p1 p2) = ∫ s in Icc (0:ℝ) (1/a), U a u0 u1 s * phiE a p1 p2 s := by
    rw [B_iter_left gU (good_gst0 p1 p2)]
    exact setIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [profile_phi ha o.h3 s hs])
  have e3 : B a (Gs a p1 p2 q) u0 = ∫ t in Icc (0:ℝ) 1, u0 t * psiE a p1 p2 q t := by
    rw [B_iter_right (good_Gs a p1 p2 q) g0]
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [profile_psi ha o.h0 hq0 t ht])
  have iU : IntegrableOn (U a u0 u1) (Icc (0:ℝ) (1/a)) := gint gU (vIcc _ _)
  have iu0 : IntegrableOn u0 (Icc (0:ℝ) (1/a)) := gint g0 (vIcc _ _)
  have iu1 : IntegrableOn u1 (Icc (0:ℝ) (1/a)) := gint g1 (vIcc _ _)
  have iu0' : IntegrableOn u0 (Icc (0:ℝ) 1) := gint g0 (vIcc _ _)
  have j1 : IntegrableOn (fun s => U a u0 u1 s * PhiE a p1 p2 q (1/a - s)) (Icc (0:ℝ) (1/a)) :=
    iU.mul_continuousOn (((continuous_PhiE a p1 p2 q).comp (by fun_prop)).continuousOn) cI
  have j2 : IntegrableOn (fun s => U a u0 u1 s * phiE a p1 p2 s) (Icc (0:ℝ) (1/a)) :=
    iU.mul_continuousOn (continuous_phiE a p1 p2).continuousOn cI
  have k0 : IntegrableOn (fun s => u0 s * hA a p1 p2 q s) (Icc (0:ℝ) (1/a)) :=
    iu0.mul_continuousOn (continuous_hA a p1 p2 q).continuousOn cI
  have k1 : IntegrableOn (fun s => (a - 1) * (u1 s * hA a p1 p2 q s)) (Icc (0:ℝ) (1/a)) :=
    (iu1.mul_continuousOn (continuous_hA a p1 p2 q).continuousOn cI).const_mul _
  have k0' : IntegrableOn (fun s => u0 s * hA a p1 p2 q s) (Icc (0:ℝ) 1) :=
    iu0'.mul_continuousOn (continuous_hA a p1 p2 q).continuousOn cI1
  have m2 : IntegrableOn (fun s => u0 s * psiE a p1 p2 q s) (Icc (0:ℝ) 1) :=
    iu0'.mul_continuousOn (continuous_psiE a p1 p2 q).continuousOn cI1
  have e12 : (∫ s in Icc (0:ℝ) (1/a), U a u0 u1 s * PhiE a p1 p2 q (1/a - s))
      + (∫ s in Icc (0:ℝ) (1/a), U a u0 u1 s * phiE a p1 p2 s)
      = (∫ s in Icc (0:ℝ) (1/a), u0 s * hA a p1 p2 q s)
        + (a - 1) * ∫ s in Icc (0:ℝ) (1/a), u1 s * hA a p1 p2 q s := by
    rw [← integral_add j1 j2, ← integral_const_mul, ← integral_add k0 k1]
    congr 1; ext s; unfold U hA; ring
  have hsub : Icc (0:ℝ) (1/a) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl ha1
  have e4 : (∫ x in Icc (0:ℝ) 1, u0 x * ((Icc (0:ℝ) (1/a)).indicator (hA a p1 p2 q) x + psiE a p1 p2 q x))
      = (∫ s in Icc (0:ℝ) (1/a), u0 s * hA a p1 p2 q s) + ∫ t in Icc (0:ℝ) 1, u0 t * psiE a p1 p2 q t := by
    have f : (fun x => u0 x * ((Icc (0:ℝ) (1/a)).indicator (hA a p1 p2 q) x + psiE a p1 p2 q x))
        = fun x => (Icc (0:ℝ) (1/a)).indicator (fun x => u0 x * hA a p1 p2 q x) x
            + u0 x * psiE a p1 p2 q x := by
      ext x
      by_cases h : x ∈ Icc (0:ℝ) (1/a)
      · rw [indicator_of_mem h, indicator_of_mem h]; ring
      · rw [indicator_of_notMem h, indicator_of_notMem h]; ring
    rw [f, integral_add (k0'.indicator measurableSet_Icc) m2, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr hsub]
  rw [e1, e2, e3, e4]
  linarith [e12]

lemma lin_h (ha : 0 < a) (ha1 : 1/a ≤ 1) (o : Ord p1 q p2) {u0 u1 : ℝ → ℝ}
    (g0 : Good u0) (g1 : Good u1) :
    -(4 / a ^ 2) * (A a (U a u0 u1) (Gs a p1 p2 q) + B a (U a u0 u1) (gst0 p1 p2) + B a (Gs a p1 p2 q) u0)
      = (∫ x in Icc (0:ℝ) 1, h0 a p1 p2 q x * (gst0 p1 p2 x * u0 x))
        + ∫ x in Icc (0:ℝ) (1/a), h1 a p1 p2 q x * (gst1 q x * u1 x) := by
  rw [linear_part ha ha1 o g0 g1]
  have f0 : (fun x => h0 a p1 p2 q x * (gst0 p1 p2 x * u0 x))
      = fun x => -(4 / a ^ 2) * (u0 x * ((Icc (0:ℝ) (1/a)).indicator (hA a p1 p2 q) x + psiE a p1 p2 q x)) := by
    ext x; have := gst0_sq p1 p2 x; unfold h0
    linear_combination (-(4 / a ^ 2) * u0 x * ((Icc (0:ℝ) (1/a)).indicator (hA a p1 p2 q) x
      + psiE a p1 p2 q x)) * this
  have f1 : (fun x => h1 a p1 p2 q x * (gst1 q x * u1 x))
      = fun x => -(4 / a ^ 2) * (a - 1) * (u1 x * hA a p1 p2 q x) := by
    ext x; have := gst1_sq q x; unfold h1
    linear_combination (-(4 / a ^ 2) * (a - 1) * u1 x * hA a p1 p2 q x) * this
  rw [f0, f1, integral_const_mul, integral_const_mul]
  ring

theorem expansion (ha : 0 < a) (ha1 : 1/a ≤ 1) (o : Ord p1 q p2) {u0 u1 : ℝ → ℝ}
    (g0 : Good u0) (g1 : Good u1) :
    F a (fun x => gst0 p1 p2 x - 2 * u0 x) (fun x => gst1 q x - 2 * u1 x)
      = F a (gst0 p1 p2) (gst1 q) + (∫ x in Icc (0:ℝ) 1, h0 a p1 p2 q x * (gst0 p1 p2 x * u0 x))
        + (∫ x in Icc (0:ℝ) (1/a), h1 a p1 p2 q x * (gst1 q x * u1 x)) + 4 / a ^ 2 * Qf a u0 u1 := by
  have gU := good_U a g0 g1
  have gS := good_Gs a p1 p2 q
  have gs0 := good_gst0 p1 p2
  have eG : Gc a (fun x => gst0 p1 p2 x - 2 * u0 x) (fun x => gst1 q x - 2 * u1 x)
      = fun x => 1 * Gs a p1 p2 q x + (-2) * U a u0 u1 x := by
    ext x; unfold Gc Gs U; ring
  have eG0 : Gc a (gst0 p1 p2) (gst1 q) = Gs a p1 p2 q := rfl
  have eg0 : (fun x => gst0 p1 p2 x - 2 * u0 x) = fun x => 1 * gst0 p1 p2 x + (-2) * u0 x := by
    ext x; ring
  have gG : Good (fun x => 1 * Gs a p1 p2 q x + (-2) * U a u0 u1 x) := (gS.const_mul 1).add (gU.const_mul (-2))
  have hlin := lin_h ha ha1 o g0 g1
  unfold F
  rw [eG, eG0, eg0]
  rw [A_lin_left gS gU gG, A_lin_right gS gS gU, A_lin_right gU gS gU,
    B_lin_left gS gU ((gs0.const_mul 1).add (g0.const_mul (-2))),
    B_lin_right gS gs0 g0, B_lin_right gU gs0 g0, A_symm (Gs a p1 p2 q) (U a u0 u1)]
  unfold Qf
  linear_combination hlin

/-! ## Relaxed colourings -/

def uu0 (p1 p2 : ℝ) (g0 : ℝ → ℝ) (x : ℝ) : ℝ := (gst0 p1 p2 x - g0 x) / 2
def uu1 (q : ℝ) (g1 : ℝ → ℝ) (x : ℝ) : ℝ := (gst1 q x - g1 x) / 2
def ww0 (p1 p2 : ℝ) (g0 : ℝ → ℝ) (x : ℝ) : ℝ := gst0 p1 p2 x * uu0 p1 p2 g0 x
def ww1 (q : ℝ) (g1 : ℝ → ℝ) (x : ℝ) : ℝ := gst1 q x * uu1 q g1 x

theorem expansion_adm (ha : 0 < a) (ha1 : 1/a ≤ 1) (o : Ord p1 q p2) {g0 g1 : ℝ → ℝ}
    (hg : Adm g0 g1) :
    F a g0 g1 = F a (gst0 p1 p2) (gst1 q) + (∫ x in Icc (0:ℝ) 1, h0 a p1 p2 q x * ww0 p1 p2 g0 x)
        + (∫ x in Icc (0:ℝ) (1/a), h1 a p1 p2 q x * ww1 q g1 x)
        + 4 / a ^ 2 * Qf a (uu0 p1 p2 g0) (uu1 q g1) := by
  have g0' : Good (uu0 p1 p2 g0) := by
    have := ((good_gst0 p1 p2).sub hg.good0).const_mul (1/2)
    convert this using 1; ext x; unfold uu0; ring
  have g1' : Good (uu1 q g1) := by
    have := ((good_gst1 q).sub hg.good1).const_mul (1/2)
    convert this using 1; ext x; unfold uu1; ring
  have e := expansion ha ha1 o (p2 := p2) g0' g1'
  have e0 : (fun x => gst0 p1 p2 x - 2 * uu0 p1 p2 g0 x) = g0 := by ext x; unfold uu0; ring
  have e1 : (fun x => gst1 q x - 2 * uu1 q g1 x) = g1 := by ext x; unfold uu1; ring
  rw [e0, e1] at e
  exact e

lemma good_uu0 {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) : Good (uu0 p1 p2 g0) := by
  have := ((good_gst0 p1 p2).sub hg.good0).const_mul (1/2)
  convert this using 1; ext x; unfold uu0; ring
lemma good_uu1 {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) : Good (uu1 q g1) := by
  have := ((good_gst1 q).sub hg.good1).const_mul (1/2)
  convert this using 1; ext x; unfold uu1; ring
lemma good_ww0 {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) : Good (ww0 p1 p2 g0) :=
  (good_gst0 p1 p2).mul (good_uu0 hg)
lemma good_ww1 {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) : Good (ww1 q g1) :=
  (good_gst1 q).mul (good_uu1 hg)

lemma ww0_mem {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) (x : ℝ) : 0 ≤ ww0 p1 p2 g0 x ∧ ww0 p1 p2 g0 x ≤ 1 := by
  have hb := abs_le.mp (hg.b0 x)
  unfold ww0 uu0
  rcases gst0_pm p1 p2 x with h | h <;> rw [h] <;> constructor <;> linarith [hb.1, hb.2]
lemma ww1_mem {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) (x : ℝ) : 0 ≤ ww1 q g1 x ∧ ww1 q g1 x ≤ 1 := by
  have hb := abs_le.mp (hg.b1 x)
  unfold ww1 uu1
  rcases gst1_pm q x with h | h <;> rw [h] <;> constructor <;> linarith [hb.1, hb.2]

lemma abs_uu0 (g0 : ℝ → ℝ) (x : ℝ) : |uu0 p1 p2 g0 x| = |ww0 p1 p2 g0 x| := by
  unfold ww0; rw [abs_mul, abs_gst0, one_mul]
lemma abs_uu1 (g1 : ℝ → ℝ) (x : ℝ) : |uu1 q g1 x| = |ww1 q g1 x| := by
  unfold ww1; rw [abs_mul, abs_gst1, one_mul]
lemma uu0_eq (g0 : ℝ → ℝ) (x : ℝ) : uu0 p1 p2 g0 x = gst0 p1 p2 x * ww0 p1 p2 g0 x := by
  unfold ww0; rw [← mul_assoc, gst0_sq, one_mul]
lemma uu1_eq (g1 : ℝ → ℝ) (x : ℝ) : uu1 q g1 x = gst1 q x * ww1 q g1 x := by
  unfold ww1; rw [← mul_assoc, gst1_sq, one_mul]

/-- the distance is twice the total weight -/
lemma distA_eq (a : ℝ) (g0 g1 : ℝ → ℝ) :
    distA a p1 p2 q g0 g1 = 2 * ((∫ x in Icc (0:ℝ) 1, |ww0 p1 p2 g0 x|)
      + ∫ x in Icc (0:ℝ) (1/a), |ww1 q g1 x|) := by
  unfold distA
  have f0 : (fun x => |g0 x - gst0 p1 p2 x|) = fun x => 2 * |ww0 p1 p2 g0 x| := by
    ext x; rw [← abs_uu0]; unfold uu0
    rw [show (gst0 p1 p2 x - g0 x) / 2 = (-(1/2)) * (g0 x - gst0 p1 p2 x) by ring, abs_mul]
    norm_num; ring
  have f1 : (fun x => |g1 x - gst1 q x|) = fun x => 2 * |ww1 q g1 x| := by
    ext x; rw [← abs_uu1]; unfold uu1
    rw [show (gst1 q x - g1 x) / 2 = (-(1/2)) * (g1 x - gst1 q x) by ring, abs_mul]
    norm_num; ring
  rw [f0, f1, integral_const_mul, integral_const_mul]; ring

end params

end Loc
end Axay34
