/-
  Axay34.Glue4 — a = 4: the continuous bound F ≥ 1/9104 for every relaxed colouring,
  RelBound 4, ContBound 4 and the discrete lower bound.  Written with AI Assistant.
-/
import Axay34.Glue
import Axay34.LocA4
import Axay34.CellFinal4
import Axay34.Far4
import Axay34.FarReal
import Axay34.Equiv
import Asym.Gap.Disc

open MeasureTheory Set

noncomputable section

namespace Axay34
namespace A4

lemma Bnd_eq : F4.D.Bnd = 127803025 / 82882816 := rfl

/-- far from ±g*: the certificate, checked by the kernel, and the cell inequality -/
theorem far {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1)
    (hw : (1 + 1/4 - dist g0 g1) ^ 2 ≤ (1 + 1/4 - 2 * (75/18208)) ^ 2) :
    (1/9104 : ℝ) ≤ F 4 g0 g1 := by
  have hB : ((F4.D.Bnd : ℚ) : ℝ) = 127803025 / 82882816 := by rw [Bnd_eq]; norm_num
  have h1 := far_generic_real F4.D F4.valid F4.k_rowOK (xact g0 g1) (xact_bound hg)
    (by rw [lin hg, hB]; nlinarith [hw])
  have h2 := cell_ineq hg
  have h3 : ((F4.Fstar : ℚ) : ℝ) ≤ ((F4.Tc + F4.Cc - (∑ i, F4.D.muv i) - F4.D.zeta * F4.D.Bnd
      - (F4.D.triQ.map Tri.v).sum : ℚ) : ℝ) := Rat.cast_le.mpr F4.k_val
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_sum] at h3
  have hF : ((F4.Fstar : ℚ) : ℝ) = 1 / 9104 := by unfold F4.Fstar; norm_num
  linarith

/-- the continuous lower bound for a = 4 -/
theorem F_lower {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) : (1/9104 : ℝ) ≤ F 4 g0 g1 :=
  glue (p1 := 16/569) (p2 := 142/569) (q := 18/569) (r := 75/18208) (by norm_num)
    (fun g0 g1 hg hd => local_bound hg (by unfold dist; linarith))
    (fun g0 g1 hg hw => far hg hw) hg

theorem relBound : Asym.RelBound 4 :=
  relBound_of_F (by norm_num) (fun g0 g1 m0 m1 b0 b1 => by
    have e : Asym.Rel.Fst 4 = (1/9104 : ℝ) := by unfold Asym.Rel.Fst Asym.Dg; norm_num
    rw [e]; exact F_lower ⟨m0, m1, b0, b1⟩)

theorem contBound : Asym.ContBound ((4 : ℕ) : ℝ) := by
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
  exact Asym.contBound_of_relBound (by norm_num) relBound

/-- **a = 4, discrete lower bound**: n²/36416 − 4n ≤ M₄(n) -/
theorem Mmin_lower (n : ℕ) : (n:ℝ) ^ 2 / 36416 - 4 * n ≤ Asym.Mmin 4 n := by
  have h := Asym.Mmin_lower_of_cont (A := 4) (by norm_num) contBound n
  have e : ((4:ℕ):ℝ) ^ 3 * Asym.Dg ((4:ℕ):ℝ) = 36416 := by unfold Asym.Dg; norm_num
  rwa [e] at h

end A4
end Axay34
