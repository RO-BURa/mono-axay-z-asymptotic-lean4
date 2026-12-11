/-
  Axay34.Glue3 — a = 3: the continuous bound F ≥ 4/6669 for every relaxed colouring,
  RelBound 3, ContBound 3 and the discrete lower bound.  Written with AI Assistant.
-/
import Axay34.Glue
import Axay34.LocA3
import Axay34.CellFinal3
import Axay34.Far3
import Axay34.FarReal
import Axay34.Equiv
import Asym.Gap.Disc

open MeasureTheory Set

noncomputable section

namespace Axay34
namespace A3

lemma Bnd_eq : F3.D.Bnd = 946729 / 549081 := rfl

/-- far from ±g*: the certificate, checked by the kernel, and the cell inequality -/
theorem far {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1)
    (hw : (1 + 1/3 - dist g0 g1) ^ 2 ≤ (1 + 1/3 - 2 * (5/494)) ^ 2) :
    (4/6669 : ℝ) ≤ F 3 g0 g1 := by
  have hB : ((F3.D.Bnd : ℚ) : ℝ) = 946729 / 549081 := by rw [Bnd_eq]; norm_num
  have h1 := far_generic_real F3.D F3.valid F3.k_rowOK (xact g0 g1) (xact_bound hg)
    (by rw [lin hg, hB]; nlinarith [hw])
  have h2 := cell_ineq hg
  have h3 : ((F3.Fstar : ℚ) : ℝ) ≤ ((F3.Tc + F3.Cc - (∑ i, F3.D.muv i) - F3.D.zeta * F3.D.Bnd
      - (F3.D.triQ.map Tri.v).sum : ℚ) : ℝ) := Rat.cast_le.mpr F3.k_val
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_sum] at h3
  have hF : ((F3.Fstar : ℚ) : ℝ) = 4 / 6669 := by unfold F3.Fstar; norm_num
  linarith

/-- the continuous lower bound for a = 3 -/
theorem F_lower {g0 g1 : ℝ → ℝ} (hg : Adm g0 g1) : (4/6669 : ℝ) ≤ F 3 g0 g1 :=
  glue (p1 := 12/247) (p2 := 82/247) (q := 14/247) (r := 5/494) (by norm_num)
    (fun g0 g1 hg hd => local_bound hg (by unfold dist; linarith))
    (fun g0 g1 hg hw => far hg hw) hg

theorem relBound : Asym.RelBound 3 :=
  relBound_of_F (by norm_num) (fun g0 g1 m0 m1 b0 b1 => by
    have e : Asym.Rel.Fst 3 = (4/6669 : ℝ) := by unfold Asym.Rel.Fst Asym.Dg; norm_num
    rw [e]; exact F_lower ⟨m0, m1, b0, b1⟩)

theorem contBound : Asym.ContBound ((3 : ℕ) : ℝ) := by
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num]
  exact Asym.contBound_of_relBound (by norm_num) relBound

/-- **a = 3, discrete lower bound**: n²/6669 − 4n ≤ M₃(n) -/
theorem Mmin_lower (n : ℕ) : (n:ℝ) ^ 2 / 6669 - 4 * n ≤ Asym.Mmin 3 n := by
  have h := Asym.Mmin_lower_of_cont (A := 3) (by norm_num) contBound n
  have e : ((3:ℕ):ℝ) ^ 3 * Asym.Dg ((3:ℕ):ℝ) = 6669 := by unfold Asym.Dg; norm_num
  rwa [e] at h

end A3
end Axay34
