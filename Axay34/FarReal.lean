/-
  Axay34.FarReal — the far-region bound for REAL cell means from the integer certificate data
  (same per-row checks as `Axay34.far_generic`, conclusion over ℝ).  Written with AI Assistant.
-/
import Axay34.FarKernel
import Axay34.RealCore

open Finset

namespace Axay34

variable {n : ℕ}

open FarData in
theorem far_generic_real (D : FarData n) (hv : D.Valid) (hrow : ∀ i, D.rowOK i = true)
    (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) (hw : (∑ i, (D.wv i : ℝ) * x i) ^ 2 ≤ (D.Bnd : ℝ)) :
    -(∑ i, (D.muv i : ℝ)) - (D.zeta : ℝ) * D.Bnd - ((D.triQ.map Tri.v).sum : ℝ)
      ≤ qfX (fun i j => (D.Qm i j : ℝ)) x := by
  have hG := hv.G
  set R : Fin n → Fin n → ℚ := fun i j => D.scale * Smat D.Qm D.muv D.wv D.zeta D.triQ i j
      - ∑ k, D.Lm i k * D.Lm j k with hRdef
  have hRi : ∀ i j, R i j = (D.Rint i j : ℚ) / D.G := by
    intro i j; rw [R_eq hv i j]; field_simp; rfl
  have hsym : ∀ i j, R i j = R j i := by
    intro i j; simp only [hRdef]; rw [Smat_symm hv i j]
    congr 1; refine Finset.sum_congr rfl (fun k _ => ?_); ring
  refine coreX D.Qm D.muv D.wv D.zeta D.Bnd D.scale D.triQ D.Lm ?_ ?_ ?_ ?_ ?_ x hx hw
  · intro i; unfold muv; exact div_nonneg (by exact_mod_cast hv.mu i) hv.Dm.le
  · exact hv.zeta
  · intro t ht
    unfold triQ at ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact ITri.ok_of D.Dv hv.Dv t' (hv.sok t' ht')
  · exact hv.scale
  · intro i
    have hr := hrow i
    unfold rowOK at hr
    rw [decide_eq_true_iff, Fin.sum_ofFn] at hr
    have e1 : ∑ j, (|R i j| + |R j i|) / 2 = (∑ j, |(D.Rint i j : ℚ)|) / D.G := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← hsym i j, hRi, abs_div, abs_of_pos hG]; ring
    have hq : (∑ j, |(D.Rint i j : ℚ)|) ≤ 2 * (D.Rint i i : ℚ) := by exact_mod_cast hr
    have hnn : 0 ≤ (D.Rint i i : ℚ) := by
      have h0 : |(D.Rint i i : ℚ)| ≤ ∑ j, |(D.Rint i j : ℚ)| :=
        Finset.single_le_sum (f := fun j => |(D.Rint i j : ℚ)|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i)
      have := neg_abs_le (D.Rint i i : ℚ)
      linarith
    show ∑ j, (|R i j| + |R j i|) / 2 ≤ R i i + |R i i|
    rw [e1, hRi i i, abs_div, abs_of_pos hG, abs_of_nonneg hnn]
    rw [div_le_iff₀ hG]
    have : ((D.Rint i i : ℚ) / D.G + (D.Rint i i : ℚ) / D.G) * D.G = 2 * (D.Rint i i : ℚ) := by
      field_simp; ring
    rw [this]; exact hq

end Axay34
