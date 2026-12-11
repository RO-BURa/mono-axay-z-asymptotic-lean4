/-
  Axay34.FarKernel — a data-independent, kernel-friendly form of the far-region certificate check.

  The certificate data (quadratic form Q, diagonal μ, distance vector w, ζ, the triangle multipliers
  and the factor L of the Gram part) are stored as integers with common denominators.  The residual
  matrix  R = G·(scale·S − L Lᵀ)  is then an integer matrix, and the diagonal-dominance check of R is
  a per-row integer computation (`rowOK`).  The theorem `far_generic` turns these checks into the
  conclusion of `Axay34.core`.
-/
import Axay34.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

open Finset

namespace Axay34

variable {n : ℕ}

/-! ### Triangles with integer weights -/

/-- a triangle inequality with an integer weight `v` (multiplier `v / Dv`) -/
structure ITri (n : ℕ) where
  p : Fin n
  q : Fin n
  r : Fin n
  s1 : ℤ
  s2 : ℤ
  s3 : ℤ
  v : ℕ
  deriving DecidableEq

def ITri.toTri (Dv : ℚ) (t : ITri n) : Tri n := ⟨t.p, t.q, t.r, t.s1, t.s2, t.s3, (t.v : ℚ) / Dv⟩

/-- twice the entry of the symmetric matrix of the triangle form -/
def ITri.imat (t : ITri n) (i j : Fin n) : ℤ :=
  (if i = t.p ∧ j = t.q then t.s1 else 0) + (if i = t.q ∧ j = t.p then t.s1 else 0) +
  (if i = t.q ∧ j = t.r then t.s2 else 0) + (if i = t.r ∧ j = t.q then t.s2 else 0) +
  (if i = t.p ∧ j = t.r then t.s3 else 0) + (if i = t.r ∧ j = t.p then t.s3 else 0)

lemma ITri.mat_eq (Dv : ℚ) (t : ITri n) (i j : Fin n) :
    (t.toTri Dv).mat i j = (t.imat i j : ℚ) / 2 := by
  unfold Tri.mat ITri.imat ITri.toTri
  push_cast
  split_ifs <;> ring

lemma Tri.mat_symm (t : Tri n) (i j : Fin n) : t.mat i j = t.mat j i := by
  unfold Tri.mat
  have e1 : ∀ a b c d : Fin n, ((a = c ∧ b = d) ↔ (b = d ∧ a = c)) := fun _ _ _ _ => and_comm
  simp only [e1 j i]
  ring

def ITri.sok (t : ITri n) : Bool :=
  (t.s1 == 1 && t.s2 == 1 && t.s3 == 1) || (t.s1 == 1 && t.s2 == -1 && t.s3 == -1) ||
  (t.s1 == -1 && t.s2 == 1 && t.s3 == -1) || (t.s1 == -1 && t.s2 == -1 && t.s3 == 1)

lemma ITri.ok_of (Dv : ℚ) (hDv : 0 < Dv) (t : ITri n) (h : t.sok = true) : (t.toTri Dv).ok := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) hDv.le, ?_⟩
  unfold ITri.sok at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc, or_assoc] at h
  unfold ITri.toTri
  exact h

def ITri.hasIdx (t : ITri n) (i : Fin n) : Bool := (i == t.p) || (i == t.q) || (i == t.r)

def ITri.touches (t : ITri n) (i j : Fin n) : Bool := t.hasIdx i && t.hasIdx j

lemma ITri.imat_eq_zero (t : ITri n) (i j : Fin n) (h : t.touches i j = false) : t.imat i j = 0 := by
  unfold ITri.touches ITri.hasIdx at h
  simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  unfold ITri.imat
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ <;> simp [h1, h2, h3]

lemma list_sum_filter_of_zero {α : Type*} (l : List α) (P : α → Bool) (f : α → ℤ)
    (hf : ∀ a, P a = false → f a = 0) : (l.map f).sum = ((l.filter P).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : P a = true
    · simp [ha, ih]
    · have hb : P a = false := by simpa using ha
      simp [hb, hf a hb, ih]

lemma list_filter_filter_of_imp {α : Type*} (l : List α) (P Q : α → Bool)
    (h : ∀ a, Q a = true → P a = true) : (l.filter P).filter Q = l.filter Q := by
  rw [List.filter_filter]
  congr 1; funext a
  by_cases hq : Q a = true
  · simp [hq, h a hq]
  · simp at hq; simp [hq]

/-- the integer triangle part of row `i`, computed from the per-row list `rows i` -/
def ITSrow (rows : Fin n → List (ITri n)) (i j : Fin n) : ℤ :=
  (((rows i).filter (fun t => t.touches i j)).map (fun t => (t.v : ℤ) * t.imat i j)).sum

lemma ts_cast (Dv : ℚ) (ts : List (ITri n)) (i j : Fin n) :
    ((ts.map (ITri.toTri Dv)).map (fun t => t.v * t.mat i j)).sum
      = ((ts.map (fun t => (t.v : ℤ) * t.imat i j)).sum : ℚ) / (2 * Dv) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, ih, ITri.mat_eq]
    unfold ITri.toTri
    push_cast
    by_cases hD : Dv = 0
    · subst hD; simp
    · field_simp

lemma ts_eq_rows (Dv : ℚ) (ts : List (ITri n)) (rows : Fin n → List (ITri n))
    (hrows : ∀ i, rows i = ts.filter (fun t => t.hasIdx i)) (i j : Fin n) :
    ((ts.map (ITri.toTri Dv)).map (fun t => t.v * t.mat i j)).sum = (ITSrow rows i j : ℚ) / (2 * Dv) := by
  rw [ts_cast]
  congr 2
  unfold ITSrow
  rw [hrows i, list_filter_filter_of_imp ts (fun t => t.hasIdx i) (fun t => t.touches i j)
    (fun t h => by unfold ITri.touches at h; simp only [Bool.and_eq_true] at h; exact h.1)]
  exact list_sum_filter_of_zero ts _ _ (fun t ht => by rw [ITri.imat_eq_zero t i j ht, mul_zero])

/-! ### Integer dot products -/

def dotL : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

lemma sum_getD_mul_eq_dotL : ∀ (m : ℕ) (a b : List ℤ), a.length = m → b.length = m →
    ∑ k : Fin m, a.getD k.val 0 * b.getD k.val 0 = dotL a b
  | 0, a, b, ha, hb => by
    rw [List.length_eq_zero_iff] at ha hb; subst ha; subst hb; simp [dotL]
  | m + 1, a, b, ha, hb => by
    match a, b, ha, hb with
    | x :: a', y :: b', ha, hb =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
      rw [sum_getD_mul_eq_dotL m a' b' ha hb, dotL]

/-! ### The certificate data -/

/-- far-region certificate data, all as integers with common denominators -/
structure FarData (n : ℕ) where
  Qnum : List (List ℤ)
  Qd : ℚ
  muz : List ℤ
  Dm : ℚ
  wz : List ℤ
  Dw : ℚ
  zeta : ℚ
  Bnd : ℚ
  scale : ℚ
  Lnum : List (List ℤ)
  tris : List (ITri n)
  Dv : ℚ
  rowsA : List (List (ITri n))
  G : ℚ
  fQ : ℤ
  fM : ℤ
  fZ : ℤ
  fV : ℤ
  fL : ℤ

namespace FarData

variable (D : FarData n)

def Qz (i j : Fin n) : ℤ := (D.Qnum.getD i.val []).getD j.val 0
def Qm (i j : Fin n) : ℚ := (D.Qz i j : ℚ) / D.Qd
def mz (i : Fin n) : ℤ := D.muz.getD i.val 0
def muv (i : Fin n) : ℚ := (D.mz i : ℚ) / D.Dm
def wzv (i : Fin n) : ℤ := D.wz.getD i.val 0
def wv (i : Fin n) : ℚ := (D.wzv i : ℚ) / D.Dw
def Lz (i k : Fin n) : ℤ := (D.Lnum.getD i.val []).getD k.val 0
def Lm (i k : Fin n) : ℚ := (D.Lz i k : ℚ) / 2 ^ 40
def rows (i : Fin n) : List (ITri n) := D.rowsA.getD i.val []
def triQ : List (Tri n) := D.tris.map (ITri.toTri D.Dv)

/-- the integer residual matrix `G·(scale·S − L Lᵀ)` -/
def Rint (i j : Fin n) : ℤ :=
  D.fQ * D.Qz i j + (if i = j then D.fM * D.mz i else 0) + D.fZ * (D.wzv i * D.wzv j)
    - D.fV * ITSrow D.rows i j - D.fL * dotL (D.Lnum.getD i.val []) (D.Lnum.getD j.val [])

/-- the per-row diagonal-dominance check -/
def rowOK (i : Fin n) : Bool :=
  decide ((List.ofFn (fun j => |D.Rint i j|)).sum ≤ 2 * D.Rint i i)

/-- the checks that are not per-row -/
structure Valid : Prop where
  sym : ∀ i j : Fin n, D.Qz i j = D.Qz j i
  rows : ∀ i : Fin n, D.rows i = D.tris.filter (fun t => t.hasIdx i)
  sok : ∀ t ∈ D.tris, t.sok = true
  Llen : ∀ i : Fin n, (D.Lnum.getD i.val []).length = n
  mu : ∀ i : Fin n, 0 ≤ D.mz i
  Dm : 0 < D.Dm
  Dv : 0 < D.Dv
  Qd : 0 < D.Qd
  Dw : D.Dw ≠ 0
  zeta : 0 ≤ D.zeta
  scale : 0 < D.scale
  G : 0 < D.G
  fQ : (D.fQ : ℚ) = D.G * D.scale / D.Qd
  fM : (D.fM : ℚ) = D.G * D.scale / D.Dm
  fZ : (D.fZ : ℚ) = D.G * D.scale * D.zeta / D.Dw ^ 2
  fV : (D.fV : ℚ) = D.G * D.scale / (2 * D.Dv)
  fL : (D.fL : ℚ) = D.G / 2 ^ 80

variable {D}

lemma LL_eq (hv : D.Valid) (i j : Fin n) :
    ∑ k, D.Lm i k * D.Lm j k = (dotL (D.Lnum.getD i.val []) (D.Lnum.getD j.val []) : ℚ) / 2 ^ 80 := by
  rw [← sum_getD_mul_eq_dotL n _ _ (hv.Llen i) (hv.Llen j)]
  push_cast; rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold Lm Lz; ring

lemma R_eq (hv : D.Valid) (i j : Fin n) :
    (D.Rint i j : ℚ) = D.G * (D.scale * Smat D.Qm D.muv D.wv D.zeta D.triQ i j
      - ∑ k, D.Lm i k * D.Lm j k) := by
  rw [LL_eq hv]
  unfold Smat triQ
  rw [ts_eq_rows D.Dv D.tris D.rows hv.rows]
  unfold Rint Qm muv wv
  have hQd := hv.Qd.ne'
  have hDm := hv.Dm.ne'
  have hDv := hv.Dv.ne'
  have hDw := hv.Dw
  push_cast
  rw [hv.fQ, hv.fM, hv.fZ, hv.fV, hv.fL]
  split_ifs
  · field_simp
  · field_simp; ring

lemma Smat_symm (hv : D.Valid) (i j : Fin n) :
    Smat D.Qm D.muv D.wv D.zeta D.triQ i j = Smat D.Qm D.muv D.wv D.zeta D.triQ j i := by
  unfold Smat
  have h1 : D.Qm i j = D.Qm j i := by unfold Qm; rw [hv.sym i j]
  have h2 : (if i = j then D.muv i else 0) = (if j = i then D.muv j else 0) := by
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  have h3 : (D.triQ.map (fun t => t.v * t.mat i j)).sum = (D.triQ.map (fun t => t.v * t.mat j i)).sum := by
    congr 1; apply List.map_congr_left; intro t _; rw [Tri.mat_symm]
  rw [h1, h2, h3]; ring

end FarData

open FarData in
/-- **the far-region bound from the integer checks** -/
theorem far_generic (D : FarData n) (hv : D.Valid) (hrow : ∀ i, D.rowOK i = true)
    (x : Fin n → ℚ) (hx : ∀ i, |x i| ≤ 1) (hw : (∑ i, D.wv i * x i) ^ 2 ≤ D.Bnd) :
    -(∑ i, D.muv i) - D.zeta * D.Bnd - (D.triQ.map Tri.v).sum ≤ qf D.Qm x := by
  have hG := hv.G
  set R : Fin n → Fin n → ℚ := fun i j => D.scale * Smat D.Qm D.muv D.wv D.zeta D.triQ i j
      - ∑ k, D.Lm i k * D.Lm j k with hRdef
  have hRi : ∀ i j, R i j = (D.Rint i j : ℚ) / D.G := by
    intro i j; rw [R_eq hv i j]; field_simp; rfl
  have hsym : ∀ i j, R i j = R j i := by
    intro i j; simp only [hRdef]; rw [Smat_symm hv i j]
    congr 1; refine Finset.sum_congr rfl (fun k _ => ?_); ring
  refine core D.Qm D.muv D.wv D.zeta D.Bnd D.scale D.triQ D.Lm ?_ ?_ ?_ ?_ ?_ x hx hw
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
