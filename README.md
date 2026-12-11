**English** | [한국어](README.ko.md)

# ax + ay = z: M_a(n) = n²/(a³D(a)) + O(n) for every a ≥ 1 — Lean 4 formalisation

This repository formalises in Lean 4 + Mathlib the asymptotic theorem of `mono-axay-z-family/asymptotic/PROOF_ASYMPTOTIC.md` (the English version of the proof is the paper in `mono-axay-z-family/paper/`).

**Result.** The asymptotic theorem for the discrete problem itself is machine-checked **with no assumptions**, and all constants are explicit. Since 2026-12-11 the **exact value** is verified as well (Theorem G4 below): for every real a ≥ 64 the continuum minimum is J_min(a) = a/(8a³ + 4a² − 2a + 1), and n²/(a³D(a)) − 4n ≤ M_a(n) ≤ n²/(a³D(a)) + 7n for every integer a ≥ 64, where D(a) = 8a³ + 4a² − 2a + 1 and the upper bound holds for every integer a ≥ 2. So the conjecture M_a(n) = n²/(a³D(a)) + O(n) is verified for every a ≥ 64, in both directions. The first version of this proof needed a ≥ 32768; the threshold was then lowered to 128 (`Bal17`–`Bal21`) and to 64 (`Bal22`–`Bal24`). The second- and third-order terms (Theorems G and G3) are intermediate steps.

## Version 2.3 (2026-12-12): every a ≥ 1

The conjecture is now verified for **every integer a ≥ 1** in one statement (file `Asym/Gap/AllGe1.lean`):

```lean
/-- M_a(n) = n²/(a³·D(a)) + O(n) for every integer a ≥ 1, D(a) = 8a³ + 4a² − 2a + 1 -/
theorem Asym.Mmin_asymptotic_ge1 {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    |(Mmin A n : ℝ) - (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A)| ≤ 7 * ((n:ℝ) + 1)

/-- the same with the minimum written out: every colouring has at least, some colouring at most -/
theorem Asym.mono_axay_z_all {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    (∀ col : ℕ → Bool,
      (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 7 * (n + 1) ≤ (monoTriples A n col : ℝ)) ∧
    (∃ col : ℕ → Bool,
      (monoTriples A n col : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n)
```

`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for both; no `sorry`, no `native_decide` in the import closure.

| a | source | directory |
|---|---|---|
| 1 | `Asym.Mmin_lower_one` (relaxed minimiser, sign dynamics u' = sign v, v' = −sign u, 11c ≤ 1), `Asym.Mmin_upper_one` | `Asym/Gap/OneSys.lean`, `One.lean`, `OneUpper.lean` |
| 2 | `L221.mono_2x2y_z` from `mono-2x2y-z-lean4` (its `monoTriples` equals ours by `rfl`) | `Far221/` |
| 3, 4 | `Axay34.M3_bounds`, `Axay34.M4_bounds` (certificates checked with `decide +kernel`) | `Axay34/` |
| 5 … 63 | `Asym.Mmin_lower_ge5_final` | `Asym/Gap/` (see `README_GAP.md`) |
| ≥ 64 | `Asym.Mmin_lower_exact_64` | `Asym/Bal24.lean` |
| upper, a ≥ 2 | `Asym.Mmin_upper_exact` | `Asym/DiscStar.lean` |

Build: `lake build Asym.Gap.AllGe1` (the a = 4 kernel certificates take about 13–20 minutes and 6 GB each). Details are in `README_ALL.md`.
The rest of this README describes version 1 (a ≥ 64 and a → ∞) and is unchanged.

## What is proved

M_a(n) is the minimum over all 2-colourings of {1, …, n}; the objects counted are the monochromatic ordered solutions (x, y, z) ∈ [1, n]³ of ax + ay = z.

```lean
/-- integers a ≥ 65536 and all n:  (1 − 800/a)·n²/(8a⁶) − 4n ≤ M_a(n) ≤ n²/(8a⁶) -/
theorem Asym.Mmin_bounds {A : ℕ} (hA : 65536 ≤ A) (n : ℕ) :
    (1 - 800 / (A:ℝ)) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n ≤ Mmin A n
      ∧ (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6)

/-- ratio form:  1 − 800/a − 32a⁶/n ≤ 8a⁶·M_a(n)/n² ≤ 1  (n ≥ 1) -/
theorem Asym.Mmin_ratio {A n : ℕ} (hA : 65536 ≤ A) (hn : 1 ≤ n) :
    1 - 800 / (A:ℝ) - 32 * (A:ℝ) ^ 6 / n ≤ 8 * (A:ℝ) ^ 6 * Mmin A n / (n:ℝ) ^ 2
      ∧ 8 * (A:ℝ) ^ 6 * Mmin A n / (n:ℝ) ^ 2 ≤ 1

/-- the limit lim_{a→∞} lim_{n→∞} 8a⁶·M_a(n)/n² = 1 (ε form) -/
theorem Asym.Mmin_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      |8 * (A:ℝ) ^ 6 * Mmin A n / (n:ℝ) ^ 2 - 1| ≤ ε
```

**Exact value (Theorem G4).** This is `SECOND_ORDER.md` §8 of `mono-axay-z-family/asymptotic/`. Three places of the proof of Theorem G3 are sharpened: the red above the balanced point c consists of non-multiples, whose density is at most 1 − 1/a; the red multiples in [c, 2c] and [2c, 1] are paid separately by the red-sum term W₀; and the outer red pairs created by the red tail of g* are counted exactly by a triangle Fubini argument. The resulting lower bound c²/((a+1)(2a−1)) + a(1 − 2c)²/(2a+1) has minimum exactly a/D, attained at the balanced point of g*; in the remaining cases 8a²J ≥ 1. The colouring g* attains a/D.

```lean
/-- D(a) = 8a³ + 4a² − 2a + 1 -/
def Asym.Dst (a : ℝ) : ℝ := 8 * a ^ 3 + 4 * a ^ 2 - 2 * a + 1

/-- Theorem G4: every real a ≥ 64 and every colouring: J ≥ a/D(a) -/
theorem Asym.J_exact_64 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 64 ≤ a) :
    a / Dst a ≤ J a μ q ρ

/-- the exact value of the continuum minimum -/
theorem Asym.Jmin_exact_64 {a : ℝ} (ha : 64 ≤ a) : Jmin a = a / Dst a

/-- discrete form: integers A ≥ 64 and all n -/
theorem Asym.Mmin_lower_exact_64 {A : ℕ} (hA : 64 ≤ A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 4 * n ≤ Mmin A n
```

The earlier versions `J_exact`, `Jmin_exact`, `Mmin_lower_exact` (Bal15–Bal16) and `J_exact_128`, `Jmin_exact_128`, `Mmin_lower_exact_128` (Bal20–Bal21) have the hypotheses 32768 ≤ a and 128 ≤ a. The size of a is used only to locate the threshold of the colouring and the balanced point. `Bal17`–`Bal21` redo that step for a ≥ 128 (`SECOND_ORDER.md` §8.8):

```lean
/-- Lemma R₂ (free windows): if RR ≥ θω on [α/a, β/a] and RR ≥ (β − α)/a² on [2α, 2β],
    then J ≥ min(θα(β − α − s), s²)/a²   (0 < α ≤ β ≤ 2α, 2β ≤ a) -/
theorem Asym.lemmaR2 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) {α β θ s : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hβ2 : β ≤ 2 * α) (hβa : 2 * β ≤ a) (hθ : 0 ≤ θ) (hs : 0 ≤ s)
    (hR1 : ∀ ω ∈ Icc (α / a) (β / a), θ * ω ≤ RR (rd a μ q) ω)
    (hR2 : ∀ ω ∈ Icc (2 * α) (2 * β), (β - α) / a ^ 2 ≤ RR (rd a μ q) ω) :
    min (θ * α * (β - α - s)) (s ^ 2) / a ^ 2 ≤ J a μ q ρ
```

Lemma H₂ (`lemmaH2`) weakens the hypothesis 4e ≤ m of Lemma H to 2e ≤ b; Lemma F₂ (`far_red_small2`) is the far-red lemma for a ≥ 108; `prop_G3_crude` is Proposition G″ without the condition 1/2 − c ≤ c/12. With these, `G_core6` splits at b ≥ 12, b < 7/a, 7/a ≤ b ≤ 1/2 − 10/a and the main case. Theorems G and G3 also follow for a ≥ 128 (`J_second_order_128`, `J_third_order_128`, `Mmin_lower_second_128`, `Mmin_lower_third_128`).

`Bal22`–`Bal24` lower the threshold to 64 (`SECOND_ORDER.md` §8.9). The core lemmas of Propositions G″ and (H) are restated with weaker hypotheses: `bal_core3` needs only 0 < c, and `H_bound` needs only c ≥ 1/3 (both were c ≥ 2/5; the old statements follow). Lemma H₃ keeps the two error terms of Lemma S apart:

```lean
/-- Lemma H₃: blue mass of r on [0, b] at most e₁, red mass on [b, 1] at most e₂, bonus η ≤ b − e₁;
    m = min(b, 1/2 − b − e₂), Y_max = 1 − (2b + 2e₂ + 2η) − b/a -/
theorem Asym.lemmaH3 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) {b e₁ e₂ η : ℝ}
    (hb0 : 0 < b) (hη : 0 < η) (he₂ : 0 ≤ e₂)
    (hbl : b - Q (rd a μ q) b ≤ e₁) (hrd : Q (rd a μ q) 1 - Q (rd a μ q) b ≤ e₂)
    (hηb : η ≤ b - e₁) (hm1 : 0 < 1 / 2 - b - e₂)
    (hY : 0 < 1 - (2 * b + 2 * e₂ + 2 * η) - b / a) :
    min ((min b (1 / 2 - b - e₂)) ^ 2 - 2 * (min b (1 / 2 - b - e₂)) * e₁)
      (2 * η * (1 - (2 * b + 2 * e₂ + 2 * η) - b / a)) ≤ J a μ q ρ
```

At a balanced point c (Q(2c) = c) the blue mass below c equals the red mass of [c, 2c], so β(c) ≤ (c + 2)/a in either position of c relative to b. Lemma F₃ (`far_red_small3`, `hext_of_far3`) uses this to bound the far red mass by 9 for c ∈ [9/25, 1/2]; `RR_ge_half` counts the pairs in the second half of a block; `prop_G3_crude2` and `crude_arith2` keep the absorption terms (c/3)B(c/2) + c·g in the crude form. `G_core7` splits at b ≥ 13/2, b < 9/(2a), 9/(2a) ≤ b ≤ 1/2 − 6/a and the main case, and `Bal24` gives `Jmin_exact_64`, `Mmin_lower_exact_64` and Theorems G and G3 for a ≥ 64 (`J_second_order_64`, `J_third_order_64`, `Mmin_lower_second_64`, `Mmin_lower_third_64`).

The continuum upper bound is `J_star_opt`: multiples red on [0, 4a³/D) ∪ [a(1 − 1/D), a] (`muT`), non-multiples red on [0, (4a³ + 2a²)/D), large sums red; then J ≤ a/D (a ≥ 2).

**Discrete upper bound** (`DiscRev`, `DiscStar`; `SECOND_ORDER.md` §8.6). For m = Dt the thresholds of g* fall exactly on block ends, so the colouring `colStar` (multiples A k red for k ≤ 4A²t or k > (D − 1)t, the other integers of block k red for k ≤ (4A² + 2A)t) has g* as its step colouring, except on the block ends. `J` does not see countable sets (`J_congr_ctbl`), and Lemma 0 in the other direction (`disc_reduction_rev`: #mono ≤ m²J + 4A²m) gives the count for n = A²Dt; for other n we round up, or use the first-half colouring when n ≤ 4A²D.

```lean
/-- Lemma 0, the other direction (n = A²m, step colouring of col) -/
theorem Asym.disc_reduction_rev (hA : 1 ≤ A) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (monoTriples A (A * A * m) col : ℝ)
      ≤ (m:ℝ) ^ 2 * J A (muS A m col) (qS A m col) (rhoS A m col) + 4 * ((A:ℝ) ^ 2 * m)

/-- the discrete upper bound, every integer A ≥ 2 -/
theorem Asym.Mmin_upper_exact {A : ℕ} (hA : 2 ≤ A) (n : ℕ) :
    (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n

/-- the conjecture for every integer A ≥ 64 -/
theorem Asym.Mmin_exact_64 {A : ℕ} (hA : 64 ≤ A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 4 * n ≤ Mmin A n
      ∧ (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n
```

**Third-order term (Theorem G3).** This is `SECOND_ORDER.md` §7 of `mono-axay-z-family/asymptotic/`. At a balanced point the red mass above c equals the blue mass below c; the blue multiples needed for the second-order term therefore force red mass above c, and its linear cost is the third-order term. The matching upper bound comes from a colouring with two thresholds (multiples red on [0, A), non-multiples red on [0, B), large sums red).

```lean
/-- Theorem G3: every real a ≥ 32768 and every colouring: 8a²J ≥ 1 − 1/(2a) + 1/(2a²) − 2/a³ -/
theorem Asym.J_third_order (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 32768 ≤ a) :
    1 - 1 / (2 * a) + 1 / (2 * a ^ 2) - 2 / a ^ 3 ≤ 8 * a ^ 2 * J a μ q ρ

/-- both bounds:  1 − 1/(2a) + 1/(2a²) − 2/a³ ≤ 8a²·J_min ≤ 4a²/(4a² + 2a − 1) -/
theorem Asym.Jmin_third_bounds {a : ℝ} (ha : 32768 ≤ a) :
    1 - 1 / (2 * a) + 1 / (2 * a ^ 2) - 2 / a ^ 3 ≤ 8 * a ^ 2 * Jmin a
      ∧ 8 * a ^ 2 * Jmin a ≤ 4 * a ^ 2 / (4 * a ^ 2 + 2 * a - 1)

/-- the third-order term:  a²·(8a²·J_min(a) − 1 + 1/(2a)) → 1/2 -/
theorem Asym.Jmin_third_order :
    Filter.Tendsto (fun a => a ^ 2 * (8 * a ^ 2 * Jmin a - (1 - 1 / (2 * a)))) Filter.atTop
      (nhds (1 / 2))

/-- discrete form: integers A ≥ 32768 and all n -/
theorem Asym.Mmin_lower_third {A : ℕ} (hA : 32768 ≤ A) (n : ℕ) :
    (1 - 1 / (2 * (A:ℝ)) + 1 / (2 * (A:ℝ) ^ 2) - 2 / (A:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n
      ≤ Mmin A n
```

The upper bound is `J_two_opt`: with D′ = 4a² + 2a − 1, A = 2a²/D′ and B = (2a² + a)/D′, the colouring `lowInd A`, `lowInd B`, `fun _ => 1` has 8a²J ≤ 4a²/D′. The conjectured g* is better only at the next order.

**Second-order term for all colourings (Theorem G).** This is `SECOND_ORDER.md` §6 of `mono-axay-z-family/asymptotic/`. The proof measures the threshold at a *balanced point* c (Q(2c) = c). At that point the half-square computation of Lemma S charges every defect exactly its linear cost, so no ladder and no reduction to threshold colourings is needed.

```lean
/-- Theorem G: every real a ≥ 32768 and every colouring: 8a²J ≥ 1 − 1/(2a) − 1/a³ -/
theorem Asym.J_second_order (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 32768 ≤ a) :
    1 - 1 / (2 * a) - 1 / a ^ 3 ≤ 8 * a ^ 2 * J a μ q ρ

/-- both bounds for the minimum:  1 − 1/(2a) − 1/a³ ≤ 8a²·J_min ≤ 1 − 1/(2a+5) -/
theorem Asym.Jmin_second_bounds {a : ℝ} (ha : 32768 ≤ a) :
    1 - 1 / (2 * a) - 1 / a ^ 3 ≤ 8 * a ^ 2 * Jmin a
      ∧ 8 * a ^ 2 * Jmin a ≤ 1 - 1 / (2 * a + 5)

/-- the second-order term:  a·(1 − 8a²·J_min(a)) → 1/2 -/
theorem Asym.Jmin_second_order :
    Filter.Tendsto (fun a => a * (1 - 8 * a ^ 2 * Jmin a)) Filter.atTop (nhds (1 / 2))

/-- discrete form: integers A ≥ 32768 and all n -/
theorem Asym.Mmin_lower_second {A : ℕ} (hA : 32768 ≤ A) (n : ℕ) :
    (1 - 1 / (2 * (A:ℝ)) - 1 / (A:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n ≤ Mmin A n
```

With `Mmin_bounds` above (the upper bound n²/(8a⁶)) this gives the discrete second-order lower bound. For a ≥ 32768 it replaces the lower bound 1 − 800/a of `Mmin_bounds`. The versions for a ≥ 64 (`J_second_order_64`, `Mmin_lower_second_64`, and for the third order `J_third_order_64`, `Mmin_lower_third_64`) follow from Theorem G4.

**Second-order term in the threshold class (earlier result).** For colourings in which the non-multiples are coloured by a single threshold, the conjectured formula is verified up to its second-order term −1/(2a) (Proposition T of `mono-axay-z-family/asymptotic/SECOND_ORDER.md`, Proposition 9.2 of the paper; the matching upper bound is Proposition 9.1 of the paper).

```lean
/-- threshold predicate: the non-multiples are red on [0, B) and blue on [B, a] -/
def Asym.Thr (q : ℝ → ℝ) (a B : ℝ) : Prop :=
  (∀ x, 0 ≤ x → x < B → q x = 1) ∧ (∀ x, B ≤ x → x ≤ a → q x = 0)

/-- if a ≥ 8192 and q is a threshold, then 8a²J ≥ 1 − 1/(2a) − 1.001/a²,
    whatever the colour μ of the multiples and ρ of the large sums -/
theorem Asym.threshold_second_order (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 8192 ≤ a)
    (ht : Thr q a B) :
    1 - 1 / (2 * a) - 1001 / (1000 * a ^ 2) ≤ 8 * a ^ 2 * J a μ q ρ
```

The reversed threshold (blue first) is `threshold_second_order_blue`.

**Matching upper bound and the limit of the second-order term.** The "half red" colouring with only the first boundary of the multiples moved forward by 1/(4a+10) (again a threshold colouring) gives 8a²J ≤ 1 − 1/(2a+5) (`J_shift_opt`). So the following are verified for the minimum `JminThr a` over the threshold class.

```lean
/-- a ≥ 8192:  1 − 1/(2a) − 1.001/a² ≤ 8a²·J_min,thr ≤ 1 − 1/(2a+5) -/
theorem Asym.JminThr_bounds {a : ℝ} (ha : 8192 ≤ a) :
    1 - 1 / (2 * a) - 1001 / (1000 * a ^ 2) ≤ 8 * a ^ 2 * JminThr a
      ∧ 8 * a ^ 2 * JminThr a ≤ 1 - 1 / (2 * a + 5)

/-- second-order term:  a·(1 − 8a²·J_min,thr(a)) → 1/2 -/
theorem Asym.JminThr_second_order :
    Filter.Tendsto (fun a => a * (1 - 8 * a ^ 2 * JminThr a)) Filter.atTop (nhds (1 / 2))

/-- the upper bound for the minimum over all colourings improves too:
    8a²·J_min(a) ≤ 1 − 1/(2a+5)  (a ≥ 4) -/
theorem Asym.Jmin_upper_second {a : ℝ} (ha : 4 ≤ a) : 8 * a ^ 2 * Jmin a ≤ 1 - 1 / (2 * a + 5)
```

The conjectured g* lowers the upper bound a little further, to 8a³/D(a) = 1 − 1/(2a) + 1/(2a²) − …, but that value is not formalised in this repository. The simple colouring above suffices for the second-order term.

**Only two definitions need to be trusted.** To check that the theorem states the right problem, it is enough to read these two definitions (`Asym/DiscCount.lean`, `Asym/DiscMain.lean`).

```lean
def monoTriples (a n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => a * t.1 + a * t.2.1 = t.2.2 ∧ col t.1 = col t.2.1 ∧ col t.2.1 = col t.2.2)).card

def Mmin (A n : ℕ) : ℕ := sInf {k | ∃ col : ℕ → Bool, monoTriples A n col = k}
```

**Verification status.** There is no `sorry`. The only axioms used are Lean's three standard axioms (propext, Classical.choice, Quot.sound) (`#print axioms` in `Asym/Check.lean`). Everything was checked by compiling from scratch.

## Structure of the proof

| Lean name | Document | Content |
|---|---|---|
| `mono_decomp` | §1.3 (0a) | Cubic cancellation: #mono = Σ g(x)G(N − x) + Σ f(as)(2F(s−1) − (s−1)) |
| `disc_reduction` | §1.3 (0b)–(0c) | Lemma 0: for n = a²m, m²·J(step colouring) ≤ #mono + 3n |
| `disc_lower`, `disc_upper` | §1.3 (0d), §1.2 | The discrete lower bound, and the upper bound from the "first half red" colouring |
| `Jmin_limit`, `Jmin_bounds` | §8 | Continuum model: 8a²·J_min(a) → 1, and 1 − 800/a ≤ 8a²·J_min ≤ 1 for a ≥ 65536 |
| `asymptotic_rate` | §8 | For a ≥ 65536, J ≥ (1 − 800/a)/(8a²) for every colouring |
| `asymptotic_lower_explicit` | §8 | a₀(τ) = max(16384, 128/τ, 2/ε), ε = min(τ/400, 1/32768) |
| `lemmaS_explicit` | Lemma S (§3) | If E_X(q) ≤ (ε²/16)X², then q on [0, X/2] is within L¹ distance εX of some threshold function |
| `E_ge_half` | §3 (S1) | Half-square restriction |
| `one_sided`, `one_sided_up` | §3 (S2) | Excursion lemma |
| `J_half` | §1.2 | J ≤ 1/(8a²) for the "half red" colouring |
| `lemmaC`, `lemmaH`, `lemmaR`, `ladder` | Lemmas C, H, R, K | Threshold charging, excluding intermediate thresholds, excluding wide red, the ladder |
| `RR_sub_BB`, `RR_ge_two`, `J_swap`, `E_le_two_J` | (I1), (I5), (I6), (I3) | Basic identities and comparisons |
| `threshold_second_order`, `threshold_second_order_explicit` | SECOND_ORDER.md Proposition T | Second-order term in the threshold class: 8a²J ≥ 1 − 1/(2a) − 1.001/a² (a ≥ 8192) |
| `Thr.core`, `Thr.windows123` | Proposition T (R1), (R1′), (R2) | The three windows of small and middle sums |
| `Thr.half_red_deficit` | Proposition T (H) | For B = ½ − δ: 2δ²(1 − 1/a)²(1 − 1/(2a))² from the coupled sums [2B, 1] and the free sums [2aB, a] |
| `lam_trick` | Proposition T (T1) | Pointwise minimum for the multiples (λ trick) |
| `Thr.far`, `Thr.many_blue` | Proposition T (T0), (T1) | Distant thresholds, and too many blue multiples |
| `J_shift`, `J_shift_opt` | SECOND_ORDER.md §1 | The colouring with the first boundary of the multiples moved forward by δ: 8a²J ≤ (1 − 2δ)² + (8a + 16)δ², which equals 1 − 1/(2a+5) at δ = 1/(4a+10) |
| `JminThr_bounds`, `JminThr_second_order` | SECOND_ORDER.md §2, corollary | Both bounds in the threshold class, and the limit 1/2 of the second-order term |
| `Jmin_upper_second` | | Upper bound for the overall minimum, 8a²J_min ≤ 1 − 1/(2a+5) |
| `J_ge_split` | SECOND_ORDER.md §6.1 (B1) | Exact splitting cost = min(RR, BB) + c·P₊ + (1 − c)·P₋, so J ≥ E_a + W₀ + W₁ |
| `E_ge_half_ext` | §6.1 (B2) | Half-square bound of Lemma S, keeping the outer pairs on [Y, 2Y] |
| `bal_identity`, `int_P_bal` | §6.1 (B3) | Balanced identity: if Q(2c) = c, the half square equals Lin_c + 2cG + G² − (P₋, P₊ terms) |
| `far_red_bound` | §6.2 (d) | Red non-multiples beyond 2c: the error terms are at most 4g²/(1 − 2/a) |
| `W0_bound`, `E2_bound`, `E3_bound`, `phi0_excess` | §6.2 (b), (c), (f) | Tiny sums, the P₋ errors near 0 and 2c, the excess of Φ₀ |
| `H_bound` | §6.2 (e) | Half-red deficit for c = ½ − δ: (1 − 2/a)(2δ − δ/a)²/2 minus defect terms |
| `bal_core`, `prop_G_ge`, `prop_G_lt` | §6.2 | Proposition G′: J ≥ c²/(a(2a+1)) (+ the deficit if c < ½) |
| `far_red_small`, `hext_of_far` | §6.3, Lemma F | Little red mass on (a/2, a], hence the condition on the outer pairs |
| `G_core`, `J_second_order` | §6.3 | Theorem G: Lemma S once at scale a, Lemmas R and H for far thresholds, the balanced point by the intermediate value theorem |
| `final_arith` | §6.3 step 5 | min over δ of (2a/(2a+1))(1 − 2δ)² + 16a²h′δ² ≥ 1 − 1/(2a) − 1/a³ |
| `Jmin_second_bounds`, `Jmin_second_order`, `disc_lower_second`, `Mmin_lower_second` | Theorem G, corollaries | Both bounds for J_min, the limit 1/2, the discrete second-order bound |
| `bathtub_sq`, `red_above` | SECOND_ORDER.md §7.2 (R) | Red mass above a balanced point: its linear cost pays E₃ and β², β = blue mass below c |
| `int_min_phi3`, `phi3_excess` | §7.2 (P) | The multiples' trade-off with the forced red mass: Φ₀ + (N(c)/a)² ≥ c²(a+1)/(a²(2a+3)) + excess |
| `bal_core3`, `prop_G3_ge`, `prop_G3_lt` | §7.3 | Proposition G″: J ≥ c²(a+1)/(a²(2a+3)) (+ the half-red deficit if c < ½) |
| `final_arith3`, `half_arith3`, `G_core3`, `J_third_order` | §7.4 | Theorem G3 |
| `J_two`, `J_two_opt`, `Jmin_upper_third` | §7.5 | The two-threshold colouring: 8a²J ≤ 4a²/(4a² + 2a − 1) |
| `Jmin_third_bounds`, `Jmin_third_order`, `disc_lower_third`, `Mmin_lower_third` | Theorem G3, corollaries | Both bounds, the limit 1/2 of the third-order term, the discrete bound |
| `W0_seg` | SECOND_ORDER.md §8.2 (W) | W₀ on a segment [s, t] pays (s − 2β(t)) per unit of red multiples in [as, at] |
| `red_above5` | §8.2 (R′) | Red above a balanced point with density ≤ 1 − 1/a: pays E₃ and kβ², k = a/(a − 1) |
| `int_min_phi5`, `phi5_excess` | §8.2 (P′) | Φ₀ + N(c)²/(a(a − 1)) ≥ c²/((a+1)(2a−1)) + excess |
| `Kt`, `Kt_swap`, `ext_tri` | §8.2 (H′) | Triangle Fubini: Ext ≥ (2/a)∫_L^a μ(p)Q(a − p) dp |
| `int_min_H`, `H5_bound` | §8.2 (H′) | Half-red deficit with the exact slopes 1 and 2a: a(1 − 2c)²/(2a+1) minus defect terms |
| `bal_core5`, `prop_G5_ge`, `prop_G5_lt` | §8.3 | Proposition G‴ (case A): J ≥ c²/((a+1)(2a−1)) (+ a(1 − 2c)²/(2a+1) if c < ½) |
| `bal_coreB`, `prop_GB_ge`, `prop_GB_lt` | §8.4 | Case B (β > c/(5a)): the second-order trade-off plus the full β² |
| `final_arith5`, `caseA_ge_arith`, `caseB_ge_arith`, `caseB_lt_arith`, `caseC_arith`, `Dst_le` | §8.3–8.4 | The exact minimum a/D; 8a²J ≥ 1 in cases B and C |
| `G_core5`, `J_exact`, `disc_lower_exact`, `Mmin_lower_exact` | §8.5 | Theorem G4 and its discrete form (a ≥ 32768) |
| `muT`, `RRT_tail`, `J_star`, `J_star_opt`, `Jmin_upper_exact`, `Jmin_exact`, `Jmin_exact'` | §8.6 | The colouring g* attains a/D; J_min = a/D |
| `lemmaR2` | §8.8 | Lemma R₂: Lemma R with windows (α, β) of any size: J ≥ min(θα(β − α − s), s²)/a² |
| `lemmaH2` | §8.8 | Lemma H₂: Lemma H with 2e ≤ b instead of 4e ≤ m: J ≥ min(m² − 2me, 2e·Y_max) |
| `far_red_small2` | §8.8 | Lemma F₂: the far-red lemma for a ≥ 108 (window [a/2 + 1, a − 4]) |
| `prop_G3_crude`, `crude_arith` | §8.8 | Proposition G″ for a large half-red deficit (δ > c/12): the loss is at most (4/a)(2δ − δ/a) |
| `caseB_lt_arith2`, `caseC_arith2` | §8.8 | The arithmetic of cases B and C for a ≥ 128 |
| `G_core6`, `J_exact_128`, `disc_lower_exact_128`, `Mmin_lower_exact_128`, `Jmin_exact_128` | §8.8 | Theorem G4 for a ≥ 128 |
| `third_le_exact`, `J_third_order_128`, `J_second_order_128`, `Mmin_lower_third_128`, `Mmin_lower_second_128` | §8.8 | Theorems G and G3 for a ≥ 128, from Theorem G4 |
| `lemmaH3` | §8.9 | Lemma H₃: Lemma H with separate errors e₁ (blue below b), e₂ (red above b) and bonus η: J ≥ min(m² − 2me₁, 2η·Y_max) |
| `far_red_small3`, `hext_of_far3` | §8.9 | Lemma F₃: with β(c) ≤ (c + 2)/a and c ∈ [9/25, 1/2], the far red mass is at most 9 and BBᵉ ≥ RRᵉ on [2ac, a] (a ≥ 64) |
| `RR_ge_half` | §8.9 | Pairs in the second half of a block: RR(ω) ≥ 2(Q(Y) − Q(ω − Y)) − (2Y − ω) for Y ≤ ω ≤ 2Y |
| `prop_G3_crude2`, `crude_arith2` | §8.9 | Proposition G″ for c ≥ 1/3 and a large half-red deficit, keeping (c/3)B(c/2) + c·g; the loss is at most (2/a)(2w − c/3)₊ |
| `caseB_lt_arith3`, `caseC_arith3` | §8.9 | The arithmetic of cases B and C for a ≥ 64 |
| `G_core7`, `J_exact_64` | §8.9 | Theorem G4 for a ≥ 64 |
| `Jmin_exact_64`, `Jmin_exact_64'`, `disc_lower_exact_64`, `Mmin_lower_exact_64`, `J_third_order_64`, `J_second_order_64`, `Mmin_lower_third_64`, `Mmin_lower_second_64` | §8.9 | J_min = a/D, the discrete form, and Theorems G and G3 for a ≥ 64 |
| `J_congr_ctbl` | §8.6 | J is unchanged if μ, q change on a countable set and ρ only on ω ≤ 1 |
| `term1_rev`, `term2_rev`, `disc_reduction_rev` | §1.3, §8.6 | Lemma 0 in the other direction: #mono ≤ m²J + 4A²m |
| `colThr`, `muS_colThr`, `qS_colThr`, `rhoS_colThr`, `J_colThr` | §8.6 | Colourings with thresholds at block ends: their step colouring is a threshold triple |
| `colStar`, `J_colStar`, `mono_colStar` | §8.6 | The discrete g* (m = Dt): J ≤ a/D, #mono ≤ n²/(A³D) + 4n for n = A²Dt |
| `Mmin_upper_exact`, `Mmin_exact_64` | §8.6 | M_A(n) ≤ n²/(A³D) + 7n for A ≥ 2; both bounds for A ≥ 64 |

## Differences from the document

- **The "no excursion" case of Lemma H.** Instead of the bathtub principle, the bonus is taken to be 2e. The bound weakens to J ≥ min(m²/2, 2e·Y_max), which suffices for the main proof since e ≥ 1/a.
- **Upper bound.** For the leading-order theorem the simpler "half red" colouring (J = 1/(8a²)) is used; it suffices for the limit. The document's g* (J = a/D) is `J_star_opt` (Bal16), used for J_min = a/D.
- **a in the continuum model.** The continuum theorems treat a as a real number; the discrete theorem applies them to integers a.
- **Main case of Proposition T.** Instead of the document's "two excess terms (bathtub principle)", a single inequality that holds pointwise for the density of the multiples is integrated (λ trick, λ = c(m − m*)). The constant in the conclusion (1.001) is the same. The far cases are handled by the Lean versions of Lemmas H and R.

## Files

| File | Content |
|---|---|
| `Asym/Defs.lean` | Colour densities `Col`, r = μ/a + (1−1/a)q, RR, BB, Q, cost, J; tools for measurability and integrability |
| `Asym/Ident.lean` | (I1), (I5), monotonicity and Lipschitz property of Q, bounding J from below on sub-intervals |
| `Asym/Kernel.lean` | Outer blue-pair kernel for Lemma C, Fubini, pointwise lower bounds on two windows |
| `Asym/LemmaC.lean`, `LemmaH.lean`, `LemmaR.lean` | Lemmas C, H, R |
| `Asym/Swap.lean` | Colour swap, E_X ≤ 2J, threshold predicates, the statement of `LemmaS` |
| `Asym/Ladder.lean` | Lemma K |
| `Asym/Main.lean` | Case analysis `asymptotic_lower_core` |
| `Asym/LemmaS1.lean`–`LemmaS3.lean` | Lemma S (half square, excursion lemma, assembly), explicit a₀ and rate |
| `Asym/Upper.lean` | "Half red" upper bound, `Jmin`, the continuum limit |
| `Asym/DiscCount.lean` | Discrete count `monoTriples`, cubic-cancellation decomposition `mono_decomp` |
| `Asym/DiscStep.lean` | Step densities μ, q, ρ built from a colouring, Q at block ends, triangle Fubini |
| `Asym/DiscBound.lean` | Lemma 0 `disc_reduction` |
| `Asym/DiscMain.lean` | Discrete theorems `disc_lower`, `disc_upper`, `Mmin_bounds`, `Mmin_ratio`, `Mmin_limit` |
| `Asym/Thr1.lean` | Threshold predicate `Thr`, pointwise lower bounds on the five windows |
| `Asym/Thr2.lean` | Window decomposition `J_ge_windows`, integrals over the small and middle sums (`W3_bound`) |
| `Asym/Thr3.lean` | Half-red deficit `Thr.half_red_deficit` (including Fubini) |
| `Asym/Thr4.lean` | Values at a threshold, the bathtub bound, the λ trick `lam_trick` |
| `Asym/Thr5.lean` | Assembly: `Thr.core`, `Thr.many_blue`, `Thr.far`, numerical endgame, `threshold_second_order` |
| `Asym/Thr6.lean` | Matching upper bound `J_shift_opt`, minimum over the threshold class `JminThr`, `JminThr_bounds`, `JminThr_second_order`, `Jmin_upper_second` |
| `Asym/Bal1.lean` | Theorem G (1): exact splitting `J_ge_split`, half square with outer pairs `E_ge_half_ext` |
| `Asym/Bal2.lean` | Theorem G (2): `∫₀^X Q` by Fubini, the balanced identity `bal_identity`, triangle bounds, `far_red_bound` |
| `Asym/Bal3.lean` | Theorem G (3): tiny sums `W0_bound`, `E2_bound`, `E3_bound`, the excess `phi0_excess` |
| `Asym/Bal4.lean` | Theorem G (4): outer-pair counts `RRe_eq`, the half-red deficit `H_bound` (c ≥ 1/3) |
| `Asym/Bal5.lean` | Theorem G (5): assembly `bal_core`, Proposition G′ (`prop_G_ge`, `prop_G_lt`) |
| `Asym/Bal6.lean` | Theorem G (6): Lemma F `far_red_small`, `hext_of_far`, the minimisation `final_arith` |
| `Asym/Bal7.lean` | Theorem G (7): `G_core`, `J_second_order`, `Jmin_second_bounds`, `Jmin_second_order`, `disc_lower_second`, `Mmin_lower_second` |
| `Asym/Bal8.lean` | Theorem G3 (1): bathtub `bathtub_sq`, red mass above a balanced point `red_above`, `phi3_excess` |
| `Asym/Bal9.lean` | Theorem G3 (2): Proposition G″ (`bal_core3` for c > 0, `prop_G3_ge`, `prop_G3_lt`), `final_arith3` |
| `Asym/Bal10.lean` | Theorem G3 (3): `G_core3`, `J_third_order`, `disc_lower_third`, `Mmin_lower_third` |
| `Asym/Bal11.lean` | Theorem G3 (4): the two-threshold colouring `J_two`, `J_two_opt`, `Jmin_upper_third`, `Jmin_third_bounds`, `Jmin_third_order` |
| `Asym/Bal12.lean` | Theorem G4 (1): `W0_seg`, `red_above5`, `phi5_excess`, the triangle kernel `Kt` and `ext_tri`, `int_min_H`, `H5_bound` |
| `Asym/Bal13.lean` | Theorem G4 (2): `Dst`, the core of Proposition G‴ `bal_core5` |
| `Asym/Bal14.lean` | Theorem G4 (3): `prop_G5_ge`, `prop_G5_lt`, case B (`bal_coreB`, `prop_GB_ge`, `prop_GB_lt`), the arithmetic (`final_arith5`, cases B and C) |
| `Asym/Bal15.lean` | Theorem G4 (4): `G_core5`, `J_exact`, `disc_lower_exact`, `Mmin_lower_exact` |
| `Asym/Bal16.lean` | Theorem G4 (5): g* (`muT`, `RRT_tail`, `J_star`, `J_star_opt`), `Jmin_upper_exact`, `Jmin_exact` |
| `Asym/Bal17.lean` | Theorem G4 for a ≥ 128 (1): Lemma R₂ `lemmaR2` |
| `Asym/Bal18.lean` | Theorem G4 for a ≥ 128 (2): Lemma H₂ `lemmaH2` |
| `Asym/Bal19.lean` | Theorem G4 for a ≥ 128 (3): `far_red_small2`, `caseB_lt_arith2`, `caseC_arith2`, `prop_G3_crude`, `crude_arith` |
| `Asym/Bal20.lean` | Theorem G4 for a ≥ 128 (4): `G_core6`, `J_exact_128` |
| `Asym/Bal21.lean` | Theorem G4 for a ≥ 128 (5): `Jmin_exact_128`, `disc_lower_exact_128`, `Mmin_lower_exact_128`; Theorems G and G3 for a ≥ 128 |
| `Asym/Bal22.lean` | Theorem G4 for a ≥ 64 (1): Lemma H₃ `lemmaH3`, Lemma F₃ (`far_red_small3`, `hext_of_far3`), `RR_ge_half`, `prop_G3_crude2`, `crude_arith2`, `caseB_lt_arith3`, `caseC_arith3` |
| `Asym/Bal23.lean` | Theorem G4 for a ≥ 64 (2): `G_core7`, `J_exact_64` |
| `Asym/Bal24.lean` | Theorem G4 for a ≥ 64 (3): `Jmin_exact_64`, `disc_lower_exact_64`, `Mmin_lower_exact_64`; Theorems G and G3 for a ≥ 64 |
| `Asym/DiscRev.lean` | Discrete upper bound (1): `J_congr_ctbl`, `term1_rev`, `term2_rev`, `disc_reduction_rev` |
| `Asym/DiscStar.lean` | Discrete upper bound (2): `colThr`, the discrete g* `colStar`, `Mmin_upper_exact`, `Mmin_exact_64` |
| `Asym/Check.lean` | `#print axioms` |

## Build

```
lake exe cache get
lake build
lake env lean Asym/Check.lean
```

- Uses Lean `v4.37.0-rc2` and Mathlib `f5b7d335` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
- A full compile on top of a cached Mathlib takes about 10 minutes (50 files, about 15000 lines).
- Other versions may turn deprecation warnings (`if_pos`, `push_neg`, etc.) into errors, so keep the versions pinned.

**AI assistance.** This formalisation was developed with substantial help from an AI assistant.
