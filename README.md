**English** | [한국어](README.ko.md)

# Asymptotic theorem for ax + ay = z — Lean 4 formalisation (complete)

This repository formalises in Lean 4 + Mathlib the asymptotic theorem of `mono-axay-z-family/asymptotic/PROOF_ASYMPTOTIC.md` (the English version of the proof is the paper in `mono-axay-z-family/paper/`).

**Result.** The asymptotic theorem for the discrete problem itself is machine-checked **with no assumptions**, and all constants are explicit.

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

**Second-order term (new, continuum model).** For colourings in which the non-multiples are coloured by a single threshold, the conjectured formula is verified up to its second-order term −1/(2a) (Proposition T of `mono-axay-z-family/asymptotic/SECOND_ORDER.md`, Proposition 9.2 of the paper; the matching upper bound is Proposition 9.1 of the paper).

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

## Differences from the document

- **The "no excursion" case of Lemma H.** Instead of the bathtub principle, the bonus is taken to be 2e. The bound weakens to J ≥ min(m²/2, 2e·Y_max), which suffices for the main proof since e ≥ 1/a.
- **Upper bound.** Instead of the document's g* (J = a/D), the simpler "half red" colouring (J = 1/(8a²)) is used; it suffices for the limit.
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
| `Asym/Check.lean` | `#print axioms` |

## Build

```
lake exe cache get
lake build
lake env lean Asym/Check.lean
```

- Uses Lean `v4.37.0-rc2` and Mathlib `f5b7d335` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
- A full compile on top of a cached Mathlib takes about 4 minutes (24 files, about 5600 lines).
- Other versions may turn deprecation warnings (`if_pos`, `push_neg`, etc.) into errors, so keep the versions pinned.
