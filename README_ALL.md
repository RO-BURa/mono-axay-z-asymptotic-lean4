# 모든 정수 a ≥ 1 — Lean 4 형식화 (2026-12-12, 작성: AI Assistant)

## 최종 정리 (`Asym/Gap/AllGe1.lean`)

```lean
/-- 모든 정수 A ≥ 1, 모든 n -/
theorem Asym.Mmin_bounds_ge1 {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 7 * (n + 1) ≤ Mmin A n ∧
      (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n

theorem Asym.Mmin_asymptotic_ge1 {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    |(Mmin A n : ℝ) - (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A)| ≤ 7 * ((n:ℝ) + 1)

theorem Asym.mono_axay_z_all {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    (∀ col : ℕ → Bool,
      (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 7 * (n + 1) ≤ (monoTriples A n col : ℝ)) ∧
    (∃ col : ℕ → Bool,
      (monoTriples A n col : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n)
```

`Dst A = 8A³ + 4A² − 2A + 1`. `#print axioms` 결과는 `[propext, Classical.choice, Quot.sound]` 입니다.
오차가 7n이 아니라 7(n + 1)인 것은 a = 2의 하한(`L221.mono_2x2y_z`)이 n²/616 − 7(n + 1) 이기 때문입니다. a ≠ 2이면 하한 오차는 4n 입니다.

## 구간별 출처

| 구간 | 정리 | 파일 |
|---|---|---|
| a = 1 하한 | `Asym.Mmin_lower_one` : n²/11 − 4n ≤ M₁(n) | `Asym/Gap/OneSys.lean`, `Asym/Gap/One.lean` |
| a = 1 상한 | `Asym.Mmin_upper_one` : M₁(n) ≤ n²/11 + 7n | `Asym/Gap/OneUpper.lean` |
| a = 2 | `L221.mono_2x2y_z` (하한), `Asym.Mmin_upper_exact` (상한) | `Far221/` (`mono-2x2y-z-lean4` 의 `lean/` 를 그대로 복사) |
| a = 3, 4 | `Axay34.M3_bounds`, `Axay34.M4_bounds` | `Axay34/` |
| 5 ≤ a < 64 | `Asym.Mmin_lower_ge5_final` | `Asym/Gap/` (`README_GAP.md`) |
| a ≥ 64 | `Asym.Mmin_lower_exact_64` | `Asym/Bal24.lean` |
| 상한 (a ≥ 2) | `Asym.Mmin_upper_exact` | `Asym/DiscStar.lean` |

## a = 1 의 증명 (`OneSys`, `One`)

- a = 1 이면 G = g0 이고 2∫₀¹ g0·P = P(1)² 이므로 F = 1/2 + ∫₀¹ g0(s)P(1 − s) ds + P(1)².
- 최소해 존재(`Exist`)와 g0 의 1차 조건(`Rel.foc0`, `FOC.lean` 의 g0 부분과 같은 논증)으로 g0 = −sign u (u(x) = P(1 − x) + P(1)) 이고 F = 1/2 − ∫|u|.
- v(x) = P(x) + c (c = P(1)) 로 두면 v(x) = u(1 − x) 이고 u' = sign v, v' = −sign u (`One.Sys`).
- |u| + |v| 는 양수인 동안 일정하므로(`fwd`, `H_le`) 점 (u, v) 는 정사각형 |u| + |v| = 3|c| 를 시계 방향으로 돈다. (2c, c) 에서 (c, 2c) 까지 시간 11c 가 걸리므로 11c ≤ 1 (`traj`).
- ∫|u| = ∫|v| = (3/2)c ≤ 3/22 이므로 F ≥ 4/11 = F*(1) (`one_min`, `relBound_one`).
- `contBound_of_relBound` 와 `Mmin_lower_of_cont` 가 이산 하한 n²/11 − 4n 을 준다.
- 상한: t = n/11 + 1, [1, 4t] ∪ (10t, 11t] 를 빨강으로 칠하면 단색 해가 T(4t) + 2T(t) + T(2t) ≤ 11t² (T(m) = m(m − 1)/2).

## 합치기에 관해

- `Far221.lean` 과 `Far221/` 는 `mono-2x2y-z-lean4` 저장소의 `lean/` 과 같은 내용입니다(같은 Lean, 같은 Mathlib).
- 그 저장소의 `Far221/Main.lean` 은 `native_decide` 를 쓰지만, 커널 판(`Kernel`, `KernelRows`, `KernelFinal`)이 따로 있고 `AllGe1` 이 가져오는 파일에는 `Main` 이 없습니다. 그래서 위 정리의 공리 목록에 `Lean.ofReduceBool` 이 나오지 않습니다.
- `lakefile.toml` 에 `Axay34`, `Far221` 라이브러리를 더했습니다.

## 빌드

```
lake exe cache get
lake build Asym.Gap.AllGe1
```

a = 4 커널 인증서 (`Axay34/Kern4_*`) 는 파일당 약 13–20분, 메모리 약 6 GB 가 듭니다. `Far221` 의 커널 판은 약 10분 걸립니다.
