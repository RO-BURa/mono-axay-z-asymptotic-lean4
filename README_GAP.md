# 모든 정수 a ≥ 3 — Lean 4 형식화 (2026-12-11, 작성: AI Assistant)

## 최종 정리

```lean
/-- 모든 정수 A ≥ 3, 모든 n: 양쪽 한계 -/
theorem Asym.Mmin_bounds_ge3 {A : ℕ} (hA : 3 ≤ A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 4 * n ≤ Mmin A n ∧
      (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n

/-- M_A(n) = n²/(A³·D(A)) + O(n), |오차| ≤ 7n -/
theorem Asym.Mmin_asymptotic_ge3 {A : ℕ} (hA : 3 ≤ A) (n : ℕ) :
    |(Mmin A n : ℝ) - (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A)| ≤ 7 * (n:ℝ)
```

`D(A) = Dst A = 8A³ + 4A² − 2A + 1`. 두 정리 모두 `#print axioms` 결과는 `[propext, Classical.choice, Quot.sound]` 입니다.
`Asym/Gap`, `Axay34` 에 `sorry`, `admit`, `native_decide`, `axiom` 선언은 없습니다.

## 구간별 출처

| 구간 | 정리 | 파일 |
|---|---|---|
| a = 3, 4 | `Axay34.M3_bounds`, `Axay34.M4_bounds` | `Axay34/` (커널 검사 인증서, `decide +kernel`) |
| 5 ≤ a < 64 | `Asym.Mmin_lower_ge5_final` | `Asym/Gap/` |
| a ≥ 64 | `Asym.Mmin_lower_exact_64` | `Asym/Bal24.lean` (기존) |
| 상한 (a ≥ 2) | `Asym.Mmin_upper_exact` | `Asym/DiscStar.lean` (기존) |

## 5 ≤ a < 64 의 증명 구조 (`Asym/Gap`)

- `Rel`, `RelBasic`, `Bridge`, `Disc`: 이완 색칠 (g0, g1)과 함수 F, 연속 한계에서 이산 한계로 (a = 3, 4 쪽과 공통).
- `Blueprint`: 최소자 + 1계 조건 + 네 경우 → F ≥ F*.
- `Far`, `Pair`, `Area`, `LemmaA`, `LemmaB`, `Inner`, `Case3a`, `Case3b`, `Case4a`, `Case4b`: 마지막 영점 y 의 위치에 따른 네 경우.
- `PenId`: 벌점 부등식 (Pen1 + P3 ≤ F, 모든 a ≥ 1).
- `FOC`: 모든 최소자가 거의 모든 곳에서 1계 조건을 만족 (a > 1). F 를 이차형식으로 펼치고 −sign 방향으로 밀어 1차 항이 음수가 되는 모순.
- `Exist`: F 의 최소자 존재 (a ≥ 1). 원시함수에 대해 |F g − F g'| ≤ 8D, 1-립시츠 원시함수 집합의 콤팩트성 (아르첼라–아스콜리).
- `Assemble`, `Assemble_v2`, `Final`: 조립. `AllGe3`: a = 3, 4 와 합친 최종 정리.

## 빌드

```
lake exe cache get
lake build Asym.Gap.AllGe3
```

a = 4 커널 인증서 (`Axay34/Kern4_*`) 는 파일당 약 13–20분, 메모리 약 6 GB 가 듭니다 (4코어에서 2개씩 병렬로 전체 약 1시간 반).
