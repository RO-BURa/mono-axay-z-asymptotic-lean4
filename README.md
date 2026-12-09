# ax + ay = z 점근 정리 — Lean 4 형식화 (2단계)

`mono-axay-z-family/asymptotic/PROOF_ASYMPTOTIC.md`의 점근 정리를 Lean 4 + Mathlib으로 옮기는 작업입니다.

**2단계 결과.** 보조정리 S(안정성)까지 증명해서, 연속 모델의 점근 정리가 **가정 없이** 기계 검증됩니다. 수렴 속도와 상수도 명시됩니다.

## 증명된 것

```lean
/-- 연속 모델의 점근 정리: 8a² · J_min(a) → 1 -/
theorem Asym.Jmin_limit :
    Filter.Tendsto (fun a => 8 * a ^ 2 * Jmin a) Filter.atTop (nhds 1)

/-- 양쪽 한계: a ≥ 65536이면 (1 − 800/a)/(8a²) ≤ J_min(a) ≤ 1/(8a²) -/
theorem Asym.Jmin_bounds {a : ℝ} (ha : 65536 ≤ a) :
    (1 - 800 / a) / (8 * a ^ 2) ≤ Jmin a ∧ Jmin a ≤ 1 / (8 * a ^ 2)
```

**뜻.**
- J는 연속 모델의 단색 해 밀도입니다(문서 §1). 단색 해 개수로는 #mono ≈ n²·J/a⁴입니다.
- J_min(a)는 모든 색칠(배수의 색 μ, 비배수의 색 q, 큰 합의 색 ρ, 값은 [0, 1])에 대한 J의 하한입니다.
- 그래서 a ≥ 65536이면 1 − 800/a ≤ 8a²·J_min(a) ≤ 1입니다.
- **검증 상태.** sorry가 없습니다. 쓰는 공리는 Lean 표준 공리 셋(propext, Classical.choice, Quot.sound)뿐입니다(`Asym/Check.lean`의 `#print axioms`). 전체를 처음부터 컴파일해서 확인했습니다.

**중간 정리들.**

| Lean 이름 | 문서 | 내용 |
|---|---|---|
| `lemmaS_explicit` | 보조정리 S (§3) | E_X(q) ≤ (ε²/16)X²이면 [0, X/2] 위의 q는 어떤 문턱 함수와 L¹ 거리 εX 이내 |
| `lemmaS_holds` | 보조정리 S | 1단계에서 가정이던 명제 `LemmaS`가 참 |
| `E_ge_half` | §3 (S1) | 반쪽 정사각형 제한: E_{2Y} ≥ Q(Y)² − ∫P₊ − ∫(K − P)₊ |
| `one_sided`, `one_sided_up` | §3 (S2) | 이탈 보조정리: ∫(−P)₊ ≤ d(2M − 2h) − d², ∫(P − K)₊ ≤ h(2M − 2d) − h² |
| `asymptotic_lower_unconditional` | 점근 정리′ | 모든 τ ∈ (0, 1/10)에 a₀가 있어서 a ≥ a₀이면 J ≥ (1 − τ)/(8a²) |
| `asymptotic_lower_explicit` | §8 | a₀ = max(16384, 128/τ, 2/ε), ε = min(τ/400, 1/32768) |
| `asymptotic_rate` | §8 | a ≥ 65536이면 J ≥ (1 − 800/a)/(8a²) |
| `J_half` | §1.2 | "반쪽 빨강" 색칠에서 J ≤ 1/(8a²) |
| `RR_sub_BB` | (I1) | 2색 상쇄 항등식 RR − BB = 2Q − ω |
| `RR_ge_two` | (I5) | ω ≥ 2b이면 RR(ω) ≥ 2∫₀ᵇ r(ξ)r(ω−ξ) |
| `J_swap` | (I6) | 두 색을 바꿔도 J는 그대로 |
| `E_le_two_J` | (I3) | 보조정리 S의 범함수 E_X(q) ≤ 2J |
| `lemmaC` | 보조정리 C | 문턱 B에서 J ≥ (B − 5e)²/(a(2a+1)) |
| `lemmaH` | 보조정리 H | 중간 문턱에서 J ≥ min(m²/2, 2e·Y_max) |
| `lemmaR` | 보조정리 R | 넓게 빨강이면 J ≥ L²/(64a²) |
| `ladder` | 보조정리 K | 사다리: 척도를 올라가며 문턱 위치를 추적 |
| `main_red`, `asymptotic_lower_core` | §8 | 세 경우 나누기와 상수 선택 |

## 남은 것

**이산 → 연속 환원(문서 §1.3, 보조정리 0)** 하나입니다.
- 내용: {1, …, n}의 모든 2-색칠에서 #mono ≥ (n²/a⁴)·J_min(a) − o(n²)입니다.
- 이것이 들어오면 정수 a에 대한 이산 명제 liminf_n M_a(n)/n² ≥ (1 − 800/a)/(8a⁶)까지 Lean으로 닫힙니다.
- a = 2판은 `mono-2x2y-z-lean4`의 `Disc*.lean`에 있습니다. 일반 a로 넓힐 계획은 문서 §10에 적었습니다.

## 문서와 다른 점

- **보조정리 H의 "이탈 없음" 경우.** 욕조 원리 대신 보너스를 2e로 잡았습니다. 그래서 하한이 J ≥ min(m²/2, 2e·Y_max)로 약해졌지만, e ≥ 1/a라서 본 증명에는 충분합니다.
- **상한.** 문서의 g*(J = a/D) 대신 더 간단한 "반쪽 빨강" 색칠(J = 1/(8a²))을 씁니다. 극한에는 이것으로 충분합니다.
- **a의 범위.** a를 실수로 다룹니다. 정수 a는 그 특수한 경우입니다.
- **합의 색 ρ.** 자유로운 합(ω > 1)의 색을 임의의 함수로 둡니다. 하한은 모든 ρ에 대해 성립합니다.

## 파일

| 파일 | 내용 |
|---|---|
| `Asym/Defs.lean` | 색 밀도 `Col`, r = μ/a + (1−1/a)q, RR, BB, Q, cost, J, 가측성·적분가능성 도구 |
| `Asym/Ident.lean` | (I1), (I5), Q의 단조성·립시츠성, J를 부분 구간으로 아래에서 누르기 |
| `Asym/Kernel.lean` | 보조정리 C용 바깥 파랑 쌍 커널, Fubini, 두 창에서의 점별 하한 |
| `Asym/LemmaC.lean` | 보조정리 C |
| `Asym/LemmaH.lean` | 보조정리 H (첫 이탈점 ω₁ = inf{2Q > ω}) |
| `Asym/LemmaR.lean` | 보조정리 R |
| `Asym/Swap.lean` | 색 교환, E_X ≤ 2J, 문턱 술어, `LemmaS`의 진술 |
| `Asym/Ladder.lean` | 보조정리 K |
| `Asym/Main.lean` | 경우 나누기 `asymptotic_lower_core`, 조건부 판 `asymptotic_lower` |
| `Asym/LemmaS1.lean` | 보조정리 S 1단계: 반쪽 정사각형 커널, Fubini, `E_ge_half` |
| `Asym/LemmaS2.lean` | 보조정리 S 2단계: 잘린 천막 적분, 이탈 보조정리 |
| `Asym/LemmaS3.lean` | 보조정리 S 조립(`lemmaS_explicit`, `lemmaS_holds`), 가정 없는 정리, 명시적 a₀와 속도 |
| `Asym/Upper.lean` | "반쪽 빨강" 상한 `J_half`, `Jmin`, `Jmin_bounds`, `Jmin_limit` |
| `Asym/Check.lean` | `#print axioms` |

## 빌드

```
lake exe cache get
lake build
lake env lean Asym/Check.lean
```

- Lean `v4.37.0-rc2`와 Mathlib `f5b7d335`를 씁니다(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
- 캐시된 Mathlib 위에서 전체 컴파일은 약 2분입니다.
- 버전을 바꾸면 deprecated 경고(`if_pos`, `push_neg` 등)가 오류로 바뀔 수 있으니 버전을 고정해서 쓰세요.
