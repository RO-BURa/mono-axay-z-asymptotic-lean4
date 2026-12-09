# ax + ay = z 점근 정리 — Lean 4 형식화 (1단계)

`mono-axay-z-family/asymptotic/PROOF_ASYMPTOTIC.md`의 점근 정리를 Lean 4 + Mathlib으로 옮기는 작업입니다.

**1단계 결과.** 보조정리 S(안정성)를 가정하면 하한 쪽 전체가 기계 검증됩니다.

## 증명된 것

```lean
theorem Asym.asymptotic_lower (hS : LemmaS) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 10) :
    ∃ a₀ : ℝ, ∀ a : ℝ, a₀ ≤ a → ∀ μ q ρ : ℝ → ℝ, Col μ → Col q → Col ρ →
      (1 - τ) / (8 * a ^ 2) ≤ J a μ q ρ
```

**뜻.** 보조정리 S가 참이면, 모든 τ > 0에 대해 a ≥ a₀(τ)인 모든 색칠에서 J ≥ (1 − τ)/(8a²)입니다.
- J는 연속 모델의 단색 해 밀도입니다(문서 §1). 단색 해 개수로는 #mono ≈ n²·J/a⁴입니다.
- g*의 값 J = a/D ≤ 1/(8a²)과 합치면 lim 8a²·J_min(a) = 1이 됩니다.
- **검증 상태.** sorry가 없습니다. 쓰는 공리는 Lean 표준 공리 셋(propext, Classical.choice, Quot.sound)뿐입니다(`Asym/Check.lean`의 `#print axioms`). 전체를 처음부터 컴파일해서 확인했습니다.

**함께 들어 있는 것.**

| Lean 이름 | 문서 | 내용 |
|---|---|---|
| `RR_sub_BB` | (I1) | 2색 상쇄 항등식 RR − BB = 2Q − ω |
| `RR_ge_two` | (I5) | ω ≥ 2b이면 RR(ω) ≥ 2∫₀ᵇ r(ξ)r(ω−ξ) |
| `J_swap` | (I6) | 두 색을 바꿔도 J는 그대로 |
| `E_le_two_J` | (I3) | 보조정리 S의 범함수 E_X(q) ≤ 2J |
| `lemmaC` | 보조정리 C | 문턱 B에서 J ≥ (B − 5e)²/(a(2a+1)) |
| `lemmaH` | 보조정리 H | 중간 문턱에서 J ≥ min(m²/2, 2e·Y_max) |
| `lemmaR` | 보조정리 R | 넓게 빨강이면 J ≥ L²/(64a²) |
| `ladder` | 보조정리 K | 사다리: 척도를 올라가며 문턱 위치를 추적 |
| `main_red`, `asymptotic_lower` | §8 | 세 경우 나누기와 상수 선택 |

## 가정으로 남은 것 (다음 단계)

1. **`LemmaS`** (`Asym/Swap.lean`에 명제로만 정의)
   - 내용: 모든 ε > 0에 η > 0이 있어서, E_X(q) ≤ ηX²이면 q|[0, X/2]가 어떤 문턱 함수와 L¹ 거리 εX 이내라는 명제입니다.
   - 문서 §3의 증명은 콤팩트성과 원 위의 Macbeath–Kneser 부등식을 씁니다.
   - Lean으로 옮길 때 쓸 도구: Mathlib에 Arzelà–Ascoli, Lebesgue 밀도정리, `ZMod.cauchy_davenport`가 있습니다. 원 위의 부등식은 소수 법 Cauchy–Davenport를 이산화해서 끌어낼 수 있습니다.
2. **이산 → 연속 환원** (문서 §1.3): a = 2판은 `mono-2x2y-z-lean4`의 `Disc*.lean`에 있습니다. 이것을 일반 a로 넓혀야 합니다.
3. **상한 J(g*) = a/D**: 지금은 sympy 기호 계산(`mono-axay-z-family/symbolic_upper.py`)입니다. Lean에는 없습니다.

## 문서와 다른 점

- **보조정리 H의 "이탈 없음" 경우.** 욕조 원리 대신 보너스를 2e로 잡았습니다. 그래서 하한이 J ≥ min(m²/2, 2e·Y_max)로 약해졌지만, e ≥ 1/a라서 본 증명에는 충분합니다.
- **상수.** 문서 §8과 같습니다.
  - ε = min(τ/400, 1/32768)
  - a₀ = max(16384, 128/τ, 1/(4η))
  - η는 `LemmaS`가 주는 값입니다.
- **a의 범위.** a를 실수로 다룹니다. 정수 a는 그 특수한 경우입니다.
- **합의 색 ρ.** 자유로운 합(ω > 1)의 색을 임의의 함수로 둡니다. 모든 ρ에 대해 성립합니다.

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
| `Asym/Main.lean` | 경우 나누기, `asymptotic_lower` |
| `Asym/Check.lean` | `#print axioms` |

## 빌드

```
lake exe cache get
lake build
lake env lean Asym/Check.lean
```

- Lean `v4.37.0-rc2`와 Mathlib `f5b7d335`를 씁니다(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
- 캐시된 Mathlib 위에서 전체 컴파일은 약 1분 30초입니다.
- 버전을 바꾸면 deprecated 경고(`if_pos` 등)가 오류로 바뀔 수 있으니 버전을 고정해서 쓰세요.
