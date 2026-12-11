[English](README.md) | **한국어**

# ax + ay = z: 모든 a ≥ 1에서 M_a(n) = n²/(a³D(a)) + O(n) — Lean 4 형식화

`mono-axay-z-family/asymptotic/PROOF_ASYMPTOTIC.md`의 점근 정리를 Lean 4 + Mathlib으로 옮긴 저장소입니다(영어판 증명은 `mono-axay-z-family/paper/`의 논문).

**결과.** 이산 문제 그대로의 점근 정리가 **가정 없이** 기계 검증됩니다. 상수도 모두 명시돼 있어요. 2026-12-11부터는 **정확한 값**도 검증됩니다(아래 정리 G4): 모든 실수 a ≥ 64에서 연속 모델의 최솟값이 J_min(a) = a/(8a³ + 4a² − 2a + 1)이고, 모든 정수 a ≥ 64에서 n²/(a³D(a)) − 4n ≤ M_a(n) ≤ n²/(a³D(a)) + 7n입니다(D(a) = 8a³ + 4a² − 2a + 1, 상한은 모든 정수 a ≥ 2). 그래서 a ≥ 64에서 추측 M_a(n) = n²/(a³D(a)) + O(n)이 양쪽 모두 검증됩니다. 이 증명의 처음 판은 a ≥ 32768이 필요했고, 그 뒤 문턱을 128로(`Bal17`–`Bal21`), 다시 64로 내렸습니다(`Bal22`–`Bal24`). 둘째 항과 셋째 항(정리 G, G3)은 그 중간 단계입니다.

## 판 2.3 (2026-12-12): 모든 a ≥ 1

이제 추측이 **모든 정수 a ≥ 1**에서 하나의 명제로 검증됩니다(파일 `Asym/Gap/AllGe1.lean`):

```lean
/-- 모든 정수 a ≥ 1에서 M_a(n) = n²/(a³·D(a)) + O(n), D(a) = 8a³ + 4a² − 2a + 1 -/
theorem Asym.Mmin_asymptotic_ge1 {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    |(Mmin A n : ℝ) - (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A)| ≤ 7 * ((n:ℝ) + 1)

/-- 최솟값을 풀어 쓴 형태: 모든 색칠은 적어도, 어떤 색칠은 많아야 -/
theorem Asym.mono_axay_z_all {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    (∀ col : ℕ → Bool,
      (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 7 * (n + 1) ≤ (monoTriples A n col : ℝ)) ∧
    (∃ col : ℕ → Bool,
      (monoTriples A n col : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n)
```

두 정리 모두 `#print axioms` 결과는 `[propext, Classical.choice, Quot.sound]`입니다. sorry가 없고, 가져오는 파일들에 `native_decide`도 없습니다.

| a | 출처 | 디렉터리 |
|---|---|---|
| 1 | `Asym.Mmin_lower_one` (완화 최소해, 부호 동역학 u' = sign v, v' = −sign u, 11c ≤ 1), `Asym.Mmin_upper_one` | `Asym/Gap/OneSys.lean`, `One.lean`, `OneUpper.lean` |
| 2 | `mono-2x2y-z-lean4`의 `L221.mono_2x2y_z` (개수 정의가 `rfl`로 같음) | `Far221/` |
| 3, 4 | `Axay34.M3_bounds`, `Axay34.M4_bounds` (인증서를 `decide +kernel`로 확인) | `Axay34/` |
| 5 … 63 | `Asym.Mmin_lower_ge5_final` | `Asym/Gap/` (`README_GAP.md` 참고) |
| ≥ 64 | `Asym.Mmin_lower_exact_64` | `Asym/Bal24.lean` |
| 상한, a ≥ 2 | `Asym.Mmin_upper_exact` | `Asym/DiscStar.lean` |

빌드: `lake build Asym.Gap.AllGe1` (a = 4 커널 인증서는 파일당 약 13–20분, 메모리 약 6 GB). 자세한 내용은 `README_ALL.md`.
이 README의 나머지는 판 1(a ≥ 64와 a → ∞)의 설명이며 그대로 둡니다.

## 증명된 것

M_a(n)은 {1, …, n}의 2-색칠 전체에 대한 최솟값이고, 세는 대상은 ax + ay = z의 단색 순서 해 (x, y, z) ∈ [1, n]³입니다.

```lean
/-- 정수 a ≥ 65536과 모든 n:  (1 − 800/a)·n²/(8a⁶) − 4n ≤ M_a(n) ≤ n²/(8a⁶) -/
theorem Asym.Mmin_bounds {A : ℕ} (hA : 65536 ≤ A) (n : ℕ) :
    (1 - 800 / (A:ℝ)) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n ≤ Mmin A n
      ∧ (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6)

/-- 비율 형태:  1 − 800/a − 32a⁶/n ≤ 8a⁶·M_a(n)/n² ≤ 1  (n ≥ 1) -/
theorem Asym.Mmin_ratio {A n : ℕ} (hA : 65536 ≤ A) (hn : 1 ≤ n) :
    1 - 800 / (A:ℝ) - 32 * (A:ℝ) ^ 6 / n ≤ 8 * (A:ℝ) ^ 6 * Mmin A n / (n:ℝ) ^ 2
      ∧ 8 * (A:ℝ) ^ 6 * Mmin A n / (n:ℝ) ^ 2 ≤ 1

/-- 극한 lim_{a→∞} lim_{n→∞} 8a⁶·M_a(n)/n² = 1 (ε 형태) -/
theorem Asym.Mmin_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      |8 * (A:ℝ) ^ 6 * Mmin A n / (n:ℝ) ^ 2 - 1| ≤ ε
```

**정확한 값 (정리 G4).** `mono-axay-z-family/asymptotic/`의 `SECOND_ORDER.md` §8입니다. 정리 G3의 증명을 세 곳 다듬습니다. 균형점 c 위의 빨강은 비배수라 밀도가 1 − 1/a 이하이고, [c, 2c]와 [2c, 1]의 빨강 배수는 빨강 합의 항 W₀가 따로 갚으며, g*의 빨강 꼬리가 만드는 바깥 빨강 쌍은 삼각형 Fubini로 정확히 셉니다. 그러면 하한 c²/((a+1)(2a−1)) + a(1 − 2c)²/(2a+1)의 최솟값이 정확히 a/D이고, 그 최솟값은 g*의 균형점에서 나옵니다. 나머지 경우는 8a²J ≥ 1입니다. g*가 a/D를 줍니다.

```lean
/-- D(a) = 8a³ + 4a² − 2a + 1 -/
def Asym.Dst (a : ℝ) : ℝ := 8 * a ^ 3 + 4 * a ^ 2 - 2 * a + 1

/-- 정리 G4: 모든 실수 a ≥ 64와 모든 색칠에서 J ≥ a/D(a) -/
theorem Asym.J_exact_64 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 64 ≤ a) :
    a / Dst a ≤ J a μ q ρ

/-- 연속 모델 최솟값의 정확한 값 -/
theorem Asym.Jmin_exact_64 {a : ℝ} (ha : 64 ≤ a) : Jmin a = a / Dst a

/-- 이산판: 정수 A ≥ 64와 모든 n -/
theorem Asym.Mmin_lower_exact_64 {A : ℕ} (hA : 64 ≤ A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 4 * n ≤ Mmin A n
```

이전 판 `J_exact`, `Jmin_exact`, `Mmin_lower_exact`(Bal15–Bal16)와 `J_exact_128`, `Jmin_exact_128`, `Mmin_lower_exact_128`(Bal20–Bal21)은 가정이 각각 32768 ≤ a, 128 ≤ a입니다. a의 크기는 색칠의 문턱과 균형점의 위치를 잡는 단계에만 쓰입니다. `Bal17`–`Bal21`이 그 단계를 a ≥ 128에서 다시 합니다(`SECOND_ORDER.md` §8.8).

```lean
/-- 보조정리 R₂(창을 자유롭게): [α/a, β/a]에서 RR ≥ θω이고 [2α, 2β]에서 RR ≥ (β − α)/a²이면
    J ≥ min(θα(β − α − s), s²)/a²   (0 < α ≤ β ≤ 2α, 2β ≤ a) -/
theorem Asym.lemmaR2 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) {α β θ s : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hβ2 : β ≤ 2 * α) (hβa : 2 * β ≤ a) (hθ : 0 ≤ θ) (hs : 0 ≤ s)
    (hR1 : ∀ ω ∈ Icc (α / a) (β / a), θ * ω ≤ RR (rd a μ q) ω)
    (hR2 : ∀ ω ∈ Icc (2 * α) (2 * β), (β - α) / a ^ 2 ≤ RR (rd a μ q) ω) :
    min (θ * α * (β - α - s)) (s ^ 2) / a ^ 2 ≤ J a μ q ρ
```

보조정리 H₂(`lemmaH2`)는 보조정리 H의 가정 4e ≤ m을 2e ≤ b로 약하게 하고, 보조정리 F₂(`far_red_small2`)는 먼 빨강 보조정리를 a ≥ 108에서 쓰며, `prop_G3_crude`는 조건 1/2 − c ≤ c/12가 없는 명제 G″입니다. 이것으로 `G_core6`은 b ≥ 12, b < 7/a, 7/a ≤ b ≤ 1/2 − 10/a, 주 경우로 나눕니다. 정리 G, G3도 a ≥ 128에서 따라 나옵니다(`J_second_order_128`, `J_third_order_128`, `Mmin_lower_second_128`, `Mmin_lower_third_128`).

`Bal22`–`Bal24`는 문턱을 64로 내립니다(`SECOND_ORDER.md` §8.9). 명제 G″와 (H)의 핵심 보조정리의 가정을 약하게 했습니다. `bal_core3`는 0 < c만, `H_bound`는 c ≥ 1/3만 씁니다(둘 다 전에는 c ≥ 2/5였고, 옛 명제는 그대로 따라 나옵니다). 보조정리 H₃는 보조정리 S의 두 오차를 따로 둡니다.

```lean
/-- 보조정리 H₃: [0, b]에서 r의 파랑 ≤ e₁, [b, 1]에서 r의 빨강 ≤ e₂, 보너스 η ≤ b − e₁;
    m = min(b, 1/2 − b − e₂), Y_max = 1 − (2b + 2e₂ + 2η) − b/a -/
theorem Asym.lemmaH3 (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 1 ≤ a) {b e₁ e₂ η : ℝ}
    (hb0 : 0 < b) (hη : 0 < η) (he₂ : 0 ≤ e₂)
    (hbl : b - Q (rd a μ q) b ≤ e₁) (hrd : Q (rd a μ q) 1 - Q (rd a μ q) b ≤ e₂)
    (hηb : η ≤ b - e₁) (hm1 : 0 < 1 / 2 - b - e₂)
    (hY : 0 < 1 - (2 * b + 2 * e₂ + 2 * η) - b / a) :
    min ((min b (1 / 2 - b - e₂)) ^ 2 - 2 * (min b (1 / 2 - b - e₂)) * e₁)
      (2 * η * (1 - (2 * b + 2 * e₂ + 2 * η) - b / a)) ≤ J a μ q ρ
```

균형점 c(Q(2c) = c)에서는 c 아래의 파랑 질량이 [c, 2c]의 빨강 질량과 같아서, c가 b의 어느 쪽에 있든 β(c) ≤ (c + 2)/a입니다. 보조정리 F₃(`far_red_small3`, `hext_of_far3`)는 이것으로 c ∈ [9/25, 1/2]에서 먼 빨강을 9 이하로 묶습니다. `RR_ge_half`는 블록의 둘째 절반에 있는 쌍을 세고, `prop_G3_crude2`와 `crude_arith2`는 거친 꼴에서 흡수 항 (c/3)B(c/2) + c·g를 남깁니다. `G_core7`은 b ≥ 13/2, b < 9/(2a), 9/(2a) ≤ b ≤ 1/2 − 6/a, 주 경우로 나누고, `Bal24`가 `Jmin_exact_64`, `Mmin_lower_exact_64`와 a ≥ 64의 정리 G, G3(`J_second_order_64`, `J_third_order_64`, `Mmin_lower_second_64`, `Mmin_lower_third_64`)을 줍니다.

연속 상한은 `J_star_opt`입니다. 배수는 [0, 4a³/D) ∪ [a(1 − 1/D), a]에서(`muT`), 배수가 아닌 수는 [0, (4a³ + 2a²)/D)에서 빨강, 큰 합은 빨강으로 칠하면 J ≤ a/D입니다(a ≥ 2).

**이산 상한** (`DiscRev`, `DiscStar`; `SECOND_ORDER.md` §8.6). m = Dt이면 g*의 문턱이 정확히 블록 끝에 놓입니다. 그래서 색칠 `colStar`(배수 A k는 k ≤ 4A²t 또는 k > (D − 1)t일 때, 블록 k의 나머지 수는 k ≤ (4A² + 2A)t일 때 빨강)의 계단 색칠은 블록 끝을 빼면 g*입니다. J는 가산 집합을 보지 못하고(`J_congr_ctbl`), 보조정리 0의 반대 방향(`disc_reduction_rev`: #단색 해 ≤ m²J + 4A²m)이 n = A²Dt의 개수를 줍니다. 다른 n은 위로 올리고, n ≤ 4A²D이면 앞 절반 색칠을 씁니다.

```lean
/-- 보조정리 0의 반대 방향 (n = A²m, col의 계단 색칠) -/
theorem Asym.disc_reduction_rev (hA : 1 ≤ A) (hm : 1 ≤ m) (col : ℕ → Bool) :
    (monoTriples A (A * A * m) col : ℝ)
      ≤ (m:ℝ) ^ 2 * J A (muS A m col) (qS A m col) (rhoS A m col) + 4 * ((A:ℝ) ^ 2 * m)

/-- 이산 상한, 모든 정수 A ≥ 2 -/
theorem Asym.Mmin_upper_exact {A : ℕ} (hA : 2 ≤ A) (n : ℕ) :
    (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n

/-- 모든 정수 A ≥ 64에서의 추측 -/
theorem Asym.Mmin_exact_64 {A : ℕ} (hA : 64 ≤ A) (n : ℕ) :
    (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) - 4 * n ≤ Mmin A n
      ∧ (Mmin A n : ℝ) ≤ (n:ℝ) ^ 2 / ((A:ℝ) ^ 3 * Dst A) + 7 * n
```

**셋째 항 (정리 G3).** `mono-axay-z-family/asymptotic/`의 `SECOND_ORDER.md` §7입니다. 균형점에서는 c 위의 빨강 질량이 c 아래의 파랑 질량과 같습니다. 그래서 둘째 항에 필요한 c 아래의 파랑 배수가 c 위로 빨강을 밀어내고, 그 일차 비용이 셋째 항입니다. 맞는 상한은 두 문턱을 가진 색칠(배수는 [0, A), 배수가 아닌 수는 [0, B)에서 빨강, 큰 합은 빨강)에서 옵니다.

```lean
/-- 정리 G3: 모든 실수 a ≥ 32768과 모든 색칠에서 8a²J ≥ 1 − 1/(2a) + 1/(2a²) − 2/a³ -/
theorem Asym.J_third_order (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 32768 ≤ a) :
    1 - 1 / (2 * a) + 1 / (2 * a ^ 2) - 2 / a ^ 3 ≤ 8 * a ^ 2 * J a μ q ρ

/-- 양쪽 경계:  1 − 1/(2a) + 1/(2a²) − 2/a³ ≤ 8a²·J_min ≤ 4a²/(4a² + 2a − 1) -/
theorem Asym.Jmin_third_bounds {a : ℝ} (ha : 32768 ≤ a) :
    1 - 1 / (2 * a) + 1 / (2 * a ^ 2) - 2 / a ^ 3 ≤ 8 * a ^ 2 * Jmin a
      ∧ 8 * a ^ 2 * Jmin a ≤ 4 * a ^ 2 / (4 * a ^ 2 + 2 * a - 1)

/-- 셋째 항:  a²·(8a²·J_min(a) − 1 + 1/(2a)) → 1/2 -/
theorem Asym.Jmin_third_order :
    Filter.Tendsto (fun a => a ^ 2 * (8 * a ^ 2 * Jmin a - (1 - 1 / (2 * a)))) Filter.atTop
      (nhds (1 / 2))

/-- 이산 형태: 정수 A ≥ 32768과 모든 n -/
theorem Asym.Mmin_lower_third {A : ℕ} (hA : 32768 ≤ A) (n : ℕ) :
    (1 - 1 / (2 * (A:ℝ)) + 1 / (2 * (A:ℝ) ^ 2) - 2 / (A:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n
      ≤ Mmin A n
```

상한은 `J_two_opt`입니다. D′ = 4a² + 2a − 1, A = 2a²/D′, B = (2a² + a)/D′로 두면 색칠 `lowInd A`, `lowInd B`, `fun _ => 1`이 8a²J ≤ 4a²/D′을 줍니다. 추측의 g*는 그다음 차수에서야 더 좋습니다.

**모든 색칠의 둘째 항 (정리 G).** `mono-axay-z-family/asymptotic/`의 `SECOND_ORDER.md` §6입니다. 증명은 문턱을 *균형점* c(Q(2c) = c)에서 잽니다. 그 점에서는 보조정리 S의 반쪽 정사각형 계산이 모든 결함에 정확히 일차 비용을 매기므로, 사다리도, 문턱 색칠로의 환원도 필요 없습니다.

```lean
/-- 정리 G: 모든 실수 a ≥ 32768과 모든 색칠에서 8a²J ≥ 1 − 1/(2a) − 1/a³ -/
theorem Asym.J_second_order (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 32768 ≤ a) :
    1 - 1 / (2 * a) - 1 / a ^ 3 ≤ 8 * a ^ 2 * J a μ q ρ

/-- 최솟값의 양쪽 경계:  1 − 1/(2a) − 1/a³ ≤ 8a²·J_min ≤ 1 − 1/(2a+5) -/
theorem Asym.Jmin_second_bounds {a : ℝ} (ha : 32768 ≤ a) :
    1 - 1 / (2 * a) - 1 / a ^ 3 ≤ 8 * a ^ 2 * Jmin a
      ∧ 8 * a ^ 2 * Jmin a ≤ 1 - 1 / (2 * a + 5)

/-- 둘째 항:  a·(1 − 8a²·J_min(a)) → 1/2 -/
theorem Asym.Jmin_second_order :
    Filter.Tendsto (fun a => a * (1 - 8 * a ^ 2 * Jmin a)) Filter.atTop (nhds (1 / 2))

/-- 이산 형태: 정수 A ≥ 32768과 모든 n -/
theorem Asym.Mmin_lower_second {A : ℕ} (hA : 32768 ≤ A) (n : ℕ) :
    (1 - 1 / (2 * (A:ℝ)) - 1 / (A:ℝ) ^ 3) * (n:ℝ) ^ 2 / (8 * (A:ℝ) ^ 6) - 4 * n ≤ Mmin A n
```

위의 `Mmin_bounds`(상한 n²/(8a⁶))와 합치면 이산 문제의 둘째 항 하한이 됩니다. a ≥ 32768에서는 `Mmin_bounds`의 하한 1 − 800/a를 대신합니다. a ≥ 64판(`J_second_order_64`, `Mmin_lower_second_64`, 셋째 항은 `J_third_order_64`, `Mmin_lower_third_64`)은 정리 G4에서 따라 나옵니다.

**문턱 부류의 둘째 항 (이전 결과).** 배수가 아닌 수가 한 문턱으로 칠해진 색칠에서는 추측식의 둘째 항 −1/(2a)까지 검증됩니다(`mono-axay-z-family/asymptotic/SECOND_ORDER.md`의 명제 T, 논문 명제 9.2. 맞는 상한은 논문 명제 9.1).

```lean
/-- 문턱 술어: 배수가 아닌 수가 [0, B)에서 빨강, [B, a]에서 파랑 -/
def Asym.Thr (q : ℝ → ℝ) (a B : ℝ) : Prop :=
  (∀ x, 0 ≤ x → x < B → q x = 1) ∧ (∀ x, B ≤ x → x ≤ a → q x = 0)

/-- a ≥ 8192이고 q가 문턱이면, 배수의 색 μ와 큰 합의 색 ρ가 무엇이든 8a²J ≥ 1 − 1/(2a) − 1.001/a² -/
theorem Asym.threshold_second_order (hμ : Col μ) (hq : Col q) (hρ : Col ρ) (ha : 8192 ≤ a)
    (ht : Thr q a B) :
    1 - 1 / (2 * a) - 1001 / (1000 * a ^ 2) ≤ 8 * a ^ 2 * J a μ q ρ
```

색을 뒤집은 문턱(파랑 먼저)은 `threshold_second_order_blue`입니다.

**맞는 상한과 둘째 항의 극한.** "반쪽 빨강"에서 배수의 첫 경계만 1/(4a+10)만큼 앞당긴 색칠(이것도 문턱 부류)은 8a²J ≤ 1 − 1/(2a+5)을 줍니다(`J_shift_opt`). 그래서 문턱 부류의 최솟값 `JminThr a`에 대해 다음이 검증됩니다.

```lean
/-- a ≥ 8192:  1 − 1/(2a) − 1.001/a² ≤ 8a²·J_min,문턱 ≤ 1 − 1/(2a+5) -/
theorem Asym.JminThr_bounds {a : ℝ} (ha : 8192 ≤ a) :
    1 - 1 / (2 * a) - 1001 / (1000 * a ^ 2) ≤ 8 * a ^ 2 * JminThr a
      ∧ 8 * a ^ 2 * JminThr a ≤ 1 - 1 / (2 * a + 5)

/-- 둘째 항:  a·(1 − 8a²·J_min,문턱(a)) → 1/2 -/
theorem Asym.JminThr_second_order :
    Filter.Tendsto (fun a => a * (1 - 8 * a ^ 2 * JminThr a)) Filter.atTop (nhds (1 / 2))

/-- 모든 색칠의 최솟값에 대한 상한도 좋아집니다:  8a²·J_min(a) ≤ 1 − 1/(2a+5)  (a ≥ 4) -/
theorem Asym.Jmin_upper_second {a : ℝ} (ha : 4 ≤ a) : 8 * a ^ 2 * Jmin a ≤ 1 - 1 / (2 * a + 5)
```

추측의 g*는 상한을 8a³/D(a) = 1 − 1/(2a) + 1/(2a²) − …로 조금 더 내리지만, 그 값은 이 저장소에서 형식화하지 않았습니다. 둘째 항에는 위의 간단한 색칠로 충분합니다.

**정의는 다음 두 개뿐입니다.** 정리가 문제를 바르게 말하는지는 이 두 정의만 읽으면 확인할 수 있어요(`Asym/DiscCount.lean`, `Asym/DiscMain.lean`).

```lean
def monoTriples (a n : ℕ) (col : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t => a * t.1 + a * t.2.1 = t.2.2 ∧ col t.1 = col t.2.1 ∧ col t.2.1 = col t.2.2)).card

def Mmin (A n : ℕ) : ℕ := sInf {k | ∃ col : ℕ → Bool, monoTriples A n col = k}
```

**검증 상태.** sorry가 없습니다. 쓰는 공리는 Lean 표준 공리 셋(propext, Classical.choice, Quot.sound)뿐입니다(`Asym/Check.lean`의 `#print axioms`). 전체를 처음부터 컴파일해서 확인했습니다.

## 증명의 구성

| Lean 이름 | 문서 | 내용 |
|---|---|---|
| `mono_decomp` | §1.3 (0a) | 3차항 상쇄: #mono = Σ g(x)G(N − x) + Σ f(as)(2F(s−1) − (s−1)) |
| `disc_reduction` | §1.3 (0b)–(0c) | 보조정리 0: n = a²m이면 m²·J(계단 색칠) ≤ #mono + 3n |
| `disc_lower`, `disc_upper` | §1.3 (0d), §1.2 | 이산 하한과 "앞 절반 빨강" 색칠의 상한 |
| `Jmin_limit`, `Jmin_bounds` | §8 | 연속 모델: 8a²·J_min(a) → 1, a ≥ 65536에서 1 − 800/a ≤ 8a²·J_min ≤ 1 |
| `asymptotic_rate` | §8 | a ≥ 65536이면 모든 색칠에서 J ≥ (1 − 800/a)/(8a²) |
| `asymptotic_lower_explicit` | §8 | a₀(τ) = max(16384, 128/τ, 2/ε), ε = min(τ/400, 1/32768) |
| `lemmaS_explicit` | 보조정리 S (§3) | E_X(q) ≤ (ε²/16)X²이면 [0, X/2] 위의 q는 어떤 문턱 함수와 L¹ 거리 εX 이내 |
| `E_ge_half` | §3 (S1) | 반쪽 정사각형 제한 |
| `one_sided`, `one_sided_up` | §3 (S2) | 이탈 보조정리 |
| `J_half` | §1.2 | "반쪽 빨강" 색칠에서 J ≤ 1/(8a²) |
| `lemmaC`, `lemmaH`, `lemmaR`, `ladder` | 보조정리 C, H, R, K | 문턱 충전, 중간 문턱 배제, 넓은 빨강 배제, 사다리 |
| `RR_sub_BB`, `RR_ge_two`, `J_swap`, `E_le_two_J` | (I1), (I5), (I6), (I3) | 기본 항등식과 비교 |
| `threshold_second_order`, `threshold_second_order_explicit` | SECOND_ORDER.md 명제 T | 문턱 부류의 둘째 항: 8a²J ≥ 1 − 1/(2a) − 1.001/a² (a ≥ 8192) |
| `Thr.core`, `Thr.windows123` | 명제 T (R1), (R1′), (R2) | 작은 합과 중간 합의 세 창 |
| `Thr.half_red_deficit` | 명제 T (H) | B = ½ − δ일 때 결합된 합 [2B, 1]과 자유로운 합 [2aB, a]에서 2δ²(1 − 1/a)²(1 − 1/(2a))² |
| `lam_trick` | 명제 T (T1) | 배수의 점별 최소(λ 기법) |
| `Thr.far`, `Thr.many_blue` | 명제 T (T0), (T1) | 먼 문턱과 파랑 배수가 너무 많은 경우 |
| `J_shift`, `J_shift_opt` | SECOND_ORDER.md §1 | 배수의 첫 경계를 δ만큼 앞당긴 색칠: 8a²J ≤ (1 − 2δ)² + (8a + 16)δ², δ = 1/(4a+10)에서 1 − 1/(2a+5) |
| `JminThr_bounds`, `JminThr_second_order` | SECOND_ORDER.md §2 따름 | 문턱 부류의 양쪽 경계와 둘째 항의 극한 1/2 |
| `Jmin_upper_second` | | 전체 최솟값의 상한 8a²J_min ≤ 1 − 1/(2a+5) |
| `J_ge_split` | SECOND_ORDER.md §6.1 (B1) | 정확한 분해 cost = min(RR, BB) + c·P₊ + (1 − c)·P₋, 그래서 J ≥ E_a + W₀ + W₁ |
| `E_ge_half_ext` | §6.1 (B2) | 보조정리 S의 반쪽 정사각형 하한에서 [Y, 2Y]의 바깥 쌍을 남겨 둔 것 |
| `bal_identity`, `int_P_bal` | §6.1 (B3) | 균형 항등식: Q(2c) = c이면 반쪽 정사각형 = Lin_c + 2cG + G² − (P₋, P₊ 항) |
| `far_red_bound` | §6.2 (d) | 2c 너머의 빨강 비배수: 오차항이 4g²/(1 − 2/a) 이하 |
| `W0_bound`, `E2_bound`, `E3_bound`, `phi0_excess` | §6.2 (b), (c), (f) | 아주 작은 합, 0과 2c 근처의 P₋ 오차, Φ₀의 초과량 |
| `H_bound` | §6.2 (e) | c = ½ − δ일 때 반쪽 빨강 결손: (1 − 2/a)(2δ − δ/a)²/2에서 결함 항을 뺀 것 |
| `bal_core`, `prop_G_ge`, `prop_G_lt` | §6.2 | 명제 G′: J ≥ c²/(a(2a+1)) (c < ½이면 결손 추가) |
| `far_red_small`, `hext_of_far` | §6.3, 보조정리 F | (a/2, a]의 빨강 질량이 작음, 그래서 바깥 쌍 조건 |
| `G_core`, `J_second_order` | §6.3 | 정리 G: 크기 a에서 보조정리 S 한 번, 먼 문턱은 보조정리 R과 H, 균형점은 중간값 정리 |
| `final_arith` | §6.3 5단계 | δ에 대한 (2a/(2a+1))(1 − 2δ)² + 16a²h′δ²의 최솟값 ≥ 1 − 1/(2a) − 1/a³ |
| `Jmin_second_bounds`, `Jmin_second_order`, `disc_lower_second`, `Mmin_lower_second` | 정리 G 따름 | J_min의 양쪽 경계, 극한 1/2, 이산 둘째 항 하한 |
| `bathtub_sq`, `red_above` | SECOND_ORDER.md §7.2 (R) | 균형점 위의 빨강: 그 일차 비용이 E₃와 β²를 낸다(β는 c 아래의 파랑 질량) |
| `int_min_phi3`, `phi3_excess` | §7.2 (P) | 강제된 빨강까지 넣은 배수의 맞바꿈: Φ₀ + (N(c)/a)² ≥ c²(a+1)/(a²(2a+3)) + 초과량 |
| `bal_core3`, `prop_G3_ge`, `prop_G3_lt` | §7.3 | 명제 G″: J ≥ c²(a+1)/(a²(2a+3)) (c < ½이면 반쪽 빨강 결손 추가) |
| `final_arith3`, `half_arith3`, `G_core3`, `J_third_order` | §7.4 | 정리 G3 |
| `J_two`, `J_two_opt`, `Jmin_upper_third` | §7.5 | 두-문턱 색칠: 8a²J ≤ 4a²/(4a² + 2a − 1) |
| `Jmin_third_bounds`, `Jmin_third_order`, `disc_lower_third`, `Mmin_lower_third` | 정리 G3 따름 | 양쪽 경계, 셋째 항의 극한 1/2, 이산 하한 |
| `W0_seg` | SECOND_ORDER.md §8.2 (W) | 구간 [s, t]의 W₀가 [as, at]의 빨강 배수 단위당 (s − 2β(t))를 갚음 |
| `red_above5` | §8.2 (R′) | 밀도 ≤ 1 − 1/a인 균형점 위의 빨강: E₃와 kβ²를 냄, k = a/(a − 1) |
| `int_min_phi5`, `phi5_excess` | §8.2 (P′) | Φ₀ + N(c)²/(a(a − 1)) ≥ c²/((a+1)(2a−1)) + 초과량 |
| `Kt`, `Kt_swap`, `ext_tri` | §8.2 (H′) | 삼각형 Fubini: Ext ≥ (2/a)∫_L^a μ(p)Q(a − p) dp |
| `int_min_H`, `H5_bound` | §8.2 (H′) | 정확한 기울기 1과 2a의 반쪽 빨강 결손: a(1 − 2c)²/(2a+1) − 결함 항 |
| `bal_core5`, `prop_G5_ge`, `prop_G5_lt` | §8.3 | 명제 G‴(경우 A): J ≥ c²/((a+1)(2a−1)) (c < ½이면 + a(1 − 2c)²/(2a+1)) |
| `bal_coreB`, `prop_GB_ge`, `prop_GB_lt` | §8.4 | 경우 B(β > c/(5a)): 둘째 항의 맞바꿈과 β² 전체 |
| `final_arith5`, `caseA_ge_arith`, `caseB_ge_arith`, `caseB_lt_arith`, `caseC_arith`, `Dst_le` | §8.3–8.4 | 정확한 최솟값 a/D, 경우 B와 C에서 8a²J ≥ 1 |
| `G_core5`, `J_exact`, `disc_lower_exact`, `Mmin_lower_exact` | §8.5 | 정리 G4와 그 이산판(a ≥ 32768) |
| `muT`, `RRT_tail`, `J_star`, `J_star_opt`, `Jmin_upper_exact`, `Jmin_exact`, `Jmin_exact'` | §8.6 | g*가 a/D를 줌, J_min = a/D |
| `lemmaR2` | §8.8 | 보조정리 R₂: 창 (α, β)의 크기가 자유로운 보조정리 R. J ≥ min(θα(β − α − s), s²)/a² |
| `lemmaH2` | §8.8 | 보조정리 H₂: 4e ≤ m 대신 2e ≤ b인 보조정리 H. J ≥ min(m² − 2me, 2e·Y_max) |
| `far_red_small2` | §8.8 | 보조정리 F₂: a ≥ 108의 먼 빨강 보조정리(창 [a/2 + 1, a − 4]) |
| `prop_G3_crude`, `crude_arith` | §8.8 | 반쪽 빨강 결손이 클 때(δ > c/12)의 명제 G″. 손실은 (4/a)(2δ − δ/a) 이하 |
| `caseB_lt_arith2`, `caseC_arith2` | §8.8 | a ≥ 128의 경우 B, C 산수 |
| `G_core6`, `J_exact_128`, `disc_lower_exact_128`, `Mmin_lower_exact_128`, `Jmin_exact_128` | §8.8 | a ≥ 128의 정리 G4 |
| `third_le_exact`, `J_third_order_128`, `J_second_order_128`, `Mmin_lower_third_128`, `Mmin_lower_second_128` | §8.8 | 정리 G4에서 따라 나오는 a ≥ 128의 정리 G, G3 |
| `lemmaH3` | §8.9 | 보조정리 H₃: 오차를 e₁(b 아래 파랑), e₂(b 위 빨강), 보너스 η로 나눈 보조정리 H. J ≥ min(m² − 2me₁, 2η·Y_max) |
| `far_red_small3`, `hext_of_far3` | §8.9 | 보조정리 F₃: β(c) ≤ (c + 2)/a, c ∈ [9/25, 1/2]이면 먼 빨강 ≤ 9, [2ac, a]에서 BBᵉ ≥ RRᵉ (a ≥ 64) |
| `RR_ge_half` | §8.9 | 블록 둘째 절반의 쌍: Y ≤ ω ≤ 2Y이면 RR(ω) ≥ 2(Q(Y) − Q(ω − Y)) − (2Y − ω) |
| `prop_G3_crude2`, `crude_arith2` | §8.9 | c ≥ 1/3이고 반쪽 빨강 결손이 클 때의 명제 G″, (c/3)B(c/2) + c·g를 남김. 손실은 (2/a)(2w − c/3)₊ 이하 |
| `caseB_lt_arith3`, `caseC_arith3` | §8.9 | a ≥ 64의 경우 B, C 산수 |
| `G_core7`, `J_exact_64` | §8.9 | a ≥ 64의 정리 G4 |
| `Jmin_exact_64`, `Jmin_exact_64'`, `disc_lower_exact_64`, `Mmin_lower_exact_64`, `J_third_order_64`, `J_second_order_64`, `Mmin_lower_third_64`, `Mmin_lower_second_64` | §8.9 | a ≥ 64에서 J_min = a/D, 이산판, 정리 G, G3 |
| `J_congr_ctbl` | §8.6 | μ, q를 가산 집합에서, ρ를 ω ≤ 1에서만 바꾸면 J는 그대로 |
| `term1_rev`, `term2_rev`, `disc_reduction_rev` | §1.3, §8.6 | 보조정리 0의 반대 방향: #단색 해 ≤ m²J + 4A²m |
| `colThr`, `muS_colThr`, `qS_colThr`, `rhoS_colThr`, `J_colThr` | §8.6 | 문턱이 블록 끝에 있는 색칠: 계단 색칠이 문턱 삼중쌍 |
| `colStar`, `J_colStar`, `mono_colStar` | §8.6 | 이산 g*(m = Dt): J ≤ a/D, n = A²Dt에서 #단색 해 ≤ n²/(A³D) + 4n |
| `Mmin_upper_exact`, `Mmin_exact_64` | §8.6 | A ≥ 2에서 M_A(n) ≤ n²/(A³D) + 7n, A ≥ 64에서 양쪽 경계 |

## 문서와 다른 점

- **보조정리 H의 "이탈 없음" 경우.** 욕조 원리 대신 보너스를 2e로 잡았습니다. 하한이 J ≥ min(m²/2, 2e·Y_max)로 약해졌지만, e ≥ 1/a라서 본 증명에는 충분합니다.
- **상한.** 선두항 정리에는 더 간단한 "반쪽 빨강" 색칠(J = 1/(8a²))을 씁니다. 극한에는 이것으로 충분합니다. 문서의 g*(J = a/D)는 `J_star_opt`(Bal16)이고, J_min = a/D에 씁니다.
- **연속 모델의 a.** 연속 쪽 정리는 a를 실수로 다룹니다. 이산 정리는 정수 a에 그것을 씁니다.
- **명제 T의 주 경우.** 문서의 "초과량 두 개(욕조 원리)" 대신, 배수 밀도에 대해 점별로 성립하는 부등식 하나(λ 기법, λ = c(m − m*))를 적분합니다. 결론의 상수(1.001)는 같습니다. 먼 경우는 Lean 판 보조정리 H와 R로 처리합니다.

## 파일

| 파일 | 내용 |
|---|---|
| `Asym/Defs.lean` | 색 밀도 `Col`, r = μ/a + (1−1/a)q, RR, BB, Q, cost, J, 가측성·적분가능성 도구 |
| `Asym/Ident.lean` | (I1), (I5), Q의 단조성·립시츠성, J를 부분 구간으로 아래에서 누르기 |
| `Asym/Kernel.lean` | 보조정리 C용 바깥 파랑 쌍 커널, Fubini, 두 창에서의 점별 하한 |
| `Asym/LemmaC.lean`, `LemmaH.lean`, `LemmaR.lean` | 보조정리 C, H, R |
| `Asym/Swap.lean` | 색 교환, E_X ≤ 2J, 문턱 술어, `LemmaS`의 진술 |
| `Asym/Ladder.lean` | 보조정리 K |
| `Asym/Main.lean` | 경우 나누기 `asymptotic_lower_core` |
| `Asym/LemmaS1.lean`–`LemmaS3.lean` | 보조정리 S(반쪽 정사각형, 이탈 보조정리, 조립), 명시적 a₀와 속도 |
| `Asym/Upper.lean` | "반쪽 빨강" 상한, `Jmin`, 연속 극한 |
| `Asym/DiscCount.lean` | 이산 개수 `monoTriples`, 3차항 상쇄 분해 `mono_decomp` |
| `Asym/DiscStep.lean` | 색칠에서 만든 계단 밀도 μ, q, ρ, 블록 끝의 Q, 삼각형 Fubini |
| `Asym/DiscBound.lean` | 보조정리 0 `disc_reduction` |
| `Asym/DiscMain.lean` | 이산 정리 `disc_lower`, `disc_upper`, `Mmin_bounds`, `Mmin_ratio`, `Mmin_limit` |
| `Asym/Thr1.lean` | 문턱 술어 `Thr`, 다섯 창에서의 점별 하한 |
| `Asym/Thr2.lean` | 창 분해 `J_ge_windows`, 작은 합과 중간 합의 적분 (`W3_bound`) |
| `Asym/Thr3.lean` | 반-빨강 결손 `Thr.half_red_deficit` (Fubini 포함) |
| `Asym/Thr4.lean` | 문턱에서의 값, 욕조 하한, λ 기법 `lam_trick` |
| `Asym/Thr5.lean` | 조립: `Thr.core`, `Thr.many_blue`, `Thr.far`, 수치 마무리, `threshold_second_order` |
| `Asym/Thr6.lean` | 맞는 상한 `J_shift_opt`, 문턱 부류의 최솟값 `JminThr`, `JminThr_bounds`, `JminThr_second_order`, `Jmin_upper_second` |
| `Asym/Bal1.lean` | 정리 G (1): 정확한 분해 `J_ge_split`, 바깥 쌍을 남긴 반쪽 정사각형 `E_ge_half_ext` |
| `Asym/Bal2.lean` | 정리 G (2): Fubini로 `∫₀^X Q`, 균형 항등식 `bal_identity`, 삼각형 하한, `far_red_bound` |
| `Asym/Bal3.lean` | 정리 G (3): 아주 작은 합 `W0_bound`, `E2_bound`, `E3_bound`, 초과량 `phi0_excess` |
| `Asym/Bal4.lean` | 정리 G (4): 바깥 쌍 개수 `RRe_eq`, 반쪽 빨강 결손 `H_bound`(c ≥ 1/3) |
| `Asym/Bal5.lean` | 정리 G (5): 조립 `bal_core`, 명제 G′ (`prop_G_ge`, `prop_G_lt`) |
| `Asym/Bal6.lean` | 정리 G (6): 보조정리 F `far_red_small`, `hext_of_far`, 최소화 `final_arith` |
| `Asym/Bal7.lean` | 정리 G (7): `G_core`, `J_second_order`, `Jmin_second_bounds`, `Jmin_second_order`, `disc_lower_second`, `Mmin_lower_second` |
| `Asym/Bal8.lean` | 정리 G3 (1): 욕조 `bathtub_sq`, 균형점 위의 빨강 `red_above`, `phi3_excess` |
| `Asym/Bal9.lean` | 정리 G3 (2): 명제 G″ (c > 0의 `bal_core3`, `prop_G3_ge`, `prop_G3_lt`), `final_arith3` |
| `Asym/Bal10.lean` | 정리 G3 (3): `G_core3`, `J_third_order`, `disc_lower_third`, `Mmin_lower_third` |
| `Asym/Bal11.lean` | 정리 G3 (4): 두-문턱 색칠 `J_two`, `J_two_opt`, `Jmin_upper_third`, `Jmin_third_bounds`, `Jmin_third_order` |
| `Asym/Bal12.lean` | 정리 G4 (1): `W0_seg`, `red_above5`, `phi5_excess`, 삼각형 핵 `Kt`와 `ext_tri`, `int_min_H`, `H5_bound` |
| `Asym/Bal13.lean` | 정리 G4 (2): `Dst`, 명제 G‴의 핵심 `bal_core5` |
| `Asym/Bal14.lean` | 정리 G4 (3): `prop_G5_ge`, `prop_G5_lt`, 경우 B(`bal_coreB`, `prop_GB_ge`, `prop_GB_lt`), 산수(`final_arith5`, 경우 B와 C) |
| `Asym/Bal15.lean` | 정리 G4 (4): `G_core5`, `J_exact`, `disc_lower_exact`, `Mmin_lower_exact` |
| `Asym/Bal16.lean` | 정리 G4 (5): g*(`muT`, `RRT_tail`, `J_star`, `J_star_opt`), `Jmin_upper_exact`, `Jmin_exact` |
| `Asym/Bal17.lean` | a ≥ 128의 정리 G4 (1): 보조정리 R₂ `lemmaR2` |
| `Asym/Bal18.lean` | a ≥ 128의 정리 G4 (2): 보조정리 H₂ `lemmaH2` |
| `Asym/Bal19.lean` | a ≥ 128의 정리 G4 (3): `far_red_small2`, `caseB_lt_arith2`, `caseC_arith2`, `prop_G3_crude`, `crude_arith` |
| `Asym/Bal20.lean` | a ≥ 128의 정리 G4 (4): `G_core6`, `J_exact_128` |
| `Asym/Bal21.lean` | a ≥ 128의 정리 G4 (5): `Jmin_exact_128`, `disc_lower_exact_128`, `Mmin_lower_exact_128`, a ≥ 128의 정리 G, G3 |
| `Asym/Bal22.lean` | a ≥ 64의 정리 G4 (1): 보조정리 H₃ `lemmaH3`, 보조정리 F₃(`far_red_small3`, `hext_of_far3`), `RR_ge_half`, `prop_G3_crude2`, `crude_arith2`, `caseB_lt_arith3`, `caseC_arith3` |
| `Asym/Bal23.lean` | a ≥ 64의 정리 G4 (2): `G_core7`, `J_exact_64` |
| `Asym/Bal24.lean` | a ≥ 64의 정리 G4 (3): `Jmin_exact_64`, `disc_lower_exact_64`, `Mmin_lower_exact_64`, a ≥ 64의 정리 G, G3 |
| `Asym/DiscRev.lean` | 이산 상한 (1): `J_congr_ctbl`, `term1_rev`, `term2_rev`, `disc_reduction_rev` |
| `Asym/DiscStar.lean` | 이산 상한 (2): `colThr`, 이산 g* `colStar`, `Mmin_upper_exact`, `Mmin_exact_64` |
| `Asym/Check.lean` | `#print axioms` |

## 빌드

```
lake exe cache get
lake build
lake env lean Asym/Check.lean
```

- Lean `v4.37.0-rc2`와 Mathlib `f5b7d335`를 씁니다(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
- 캐시된 Mathlib 위에서 전체 컴파일은 약 10분입니다(50개 파일, 약 15000줄).
- 버전을 바꾸면 deprecated 경고(`if_pos`, `push_neg` 등)가 오류로 바뀔 수 있으니 버전을 고정해서 쓰세요.

**AI 사용.** 이 형식화는 AI 어시스턴트의 도움을 크게 받아 만들었습니다.
