/-
TeoremaInverso.lean — 06/12/2026

O teorema inverso de Chase–Hunter–Tao escrito no objeto dos pares de vizinhos crivados:
as definições abaixo e os fatos elementares sobre o array das diferenças nesse objeto.

Objeto:
* `P n`       : o n-ésimo crivado a partir do 3 (`P 0 = 3`, `P 1 = 5`, …).
* `k n`       : a meia distância do par de vizinhos `(P n, P (n + 1))`.
* `excesso n` : `k n − 1`; vale 0 exatamente no par de mínimo.
* `E e i n`   : o triângulo das diferenças de uma linha `e` (a linha 0 é `e`; cada casa é a diferença
                absoluta das duas casas de cima).

Teoremas do arquivo:
* `passo`, `k_pos`, `operacao_no_centro` : `P (n + 1) = P n + 2 · k n`; `1 ≤ k n`;
                       `(P n + k n)² − P n · P (n + 1) = (k n)²`.
* `E_zero_ou_d`      : linha de cima com valores em {0, d} ⇒ o triângulo todo em {0, d}.
* `E_de_constante`   : linha de cima constante ⇒ tudo abaixo dela é 0.
* `E_ou_exclusivo`   : linha de cima `d · b` com `b` em {0, 1} ⇒ a casa `(i, n)` vale
                       `d · ((Σ_j C(i, j) · b (n + j)) mod 2)` (Pascal módulo 2).
* `teoremaA1`        : bloco {0, d} sem zero é constante.
* `teoremaA2`        : topo {0, d} com pelo menos 2 casas e fundo `d ≠ 0` ⇒ há um 0 no topo.
* `progressao_de_crivados` : r + 1 primos maiores que q em progressão de passo S, com q ≤ r + 1 ⇒ q ∣ S.
* `teoremaB`, `teoremaB_no_objeto` : r pares seguidos com o mesmo k, crivados acima de q, q primo ímpar,
                       q ≤ r + 1 ⇒ q ∣ k.
* `B1`               : para n ≥ 1, os pares n e n + 1 nunca estão os dois no mínimo.
* `B2`, `B2_produto` : L zeros seguidos na profundidade 1, crivados acima de L + 2 ⇒ todo primo ímpar
                       q ≤ L + 2 divide k, e o produto desses primos divide k.
* `B3`               : bloco {0, d} de i + 1 pares na profundidade 0, sem par no mínimo, crivados acima de q,
                       q primo ímpar ≤ i + 2 ⇒ q ∣ k.
* `B4`               : bloco {0, d} de ℓ pares na profundidade 0 (com ou sem mínimo), d ≥ 2, crivados acima
                       de q, q primo ímpar que não divide d + 1 nem d + 2 ⇒ ℓ ≤ 2q.

Fora deste arquivo: o Teorema 1.6 de Chase–Hunter–Tao (arXiv 2607.08712), em `CriterioDeterministico.lean`,
que usa as torres do Lema 3.13 deles. A igualdade "centro = teto da raiz do produto" está em
`Complementos/DicionarioRaizMista.lean` (`valor_centro`).

Compilação (na raiz do projeto): `lake env lean Gilbreath/TeoremaInverso.lean`. Zero `sorry`.
-/
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TeoremaInverso

open Finset

/-! ## 0. O objeto -/

/-- o n-ésimo crivado a partir do 3 -/
noncomputable def P (n : ℕ) : ℕ := Nat.nth Nat.Prime (n + 1)

theorem P_primo (n : ℕ) : (P n).Prime := Nat.prime_nth_prime (n + 1)

theorem P_estrita : StrictMono P := fun _ _ h =>
  Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.succ_lt_succ h)

theorem P_mono {a b : ℕ} (h : a ≤ b) : P a ≤ P b := P_estrita.monotone h

theorem P_zero : P 0 = 3 := by
  unfold P
  exact Nat.nth_prime_one_eq_three

theorem P_tres (m : ℕ) : 3 ≤ P m := by
  have h := P_mono (Nat.zero_le m)
  rw [P_zero] at h
  exact h

theorem P_impar (m : ℕ) : P m % 2 = 1 := by
  rcases (P_primo m).eq_two_or_odd with h | h
  · have := P_tres m
    omega
  · exact h

/-- acima do 3, nenhum crivado é múltiplo de 3 -/
theorem P_mod_tres (m : ℕ) (hm : 1 ≤ m) : P m % 3 ≠ 0 := by
  intro h
  have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (P_primo m)).1 (Nat.dvd_of_mod_eq_zero h)
  have h5 : P 0 < P m := P_estrita (by omega)
  rw [P_zero] at h5
  omega

/-- a meia distância do par de vizinhos n -/
noncomputable def k (n : ℕ) : ℕ := (P (n + 1) - P n) / 2

/-- o excesso do par sobre o mínimo -/
noncomputable def excesso (n : ℕ) : ℕ := k n - 1

theorem passo (n : ℕ) : P (n + 1) = P n + 2 * k n := by
  have h1 : P n < P (n + 1) := P_estrita (Nat.lt_succ_self n)
  have h2 := P_impar n
  have h3 := P_impar (n + 1)
  unfold k
  omega

theorem k_pos (n : ℕ) : 1 ≤ k n := by
  have h1 : P n < P (n + 1) := P_estrita (Nat.lt_succ_self n)
  have h2 := passo n
  omega

theorem excesso_zero_sse (n : ℕ) : excesso n = 0 ↔ k n = 1 := by
  have := k_pos n
  unfold excesso
  omega

theorem excesso_igual_sse (n m : ℕ) : excesso n = excesso m ↔ k n = k m := by
  have := k_pos n
  have := k_pos m
  unfold excesso
  omega

/-- a operação no centro do par: o quadrado do centro menos o produto é `k²` -/
theorem operacao_no_centro (n : ℕ) : (P n + k n) ^ 2 - P n * P (n + 1) = k n ^ 2 := by
  rw [passo n]
  have h : (P n + k n) ^ 2 = P n * (P n + 2 * k n) + k n ^ 2 := by ring
  omega

/-! ## 1. O triângulo das diferenças -/

/-- diferença absoluta em ℕ -/
def dif (a b : ℕ) : ℕ := (a - b) + (b - a)

theorem dif_eq_zero {a b : ℕ} : dif a b = 0 ↔ a = b := by
  unfold dif
  omega

/-- o triângulo: a linha 0 é `e`; cada casa é a diferença absoluta das duas casas de cima -/
def E (e : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => e n
  | i + 1, n => dif (E e i n) (E e i (n + 1))

@[simp] theorem E_zero (e : ℕ → ℕ) (n : ℕ) : E e 0 n = e n := rfl

theorem E_succ (e : ℕ → ℕ) (i n : ℕ) : E e (i + 1) n = dif (E e i n) (E e i (n + 1)) := rfl

/-- linha de cima com valores em {0, d} ⇒ o triângulo todo em {0, d} -/
theorem E_zero_ou_d (e : ℕ → ℕ) (d : ℕ) :
    ∀ i n, (∀ j ≤ i, e (n + j) = 0 ∨ e (n + j) = d) → E e i n = 0 ∨ E e i n = d := by
  intro i
  induction i with
  | zero =>
    intro n h
    simpa using h 0 (le_refl 0)
  | succ i ih =>
    intro n h
    have h1 := ih n (fun j hj => h j (by omega))
    have h2 := ih (n + 1) (fun j hj => by
      have h' := h (j + 1) (by omega)
      rwa [show n + (j + 1) = n + 1 + j by omega] at h')
    rw [E_succ]
    unfold dif
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

/-- linha de cima constante: a linha 0 vale `c` e tudo abaixo vale 0 -/
theorem E_constante (e : ℕ → ℕ) (c : ℕ) :
    ∀ i n, (∀ j ≤ i, e (n + j) = c) → E e i n = if i = 0 then c else 0 := by
  intro i
  induction i with
  | zero =>
    intro n h
    simpa using h 0 (le_refl 0)
  | succ i ih =>
    intro n h
    have h1 := ih n (fun j hj => h j (by omega))
    have h2 := ih (n + 1) (fun j hj => by
      have h' := h (j + 1) (by omega)
      rwa [show n + (j + 1) = n + 1 + j by omega] at h')
    rw [E_succ, h1, h2]
    simp [dif]

theorem E_de_constante (e : ℕ → ℕ) (c i n : ℕ) (h : ∀ j ≤ i + 1, e (n + j) = c) :
    E e (i + 1) n = 0 := by
  rw [E_constante e c (i + 1) n h]
  simp

/-! ## 2. Teorema A: em {0, d} a diferença absoluta é o "ou exclusivo" vezes d -/

theorem dif_mul_bit (d x y : ℕ) (hx : x < 2) (hy : y < 2) :
    dif (d * x) (d * y) = d * ((x + y) % 2) := by
  interval_cases x <;> interval_cases y <;> simp [dif]

/-- a regra de Pascal dentro da soma -/
theorem pascal (i : ℕ) (x : ℕ → ℕ) :
    ∑ j ∈ range (i + 1 + 1), (i + 1).choose j * x j =
      ∑ j ∈ range (i + 1), i.choose j * x j + ∑ j ∈ range (i + 1), i.choose j * x (j + 1) := by
  have h1 : ∑ j ∈ range (i + 1 + 1), (i + 1).choose j * x j =
      ∑ j ∈ range (i + 1), i.choose j * x (j + 1) +
        ∑ j ∈ range (i + 1), i.choose (j + 1) * x (j + 1) + x 0 := by
    rw [sum_range_succ' (fun j => (i + 1).choose j * x j) (i + 1)]
    simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib, Nat.choose_zero_right, one_mul]
  have h2 : ∑ j ∈ range (i + 1), i.choose j * x j =
      ∑ j ∈ range i, i.choose (j + 1) * x (j + 1) + x 0 := by
    rw [sum_range_succ' (fun j => i.choose j * x j) i]
    simp only [Nat.choose_zero_right, one_mul]
  have h3 : ∑ j ∈ range (i + 1), i.choose (j + 1) * x (j + 1) =
      ∑ j ∈ range i, i.choose (j + 1) * x (j + 1) := by
    rw [sum_range_succ (fun j => i.choose (j + 1) * x (j + 1)) i]
    simp only [Nat.choose_eq_zero_of_lt (by omega : i < i + 1), zero_mul, add_zero]
  omega

/-- **o ou exclusivo**: linha de cima `d · b`, `b` em {0, 1}; a casa `(i, n)` é `d` vezes a paridade da
soma de Pascal (o triângulo de Pascal módulo 2) -/
theorem E_ou_exclusivo (e b : ℕ → ℕ) (d : ℕ) (hb : ∀ m, b m < 2) (he : ∀ m, e m = d * b m) :
    ∀ i n, E e i n = d * ((∑ j ∈ range (i + 1), i.choose j * b (n + j)) % 2) := by
  intro i
  induction i with
  | zero =>
    intro n
    simp [he, Nat.mod_eq_of_lt (hb n)]
  | succ i ih =>
    intro n
    have hp := pascal i (fun j => b (n + j))
    have hB : ∑ j ∈ range (i + 1), i.choose j * b (n + 1 + j) =
        ∑ j ∈ range (i + 1), i.choose j * b (n + (j + 1)) :=
      sum_congr rfl (fun j _ => by rw [show n + 1 + j = n + (j + 1) by omega])
    rw [E_succ, ih n, ih (n + 1),
      dif_mul_bit d _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)),
      ← Nat.add_mod, hB, ← hp]

/-- **A1**: bloco {0, d} sem zero é constante -/
theorem teoremaA1 (e : ℕ → ℕ) (d i n : ℕ) (hzd : ∀ j ≤ i, e (n + j) = 0 ∨ e (n + j) = d)
    (hsem : ∀ j ≤ i, e (n + j) ≠ 0) : ∀ j ≤ i, e (n + j) = d := by
  intro j hj
  rcases hzd j hj with h | h
  · exact absurd h (hsem j hj)
  · exact h

/-- **A2**: topo {0, d} com pelo menos 2 casas e `d ≠ 0` no fundo ⇒ há um 0 no topo -/
theorem teoremaA2 (e : ℕ → ℕ) (d i n : ℕ) (hd : d ≠ 0)
    (hzd : ∀ j ≤ i + 1, e (n + j) = 0 ∨ e (n + j) = d) (hfundo : E e (i + 1) n = d) :
    ∃ j ≤ i + 1, e (n + j) = 0 := by
  by_contra hne
  have hsem : ∀ j ≤ i + 1, e (n + j) ≠ 0 := fun j hj h0 => hne ⟨j, hj, h0⟩
  have hcte := teoremaA1 e d (i + 1) n hzd hsem
  have h0 : E e (i + 1) n = 0 := E_de_constante e d i n hcte
  exact hd (hfundo.symm.trans h0)

/-! ## 3. Teorema B: o grupo da unidade módulo q -/

/-- forma fechada de uma progressão -/
theorem passo_fechado (p : ℕ → ℕ) (S r : ℕ) (h : ∀ j < r, p (j + 1) = p j + S) :
    ∀ j ≤ r, p j = p 0 + S * j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    rw [h j (by omega), ih (by omega)]
    ring

/-- **r + 1 crivados em progressão**: se q não divide o passo S, o passo é uma unidade módulo q, e
q termos seguidos passam por todas as classes; um deles seria múltiplo de q -/
theorem progressao_de_crivados (p : ℕ → ℕ) (S r q : ℕ) (hq : q.Prime)
    (hp : ∀ j ≤ r, (p j).Prime) (hgrande : ∀ j ≤ r, q < p j)
    (hpasso : ∀ j < r, p (j + 1) = p j + S) (hqr : q ≤ r + 1) : q ∣ S := by
  by_contra hS
  haveI : NeZero q := ⟨hq.ne_zero⟩
  -- S é uma unidade módulo q
  have hinv : (S : ZMod q) * (S : ZMod q)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one S ((Nat.Prime.coprime_iff_not_dvd hq).2 hS).symm
  obtain ⟨x, hx⟩ : ∃ x : ZMod q, x = -(p 0 : ZMod q) * (S : ZMod q)⁻¹ := ⟨_, rfl⟩
  have hj : x.val ≤ r := by
    have := ZMod.val_lt x
    omega
  have hzero : ((p x.val : ℕ) : ZMod q) = 0 := by
    rw [passo_fechado p S r hpasso x.val hj, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, hx]
    linear_combination (-(p 0 : ZMod q)) * hinv
  have hdvd : q ∣ p x.val := (ZMod.natCast_eq_zero_iff _ _).1 hzero
  have hig := (Nat.prime_dvd_prime_iff_eq hq (hp _ hj)).1 hdvd
  have := hgrande _ hj
  omega

/-- **B**: passo 2c entre crivados; q primo ímpar, q ≤ r + 1 ⇒ q ∣ c -/
theorem teoremaB (p : ℕ → ℕ) (c r q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : ∀ j ≤ r, (p j).Prime) (hgrande : ∀ j ≤ r, q < p j)
    (hpasso : ∀ j < r, p (j + 1) = p j + 2 * c) (hqr : q ≤ r + 1) : q ∣ c := by
  rcases (Nat.Prime.dvd_mul hq).1 (progressao_de_crivados p (2 * c) r q hq hp hgrande hpasso hqr)
    with h2 | hc
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2) hq2
  · exact hc

/-- **B no objeto**: r pares seguidos com o mesmo k, crivados acima de q ⇒ q ∣ k -/
theorem teoremaB_no_objeto (n r q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqr : q ≤ r + 1)
    (hgrande : q < P n) (higual : ∀ j < r, k (n + j) = k n) : q ∣ k n := by
  refine teoremaB (fun j => P (n + j)) (k n) r q hq hq2 (fun j _ => P_primo _)
    (fun j _ => lt_of_lt_of_le hgrande (P_mono (Nat.le_add_right n j))) ?_ hqr
  intro j hj
  show P (n + (j + 1)) = P (n + j) + 2 * k n
  rw [show n + (j + 1) = n + j + 1 by omega, passo (n + j), higual j hj]

/-- **B1**: fora do começo (3, 5, 7), dois pares seguidos nunca estão os dois no mínimo -/
theorem B1 (n : ℕ) (hn : 1 ≤ n) : ¬ (excesso n = 0 ∧ excesso (n + 1) = 0) := by
  rintro ⟨h0, h1⟩
  have hk0 := (excesso_zero_sse n).1 h0
  have hk1 := (excesso_zero_sse (n + 1)).1 h1
  have h3 : 3 < P n := by
    have := P_estrita (show 0 < n by omega)
    rwa [P_zero] at this
  have hdiv := teoremaB_no_objeto n 2 3 Nat.prime_three (by norm_num) (by norm_num) h3
    (fun j hj => by interval_cases j <;> simp [hk0, hk1])
  rw [hk0] at hdiv
  norm_num at hdiv

/-- **B2**: L zeros seguidos na profundidade 1 (pares com o mesmo valor da operação), crivados acima de
q ⇒ todo primo ímpar q ≤ L + 2 divide k -/
theorem B2 (n L q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqL : q ≤ L + 2) (hgrande : q < P n)
    (hzeros : ∀ j < L, E excesso 1 (n + j) = 0) : q ∣ k n := by
  apply teoremaB_no_objeto n (L + 1) q hq hq2 (by omega) hgrande
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have h : dif (excesso (n + j)) (excesso (n + j + 1)) = 0 := hzeros j (by omega)
    have hk := (excesso_igual_sse _ _).1 (dif_eq_zero.1 h)
    rw [show n + (j + 1) = n + j + 1 by omega, ← hk]
    exact ih (by omega)

/-- **B2 com o produto**: o produto dos primos ímpares até L + 2 divide k -/
theorem B2_produto (n L : ℕ) (hgrande : L + 2 < P n) (hzeros : ∀ j < L, E excesso 1 (n + j) = 0) :
    (∏ q ∈ (range (L + 3)).filter (fun q => q.Prime ∧ q ≠ 2), q) ∣ k n := by
  apply Finset.prod_primes_dvd
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact hq.2.1.prime
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    exact B2 n L q hq.2.1 hq.2.2 (by omega) (by omega) hzeros

/-- **B3**: bloco {0, d} de i + 1 pares na profundidade 0, sem par no mínimo ⇒ todos com o mesmo k, e
todo primo ímpar q ≤ i + 2 abaixo dos crivados divide k -/
theorem B3 (n i d q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqi : q ≤ i + 2) (hgrande : q < P n)
    (hzd : ∀ j ≤ i, excesso (n + j) = 0 ∨ excesso (n + j) = d)
    (hsem : ∀ j ≤ i, excesso (n + j) ≠ 0) : q ∣ k n := by
  have hcte := teoremaA1 excesso d i n hzd hsem
  apply teoremaB_no_objeto n (i + 1) q hq hq2 (by omega) hgrande
  intro j hj
  have h1 := hcte j (by omega)
  have h0 := hcte 0 (by omega)
  rw [add_zero] at h0
  exact (excesso_igual_sse _ _).1 (h1.trans h0.symm)

/-- **B4**: bloco {0, d} de ℓ pares na profundidade 0, com ou sem mínimo, d ≥ 2, crivados acima de q,
q primo ímpar que não divide d + 1 nem d + 2 ⇒ ℓ ≤ 2q -/
theorem B4 (n ℓ d q : ℕ) (hd : 2 ≤ d) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqD : ¬ q ∣ d + 1) (hqD1 : ¬ q ∣ d + 2) (hgrande : q < P n)
    (hzd : ∀ j < ℓ, excesso (n + j) = 0 ∨ excesso (n + j) = d) : ℓ ≤ 2 * q := by
  have hk : ∀ j < ℓ, k (n + j) = 1 ∨ k (n + j) = d + 1 := by
    intro j hj
    have := k_pos (n + j)
    rcases hzd j hj with h | h <;> unfold excesso at h <;> omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      rw [P_zero] at hgrande
      omega
    · exact h0
  by_contra hℓ
  rcases (show (d + 1) % 3 = 0 ∨ (d + 1) % 3 = 1 ∨ (d + 1) % 3 = 2 by omega) with hD | hD | hD
  · -- k = d + 1 múltiplo de 3: no máximo um par no mínimo no bloco; uma das duas janelas de q − 1
    -- pares fica sem mínimo e contradiz B
    have hb1 : ∀ j, j < ℓ → k (n + j) = 1 → P (n + j) % 3 = 2 ∧ P (n + j + 1) % 3 = 1 := by
      intro j _ hk1
      have e := passo (n + j)
      have m0 := P_mod_tres (n + j) (by omega)
      have m1 := P_mod_tres (n + j + 1) (by omega)
      omega
    have hb3 : ∀ j₀ t, j₀ + t ≤ ℓ → P (n + j₀) % 3 = 1 → P (n + (j₀ + t)) % 3 = 1 := by
      intro j₀ t
      induction t with
      | zero =>
        intro _ h
        simpa using h
      | succ t ih =>
        intro ht h
        have ih' := ih (by omega) h
        rcases hk (j₀ + t) (by omega) with hkt | hkt
        · have := (hb1 (j₀ + t) (by omega) hkt).1
          omega
        · have e := passo (n + (j₀ + t))
          rw [show n + (j₀ + (t + 1)) = n + (j₀ + t) + 1 by omega]
          omega
    have hum : ∀ j₁ j₂, j₁ < j₂ → j₂ < ℓ → k (n + j₁) = 1 → k (n + j₂) = 1 → False := by
      intro j₁ j₂ h12 h2 hk1 hk2
      have a1 := (hb1 j₁ (by omega) hk1).2
      have a2 := hb3 (j₁ + 1) (j₂ - (j₁ + 1)) (by omega)
        (by rw [show n + (j₁ + 1) = n + j₁ + 1 by omega]; exact a1)
      rw [show n + (j₁ + 1 + (j₂ - (j₁ + 1))) = n + j₂ by omega] at a2
      have a3 := (hb1 j₂ h2 hk2).1
      omega
    have hjanela : ∀ s, s + (q - 1) ≤ ℓ → (∀ j < q - 1, k (n + (s + j)) ≠ 1) → False := by
      intro s hs hsem
      have hD' : ∀ j < q - 1, k (n + s + j) = d + 1 := by
        intro j hj
        have h1 := hk (s + j) (by omega)
        have h2 := hsem j hj
        rw [show n + s + j = n + (s + j) by omega]
        omega
      have hks : k (n + s) = d + 1 := by simpa using hD' 0 (by omega)
      have hdiv := teoremaB_no_objeto (n + s) (q - 1) q hq hq2 (by omega)
        (lt_of_lt_of_le hgrande (P_mono (Nat.le_add_right n s)))
        (fun j hj => by rw [hD' j hj, hks])
      rw [hks] at hdiv
      exact hqD hdiv
    by_cases hz1 : ∃ j < q - 1, k (n + (0 + j)) = 1
    · by_cases hz2 : ∃ j < q - 1, k (n + ((q - 1) + j)) = 1
      · obtain ⟨j₁, hj₁, hk₁⟩ := hz1
        obtain ⟨j₂, hj₂, hk₂⟩ := hz2
        exact hum (0 + j₁) ((q - 1) + j₂) (by omega) (by omega) hk₁ hk₂
      · exact hjanela (q - 1) (by omega) (fun j hj h => hz2 ⟨j, hj, h⟩)
    · exact hjanela 0 (by omega) (fun j hj h => hz1 ⟨j, hj, h⟩)
  · -- k = d + 1 ≡ 1 (mód 3): já dois pares seguidos do bloco são impossíveis
    have h0 : k n = 1 ∨ k n = d + 1 := by simpa using hk 0 (by omega)
    have h1 := hk 1 (by omega)
    have e0 := passo n
    have e1 : P (n + 2) = P (n + 1) + 2 * k (n + 1) := passo (n + 1)
    have m0 := P_mod_tres n hn
    have m1 := P_mod_tres (n + 1) (by omega)
    have m2 := P_mod_tres (n + 2) (by omega)
    omega
  · -- k = d + 1 ≡ 2 (mód 3): os pares alternam mínimo e d + 1; os crivados de dois em dois ficam em
    -- progressão de passo 2(d + 2)
    have halt : ∀ j, j + 1 < ℓ → k (n + j) + k (n + j + 1) = d + 2 := by
      intro j hj
      have h0 := hk j (by omega)
      have h1 := hk (j + 1) (by omega)
      rw [show n + (j + 1) = n + j + 1 by omega] at h1
      have e0 := passo (n + j)
      have e1 := passo (n + j + 1)
      have m0 := P_mod_tres (n + j) (by omega)
      have m1 := P_mod_tres (n + j + 1) (by omega)
      have m2 := P_mod_tres (n + j + 1 + 1) (by omega)
      omega
    have hdiv := progressao_de_crivados (fun t => P (n + 2 * t)) (2 * (d + 2)) (q - 1) q hq
      (fun t _ => P_primo _)
      (fun t _ => lt_of_lt_of_le hgrande (P_mono (Nat.le_add_right n (2 * t))))
      (fun t ht => by
        show P (n + 2 * (t + 1)) = P (n + 2 * t) + 2 * (d + 2)
        have hs := halt (2 * t) (by omega)
        have e0 := passo (n + 2 * t)
        have e1 := passo (n + 2 * t + 1)
        rw [show n + 2 * (t + 1) = n + 2 * t + 1 + 1 by omega]
        omega)
      (by omega)
    rcases (Nat.Prime.dvd_mul hq).1 hdiv with h2 | h2
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2)
    · exact hqD1 h2

end TeoremaInverso

#print axioms TeoremaInverso.operacao_no_centro
#print axioms TeoremaInverso.E_ou_exclusivo
#print axioms TeoremaInverso.teoremaA2
#print axioms TeoremaInverso.B1
#print axioms TeoremaInverso.B2_produto
#print axioms TeoremaInverso.B3
#print axioms TeoremaInverso.B4
