/-
CortesNosPrimos.lean — Cortes incondicionais novos nos primos (profundidades 1 e 2),
ponte determinística da palavra circular W_{P(z)} para a caixa completa (z, z²],
equivalência exata da caixa completa sem semiprimos, e invariância do shift/sinal.

Teoremas principais (zero `sorry`, axiomas padrão):
* `B5_prof1_div`                 : Profundidade 1, hipótese (iii), caso `q ∣ d` e `q ∤ k n` ⇒ `ℓ ≤ q - 2`.
* `B6_prof1_topo`                : Profundidade 1, hipótese (iii), dois valores `{a, a + d}` com
                                   `3 ∤ a ∨ 3 ∤ d` e `q ∤ a, a+d, 2a+d` ⇒ `ℓ ≤ 2q`.
* `B7_prof2_zeros`               : Profundidade 2, hipótese (ii), `E excesso 2 (n+j) = 0` (`j < L`) com
                                   `c = E excesso 1 n ≥ 1`, `q ∣ c`, `q ∤ k n` ⇒ `L ≤ q - 3`.
* `E_invariante_shift`           : `E (fun n => z n + c) (i + 1) n = E z (i + 1) n`.
* `dif_invariante_sinal`         : troca de sinal só em zeros desaparece identicamente na linha 1.
* `ponte_palavra_circular_caixa` : se `w` coincide com `excesso` em `[n₀, n₀ + K)` e a linha `D < K`
                                   de `w` cai em `{0, 1}`, toda casa abaixo de `D` no subtriângulo dos
                                   primos reais vale `≤ 1`.
* `caixa_completa_equivalencia`  : na caixa completa `(N, N²]` (`3 ≤ N`, `N + 1 < m < N² - 1`),
                                   `Coprime (m² - 1) (primorial N) ↔ (m - 1).Prime ∧ (m + 1).Prime`.
-/
import Gilbreath.BaseCombinatoria
import Gilbreath.LinhasDoCodigo
import Mathlib.Tactic

namespace GilbreathCHT

open Finset TeoremaInverso LinhasDoCodigo

/-! ## 1. Cortes incondicionais nas profundidades 1 e 2 -/

/-- Passo modular: se `dif a b ∈ {0, d}` e `q ∣ d`, então `a ≡ b (mód q)`. -/
lemma mod_eq_of_dif_zero_d_dvd {a b d q : ℕ} (hqd : q ∣ d) (h : dif a b = 0 ∨ dif a b = d) :
    (a : ZMod q) = (b : ZMod q) := by
  unfold dif at h
  rcases h with h | h
  · have : a = b := by omega
    rw [this]
  · obtain ⟨t, rfl⟩ := hqd
    rcases le_total a b with hab | hba
    · have : b = a + q * t := by omega
      rw [this, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    · have : a = b + q * t := by omega
      rw [this, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

/-- Progresso modular de crivados quando todo passo `2·k(n + j)` tem o mesmo resto não nulo mod `q`. -/
lemma progressao_mod_q (n r q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hgrande : q < P n)
    (hkn : ¬ q ∣ k n) (hmod : ∀ j < r, (k (n + j) : ZMod q) = (k n : ZMod q)) : r < q := by
  by_contra hr
  have hqr : q ≤ r := by omega
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have h2k_ndvd : ¬ q ∣ 2 * k n := by
    intro h
    rcases (Nat.Prime.dvd_mul hq).1 h with h2 | hk
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2)
    · exact hkn hk
  have hinv : ((2 * k n : ℕ) : ZMod q) * ((2 * k n : ℕ) : ZMod q)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one (2 * k n) ((Nat.Prime.coprime_iff_not_dvd hq).2 h2k_ndvd).symm
  have hPmod : ∀ j ≤ r, (P (n + j) : ZMod q) = (P n : ZMod q) + ((2 * k n : ℕ) : ZMod q) * (j : ZMod q) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [show n + (j + 1) = n + j + 1 by omega, passo (n + j), Nat.cast_add, Nat.cast_mul,
        hmod j (by omega), ih (by omega)]
      push_cast
      ring
  obtain ⟨x, hx⟩ : ∃ x : ZMod q, x = -(P n : ZMod q) * ((2 * k n : ℕ) : ZMod q)⁻¹ := ⟨_, rfl⟩
  have hj : x.val ≤ r := by
    have := ZMod.val_lt x; omega
  have hzero : ((P (n + x.val) : ℕ) : ZMod q) = 0 := by
    rw [hPmod x.val hj, ZMod.natCast_zmod_val, hx]
    linear_combination (-(P n : ZMod q)) * hinv
  have hdvd : q ∣ P (n + x.val) := (ZMod.natCast_eq_zero_iff _ _).1 hzero
  have hig := (Nat.prime_dvd_prime_iff_eq hq (P_primo (n + x.val))).1 hdvd
  have hbig : q < P (n + x.val) := lt_of_lt_of_le hgrande (P_mono (Nat.le_add_right n x.val))
  omega

/-- **B5 (Profundidade 1, hipótese (iii), caso `q ∣ d` e `q ∤ k n`)**: um bloco `{0, d}` de
comprimento `ℓ` na profundidade 1 tem `ℓ + 1 < q` (isto é, `ℓ ≤ q - 2`). -/
theorem B5_prof1_div (n ℓ d q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqd : q ∣ d) (hkn : ¬ q ∣ k n) (hgrande : q < P n)
    (hzd : ∀ j < ℓ, E excesso 1 (n + j) = 0 ∨ E excesso 1 (n + j) = d) :
    ℓ + 1 < q := by
  have hmod : ∀ j < ℓ + 1, (k (n + j) : ZMod q) = (k n : ZMod q) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hstep := hzd j (by omega)
      have hdif : dif (k (n + j)) (k (n + (j + 1))) = 0 ∨ dif (k (n + j)) (k (n + (j + 1))) = d := by
        have hp1 := k_pos (n + j)
        have hp2 := k_pos (n + (j + 1))
        rw [show n + (j + 1) = n + j + 1 by omega] at hp2 ⊢
        simp only [E_succ, E_zero, excesso, dif] at hstep ⊢
        omega
      have heq := mod_eq_of_dif_zero_d_dvd hqd hdif
      exact heq.symm.trans hprev
  exact progressao_mod_q n (ℓ + 1) q hq hq2 hgrande hkn hmod

/-- **B6 (Profundidade 1, hipótese (iii), escala de topo `m = 1` / dois valores `{a, b}`)** :
se `k(n + j) ∈ {a, b}` para `j ≤ ℓ` (com `1 ≤ a < b`), `3 ∤ a ∨ 3 ∤ b`, e `q` é primo ímpar `< P n`
que não divide `a`, `b` nem `a + b`, então `ℓ ≤ 2 * q`. -/
theorem B6_prof1_topo (n ℓ a b q : ℕ) (_ha : 1 ≤ a) (hab : a < b)
    (h3 : ¬ 3 ∣ a ∨ ¬ 3 ∣ b) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqa : ¬ q ∣ a) (hqb : ¬ q ∣ b) (hqab : ¬ q ∣ a + b) (hgrande : q < P n)
    (hk : ∀ j ≤ ℓ, k (n + j) = a ∨ k (n + j) = b) : ℓ ≤ 2 * q := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · rw [P_zero] at hgrande; omega
    · exact h0
  by_contra hℓ
  have hconst_no : ∀ s, s + (q - 1) ≤ ℓ + 1 →
      (∀ j < q - 1, k (n + (s + j)) = a) → False := by
    intro s hs hall
    have hks : k (n + s) = a := by simpa using hall 0 (by omega)
    have hdiv := teoremaB_no_objeto (n + s) (q - 1) q hq hq2 (by omega)
      (lt_of_lt_of_le hgrande (P_mono (Nat.le_add_right n s)))
      (fun j hj => by rw [show n + s + j = n + (s + j) by omega, hall j hj, hks])
    rw [hks] at hdiv
    exact hqa hdiv
  have hconst_no_b : ∀ s, s + (q - 1) ≤ ℓ + 1 →
      (∀ j < q - 1, k (n + (s + j)) = b) → False := by
    intro s hs hall
    have hks : k (n + s) = b := by simpa using hall 0 (by omega)
    have hdiv := teoremaB_no_objeto (n + s) (q - 1) q hq hq2 (by omega)
      (lt_of_lt_of_le hgrande (P_mono (Nat.le_add_right n s)))
      (fun j hj => by rw [show n + s + j = n + (s + j) by omega, hall j hj, hks])
    rw [hks] at hdiv
    exact hqb hdiv
  -- Análise dos restos de `a` e `b` módulo 3
  have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb3 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha3 with ha0 | ha1 | ha2 <;> rcases hb3 with hb0 | hb1 | hb2
  · -- `3 ∣ a` e `3 ∣ b`: excluído por `h3`
    rcases h3 with h3a | h3b
    · exact h3a (Nat.dvd_of_mod_eq_zero ha0)
    · exact h3b (Nat.dvd_of_mod_eq_zero hb0)
  · -- `a ≡ 0`, `b ≡ 1` (mod 3): no máximo um passo `b` no bloco inteiro
    have hstep_b : ∀ j ≤ ℓ, k (n + j) = b → P (n + j) % 3 = 2 ∧ P (n + j + 1) % 3 = 1 := by
      intro j _ hkb
      have e := passo (n + j)
      have m0 := P_mod_tres (n + j) (by omega)
      have m1 := P_mod_tres (n + j + 1) (by omega)
      omega
    have hstay : ∀ j₀ t, j₀ + t ≤ ℓ + 1 → P (n + j₀) % 3 = 1 → P (n + (j₀ + t)) % 3 = 1 := by
      intro j₀ t
      induction t with
      | zero => intro _ h; simpa using h
      | succ t ih =>
        intro ht h
        have ih' := ih (by omega) h
        rcases hk (j₀ + t) (by omega) with hkt | hkt
        · have e := passo (n + (j₀ + t))
          rw [show n + (j₀ + (t + 1)) = n + (j₀ + t) + 1 by omega]
          omega
        · have := (hstep_b (j₀ + t) (by omega) hkt).1; omega
    have hum : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ ℓ → k (n + j₁) = b → k (n + j₂) = b → False := by
      intro j₁ j₂ h12 h2 hk1 hk2
      have a1 := (hstep_b j₁ (by omega) hk1).2
      have a2 := hstay (j₁ + 1) (j₂ - (j₁ + 1)) (by omega)
        (by rw [show n + (j₁ + 1) = n + j₁ + 1 by omega]; exact a1)
      rw [show n + (j₁ + 1 + (j₂ - (j₁ + 1))) = n + j₂ by omega] at a2
      have a3 := (hstep_b j₂ h2 hk2).1; omega
    by_cases hz1 : ∃ j < q - 1, k (n + (0 + j)) = b
    · by_cases hz2 : ∃ j < q - 1, k (n + ((q - 1) + j)) = b
      · obtain ⟨j₁, hj₁, hk₁⟩ := hz1
        obtain ⟨j₂, hj₂, hk₂⟩ := hz2
        exact hum (0 + j₁) ((q - 1) + j₂) (by omega) (by omega) hk₁ hk₂
      · exact hconst_no (q - 1) (by omega) (fun j hj => by
          rcases hk (q - 1 + j) (by omega) with h | h
          · exact h
          · exact absurd ⟨j, hj, h⟩ hz2)
    · exact hconst_no 0 (by omega) (fun j hj => by
        rcases hk (0 + j) (by omega) with h | h
        · exact h
        · exact absurd ⟨j, hj, h⟩ hz1)
  · -- `a ≡ 0`, `b ≡ 2` (mod 3): simétrico — no máximo um passo `b` (leva 1 → 2)
    have hstep_b : ∀ j ≤ ℓ, k (n + j) = b → P (n + j) % 3 = 1 ∧ P (n + j + 1) % 3 = 2 := by
      intro j _ hkb
      have e := passo (n + j)
      have m0 := P_mod_tres (n + j) (by omega)
      have m1 := P_mod_tres (n + j + 1) (by omega)
      omega
    have hstay : ∀ j₀ t, j₀ + t ≤ ℓ + 1 → P (n + j₀) % 3 = 2 → P (n + (j₀ + t)) % 3 = 2 := by
      intro j₀ t
      induction t with
      | zero => intro _ h; simpa using h
      | succ t ih =>
        intro ht h
        have ih' := ih (by omega) h
        rcases hk (j₀ + t) (by omega) with hkt | hkt
        · have e := passo (n + (j₀ + t))
          rw [show n + (j₀ + (t + 1)) = n + (j₀ + t) + 1 by omega]
          omega
        · have := (hstep_b (j₀ + t) (by omega) hkt).1; omega
    have hum : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ ℓ → k (n + j₁) = b → k (n + j₂) = b → False := by
      intro j₁ j₂ h12 h2 hk1 hk2
      have a1 := (hstep_b j₁ (by omega) hk1).2
      have a2 := hstay (j₁ + 1) (j₂ - (j₁ + 1)) (by omega)
        (by rw [show n + (j₁ + 1) = n + j₁ + 1 by omega]; exact a1)
      rw [show n + (j₁ + 1 + (j₂ - (j₁ + 1))) = n + j₂ by omega] at a2
      have a3 := (hstep_b j₂ h2 hk2).1; omega
    by_cases hz1 : ∃ j < q - 1, k (n + (0 + j)) = b
    · by_cases hz2 : ∃ j < q - 1, k (n + ((q - 1) + j)) = b
      · obtain ⟨j₁, hj₁, hk₁⟩ := hz1
        obtain ⟨j₂, hj₂, hk₂⟩ := hz2
        exact hum (0 + j₁) ((q - 1) + j₂) (by omega) (by omega) hk₁ hk₂
      · exact hconst_no (q - 1) (by omega) (fun j hj => by
          rcases hk (q - 1 + j) (by omega) with h | h
          · exact h
          · exact absurd ⟨j, hj, h⟩ hz2)
    · exact hconst_no 0 (by omega) (fun j hj => by
        rcases hk (0 + j) (by omega) with h | h
        · exact h
        · exact absurd ⟨j, hj, h⟩ hz1)
  · -- `a ≡ 1`, `b ≡ 0` (mod 3): no máximo um passo `a`
    have hstep_a : ∀ j ≤ ℓ, k (n + j) = a → P (n + j) % 3 = 2 ∧ P (n + j + 1) % 3 = 1 := by
      intro j _ hka
      have e := passo (n + j)
      have m0 := P_mod_tres (n + j) (by omega)
      have m1 := P_mod_tres (n + j + 1) (by omega)
      omega
    have hstay : ∀ j₀ t, j₀ + t ≤ ℓ + 1 → P (n + j₀) % 3 = 1 → P (n + (j₀ + t)) % 3 = 1 := by
      intro j₀ t
      induction t with
      | zero => intro _ h; simpa using h
      | succ t ih =>
        intro ht h
        have ih' := ih (by omega) h
        rcases hk (j₀ + t) (by omega) with hkt | hkt
        · have := (hstep_a (j₀ + t) (by omega) hkt).1; omega
        · have e := passo (n + (j₀ + t))
          rw [show n + (j₀ + (t + 1)) = n + (j₀ + t) + 1 by omega]
          omega
    have hum : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ ℓ → k (n + j₁) = a → k (n + j₂) = a → False := by
      intro j₁ j₂ h12 h2 hk1 hk2
      have a1 := (hstep_a j₁ (by omega) hk1).2
      have a2 := hstay (j₁ + 1) (j₂ - (j₁ + 1)) (by omega)
        (by rw [show n + (j₁ + 1) = n + j₁ + 1 by omega]; exact a1)
      rw [show n + (j₁ + 1 + (j₂ - (j₁ + 1))) = n + j₂ by omega] at a2
      have a3 := (hstep_a j₂ h2 hk2).1; omega
    by_cases hz1 : ∃ j < q - 1, k (n + (0 + j)) = a
    · by_cases hz2 : ∃ j < q - 1, k (n + ((q - 1) + j)) = a
      · obtain ⟨j₁, hj₁, hk₁⟩ := hz1
        obtain ⟨j₂, hj₂, hk₂⟩ := hz2
        exact hum (0 + j₁) ((q - 1) + j₂) (by omega) (by omega) hk₁ hk₂
      · exact hconst_no_b (q - 1) (by omega) (fun j hj => by
          rcases hk (q - 1 + j) (by omega) with h | h
          · exact absurd ⟨j, hj, h⟩ hz2
          · exact h)
    · exact hconst_no_b 0 (by omega) (fun j hj => by
        rcases hk (0 + j) (by omega) with h | h
        · exact absurd ⟨j, hj, h⟩ hz1
        · exact h)
  · -- `a ≡ 1`, `b ≡ 1` (mod 3): já dois passos seguidos são impossíveis
    have h0 := hk 0 (by omega); simp only [add_zero] at h0
    have h1 := hk 1 (by omega)
    have e0 := passo n
    have e1 : P (n + 2) = P (n + 1) + 2 * k (n + 1) := passo (n + 1)
    have m0 := P_mod_tres n hn
    have m1 := P_mod_tres (n + 1) (by omega)
    have m2 := P_mod_tres (n + 2) (by omega)
    omega
  · -- `a ≡ 1`, `b ≡ 2` (mod 3): alternância forçada, crivados de 2 em 2 em PA de passo `2*(a + b)`
    have halt : ∀ j, j + 1 ≤ ℓ → k (n + j) + k (n + j + 1) = a + b := by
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
    have hdiv := progressao_de_crivados (fun t => P (n + 2 * t)) (2 * (a + b)) (q - 1) q hq
      (fun t _ => P_primo _)
      (fun t _ => lt_of_lt_of_le hgrande (P_mono (Nat.le_add_right n (2 * t))))
      (fun t ht => by
        show P (n + 2 * (t + 1)) = P (n + 2 * t) + 2 * (a + b)
        have hs := halt (2 * t) (by omega)
        have e0 := passo (n + 2 * t)
        have e1 := passo (n + 2 * t + 1)
        rw [show n + 2 * (t + 1) = n + 2 * t + 1 + 1 by omega]
        omega)
      (by omega)
    rcases (Nat.Prime.dvd_mul hq).1 hdiv with h2 | h2
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2)
    · exact hqab h2
  · -- `a ≡ 2`, `b ≡ 0` (mod 3): no máximo um passo `a`
    have hstep_a : ∀ j ≤ ℓ, k (n + j) = a → P (n + j) % 3 = 1 ∧ P (n + j + 1) % 3 = 2 := by
      intro j _ hka
      have e := passo (n + j)
      have m0 := P_mod_tres (n + j) (by omega)
      have m1 := P_mod_tres (n + j + 1) (by omega)
      omega
    have hstay : ∀ j₀ t, j₀ + t ≤ ℓ + 1 → P (n + j₀) % 3 = 2 → P (n + (j₀ + t)) % 3 = 2 := by
      intro j₀ t
      induction t with
      | zero => intro _ h; simpa using h
      | succ t ih =>
        intro ht h
        have ih' := ih (by omega) h
        rcases hk (j₀ + t) (by omega) with hkt | hkt
        · have := (hstep_a (j₀ + t) (by omega) hkt).1; omega
        · have e := passo (n + (j₀ + t))
          rw [show n + (j₀ + (t + 1)) = n + (j₀ + t) + 1 by omega]
          omega
    have hum : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ ℓ → k (n + j₁) = a → k (n + j₂) = a → False := by
      intro j₁ j₂ h12 h2 hk1 hk2
      have a1 := (hstep_a j₁ (by omega) hk1).2
      have a2 := hstay (j₁ + 1) (j₂ - (j₁ + 1)) (by omega)
        (by rw [show n + (j₁ + 1) = n + j₁ + 1 by omega]; exact a1)
      rw [show n + (j₁ + 1 + (j₂ - (j₁ + 1))) = n + j₂ by omega] at a2
      have a3 := (hstep_a j₂ h2 hk2).1; omega
    by_cases hz1 : ∃ j < q - 1, k (n + (0 + j)) = a
    · by_cases hz2 : ∃ j < q - 1, k (n + ((q - 1) + j)) = a
      · obtain ⟨j₁, hj₁, hk₁⟩ := hz1
        obtain ⟨j₂, hj₂, hk₂⟩ := hz2
        exact hum (0 + j₁) ((q - 1) + j₂) (by omega) (by omega) hk₁ hk₂
      · exact hconst_no_b (q - 1) (by omega) (fun j hj => by
          rcases hk (q - 1 + j) (by omega) with h | h
          · exact absurd ⟨j, hj, h⟩ hz2
          · exact h)
    · exact hconst_no_b 0 (by omega) (fun j hj => by
        rcases hk (0 + j) (by omega) with h | h
        · exact absurd ⟨j, hj, h⟩ hz1
        · exact h)
  · -- `a ≡ 2`, `b ≡ 1` (mod 3): alternância forçada
    have halt : ∀ j, j + 1 ≤ ℓ → k (n + j) + k (n + j + 1) = a + b := by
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
    have hdiv := progressao_de_crivados (fun t => P (n + 2 * t)) (2 * (a + b)) (q - 1) q hq
      (fun t _ => P_primo _)
      (fun t _ => lt_of_lt_of_le hgrande (P_mono (Nat.le_add_right n (2 * t))))
      (fun t ht => by
        show P (n + 2 * (t + 1)) = P (n + 2 * t) + 2 * (a + b)
        have hs := halt (2 * t) (by omega)
        have e0 := passo (n + 2 * t)
        have e1 := passo (n + 2 * t + 1)
        rw [show n + 2 * (t + 1) = n + 2 * t + 1 + 1 by omega]
        omega)
      (by omega)
    rcases (Nat.Prime.dvd_mul hq).1 hdiv with h2 | h2
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2)
    · exact hqab h2
  · -- `a ≡ 2`, `b ≡ 2` (mod 3): já dois passos seguidos são impossíveis
    have h0 := hk 0 (by omega); simp only [add_zero] at h0
    have h1 := hk 1 (by omega)
    have e0 := passo n
    have e1 : P (n + 2) = P (n + 1) + 2 * k (n + 1) := passo (n + 1)
    have m0 := P_mod_tres n hn
    have m1 := P_mod_tres (n + 1) (by omega)
    have m2 := P_mod_tres (n + 2) (by omega)
    omega

/-- **B7 (Profundidade 2, hipótese (ii), caso `q ∣ c` e `q ∤ k n`)**: `L` zeros seguidos na
profundidade 2 com valor constante `c = E excesso 1 n` na profundidade 1 satisfazem `L + 2 < q`
para todo primo ímpar `q < P n` que divide `c` e não divide `k n`. -/
theorem B7_prof2_zeros (n L q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqc : q ∣ E excesso 1 n) (hkn : ¬ q ∣ k n) (hgrande : q < P n)
    (hzeros : ∀ j < L, E excesso 2 (n + j) = 0) :
    L + 2 < q := by
  have hcte : ∀ j < L + 1, E excesso 1 (n + j) = E excesso 1 n := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h0 : E excesso 2 (n + j) = 0 := hzeros j (by omega)
      rw [show (2 : ℕ) = 1 + 1 by rfl, E_succ, dif_eq_zero] at h0
      rw [show n + (j + 1) = n + j + 1 by omega, ← h0]
      exact ih (by omega)
  exact B5_prof1_div n (L + 1) (E excesso 1 n) q hq hq2 hqc hkn hgrande
    (fun j hj => Or.inr (hcte j hj))

/-! ## 2. Invariância do deslocamento `-1` e da troca de sinal `σ` na linha 1 -/

/-- Um deslocamento vertical constante `c` na linha 0 desaparece identicamente na linha 1 em diante. -/
theorem E_invariante_shift (z : ℕ → ℕ) (c : ℕ) :
    ∀ i n, E (fun m => z m + c) (i + 1) n = E z (i + 1) n := by
  intro i
  induction i with
  | zero =>
    intro n
    simp only [E_succ, E_zero, dif]
    omega
  | succ i ih =>
    intro n
    conv_lhs => rw [E_succ]
    conv_rhs => rw [E_succ]
    rw [ih n, ih (n + 1)]

/-- **Cancelamento exato da troca de sinal na linha 1**: se `σ n ∈ {-1, 1}` só troca de sinal
quando `z n = 0`, então `|σ n · z n − σ (n + 1) · z (n + 1)| = dif (z n) (z (n + 1))`. -/
theorem dif_invariante_sinal (z : ℕ → ℕ) (σ : ℕ → ℤ)
    (hpm : ∀ n, σ n = 1 ∨ σ n = -1)
    (hflip : ∀ n, σ (n + 1) ≠ σ n → z n = 0) (n : ℕ) :
    |σ n * (z n : ℤ) - σ (n + 1) * (z (n + 1) : ℤ)| = (dif (z n) (z (n + 1)) : ℤ) := by
  have habs_dif : |(z n : ℤ) - (z (n + 1) : ℤ)| = (dif (z n) (z (n + 1)) : ℤ) := by
    unfold dif
    rcases le_total (z n) (z (n + 1)) with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle, zero_add, Nat.cast_sub hle, abs_of_nonpos (by omega)]
      ring
    · rw [Nat.sub_eq_zero_of_le hle, add_zero, Nat.cast_sub hle, abs_of_nonneg (by omega)]
  by_cases hsame : σ (n + 1) = σ n
  · rw [hsame]
    rcases hpm n with h | h <;> rw [h]
    · simpa using habs_dif
    · rw [show (-1 : ℤ) * (z n : ℤ) - (-1 : ℤ) * (z (n + 1) : ℤ) = -((z n : ℤ) - (z (n + 1) : ℤ)) by ring,
        abs_neg]
      exact habs_dif
  · have hz0 : z n = 0 := hflip n hsame
    rw [hz0]
    unfold dif
    rcases hpm (n + 1) with h | h <;> rw [h] <;> simp

/-! ## 3. Ponte determinística da palavra circular `W_{P(z)}` para a caixa completa -/

/-- **Ponte exata `W_{P(z)} → caixa completa`**: se uma sequência `w` (como a palavra circular
`W_{P(z)}`) coincide com `excesso` numa janela contígua `[n₀, n₀ + K)`, e toda a linha `D < K` de `w`
em `[n₀, n₀ + K - D)` vale `≤ 1`, então toda entrada de profundidade `≥ D` no subtriângulo dos primos
reais sobre `[n₀, n₀ + K)` vale `≤ 1`. -/
theorem ponte_palavra_circular_caixa (w : ℕ → ℕ) (n₀ K D : ℕ) (hDK : D < K)
    (hmatch : ∀ j < K, excesso (n₀ + j) = w (n₀ + j))
    (hcolapso : ∀ h < K - D, E w D (n₀ + h) ≤ 1) :
    ∀ i j, NoTriangulo D n₀ (K - D) i j → E excesso i j ≤ 1 := by
  apply heranca_le excesso D n₀ (K - D) 1
  intro h hh
  have hloc := E_local w excesso D (n₀ + h) (fun t ht => by
    have := hmatch (h + t) (by omega)
    rwa [show n₀ + (h + t) = n₀ + h + t by omega] at this)
  rw [hloc]
  exact hcolapso h hh

/-! ## 4. Equivalência exata na caixa completa `(N, N²]` (zero semiprimos, zero `+2`) -/

/-- Um inteiro `a` em `(N, N²]` coprimo com `primorial N` é necessariamente primo. -/
theorem coprimo_primorial_primo {N a : ℕ} (ha1 : N < a) (ha2 : a ≤ N ^ 2)
    (hcop : Nat.Coprime a (primorial N)) : a.Prime := by
  by_contra hnp
  have hN2 : 2 ≤ N := by nlinarith
  have ha_ge2 : 2 ≤ a := by omega
  have hmf_p : (Nat.minFac a).Prime := Nat.minFac_prime (by omega)
  have hmf_dvd : Nat.minFac a ∣ a := Nat.minFac_dvd a
  have hmf_sq : (Nat.minFac a) ^ 2 ≤ a := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_le_N : Nat.minFac a ≤ N := by
    by_contra hgt
    have h1 : N + 1 ≤ Nat.minFac a := by omega
    have h2 : (N + 1) ^ 2 ≤ (Nat.minFac a) ^ 2 := Nat.pow_le_pow_left h1 2
    nlinarith
  have hmf_dvd_P : Nat.minFac a ∣ primorial N := by
    unfold primorial
    apply Finset.dvd_prod_of_mem
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hmf_p⟩
  exact Nat.not_coprime_of_dvd_of_dvd hmf_p.one_lt hmf_dvd hmf_dvd_P hcop

/-- **Equivalência exata na caixa completa `B_N`** (sem semiprimos e sem `+2`): para `3 ≤ N` e
`N + 1 < m < N² - 1`, tem-se `m² - 1 ∈ U_N` (isto é, `Coprime (m² - 1) (primorial N)`) se e somente
se `m - 1` e `m + 1` são ambos primos (exatos, na caixa `(N, N²]`). -/
theorem caixa_completa_equivalencia {N m : ℕ} (hN : 3 ≤ N) (hm1 : N + 1 < m) (hm2 : m < N ^ 2 - 1) :
    Nat.Coprime (m ^ 2 - 1) (primorial N) ↔ (m - 1).Prime ∧ (m + 1).Prime := by
  have hfac : m ^ 2 - 1 = (m - 1) * (m + 1) := by
    have : (m - 1) * (m + 1) + 1 = m ^ 2 := by
      zify [show 1 ≤ m by omega]; ring
    omega
  rw [hfac, Nat.coprime_mul_iff_left]
  constructor
  · rintro ⟨hc1, hc2⟩
    exact ⟨coprimo_primorial_primo (by omega) (by omega) hc1,
           coprimo_primorial_primo (by omega) (by omega) hc2⟩
  · rintro ⟨hp1, hp2⟩
    have hcop_prime : ∀ p : ℕ, p.Prime → N < p → Nat.Coprime p (primorial N) := by
      intro p hp hNp
      unfold primorial
      apply Nat.Coprime.prod_right
      intro q hq
      rw [Finset.mem_filter, Finset.mem_range] at hq
      exact (Nat.coprime_primes hp hq.2).2 (by omega)
    exact ⟨hcop_prime (m - 1) hp1 (by omega), hcop_prime (m + 1) hp2 (by omega)⟩

end GilbreathCHT

#print axioms GilbreathCHT.B5_prof1_div
#print axioms GilbreathCHT.B6_prof1_topo
#print axioms GilbreathCHT.B7_prof2_zeros
#print axioms GilbreathCHT.E_invariante_shift
#print axioms GilbreathCHT.dif_invariante_sinal
#print axioms GilbreathCHT.ponte_palavra_circular_caixa
#print axioms GilbreathCHT.caixa_completa_equivalencia
