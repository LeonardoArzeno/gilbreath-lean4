/-
DicionarioRaizMista.lean — 05/12/2026

Dicionário: o crivo e a operação ponto a ponto entre vizinhos, lidos só pela multiplicação.

Definições do arquivo:
* `tetoRaiz n`  : o inteiro logo acima (ou igual) da raiz quadrada de `n`.
* `valor a b`   : `tetoRaiz (a*b) ^ 2 - a*b` (quadrado logo acima do produto, menos o produto).

Teoremas do arquivo:
* `tetoRaiz_spec`, `tetoRaiz_unico`       : caracterização de `tetoRaiz`.
* `tetoRaiz_centro`, `valor_centro`       : para `k*k + 1 < 2*(a+k)`, `tetoRaiz (a*(a+2k)) = a+k` e `valor a (a+2k) = k^2`.
* `media_k_vezes_mista`                   : nesse caso `a ∣ tetoRaiz − k` e `a+2k ∣ tetoRaiz + k` (em ℤ).
* `fusao`                                 : três elementos seguidos com meias distâncias `k₁`, `k₂`: os valores são
                                            `k₁^2`, `k₂^2` e, tirando o do meio, `(k₁+k₂)^2`.
* `valor_um_sse_raiz_de_um`               : para `4 < a*b`: `valor a b = 1 ↔ tetoRaiz (a*b) ^ 2 % (a*b) = 1`.
* `raiz_mista_da_valor_um`                : para `4 < a*b`: se `a ∣ tetoRaiz − 1` e `b ∣ tetoRaiz + 1`, então `valor a b = 1`.
* `nucleo`                                : `a < b` primos com `valor a b = 1`: `tetoRaiz (a*b) = a+1` e `b = a+2`.
* `valor_um_sse_raiz_mista`               : `a < b` primos: `valor a b = 1 ↔ a ∣ tetoRaiz − 1 ∧ b ∣ tetoRaiz + 1`.
* `raiz_nao_trivial`                      : `a < b` primos com `valor a b = 1`: `a*b ∤ tetoRaiz − 1` e `a*b ∤ tetoRaiz + 1`.
* `raizes_de_um_primo`, `quatro_raizes_de_um` : módulo um primo ímpar há 2 raízes quadradas de 1; módulo o produto de dois
                                            primos ímpares distintos há 4.
* `ponte`                                 : `a < b` primos: `valor a b = 1 ↔ b = a + 2` (ligação com os arquivos anteriores).
* `infinitos_sse`                         : infinitos primos `p` com `p+2` primo ↔ infinitos pares de primos `a < b` com
                                            `valor a b = 1`.

Compila sozinho, na raiz do projeto: `lake env lean Complementos/DicionarioRaizMista.lean`; zero `sorry`.
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Ring.Commute

namespace DicionarioRaizMista

/-- o inteiro logo acima (ou igual) da raiz quadrada de `n` -/
def tetoRaiz (n : ℕ) : ℕ := if Nat.sqrt n * Nat.sqrt n = n then Nat.sqrt n else Nat.sqrt n + 1

/-- a operação ponto a ponto: quadrado logo acima do produto, menos o produto -/
def valor (a b : ℕ) : ℕ := tetoRaiz (a * b) ^ 2 - a * b

theorem tetoRaiz_spec {n : ℕ} (hn : 0 < n) :
    ∃ j, tetoRaiz n = j + 1 ∧ j * j < n ∧ n ≤ (j + 1) * (j + 1) := by
  have hs1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hs2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  by_cases hq : Nat.sqrt n * Nat.sqrt n = n
  · have hpos : 0 < Nat.sqrt n := by
      rcases Nat.eq_zero_or_pos (Nat.sqrt n) with h | h
      · rw [h] at hq; omega
      · exact h
    obtain ⟨j, hj⟩ : ∃ j, Nat.sqrt n = j + 1 := ⟨Nat.sqrt n - 1, by omega⟩
    refine ⟨j, ?_, ?_, ?_⟩
    · unfold tetoRaiz; rw [if_pos hq]; exact hj
    · rw [hj] at hq; nlinarith
    · rw [hj] at hq; exact le_of_eq hq.symm
  · refine ⟨Nat.sqrt n, ?_, ?_, le_of_lt hs2⟩
    · unfold tetoRaiz; rw [if_neg hq]
    · exact lt_of_le_of_ne hs1 hq

theorem tetoRaiz_unico {n j : ℕ} (h1 : j * j < n) (h2 : n ≤ (j + 1) * (j + 1)) : tetoRaiz n = j + 1 := by
  obtain ⟨i, hi, hi1, hi2⟩ := tetoRaiz_spec (n := n) (by omega)
  rw [hi]
  have hij : i ≤ j := by
    by_contra h
    have h' : j + 1 ≤ i := by omega
    have : (j + 1) * (j + 1) ≤ i * i := Nat.mul_le_mul h' h'
    omega
  have hji : j ≤ i := by
    by_contra h
    have h' : i + 1 ≤ j := by omega
    have : (i + 1) * (i + 1) ≤ j * j := Nat.mul_le_mul h' h'
    omega
  omega

theorem tetoRaiz_centro {a k : ℕ} (h : k * k + 1 < 2 * (a + k)) : tetoRaiz (a * (a + 2 * k)) = a + k := by
  obtain ⟨j, hj⟩ : ∃ j, a + k = j + 1 := ⟨a + k - 1, by omega⟩
  have e : a * (a + 2 * k) + k * k = (j + 1) * (j + 1) := by rw [← hj]; ring
  rw [hj]
  apply tetoRaiz_unico
  · nlinarith
  · nlinarith

theorem valor_centro {a k : ℕ} (h : k * k + 1 < 2 * (a + k)) : valor a (a + 2 * k) = k ^ 2 := by
  unfold valor
  rw [tetoRaiz_centro h]
  apply Nat.sub_eq_of_eq_add
  ring

/-- o inteiro logo acima da média geométrica é `k` de um lado e `−k` do outro -/
theorem media_k_vezes_mista {a k : ℕ} (h : k * k + 1 < 2 * (a + k)) :
    (a : ℤ) ∣ (tetoRaiz (a * (a + 2 * k)) : ℤ) - k ∧
    ((a + 2 * k : ℕ) : ℤ) ∣ (tetoRaiz (a * (a + 2 * k)) : ℤ) + k := by
  rw [tetoRaiz_centro h]
  exact ⟨⟨1, by push_cast; ring⟩, ⟨1, by push_cast; ring⟩⟩

/-- a fusão: tirando o elemento do meio, os valores `k₁²` e `k₂²` viram `(k₁+k₂)²` -/
theorem fusao {a k₁ k₂ : ℕ} (h1 : 0 < k₁) (h2 : 0 < k₂)
    (h : (k₁ + k₂) * (k₁ + k₂) + 1 < 2 * (a + (k₁ + k₂))) :
    valor a (a + 2 * k₁) = k₁ ^ 2 ∧ valor (a + 2 * k₁) (a + 2 * k₁ + 2 * k₂) = k₂ ^ 2 ∧
    valor a (a + 2 * (k₁ + k₂)) = (k₁ + k₂) ^ 2 := by
  refine ⟨valor_centro ?_, valor_centro ?_, valor_centro h⟩
  · nlinarith [Nat.mul_le_mul h1 h2, Nat.mul_le_mul h2 h2]
  · nlinarith [Nat.mul_le_mul h1 h2, Nat.mul_le_mul h1 h1]

/-- fatos de tamanho sobre `tetoRaiz n` quando `4 < n` -/
theorem tetoRaiz_tamanho {n : ℕ} (hn : 4 < n) :
    ∃ j, tetoRaiz n = j + 1 ∧ j * j < n ∧ n ≤ (j + 1) * (j + 1) ∧ (j + 1) * (j + 1) < 2 * n ∧ 1 ≤ j := by
  obtain ⟨j, hj, h1, h2⟩ := tetoRaiz_spec (n := n) (by omega)
  refine ⟨j, hj, h1, h2, ?_, ?_⟩
  · rcases Nat.lt_or_ge j 2 with h | h
    · interval_cases j <;> omega
    · nlinarith
  · rcases Nat.eq_zero_or_pos j with h | h
    · rw [h] at h2; omega
    · exact h

theorem valor_um_sse_raiz_de_um {a b : ℕ} (hab : 4 < a * b) :
    valor a b = 1 ↔ tetoRaiz (a * b) ^ 2 % (a * b) = 1 := by
  obtain ⟨j, hj, h1, h2, h3, _⟩ := tetoRaiz_tamanho hab
  unfold valor
  rw [hj, pow_two]
  generalize (j + 1) * (j + 1) = T at *
  generalize a * b = n at *
  have hT : T = n + (T - n) := by omega
  constructor
  · intro hv
    rw [hT, hv, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  · intro hm
    rw [hT, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hm
    exact hm

theorem raiz_mista_da_valor_um {a b : ℕ} (hab : 4 < a * b)
    (ha : a ∣ tetoRaiz (a * b) - 1) (hb : b ∣ tetoRaiz (a * b) + 1) : valor a b = 1 := by
  obtain ⟨j, hj, h1, h2, h3, hj1⟩ := tetoRaiz_tamanho hab
  unfold valor
  rw [hj] at ha hb ⊢
  obtain ⟨s, hs⟩ := ha
  obtain ⟨u, hu⟩ := hb
  have hjs : j = a * s := by omega
  have hprod : j * (j + 2) = a * b * (s * u) := by
    have : j + 2 = b * u := by omega
    rw [this]; nth_rewrite 1 [hjs]; ring
  have hsu : s * u = 1 := by
    have hpos : 0 < s * u := by
      rcases Nat.eq_zero_or_pos (s * u) with h | h
      · rw [h] at hprod; nlinarith
      · exact h
    have hlt : a * b * (s * u) < a * b * 2 := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  rw [hsu, mul_one] at hprod
  apply Nat.sub_eq_of_eq_add
  rw [← hprod]; ring

theorem nucleo {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) (hv : valor a b = 1) :
    tetoRaiz (a * b) = a + 1 ∧ b = a + 2 := by
  have ha2 := ha.two_le
  have hn : 4 < a * b := by nlinarith
  obtain ⟨j, hj, h1, h2, h3, hj1⟩ := tetoRaiz_tamanho hn
  unfold valor at hv
  rw [hj] at hv ⊢
  have hprod : j * (j + 2) = a * b := by
    have h4 : (j + 1) ^ 2 = j * (j + 2) + 1 := by ring
    have h5 : a * b ≤ (j + 1) ^ 2 := by rw [pow_two]; exact h2
    omega
  have hbd : b ∣ j * (j + 2) := by rw [hprod]; exact Dvd.intro_left a rfl
  have had : a ∣ j * (j + 2) := by rw [hprod]; exact Dvd.intro b rfl
  have hb2 : b ∣ j + 2 := by
    rcases (Nat.Prime.dvd_mul hb).1 hbd with h | h
    · exfalso
      have hle : b ≤ j := Nat.le_of_dvd hj1 h
      have : b * b ≤ j * j := Nat.mul_le_mul hle hle
      have : a * b < b * b := by nlinarith
      omega
    · exact h
  have ha1 : a ∣ j := by
    rcases (Nat.Prime.dvd_mul ha).1 had with h | h
    · exact h
    · exfalso
      have hcop : Nat.Coprime a b := (Nat.coprime_primes ha hb).2 (ne_of_lt hab)
      have hdvd : a * b ∣ j + 2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h hb2
      have hle : a * b ≤ j + 2 := Nat.le_of_dvd (by omega) hdvd
      nlinarith
  obtain ⟨s, hs⟩ := ha1
  obtain ⟨u, hu⟩ := hb2
  have hsu : s * u = 1 := by
    have h6 : a * b * (s * u) = a * b * 1 := by
      rw [mul_one]
      calc a * b * (s * u) = (a * s) * (b * u) := by ring
        _ = j * (j + 2) := by rw [← hs, ← hu]
        _ = a * b := hprod
    exact Nat.eq_of_mul_eq_mul_left (by omega) h6
  have hs1 : s = 1 := Nat.eq_one_of_mul_eq_one_right hsu
  have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_left hsu
  rw [hs1, mul_one] at hs
  rw [hu1, mul_one] at hu
  omega

theorem valor_um_sse_raiz_mista {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) :
    valor a b = 1 ↔ a ∣ tetoRaiz (a * b) - 1 ∧ b ∣ tetoRaiz (a * b) + 1 := by
  have ha2 := ha.two_le
  constructor
  · intro hv
    obtain ⟨ht, hb2⟩ := nucleo ha hb hab hv
    rw [ht]
    exact ⟨⟨1, by omega⟩, ⟨1, by omega⟩⟩
  · rintro ⟨h1, h2⟩
    exact raiz_mista_da_valor_um (by nlinarith) h1 h2

theorem raiz_nao_trivial {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) (hv : valor a b = 1) :
    ¬ a * b ∣ tetoRaiz (a * b) - 1 ∧ ¬ a * b ∣ tetoRaiz (a * b) + 1 := by
  have ha2 := ha.two_le
  obtain ⟨ht, hb2⟩ := nucleo ha hb hab hv
  rw [ht]
  constructor
  · intro h
    have hle : a * b ≤ a + 1 - 1 := Nat.le_of_dvd (by omega) h
    have h3 : a * 3 ≤ a * b := Nat.mul_le_mul_left a (by omega)
    omega
  · intro h
    have hle : a * b ≤ a + 1 + 1 := Nat.le_of_dvd (by omega) h
    have h3 : a * 3 ≤ a * b := Nat.mul_le_mul_left a (by omega)
    omega

theorem raizes_de_um_primo (p : ℕ) [Fact p.Prime] [Fact (2 < p)] :
    (Finset.univ.filter (fun x : ZMod p => x ^ 2 = 1)).card = 2 := by
  have h : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = 1)) = {1, -1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [pow_two]
    exact mul_self_eq_one_iff
  rw [h]
  exact Finset.card_pair (ZMod.neg_one_ne_one (n := p)).symm

theorem quatro_raizes_de_um {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (ha2 : 2 < a) (hb2 : 2 < b) (hne : a ≠ b)
    [NeZero (a * b)] : (Finset.univ.filter (fun x : ZMod (a * b) => x ^ 2 = 1)).card = 4 := by
  haveI : Fact a.Prime := ⟨ha⟩
  haveI : Fact b.Prime := ⟨hb⟩
  haveI : Fact (2 < a) := ⟨ha2⟩
  haveI : Fact (2 < b) := ⟨hb2⟩
  have hcop : Nat.Coprime a b := (Nat.coprime_primes ha hb).2 hne
  have hprod : (Finset.univ.filter (fun y : ZMod a × ZMod b => y ^ 2 = 1))
      = (Finset.univ.filter (fun x : ZMod a => x ^ 2 = 1)) ×ˢ (Finset.univ.filter (fun x : ZMod b => x ^ 2 = 1)) := by
    ext ⟨x, y⟩
    simp [Prod.ext_iff]
  have hcard : (Finset.univ.filter (fun x : ZMod (a * b) => x ^ 2 = 1)).card
      = (Finset.univ.filter (fun y : ZMod a × ZMod b => y ^ 2 = 1)).card := by
    apply Finset.card_bij (fun x _ => ZMod.chineseRemainder hcop x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← map_pow, hx, map_one]
    · intro x _ y _ h
      exact (ZMod.chineseRemainder hcop).injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(ZMod.chineseRemainder hcop).symm y, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← map_pow, hy, map_one]
  rw [hcard, hprod, Finset.card_product, raizes_de_um_primo, raizes_de_um_primo]

/-- ligação com os arquivos anteriores -/
theorem ponte {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) : valor a b = 1 ↔ b = a + 2 := by
  have ha2 := ha.two_le
  constructor
  · intro hv
    exact (nucleo ha hb hab hv).2
  · intro h
    have := valor_centro (a := a) (k := 1) (by omega)
    rw [h]
    simpa using this

theorem infinitos_sse :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite ↔
    {q : ℕ × ℕ | q.1.Prime ∧ q.2.Prime ∧ q.1 < q.2 ∧ valor q.1 q.2 = 1}.Infinite := by
  have him : {q : ℕ × ℕ | q.1.Prime ∧ q.2.Prime ∧ q.1 < q.2 ∧ valor q.1 q.2 = 1}
      = (fun p : ℕ => (p, p + 2)) '' {p : ℕ | p.Prime ∧ (p + 2).Prime} := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨ha, hb, hab, hv⟩
      have hb2 : b = a + 2 := (ponte ha hb hab).1 hv
      subst hb2
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hp2⟩, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hp, hp2, by simp, (ponte hp hp2 (by simp)).2 rfl⟩
  rw [him]
  exact (Set.infinite_image_iff (fun x _ y _ h => (Prod.mk.inj h).1)).symm

end DicionarioRaizMista

#print axioms DicionarioRaizMista.infinitos_sse
#print axioms DicionarioRaizMista.quatro_raizes_de_um
#print axioms DicionarioRaizMista.valor_um_sse_raiz_mista
#print axioms DicionarioRaizMista.fusao
