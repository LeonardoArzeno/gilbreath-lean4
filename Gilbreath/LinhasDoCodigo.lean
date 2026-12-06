/-
LinhasDoCodigo.lean — 06/12/2026

A contagem por volta dos pares de unidades à distância 2 e o cancelamento exato do sinal na roda.

O código do crivo de nível M (posições x = 0, 1, 2, …):
* a posição x sobrevive quando x é primo com M;
* há um par no mínimo começando em x (`minimo M x`) quando x e x + 2 sobrevivem; com 2 ∣ M a posição
  x + 1 não sobrevive (`minimo_sao_vizinhos`), então o par no mínimo é um par de vizinhos;
* `Z M x` = número de pares no mínimo começando antes de x; `sinal M x = (−1)^(Z M x)`: o sinal troca a
  cada par no mínimo (a troca cai no meio do par, onde o valor do par é 0).

Teoremas do arquivo:
* `minimos_mul`            : M, N coprimos ⇒ a contagem de pares no mínimo em ZMod (M·N) é o produto das
                             contagens em ZMod M e ZMod N (Teorema Chinês do Resto).
* `minimos_primo`          : p primo ⇒ a contagem em ZMod p é 1 se p = 2 e p − 2 se p ≠ 2.
* `contagem_por_volta`     : S conjunto de primos ⇒ a contagem em ZMod (∏ S) é ∏_{p ∈ S} (1 se p = 2, senão p − 2).
* `contagem_impar`         : esse produto é ímpar.
* `Z_uma_volta`            : Z M M (pares no mínimo nas posições 0, …, M − 1) = a contagem em ZMod M.
* `contagem_nas_posicoes`  : no nível primorial n (2·3·5·…·p, p ≤ n): Z M M = ∏ (1 se p = 2, senão p − 2).
* `contagem_no_primorial`  : esse número é ímpar.
* `Z_volta`                : Z M (M + x) = Z M M + Z M x.
* `sinal_inverte`          : Z M M ímpar ⇒ sinal M (M + x) = − sinal M x.
* `sinal_repete`           : Z M M par ⇒ sinal M (M + x) = sinal M x.
* `cancelamento`           : s (M + x) = − s x e ω^M = 1 ⇒ Σ_{x < 2M} s x · ω^x = 0.
* `valor_fora_das_linhas`  : v (M + x) = v x e ω^M = −1 ⇒ Σ_{x < 2M} v x · ω^x = 0.
* `linha_da_roda`          : ω = exp(2πi·j/M) ⇒ ω^M = 1 (as linhas da roda são as frequências j/M).
* `meia_linha`             : ω = exp(2πi·(2j + 1)/(2M)) ⇒ ω^M = −1.
* `cancelamento_no_codigo` : no nível primorial M, para todo valor v de período M e toda linha j/M,
                             Σ_{x < 2M} sinal M x · v x · exp(2πi·j/M)^x = 0.
* `contagem_nivel_13`      : no nível 30030 = 2·3·5·7·11·13 a contagem por volta é 1485.

O valor de cada posição (meia distância ao quadrado menos 1) é função do código, logo tem período M;
aqui ele entra como qualquer função `v` de período M.

Compilação (na raiz do projeto): `lake env lean Gilbreath/LinhasDoCodigo.lean`. Zero `sorry`.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

namespace LinhasDoCodigo

open Finset

/-! ## 1. A contagem por volta -/

/-- **Teorema Chinês do Resto**: a contagem de pares no mínimo é multiplicativa -/
theorem minimos_mul (M N : ℕ) (h : M.Coprime N) :
    Nat.card {x : ZMod (M * N) // IsUnit x ∧ IsUnit (x + 2)} =
      Nat.card {x : ZMod M // IsUnit x ∧ IsUnit (x + 2)} *
        Nat.card {x : ZMod N // IsUnit x ∧ IsUnit (x + 2)} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv (ZMod.chineseRemainder h).toEquiv ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun a : ZMod M => IsUnit a ∧ IsUnit (a + 2))
      (q := fun b : ZMod N => IsUnit b ∧ IsUnit (b + 2)))
  intro x
  set e := ZMod.chineseRemainder h
  change IsUnit x ∧ IsUnit (x + 2) ↔
    (IsUnit (e x).1 ∧ IsUnit ((e x).1 + 2)) ∧ (IsUnit (e x).2 ∧ IsUnit ((e x).2 + 2))
  have hu : ∀ y, IsUnit y ↔ IsUnit (e y) := fun y =>
    ⟨fun hy => hy.map e, fun hy => by simpa using hy.map e.symm⟩
  have h1 : IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
    rw [hu x, Prod.isUnit_iff]
  have h2 : IsUnit (x + 2) ↔ IsUnit ((e x).1 + 2) ∧ IsUnit ((e x).2 + 2) := by
    rw [hu (x + 2), map_add, map_ofNat, Prod.isUnit_iff]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_ofNat, Prod.snd_ofNat]
  rw [h1, h2]
  tauto

/-- **um mostrador primo**: p − 2 dígitos para um par no mínimo (nem 0, nem −2); o mostrador 2 deixa 1 -/
theorem minimos_primo (p : ℕ) [hp : Fact p.Prime] :
    Nat.card {x : ZMod p // IsUnit x ∧ IsUnit (x + 2)} = if p = 2 then 1 else p - 2 := by
  classical
  have hiff : ∀ x : ZMod p, (IsUnit x ∧ IsUnit (x + 2)) ↔ ¬ (x ∈ ({0, -2} : Finset (ZMod p))) := by
    intro x
    rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (by rw [h]; ring)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (by linear_combination h)⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_coe, ZMod.card]
  by_cases h2 : p = 2
  · have h20 : ((2 : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, h2]
    have hm2 : (-2 : ZMod p) = 0 := by
      push_cast at h20
      linear_combination -h20
    rw [hm2, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton, if_pos h2, h2]
  · have hne : (0 : ZMod p) ≠ -2 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at h'
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')
    rw [Finset.card_pair_eq_two_iff.2 hne, if_neg h2]

/-- **a contagem por volta**: produto, mostrador por mostrador -/
theorem contagem_por_volta (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.card {x : ZMod (∏ p ∈ S, p) // IsUnit x ∧ IsUnit (x + 2)} =
      ∏ p ∈ S, (if p = 2 then 1 else p - 2) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    haveI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.2 rfl
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, ⟨⟨0, isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩⟩⟩
  | @insert a S ha ih =>
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hpa : a.Prime := hS a (Finset.mem_insert_self a S)
    have hcop : a.Coprime (∏ p ∈ S, p) := Nat.Coprime.prod_right (fun p hp =>
      (Nat.coprime_primes hpa (hS' p hp)).2 (fun h => ha (h ▸ hp)))
    haveI : Fact a.Prime := ⟨hpa⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, minimos_mul a _ hcop, ih hS', minimos_primo a]

/-- **a contagem por volta é ímpar**: produto de ímpares -/
theorem contagem_impar (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Odd (∏ p ∈ S, (if p = 2 then 1 else p - 2)) := by
  apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
  intro p hp
  split_ifs with h2
  · exact odd_one
  · rcases (hS p hp).eq_two_or_odd with h | h
    · exact absurd h h2
    · have h3 := (hS p hp).two_le
      exact Nat.odd_iff.2 (by omega)

/-! ## 2. A contagem nas posições do código -/

/-- há um par no mínimo começando na posição x do código de nível M -/
abbrev minimo (M x : ℕ) : Prop := Nat.Coprime x M ∧ Nat.Coprime (x + 2) M

/-- com 2 ∣ M, a posição entre os dois elementos do par no mínimo não sobrevive -/
theorem minimo_sao_vizinhos (M x : ℕ) (h2 : 2 ∣ M) (h : minimo M x) : ¬ Nat.Coprime (x + 1) M := by
  intro hc
  have hx : ¬ 2 ∣ x := fun hd => Nat.not_coprime_of_dvd_of_dvd (by norm_num) hd h2 h.1
  have h2x : 2 ∣ x + 1 := by omega
  exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) h2x h2 hc

/-- número de pares no mínimo começando antes da posição x -/
def Z (M x : ℕ) : ℕ := ∑ m ∈ range x, if minimo M m then 1 else 0

theorem minimo_periodico (M m : ℕ) : minimo M (M + m) ↔ minimo M m := by
  unfold minimo
  rw [show M + m + 2 = M + (m + 2) by ring, Nat.coprime_self_add_left, Nat.coprime_self_add_left]

theorem Z_volta (M x : ℕ) : Z M (M + x) = Z M M + Z M x := by
  unfold Z
  rw [Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl (fun m _ => if_congr (minimo_periodico M m) rfl rfl)

/-- a contagem nas posições 0, …, M − 1 é a contagem em ZMod M -/
theorem Z_uma_volta (M : ℕ) [NeZero M] :
    Z M M = Nat.card {x : ZMod M // IsUnit x ∧ IsUnit (x + 2)} := by
  have hZ : Z M M = ((range M).filter (minimo M)).card := by
    unfold Z
    rw [Finset.card_filter]
  rw [hZ, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  refine
    { toFun := fun m => ⟨((m.1 : ℕ) : ZMod M), ?_⟩
      invFun := fun x => ⟨x.1.val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hm := Finset.mem_filter.1 m.2
    refine ⟨(ZMod.isUnit_iff_coprime _ M).2 hm.2.1, ?_⟩
    have h2 := (ZMod.isUnit_iff_coprime (m.1 + 2) M).2 hm.2.2
    push_cast at h2
    exact h2
  · rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt _, ?_, ?_⟩
    · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact x.2.1
    · rw [← ZMod.isUnit_iff_coprime]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact x.2.2
  · intro m
    apply Subtype.ext
    exact ZMod.val_cast_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 m.2).1)
  · intro x
    apply Subtype.ext
    exact ZMod.natCast_zmod_val x.1

/-- **a contagem por volta, nas posições do código de nível primorial** -/
theorem contagem_nas_posicoes (n : ℕ) :
    Z (primorial n) (primorial n) =
      ∏ p ∈ (range (n + 1)).filter Nat.Prime, (if p = 2 then 1 else p - 2) := by
  haveI : NeZero (primorial n) := ⟨(primorial_pos n).ne'⟩
  have hS : ∀ p ∈ (range (n + 1)).filter Nat.Prime, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  rw [Z_uma_volta]
  unfold primorial
  exact contagem_por_volta _ hS

theorem contagem_no_primorial (n : ℕ) : Odd (Z (primorial n) (primorial n)) := by
  rw [contagem_nas_posicoes]
  exact contagem_impar _ (fun p hp => (Finset.mem_filter.1 hp).2)

/-- no nível 30030 = 2·3·5·7·11·13: 1485 pares no mínimo por volta -/
theorem contagem_nivel_13 : Z (primorial 13) (primorial 13) = 1485 := by
  rw [contagem_nas_posicoes]
  decide

/-! ## 3. O sinal -/

/-- o sinal troca a cada par no mínimo -/
def sinal (M x : ℕ) : ℤ := (-1) ^ Z M x

/-- **contagem ímpar por volta: o sinal volta invertido** -/
theorem sinal_inverte (M x : ℕ) (himpar : Odd (Z M M)) : sinal M (M + x) = -sinal M x := by
  unfold sinal
  rw [Z_volta, pow_add, himpar.neg_one_pow, neg_one_mul]

/-- contagem par por volta: o sinal volta igual -/
theorem sinal_repete (M x : ℕ) (hpar : Even (Z M M)) : sinal M (M + x) = sinal M x := by
  unfold sinal
  rw [Z_volta, pow_add, hpar.neg_one_pow, one_mul]

/-! ## 4. O cancelamento -/

/-- **cancelamento**: um sinal que volta invertido tem coeficiente zero em toda frequência com ω^M = 1 -/
theorem cancelamento {R : Type*} [CommRing R] (M : ℕ) (s : ℕ → R) (hs : ∀ x, s (M + x) = -s x)
    (ω : R) (hω : ω ^ M = 1) : ∑ x ∈ range (M + M), s x * ω ^ x = 0 := by
  rw [Finset.sum_range_add]
  have h : ∑ x ∈ range M, s (M + x) * ω ^ (M + x) = -∑ x ∈ range M, s x * ω ^ x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hs x, pow_add, hω]
    ring
  rw [h, add_neg_cancel]

/-- um valor que volta igual tem coeficiente zero em toda frequência com ω^M = −1: vive só nas linhas -/
theorem valor_fora_das_linhas {R : Type*} [CommRing R] (M : ℕ) (v : ℕ → R)
    (hv : ∀ x, v (M + x) = v x) (ω : R) (hω : ω ^ M = -1) :
    ∑ x ∈ range (M + M), v x * ω ^ x = 0 := by
  rw [Finset.sum_range_add]
  have h : ∑ x ∈ range M, v (M + x) * ω ^ (M + x) = -∑ x ∈ range M, v x * ω ^ x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hv x, pow_add, hω]
    ring
  rw [h, add_neg_cancel]

/-- as linhas da roda: a frequência j/M dá ω^M = 1 -/
theorem linha_da_roda (M j : ℕ) (hM : M ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * j / M) ^ M = 1 := by
  rw [← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h : (M : ℂ) * (2 * Real.pi * Complex.I * j / M) = j * (2 * Real.pi * Complex.I) := by
    rw [mul_comm, div_mul_cancel₀ _ hM']
    ring
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

/-- as meias linhas: a frequência (2j + 1)/(2M) dá ω^M = −1 -/
theorem meia_linha (M j : ℕ) (hM : M ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * (2 * j + 1) / (2 * M)) ^ M = -1 := by
  rw [← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h : (M : ℂ) * (2 * Real.pi * Complex.I * (2 * j + 1) / (2 * M)) =
      j * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
    field_simp
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- **o cancelamento no código**: no nível primorial M, o sinal oscilante tem coeficiente zero em toda
linha da roda j/M, para todo valor de período M -/
theorem cancelamento_no_codigo (n j : ℕ) (v : ℕ → ℂ) (hv : ∀ x, v (primorial n + x) = v x) :
    ∑ x ∈ range (primorial n + primorial n),
      ((sinal (primorial n) x : ℂ) * v x) *
        Complex.exp (2 * Real.pi * Complex.I * j / primorial n) ^ x = 0 := by
  have hM : primorial n ≠ 0 := (primorial_pos n).ne'
  apply cancelamento (primorial n) (fun x => (sinal (primorial n) x : ℂ) * v x) _ _
    (linha_da_roda (primorial n) j hM)
  intro x
  show (sinal (primorial n) (primorial n + x) : ℂ) * v (primorial n + x) =
    -((sinal (primorial n) x : ℂ) * v x)
  rw [sinal_inverte _ x (contagem_no_primorial n), hv x]
  push_cast
  ring

end LinhasDoCodigo

#print axioms LinhasDoCodigo.contagem_por_volta
#print axioms LinhasDoCodigo.contagem_no_primorial
#print axioms LinhasDoCodigo.contagem_nivel_13
#print axioms LinhasDoCodigo.sinal_inverte
#print axioms LinhasDoCodigo.cancelamento
#print axioms LinhasDoCodigo.valor_fora_das_linhas
#print axioms LinhasDoCodigo.cancelamento_no_codigo
