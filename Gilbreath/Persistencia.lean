/-
Persistencia.lean — 06/12/2026

Pergunta: uma adulteração na contagem em algum nível, que depois volta ao normal, deixa marca para
sempre no triângulo das diferenças? Há uma indução possível?

Duas linhas de cima `e` (a real) e `e'` (a adulterada) que só diferem na posição `m`; fora dela são iguais
(a volta ao normal). A indução é na profundidade `i` do triângulo das diferenças `E`.

Teoremas do arquivo:
* `E_local`            : a casa `(i, n)` só depende das entradas `n, …, n + i` da linha de cima.
* `E_abaixo`           : `E e (j + i) n = E (E e j) i n`: abaixo da linha `j`, o triângulo é o dessa linha.
* `borda_direita`      : se a adulteração é de 1 (`e' m = e m ± 1`), em toda profundidade `i` a casa `(i, m)`
                         difere da real de exatamente 1.
* `borda_esquerda`     : o mesmo para as casas `(i, n)` com `n + i = m`.
* `paridade`           : `E e i n ≡ Σ_j C(i, j) · e (n + j)` (mód 2) (Lema 3.10 de Chase–Hunter–Tao).
* `cone_de_sierpinski` : se `e' m + e m` é ímpar, para `n ≤ m ≤ n + i`:
                         `E e' i n + E e i n ≡ C(i, m − n)` (mód 2).
* `cura_no_meio`       : linhas (0, 1, 0) e (0, 2, 0): a casa (2, 0) é a mesma nas duas.

Compilação: `TeoremaInverso.olean` em `.lake/build/lib/lean/Gilbreath/`, depois
`lake env lean Gilbreath/Persistencia.lean` (ver `compila.txt`). Zero `sorry`.
-/
import Gilbreath.TeoremaInverso

namespace TeoremaInverso

open Finset

/-- a casa `(i, n)` só depende das entradas `n, …, n + i` -/
theorem E_local (e e' : ℕ → ℕ) :
    ∀ i n, (∀ j ≤ i, e' (n + j) = e (n + j)) → E e' i n = E e i n := by
  intro i
  induction i with
  | zero =>
    intro n h
    simpa using h 0 (le_refl 0)
  | succ i ih =>
    intro n h
    rw [E_succ, E_succ, ih n (fun j hj => h j (by omega)),
      ih (n + 1) (fun j hj => by
        have h' := h (j + 1) (by omega)
        rwa [show n + (j + 1) = n + 1 + j by omega] at h')]

/-- o triângulo abaixo da linha `j` é o triângulo dessa linha: uma adulteração feita na profundidade `j`
se propaga como uma adulteração da linha de cima -/
theorem E_abaixo (e : ℕ → ℕ) (j : ℕ) : ∀ i n, E e (j + i) n = E (E e j) i n := by
  intro i
  induction i with
  | zero =>
    intro n
    simp
  | succ i ih =>
    intro n
    rw [show j + (i + 1) = j + i + 1 by omega, E_succ, E_succ, ih n, ih (n + 1)]

/-- mudar a entrada da esquerda de 1 muda a diferença absoluta de exatamente 1 -/
theorem dif_um_esq (a a' b : ℕ) (h : a' = a + 1 ∨ a = a' + 1) :
    dif a' b = dif a b + 1 ∨ dif a b = dif a' b + 1 := by
  unfold dif
  omega

/-- mudar a entrada da direita de 1 muda a diferença absoluta de exatamente 1 -/
theorem dif_um_dir (a b b' : ℕ) (h : b' = b + 1 ∨ b = b' + 1) :
    dif a b' = dif a b + 1 ∨ dif a b = dif a b' + 1 := by
  unfold dif
  omega

/-- **borda direita do cone**: a adulteração é a primeira entrada da janela da casa `(i, m)` -/
theorem borda_direita (e e' : ℕ → ℕ) (m : ℕ) (hm : e' m = e m + 1 ∨ e m = e' m + 1)
    (hfora : ∀ j, j ≠ m → e' j = e j) :
    ∀ i, E e' i m = E e i m + 1 ∨ E e i m = E e' i m + 1 := by
  intro i
  induction i with
  | zero => simpa using hm
  | succ i ih =>
    rw [E_succ, E_succ, E_local e e' i (m + 1) (fun j _ => hfora (m + 1 + j) (by omega))]
    exact dif_um_esq _ _ _ ih

/-- **borda esquerda do cone**: a adulteração é a última entrada da janela da casa `(i, n)`, `n + i = m` -/
theorem borda_esquerda (e e' : ℕ → ℕ) (m : ℕ) (hm : e' m = e m + 1 ∨ e m = e' m + 1)
    (hfora : ∀ j, j ≠ m → e' j = e j) :
    ∀ i n, n + i = m → (E e' i n = E e i n + 1 ∨ E e i n = E e' i n + 1) := by
  intro i
  induction i with
  | zero =>
    intro n hn
    subst hn
    simpa using hm
  | succ i ih =>
    intro n hn
    rw [E_succ, E_succ, E_local e e' i n (fun j hj => hfora (n + j) (by omega))]
    exact dif_um_dir _ _ _ (ih (n + 1) (by omega))

theorem dif_mod_dois (a b : ℕ) : dif a b % 2 = (a + b) % 2 := by
  unfold dif
  omega

/-- **paridade**: a casa `(i, n)` tem a paridade da soma de Pascal da janela -/
theorem paridade (e : ℕ → ℕ) :
    ∀ i n, E e i n % 2 = (∑ j ∈ range (i + 1), i.choose j * e (n + j)) % 2 := by
  intro i
  induction i with
  | zero =>
    intro n
    simp
  | succ i ih =>
    intro n
    have hp := pascal i (fun j => e (n + j))
    have hB : ∑ j ∈ range (i + 1), i.choose j * e (n + 1 + j) =
        ∑ j ∈ range (i + 1), i.choose j * e (n + (j + 1)) :=
      sum_congr rfl (fun j _ => by rw [show n + 1 + j = n + (j + 1) by omega])
    rw [E_succ, dif_mod_dois, Nat.add_mod, ih n, ih (n + 1), ← Nat.add_mod, hB, ← hp]

/-- **o cone de Sierpinski**: uma adulteração ímpar na posição `m` fica marcada, em toda profundidade `i`,
exatamente nas casas `(i, n)` em que `C(i, m − n)` é ímpar -/
theorem cone_de_sierpinski (e e' : ℕ → ℕ) (m : ℕ) (himpar : (e' m + e m) % 2 = 1)
    (hfora : ∀ j, j ≠ m → e' j = e j) (i n : ℕ) (h1 : n ≤ m) (h2 : m ≤ n + i) :
    (E e' i n + E e i n) % 2 = i.choose (m - n) % 2 := by
  rw [Nat.add_mod, paridade e' i n, paridade e i n, ← Nat.add_mod, ← sum_add_distrib]
  have hmem : m - n ∈ range (i + 1) := mem_range.2 (by omega)
  rw [← add_sum_erase _ _ hmem]
  have hresto : ∑ j ∈ (range (i + 1)).erase (m - n),
      (i.choose j * e' (n + j) + i.choose j * e (n + j)) =
      2 * ∑ j ∈ (range (i + 1)).erase (m - n), i.choose j * e (n + j) := by
    rw [mul_sum]
    refine sum_congr rfl (fun j hj => ?_)
    have hj' : j ≠ m - n := ne_of_mem_erase hj
    rw [hfora (n + j) (by omega)]
    ring
  rw [hresto, show n + (m - n) = m by omega]
  have hfat : i.choose (m - n) * e' m + i.choose (m - n) * e m = i.choose (m - n) * (e' m + e m) := by
    ring
  rw [hfat, Nat.add_mul_mod_self_left, Nat.mul_mod, himpar, mul_one, Nat.mod_mod]

/-- **no meio do cone a adulteração pode sumir**: (0, 1, 0) e (0, 2, 0) dão a mesma casa (2, 0) -/
theorem cura_no_meio :
    E (fun j => if j = 1 then 1 else 0) 2 0 = E (fun j => if j = 1 then 2 else 0) 2 0 := by
  decide

end TeoremaInverso

#print axioms TeoremaInverso.borda_direita
#print axioms TeoremaInverso.borda_esquerda
#print axioms TeoremaInverso.cone_de_sierpinski
#print axioms TeoremaInverso.cura_no_meio
