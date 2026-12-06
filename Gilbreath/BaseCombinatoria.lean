/-
BaseCombinatoria.lean — Seção 3 de Chase–Hunter–Tao (arXiv:2607.08712)

Formalização em Lean 4 da base combinatória do triângulo de diferenças (indexação em 0):
* `NoTriangulo i₀ j₀ len₀ i j` : posição `(i, j)` pertence ao triângulo de topo `(i₀, j₀) + [len₀]`.
* `heranca_le`                 : Lemma 3.7(ii) — topo ≤ d ⇒ triângulo inteiro ≤ d.
* `heranca_zero_d`             : Lemma 3.7(iii) — topo em {0, d} ⇒ triângulo inteiro em {0, d}.
* `parentesco`                 : Lemma 3.8 — o pai de um bloco {0, d} que atinge d é {0, d}, ou {a, a+d}
                                 (0 < a < d), ou atinge ≥ 2d.
* `parentesco_sobe`            : corolário usado nas torres e na Seção 5.
* `DoisSeparado`, `separacao_dir`, `separacao_esq` : Lemma 3.11 — pré-imagem de conjunto 2-separado.
* `Torre`, `torre_atingida`    : Definição 3.12 — torre de complexidade D num triângulo.
* `torre_soma_comprimentos`    : soma dos comprimentos dos triângulos da torre = len₀.
* `existe_torre_atingida`      : Lemma 3.13 — fundo > 1 num triângulo {0, …, D} ⇒ existe torre atingida.
* `torre_sombra_grande`        : Lemma 3.14 — todo ponto do topo tem mesma posição esquerda ou direita
                                 que algum ponto da torre.

Zero `sorry`, apenas axiomas padrão.
-/
import Gilbreath.TeoremaInverso
import Gilbreath.Persistencia
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace GilbreathCHT

open Finset TeoremaInverso

/-! ## 1. Triângulos e Herança (Lemma 3.7) -/

/-- A posição `(i, j)` pertence ao triângulo `∇^I` cujo topo é o bloco `(i₀, j₀) + [len₀]`. -/
def NoTriangulo (i₀ j₀ len₀ i j : ℕ) : Prop :=
  i₀ ≤ i ∧ j₀ ≤ j ∧ j + i < j₀ + i₀ + len₀

theorem noTriangulo_topo {i₀ j₀ len₀ h : ℕ} (hh : h < len₀) :
    NoTriangulo i₀ j₀ len₀ i₀ (j₀ + h) := by
  unfold NoTriangulo; omega

theorem noTriangulo_fundo {i₀ j₀ len₀ : ℕ} (hlen : 1 ≤ len₀) :
    NoTriangulo i₀ j₀ len₀ (i₀ + len₀ - 1) j₀ := by
  unfold NoTriangulo; omega

theorem dif_le_of_le {a b d : ℕ} (ha : a ≤ d) (hb : b ≤ d) : dif a b ≤ d := by
  unfold dif; omega

/-- **Lemma 3.7(ii)** (Herança de `{0, …, d}`): topo `≤ d` implica todo o triângulo `≤ d`. -/
theorem heranca_le (e : ℕ → ℕ) (i₀ j₀ len₀ d : ℕ)
    (htopo : ∀ h < len₀, E e i₀ (j₀ + h) ≤ d) :
    ∀ i j, NoTriangulo i₀ j₀ len₀ i j → E e i j ≤ d := by
  have haux : ∀ t, ∀ j, j₀ ≤ j → j + (i₀ + t) < j₀ + i₀ + len₀ → E e (i₀ + t) j ≤ d := by
    intro t
    induction t with
    | zero =>
      intro j hj1 hj2
      rw [add_zero]
      have h := htopo (j - j₀) (by omega)
      rwa [show j₀ + (j - j₀) = j by omega] at h
    | succ t ih =>
      intro j hj1 hj2
      rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega, E_succ]
      exact dif_le_of_le (ih j hj1 (by omega)) (ih (j + 1) (by omega) (by omega))
  intro i j ⟨hi, hj1, hj2⟩
  have h := haux (i - i₀) j hj1 (by omega)
  rwa [show i₀ + (i - i₀) = i by omega] at h

/-- **Lemma 3.7(iii)** (Herança de `{0, d}`): topo em `{0, d}` implica todo o triângulo em `{0, d}`. -/
theorem heranca_zero_d (e : ℕ → ℕ) (i₀ j₀ len₀ d : ℕ)
    (htopo : ∀ h < len₀, E e i₀ (j₀ + h) = 0 ∨ E e i₀ (j₀ + h) = d) :
    ∀ i j, NoTriangulo i₀ j₀ len₀ i j → E e i j = 0 ∨ E e i j = d := by
  intro i j ⟨hi, hj1, hj2⟩
  have h1 : i = i₀ + (i - i₀) := by omega
  rw [h1, E_abaixo]
  apply E_zero_ou_d (E e i₀) d (i - i₀) j
  intro h hh
  have h2 := htopo (j + h - j₀) (by omega)
  rwa [show j₀ + (j + h - j₀) = j + h by omega] at h2

/-! ## 2. Parentesco (Lemma 3.8) -/

theorem mod_eq_of_dif_zero_or_d {x y d : ℕ} (hd : 1 ≤ d) (h : dif x y = 0 ∨ dif x y = d) :
    x % d = y % d := by
  unfold dif at h
  rcases h with h | h
  · have : x = y := by omega
    rw [this]
  · rcases le_total x y with hxy | hyx
    · have : y = x + d := by omega
      rw [this, Nat.add_mod_right]
    · have : x = y + d := by omega
      rw [this, Nat.add_mod_right]

/-- **Lemma 3.8** (Parentesco): se um bloco `(i + 1, j, len)` é `{0, d}`-valorado (`d ≥ 1`) e atinge `d`,
então o pai `(i, j, len + 1)` satisfaz uma de três alternativas:
(i) é `{0, d}`-valorado e atinge ambos `0` e `d`;
(ii) é `{a, a + d}`-valorado para algum `0 < a < d` e atinge ambos `a` e `a + d`;
(iii) atinge algum valor `≥ 2d`. -/
theorem parentesco (e : ℕ → ℕ) (i j len d : ℕ) (hd : 1 ≤ d)
    (hzd : ∀ h < len, E e (i + 1) (j + h) = 0 ∨ E e (i + 1) (j + h) = d)
    (hat : ∃ h < len, E e (i + 1) (j + h) = d) :
    ((∀ h < len + 1, E e i (j + h) = 0 ∨ E e i (j + h) = d) ∧
      (∃ h < len + 1, E e i (j + h) = 0) ∧ (∃ h < len + 1, E e i (j + h) = d)) ∨
    (∃ a, 0 < a ∧ a < d ∧
      (∀ h < len + 1, E e i (j + h) = a ∨ E e i (j + h) = a + d) ∧
      (∃ h < len + 1, E e i (j + h) = a) ∧ (∃ h < len + 1, E e i (j + h) = a + d)) ∨
    (∃ h < len + 1, 2 * d ≤ E e i (j + h)) := by
  by_cases h2d : ∃ h < len + 1, 2 * d ≤ E e i (j + h)
  · exact Or.inr (Or.inr h2d)
  · push Not at h2d
    set a := E e i j % d
    have ha_lt : a < d := Nat.mod_lt _ (by omega)
    have hmod : ∀ h < len + 1, E e i (j + h) % d = a := by
      intro h
      induction h with
      | zero => intro _; simp [a]
      | succ h ih =>
        intro hh
        have hprev := ih (by omega)
        have hstep := hzd h (by omega)
        rw [E_succ] at hstep
        have heq := mod_eq_of_dif_zero_or_d hd hstep
        rw [show j + (h + 1) = j + h + 1 by omega]
        exact heq.symm.trans hprev
    have hvals : ∀ h < len + 1, E e i (j + h) = a ∨ E e i (j + h) = a + d := by
      intro h hh
      have hlt := h2d h hh
      have hm := hmod h hh
      have hdiv := Nat.div_add_mod (E e i (j + h)) d
      have hq : E e i (j + h) / d < 2 := Nat.div_lt_of_lt_mul (by omega)
      interval_cases (E e i (j + h) / d)
      · left; omega
      · right; omega
    obtain ⟨h₀, hh₀, hd₀⟩ := hat
    rw [E_succ] at hd₀
    have hv0 := hvals h₀ (by omega)
    have hv1 := hvals (h₀ + 1) (by omega)
    rw [show j + (h₀ + 1) = j + h₀ + 1 by omega] at hv1
    have hbot : (∃ h < len + 1, E e i (j + h) = a) ∧ (∃ h < len + 1, E e i (j + h) = a + d) := by
      unfold dif at hd₀
      rcases hv0 with hv0 | hv0 <;> rcases hv1 with hv1 | hv1
      · omega
      · exact ⟨⟨h₀, by omega, hv0⟩, ⟨h₀ + 1, by omega, by rwa [show j + (h₀ + 1) = j + h₀ + 1 by omega]⟩⟩
      · exact ⟨⟨h₀ + 1, by omega, by rwa [show j + (h₀ + 1) = j + h₀ + 1 by omega]⟩, ⟨h₀, by omega, hv0⟩⟩
      · omega
    by_cases ha0 : a = 0
    · left
      rw [ha0, zero_add] at hvals hbot
      exact ⟨hvals, hbot.1, hbot.2⟩
    · right; left
      exact ⟨a, by omega, ha_lt, hvals, hbot.1, hbot.2⟩

/-- Corolário direto do Lemma 3.8: o pai ou continua `{0, d}`-valorado (atingindo `d`), ou atinge `d' > d`. -/
theorem parentesco_sobe (e : ℕ → ℕ) (i j len d : ℕ) (hd : 1 ≤ d)
    (hzd : ∀ h < len, E e (i + 1) (j + h) = 0 ∨ E e (i + 1) (j + h) = d)
    (hat : ∃ h < len, E e (i + 1) (j + h) = d) :
    ((∀ h < len + 1, E e i (j + h) = 0 ∨ E e i (j + h) = d) ∧ (∃ h < len + 1, E e i (j + h) = d)) ∨
    (∃ h < len + 1, d < E e i (j + h)) := by
  rcases parentesco e i j len d hd hzd hat with ⟨h1, _, h3⟩ | ⟨a, ha0, _, _, _, ⟨h, hh, hval⟩⟩ | ⟨h, hh, h2d⟩
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr ⟨h, hh, by omega⟩
  · exact Or.inr ⟨h, hh, by omega⟩

/-! ## 3. Separação (Lemma 3.11) -/

/-- Um conjunto de naturais é 2-separado se não contém dois inteiros consecutivos. -/
def DoisSeparado (A : Set ℕ) : Prop :=
  ∀ m, ¬ (m ∈ A ∧ m + 1 ∈ A)

theorem doisSeparado_zero_d {d : ℕ} (hd : 2 ≤ d) : DoisSeparado {x : ℕ | x = 0 ∨ x = d} := by
  intro m ⟨h1, h2⟩
  simp only [Set.mem_setOf_eq] at h1 h2
  omega

/-- **Lemma 3.11 (lado direito)**: fixando `e` fora da posição `j + i`, os valores de `e (j + i)` que
fazem `E e i j ∈ D` (com `D` 2-separado) formam um conjunto 2-separado. -/
theorem separacao_dir (e : ℕ → ℕ) (i j : ℕ) (D : Set ℕ) (hD : DoisSeparado D) :
    DoisSeparado {v : ℕ | E (Function.update e (j + i) v) i j ∈ D} := by
  intro v ⟨h1, h2⟩
  simp only [Set.mem_setOf_eq] at h1 h2
  have hstep := borda_esquerda (Function.update e (j + i) v) (Function.update e (j + i) (v + 1)) (j + i)
    (Or.inl (by simp))
    (fun t ht => by simp [Function.update, ht])
    i j (by omega)
  rcases hstep with heq | heq
  · rw [heq] at h2
    exact hD _ ⟨h1, h2⟩
  · rw [heq] at h1
    exact hD _ ⟨h2, h1⟩

/-- **Lemma 3.11 (lado esquerdo)**: fixando `e` fora da posição `j`, os valores de `e j` que fazem
`E e i j ∈ D` (com `D` 2-separado) formam um conjunto 2-separado. -/
theorem separacao_esq (e : ℕ → ℕ) (i j : ℕ) (D : Set ℕ) (hD : DoisSeparado D) :
    DoisSeparado {v : ℕ | E (Function.update e j v) i j ∈ D} := by
  intro v ⟨h1, h2⟩
  simp only [Set.mem_setOf_eq] at h1 h2
  have hstep := borda_direita (Function.update e j v) (Function.update e j (v + 1)) j
    (Or.inl (by simp))
    (fun t ht => by simp [Function.update, ht])
    i
  rcases hstep with heq | heq
  · rw [heq] at h2
    exact hD _ ⟨h1, h2⟩
  · rw [heq] at h1
    exact hD _ ⟨h2, h1⟩

/-! ## 4. Torres (Definição 3.12, Lemma 3.13, Lemma 3.14) -/

/-- **Definição 3.12**: uma torre de complexidade `D` dentro do triângulo `∇(i₀, j₀, len₀)`. -/
structure Torre (i₀ j₀ len₀ D : ℕ) where
  k : ℕ
  hk : 1 ≤ k
  d : Fin k → ℕ
  topI : Fin k → ℕ
  topJ : Fin k → ℕ
  topL : Fin k → ℕ
  hd_ge : ∀ s, 2 ≤ d s
  hd_le : ∀ s, d s ≤ D
  hd_mono : StrictMono d
  hL_pos : ∀ s, 1 ≤ topL s
  h_in : ∀ s, i₀ ≤ topI s ∧ j₀ ≤ topJ s ∧ topJ s + topI s + topL s ≤ j₀ + i₀ + len₀
  h_base_i : topI ⟨0, hk⟩ + topL ⟨0, hk⟩ = i₀ + len₀
  h_base_j : topJ ⟨0, hk⟩ = j₀
  h_step_i : ∀ (s : ℕ) (hs : s + 1 < k),
    topI ⟨s + 1, hs⟩ + topL ⟨s + 1, hs⟩ = topI ⟨s, by omega⟩
  h_step_j : ∀ (s : ℕ) (hs : s + 1 < k),
    topJ ⟨s, by omega⟩ ≤ topJ ⟨s + 1, hs⟩ ∧
    topJ ⟨s + 1, hs⟩ ≤ topJ ⟨s, by omega⟩ + topL ⟨s, by omega⟩
  h_top : topI ⟨k - 1, by omega⟩ = i₀

/-- Uma torre é **atingida** pela linha `e` se cada triângulo `∇^{I_s}` é `{0, d_s}`-valorado
(e seu topo atinge `d_s`, o que garante que o valor não degenera). -/
def torre_atingida {i₀ j₀ len₀ D : ℕ} (e : ℕ → ℕ) (T : Torre i₀ j₀ len₀ D) : Prop :=
  ∀ s : Fin T.k,
    (∀ h < T.topL s, E e (T.topI s) (T.topJ s + h) = 0 ∨ E e (T.topI s) (T.topJ s + h) = T.d s) ∧
    (∃ h < T.topL s, E e (T.topI s) (T.topJ s + h) = T.d s)

theorem torre_triangulo_zero_d {i₀ j₀ len₀ D : ℕ} {e : ℕ → ℕ} {T : Torre i₀ j₀ len₀ D}
    (hat : torre_atingida e T) (s : Fin T.k) :
    ∀ i j, NoTriangulo (T.topI s) (T.topJ s) (T.topL s) i j → E e i j = 0 ∨ E e i j = T.d s :=
  heranca_zero_d e (T.topI s) (T.topJ s) (T.topL s) (T.d s) (hat s).1

/-- A soma dos comprimentos dos triângulos de uma torre é exatamente `len₀`. -/
theorem torre_soma_comprimentos {i₀ j₀ len₀ D : ℕ} (T : Torre i₀ j₀ len₀ D) :
    ∑ s : Fin T.k, T.topL s = len₀ := by
  let f : ℕ → ℕ := fun s => if h : s < T.k then T.topL ⟨s, h⟩ else 0
  have hsum : ∀ m (hm : m < T.k),
      (∑ s ∈ range (m + 1), f s) + T.topI ⟨m, hm⟩ = i₀ + len₀ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hb := T.h_base_i
      rw [zero_add, range_one, sum_singleton]
      have hf0 : f 0 = T.topL ⟨0, hm⟩ := dif_pos hm
      rw [hf0]
      omega
    | succ m ih =>
      intro hm
      rw [sum_range_succ]
      have hfm : f (m + 1) = T.topL ⟨m + 1, hm⟩ := dif_pos hm
      rw [hfm]
      have hprev := ih (by omega)
      have hst := T.h_step_i m hm
      omega
  have hfin : ∑ s : Fin T.k, T.topL s = ∑ s ∈ range T.k, f s := by
    rw [← Fin.sum_univ_eq_sum_range f T.k]
    refine sum_congr rfl (fun s _ => ?_)
    simp [f]
  have hk1 : T.k - 1 + 1 = T.k := by have := T.hk; omega
  have hlast := hsum (T.k - 1) (by omega)
  rw [hk1, ← hfin, T.h_top] at hlast
  omega

/-- A altura `k` da torre é limitada por `D + 1 - d 0` (e em particular `k ≤ D`). -/
theorem torre_altura_le {i₀ j₀ len₀ D : ℕ} (T : Torre i₀ j₀ len₀ D) :
    T.k + T.d ⟨0, T.hk⟩ ≤ D + 1 := by
  have hmono : ∀ (s : ℕ) (hs : s < T.k), T.d ⟨0, T.hk⟩ + s ≤ T.d ⟨s, hs⟩ := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have h1 := ih (by omega)
      have h2 : T.d ⟨s, by omega⟩ < T.d ⟨s + 1, hs⟩ := T.hd_mono (by change s < s + 1; omega)
      omega
  have hk := T.hk
  have hlast := hmono (T.k - 1) (by omega)
  have hle := T.hd_le ⟨T.k - 1, by omega⟩
  omega

/-- Subida maximal de um bloco `{0, d}` dentro de `∇(i₀, j₀, len₀)`: ou chega ao topo `i₀`,
ou para num bloco com `i₀ < i'` cujo pai atinge algum `d' > d`. -/
lemma sobe_bloco_zero_d (e : ℕ → ℕ) (i₀ j₀ len₀ d : ℕ) (hd : 1 ≤ d) :
    ∀ t i j len, i = i₀ + t → 1 ≤ len →
      j₀ ≤ j → j + i + len ≤ j₀ + i₀ + len₀ →
      (∀ h < len, E e i (j + h) = 0 ∨ E e i (j + h) = d) →
      (∃ h < len, E e i (j + h) = d) →
      ∃ i' len', i₀ ≤ i' ∧ i' ≤ i ∧ i' + len' = i + len ∧ 1 ≤ len' ∧
        (∀ h < len', E e i' (j + h) = 0 ∨ E e i' (j + h) = d) ∧
        (∃ h < len', E e i' (j + h) = d) ∧
        (i' = i₀ ∨ (i₀ < i' ∧ ∃ h < len' + 1, d < E e (i' - 1) (j + h))) := by
  intro t
  induction t with
  | zero =>
    intro i j len hi hlen hj1 hj2 hzd hat
    exact ⟨i, len, by omega, le_refl i, rfl, hlen, hzd, hat, Or.inl (by omega)⟩
  | succ t ih =>
    intro i j len hi hlen hj1 hj2 hzd hat
    have hi1 : i = (i₀ + t) + 1 := by omega
    rw [hi1] at hzd hat
    rcases parentesco_sobe e (i₀ + t) j len d hd hzd hat with ⟨hzd', hat'⟩ | ⟨h', hh', hd'⟩
    · obtain ⟨i', len', h1, h2, h3, h4, h5, h6, h7⟩ :=
        ih (i₀ + t) j (len + 1) rfl (by omega) hj1 (by omega) hzd' hat'
      exact ⟨i', len', h1, by omega, by omega, h4, h5, h6, h7⟩
    · refine ⟨i, len, by omega, le_refl i, rfl, hlen, ?_, ?_, Or.inr ⟨by omega, h', hh', ?_⟩⟩
      · rwa [hi1]
      · rwa [hi1]
      · rwa [show i - 1 = i₀ + t by omega]

/-- Construção indutiva de torre a partir de qualquer ponto interno `d ≥ 2` no fundo de um subtriângulo,
por indução em `D - d`. -/
lemma existe_torre_aux (e : ℕ → ℕ) (D : ℕ) :
    ∀ rem, ∀ i₀ j₀ len₀, 1 ≤ len₀ →
      (∀ i j, NoTriangulo i₀ j₀ len₀ i j → E e i j ≤ D) →
      2 ≤ E e (i₀ + len₀ - 1) j₀ →
      D - E e (i₀ + len₀ - 1) j₀ ≤ rem →
      ∃ T : Torre i₀ j₀ len₀ D, torre_atingida e T ∧ T.d ⟨0, T.hk⟩ = E e (i₀ + len₀ - 1) j₀ := by
  intro rem
  induction rem with
  | zero =>
    intro i₀ j₀ len₀ hlen hle hge hrem
    set d₁ := E e (i₀ + len₀ - 1) j₀
    have hd₁_le : d₁ ≤ D := hle _ _ (noTriangulo_fundo hlen)
    obtain ⟨i', len', hi1, hi2, hilen, hlen', hzd', hat', hfim⟩ :=
      sobe_bloco_zero_d e i₀ j₀ len₀ d₁ (by omega) (len₀ - 1) (i₀ + len₀ - 1) j₀ 1
        (by omega) (le_refl 1) (le_refl j₀) (by omega)
        (fun h hh => Or.inr (by rw [show h = 0 by omega, add_zero]))
        ⟨0, by omega, by rw [add_zero]⟩
    have hi0 : i' = i₀ := by
      rcases hfim with h | ⟨hgt, h, hh, hd'⟩
      · exact h
      · have hnt : NoTriangulo i₀ j₀ len₀ (i' - 1) (j₀ + h) := by
          unfold NoTriangulo; omega
        have := hle _ _ hnt
        omega
    refine ⟨{
      k := 1
      hk := le_refl 1
      d := fun _ => d₁
      topI := fun _ => i'
      topJ := fun _ => j₀
      topL := fun _ => len'
      hd_ge := fun _ => hge
      hd_le := fun _ => hd₁_le
      hd_mono := fun a b h => by have := a.isLt; have := b.isLt; have : a.val < b.val := h; omega
      hL_pos := fun _ => hlen'
      h_in := fun _ => ⟨hi1, le_refl j₀, by omega⟩
      h_base_i := by omega
      h_base_j := rfl
      h_step_i := fun _ hs => by omega
      h_step_j := fun _ hs => by omega
      h_top := by simpa using hi0
    }, fun _ => ⟨hzd', hat'⟩, rfl⟩
  | succ rem ih =>
    intro i₀ j₀ len₀ hlen hle hge hrem
    set d₁ := E e (i₀ + len₀ - 1) j₀
    have hd₁_le : d₁ ≤ D := hle _ _ (noTriangulo_fundo hlen)
    obtain ⟨i', len', hi1, hi2, hilen, hlen', hzd', hat', hfim⟩ :=
      sobe_bloco_zero_d e i₀ j₀ len₀ d₁ (by omega) (len₀ - 1) (i₀ + len₀ - 1) j₀ 1
        (by omega) (le_refl 1) (le_refl j₀) (by omega)
        (fun h hh => Or.inr (by rw [show h = 0 by omega, add_zero]))
        ⟨0, by omega, by rw [add_zero]⟩
    rcases hfim with hi0 | ⟨hi'_gt, h₂, hh₂, hd₂⟩
    · refine ⟨{
        k := 1
        hk := le_refl 1
        d := fun _ => d₁
        topI := fun _ => i'
        topJ := fun _ => j₀
        topL := fun _ => len'
        hd_ge := fun _ => hge
        hd_le := fun _ => hd₁_le
        hd_mono := fun a b h => by have := a.isLt; have := b.isLt; have : a.val < b.val := h; omega
        hL_pos := fun _ => hlen'
        h_in := fun _ => ⟨hi1, le_refl j₀, by omega⟩
        h_base_i := by omega
        h_base_j := rfl
        h_step_i := fun _ hs => by omega
        h_step_j := fun _ hs => by omega
        h_top := by simpa using hi0
      }, fun _ => ⟨hzd', hat'⟩, rfl⟩
    · set len₂ := i' - i₀
      have hlen₂ : 1 ≤ len₂ := by omega
      have hfundo₂ : i₀ + len₂ - 1 = i' - 1 := by omega
      have hsub_in : ∀ i j, NoTriangulo i₀ (j₀ + h₂) len₂ i j → NoTriangulo i₀ j₀ len₀ i j := by
        intro i j ⟨a, b, c⟩
        unfold NoTriangulo; omega
      have hge₂ : 2 ≤ E e (i₀ + len₂ - 1) (j₀ + h₂) := by rw [hfundo₂]; omega
      have hrem₂ : D - E e (i₀ + len₂ - 1) (j₀ + h₂) ≤ rem := by rw [hfundo₂]; omega
      obtain ⟨T₂, hT₂_at, hT₂_d0⟩ :=
        ih i₀ (j₀ + h₂) len₂ hlen₂ (fun i j hij => hle i j (hsub_in i j hij)) hge₂ hrem₂
      have hd₁_lt_d₂ : d₁ < T₂.d ⟨0, T₂.hk⟩ := by rw [hT₂_d0, hfundo₂]; exact hd₂
      refine ⟨{
        k := T₂.k + 1
        hk := by omega
        d := fun s => if h : s.val = 0 then d₁ else T₂.d ⟨s.val - 1, by omega⟩
        topI := fun s => if h : s.val = 0 then i' else T₂.topI ⟨s.val - 1, by omega⟩
        topJ := fun s => if h : s.val = 0 then j₀ else T₂.topJ ⟨s.val - 1, by omega⟩
        topL := fun s => if h : s.val = 0 then len' else T₂.topL ⟨s.val - 1, by omega⟩
        hd_ge := fun s => by split_ifs with h; exact hge; exact T₂.hd_ge _
        hd_le := fun s => by split_ifs with h; exact hd₁_le; exact T₂.hd_le _
        hd_mono := by
          intro a b hab
          have hab' : a.val < b.val := hab
          by_cases ha : a.val = 0
          · have hb : b.val ≠ 0 := by omega
            simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true]
            have hle2 : T₂.d ⟨0, T₂.hk⟩ ≤ T₂.d ⟨b.val - 1, by omega⟩ :=
              T₂.hd_mono.monotone (by change 0 ≤ b.val - 1; omega)
            omega
          · have hb : b.val ≠ 0 := by omega
            simp only [ha, hb, dif_neg, not_false_eq_true]
            exact T₂.hd_mono (by change a.val - 1 < b.val - 1; omega)
        hL_pos := fun s => by split_ifs with h; exact hlen'; exact T₂.hL_pos _
        h_in := fun s => by
          split_ifs with h
          · exact ⟨hi1, le_refl j₀, by omega⟩
          · obtain ⟨a, b, c⟩ := T₂.h_in ⟨s.val - 1, by omega⟩
            exact ⟨a, by omega, by omega⟩
        h_base_i := by dsimp; omega
        h_base_j := by dsimp
        h_step_i := by
          intro s hs
          by_cases hs0 : s = 0
          · subst hs0
            simp only [dif_pos, show (0 : ℕ) + 1 ≠ 0 by omega, dif_neg, not_false_eq_true,
              show 0 + 1 - 1 = 0 by omega]
            have := T₂.h_base_i
            omega
          · simp only [show s + 1 ≠ 0 by omega, hs0, dif_neg, not_false_eq_true,
              show s + 1 - 1 = (s - 1) + 1 by omega]
            exact T₂.h_step_i (s - 1) (by omega)
        h_step_j := by
          intro s hs
          by_cases hs0 : s = 0
          · subst hs0
            simp only [dif_pos, show (0 : ℕ) + 1 ≠ 0 by omega, dif_neg, not_false_eq_true,
              show 0 + 1 - 1 = 0 by omega]
            have := T₂.h_base_j
            omega
          · simp only [show s + 1 ≠ 0 by omega, hs0, dif_neg, not_false_eq_true,
              show s + 1 - 1 = (s - 1) + 1 by omega]
            exact T₂.h_step_j (s - 1) (by omega)
        h_top := by
          have hne : T₂.k + 1 - 1 ≠ 0 := by have := T₂.hk; omega
          simp only [hne, dif_neg, not_false_eq_true]
          have heq : (⟨T₂.k + 1 - 1 - 1, by omega⟩ : Fin T₂.k) = ⟨T₂.k - 1, by omega⟩ :=
            Fin.ext (by show T₂.k + 1 - 1 - 1 = T₂.k - 1; omega)
          rw [heq]
          exact T₂.h_top
      }, ?_, by simp⟩
      intro s
      by_cases hs0 : s.val = 0
      · simp only [hs0, dif_pos]
        exact ⟨hzd', hat'⟩
      · have hs_lt : s.val < T₂.k + 1 := s.isLt
        simp only [hs0, dif_neg, not_false_eq_true]
        exact hT₂_at ⟨s.val - 1, by omega⟩

/-- **Lemma 3.13** (Torre atingida): num triângulo `{0, …, D}`-valorado com fundo `> 1`,
existe uma torre atingida de complexidade `D` cujo valor inicial é o valor do fundo. -/
theorem existe_torre_atingida (e : ℕ → ℕ) (i₀ j₀ len₀ D : ℕ) (hlen : 1 ≤ len₀)
    (hle : ∀ i j, NoTriangulo i₀ j₀ len₀ i j → E e i j ≤ D)
    (hfundo : 2 ≤ E e (i₀ + len₀ - 1) j₀) :
    ∃ T : Torre i₀ j₀ len₀ D, torre_atingida e T ∧ T.d ⟨0, T.hk⟩ = E e (i₀ + len₀ - 1) j₀ :=
  existe_torre_aux e D (D - E e (i₀ + len₀ - 1) j₀) i₀ j₀ len₀ hlen hle hfundo (le_refl _)

/-- **Lemma 3.14** (Torres têm sombra grande): para toda entrada `(i₀, j₀ + h)` do topo do triângulo,
existe um triângulo `s` da torre e uma posição `(i', j')` no topo de `s` com a mesma posição esquerda
(`j' = j₀ + h`) ou a mesma posição direita (`j' + i' = j₀ + h + i₀`). -/
theorem torre_sombra_grande {i₀ j₀ len₀ D : ℕ} (T : Torre i₀ j₀ len₀ D) (h : ℕ) (hh : h < len₀) :
    ∃ s : Fin T.k, ∃ j',
      T.topJ s ≤ j' ∧ j' < T.topJ s + T.topL s ∧
      (j' = j₀ + h ∨ j' + T.topI s = j₀ + h + i₀) := by
  classical
  set x := j₀ + h
  let S : Finset (Fin T.k) := univ.filter (fun s =>
    T.topJ s ≤ x ∧ x + i₀ < T.topJ s + T.topI s + T.topL s)
  have h0 : (⟨0, T.hk⟩ : Fin T.k) ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and]
    have hbj := T.h_base_j
    have hbi := T.h_base_i
    omega
  have hne : S.Nonempty := ⟨⟨0, T.hk⟩, h0⟩
  set smax := S.max' hne
  have hsmax_mem : smax ∈ S := max'_mem S hne
  simp only [S, mem_filter, mem_univ, true_and] at hsmax_mem
  obtain ⟨hL, hR⟩ := hsmax_mem
  by_cases hlast : smax.val + 1 < T.k
  · -- smax não é o último: smax + 1 ∉ S
    have hnot : (⟨smax.val + 1, hlast⟩ : Fin T.k) ∉ S := by
      intro hmem
      have hle := le_max' S ⟨smax.val + 1, hlast⟩ hmem
      have : smax.val + 1 ≤ smax.val := hle
      omega
    simp only [S, mem_filter, mem_univ, true_and, not_and_or, not_le, not_lt] at hnot
    have hstepJ := T.h_step_j smax.val hlast
    have hstepI := T.h_step_i smax.val hlast
    have heq : (⟨smax.val, by omega⟩ : Fin T.k) = smax := rfl
    rw [heq] at hstepJ hstepI
    rcases hnot with hgt | hge
    · refine ⟨smax, x, hL, by omega, Or.inl rfl⟩
    · have hlow : T.topJ smax + T.topI smax ≤ x + i₀ := by omega
      refine ⟨smax, x + i₀ - T.topI smax, by omega, by omega, Or.inr (by omega)⟩
  · have hlt := smax.isLt
    have heq : smax = ⟨T.k - 1, by omega⟩ := by
      ext; dsimp; omega
    have hI : T.topI smax = i₀ := by rw [heq]; exact T.h_top
    refine ⟨smax, x, hL, by omega, Or.inl rfl⟩

end GilbreathCHT

#print axioms GilbreathCHT.heranca_le
#print axioms GilbreathCHT.heranca_zero_d
#print axioms GilbreathCHT.parentesco
#print axioms GilbreathCHT.separacao_dir
#print axioms GilbreathCHT.separacao_esq
#print axioms GilbreathCHT.torre_soma_comprimentos
#print axioms GilbreathCHT.existe_torre_atingida
#print axioms GilbreathCHT.torre_sombra_grande
