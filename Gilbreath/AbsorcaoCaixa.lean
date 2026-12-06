/-
AbsorcaoCaixa.lean — Resultados determinísticos novos no paradigma da caixa completa e da palavra
circular W_{P(z)}:

1. `diagonal_zeros_forca_bloco_horizontal` : L zeros consecutivos numa diagonal esquerda do array
   de Gilbreath forçam um triângulo de zeros de lado L (em particular, L zeros horizontais).
2. `absorcao_uma_coluna` : se a cauda direita já está em {0, 1} e não há L zeros horizontais
   começando na coluna de fronteira `j + 1`, uma coluna à esquerda de altura ≤ M₀ cai em {0, 1}
   em no máximo L · M₀ linhas.
3. `teorema_absorcao_borda_esquerda` : indução sobre j₀ colunas esquerdas — elimina completamente
   as hipóteses (i) global e (iii) do Teorema 1.6 quando o subtriângulo interno já caiu em {0, 1},
   exigindo ausência de L zeros horizontais apenas em blocos iniciados nas colunas `1 ≤ j ≤ j₀`.
4. `teorema_absorcao_palavra_circular` : combinação com `ponte_palavra_circular_caixa`.
5. Propriedades exatas da palavra circular da roda W_M (`M ≥ 4` par, em particular `M = P(z)` com `z ≥ 3`):
   - `soma_palavra_roda` e `soma_palavra_primorial_impar` : `∑_{j < φ} e_j = M/2 - φ` (ímpar para `P(z)`).
   - `simetria_unidades_roda`, `palindromo_palavra_roda` e `palindromo_palavra_roda_mod` :
     `e_{φ - 1} = 0`, `e_{φ - 2 - j} = e_j` e forma modular `(j₁ + j₂ + 2) % φ = 0 → W j₁ = W j₂`.
   - `ducci_preserva_palindromo`, `ducci_zeros_antipodas_par` e `ducci_zeros_antipodas_primorial` :
     a iterada de Ducci preserva a reflexão `j₁ + j₂ + i + 2 ≡ 0 [MOD φ]` em toda profundidade e
     força dois zeros antípodas em toda linha par positiva `2r + 2` da palavra `W_{P(z)}`.
-/
import Gilbreath.CortesNosPrimos
import Gilbreath.CramerGranville
import Mathlib.Tactic

namespace GilbreathCHT

open Finset TeoremaInverso

/-! ## 1. Lema da Diagonal de Zeros e Teorema da Absorção da Borda Esquerda -/

/-- **Lema da Diagonal de Zeros**: se `E e (i + t) j = 0` para todo `t < L`, então
`E e (i + t) (j + h) = 0` para todo `t + h < L`. Em particular, existem `L` zeros horizontais
consecutivos na linha `i`. Vale para qualquer sequência `e : ℕ → ℕ`. -/
theorem diagonal_zeros_forca_triangulo (e : ℕ → ℕ) :
    ∀ L i j, (∀ t < L, E e (i + t) j = 0) →
      ∀ t h, t + h < L → E e (i + t) (j + h) = 0 := by
  intro L
  induction L with
  | zero => intro _ _ _ _ _ h; omega
  | succ L ih =>
    intro i j hdiag t h hth
    induction h generalizing t with
    | zero =>
      simp only [add_zero]
      exact hdiag t (by omega)
    | succ h ih_h =>
      have h1 : E e (i + t) (j + h) = 0 := ih_h t (by omega)
      have h2 : E e (i + (t + 1)) (j + h) = 0 := ih_h (t + 1) (by omega)
      rw [show i + (t + 1) = (i + t) + 1 by omega, E] at h2
      rw [h1] at h2
      unfold dif at h2
      have h3 : E e (i + t) (j + h + 1) = 0 := by omega
      simpa only [show j + (h + 1) = (j + h) + 1 by omega] using h3

/-- Corolário horizontal: `L` zeros consecutivos na diagonal esquerda forçam `L` zeros horizontais. -/
theorem diagonal_zeros_forca_bloco_horizontal (e : ℕ → ℕ) (i j L : ℕ)
    (hdiag : ∀ t < L, E e (i + t) j = 0) :
    ∀ h < L, E e i (j + h) = 0 := by
  intro h hh
  simpa using diagonal_zeros_forca_triangulo e L i j hdiag 0 h (by omega)

/-- Herança da região binária `{0, 1}` para baixo: se a cauda direita a partir de `j₁` na linha `i`
vale `≤ 1` até a borda `N`, então o mesmo vale em todas as linhas `i + t` abaixo. -/
lemma heranca_cauda_binaria (e : ℕ → ℕ) (N i j₁ : ℕ)
    (hbin : ∀ j', j₁ ≤ j' → j' + i < N → E e i j' ≤ 1) :
    ∀ t j', j₁ ≤ j' → j' + (i + t) < N → E e (i + t) j' ≤ 1 := by
  intro t
  induction t with
  | zero => intro j' hj hlt; simpa using hbin j' hj (by omega)
  | succ t ih =>
    intro j' hj hlt
    rw [show i + (t + 1) = (i + t) + 1 by omega, E]
    have ha := ih j' hj (by omega)
    have hb := ih (j' + 1) (by omega) (by omega)
    unfold dif; omega

/-- Se uma coluna `j` já entrou em `{0, 1}` ao lado de uma cauda direita binária, ela permanece em
`{0, 1}` para sempre dentro do triângulo até `N`. -/
lemma permanece_binario_esq (e : ℕ → ℕ) (N i j : ℕ)
    (hbin : ∀ j', j + 1 ≤ j' → j' + i < N → E e i j' ≤ 1)
    (hcol : E e i j ≤ 1) :
    ∀ t, j + (i + t) < N → E e (i + t) j ≤ 1 := by
  intro t ht
  have hall : ∀ j', j ≤ j' → j' + i < N → E e i j' ≤ 1 := by
    intro j' hj' hlt
    rcases eq_or_lt_of_le hj' with rfl | hgt
    · exact hcol
    · exact hbin j' (by omega) hlt
  exact heranca_cauda_binaria e N i j hall t j le_rfl ht

/-- **Absorção de uma coluna à esquerda**: se toda a cauda direita `j' ≥ j + 1` na linha `i` é `≤ 1`,
`E e i j ≤ M₀`, não há `L` zeros horizontais consecutivos (`L ≥ 1`) a partir da linha `i` dentro do
triângulo até `N`, e `j + 1 + i + L * M₀ + L ≤ N`, então após `L * M₀` linhas a coluna `j` também
cai em `{0, 1}` (e toda a cauda `j' ≥ j` na linha `i + L * M₀` é `≤ 1`). -/
theorem absorcao_uma_coluna (e : ℕ → ℕ) (N i j M₀ L : ℕ) (hL : 1 ≤ L)
    (hbin : ∀ j', j + 1 ≤ j' → j' + i < N → E e i j' ≤ 1)
    (hM₀ : E e i j ≤ M₀)
    (hno0 : ∀ i', i ≤ i' → (j + 1) + i' + L ≤ N → ∃ h < L, E e i' ((j + 1) + h) ≠ 0)
    (horc : j + 1 + i + L * M₀ + L ≤ N) :
    ∀ j', j ≤ j' → j' + (i + L * M₀) < N → E e (i + L * M₀) j' ≤ 1 := by
  have hd_bin : ∀ t ≤ L * M₀, E e (i + t) (j + 1) ≤ 1 := fun t ht =>
    heranca_cauda_binaria e N i (j + 1) hbin t (j + 1) le_rfl (by omega)
  have hcol : E e (i + L * M₀) j ≤ 1 := by
    -- Se já caiu em ≤ 1 em algum passo t ≤ L * M₀, permanece ≤ 1 até L * M₀
    by_cases hhit : ∃ t ≤ L * M₀, E e (i + t) j ≤ 1
    · obtain ⟨t, ht, hle1⟩ := hhit
      have hbin_t : ∀ j', j + 1 ≤ j' → j' + (i + t) < N → E e (i + t) j' ≤ 1 := fun j' hj' hlt =>
        heranca_cauda_binaria e N i (j + 1) hbin t j' hj' hlt
      have hrem := permanece_binario_esq e N (i + t) j hbin_t hle1 (L * M₀ - t) (by omega)
      rwa [show i + t + (L * M₀ - t) = i + L * M₀ by omega] at hrem
    · -- Caso contrário, E e (i + t) j ≥ 2 para todo t ≤ L * M₀: decresce pelo menos 1 por bloco de L!
      push Not at hhit
      have hstep : ∀ t < L * M₀,
          E e (i + (t + 1)) j + E e (i + t) (j + 1) = E e (i + t) j := by
        intro t ht
        have hy : 2 ≤ E e (i + t) j := by have := hhit t (by omega); omega
        have hd : E e (i + t) (j + 1) ≤ 1 := hd_bin t (by omega)
        rw [show i + (t + 1) = (i + t) + 1 by omega, E]
        unfold dif; omega
      have hmono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ L * M₀ → E e (i + t₂) j ≤ E e (i + t₁) j := by
        intro t₁ t₂ hle ht₂
        induction t₂ with
        | zero =>
          have ht1 : t₁ = 0 := by omega
          rw [ht1]
        | succ t₂ ih =>
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · have hs := hstep t₂ (by omega)
            have hp := ih (by omega) (by omega)
            omega
      have hdrop_block : ∀ b < M₀, E e (i + L * (b + 1)) j + 1 ≤ E e (i + L * b) j := by
        intro b hb
        -- Existe algum r < L com E e (i + L * b + r) (j + 1) ≠ 0 (pelo Lema da Diagonal de Zeros!)
        have hex : ∃ r < L, E e (i + L * b + r) (j + 1) ≠ 0 := by
          by_contra hall0
          push Not at hall0
          have hhoriz := diagonal_zeros_forca_bloco_horizontal e (i + L * b) (j + 1) L hall0
          have hbound : (j + 1) + (i + L * b) + L ≤ N := by
            have : L * b ≤ L * M₀ := Nat.mul_le_mul_left L (by omega)
            omega
          obtain ⟨h, hh, hne⟩ := hno0 (i + L * b) (by omega) hbound
          exact hne (hhoriz h hh)
        obtain ⟨r, hr, hne⟩ := hex
        have hlt_tot : L * b + r < L * M₀ := by
          have : L * (b + 1) ≤ L * M₀ := Nat.mul_le_mul_left L (by omega)
          nlinarith
        have h1 := hmono (L * b) (L * b + r) (by omega) (by omega)
        have h2 := hstep (L * b + r) hlt_tot
        have h3 := hmono (L * b + r + 1) (L * (b + 1)) (by nlinarith)
          (Nat.mul_le_mul_left L (by omega))
        have hge1 : 1 ≤ E e (i + (L * b + r)) (j + 1) := by
          rw [← add_assoc]; omega
        omega
      have hind : ∀ b ≤ M₀, E e (i + L * b) j + b ≤ E e i j := by
        intro b
        induction b with
        | zero => intro _; simp
        | succ b ih =>
          intro hb
          have h1 := ih (by omega)
          have h2 := hdrop_block b (by omega)
          omega
      have hfinal := hind M₀ le_rfl
      have hge2 := hhit (L * M₀) le_rfl
      omega
  intro j' hj' hlt
  rcases eq_or_lt_of_le hj' with rfl | hgt
  · exact hcol
  · exact heranca_cauda_binaria e N i (j + 1) hbin (L * M₀) j' (by omega) hlt

/-- **Teorema da Absorção da Borda Esquerda** (elimina as hipóteses (i) global e (iii) do Teorema 1.6
quando o subtriângulo interno a partir de `(i₀, j₀)` já colapsou para `{0, 1}`):
se `E e i₀ j ≤ 1` para todo `j ≥ j₀` (`j + i₀ < N`), `E e i₀ j ≤ M₀` para todo `j < j₀`, não há `L`
zeros horizontais consecutivos (`L ≥ 1`) nas linhas `i ≥ i₀` dentro do triângulo até `N`, e
`i₀ + j₀ * (L * max M₀ 1) + j₀ + L ≤ N`, então:
1. toda a linha `i_fim = i₀ + j₀ * (L * max M₀ 1)` é `≤ 1` a partir da coluna `0`;
2. `E e (n - 1) 0 ≤ 1` para todo `n` com `i_fim < n ≤ N`. -/
theorem teorema_absorcao_borda_esquerda (e : ℕ → ℕ) (N i₀ j₀ M₀ L : ℕ) (hL : 1 ≤ L)
    (hbin : ∀ j, j₀ ≤ j → j + i₀ < N → E e i₀ j ≤ 1)
    (hM₀ : ∀ j < j₀, E e i₀ j ≤ M₀)
    (hno0 : ∀ i j, i₀ ≤ i → 1 ≤ j → j ≤ j₀ → j + i + L ≤ N → ∃ h < L, E e i (j + h) ≠ 0)
    (horc : i₀ + j₀ * (L * max M₀ 1) + j₀ + L ≤ N) :
    (∀ j, j + (i₀ + j₀ * (L * max M₀ 1)) < N → E e (i₀ + j₀ * (L * max M₀ 1)) j ≤ 1) ∧
    (∀ n, i₀ + j₀ * (L * max M₀ 1) < n → n ≤ N → E e (n - 1) 0 ≤ 1) := by
  set M := max M₀ 1
  -- Por herança, qualquer entrada na linha `i₀ + t` dentro do triângulo até `N` vale `≤ M`!
  have hle_M_i0 : ∀ j, j + i₀ < N → E e i₀ j ≤ M := by
    intro j hj
    by_cases hlt : j < j₀
    · exact le_trans (hM₀ j hlt) (le_max_left _ _)
    · exact le_trans (hbin j (by omega) hj) (le_max_right _ _)
  have hle_M : ∀ t j, j + (i₀ + t) < N → E e (i₀ + t) j ≤ M := by
    intro t
    induction t with
    | zero => intro j hj; simpa using hle_M_i0 j (by omega)
    | succ t ih =>
      intro j hj
      rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega, E]
      have ha := ih j (by omega)
      have hb := ih (j + 1) (by omega)
      unfold dif; omega
  -- Indução sobre o número `r ≤ j₀` de colunas já absorvidas à esquerda de `j₀`
  have hind : ∀ r ≤ j₀, ∀ j', j₀ - r ≤ j' → j' + (i₀ + r * (L * M)) < N →
      E e (i₀ + r * (L * M)) j' ≤ 1 := by
    intro r
    induction r with
    | zero => intro _ j' hj' hlt; simpa using hbin j' (by omega) (by omega)
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hcolM : E e (i₀ + r * (L * M)) (j₀ - (r + 1)) ≤ M := by
        apply hle_M
        have : r * (L * M) ≤ j₀ * (L * M) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hstep := absorcao_uma_coluna e N (i₀ + r * (L * M)) (j₀ - (r + 1)) M L hL
        (fun j' hj' hlt => hprev j' (by omega) hlt)
        hcolM
        (fun i' hi' hlt => hno0 i' (j₀ - (r + 1) + 1) (by omega) (by omega) (by omega) hlt)
        (by
          have : (r + 1) * (L * M) ≤ j₀ * (L * M) := Nat.mul_le_mul_right _ hr
          have hmul : r * (L * M) + L * M = (r + 1) * (L * M) := by ring
          omega)
      intro j' hj' hlt
      have heq : i₀ + (r + 1) * (L * M) = i₀ + r * (L * M) + L * M := by ring
      rw [heq] at hlt ⊢
      exact hstep j' hj' hlt
  have hlinha := hind j₀ le_rfl
  simp only [Nat.sub_self, Nat.zero_le, forall_true_left] at hlinha
  refine ⟨hlinha, fun n hn1 hn2 => ?_⟩
  have hret := heranca_cauda_binaria e N (i₀ + j₀ * (L * M)) 0
    (fun j' _ hlt => hlinha j' hlt) ((n - 1) - (i₀ + j₀ * (L * M))) 0 le_rfl (by omega)
  rwa [show i₀ + j₀ * (L * M) + ((n - 1) - (i₀ + j₀ * (L * M))) = n - 1 by omega] at hret

/-- **Teorema da Absorção acoplado à Palavra Circular $W_{P(z)}$** (combina `ponte_palavra_circular_caixa`
com `teorema_absorcao_borda_esquerda`): se `e` coincide com uma palavra periódica `W` (por exemplo
`W_{P(z)}`) no trecho `[j₀, N)`, a iterada de Ducci de `W` cai em `{0, 1}` na profundidade `D`, as
entradas iniciais antes de `j₀ + D` são limitadas por `M₀` (cota **local**, não até `N`!), não há
`L` zeros horizontais a partir da linha `D`, e o orçamento `D + j₀ * (L * max M₀ 1) + j₀ + L ≤ N`
vale, então `E e (n - 1) 0 ≤ 1` para todo `n ∈ (D + j₀ * (L * max M₀ 1), N]`. -/
theorem teorema_absorcao_palavra_circular (e W : ℕ → ℕ) (j₀ jW D M₀ L N : ℕ)
    (hL : 1 ≤ L)
    (hmatch : ∀ t, t < N - j₀ → e (j₀ + t) = W (jW + t))
    (hD : ∀ j, E W D j ≤ 1)
    (hM₀_init : ∀ j < j₀ + D, e j ≤ M₀)
    (hno0 : ∀ i j, D ≤ i → 1 ≤ j → j ≤ j₀ → j + i + L ≤ N → ∃ h < L, E e i (j + h) ≠ 0)
    (horc : D + j₀ * (L * max M₀ 1) + j₀ + L ≤ N) :
    ∀ n, D + j₀ * (L * max M₀ 1) < n → n ≤ N → E e (n - 1) 0 ≤ 1 := by
  have hbin : ∀ j, j₀ ≤ j → j + D < N → E e D j ≤ 1 := by
    intro j hj hlt
    have hloc : E e D j = E W D (jW + (j - j₀)) := by
      -- Desloca o índice de `W` para alinhar `j` com `jW + (j - j₀)`
      have hshift : ∀ d a b, (∀ t ≤ d, e (a + t) = W (b + t)) → E e d a = E W d b := by
        intro d
        induction d with
        | zero => intro a b hm; simpa only [E, add_zero] using hm 0 le_rfl
        | succ d ih =>
          intro a b hm
          simp only [E]
          rw [ih a b (fun t ht => hm t (by omega)),
              ih (a + 1) (b + 1) (fun t ht => by
                have := hm (t + 1) (by omega)
                simpa only [show a + (t + 1) = a + 1 + t by omega,
                  show b + (t + 1) = b + 1 + t by omega] using this)]
      apply hshift
      intro t ht
      have hm := hmatch ((j - j₀) + t) (by omega)
      simpa only [show j₀ + (j - j₀ + t) = j + t by omega,
        show jW + (j - j₀ + t) = jW + (j - j₀) + t by omega] using hm
    rw [hloc]
    exact hD _
  have hM₀_D : ∀ j < j₀, E e D j ≤ M₀ := by
    intro j hj
    exact heranca_le e 0 0 (j₀ + D) M₀ (fun h hh => by simpa only [E, zero_add] using hM₀_init h hh)
      D j ⟨Nat.zero_le D, Nat.zero_le j, by omega⟩
  exact (teorema_absorcao_borda_esquerda e N D j₀ M₀ L hL hbin hM₀_D hno0 horc).2

/-! ## 2. Propriedades exatas da palavra circular da roda `W_M` (soma ímpar e simetria palindrômica) -/

/-- A soma telescópica das lacunas normalizadas de uma volta completa da roda `U_M` (`M ≥ 4` par):
`∑_{j < φ(M)} ((g M (j + 1) - g M j) / 2 - 1) = M / 2 - φ(M)`. -/
theorem soma_palavra_roda (M : ℕ) (hM : 4 ≤ M) (h2 : 2 ∣ M) :
    ∑ j ∈ range (phi M), ((g M (j + 1) - g M j) / 2 - 1) = M / 2 - phi M := by
  have hM0 : 0 < M := by omega
  have hstep : ∀ j, 2 ≤ g M (j + 1) - g M j ∧ (g M (j + 1) - g M j) % 2 = 0 := by
    intro j
    have hge := g_passo M hM0 h2 j
    have ho1 := un_impar M h2 (g_mem M hM0 j)
    have ho2 := un_impar M h2 (g_mem M hM0 (j + 1))
    omega
  have hdouble : ∀ j, 2 * ((g M (j + 1) - g M j) / 2 - 1) + 2 = g M (j + 1) - g M j := by
    intro j; obtain ⟨h1, h2'⟩ := hstep j; omega
  have htel : ∀ n, ∑ j ∈ range n, (g M (j + 1) - g M j) = g M n - g M 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : g M 0 ≤ g M n := (g_strictMono M hM0).monotone (Nat.zero_le n)
      have h2' : g M n ≤ g M (n + 1) := (g_strictMono M hM0).monotone (Nat.le_succ n)
      omega
  have hsum2 : 2 * (∑ j ∈ range (phi M), ((g M (j + 1) - g M j) / 2 - 1)) + 2 * phi M = M := by
    calc 2 * (∑ j ∈ range (phi M), ((g M (j + 1) - g M j) / 2 - 1)) + 2 * phi M
        = ∑ j ∈ range (phi M), (2 * ((g M (j + 1) - g M j) / 2 - 1) + 2) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
            ring
      _ = ∑ j ∈ range (phi M), (g M (j + 1) - g M j) :=
            Finset.sum_congr rfl (fun j _ => hdouble j)
      _ = g M (phi M) - g M 0 := htel (phi M)
      _ = M := by
            have := g_add_phi M hM0 0
            simp only [zero_add] at this
            omega
  omega

/-- Para todo nível primorial `M = P(z)` com `z ≥ 3`, `φ(P(z))` é par. -/
lemma phi_primorial_par (z : ℕ) (hz : 3 ≤ z) : 2 ∣ phi (primorial z) := by
  have hP0 : 0 < primorial z := primorial_pos z
  have h3 : 3 ∣ primorial z := (Nat.prime_three.dvd_primorial_iff).2 hz
  have hP3 : 3 ≤ primorial z := Nat.le_of_dvd hP0 h3
  have heq : phi (primorial z) = Nat.totient (primorial z) := by
    unfold phi Nat.totient
    rw [Nat.count_eq_card_filter_range]
    congr 1; ext a; simp only [mem_filter, mem_range, Un, Nat.coprime_comm]
  rw [heq]
  exact even_iff_two_dvd.1 (Nat.totient_even (by omega : 2 < primorial z))

/-- **Paridade exata da palavra circular `W_{P(z)}`**: para todo `z ≥ 3`, a soma da linha 0 de
`W_{P(z)}` é **sempre ímpar** (pois `P(z)/2` é produto de primos ímpares e `φ(P(z))` é par). -/
theorem soma_palavra_primorial_impar (z : ℕ) (hz : 3 ≤ z) :
    Odd (∑ j ∈ range (phi (primorial z)),
      ((g (primorial z) (j + 1) - g (primorial z) j) / 2 - 1)) := by
  have h2 : 2 ∣ primorial z := (Nat.prime_two.dvd_primorial_iff).2 (by omega)
  have h3 : 3 ∣ primorial z := (Nat.prime_three.dvd_primorial_iff).2 hz
  have hP6 : 6 ≤ primorial z := Nat.le_of_dvd (primorial_pos z)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3)
  rw [soma_palavra_roda (primorial z) (by omega) h2]
  have hhalf_odd : Odd (primorial z / 2) := by
    -- `primorial z = 2 * ∏_{3 ≤ p ≤ z} p`, produto de ímpares!
    have hsplit : primorial z =
        2 * ∏ p ∈ ((range (z + 1)).filter Nat.Prime).erase 2, p := by
      unfold primorial
      have hmem2 : 2 ∈ (range (z + 1)).filter Nat.Prime :=
        mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩
      exact (Finset.mul_prod_erase _ id hmem2).symm
    have heq : primorial z / 2 = ∏ p ∈ ((range (z + 1)).filter Nat.Prime).erase 2, p := by
      rw [hsplit, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [heq]
    refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one (fun p hp => ?_)
    have hne2 : p ≠ 2 := (mem_erase.1 hp).1
    have hpr : Nat.Prime p := (mem_filter.1 (mem_erase.1 hp).2).2
    exact hpr.odd_of_ne_two hne2
  have hphi_even : Even (phi (primorial z)) := even_iff_two_dvd.2 (phi_primorial_par z hz)
  have hle : phi (primorial z) ≤ primorial z / 2 := by
    have h := soma_palavra_roda (primorial z) (by omega) h2
    -- `g M (φ) = g M 0 + M` e cada passo ≥ 2 ⇒ `2 * φ ≤ M`
    have h2phi : 2 * phi (primorial z) ≤ primorial z := by
      have htel : ∀ n, g (primorial z) 0 + 2 * n ≤ g (primorial z) n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => have := g_passo (primorial z) (primorial_pos z) h2 n; omega
      have h1 := htel (phi (primorial z))
      have h2' := g_add_phi (primorial z) (primorial_pos z) 0
      simp only [zero_add] at h2'
      omega
    omega
  obtain ⟨a, ha⟩ := hhalf_odd
  obtain ⟨b, hb⟩ := hphi_even
  refine ⟨a - b, ?_⟩
  omega

/-- **Simetria de reflexão das unidades da roda**: para todo `M ≥ 3` e `j < φ(M)`,
`g M (φ(M) - 1 - j) = M - g M j`. -/
theorem simetria_unidades_roda (M : ℕ) (hM : 3 ≤ M) (j : ℕ) (hj : j < phi M) :
    g M (phi M - 1 - j) = M - g M j := by
  have hM0 : 0 < M := by omega
  have hgj_lt : g M j < M := Nat.nth_lt_of_lt_count hj
  have hgj_pos : 0 < g M j := by
    by_contra h0
    have hz : g M j = 0 := by omega
    have hc : Nat.Coprime 0 M := by simpa only [Un, hz] using g_mem M hM0 j
    rw [Nat.coprime_zero_left] at hc; omega
  have hcop : Un M (M - g M j) :=
    (Nat.coprime_self_sub_left hgj_lt.le).2 (g_mem M hM0 j)
  -- Conta quantas unidades existem `< M - g M j`: em bijeção com as unidades `> g M j` em `[0, M)`,
  -- que são exatamente `φ(M) - 1 - j`!
  have hcnt : Nat.count (Un M) (M - g M j) = phi M - 1 - j := by
    have hsum : Nat.count (Un M) (M - g M j) + Nat.count (Un M) (g M j + 1) = phi M := by
      unfold phi
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      have hbij : ((range (M - g M j)).filter (Un M)).card =
          ((Ico (g M j + 1) M).filter (Un M)).card := by
        apply Finset.card_bij' (fun x _ => M - x) (fun y _ => M - y)
        · intro x hx
          simp only [mem_filter, mem_range, mem_Ico] at hx ⊢
          have hxpos : 0 < x := by
            by_contra h0
            have hx0 : x = 0 := by omega
            have hc : Nat.Coprime 0 M := by simpa only [Un, hx0] using hx.2
            rw [Nat.coprime_zero_left] at hc; omega
          exact ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left (by omega)).2 hx.2⟩
        · intro y hy
          simp only [mem_filter, mem_range, mem_Ico] at hy ⊢
          exact ⟨by omega, (Nat.coprime_self_sub_left hy.1.2.le).2 hy.2⟩
        · intro x hx; simp only [mem_filter, mem_range] at hx; omega
        · intro y hy; simp only [mem_filter, mem_Ico] at hy; omega
      rw [hbij, ← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [mem_union, mem_filter, mem_Ico, mem_range]
        constructor
        · rintro (⟨⟨_, h2⟩, hc⟩ | ⟨h1, hc⟩) <;> exact ⟨by omega, hc⟩
        · rintro ⟨hx, hc⟩
          by_cases h : x < g M j + 1
          · exact Or.inr ⟨h, hc⟩
          · exact Or.inl ⟨⟨by omega, hx⟩, hc⟩
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_filter, mem_Ico, mem_range] at hx1 hx2; omega
    have hgj1 : Nat.count (Un M) (g M j + 1) = j + 1 := by
      rw [Nat.count_succ, count_g M hM0 j, if_pos (g_mem M hM0 j)]
    omega
  rw [← hcnt, g_count M hcop]

/-- **Simetria palindrômica exata da palavra circular `W_M`**: para todo `M ≥ 4` par,
1. a letra da costura `φ - 1` vale `0` (`M - 1` e `M + 1` formam um mínimo);
2. a parte `[0, φ - 2]` é um palíndromo perfeito: `W(φ - 2 - j) = W(j)`. -/
theorem palindromo_palavra_roda (M : ℕ) (hM : 4 ≤ M) (h2 : 2 ∣ M) :
    let W : ℕ → ℕ := fun j => (g M (j + 1) - g M j) / 2 - 1
    W (phi M - 1) = 0 ∧ ∀ j, j + 1 < phi M → W (phi M - 2 - j) = W j := by
  have hM0 : 0 < M := by omega
  have hφ2 : 2 ≤ phi M := by
    have h1 : 1 ∈ (range M).filter (Un M) := mem_filter.2 ⟨mem_range.2 (by omega), Nat.coprime_one_left M⟩
    have hm1 : M - 1 ∈ (range M).filter (Un M) := mem_filter.2 ⟨mem_range.2 (by omega),
      (Nat.coprime_self_sub_left (by omega)).2 (Nat.coprime_one_left M)⟩
    have hsub : ({1, M - 1} : Finset ℕ) ⊆ (range M).filter (Un M) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl; exact h1; exact hm1
    have hc := card_le_card hsub
    rw [card_pair (by omega : (1 : ℕ) ≠ M - 1), ← Nat.count_eq_card_filter_range] at hc
    exact hc
  have hg0 : g M 0 = 1 := by
    have h1 : Un M 1 := Nat.coprime_one_left M
    have h0 : ¬ Un M 0 := fun h => by rw [Un, Nat.coprime_zero_left] at h; omega
    have hc : Nat.count (Un M) 1 = 0 := by rw [Nat.count_succ, Nat.count_zero, if_neg h0]
    rw [← hc, g_count M h1]
  dsimp only
  constructor
  · have hlast := simetria_unidades_roda M (by omega) 0 (by omega)
    simp only [Nat.sub_zero, hg0] at hlast
    have hnext : g M (phi M - 1 + 1) = M + 1 := by
      rw [show phi M - 1 + 1 = phi M by omega]
      have := g_add_phi M hM0 0; simp only [zero_add, hg0] at this; omega
    rw [hnext, hlast]; omega
  · intro j hj
    have hs1 := simetria_unidades_roda M (by omega) j (by omega)
    have hs2 := simetria_unidades_roda M (by omega) (j + 1) (by omega)
    have hidx : phi M - 2 - j + 1 = phi M - 1 - j := by omega
    have hidx2 : phi M - 2 - j = phi M - 1 - (j + 1) := by omega
    rw [hidx, hidx2, hs1, hs2]
    have hlt1 : g M j < M := Nat.nth_lt_of_lt_count (show j < Nat.count (Un M) M by exact lt_trans (Nat.lt_succ_self j) hj)
    have hlt2 : g M (j + 1) < M := Nat.nth_lt_of_lt_count (show j + 1 < Nat.count (Un M) M from hj)
    have hle : g M j ≤ g M (j + 1) := (g_strictMono M hM0).monotone (Nat.le_succ j)
    have heq : (M - g M j) - (M - g M (j + 1)) = g M (j + 1) - g M j := by omega
    rw [heq]

/-- **Iterada de Ducci preserva simetria palindrômica**: se `W` é `φ`-periódica (`φ ≥ 2`), `W (φ - 1) = 0`
e `W (φ - 2 - j) = W j` para `j < φ - 1`, então para toda profundidade `i`:
1. `E W i` é `φ`-periódica;
2. `E W i ((φ - 1 + φ - i % φ - j % φ) ...)` — mais simples em `ℕ`: para todo `j`,
   `E W i (φ - 1 + (φ - (i + 1) % φ) + ...)` → formulamos diretamente por soma `j₁ + j₂ + i ≡ φ - 2 [MOD φ]`! -/
lemma E_periodico (W : ℕ → ℕ) (φ : ℕ) (hper : ∀ j, W (j + φ) = W j) :
    ∀ i j, E W i (j + φ) = E W i j := by
  intro i
  induction i with
  | zero => exact hper
  | succ i ih =>
    intro j
    simp only [E]
    rw [ih j, show j + φ + 1 = (j + 1) + φ by omega, ih (j + 1)]

/-- **Simetria de reflexão em toda profundidade `i`**: se `W` satisfaz
`(j₁ + j₂ + 2) % φ = 0 → W j₁ = W j₂`, então em toda profundidade `i`,
`(j₁ + j₂ + i + 2) % φ = 0 → E W i j₁ = E W i j₂`. -/
theorem ducci_preserva_palindromo (W : ℕ → ℕ) (φ : ℕ)
    (hsym : ∀ j₁ j₂, (j₁ + j₂ + 2) % φ = 0 → W j₁ = W j₂) :
    ∀ i j₁ j₂, (j₁ + j₂ + i + 2) % φ = 0 → E W i j₁ = E W i j₂ := by
  intro i
  induction i with
  | zero => intro j₁ j₂ h; exact hsym j₁ j₂ (by simpa using h)
  | succ i ih =>
    intro j₁ j₂ h
    simp only [E]
    have ha : E W i j₁ = E W i (j₂ + 1) := ih j₁ (j₂ + 1) (by
      have : j₁ + (j₂ + 1) + i + 2 = j₁ + j₂ + (i + 1) + 2 := by omega
      rw [this]; exact h)
    have hb : E W i (j₁ + 1) = E W i j₂ := ih (j₁ + 1) j₂ (by
      have : (j₁ + 1) + j₂ + i + 2 = j₁ + j₂ + (i + 1) + 2 := by omega
      rw [this]; exact h)
    rw [ha, hb]
    unfold dif; omega

/-- **Dois zeros antípodas forçados em toda linha par positiva `2 * r + 2` da iterada de Ducci**
de qualquer palavra palindrômica de período par `φ = 2 * m` (`m ≥ 1`): tanto em `m - (r + 2) % m`
quanto na posição antípoda `2 * m - (r + 2) % m`. -/
theorem ducci_zeros_antipodas_par (W : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hsym : ∀ j₁ j₂, (j₁ + j₂ + 2) % (2 * m) = 0 → W j₁ = W j₂)
    (r : ℕ) :
    E W (2 * r + 2) (m - (r + 2) % m) = 0 ∧
    E W (2 * r + 2) (2 * m - (r + 2) % m) = 0 := by
  have hlt : (r + 2) % m < m := Nat.mod_lt _ (by omega)
  have hdiv_r : r + 2 = m * ((r + 2) / m) + (r + 2) % m := (Nat.div_add_mod (r + 2) m).symm
  constructor
  · set jc := m - (r + 2) % m
    rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, E]
    have hmod : (jc + (jc + 1) + (2 * r + 1) + 2) % (2 * m) = 0 := by
      have hdiv : 2 * m ∣ (jc + (jc + 1) + (2 * r + 1) + 2) := by
        refine ⟨1 + (r + 2) / m, ?_⟩
        have hmul : 2 * m * (1 + (r + 2) / m) = 2 * m + 2 * (m * ((r + 2) / m)) := by ring
        omega
      exact Nat.dvd_iff_mod_eq_zero.1 hdiv
    have heq := ducci_preserva_palindromo W (2 * m) hsym (2 * r + 1) jc (jc + 1) hmod
    rw [heq]; unfold dif; omega
  · set jc := 2 * m - (r + 2) % m
    rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, E]
    have hmod : (jc + (jc + 1) + (2 * r + 1) + 2) % (2 * m) = 0 := by
      have hdiv : 2 * m ∣ (jc + (jc + 1) + (2 * r + 1) + 2) := by
        refine ⟨2 + (r + 2) / m, ?_⟩
        have hmul : 2 * m * (2 + (r + 2) / m) = 4 * m + 2 * (m * ((r + 2) / m)) := by ring
        omega
      exact Nat.dvd_iff_mod_eq_zero.1 hdiv
    have heq := ducci_preserva_palindromo W (2 * m) hsym (2 * r + 1) jc (jc + 1) hmod
    rw [heq]; unfold dif; omega

/-- **Lema de ponte modular para a palavra circular da roda `W_M`**: para todo `M ≥ 4` par,
`W_M j := (g M (j + 1) - g M j) / 2 - 1` é `φ(M)`-periódica e satisfaz a forma modular da
simetria palindrômica `(j₁ + j₂ + 2) % phi M = 0 → W_M j₁ = W_M j₂`. -/
theorem palindromo_palavra_roda_mod (M : ℕ) (hM : 4 ≤ M) (h2 : 2 ∣ M) :
    ∀ j₁ j₂, (j₁ + j₂ + 2) % phi M = 0 →
      ((g M (j₁ + 1) - g M j₁) / 2 - 1) = ((g M (j₂ + 1) - g M j₂) / 2 - 1) := by
  have hM0 : 0 < M := by omega
  have hphi_pos : 0 < phi M := phi_pos M hM0
  have hper : ∀ j, ((g M (j + phi M + 1) - g M (j + phi M)) / 2 - 1) =
      ((g M (j + 1) - g M j) / 2 - 1) := by
    intro j
    have h1 := g_add_phi M hM0 (j + 1)
    have h2' := g_add_phi M hM0 j
    rw [show j + phi M + 1 = (j + 1) + phi M by omega, h1, h2']
    have hle : g M j ≤ g M (j + 1) := (g_strictMono M hM0).monotone (Nat.le_succ j)
    have hsub : (g M (j + 1) + M) - (g M j + M) = g M (j + 1) - g M j := by omega
    rw [hsub]
  have hmod_eq : ∀ q r, ((g M (r + phi M * q + 1) - g M (r + phi M * q)) / 2 - 1) =
      ((g M (r + 1) - g M r) / 2 - 1) := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have heq : r + phi M * (q + 1) = (r + phi M * q) + phi M := by ring
      rw [heq, hper, ih]
  have hred : ∀ j, ((g M (j + 1) - g M j) / 2 - 1) =
      ((g M (j % phi M + 1) - g M (j % phi M)) / 2 - 1) := by
    intro j
    have hdiv : j = j % phi M + phi M * (j / phi M) := by
      have := Nat.div_add_mod j (phi M); omega
    conv_lhs => rw [hdiv]
    exact hmod_eq (j / phi M) (j % phi M)
  intro j₁ j₂ hsum
  rw [hred j₁, hred j₂]
  set r₁ := j₁ % phi M
  set r₂ := j₂ % phi M
  have hr1 : r₁ < phi M := Nat.mod_lt j₁ hphi_pos
  have hr2 : r₂ < phi M := Nat.mod_lt j₂ hphi_pos
  have hmod_r : (r₁ + r₂ + 2) % phi M = 0 := by
    have h1 : (j₁ + j₂ + 2) % phi M = (r₁ + r₂ + 2) % phi M := by
      simp only [r₁, r₂, Nat.add_mod, Nat.mod_mod]
    omega
  have hpal := (palindromo_palavra_roda M hM h2).2
  have hphi2 : 2 ≤ phi M := by
    have hlt1 : 1 < M := by omega
    have hu1 : Un M 1 := Nat.coprime_one_left M
    have huM : Un M (M - 1) := by
      unfold Un
      have hcop : Nat.Coprime (M - 1) M := by
        rw [Nat.coprime_comm]
        have : M = (M - 1) + 1 := by omega
        rw [this]; simp
      exact hcop
    have hsub : ({1, M - 1} : Finset ℕ) ⊆ (range M).filter (Un M) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.2 ⟨mem_range.2 hlt1, hu1⟩
      · exact mem_filter.2 ⟨mem_range.2 (by omega), huM⟩
    have hcard : 2 ≤ ((range M).filter (Un M)).card := by
      have hne : (1 : ℕ) ≠ M - 1 := by omega
      calc 2 = ({1, M - 1} : Finset ℕ).card := (Finset.card_pair hne).symm
        _ ≤ ((range M).filter (Un M)).card := Finset.card_le_card hsub
    have hphi_eq : phi M = ((range M).filter (Un M)).card := by
      unfold phi; rw [Nat.count_eq_card_filter_range]
    omega
  by_cases h1last : r₁ = phi M - 1
  · have h2last : r₂ = phi M - 1 := by
      have hdiv : phi M ∣ r₁ + r₂ + 2 := Nat.dvd_of_mod_eq_zero hmod_r
      rcases hdiv with ⟨q, hq⟩
      have hq_eq : phi M + r₂ + 1 = phi M * q := by omega
      have hq2 : q = 2 := by nlinarith
      rw [hq2] at hq_eq
      omega
    rw [h1last, h2last]
  · have hr1_lt : r₁ + 1 < phi M := by omega
    have hr2_eq : r₂ = phi M - 2 - r₁ := by
      have hdiv : phi M ∣ r₁ + r₂ + 2 := Nat.dvd_of_mod_eq_zero hmod_r
      rcases hdiv with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      rw [hq1] at hq
      omega
    rw [hr2_eq]
    exact (hpal r₁ hr1_lt).symm

/-- **Corolário direto para `W_{P(z)}` (`z ≥ 3`)**: em toda profundidade par positiva `2r + 2`,
a iterada de Ducci da palavra circular da roda primorial `W_{P(z)}` tem dois zeros antípodas
em `m - (r + 2) % m` e `2m - (r + 2) % m`, onde `m = phi (primorial z) / 2`. -/
theorem ducci_zeros_antipodas_primorial (z : ℕ) (hz : 3 ≤ z) (r : ℕ) :
    let W : ℕ → ℕ := fun j => (g (primorial z) (j + 1) - g (primorial z) j) / 2 - 1
    let m : ℕ := phi (primorial z) / 2
    E W (2 * r + 2) (m - (r + 2) % m) = 0 ∧
    E W (2 * r + 2) (2 * m - (r + 2) % m) = 0 := by
  intro W m
  have h2dvd : 2 ∣ primorial z := (Nat.prime_two.dvd_primorial_iff).2 (by omega)
  have h3dvd : 3 ∣ primorial z := (Nat.prime_three.dvd_primorial_iff).2 (by omega)
  have hPpos : 0 < primorial z := primorial_pos z
  have hPge6 : 6 ≤ primorial z := by
    have h6 : 6 ∣ primorial z := by
      have hcop : Nat.Coprime 2 3 := by decide
      exact hcop.mul_dvd_of_dvd_of_dvd h2dvd h3dvd
    exact Nat.le_of_dvd hPpos h6
  have hphipar : 2 ∣ phi (primorial z) := phi_primorial_par z hz
  have hphipos : 0 < phi (primorial z) := phi_pos (primorial z) hPpos
  have h2m : 2 * m = phi (primorial z) := by
    dsimp [m]; omega
  have hm1 : 1 ≤ m := by omega
  have hsym : ∀ j₁ j₂, (j₁ + j₂ + 2) % (2 * m) = 0 → W j₁ = W j₂ := by
    rw [h2m]
    exact palindromo_palavra_roda_mod (primorial z) (by omega) h2dvd
  exact ducci_zeros_antipodas_par W m hm1 hsym r

end GilbreathCHT

#print axioms GilbreathCHT.diagonal_zeros_forca_bloco_horizontal
#print axioms GilbreathCHT.absorcao_uma_coluna
#print axioms GilbreathCHT.teorema_absorcao_borda_esquerda
#print axioms GilbreathCHT.teorema_absorcao_palavra_circular
#print axioms GilbreathCHT.soma_palavra_roda
#print axioms GilbreathCHT.soma_palavra_primorial_impar
#print axioms GilbreathCHT.simetria_unidades_roda
#print axioms GilbreathCHT.palindromo_palavra_roda
#print axioms GilbreathCHT.palindromo_palavra_roda_mod
#print axioms GilbreathCHT.ducci_preserva_palindromo
#print axioms GilbreathCHT.ducci_zeros_antipodas_par
#print axioms GilbreathCHT.ducci_zeros_antipodas_primorial
