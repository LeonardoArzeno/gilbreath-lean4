/-
CriterioDeterministico.lean — Seção 5 de Chase–Hunter–Tao (arXiv:2607.08712): Teorema 1.6 completo

Formalização em Lean 4 do critério determinístico inverso para arrays de Gilbreath (zero `sorry`):
* `lema_5_1`                    : Lemma 5.1 — monotonicidade grosseira indutiva (em coordenadas dobradas).
* `monotonicidade_grosseira`    : Lemma 5.2 — especialização ao cone de luz passado `∇_p`.
* `triangulo_grande`            : Proposition 5.3 — localização de `∇^{I_*}` entre `R_{m-1}` e `R_m`.
* `BlocoBom`, `extende_bloco_bom` : Definição 5.4 — blocos bons maximais `{0, d}` em `∇^{I_*}`.
* `blocoBom_disjunto`, `blocoBom_parentesco`, `blocoBom_heranca`, `blocoBom_cobertura` : Lemma 5.5(i)–(iv).
* `monotonicidade_estrita_esq`, `monotonicidade_estrita_dir` : Lemma 5.7 (com o reparo exato do prefixo
                                  a partir de `j_l(p)` / sufixo até `j_r(p)` dentro de `J̃⁻`).
* `bloco_pequeno_ou_enorme`     : Lemma 5.8 — dicotomia `len ≤ 100·L·4^M` ou bloco enorme.
* `teorema_1_6`                 : **Teorema 1.6 completo** (Chase–Hunter–Tao, critério determinístico).

Zero `sorry`, apenas axiomas padrão.
-/
import Gilbreath.BaseCombinatoria
import Mathlib.Tactic

namespace GilbreathCHT

open Finset TeoremaInverso

/-! ## 1. Monotonicidade grosseira (Lemmas 5.1 e 5.2) -/

/-- **Lemma 5.1** (em coordenadas horizontais dobradas `2·j + i`, sem meias-unidades), dentro de um
triângulo ambiente `∇(i_amb, j_amb, len_amb)` com valores `≤ D` e sem bloco de `L` zeros. -/
theorem lema_5_1 (e : ℕ → ℕ) (i_amb j_amb len_amb D L : ℕ) (hL : 1 ≤ L)
    (hle : ∀ i j, NoTriangulo i_amb j_amb len_amb i j → E e i j ≤ D)
    (hsem0 : ∀ i j, NoTriangulo i_amb j_amb len_amb i j →
      j + i + L ≤ j_amb + i_amb + len_amb → ∃ h < L, E e i (j + h) ≠ 0) :
    ∀ t, ∀ i j len d i' j',
      i = i_amb + t → 1 ≤ d → 1 ≤ len → len ≤ L →
      NoTriangulo i_amb j_amb len_amb i j →
      j + i + len ≤ j_amb + i_amb + len_amb →
      (∀ h < len, E e i (j + h) = 0 ∨ E e i (j + h) = d) →
      (∃ h < len, E e i (j + h) = d) →
      NoTriangulo i_amb j_amb len_amb i' j' → i' ≤ i →
      ∃ j'', NoTriangulo i_amb j_amb len_amb i' j'' ∧ d ≤ E e i' j'' ∧
        2 * dif j'' j' ≤
          (dif (2 * j' + i') (2 * j + i + (len - 1)) - (i - i') - (len - 1)) +
          (D - d + 1) * (2 * L + 1) := by
  intro t
  induction t with
  | zero =>
    intro i j len d i' j' hi hd hlen hlenL hntI hfit hzd ⟨h₀, hh₀, hd₀⟩ hnt' hi'
    obtain ⟨hnt1, hnt2, hnt3⟩ := hntI
    obtain ⟨hnt1', hnt2', hnt3'⟩ := hnt'
    have hii : i' = i := by omega
    subst hii
    have hdD : d ≤ D := by
      rw [← hd₀]
      exact hle _ _ ⟨hnt1, by omega, by omega⟩
    refine ⟨j + h₀, ⟨hnt1, by omega, by omega⟩, by omega, ?_⟩
    have hstep : 2 * dif (j + h₀) j' = dif (2 * j' + i') (2 * (j + h₀) + i') := by
      unfold dif; omega
    have htri : dif (2 * j' + i') (2 * (j + h₀) + i') ≤
        dif (2 * j' + i') (2 * j + i' + (len - 1)) +
        dif (2 * j + i' + (len - 1)) (2 * (j + h₀) + i') := by
      unfold dif; omega
    have hmid : dif (2 * j + i' + (len - 1)) (2 * (j + h₀) + i') ≤ len - 1 := by
      unfold dif; omega
    have h1 : 1 ≤ D - d + 1 := by omega
    have hmul : 2 * L + 1 ≤ (D - d + 1) * (2 * L + 1) := Nat.le_mul_of_pos_left _ h1
    omega
  | succ t ih =>
    intro i j len d i' j' hi hd hlen hlenL hntI hfit hzd ⟨h₀, hh₀, hd₀⟩ hnt' hi'
    obtain ⟨hnt1, hnt2, hnt3⟩ := hntI
    obtain ⟨hnt1', hnt2', hnt3'⟩ := hnt'
    have hdD : d ≤ D := by
      rw [← hd₀]
      exact hle _ _ ⟨hnt1, by omega, by omega⟩
    by_cases heq_i : i' = i
    · subst heq_i
      refine ⟨j + h₀, ⟨hnt1, by omega, by omega⟩, by omega, ?_⟩
      have hstep : 2 * dif (j + h₀) j' = dif (2 * j' + i') (2 * (j + h₀) + i') := by
        unfold dif; omega
      have htri : dif (2 * j' + i') (2 * (j + h₀) + i') ≤
          dif (2 * j' + i') (2 * j + i' + (len - 1)) +
          dif (2 * j + i' + (len - 1)) (2 * (j + h₀) + i') := by
        unfold dif; omega
      have hmid : dif (2 * j + i' + (len - 1)) (2 * (j + h₀) + i') ≤ len - 1 := by
        unfold dif; omega
      have h1 : 1 ≤ D - d + 1 := by omega
      have hmul : 2 * L + 1 ≤ (D - d + 1) * (2 * L + 1) := Nat.le_mul_of_pos_left _ h1
      omega
    · have hi'_lt : i' < i := by omega
      have hi1 : i = (i_amb + t) + 1 := by omega
      rw [hi1] at hzd hd₀
      rcases parentesco_sobe e (i_amb + t) j len d hd hzd ⟨h₀, hh₀, hd₀⟩ with
          ⟨hzdP, hatP⟩ | ⟨h_star, hh_star, hd_star⟩
      · -- o pai `(i_amb + t, j, len + 1)` continua `{0, d}`-valorado
        by_cases hlen_lt : len < L
        · obtain ⟨j'', hnt'', hd'', hdist⟩ :=
            ih (i_amb + t) j (len + 1) d i' j' rfl hd (by omega) (by omega)
              ⟨by omega, hnt2, by omega⟩ (by omega) hzdP hatP ⟨hnt1', hnt2', hnt3'⟩ (by omega)
          refine ⟨j'', hnt'', hd'', ?_⟩
          have hcenter : 2 * j + (i_amb + t) + (len + 1 - 1) = 2 * j + i + (len - 1) := by omega
          rw [hcenter] at hdist
          omega
        · -- `len = L`, logo `len + 1 = L + 1`: escolhe o subbloco de comprimento `L` mais perto de `p'`
          have hlen_eq : len = L := by omega
          have hL2 : 2 ≤ L := by
            by_contra hL1
            have hLeq : L = 1 := by omega
            have h0_ex : ∃ h < len + 1, E e (i_amb + t) (j + h) = 0 := by
              rcases parentesco e (i_amb + t) j len d hd hzd ⟨h₀, hh₀, hd₀⟩ with
                  ⟨_, h0, _⟩ | ⟨a, ha0, _, _, _, ⟨h, hh, hval⟩⟩ | ⟨h, hh, h2d⟩
              · exact h0
              · exfalso
                rcases hzdP h hh with hz | hdd <;> omega
              · exfalso
                rcases hzdP h hh with hz | hdd <;> omega
            obtain ⟨hz, hhz, hval0⟩ := h0_ex
            obtain ⟨hx, hhx, hne⟩ := hsem0 (i_amb + t) (j + hz) ⟨by omega, by omega, by omega⟩ (by omega)
            have : hx = 0 := by omega
            subst this
            simp [hval0] at hne
          have hsubL : ∃ h < L, E e (i_amb + t) (j + h) = d := by
            obtain ⟨h, hh, hne⟩ := hsem0 (i_amb + t) j ⟨by omega, hnt2, by omega⟩ (by omega)
            rcases hzdP h (by omega) with hz | hdd
            · exact absurd hz hne
            · exact ⟨h, hh, hdd⟩
          have hsubR : ∃ h < L, E e (i_amb + t) (j + 1 + h) = d := by
            obtain ⟨h, hh, hne⟩ := hsem0 (i_amb + t) (j + 1) ⟨by omega, by omega, by omega⟩ (by omega)
            rcases hzdP (h + 1) (by omega) with hz | hdd
            · rw [show j + (h + 1) = j + 1 + h by omega] at hz
              exact absurd hz hne
            · rw [show j + (h + 1) = j + 1 + h by omega] at hdd
              exact ⟨h, hh, hdd⟩
          by_cases hside : 2 * j' + i' ≤ 2 * j + i + (len - 1)
          · -- escolhe `J_esq = (i_amb + t, j, L)`
            obtain ⟨j'', hnt'', hd'', hdist⟩ :=
              ih (i_amb + t) j L d i' j' rfl hd (by omega) (le_refl L)
                ⟨by omega, hnt2, by omega⟩ (by omega)
                (fun h hh => hzdP h (by omega)) hsubL ⟨hnt1', hnt2', hnt3'⟩ (by omega)
            refine ⟨j'', hnt'', hd'', ?_⟩
            have hdif : dif (2 * j' + i') (2 * j + (i_amb + t) + (L - 1)) - (i_amb + t - i') - (L - 1) ≤
                dif (2 * j' + i') (2 * j + i + (len - 1)) - (i - i') - (len - 1) := by
              unfold dif; omega
            omega
          · -- escolhe `J_dir = (i_amb + t, j + 1, L)`
            obtain ⟨j'', hnt'', hd'', hdist⟩ :=
              ih (i_amb + t) (j + 1) L d i' j' rfl hd (by omega) (le_refl L)
                ⟨by omega, by omega, by omega⟩ (by omega)
                (fun h hh => by
                  have := hzdP (h + 1) (by omega)
                  rwa [show j + (h + 1) = j + 1 + h by omega] at this)
                hsubR ⟨hnt1', hnt2', hnt3'⟩ (by omega)
            refine ⟨j'', hnt'', hd'', ?_⟩
            have hdif : dif (2 * j' + i') (2 * (j + 1) + (i_amb + t) + (L - 1)) - (i_amb + t - i') - (L - 1) ≤
                dif (2 * j' + i') (2 * j + i + (len - 1)) - (i - i') - (len - 1) := by
              unfold dif; omega
            omega
      · -- o pai atinge `d' = E e (i_amb + t) (j + h_star) > d`
        set d' := E e (i_amb + t) (j + h_star)
        have hd'_le : d' ≤ D := hle _ _ ⟨by omega, by omega, by omega⟩
        obtain ⟨j'', hnt'', hd'', hdist⟩ :=
          ih (i_amb + t) (j + h_star) 1 d' i' j' rfl (by omega) (le_refl 1) hL
            ⟨by omega, by omega, by omega⟩ (by omega)
            (fun h hh => Or.inr (by rw [show h = 0 by omega, add_zero]))
            ⟨0, by omega, by rw [add_zero]⟩ ⟨hnt1', hnt2', hnt3'⟩ (by omega)
        refine ⟨j'', hnt'', by omega, ?_⟩
        have htri : dif (2 * j' + i') (2 * (j + h_star) + (i_amb + t) + (1 - 1)) ≤
            dif (2 * j' + i') (2 * j + i + (len - 1)) +
            dif (2 * j + i + (len - 1)) (2 * (j + h_star) + (i_amb + t)) := by
          unfold dif; omega
        have hgap : dif (2 * j + i + (len - 1)) (2 * (j + h_star) + (i_amb + t)) ≤ len := by
          unfold dif; omega
        have hdrop : (D - d' + 1) * (2 * L + 1) + (2 * L + 1) ≤ (D - d + 1) * (2 * L + 1) := by
          have : (D - d' + 1) + 1 ≤ D - d + 1 := by omega
          calc (D - d' + 1) * (2 * L + 1) + (2 * L + 1)
              = ((D - d' + 1) + 1) * (2 * L + 1) := by ring
            _ ≤ (D - d + 1) * (2 * L + 1) := Nat.mul_le_mul_right _ this
        omega

/-- **Lemma 5.2** (Monotonicidade grosseira): dado `p = (ip, jp)` no triângulo ambiente atingindo `d ≥ 1`
e `p' = (i', j')` no cone de luz passado `∇_p`, existe `p'' = (i', j'')` no triângulo ambiente com
`E e i' j'' ≥ d` e `2 * |j'' - j'| ≤ D * (2 * L + 1)`. -/
theorem monotonicidade_grosseira (e : ℕ → ℕ) (i_amb j_amb len_amb D L : ℕ) (hL : 1 ≤ L)
    (hle : ∀ i j, NoTriangulo i_amb j_amb len_amb i j → E e i j ≤ D)
    (hsem0 : ∀ i j, NoTriangulo i_amb j_amb len_amb i j →
      j + i + L ≤ j_amb + i_amb + len_amb → ∃ h < L, E e i (j + h) ≠ 0)
    (ip jp d i' j' : ℕ) (hd : 1 ≤ d)
    (hnt_p : NoTriangulo i_amb j_amb len_amb ip jp) (hval : E e ip jp = d)
    (hnt' : NoTriangulo i_amb j_amb len_amb i' j')
    (hcone1 : i' ≤ ip) (hcone2 : jp ≤ j') (hcone3 : j' + i' ≤ jp + ip) :
    ∃ j'', NoTriangulo i_amb j_amb len_amb i' j'' ∧ d ≤ E e i' j'' ∧
      2 * dif j'' j' ≤ D * (2 * L + 1) := by
  obtain ⟨j'', hnt'', hd'', hdist⟩ :=
    lema_5_1 e i_amb j_amb len_amb D L hL hle hsem0 (ip - i_amb) ip jp 1 d i' j'
      (by have := hnt_p.1; omega) hd (le_refl 1) hL hnt_p (by have := hnt_p.2.2; omega)
      (fun h hh => Or.inr (by rw [show h = 0 by omega, add_zero]; exact hval))
      ⟨0, by omega, by rw [add_zero]; exact hval⟩ hnt' hcone1
  have hzero : dif (2 * j' + i') (2 * jp + ip + (1 - 1)) ≤ ip - i' := by
    unfold dif; omega
  have hsub0 : dif (2 * j' + i') (2 * jp + ip + (1 - 1)) - (ip - i') - (1 - 1) = 0 := by omega
  rw [hsub0, zero_add] at hdist
  have hdD : d ≤ D := by rw [← hval]; exact hle _ _ hnt_p
  have hD : (D - d + 1) * (2 * L + 1) ≤ D * (2 * L + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨j'', hnt'', hd'', le_trans hdist hD⟩

/-! ## 2. Localização do subtriângulo grande (Proposition 5.3) -/

/-- **Proposition 5.3**: existe `1 ≤ m ≤ M`, `j_*` e `d_*` com `2^(M - m) < d_* ≤ 2^(M - m + 1)`
tal que o triângulo `∇^{I_*}` de topo `(R (m - 1), j_*, R m - R (m - 1) + 1)` está contido em
`∇(0, N', N - N')`, é `{0, …, 2^(M - m + 1)}`-valorado e atinge `d_*` no fundo `(R m, j_*)`. -/
theorem triangulo_grande (e : ℕ → ℕ) (M L N N' : ℕ) (R : ℕ → ℕ)
    (_hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hR0 : 100 * L * 8 ^ M ≤ R 0)
    (hRstep : ∀ m, 1 ≤ m → m ≤ M → 4 * R (m - 1) ≤ R m)
    (hRM : 2 * R M < N - N')
    (hle0 : ∀ j < N, E e 0 j ≤ 2 ^ M)
    (hsem0 : ∀ i j, j + i + L ≤ N → ∃ h < L, E e i (j + h) ≠ 0)
    (hfundo : 2 ≤ E e (N - 1) 0) :
    ∃ m j_star d_star, 1 ≤ m ∧ m ≤ M ∧
      N' ≤ j_star ∧ j_star + R m < N ∧
      2 ^ (M - m) < d_star ∧ d_star ≤ 2 ^ (M - m + 1) ∧
      (∀ i j, NoTriangulo (R (m - 1)) j_star (R m - R (m - 1) + 1) i j →
        E e i j ≤ 2 ^ (M - m + 1)) ∧
      E e (R m) j_star = d_star := by
  have hle_all : ∀ i j, NoTriangulo 0 0 N i j → E e i j ≤ 2 ^ M :=
    heranca_le e 0 0 N (2 ^ M) (fun h hh => by simpa using hle0 h hh)
  have hsem_all : ∀ i j, NoTriangulo 0 0 N i j → j + i + L ≤ 0 + 0 + N → ∃ h < L, E e i (j + h) ≠ 0 :=
    fun i j _ hfit => hsem0 i j (by omega)
  have hRmono : ∀ m, m ≤ M → R 0 ≤ R m := by
    intro m
    induction m with
    | zero => intro _; exact le_refl _
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hRstep (m + 1) (by omega) hm
      simp only [Nat.add_sub_cancel] at h2
      omega
  -- Em `m = M`, a linha `J_M` atinge um valor `≥ 2 > 2^0`
  have hJM_bad : ∃ j, N' ≤ j ∧ j + R M < N ∧ 2 ^ (M - M) < E e (R M) j := by
    set lenM := N - N' - R M
    have hRM_ge : R 0 ≤ R M := hRmono M (le_refl M)
    have h2M_le_8M : 2 ^ M ≤ 8 ^ M := Nat.pow_le_pow_left (by norm_num) M
    have hlenM_big : 2 ^ M * (2 * L + 1) < lenM := by
      have h1 : 2 * L + 1 ≤ 3 * L := by omega
      have h2 : 2 ^ M * (2 * L + 1) ≤ 8 ^ M * (3 * L) := Nat.mul_le_mul h2M_le_8M h1
      have h3 : 8 ^ M * (3 * L) = 3 * (L * 8 ^ M) := by ring
      have h4 : 100 * L * 8 ^ M = 100 * (L * 8 ^ M) := by ring
      have hpos : 1 ≤ L * 8 ^ M := Nat.mul_pos hL (Nat.pos_of_ne_zero (by positivity))
      omega
    set jmid := N' + lenM / 2
    obtain ⟨j'', hnt'', hd'', hdist⟩ :=
      monotonicidade_grosseira e 0 0 N (2 ^ M) L hL hle_all hsem_all
        (N - 1) 0 (E e (N - 1) 0) (R M) jmid (by omega)
        (by unfold NoTriangulo; omega) rfl
        (by unfold NoTriangulo; omega)
        (by omega) (by omega) (by omega)
    refine ⟨j'', ?_, ?_, ?_⟩
    · unfold dif at hdist; omega
    · unfold dif at hdist; omega
    · simp only [Nat.sub_self, pow_zero]; omega
  -- Escolhe o menor `m ≤ M` tal que `J_m` não é `≤ 2^(M - m)`
  classical
  have hex : ∃ m, m ≤ M ∧ ∃ j, N' ≤ j ∧ j + R m < N ∧ 2 ^ (M - m) < E e (R m) j :=
    ⟨M, le_refl M, hJM_bad⟩
  set m := Nat.find hex
  have hm_spec : m ≤ M ∧ ∃ j, N' ≤ j ∧ j + R m < N ∧ 2 ^ (M - m) < E e (R m) j := Nat.find_spec hex
  have hm_le : m ≤ M := hm_spec.1
  obtain ⟨j_star, hj1, hj2, hd_gt⟩ := hm_spec.2
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, Nat.sub_zero] at hd_gt
    rw [h0] at hj2
    have := hle_all (R 0) j_star (by unfold NoTriangulo; omega)
    omega
  have hexp : M - (m - 1) = M - m + 1 := by omega
  have hprev : ∀ j, N' ≤ j → j + R (m - 1) < N → E e (R (m - 1)) j ≤ 2 ^ (M - m + 1) := by
    intro j h1 h2
    rw [← hexp]
    by_contra hgt
    have hlt := Nat.find_min hex (show m - 1 < m by omega)
    exact hlt ⟨by omega, j, h1, h2, by omega⟩
  have hRm_ge : R (m - 1) ≤ R m := by
    have := hRstep m hm_pos hm_le; omega
  have htri_le : ∀ i j, NoTriangulo (R (m - 1)) j_star (R m - R (m - 1) + 1) i j →
      E e i j ≤ 2 ^ (M - m + 1) := by
    apply heranca_le
    intro h hh
    exact hprev (j_star + h) (by omega) (by omega)
  have hd_le : E e (R m) j_star ≤ 2 ^ (M - m + 1) :=
    htri_le (R m) j_star (by unfold NoTriangulo; omega)
  exact ⟨m, j_star, E e (R m) j_star, hm_pos, hm_le, hj1, hj2, hd_gt, hd_le, htri_le, rfl⟩

/-! ## 3. Blocos bons (Definição 5.4 e Lemma 5.5) -/

/-- **Definição 5.4**: bloco bom maximal de valor não nulo `d ∈ [d_*, D_*]` dentro de `∇(i_*, j_*, len_*)`. -/
def BlocoBom (e : ℕ → ℕ) (i_s j_s len_s d_s D_s i j len d : ℕ) : Prop :=
  d_s ≤ d ∧ d ≤ D_s ∧ 1 ≤ len ∧
  NoTriangulo i_s j_s len_s i j ∧
  j + i + len ≤ j_s + i_s + len_s ∧
  (∀ h < len, E e i (j + h) = 0 ∨ E e i (j + h) = d) ∧
  (∃ h < len, E e i (j + h) = d) ∧
  (j = j_s ∨ (E e i (j - 1) ≠ 0 ∧ E e i (j - 1) ≠ d)) ∧
  (j + i + len = j_s + i_s + len_s ∨ (E e i (j + len) ≠ 0 ∧ E e i (j + len) ≠ d))

/-- Estende para a esquerda até atingir `j_s` ou sair de `{0, d}`. -/
lemma extende_esq (e : ℕ → ℕ) (j_s i d : ℕ) :
    ∀ t j len, j = j_s + t → 1 ≤ len →
      (∀ h < len, E e i (j + h) = 0 ∨ E e i (j + h) = d) →
      ∃ j' len', j_s ≤ j' ∧ j' ≤ j ∧ j' + len' = j + len ∧
        (∀ h < len', E e i (j' + h) = 0 ∨ E e i (j' + h) = d) ∧
        (j' = j_s ∨ (E e i (j' - 1) ≠ 0 ∧ E e i (j' - 1) ≠ d)) := by
  intro t
  induction t with
  | zero =>
    intro j len hj _ hzd
    exact ⟨j, len, by omega, le_refl j, rfl, hzd, Or.inl (by omega)⟩
  | succ t ih =>
    intro j len hj hlen hzd
    by_cases hprev : E e i (j - 1) = 0 ∨ E e i (j - 1) = d
    · obtain ⟨j', len', h1, h2, h3, h4, h5⟩ :=
        ih (j - 1) (len + 1) (by omega) (by omega) (fun h hh => by
          rcases Nat.eq_zero_or_pos h with rfl | hpos
          · simpa using hprev
          · have := hzd (h - 1) (by omega)
            rwa [show j + (h - 1) = j - 1 + h by omega] at this)
      exact ⟨j', len', h1, by omega, by omega, h4, h5⟩
    · push Not at hprev
      exact ⟨j, len, by omega, le_refl j, rfl, hzd, Or.inr hprev⟩

/-- Estende para a direita até atingir a borda `Rlim` ou sair de `{0, d}`. -/
lemma extende_dir (e : ℕ → ℕ) (Rlim i d : ℕ) :
    ∀ rem j len, j + len ≤ Rlim → Rlim - (j + len) ≤ rem → 1 ≤ len →
      (∀ h < len, E e i (j + h) = 0 ∨ E e i (j + h) = d) →
      ∃ len', len ≤ len' ∧ j + len' ≤ Rlim ∧
        (∀ h < len', E e i (j + h) = 0 ∨ E e i (j + h) = d) ∧
        (j + len' = Rlim ∨ (E e i (j + len') ≠ 0 ∧ E e i (j + len') ≠ d)) := by
  intro rem
  induction rem with
  | zero =>
    intro j len hle hrem _ hzd
    exact ⟨len, le_refl len, hle, hzd, Or.inl (by omega)⟩
  | succ rem ih =>
    intro j len hle hrem hlen hzd
    by_cases hend : j + len = Rlim
    · exact ⟨len, le_refl len, hle, hzd, Or.inl hend⟩
    · by_cases hnext : E e i (j + len) = 0 ∨ E e i (j + len) = d
      · obtain ⟨len', h1, h2, h3, h4⟩ :=
          ih j (len + 1) (by omega) (by omega) (by omega) (fun h hh => by
            by_cases hlast : h = len
            · rwa [hlast]
            · exact hzd h (by omega))
        exact ⟨len', by omega, h2, h3, h4⟩
      · push Not at hnext
        exact ⟨len, le_refl len, hle, hzd, Or.inr hnext⟩

/-- Toda posição `(i, jp)` em `∇^{I_*}` que atinge `d ∈ [d_s, D_s]` pertence a um bloco bom de valor `d`. -/
theorem extende_bloco_bom (e : ℕ → ℕ) (i_s j_s len_s d_s D_s i jp d : ℕ)
    (hd1 : d_s ≤ d) (hd2 : d ≤ D_s)
    (hnt : NoTriangulo i_s j_s len_s i jp) (hval : E e i jp = d) :
    ∃ j len, j ≤ jp ∧ jp < j + len ∧ BlocoBom e i_s j_s len_s d_s D_s i j len d := by
  obtain ⟨j1, len1, hj1, hj1_le, hsum1, hzd1, hmaxL⟩ :=
    extende_esq e j_s i d (jp - j_s) jp 1 (by have := hnt.2.1; omega) (le_refl 1)
      (fun h hh => Or.inr (by rw [show h = 0 by omega, add_zero]; exact hval))
  set Rlim := j_s + i_s + len_s - i
  have hfit1 : j1 + len1 ≤ Rlim := by have := hnt.2.2; omega
  obtain ⟨len2, hlen12, hfit2, hzd2, hmaxR⟩ :=
    extende_dir e Rlim i d (Rlim - (j1 + len1)) j1 len1 hfit1 (le_refl _) (by omega) hzd1
  refine ⟨j1, len2, hj1_le, by omega, hd1, hd2, by omega, ⟨hnt.1, hj1, by omega⟩, by omega,
    hzd2, ⟨jp - j1, by omega, by rwa [show j1 + (jp - j1) = jp by omega]⟩, hmaxL, ?_⟩
  rcases hmaxR with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

/-- **Lemma 5.5(i)** (Disjunção grosseira): dois blocos bons na mesma profundidade que se sobrepõem
em pelo menos `L` posições são idênticos (mesmo início, comprimento e valor `d`). -/
theorem blocoBom_disjunto (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L i j₁ len₁ d₁ j₂ len₂ d₂ : ℕ)
    (hsem0 : ∀ i' j', NoTriangulo i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, E e i' (j' + h) ≠ 0)
    (hb1 : BlocoBom e i_s j_s len_s d_s D_s i j₁ len₁ d₁)
    (hb2 : BlocoBom e i_s j_s len_s d_s D_s i j₂ len₂ d₂)
    (hov : max j₁ j₂ + L ≤ min (j₁ + len₁) (j₂ + len₂)) :
    j₁ = j₂ ∧ len₁ = len₂ ∧ d₁ = d₂ := by
  obtain ⟨_, _, _, ⟨h1a, h1b, h1c⟩, h1fit, h1zd, _, h1maxL, h1maxR⟩ := hb1
  obtain ⟨_, _, _, ⟨h2a, h2b, h2c⟩, h2fit, h2zd, _, h2maxL, h2maxR⟩ := hb2
  set lo := max j₁ j₂
  obtain ⟨h, hh, hne⟩ := hsem0 i lo ⟨h1a, by omega, by omega⟩ (by omega)
  have hv1 := h1zd (lo + h - j₁) (by omega)
  rw [show j₁ + (lo + h - j₁) = lo + h by omega] at hv1
  have hv2 := h2zd (lo + h - j₂) (by omega)
  rw [show j₂ + (lo + h - j₂) = lo + h by omega] at hv2
  have hd_eq : d₁ = d₂ := by rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> omega
  subst hd_eq
  have hj_eq : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · rcases h2maxL with hjs | ⟨hn0, hnd⟩
      · omega
      · have := h1zd (j₂ - 1 - j₁) (by omega)
        rw [show j₁ + (j₂ - 1 - j₁) = j₂ - 1 by omega] at this
        rcases this with h0 | hd
        · exact absurd h0 hn0
        · exact absurd hd hnd
    · exact heq
    · rcases h1maxL with hjs | ⟨hn0, hnd⟩
      · omega
      · have := h2zd (j₁ - 1 - j₂) (by omega)
        rw [show j₂ + (j₁ - 1 - j₂) = j₁ - 1 by omega] at this
        rcases this with h0 | hd
        · exact absurd h0 hn0
        · exact absurd hd hnd
  subst hj_eq
  have hlen_eq : len₁ = len₂ := by
    rcases lt_trichotomy len₁ len₂ with hlt | heq | hgt
    · rcases h1maxR with hlim | ⟨hn0, hnd⟩
      · omega
      · have := h2zd len₁ hlt
        rcases this with h0 | hd
        · exact absurd h0 hn0
        · exact absurd hd hnd
    · exact heq
    · rcases h2maxR with hlim | ⟨hn0, hnd⟩
      · omega
      · have := h1zd len₂ hgt
        rcases this with h0 | hd
        · exact absurd h0 hn0
        · exact absurd hd hnd
  exact ⟨rfl, hlen_eq, rfl⟩

/-- **Lemma 5.5(ii)** (Parentesco de bloco bom): se o pai `(i - 1, j, len + 1)` de um bloco bom
`(i, j, len)` (com `i_s < i`) não é bloco bom de valor `d`, então existe `d'` com `d < d' ≤ D_s`
tal que o pai só assume valores em `{d' - d, d'}` e todo subbloco de comprimento `L + 1` do pai
atinge `d'`. -/
theorem blocoBom_parentesco (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L i j len d : ℕ)
    (hL : 1 ≤ L) (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s)
    (hle : ∀ i' j', NoTriangulo i_s j_s len_s i' j' → E e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', NoTriangulo i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, E e i' (j' + h) ≠ 0)
    (hb : BlocoBom e i_s j_s len_s d_s D_s i j len d) (hi_gt : i_s < i)
    (hnot : ¬ BlocoBom e i_s j_s len_s d_s D_s (i - 1) j (len + 1) d) :
    ∃ a, 0 < a ∧ a < d ∧ a + d ≤ D_s ∧
      (∀ h < len + 1, E e (i - 1) (j + h) = a ∨ E e (i - 1) (j + h) = a + d) ∧
      (∀ s, s + (L + 1) ≤ len + 1 → ∃ h < L + 1, E e (i - 1) (j + s + h) = a + d) := by
  obtain ⟨hd1, hd2, hlen1, ⟨hba, hbb, hbc⟩, hbfit, hbzd, hbat, hbmaxL, hbmaxR⟩ := hb
  have hi1 : i = (i - 1) + 1 := by omega
  have hzd : ∀ h < len, E e ((i - 1) + 1) (j + h) = 0 ∨ E e ((i - 1) + 1) (j + h) = d := by
    rw [← hi1]; exact hbzd
  have hat : ∃ h < len, E e ((i - 1) + 1) (j + h) = d := by
    rw [← hi1]; exact hbat
  rcases parentesco e (i - 1) j len d (by omega) hzd hat with
      ⟨hzdP, _, hatP⟩ | ⟨a, ha0, had, hvals, _, hat_ad⟩ | ⟨h, hh, h2d⟩
  · exfalso
    apply hnot
    refine ⟨hd1, hd2, by omega, ⟨by omega, hbb, by omega⟩, by omega, hzdP, hatP, ?_, ?_⟩
    · by_cases hjs : j = j_s
      · exact Or.inl hjs
      · rcases hbmaxL with hjs' | ⟨hn0, hnd⟩
        · exact absurd hjs' hjs
        · right
          have hstep : E e i (j - 1) = dif (E e (i - 1) (j - 1)) (E e (i - 1) j) := by
            conv_lhs => rw [hi1]
            rw [E_succ, show j - 1 + 1 = j by omega]
          have h0 := hzdP 0 (by omega); simp only [add_zero] at h0
          constructor <;> intro heq <;> (rw [heq] at hstep; unfold dif at hstep; rcases h0 with h0 | h0 <;> omega)
    · rcases hbmaxR with hlim | ⟨hn0, hnd⟩
      · exact Or.inl (by omega)
      · right
        have hstep : E e i (j + len) = dif (E e (i - 1) (j + len)) (E e (i - 1) (j + (len + 1))) := by
          conv_lhs => rw [hi1]
          rw [E_succ, show j + len + 1 = j + (len + 1) by omega]
        have hlast := hzdP len (by omega)
        constructor <;> intro heq <;> (rw [heq] at hstep; unfold dif at hstep; rcases hlast with hl | hl <;> omega)
  · obtain ⟨h_ad, hh_ad, hval_ad⟩ := hat_ad
    have had_le : a + d ≤ D_s := by
      rw [← hval_ad]
      exact hle _ _ ⟨by omega, by omega, by omega⟩
    refine ⟨a, ha0, had, had_le, hvals, ?_⟩
    intro s hs
    by_contra hno
    push Not at hno
    have hall_a : ∀ h < L + 1, E e (i - 1) (j + s + h) = a := by
      intro h hh
      have hv := hvals (s + h) (by omega)
      rw [show j + (s + h) = j + s + h by omega] at hv
      have hne := hno h hh
      rcases hv with hv | hv
      · exact hv
      · exact absurd hv hne
    obtain ⟨h, hh, hne0⟩ := hsem0 i (j + s) ⟨hba, by omega, by omega⟩ (by omega)
    rw [hi1, E_succ] at hne0
    have ha1 := hall_a h (by omega)
    have ha2 := hall_a (h + 1) (by omega)
    rw [show j + s + (h + 1) = j + s + h + 1 by omega] at ha2
    rw [ha1, ha2] at hne0
    simp [dif] at hne0
  · exfalso
    have hle_h := hle (i - 1) (j + h) ⟨by omega, by omega, by omega⟩
    omega

/-- **Lemma 5.5(iii)** (Herança de bloco bom): o filho `(i + 1, j, len - 1)` de um bloco bom
`(i, j, len)` continua bom de valor `d`, desde que tenha comprimento `≥ L`. -/
theorem blocoBom_filho (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L i j len d : ℕ)
    (hL : 1 ≤ L) (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s)
    (hle : ∀ i' j', NoTriangulo i_s j_s len_s i' j' → E e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', NoTriangulo i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, E e i' (j' + h) ≠ 0)
    (hb : BlocoBom e i_s j_s len_s d_s D_s i j len d) (hlen_ge : L + 1 ≤ len) :
    BlocoBom e i_s j_s len_s d_s D_s (i + 1) j (len - 1) d := by
  obtain ⟨hd1, hd2, hlen1, ⟨hba, hbb, hbc⟩, hbfit, hbzd, hbat, hbmaxL, hbmaxR⟩ := hb
  have hzd_c : ∀ h < len - 1, E e (i + 1) (j + h) = 0 ∨ E e (i + 1) (j + h) = d := by
    intro h hh
    exact heranca_zero_d e i j len d hbzd (i + 1) (j + h) (by unfold NoTriangulo; omega)
  have hat_c : ∃ h < len - 1, E e (i + 1) (j + h) = d := by
    obtain ⟨h, hh, hne⟩ := hsem0 (i + 1) j ⟨by omega, hbb, by omega⟩ (by omega)
    rcases hzd_c h (by omega) with h0 | hd
    · exact absurd h0 hne
    · exact ⟨h, by omega, hd⟩
  refine ⟨hd1, hd2, by omega, ⟨by omega, hbb, by omega⟩, by omega, hzd_c, hat_c, ?_, ?_⟩
  · by_cases hjs : j = j_s
    · exact Or.inl hjs
    · rcases hbmaxL with hjs' | ⟨hn0, hnd⟩
      · exact absurd hjs' hjs
      · right
        by_contra hbad
        have hext : E e (i + 1) (j - 1) = 0 ∨ E e (i + 1) (j - 1) = d := by tauto
        have hzd_ext : ∀ h < len, E e (i + 1) (j - 1 + h) = 0 ∨ E e (i + 1) (j - 1 + h) = d := by
          intro h hh
          rcases Nat.eq_zero_or_pos h with rfl | hpos
          · simpa using hext
          · have := hzd_c (h - 1) (by omega)
            rwa [show j + (h - 1) = j - 1 + h by omega] at this
        obtain ⟨hc, hhc, hdc⟩ := hat_c
        have hat_ext : ∃ h < len, E e (i + 1) (j - 1 + h) = d :=
          ⟨hc + 1, by omega, by rwa [show j - 1 + (hc + 1) = j + hc by omega]⟩
        rcases parentesco e i (j - 1) len d (by omega) hzd_ext hat_ext with
            ⟨hzdP, _, _⟩ | ⟨a, ha0, had, hvalsP, _, _⟩ | ⟨h, hh, h2d⟩
        · have := hzdP 0 (by omega)
          simp only [add_zero] at this
          rcases this with h0 | hd
          · exact hn0 h0
          · exact hnd hd
        · obtain ⟨hI, hhI, hdI⟩ := hbat
          have := hvalsP (hI + 1) (by omega)
          rw [show j - 1 + (hI + 1) = j + hI by omega, hdI] at this
          omega
        · have hle_h := hle i (j - 1 + h) ⟨hba, by omega, by omega⟩
          omega
  · by_cases hlim : j + i + len = j_s + i_s + len_s
    · exact Or.inl (by omega)
    · rcases hbmaxR with hlim' | ⟨hn0, hnd⟩
      · exact absurd hlim' hlim
      · right
        by_contra hbad
        have hext : E e (i + 1) (j + (len - 1)) = 0 ∨ E e (i + 1) (j + (len - 1)) = d := by tauto
        have hzd_ext : ∀ h < len, E e (i + 1) (j + h) = 0 ∨ E e (i + 1) (j + h) = d := by
          intro h hh
          by_cases hlast : h = len - 1
          · rwa [hlast]
          · exact hzd_c h (by omega)
        obtain ⟨hc, hhc, hdc⟩ := hat_c
        have hat_ext : ∃ h < len, E e (i + 1) (j + h) = d := ⟨hc, by omega, hdc⟩
        rcases parentesco e i j len d (by omega) hzd_ext hat_ext with
            ⟨hzdP, _, _⟩ | ⟨a, ha0, had, hvalsP, _, _⟩ | ⟨h, hh, h2d⟩
        · have := hzdP len (by omega)
          rcases this with h0 | hd
          · exact hn0 h0
          · exact hnd hd
        · obtain ⟨hI, hhI, hdI⟩ := hbat
          have := hvalsP hI (by omega)
          rw [hdI] at this
          omega
        · have hle_h := hle i (j + h) ⟨hba, by omega, by omega⟩
          omega

/-- **Lemma 5.5(iii)** iterado: todo descendente `(i + t, j, len - t)` de comprimento `≥ L` é bom. -/
theorem blocoBom_heranca (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L i j len d : ℕ)
    (hL : 1 ≤ L) (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s)
    (hle : ∀ i' j', NoTriangulo i_s j_s len_s i' j' → E e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', NoTriangulo i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, E e i' (j' + h) ≠ 0)
    (hb : BlocoBom e i_s j_s len_s d_s D_s i j len d) :
    ∀ t, L + t ≤ len → BlocoBom e i_s j_s len_s d_s D_s (i + t) j (len - t) d := by
  intro t
  induction t with
  | zero => intro _; simpa using hb
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hf := blocoBom_filho e i_s j_s len_s d_s D_s L (i + t) j (len - t) d
      hL hd_pos h2ds hle hsem0 hprev (by omega)
    rwa [show i + t + 1 = i + (t + 1) by omega, show len - t - 1 = len - (t + 1) by omega] at hf

/-! ## 4. Monotonicidade estrita para cima (Lemma 5.7) -/

/-- Auxiliar para o reparo do Lemma 5.7: se `J` é bom na profundidade `i`, `t` passos acima ainda está em
`∇^{I_*}` e o `t`-ésimo ancestral de `J` não é bom de valor `d`, existe `0 ≤ s < t` tal que o `s`-ésimo
ancestral é bom e o `(s + 1)`-ésimo não é bom. -/
lemma acha_topo_bom (e : ℕ → ℕ) (i_s j_s len_s d_s D_s d : ℕ) :
    ∀ t i j len,
      BlocoBom e i_s j_s len_s d_s D_s i j len d →
      i_s + t ≤ i →
      ¬ BlocoBom e i_s j_s len_s d_s D_s (i - t) j (len + t) d →
      ∃ s < t,
        BlocoBom e i_s j_s len_s d_s D_s (i - s) j (len + s) d ∧
        ¬ BlocoBom e i_s j_s len_s d_s D_s (i - (s + 1)) j (len + (s + 1)) d := by
  intro t
  induction t with
  | zero =>
    intro i j len hb _ hnot
    simp at hnot
    exact absurd hb hnot
  | succ t ih =>
    intro i j len hb hi hnot
    by_cases ht : BlocoBom e i_s j_s len_s d_s D_s (i - t) j (len + t) d
    · exact ⟨t, Nat.lt_succ_self t, ht, hnot⟩
    · obtain ⟨s, hs, h1, h2⟩ := ih i j len hb (by omega) ht
      exact ⟨s, by omega, h1, h2⟩

/-- **Lemma 5.7 (esquerda)**: monotonicidade estrita para cima à esquerda de `∇^I`, com o prefixo
ancorado em `jp` (corrigindo a hipótese implícita `j_l(J) = j_l(p)` do texto). -/
theorem monotonicidade_estrita_esq (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L : ℕ)
    (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s) (hL : 1 ≤ L)
    (hle : ∀ i' j', NoTriangulo i_s j_s len_s i' j' → E e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', NoTriangulo i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, E e i' (j' + h) ≠ 0)
    (iI jI lenI dI ip jp d : ℕ)
    (hI : BlocoBom e i_s j_s len_s d_s D_s iI jI lenI dI)
    (hnt_p : NoTriangulo i_s j_s len_s ip jp) (hd1 : d_s ≤ d) (hval : E e ip jp = d)
    (hgap : jp < jI)
    (hdep1 : iI + (jI - jp) + L ≤ ip) (hdep2 : ip + L ≤ iI + lenI) :
    ∃ ip' jp' d', NoTriangulo i_s j_s len_s ip' jp' ∧
      jp ≤ jp' ∧ jp' ≤ jp + L ∧
      ip - (jI - jp) - L ≤ ip' ∧ ip' < ip ∧
      d < d' ∧ E e ip' jp' = d' := by
  have hd2 : d ≤ D_s := by rw [← hval]; exact hle _ _ hnt_p
  obtain ⟨jJ, lenJ, hjJ_le, hjp_lt, hJ⟩ :=
    extende_bloco_bom e i_s j_s len_s d_s D_s ip jp d hd1 hd2 hnt_p hval
  set g := jI - jp
  set T := g + L
  have hI_row : BlocoBom e i_s j_s len_s d_s D_s (ip - T) jI (lenI - (ip - T - iI)) dI := by
    have h1 := blocoBom_heranca e i_s j_s len_s d_s D_s L iI jI lenI dI
      hL hd_pos h2ds hle hsem0 hI (ip - T - iI) (by omega)
    rwa [show iI + (ip - T - iI) = ip - T by omega] at h1
  have hnot_top : ¬ BlocoBom e i_s j_s len_s d_s D_s (ip - T) jJ (lenJ + T) d := by
    intro htop
    have ⟨heq, _, _⟩ := blocoBom_disjunto e i_s j_s len_s d_s D_s L (ip - T)
      jJ (lenJ + T) d jI (lenI - (ip - T - iI)) dI hsem0 htop hI_row (by omega)
    omega
  obtain ⟨s, hs, hgood, hnot⟩ :=
    acha_topo_bom e i_s j_s len_s d_s D_s d T ip jJ lenJ hJ (by have := hI.2.2.2.1.1; omega) hnot_top
  have hgood_hi : i_s < ip - s := by have := hI.2.2.2.1.1; omega
  have hnot' : ¬ BlocoBom e i_s j_s len_s d_s D_s (ip - s - 1) jJ (lenJ + s + 1) d := by
    rwa [show ip - s - 1 = ip - (s + 1) by omega, show lenJ + s + 1 = lenJ + (s + 1) by omega]
  obtain ⟨a, ha0, had, _, hvalsP, hsubP⟩ :=
    blocoBom_parentesco e i_s j_s len_s d_s D_s L (ip - s) jJ (lenJ + s) d
      hL hd_pos h2ds hle hsem0 hgood hgood_hi hnot'
  by_cases hsL : L ≤ s + 1
  · -- subbloco de comprimento `L + 1` começando em `jp` cabe dentro de `J̃⁻`
    obtain ⟨h, hh, hval'⟩ := hsubP (jp - jJ) (by omega)
    rw [show jJ + (jp - jJ) + h = jp + h by omega] at hval'
    refine ⟨ip - s - 1, jp + h, a + d, ⟨by omega, by have := hnt_p.2.1; omega, by have := hgood.2.2.2.2.1; omega⟩,
      by omega, by omega, by omega, by omega, by omega, hval'⟩
  · -- `s + 1 < L`: o ancestral de `{p}` de comprimento `s + 1` em `J̃` atinge `d`, logo um dos dois pais atinge `a + d`
    have hat_anc : ∃ h < s + 1, E e (ip - s) (jp + h) = d := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ h < s + 1, E e (ip - s) (jp + h) = 0 := by
        intro h hh
        have hv := hgood.2.2.2.2.2.1 (jp - jJ + h) (by omega)
        rw [show jJ + (jp - jJ + h) = jp + h by omega] at hv
        rcases hv with hv | hv
        · exact hv
        · exact absurd hv (hno h hh)
      have hp0 := heranca_le e (ip - s) jp (s + 1) 0 (fun h hh => by rw [hall0 h hh]) ip jp
        (by unfold NoTriangulo; omega)
      omega
    obtain ⟨h, hh, hdh⟩ := hat_anc
    have heq_s : ip - s = (ip - s - 1) + 1 := by omega
    rw [heq_s, E_succ] at hdh
    have hv1 := hvalsP (jp - jJ + h) (by omega)
    have hv2 := hvalsP (jp - jJ + h + 1) (by omega)
    rw [show jJ + (jp - jJ + h) = jp + h by omega] at hv1
    rw [show jJ + (jp - jJ + h + 1) = jp + h + 1 by omega] at hv2
    unfold dif at hdh
    rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2
    · omega
    · refine ⟨ip - s - 1, jp + h + 1, a + d,
        ⟨by omega, by have := hnt_p.2.1; omega, by have := hgood.2.2.2.2.1; omega⟩,
        by omega, by omega, by omega, by omega, by omega, hv2⟩
    · refine ⟨ip - s - 1, jp + h, a + d,
        ⟨by omega, by have := hnt_p.2.1; omega, by have := hgood.2.2.2.2.1; omega⟩,
        by omega, by omega, by omega, by omega, by omega, hv1⟩
    · omega

/-- **Lemma 5.7 (direita)**: monotonicidade estrita para cima à direita de `∇^I`, com o sufixo
ancorado em `j_r(p) = jp + ip`. -/
theorem monotonicidade_estrita_dir (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L : ℕ)
    (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s) (hL : 1 ≤ L)
    (hle : ∀ i' j', NoTriangulo i_s j_s len_s i' j' → E e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', NoTriangulo i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, E e i' (j' + h) ≠ 0)
    (iI jI lenI dI ip jp d : ℕ)
    (hI : BlocoBom e i_s j_s len_s d_s D_s iI jI lenI dI)
    (hnt_p : NoTriangulo i_s j_s len_s ip jp) (hd1 : d_s ≤ d) (hval : E e ip jp = d)
    (hgap : jI + iI + lenI ≤ jp + ip)
    (hdep1 : iI + (jp + ip + 1 - (jI + iI + lenI)) + L ≤ ip) (hdep2 : ip + L ≤ iI + lenI) :
    ∃ ip' jp' d', NoTriangulo i_s j_s len_s ip' jp' ∧
      jp + ip - L ≤ jp' + ip' ∧ jp' + ip' ≤ jp + ip ∧
      ip - (jp + ip + 1 - (jI + iI + lenI)) - L ≤ ip' ∧ ip' < ip ∧
      d < d' ∧ E e ip' jp' = d' := by
  have hd2 : d ≤ D_s := by rw [← hval]; exact hle _ _ hnt_p
  obtain ⟨jJ, lenJ, hjJ_le, hjp_lt, hJ⟩ :=
    extende_bloco_bom e i_s j_s len_s d_s D_s ip jp d hd1 hd2 hnt_p hval
  set g := jp + ip + 1 - (jI + iI + lenI)
  set T := g + L
  have hI_row : BlocoBom e i_s j_s len_s d_s D_s (ip - T) jI (lenI - (ip - T - iI)) dI := by
    have h1 := blocoBom_heranca e i_s j_s len_s d_s D_s L iI jI lenI dI
      hL hd_pos h2ds hle hsem0 hI (ip - T - iI) (by omega)
    rwa [show iI + (ip - T - iI) = ip - T by omega] at h1
  have hnot_top : ¬ BlocoBom e i_s j_s len_s d_s D_s (ip - T) jJ (lenJ + T) d := by
    intro htop
    -- A interseção de `J^{-T}` e `I_row` contém as últimas `L` posições de `I_row`
    have ⟨heq, hlen_eq, _⟩ := blocoBom_disjunto e i_s j_s len_s d_s D_s L (ip - T)
      jJ (lenJ + T) d jI (lenI - (ip - T - iI)) dI hsem0 htop hI_row (by omega)
    omega
  obtain ⟨s, hs, hgood, hnot⟩ :=
    acha_topo_bom e i_s j_s len_s d_s D_s d T ip jJ lenJ hJ (by have := hI.2.2.2.1.1; omega) hnot_top
  have hgood_hi : i_s < ip - s := by have := hI.2.2.2.1.1; omega
  have hnot' : ¬ BlocoBom e i_s j_s len_s d_s D_s (ip - s - 1) jJ (lenJ + s + 1) d := by
    rwa [show ip - s - 1 = ip - (s + 1) by omega, show lenJ + s + 1 = lenJ + (s + 1) by omega]
  obtain ⟨a, ha0, had, _, hvalsP, hsubP⟩ :=
    blocoBom_parentesco e i_s j_s len_s d_s D_s L (ip - s) jJ (lenJ + s) d
      hL hd_pos h2ds hle hsem0 hgood hgood_hi hnot'
  by_cases hsL : L ≤ s + 1
  · -- sufixo de comprimento `L + 1` terminando em `jp + s + 1` (posição direita `jp + ip`)
    set start := jp + s + 1 - L
    obtain ⟨h, hh, hval'⟩ := hsubP (start - jJ) (by omega)
    rw [show jJ + (start - jJ) + h = start + h by omega] at hval'
    refine ⟨ip - s - 1, start + h, a + d,
      ⟨by omega, by have := hgood.2.2.2.1.2.1; omega, by have := hgood.2.2.2.2.1; omega⟩,
      by omega, by omega, by omega, by omega, by omega, hval'⟩
  · -- `s + 1 < L`: o ancestral de `{p}` de comprimento `s + 1` em `J̃` atinge `d`
    have hat_anc : ∃ h < s + 1, E e (ip - s) (jp + h) = d := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ h < s + 1, E e (ip - s) (jp + h) = 0 := by
        intro h hh
        have hv := hgood.2.2.2.2.2.1 (jp - jJ + h) (by omega)
        rw [show jJ + (jp - jJ + h) = jp + h by omega] at hv
        rcases hv with hv | hv
        · exact hv
        · exact absurd hv (hno h hh)
      have hp0 := heranca_le e (ip - s) jp (s + 1) 0 (fun h hh => by rw [hall0 h hh]) ip jp
        (by unfold NoTriangulo; omega)
      omega
    obtain ⟨h, hh, hdh⟩ := hat_anc
    have heq_s : ip - s = (ip - s - 1) + 1 := by omega
    rw [heq_s, E_succ] at hdh
    have hv1 := hvalsP (jp - jJ + h) (by omega)
    have hv2 := hvalsP (jp - jJ + h + 1) (by omega)
    rw [show jJ + (jp - jJ + h) = jp + h by omega] at hv1
    rw [show jJ + (jp - jJ + h + 1) = jp + h + 1 by omega] at hv2
    unfold dif at hdh
    rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2
    · omega
    · refine ⟨ip - s - 1, jp + h + 1, a + d,
        ⟨by omega, by have := hnt_p.2.1; omega, by have := hgood.2.2.2.2.1; omega⟩,
        by omega, by omega, by omega, by omega, by omega, hv2⟩
    · refine ⟨ip - s - 1, jp + h, a + d,
        ⟨by omega, by have := hnt_p.2.1; omega, by have := hgood.2.2.2.2.1; omega⟩,
        by omega, by omega, by omega, by omega, by omega, hv1⟩
    · omega

/-! ## 5. Dicotomia: blocos são pequenos ou enormes (Lemma 5.8) -/

/-- Iteração do Lemma 5.7 à esquerda: `r` passos dão um valor `≥ d₀ + r`. -/
lemma itera_esq (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L M : ℕ)
    (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s) (hL : 1 ≤ L)
    (hle : ∀ i' j', NoTriangulo i_s j_s len_s i' j' → E e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', NoTriangulo i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, E e i' (j' + h) ≠ 0)
    (iI jI lenI dI : ℕ) (hI : BlocoBom e i_s j_s len_s d_s D_s iI jI lenI dI) :
    ∀ r, ∀ ip jp d,
      NoTriangulo i_s j_s len_s ip jp → d_s ≤ d → E e ip jp = d →
      r * L < jI - jp → jI - jp ≤ 5 * L * 2 ^ M →
      iI + r * (5 * L * 2 ^ M + L) + (5 * L * 2 ^ M + L) ≤ ip → ip + L ≤ iI + lenI →
      ∃ ip' jp' d', NoTriangulo i_s j_s len_s ip' jp' ∧ d + r ≤ d' ∧ E e ip' jp' = d' := by
  intro r
  induction r with
  | zero =>
    intro ip jp d hnt _ hval _ _ _ _
    exact ⟨ip, jp, d, hnt, by omega, hval⟩
  | succ r ih =>
    intro ip jp d hnt hd hval hgap_lo hgap_hi hdep1 hdep2
    obtain ⟨ip1, jp1, d1, hnt1, hjp1_lo, hjp1_hi, hip1_lo, hip1_lt, hd1_gt, hval1⟩ :=
      monotonicidade_estrita_esq e i_s j_s len_s d_s D_s L hd_pos h2ds hL hle hsem0
        iI jI lenI dI ip jp d hI hnt hd hval (by
          have hmul : (r + 1) * L = r * L + L := by ring
          omega) (by omega) hdep2
    obtain ⟨ip', jp', d', hnt', hd', hval'⟩ :=
      ih ip1 jp1 d1 hnt1 (by omega) hval1 (by
        have hmul : (r + 1) * L = r * L + L := by ring
        omega) (by omega) (by
        have hstep : (r + 1) * (5 * L * 2 ^ M + L) = r * (5 * L * 2 ^ M + L) + (5 * L * 2 ^ M + L) := by ring
        omega) (by omega)
    exact ⟨ip', jp', d', hnt', by omega, hval'⟩

/-- Iteração do Lemma 5.7 à direita: `r` passos dão um valor `≥ d₀ + r`. -/
lemma itera_dir (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L M : ℕ)
    (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s) (hL : 1 ≤ L)
    (hle : ∀ i' j', NoTriangulo i_s j_s len_s i' j' → E e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', NoTriangulo i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, E e i' (j' + h) ≠ 0)
    (iI jI lenI dI : ℕ) (hI : BlocoBom e i_s j_s len_s d_s D_s iI jI lenI dI) :
    ∀ r, ∀ ip jp d,
      NoTriangulo i_s j_s len_s ip jp → d_s ≤ d → E e ip jp = d →
      r * L < jp + ip + 1 - (jI + iI + lenI) → jp + ip + 1 - (jI + iI + lenI) ≤ 5 * L * 2 ^ M →
      jI + iI + lenI ≤ jp + ip →
      iI + r * (5 * L * 2 ^ M + L) + (5 * L * 2 ^ M + L) ≤ ip → ip + L ≤ iI + lenI →
      ∃ ip' jp' d', NoTriangulo i_s j_s len_s ip' jp' ∧ d + r ≤ d' ∧ E e ip' jp' = d' := by
  intro r
  induction r with
  | zero =>
    intro ip jp d hnt _ hval _ _ _ _ _
    exact ⟨ip, jp, d, hnt, by omega, hval⟩
  | succ r ih =>
    intro ip jp d hnt hd hval hgap_lo hgap_hi hge hdep1 hdep2
    obtain ⟨ip1, jp1, d1, hnt1, hjr1_lo, hjr1_hi, hip1_lo, hip1_lt, hd1_gt, hval1⟩ :=
      monotonicidade_estrita_dir e i_s j_s len_s d_s D_s L hd_pos h2ds hL hle hsem0
        iI jI lenI dI ip jp d hI hnt hd hval hge (by omega) hdep2
    obtain ⟨ip', jp', d', hnt', hd', hval'⟩ :=
      ih ip1 jp1 d1 hnt1 (by omega) hval1 (by
        have hmul : (r + 1) * L = r * L + L := by ring
        omega) (by omega) (by
        have hmul : (r + 1) * L = r * L + L := by ring
        omega) (by
        have hstep : (r + 1) * (5 * L * 2 ^ M + L) = r * (5 * L * 2 ^ M + L) + (5 * L * 2 ^ M + L) := by ring
        omega) (by omega)
    exact ⟨ip', jp', d', hnt', by omega, hval'⟩

/-- **Lemma 5.8** (Blocos são pequenos ou enormes): todo bloco bom `I` em `∇^{I_*}` satisfaz ou
`lenI ≤ 100 * L * 4^M`, ou ocupa toda a linha `iI` de `∇^{I_*}` exceto no máximo `5 * L * 2^M`
posições de cada lado. -/
theorem bloco_pequeno_ou_enorme (e : ℕ → ℕ) (i_s j_s len_s d_s D_s L M : ℕ)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hd_pos : 1 ≤ d_s) (h2ds : D_s < 2 * d_s)
    (hDs_le : D_s ≤ 2 ^ M) (hdiff_le : D_s - d_s < 2 ^ M)
    (hle : ∀ i' j', NoTriangulo i_s j_s len_s i' j' → E e i' j' ≤ D_s)
    (hsem0 : ∀ i' j', NoTriangulo i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, E e i' (j' + h) ≠ 0)
    (hfundo : E e (i_s + len_s - 1) j_s = d_s) (hlen_s : 1 ≤ len_s)
    (iI jI lenI dI : ℕ) (hI : BlocoBom e i_s j_s len_s d_s D_s iI jI lenI dI) :
    lenI ≤ 100 * L * 4 ^ M ∨
    (jI ≤ j_s + 5 * L * 2 ^ M ∧ j_s + i_s + len_s ≤ jI + iI + lenI + 5 * L * 2 ^ M) := by
  by_cases hsmall : lenI ≤ 100 * L * 4 ^ M
  · exact Or.inl hsmall
  · right
    have ⟨_, _, _, ⟨hIa, hIb, hIc⟩, hIfit, _, _, _, _⟩ := hI
    have hbig : 100 * L * 4 ^ M < lenI := by omega
    have h4M : 4 ^ M = 2 ^ M * 2 ^ M := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
    have h2M_pos : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by norm_num)
    have h2M_ge2 : 2 ≤ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
    set r := D_s - d_s + 1
    have hr_le : r ≤ 2 ^ M := by omega
    have hL2M_ge : L ≤ L * 2 ^ M := Nat.le_mul_of_pos_right L h2M_pos
    have hL2M_ge2 : 2 ≤ L * 2 ^ M := by
      calc 2 = 1 * 2 := by norm_num
        _ ≤ L * 2 ^ M := Nat.mul_le_mul hL h2M_ge2
    have h5L2M : 5 * (L * 2 ^ M) = 5 * L * 2 ^ M := by ring
    have h3L2M : 3 * (L * 2 ^ M) = 3 * L * 2 ^ M := by ring
    have hlen_margin : r * (5 * L * 2 ^ M + L) + (5 * L * 2 ^ M + L) + L ≤ lenI := by
      have h1 : 5 * L * 2 ^ M + L ≤ 6 * (L * 2 ^ M) := by omega
      have h2 : (r + 1) * (5 * L * 2 ^ M + L) ≤ (2 ^ M + 1) * (6 * (L * 2 ^ M)) :=
        Nat.mul_le_mul (by omega) h1
      have h3 : (2 ^ M + 1) * (6 * (L * 2 ^ M)) ≤ 12 * (L * 4 ^ M) := by
        have h21 : 2 ^ M + 1 ≤ 2 * 2 ^ M := by omega
        calc (2 ^ M + 1) * (6 * (L * 2 ^ M))
            ≤ (2 * 2 ^ M) * (6 * (L * 2 ^ M)) := Nat.mul_le_mul_right _ h21
          _ = 12 * (L * (2 ^ M * 2 ^ M)) := by ring
          _ = 12 * (L * 4 ^ M) := by rw [← h4M]
      have h4 : r * (5 * L * 2 ^ M + L) + (5 * L * 2 ^ M + L) = (r + 1) * (5 * L * 2 ^ M + L) := by ring
      have hL4 : L ≤ L * 4 ^ M := Nat.le_mul_of_pos_right L (Nat.one_le_pow M 4 (by norm_num))
      have h100 : 100 * L * 4 ^ M = 100 * (L * 4 ^ M) := by ring
      omega
    have hD_bound : D_s * (2 * L + 1) ≤ 3 * (L * 2 ^ M) := by
      have h1 : 2 * L + 1 ≤ 3 * L := by omega
      calc D_s * (2 * L + 1) ≤ 2 ^ M * (3 * L) := Nat.mul_le_mul hDs_le h1
        _ = 3 * (L * 2 ^ M) := by ring
    have hrL_le : r * L ≤ L * 2 ^ M := by
      calc r * L ≤ 2 ^ M * L := Nat.mul_le_mul_right L hr_le
        _ = L * 2 ^ M := by ring
    constructor
    · -- Cota à esquerda: `jI ≤ j_s + 5 * L * 2^M`
      by_contra hLbad
      have hjI_gt : j_s + 5 * L * 2 ^ M < jI := by omega
      set ip0 := iI + lenI - L
      set jref := jI - 3 * L * 2 ^ M
      have hnt_ref : NoTriangulo i_s j_s len_s ip0 jref := by
        unfold NoTriangulo; omega
      obtain ⟨jp0, hnt0, hd0, hdist0⟩ :=
        monotonicidade_grosseira e i_s j_s len_s D_s L hL hle hsem0
          (i_s + len_s - 1) j_s d_s ip0 jref hd_pos
          (noTriangulo_fundo hlen_s) hfundo hnt_ref
          (by omega) (by omega) (by omega)
      have hdist_le : 2 * dif jp0 jref ≤ 3 * L * 2 ^ M := by omega
      have hgap0_lo : r * L < jI - jp0 := by
        unfold dif at hdist_le; omega
      have hgap0_hi : jI - jp0 ≤ 5 * L * 2 ^ M := by
        unfold dif at hdist_le; omega
      obtain ⟨ip', jp', d', hnt', hd', hval'⟩ :=
        itera_esq e i_s j_s len_s d_s D_s L M hd_pos h2ds hL hle hsem0 iI jI lenI dI hI
          r ip0 jp0 (E e ip0 jp0) hnt0 hd0 rfl hgap0_lo hgap0_hi (by omega) (by omega)
      have hle' := hle ip' jp' hnt'
      omega
    · -- Cota à direita: `j_s + i_s + len_s ≤ jI + iI + lenI + 5 * L * 2^M`
      by_contra hRbad
      have hjR_gt : jI + iI + lenI + 5 * L * 2 ^ M < j_s + i_s + len_s := by omega
      set ip0 := iI + lenI - L
      set jref := jI + 3 * L * 2 ^ M + L
      have hnt_ref : NoTriangulo i_s j_s len_s ip0 jref := by
        unfold NoTriangulo; omega
      obtain ⟨jp0, hnt0, hd0, hdist0⟩ :=
        monotonicidade_grosseira e i_s j_s len_s D_s L hL hle hsem0
          (i_s + len_s - 1) j_s d_s ip0 jref hd_pos
          (noTriangulo_fundo hlen_s) hfundo hnt_ref
          (by omega) (by omega) (by omega)
      have hdist_le : 2 * dif jp0 jref ≤ 3 * L * 2 ^ M := by omega
      have hgap0_lo : r * L < jp0 + ip0 + 1 - (jI + iI + lenI) := by
        unfold dif at hdist_le; omega
      have hgap0_hi : jp0 + ip0 + 1 - (jI + iI + lenI) ≤ 5 * L * 2 ^ M := by
        unfold dif at hdist_le; omega
      have hge0 : jI + iI + lenI ≤ jp0 + ip0 := by
        unfold dif at hdist_le; omega
      obtain ⟨ip', jp', d', hnt', hd', hval'⟩ :=
        itera_dir e i_s j_s len_s d_s D_s L M hd_pos h2ds hL hle hsem0 iI jI lenI dI hI
          r ip0 jp0 (E e ip0 jp0) hnt0 hd0 rfl hgap0_lo hgap0_hi hge0 (by omega) (by omega)
      have hle' := hle ip' jp' hnt'
      omega

/-! ## 6. Teorema 1.6 (Critério determinístico completo) -/

/-- **Teorema 1.6** (Chase–Hunter–Tao, arXiv:2607.08712): critério determinístico inverso.
Se `a_0, …, a_{N-1}` satisfaz:
- (i) `a_j ≤ 2^M` para todo `j < N`;
- (ii) nenhum bloco de `L` zeros no triângulo `∇(0, 0, N)`;
- (iii) nenhum bloco raso longo `{0, d}` na metade direita `∇(0, N', N - N')` (para `1 ≤ m ≤ M`,
  `2^(M-m) < d ≤ 2^(M-m+1)`, profundidade `≤ 2·R(m-1)`, comprimento `≥ R m - 3·R(m-1)`),
então o canto inferior satisfaz `E e (N - 1) 0 ≤ 1` (isto é, `∈ {0, 1}`). -/
theorem teorema_1_6 (e : ℕ → ℕ) (M L N N' : ℕ) (R : ℕ → ℕ)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN' : N' < N)
    (hR0 : 100 * L * 8 ^ M ≤ R 0)
    (hRstep : ∀ m, 1 ≤ m → m ≤ M → 4 * R (m - 1) ≤ R m)
    (hRM : 2 * R M < N - N')
    (h_i : ∀ j < N, E e 0 j ≤ 2 ^ M)
    (h_ii : ∀ i j, j + i + L ≤ N → ∃ h < L, E e i (j + h) ≠ 0)
    (h_iii : ∀ m d i j k,
      1 ≤ m → m ≤ M → 2 ^ (M - m) < d → d ≤ 2 ^ (M - m + 1) →
      i ≤ 2 * R (m - 1) → R m - 3 * R (m - 1) ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, E e i (j + h) ≠ 0 ∧ E e i (j + h) ≠ d) :
    E e (N - 1) 0 ≤ 1 := by
  by_contra hgt
  have hfundo : 2 ≤ E e (N - 1) 0 := by omega
  -- 1. Proposition 5.3: localiza `∇^{I_*}` entre `R(m-1)` e `R m`
  obtain ⟨m, j_s, d_s, hm1, hmM, hj_s1, hj_s2, hd_s_gt, hd_s_le, htri_le, hval_fundo⟩ :=
    triangulo_grande e M L N N' R hM hL hN' hR0 hRstep hRM h_i h_ii hfundo
  set i_s := R (m - 1)
  set len_s := R m - R (m - 1) + 1
  set D_s := 2 ^ (M - m + 1)
  have hRm_step : 4 * i_s ≤ R m := hRstep m hm1 hmM
  have hRmono : R 0 ≤ i_s := by
    have haux : ∀ r, r ≤ M → R 0 ≤ R r := by
      intro r
      induction r with
      | zero => intro _; exact le_refl _
      | succ r ih =>
        intro hr
        have := ih (by omega)
        have := hRstep (r + 1) (by omega) hr
        simp only [Nat.add_sub_cancel] at this
        omega
    exact haux (m - 1) (by omega)
  have hi_s_big : 100 * L * 8 ^ M ≤ i_s := le_trans hR0 hRmono
  have h2ds : D_s < 2 * d_s := by
    have : D_s = 2 * 2 ^ (M - m) := by
      show 2 ^ (M - m + 1) = 2 * 2 ^ (M - m); rw [pow_succ, mul_comm]
    omega
  have hDs_le_2M : D_s ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiff_lt : D_s - d_s < 2 ^ M := by
    have : 1 ≤ d_s := by
      have : 1 ≤ 2 ^ (M - m) := Nat.one_le_pow _ 2 (by norm_num); omega
    omega
  have hsem_s : ∀ i' j', NoTriangulo i_s j_s len_s i' j' →
      j' + i' + L ≤ j_s + i_s + len_s → ∃ h < L, E e i' (j' + h) ≠ 0 :=
    fun i' j' _ hfit => h_ii i' j' (by omega)
  -- 2. Ponto `p` em `∇^{I_*}` na profundidade `2 * i_s` com valor `d ≥ d_s`
  have hfundo_eq : i_s + len_s - 1 = R m := by omega
  obtain ⟨jp, hnt_p, hd_p, _⟩ :=
    monotonicidade_grosseira e i_s j_s len_s D_s L hL htri_le hsem_s
      (i_s + len_s - 1) j_s d_s (2 * i_s) j_s (by omega)
      (noTriangulo_fundo (by omega)) (by rw [hfundo_eq]; exact hval_fundo)
      (by unfold NoTriangulo; omega) (by omega) (le_refl j_s) (by omega)
  -- 3. Torre de complexidade `D_s` no subtriângulo `∇^I` de topo `(i_s, jp, i_s + 1)` e fundo `(2 * i_s, jp)`
  have hsub_in : ∀ i j, NoTriangulo i_s jp (i_s + 1) i j → NoTriangulo i_s j_s len_s i j := by
    intro i j ⟨a, b, c⟩
    unfold NoTriangulo
    have := hnt_p.2.1; have := hnt_p.2.2; omega
  have hfundo_p : 2 ≤ E e (i_s + (i_s + 1) - 1) jp := by
    rw [show i_s + (i_s + 1) - 1 = 2 * i_s by omega]
    have : 1 ≤ 2 ^ (M - m) := Nat.one_le_pow _ 2 (by norm_num); omega
  obtain ⟨T, hT_at, hT_d0⟩ :=
    existe_torre_atingida e i_s jp (i_s + 1) D_s (by omega)
      (fun i j hij => htri_le i j (hsub_in i j hij)) hfundo_p
  -- 4. Casa dos pombos: algum triângulo da torre tem comprimento `> 100 * L * 4^M`
  have hsum_L : ∑ s : Fin T.k, T.topL s = i_s + 1 := torre_soma_comprimentos T
  have hTk_le : T.k ≤ 2 ^ M := by
    have h1 := torre_altura_le T
    have h2 : d_s ≤ T.d ⟨0, T.hk⟩ := by
      rw [hT_d0, show i_s + (i_s + 1) - 1 = 2 * i_s by omega]; exact hd_p
    omega
  have hex_big : ∃ s : Fin T.k, 100 * L * 4 ^ M < T.topL s := by
    by_contra hno
    push Not at hno
    have hsum_le : ∑ s : Fin T.k, T.topL s ≤ T.k * (100 * L * 4 ^ M) := by
      calc ∑ s : Fin T.k, T.topL s
          ≤ ∑ _s : Fin T.k, (100 * L * 4 ^ M) := Finset.sum_le_sum (fun s _ => hno s)
        _ = T.k * (100 * L * 4 ^ M) := by simp
    have hprod : T.k * (100 * L * 4 ^ M) ≤ 100 * L * 8 ^ M := by
      have h8 : 2 ^ M * 4 ^ M = 8 ^ M := by rw [← mul_pow]; norm_num
      calc T.k * (100 * L * 4 ^ M)
          ≤ 2 ^ M * (100 * L * 4 ^ M) := Nat.mul_le_mul_right _ hTk_le
        _ = 100 * L * (2 ^ M * 4 ^ M) := by ring
        _ = 100 * L * 8 ^ M := by rw [h8]
    omega
  obtain ⟨s, hs_big⟩ := hex_big
  -- 5. Estende o topo do triângulo `s` a um bloco bom em `∇^{I_*}` e aplica o Lemma 5.8
  have hds_ge : d_s ≤ T.d s := by
    have hmono := T.hd_mono.monotone (show (⟨0, T.hk⟩ : Fin T.k) ≤ s by change 0 ≤ s.val; omega)
    rw [hT_d0, show i_s + (i_s + 1) - 1 = 2 * i_s by omega] at hmono
    omega
  obtain ⟨h0, hh0, hd0⟩ := (hT_at s).2
  have hnt_s0 : NoTriangulo i_s j_s len_s (T.topI s) (T.topJ s + h0) :=
    hsub_in _ _ (by
      obtain ⟨a, b, c⟩ := T.h_in s
      unfold NoTriangulo; omega)
  obtain ⟨jB, lenB, hjB_le, hlenB_gt, hB⟩ :=
    extende_bloco_bom e i_s j_s len_s d_s D_s (T.topI s) (T.topJ s + h0) (T.d s)
      hds_ge (T.hd_le s) hnt_s0 hd0
  -- O bloco bom `B` contém todo o topo de `s` (por maximalidade), logo `lenB ≥ T.topL s > 100 * L * 4^M`
  have hjB_le_topJ : jB ≤ T.topJ s := by
    by_contra hgt_j
    rcases hB.2.2.2.2.2.2.2.1 with hjs | ⟨hn0, hnd⟩
    · have := (T.h_in s).2.1; have := hnt_p.2.1; omega
    · have := (hT_at s).1 (jB - 1 - T.topJ s) (by omega)
      rw [show T.topJ s + (jB - 1 - T.topJ s) = jB - 1 by omega] at this
      rcases this with h0' | hd'
      · exact hn0 h0'
      · exact hnd hd'
  have htop_le_endB : T.topJ s + T.topL s ≤ jB + lenB := by
    by_contra hlt_e
    rcases hB.2.2.2.2.2.2.2.2 with hlim | ⟨hn0, hnd⟩
    · obtain ⟨_, _, hc⟩ := T.h_in s; have := hnt_p.2.2; omega
    · have := (hT_at s).1 (jB + lenB - T.topJ s) (by omega)
      rw [show T.topJ s + (jB + lenB - T.topJ s) = jB + lenB by omega] at this
      rcases this with h0' | hd'
      · exact hn0 h0'
      · exact hnd hd'
  have hlenB_big : 100 * L * 4 ^ M < lenB := by omega
  have hhuge := (bloco_pequeno_ou_enorme e i_s j_s len_s d_s D_s L M
    hL hM (by omega) h2ds hDs_le_2M hdiff_lt htri_le hsem_s
    (by rw [hfundo_eq]; exact hval_fundo) (by omega)
    (T.topI s) jB lenB (T.d s) hB).resolve_left (by omega)
  -- 6. Contradição com a hipótese (iii)
  have hI_s_le_2 : T.topI s ≤ 2 * R (m - 1) := by
    obtain ⟨_, _, hc⟩ := T.h_in s
    have := T.hL_pos s; have := (T.h_in s).2.1; omega
  have h10L2M : 10 * L * 2 ^ M ≤ i_s := by
    have h28 : 2 ^ M ≤ 8 ^ M := Nat.pow_le_pow_left (by norm_num) M
    have h1 : 10 * L * 2 ^ M ≤ 10 * L * 8 ^ M := by
      calc 10 * L * 2 ^ M = (10 * L) * 2 ^ M := by ring
        _ ≤ (10 * L) * 8 ^ M := Nat.mul_le_mul_left _ h28
        _ = 10 * L * 8 ^ M := by ring
    have h2 : 10 * L * 8 ^ M = 10 * (L * 8 ^ M) := by ring
    have h3 : 100 * L * 8 ^ M = 100 * (L * 8 ^ M) := by ring
    omega
  have hlenB_ge : R m - 3 * R (m - 1) ≤ lenB := by
    have h55 : 5 * L * 2 ^ M + 5 * L * 2 ^ M = 10 * L * 2 ^ M := by ring
    have := hhuge.1; have := hhuge.2; omega
  obtain ⟨_, _, _, ⟨_, hBb, _⟩, hBfit, hBzd, _, _, _⟩ := hB
  obtain ⟨h, hh, hne0, hned⟩ := h_iii m (T.d s) (T.topI s) jB lenB
    hm1 hmM (by omega) (T.hd_le s) hI_s_le_2 hlenB_ge
    (by omega) (by omega)
  rcases hBzd h hh with h0' | hd'
  · exact hne0 h0'
  · exact hned hd'

end GilbreathCHT

#print axioms GilbreathCHT.lema_5_1
#print axioms GilbreathCHT.monotonicidade_grosseira
#print axioms GilbreathCHT.triangulo_grande
#print axioms GilbreathCHT.blocoBom_disjunto
#print axioms GilbreathCHT.blocoBom_parentesco
#print axioms GilbreathCHT.blocoBom_heranca
#print axioms GilbreathCHT.monotonicidade_estrita_esq
#print axioms GilbreathCHT.monotonicidade_estrita_dir
#print axioms GilbreathCHT.bloco_pequeno_ou_enorme
#print axioms GilbreathCHT.teorema_1_6
