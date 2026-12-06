/-
CaixaEstrutura.lean — Formalização em Lean 4 das conclusões estruturais exatas da Caixa Completa
B_N = (N, N²] aplicadas ao sinal oscilante (assimetria DC), a Hardy–Littlewood (constante exata
2·C₂ da roda + última faixa p > N^{2/3}) e a Chowla (decomposição exata de Liouville + forma
bilinear na caixa anterior [1, N) com unicidade da matriz de determinante 2).

Teoremas principais (zero `sorry`, axiomas padrão):
1. `holder_cubo_gaps` & `dc_valor_cota_inferior` & `cancelamento_dc_implica_infinitos_minimos` :
   se existem apenas finitos mínimos (gêmeos), a assimetria DC do sinal oscilante cresce
   incondicionalmente como ≥ (P_M - P_{n₀})³ / (4 (M - n₀)²) - (P_M - P_{n₀}) - C; logo
   cancelamento DC implica infinitos mínimos.
2. `razao_densidades_roda` : para todo z ≥ 3, P(z)·t(P(z)) / φ(P(z))² = 2·∏_{3 ≤ p ≤ z} p(p-2)/(p-1)².
3. `ultima_faixa_cofator_primo` : na última faixa p > N^{2/3} de B_N = (N, N²], todo múltiplo de p
   livre de primos < p tem cofator q = n/p automaticamente primo.
4. `caixa_no_maximo_um_primo_grande` & `liouville_caixa_completa` :
   em B_N = (N, N²], todo n tem no máximo um fator primo > N, e λ(n) = λ(parteLisa N n) · ε_N(n).
5. `cofator_pequeno_na_caixa_anterior` & `unicidade_matriz_det2_caixa` & `chowla_canal_PP_bilinear` :
   no canal (P, P) de B_N, toda entrada tem a, b ∈ [1, N) (caixa anterior) com matriz única
   det [[b, a], [q₁, q₂]] = 2, reduzindo a soma de Chowla no canal (P, P) exatamente à forma
   bilinear ∑_{1 ≤ a, b < N} λ(a) λ(b) K_N(a, b).
-/
import Gilbreath.CramerGranville
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace GilbreathCHT

open Finset TeoremaInverso

/-! ## 1. Assimetria DC do sinal oscilante (Hölder incondicional ⇒ infinitos mínimos) -/

/-- Desigualdade de Hölder/Jensen discreta para o cubo: `(∑_{i ∈ s} f i) ^ 3 ≤ s.card ^ 2 * ∑_{i ∈ s} (f i) ^ 3`
para `f i ≥ 0` em `ℝ` (provada elementarmente por dois Cauchy–Schwarz). -/
theorem holder_cubo_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, (f i) ^ 3 := by
  -- 1º Cauchy–Schwarz: `(∑ f)^2 ≤ s.card * ∑ f^2`
  have hcs1 : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  -- 2º Cauchy–Schwarz: `(∑ f^2)^2 ≤ (∑ f) * (∑ f^3)` (aplicado a `√f` e `f^(3/2)`)
  have hcs2 : (∑ i ∈ s, (f i) ^ 2) ^ 2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, (f i) ^ 3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (f i)) (fun i => f i * Real.sqrt (f i))
    have hL : ∑ i ∈ s, Real.sqrt (f i) * (f i * Real.sqrt (f i)) = ∑ i ∈ s, (f i) ^ 2 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hsq := Real.mul_self_sqrt (hf i hi)
      calc Real.sqrt (f i) * (f i * Real.sqrt (f i))
          = f i * (Real.sqrt (f i) * Real.sqrt (f i)) := by ring
        _ = f i * f i := by rw [hsq]
        _ = (f i) ^ 2 := by ring
    have hR1 : ∑ i ∈ s, Real.sqrt (f i) ^ 2 = ∑ i ∈ s, f i :=
      Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hf i hi))
    have hR2 : ∑ i ∈ s, (f i * Real.sqrt (f i)) ^ 2 = ∑ i ∈ s, (f i) ^ 3 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [mul_pow, Real.sq_sqrt (hf i hi)]; ring
    rw [hL, hR1, hR2] at h
    exact h
  set S1 := ∑ i ∈ s, f i
  set S2 := ∑ i ∈ s, (f i) ^ 2
  set S3 := ∑ i ∈ s, (f i) ^ 3
  set C : ℝ := (s.card : ℝ)
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg hf
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg (fun i _ => sq_nonneg (f i))
  have hS3_nn : 0 ≤ S3 := Finset.sum_nonneg (fun i hi => pow_nonneg (hf i hi) 3)
  rcases eq_or_lt_of_le hS1_nn with h0 | hpos
  · rw [← h0, zero_pow (by norm_num : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg C) hS3_nn
  · -- De `S1^2 ≤ C * S2` ⇒ `S1^4 ≤ C^2 * S2^2 ≤ C^2 * S1 * S3`, divide por `S1 > 0`!
    have h1 : S1 ^ 4 ≤ C ^ 2 * S2 ^ 2 := by
      have hsq := pow_le_pow_left₀ (sq_nonneg S1) hcs1 2
      have e1 : (S1 ^ 2) ^ 2 = S1 ^ 4 := by ring
      have e2 : (C * S2) ^ 2 = C ^ 2 * S2 ^ 2 := by ring
      linarith
    have h2 : C ^ 2 * S2 ^ 2 ≤ C ^ 2 * (S1 * S3) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg C)
    have h3 : S1 * S1 ^ 3 ≤ S1 * (C ^ 2 * S3) := by
      have e1 : S1 * S1 ^ 3 = S1 ^ 4 := by ring
      have e2 : S1 * (C ^ 2 * S3) = C ^ 2 * (S1 * S3) := by ring
      linarith
    exact le_of_mul_le_mul_left h3 hpos

/-- Cota inferior incondicional do nível DC do valor `v_n = g_n * ((g_n / 2)^2 - 1)` sobre qualquer
bloco de `m` lacunas consecutivas `g_n ≥ 2`:
`∑_{n ∈ s} g_n * ((g_n / 2)^2 - 1) ≥ (∑ g_n)^3 / (4 * s.card^2) - ∑ g_n`. -/
theorem dc_valor_cota_inferior {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hs : s.Nonempty) :
    (∑ i ∈ s, g i) ^ 3 / (4 * (s.card : ℝ) ^ 2) - ∑ i ∈ s, g i ≤
      ∑ i ∈ s, g i * ((g i / 2) ^ 2 - 1) := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hrew : ∑ i ∈ s, g i * ((g i / 2) ^ 2 - 1) = (1 / 4 : ℝ) * (∑ i ∈ s, (g i) ^ 3) - ∑ i ∈ s, g i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hrew]
  have hh := holder_cubo_finset s g hg
  have hdiv : (∑ i ∈ s, g i) ^ 3 / (4 * (s.card : ℝ) ^ 2) ≤ (1 / 4 : ℝ) * ∑ i ∈ s, (g i) ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- Sinal oscilante `σ n = (-1) ^ #{j < n | k j = 1}` (troca de sinal exatamente a cada mínimo). -/
def sinalOscilante (k : ℕ → ℕ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((range n).filter (fun j => k j = 1)).card

lemma sinalOscilante_const_sem_minimos (k : ℕ → ℕ) (n₀ : ℕ) (hsem : ∀ j ≥ n₀, k j ≠ 1) :
    ∀ n ≥ n₀, sinalOscilante k n = sinalOscilante k n₀ := by
  intro n hn
  unfold sinalOscilante
  congr 1; congr 1
  ext j
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hj, hk1⟩
    refine ⟨?_, hk1⟩
    by_contra hge
    exact hsem j (by omega) hk1
  · rintro ⟨hj, hk1⟩
    exact ⟨by omega, hk1⟩

lemma sinalOscilante_abs (k : ℕ → ℕ) (n : ℕ) : |sinalOscilante k n| = 1 := by
  unfold sinalOscilante
  rw [abs_pow, abs_neg, abs_one, one_pow]

/-- **Teorema incondicional (Assimetria DC ⇒ Infinitos Mínimos):**
para qualquer sequência `P : ℕ → ℕ` com passos pares `P (n+1) = P n + 2 * k n` (`k n ≥ 1`), se há
apenas finitos mínimos (nenhum `j ≥ n₀` com `k j = 1`), então para todo `M > n₀` a soma DC do sinal
oscilante satisfaz a cota inferior cúbica incondicional:
`|∑_{n < M} σ(n) · 2k_n(k_n² - 1)| ≥ (P M - P n₀)³ / (4 (M - n₀)²) - (P M - P n₀) - ∑_{n < n₀} 2k_n(k_n² - 1)`.
Logo, se o cancelamento DC vale (em particular `o(X (ln X)²)` nos primos), existem infinitos mínimos! -/
theorem assimetria_dc_sem_minimos (P k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n)
    (hstep : ∀ n, P (n + 1) = P n + 2 * k n)
    (n₀ : ℕ) (hsem : ∀ j ≥ n₀, k j ≠ 1) (M : ℕ) (hM : n₀ < M) :
    ((P M : ℝ) - P n₀) ^ 3 / (4 * ((M - n₀ : ℕ) : ℝ) ^ 2) - ((P M : ℝ) - P n₀) -
      ∑ n ∈ range n₀, (2 * (k n : ℝ)) * ((k n : ℝ) ^ 2 - 1) ≤
      |∑ n ∈ range M, sinalOscilante k n * ((2 * (k n : ℝ)) * ((k n : ℝ) ^ 2 - 1))| := by
  let v : ℕ → ℝ := fun n => (2 * (k n : ℝ)) * ((k n : ℝ) ^ 2 - 1)
  have hv_nn : ∀ n, 0 ≤ v n := fun n => by
    have hk1 : (1 : ℝ) ≤ k n := by exact_mod_cast hk n
    dsimp [v]; nlinarith
  have hsplit : ∑ n ∈ range M, sinalOscilante k n * v n =
      (∑ n ∈ range n₀, sinalOscilante k n * v n) +
      (∑ n ∈ Ico n₀ M, sinalOscilante k n * v n) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.sum_Ico_consecutive _ (Nat.zero_le n₀) hM.le]
  have htail_eq : ∑ n ∈ Ico n₀ M, sinalOscilante k n * v n =
      sinalOscilante k n₀ * ∑ n ∈ Ico n₀ M, v n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [sinalOscilante_const_sem_minimos k n₀ hsem n (Finset.mem_Ico.1 hn).1]
  have hhead_le : |∑ n ∈ range n₀, sinalOscilante k n * v n| ≤ ∑ n ∈ range n₀, v n := by
    calc |∑ n ∈ range n₀, sinalOscilante k n * v n|
        ≤ ∑ n ∈ range n₀, |sinalOscilante k n * v n| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ range n₀, v n := Finset.sum_congr rfl (fun n _ => by
            rw [abs_mul, sinalOscilante_abs, one_mul, abs_of_nonneg (hv_nn n)])
  have htail_abs : |∑ n ∈ Ico n₀ M, sinalOscilante k n * v n| = ∑ n ∈ Ico n₀ M, v n := by
    rw [htail_eq, abs_mul, sinalOscilante_abs, one_mul, abs_of_nonneg (Finset.sum_nonneg (fun n _ => hv_nn n))]
  have htri : ∑ n ∈ Ico n₀ M, v n - ∑ n ∈ range n₀, v n ≤ |∑ n ∈ range M, sinalOscilante k n * v n| := by
    have h1 := abs_sub_abs_le_abs_add (∑ n ∈ Ico n₀ M, sinalOscilante k n * v n)
      (∑ n ∈ range n₀, sinalOscilante k n * v n)
    rw [add_comm, ← hsplit, htail_abs] at h1
    linarith
  -- Soma telescópica `∑_{n ∈ Ico n₀ M} 2 * k n = P M - P n₀`
  have hPmono : ∀ a b, a ≤ b → P a ≤ P b := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      rw [ha]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have := ih (by omega); have := hstep b; omega
  have htel : ∑ n ∈ Ico n₀ M, (2 * (k n : ℝ)) = (P M : ℝ) - P n₀ := by
    have hnat : ∀ m, n₀ ≤ m → ∑ n ∈ Ico n₀ m, 2 * k n = P m - P n₀ := by
      intro m hm
      induction m with
      | zero =>
        have h0 : n₀ = 0 := by omega
        rw [h0]
        simp
      | succ m ih =>
        rcases eq_or_lt_of_le hm with rfl | hlt
        · simp
        · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega), hstep m]
          have := hPmono n₀ m (by omega)
          omega
    have hcast : ((∑ n ∈ Ico n₀ M, 2 * k n : ℕ) : ℝ) = ((P M - P n₀ : ℕ) : ℝ) := by
      exact_mod_cast hnat M hM.le
    rw [Nat.cast_sub (hPmono n₀ M hM.le)] at hcast
    push_cast at hcast
    exact hcast
  have hdc := dc_valor_cota_inferior (Ico n₀ M) (fun n => 2 * (k n : ℝ))
    (fun n _ => by positivity) (Finset.nonempty_Ico.2 hM)
  rw [htel, Nat.card_Ico] at hdc
  have hv_eq : ∑ n ∈ Ico n₀ M, (2 * (k n : ℝ)) * ((2 * (k n : ℝ) / 2) ^ 2 - 1) = ∑ n ∈ Ico n₀ M, v n := by
    refine Finset.sum_congr rfl (fun n _ => ?_); dsimp [v]; ring
  rw [hv_eq] at hdc
  linarith

/-- Forma contrapositiva explícita: se para todo `n₀` existe `M > n₀` em que a soma DC do sinal
oscilante fica abaixo da cota cúbica de Hölder, então existem infinitos mínimos (`k n = 1`). -/
theorem cancelamento_dc_implica_infinitos_minimos (P k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n)
    (hstep : ∀ n, P (n + 1) = P n + 2 * k n)
    (hcancel : ∀ n₀, ∃ M > n₀,
      |∑ n ∈ range M, sinalOscilante k n * ((2 * (k n : ℝ)) * ((k n : ℝ) ^ 2 - 1))| <
      ((P M : ℝ) - P n₀) ^ 3 / (4 * ((M - n₀ : ℕ) : ℝ) ^ 2) - ((P M : ℝ) - P n₀) -
        ∑ n ∈ range n₀, (2 * (k n : ℝ)) * ((k n : ℝ) ^ 2 - 1)) :
    ∀ n₀, ∃ n ≥ n₀, k n = 1 := by
  intro n₀
  by_contra hsem
  push Not at hsem
  obtain ⟨M, hM, hlt⟩ := hcancel n₀
  have hge := assimetria_dc_sem_minimos P k hk hstep n₀ hsem M hM
  linarith

/-! ## 2. Hardy–Littlewood na Caixa Completa: constante exata `2 · C₂` na roda e última faixa `p > N^{2/3}` -/

/-- `phi (primorial z) = ∏_{p ≤ z primo} (p - 1)`. -/
lemma phi_primorial_prod (z : ℕ) :
    phi (primorial z) = ∏ p ∈ (range (z + 1)).filter Nat.Prime, (p - 1) := by
  have heq : ∀ m, phi m = Nat.totient m := fun m => by
    unfold phi Nat.totient
    rw [Nat.count_eq_card_filter_range]
    congr 1; ext a; simp only [mem_filter, mem_range, Un, Nat.coprime_comm]
  rw [heq]
  induction z with
  | zero =>
    have h0 : (range 1).filter Nat.Prime = ∅ := by decide
    unfold primorial
    rw [h0, Finset.prod_empty, Nat.totient_one, Finset.prod_empty]
  | succ z ih =>
    by_cases hp : Nat.Prime (z + 1)
    · have hfil : (range (z + 1 + 1)).filter Nat.Prime =
          insert (z + 1) ((range (z + 1)).filter Nat.Prime) := by
        ext q; simp only [mem_filter, mem_range, mem_insert]
        constructor
        · rintro ⟨hq, hqp⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hq) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, hqp⟩
        · rintro (rfl | ⟨hlt, hqp⟩)
          · exact ⟨Nat.lt_succ_self _, hp⟩
          · exact ⟨by omega, hqp⟩
      have hnotmem : z + 1 ∉ (range (z + 1)).filter Nat.Prime := by simp
      have hP : primorial (z + 1) = (z + 1) * primorial z := by
        unfold primorial; rw [hfil, Finset.prod_insert hnotmem]
      have hcop : Nat.Coprime (z + 1) (primorial z) := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        have := (hp.dvd_primorial_iff).1 hdvd
        omega
      rw [hP, Nat.totient_mul hcop, Nat.totient_prime hp, ih, hfil, Finset.prod_insert hnotmem]
    · have hfil : (range (z + 1 + 1)).filter Nat.Prime = (range (z + 1)).filter Nat.Prime := by
        ext q; simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨hq, hqp⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hq) with rfl | hlt
          · exact absurd hqp hp
          · exact ⟨hlt, hqp⟩
        · rintro ⟨hlt, hqp⟩; exact ⟨by omega, hqp⟩
      have hP : primorial (z + 1) = primorial z := by unfold primorial; rw [hfil]
      rw [hP, hfil, ih]

/-- **Constante exata de Hardy–Littlewood nascida da roda `U_{P(z)}`**: para todo `z ≥ 2`,
`P(z) · t(P(z)) / φ(P(z))² = 2 · ∏_{3 ≤ p ≤ z} p(p - 2) / (p - 1)²`. -/
theorem razao_densidades_roda (z : ℕ) (hz : 2 ≤ z) :
    ((primorial z : ℝ) * tRoda (primorial z)) / (phi (primorial z) : ℝ) ^ 2 =
      2 * ∏ p ∈ ((range (z + 1)).filter Nat.Prime).erase 2,
        ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 := by
  set S := (range (z + 1)).filter Nat.Prime
  have h2mem : 2 ∈ S := mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩
  have hP : (primorial z : ℝ) = 2 * ∏ p ∈ S.erase 2, (p : ℝ) := by
    have h1 : primorial z = 2 * ∏ p ∈ S.erase 2, p := by
      unfold primorial; exact (Finset.mul_prod_erase S id h2mem).symm
    rw [h1, Nat.cast_mul, Nat.cast_prod]; norm_num
  have ht : (tRoda (primorial z) : ℝ) = ∏ p ∈ S.erase 2, ((p : ℝ) - 2) := by
    rw [tRoda_primorial z hz, ← Finset.mul_prod_erase S _ h2mem]
    simp only [ite_true, one_mul, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hne2 : p ≠ 2 := (mem_erase.1 hp).1
    have hp2 : 2 ≤ p := (mem_filter.1 (mem_erase.1 hp).2).2.two_le
    rw [if_neg hne2, Nat.cast_sub hp2]; norm_num
  have hφ : (phi (primorial z) : ℝ) = ∏ p ∈ S.erase 2, ((p : ℝ) - 1) := by
    rw [phi_primorial_prod z, ← Finset.mul_prod_erase S _ h2mem]
    simp only [show 2 - 1 = 1 by norm_num, one_mul, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp1 : 1 ≤ p := (mem_filter.1 (mem_erase.1 hp).2).2.one_lt.le
    rw [Nat.cast_sub hp1]; norm_num
  rw [hP, ht, hφ, mul_assoc, mul_div_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]

/-- **Última faixa da Caixa Completa (`p > N^{2/3}`)**: se `p` é primo com `N² < p³` e `n = p * q`
está na caixa `(N, N²]` sem nenhum fator primo `< p`, então o cofator `q` é **automaticamente primo**! -/
theorem ultima_faixa_cofator_primo {N p q : ℕ} (hband : N ^ 2 < p ^ 3)
    (hle : p * q ≤ N ^ 2) (hfree : ∀ r, Nat.Prime r → r < p → ¬ r ∣ p * q)
    (hq1 : 1 < q) : Nat.Prime q := by
  have hq_lt : q < p ^ 2 := by
    have h1 : p * q < p * p ^ 2 := by
      have : p ^ 3 = p * p ^ 2 := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  -- Se `q` fosse composto, teria um fator primo `r ≤ √q < p`, dividindo `p * q`!
  by_contra hnp
  have hr := Nat.minFac_prime (by omega : q ≠ 1)
  have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have hr_lt : q.minFac < p := by
    by_contra hge; push Not at hge
    have : p ^ 2 ≤ q.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  exact hfree q.minFac hr hr_lt (dvd_mul_of_dvd_right (Nat.minFac_dvd q) p)

/-! ## 3. Decomposição exata de Chowla / Liouville na Caixa Completa `B_N = (N, N²]` -/

/-- Função de Liouville `λ(n) = (-1)^(Ω(n))` (para `n ≥ 1`, usando `n.primeFactorsList.length`). -/
def liouville (n : ℕ) : ℤ := (-1 : ℤ) ^ n.primeFactorsList.length

lemma liouville_one : liouville 1 = 1 := by simp [liouville]

lemma liouville_prime {p : ℕ} (hp : Nat.Prime p) : liouville p = -1 := by
  simp [liouville, Nat.primeFactorsList_prime hp]

lemma liouville_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    liouville (a * b) = liouville a * liouville b := by
  unfold liouville
  rw [← pow_add]
  congr 1
  exact (Nat.perm_primeFactorsList_mul ha hb).length_eq.trans (List.length_append)

/-- Parte `N`-lisa de `n`: produto de todas as potências de primos `≤ N` que dividem `n`. -/
def parteLisa (N n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ≤ N), p ^ (n.factorization p)

/-- Cofator grande de `n` na caixa `N`: produto dos fatores primos `> N` de `n`. -/
def cofatorGrande (N n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (N < ·), p ^ (n.factorization p)

lemma parteLisa_pos (N n : ℕ) : 0 < parteLisa N n := by
  unfold parteLisa
  refine Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos _)

lemma cofatorGrande_pos (N n : ℕ) : 0 < cofatorGrande N n := by
  unfold cofatorGrande
  refine Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos _)

lemma parteLisa_mul_cofatorGrande (N n : ℕ) (hn : n ≠ 0) :
    parteLisa N n * cofatorGrande N n = n := by
  unfold parteLisa cofatorGrande
  have hpart := Finset.prod_filter_mul_prod_filter_not n.primeFactors (· ≤ N)
    (fun p => p ^ n.factorization p)
  have hnot : n.primeFactors.filter (fun p => ¬ p ≤ N) = n.primeFactors.filter (N < ·) := by
    ext p; simp only [mem_filter, not_le]
  rw [hnot] at hpart
  rw [hpart]
  exact Nat.prod_factorization_pow_eq_self hn

/-- **Propriedade fundamental da Caixa Completa `B_N = (N, N²]`**: para todo `n ∈ (N, N²]`,
ou `cofatorGrande N n = 1` (`n` é `N`-liso) ou `cofatorGrande N n` é **um único primo `> N`**! -/
theorem caixa_no_maximo_um_primo_grande {N n : ℕ} (hn0 : 0 < n) (hn : n ≤ N ^ 2) :
    cofatorGrande N n = 1 ∨ (Nat.Prime (cofatorGrande N n) ∧ N < cofatorGrande N n) := by
  set S := n.primeFactors.filter (N < ·)
  by_cases hS : S = ∅
  · left; unfold cofatorGrande; rw [show n.primeFactors.filter (N < ·) = ∅ from hS, Finset.prod_empty]
  · right
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
    obtain ⟨p, hp⟩ := hne
    have hp_mem : p ∈ n.primeFactors := (mem_filter.1 hp).1
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
    have hp_gt : N < p := (mem_filter.1 hp).2
    have hfac_ge1 : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp_mem)
    -- `p^(n.factorization p)` divide `n`, logo `n.factorization p = 1` (senão `p^2 > N^2 ≥ n`!)
    have hfac_eq1 : n.factorization p = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ n.factorization p := by omega
      have hdvd : p ^ 2 ∣ n := dvd_trans (Nat.pow_dvd_pow p hge2) (Nat.ordProj_dvd n p)
      have hle : p ^ 2 ≤ n := Nat.le_of_dvd hn0 hdvd
      have hgt : N ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hp_gt (by norm_num)
      omega
    -- E `S` só pode conter `p` (senão outro `q ∈ S` daria `p * q > N^2 ≥ n`!)
    have hS_eq : S = {p} := by
      ext q
      simp only [mem_singleton]
      constructor
      · intro hq
        by_contra hqp
        have hq_mem : q ∈ n.primeFactors := (mem_filter.1 hq).1
        have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
        have hq_gt : N < q := (mem_filter.1 hq).2
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).2 (Ne.symm hqp)
        have hdvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors hp_mem) (Nat.dvd_of_mem_primeFactors hq_mem)
        have hle : p * q ≤ n := Nat.le_of_dvd hn0 hdvd
        have hgt : N ^ 2 < p * q := by nlinarith
        omega
      · rintro rfl; exact hp
    have hval : cofatorGrande N n = p := by
      unfold cofatorGrande
      rw [show n.primeFactors.filter (N < ·) = {p} from hS_eq, Finset.prod_singleton, hfac_eq1, pow_one]
    rw [hval]
    exact ⟨hp_prime, hp_gt⟩

/-- **Identidade exata de Liouville na Caixa Completa `B_N = (N, N²]`**:
`λ(n) = λ(parteLisa N n)` se `n` é `N`-liso, e `λ(n) = -λ(parteLisa N n)` caso contrário! -/
theorem liouville_caixa_completa {N n : ℕ} (hn0 : 0 < n) (hn : n ≤ N ^ 2) :
    liouville n = liouville (parteLisa N n) * (if cofatorGrande N n = 1 then 1 else -1) := by
  have hmul := parteLisa_mul_cofatorGrande N n hn0.ne'
  conv_lhs => rw [← hmul]
  rw [liouville_mul (parteLisa_pos N n).ne' (cofatorGrande_pos N n).ne']
  rcases caixa_no_maximo_um_primo_grande hn0 hn with h1 | ⟨hp, _⟩
  · rw [if_pos h1, h1, liouville_one]
  · rw [if_neg hp.ne_one, liouville_prime hp]

/-- **A parte `N`-lisa de todo não-`N`-liso em `B_N` mora estritamente dentro da caixa anterior `[1, N)`!** -/
theorem cofator_pequeno_na_caixa_anterior {N n : ℕ} (hn0 : 0 < n) (hn : n ≤ N ^ 2)
    (hbig : cofatorGrande N n ≠ 1) :
    1 ≤ parteLisa N n ∧ parteLisa N n < N := by
  refine ⟨parteLisa_pos N n, ?_⟩
  rcases caixa_no_maximo_um_primo_grande hn0 hn with h1 | ⟨_, hgt⟩
  · exact absurd h1 hbig
  · have hmul := parteLisa_mul_cofatorGrande N n hn0.ne'
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0] at hn; simp at hn; omega
    by_contra hge; push Not at hge
    have hprod : N * N < parteLisa N n * cofatorGrande N n := by
      have h1 : N * N < N * cofatorGrande N n := Nat.mul_lt_mul_of_pos_left hgt hNpos
      have h2 : N * cofatorGrande N n ≤ parteLisa N n * cofatorGrande N n :=
        Nat.mul_le_mul_right _ hge
      omega
    rw [hmul] at hprod
    have hsq : N ^ 2 = N * N := sq N
    omega

/-- **Unicidade exata da matriz de determinante 2 na Caixa Completa**: para quaisquer dois primos
`q₁, q₂ > N` e quaisquer `a, b, a', b' ∈ [1, N)`, se `b * q₂ - a * q₁ = 2` e `b' * q₂ - a' * q₁ = 2`,
então `a = a'` e `b = b'`. -/
theorem unicidade_matriz_det2_caixa {N q₁ q₂ a b a' b' : ℕ}
    (hq1 : Nat.Prime q₁) (hq2 : Nat.Prime q₂) (hN1 : N < q₁) (hN2 : N < q₂)
    (ha : a < N) (hb : b < N) (hb' : b' < N)
    (h1 : (b : ℤ) * q₂ - (a : ℤ) * q₁ = 2)
    (h2 : (b' : ℤ) * q₂ - (a' : ℤ) * q₁ = 2) :
    a = a' ∧ b = b' := by
  have hneq : q₁ ≠ q₂ := by
    intro heq; subst heq
    have hdvd : (q₁ : ℤ) ∣ 2 := ⟨(b : ℤ) - a, by linarith⟩
    have hle : q₁ ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.1 hdvd)
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    rw [ha0, hb0] at h1; norm_num at h1
  have hcop : IsCoprime (q₁ : ℤ) (q₂ : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq1 hq2).2 hneq)
  have hdiff : ((b : ℤ) - b') * q₂ = ((a : ℤ) - a') * q₁ := by linarith
  have hdvd_b : (q₁ : ℤ) ∣ ((b : ℤ) - b') :=
    hcop.dvd_of_dvd_mul_right ⟨(a : ℤ) - a', by linarith⟩
  obtain ⟨c, hc⟩ := hdvd_b
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with hlt | rfl | hgt
    · nlinarith
    · rfl
    · nlinarith
  rw [hc0, mul_zero] at hc
  have hbb : b = b' := by omega
  have haa : a = a' := by
    have : ((a : ℤ) - a') * q₁ = 0 := by rw [← hdiff, hbb]; ring
    rcases mul_eq_zero.1 this with h0 | hq0
    · omega
    · exact absurd (by exact_mod_cast hq0 : q₁ = 0) hq1.ne_zero
  exact ⟨haa, hbb⟩

/-- **Propriedade exata dos pares no canal `(P, P)` da Caixa Completa**:
para todo `n ∈ (N, N² - 2]` com `cofatorGrande N n ≠ 1` e `cofatorGrande N (n + 2) ≠ 1`,
pondo `a = parteLisa N n`, `b = parteLisa N (n + 2)`, `q₁ = cofatorGrande N n`, `q₂ = cofatorGrande N (n + 2)`:
1. `a, b ∈ [1, N)` (mora estritamente dentro da caixa anterior!);
2. `q₁, q₂` são primos `> N`;
3. `b * q₂ - a * q₁ = 2` (matriz de determinante 2);
4. `λ(n) * λ(n + 2) = λ(a) * λ(b)`. -/
theorem canal_PP_estrutura {N n : ℕ} (hn1 : N < n) (hn2 : n + 2 ≤ N ^ 2)
    (h1 : cofatorGrande N n ≠ 1) (h2 : cofatorGrande N (n + 2) ≠ 1) :
    let a := parteLisa N n
    let b := parteLisa N (n + 2)
    let q₁ := cofatorGrande N n
    let q₂ := cofatorGrande N (n + 2)
    (1 ≤ a ∧ a < N) ∧ (1 ≤ b ∧ b < N) ∧
    (Nat.Prime q₁ ∧ N < q₁) ∧ (Nat.Prime q₂ ∧ N < q₂) ∧
    ((b : ℤ) * q₂ - (a : ℤ) * q₁ = 2) ∧
    (liouville n * liouville (n + 2) = liouville a * liouville b) := by
  have hn0 : 0 < n := by omega
  have hn20 : 0 < n + 2 := by omega
  have hn_le : n ≤ N ^ 2 := by omega
  have ha := cofator_pequeno_na_caixa_anterior hn0 hn_le h1
  have hb := cofator_pequeno_na_caixa_anterior hn20 hn2 h2
  have hq1 : Nat.Prime (cofatorGrande N n) ∧ N < cofatorGrande N n := by
    rcases caixa_no_maximo_um_primo_grande hn0 hn_le with h | h
    · exact absurd h h1
    · exact h
  have hq2 : Nat.Prime (cofatorGrande N (n + 2)) ∧ N < cofatorGrande N (n + 2) := by
    rcases caixa_no_maximo_um_primo_grande hn20 hn2 with h | h
    · exact absurd h h2
    · exact h
  have hmul1 : parteLisa N n * cofatorGrande N n = n := parteLisa_mul_cofatorGrande N n hn0.ne'
  have hmul2 : parteLisa N (n + 2) * cofatorGrande N (n + 2) = n + 2 := parteLisa_mul_cofatorGrande N (n + 2) hn20.ne'
  have hdet : ((parteLisa N (n + 2) : ℤ) * cofatorGrande N (n + 2)) -
      ((parteLisa N n : ℤ) * cofatorGrande N n) = 2 := by
    have e1 : (parteLisa N n : ℤ) * cofatorGrande N n = n := by exact_mod_cast hmul1
    have e2 : (parteLisa N (n + 2) : ℤ) * cofatorGrande N (n + 2) = (n : ℤ) + 2 := by exact_mod_cast hmul2
    linarith
  have hlam : liouville n * liouville (n + 2) = liouville (parteLisa N n) * liouville (parteLisa N (n + 2)) := by
    rw [liouville_caixa_completa hn0 hn_le, liouville_caixa_completa hn20 hn2, if_neg h1, if_neg h2]
    ring
  exact ⟨ha, hb, hq1, hq2, hdet, hlam⟩

/-- **Forma bilinear exata da soma de Chowla no canal `(P, P)` da Caixa Completa `B_N = (N, N²]`**:
no canal `PP_N = {n ∈ (N, N² - 2] | cofatorGrande N n ≠ 1 ∧ cofatorGrande N (n + 2) ≠ 1}`,
a soma de Chowla reescreve-se exatamente como forma bilinear em `λ(a) λ(b)` sobre a caixa anterior
`[1, N)²` com núcleo `K_N(a, b) = #{n ∈ PP_N | parteLisa N n = a ∧ parteLisa N (n + 2) = b}`! -/
theorem chowla_canal_PP_bilinear (N : ℕ) :
    let PP := (Ioc N (N ^ 2 - 2)).filter (fun n => cofatorGrande N n ≠ 1 ∧ cofatorGrande N (n + 2) ≠ 1)
    let K : ℕ → ℕ → ℕ := fun a b =>
      (PP.filter (fun n => parteLisa N n = a ∧ parteLisa N (n + 2) = b)).card
    ∑ n ∈ PP, liouville n * liouville (n + 2) =
      ∑ a ∈ Ico 1 N, ∑ b ∈ Ico 1 N, liouville a * liouville b * (K a b : ℤ) := by
  dsimp only
  set PP := (Ioc N (N ^ 2 - 2)).filter (fun n => cofatorGrande N n ≠ 1 ∧ cofatorGrande N (n + 2) ≠ 1)
  -- Reescreve o lado esquerdo com `liouville (parteLisa N n) * liouville (parteLisa N (n + 2))`
  have hlhs : ∑ n ∈ PP, liouville n * liouville (n + 2) =
      ∑ n ∈ PP, liouville (parteLisa N n) * liouville (parteLisa N (n + 2)) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hmem := mem_filter.1 hn
    have hIoc := mem_Ioc.1 hmem.1
    have hn2 : n + 2 ≤ N ^ 2 := by
      have hge2 : 2 ≤ N ^ 2 := by
        by_contra hlt; have : N ^ 2 - 2 = 0 := by omega
        rw [this] at hIoc; omega
      omega
    exact (canal_PP_estrutura hIoc.1 hn2 hmem.2.1 hmem.2.2).2.2.2.2.2
  rw [hlhs]
  -- Agrupa os termos por `(parteLisa N n, parteLisa N (n + 2)) ∈ (Ico 1 N) ×ˢ (Ico 1 N)`!
  have hmaps : ∀ n ∈ PP, (parteLisa N n, parteLisa N (n + 2)) ∈ (Ico 1 N) ×ˢ (Ico 1 N) := by
    intro n hn
    have hmem := mem_filter.1 hn
    have hIoc := mem_Ioc.1 hmem.1
    have hn2 : n + 2 ≤ N ^ 2 := by
      have hge2 : 2 ≤ N ^ 2 := by
        by_contra hlt; have : N ^ 2 - 2 = 0 := by omega
        rw [this] at hIoc; omega
      omega
    have hst := canal_PP_estrutura hIoc.1 hn2 hmem.2.1 hmem.2.2
    rw [Finset.mem_product, mem_Ico, mem_Ico]
    exact ⟨hst.1, hst.2.1⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := PP) (t := (Ico 1 N) ×ˢ (Ico 1 N))
    (g := fun n => (parteLisa N n, parteLisa N (n + 2)))
    (f := fun n => liouville (parteLisa N n) * liouville (parteLisa N (n + 2))) hmaps
  rw [← hfib, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  have hconst : ∑ n ∈ PP.filter (fun n => (parteLisa N n, parteLisa N (n + 2)) = (a, b)),
      liouville (parteLisa N n) * liouville (parteLisa N (n + 2)) =
      ∑ _n ∈ PP.filter (fun n => parteLisa N n = a ∧ parteLisa N (n + 2) = b),
        liouville a * liouville b := by
    refine Finset.sum_congr ?_ (fun n hn => ?_)
    · ext n; simp only [mem_filter, Prod.mk.injEq]
    · simp only [mem_filter] at hn
      rw [hn.2.1, hn.2.2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

end GilbreathCHT

#print axioms GilbreathCHT.holder_cubo_finset
#print axioms GilbreathCHT.dc_valor_cota_inferior
#print axioms GilbreathCHT.assimetria_dc_sem_minimos
#print axioms GilbreathCHT.cancelamento_dc_implica_infinitos_minimos
#print axioms GilbreathCHT.razao_densidades_roda
#print axioms GilbreathCHT.ultima_faixa_cofator_primo
#print axioms GilbreathCHT.caixa_no_maximo_um_primo_grande
#print axioms GilbreathCHT.liouville_caixa_completa
#print axioms GilbreathCHT.cofator_pequeno_na_caixa_anterior
#print axioms GilbreathCHT.unicidade_matriz_det2_caixa
#print axioms GilbreathCHT.canal_PP_estrutura
#print axioms GilbreathCHT.chowla_canal_PP_bilinear
