/-
CramerGranville.lean — Teorema 1.2 de Chase–Hunter–Tao (arXiv:2607.08712) e a sua versão no modelo de
Cramér–Granville da roda `(ℤ/Mℤ)ˣ`.

O que este arquivo prova:
* `teorema_1_2_cramer`      : Teorema 1.2 — para `aₙ ~ Geom(2/(2 + log(n+1)))` independentes, quase
                              certamente a diagonal esquerda do array de Gilbreath fica em `{0, 1}`
                              a partir de alguma linha.
* `tRoda_eq_Z`, `tRoda_primorial` : o número de mínimos da roda por volta é `Z M M` e, para `M = P(z)`,
                              `∏_{p ≤ z primo} (se p = 2 então 1 senão p - 2)`.
* `fuga_frente`, `fuga_tras` : cota de fuga 2-separada para um salto geométrico na roda, para a frente
                              e para trás: `P(lacuna ∈ A) ≤ 1 - (t/φ)·(1 - p)^φ`.
* `fugaCondicional_roda`    : o modelo da roda com resto inicial uniforme satisfaz `FugaCondicional`
                              (a direção para trás usa a reversão do tempo `Psi`, que preserva a medida).
* `gilbreath_roda_unif`, `gilbreath_roda` : para todo `M` com `6 ∣ M`, toda sequência de parâmetros com
                              `c/(2 + log(n+1)) ≤ pₙ` e `pₙ ≤ q < 1` a partir de `i₀`, e todo resto
                              inicial `r₀`, quase certamente a diagonal esquerda do array de Gilbreath das
                              lacunas normalizadas fica em `{0, 1}` a partir de alguma linha.
* `gilbreath_roda_primorial` : o mesmo para `M = P(z)`, `z ≥ 3`, com os parâmetros do Teorema 1.2.

Compilação: ver `compila.txt`.
-/
import Gilbreath.FugaGeometrica
import Gilbreath.LinhasDoCodigo
import Mathlib.Probability.Distributions.Uniform
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace GilbreathCHT

open Finset MeasureTheory ProbabilityTheory Filter TeoremaInverso
open scoped ENNReal

/-! ## 1. Teorema 1.2 (modelo de Cramér) -/

/-- Parâmetro do modelo de Cramér: `pₙ = 2 / (2 + log(n + 1))` (índice deslocado de 1). -/
noncomputable def pCramer (n : ℕ) : unitInterval :=
  ⟨2 / (2 + Real.log (n + 1)), by
    have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    constructor
    · positivity
    · rw [div_le_one (by linarith)]; linarith⟩

lemma pCramer_val (n : ℕ) : (pCramer n : ℝ) = 2 / (2 + Real.log (n + 1)) := rfl

lemma pCramer_ne_zero (n : ℕ) : pCramer n ≠ 0 := by
  intro h
  have hv : (pCramer n : ℝ) = 0 := by rw [h]; rfl
  rw [pCramer_val] at hv
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have : (0 : ℝ) < 2 / (2 + Real.log (n + 1)) := by positivity
  linarith

lemma pCramer_le_metade {n : ℕ} (hn : 8 ≤ n) : (pCramer n : ℝ) ≤ 1 / 2 := by
  rw [pCramer_val]
  have h9 : (9 : ℝ) ≤ n + 1 := by exact_mod_cast (show 9 ≤ n + 1 by omega)
  have hlog2 : 2 ≤ Real.log ((n : ℝ) + 1) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 2 < 9 := by
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      have h0 : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith
    linarith
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- O modelo aleatório de Cramér: `aₙ ~ Geom(pₙ)` independentes. -/
noncomputable def μCramer : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun n => geometricMeasure (pCramer n))

instance : IsProbabilityMeasure μCramer := by
  unfold μCramer
  infer_instance

lemma cota_cramer (i : ℕ) (A : Set ℕ) (hA : DoisSeparado A) :
    (geometricMeasure (pCramer i)).real A ≤ if i < 8 then 1 else 1 - 1 / 3 := by
  split_ifs with hi
  · rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  · have h := fuga_geom_indep (pCramer i) (pCramer_ne_zero i) A hA
    have hp := pCramer_le_metade (show 8 ≤ i by omega)
    have h2 : 1 / (2 - (pCramer i : ℝ)) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith

lemma fugaCondicional_cramer (n : ℕ) :
    FugaCondicional μCramer (fun t K => K t) (fun i => if i < 8 then 1 else 1 - 1 / 3) n where
  hρ0 := fun i _ => by split_ifs <;> norm_num
  hρ1 := fun i _ => by split_ifs <;> norm_num
  hbwd := by
    intro i hi B A hB hA hsep
    have hρ : (0 : ℝ) ≤ if i < 8 then 1 else 1 - 1 / 3 := by split_ifs <;> norm_num
    exact fuga_indep _ hi _ hρ B (fun K => A (fun t => K t))
      (fun K₁ K₂ h => hB K₁ K₂ (fun t _ ht => h t ht))
      (fun K₁ K₂ h => hA _ _ (fun t _ ht => h t ht))
      (fun K v => hB _ _ (fun t hit _ => Function.update_of_ne (by omega) _ _))
      (fun K v => hA _ _ (fun t hit _ => Function.update_of_ne (by omega) _ _))
      (fun K => cota_cramer i _ (hsep _))
  hfwd := by
    intro i hi B A hB hA hsep
    have hρ : (0 : ℝ) ≤ if i < 8 then 1 else 1 - 1 / 3 := by split_ifs <;> norm_num
    exact fuga_indep _ hi _ hρ B (fun K => A (fun t => K t))
      (fun K₁ K₂ h => hB K₁ K₂ (fun t ht => h t (by omega)))
      (fun K₁ K₂ h => hA _ _ (fun t ht => h t (by omega)))
      (fun K v => hB _ _ (fun t ht => Function.update_of_ne (by omega) _ _))
      (fun K v => hA _ _ (fun t ht => Function.update_of_ne (by omega) _ _))
      (fun K => cota_cramer i _ (hsep _))

/-- **Teorema 1.2 de Chase–Hunter–Tao** (modelo aleatório de Cramér). -/
theorem teorema_1_2_cramer :
    ∀ᵐ K ∂μCramer, ∀ᶠ n in atTop, E (fun t => K t) (n - 1) 0 ≤ 1 := by
  obtain ⟨δ, hδ, hthm⟩ := teorema_1_3_geral (1 / 3) (by norm_num) (by norm_num)
  exact hthm (μ := μCramer) (fun t K => K t) 8
    (cauda_geom_ae pCramer pCramer_ne_zero 2 (by norm_num) (fun n => le_of_eq (pCramer_val n).symm) hδ)
    fugaCondicional_cramer

/-! ## 2. A roda `(ℤ/Mℤ)ˣ` enumerada em `ℕ` -/

section Roda

variable (M : ℕ)

/-- `m` é unidade da roda de módulo `M`. -/
abbrev Un (m : ℕ) : Prop := Nat.Coprime m M

/-- `g M k` = a `k`-ésima unidade (`k = 0, 1, 2, …`), em ordem crescente. -/
noncomputable def g (k : ℕ) : ℕ := Nat.nth (Un M) k

/-- `φ(M)` = número de unidades por volta. -/
def phi : ℕ := Nat.count (Un M) M

/-- Mínimo da roda na posição `x`: a unidade seguinte está a distância 2. -/
abbrev Qm (x : ℕ) : Prop := g M (x + 1) = g M x + 2

/-- `t(M)` = número de mínimos por volta. -/
noncomputable def tRoda : ℕ := Nat.count (Qm M) (phi M)

lemma un_infinito (hM : 0 < M) : (setOf (Un M)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨1 + M * (a + 1), ?_, ?_⟩
  · show Nat.Coprime (1 + M * (a + 1)) M
    rw [Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left M
  · nlinarith

lemma un_periodico (m : ℕ) : Un M (m + M) ↔ Un M m := Nat.coprime_add_self_left

lemma count_un_add (m : ℕ) : Nat.count (Un M) (m + M) = Nat.count (Un M) m + phi M := by
  induction m with
  | zero => simp [phi]
  | succ m ih =>
    rw [show m + 1 + M = (m + M) + 1 by ring, Nat.count_succ, Nat.count_succ, ih]
    by_cases h : Un M m
    · rw [if_pos ((un_periodico M m).2 h), if_pos h]; ring
    · rw [if_neg (fun h' => h ((un_periodico M m).1 h')), if_neg h]; ring

lemma g_mem (hM : 0 < M) (k : ℕ) : Un M (g M k) := Nat.nth_mem_of_infinite (un_infinito M hM) k

lemma count_g (hM : 0 < M) (k : ℕ) : Nat.count (Un M) (g M k) = k :=
  Nat.count_nth_of_infinite (un_infinito M hM) k

lemma g_count {m : ℕ} (hm : Un M m) : g M (Nat.count (Un M) m) = m := Nat.nth_count hm

lemma g_strictMono (hM : 0 < M) : StrictMono (g M) := Nat.nth_strictMono (un_infinito M hM)

lemma g_add_phi (hM : 0 < M) (k : ℕ) : g M (k + phi M) = g M k + M := by
  have h1 : Un M (g M k + M) := (un_periodico M _).2 (g_mem M hM k)
  have h2 : Nat.count (Un M) (g M k + M) = k + phi M := by rw [count_un_add, count_g M hM]
  rw [← h2, g_count M h1]

lemma g_add_phi_mul (hM : 0 < M) (k j : ℕ) : g M (k + phi M * j) = g M k + M * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show k + phi M * (j + 1) = (k + phi M * j) + phi M by ring, g_add_phi M hM, ih]
    ring

lemma un_impar (h2 : 2 ∣ M) {m : ℕ} (hm : Un M m) : m % 2 = 1 := by
  by_contra h
  exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) (show 2 ∣ m by omega) h2 hm

lemma g_passo (hM : 0 < M) (h2 : 2 ∣ M) (k : ℕ) : g M k + 2 ≤ g M (k + 1) := by
  have h1 := g_strictMono M hM (show k < k + 1 by omega)
  have ha := un_impar M h2 (g_mem M hM k)
  have hb := un_impar M h2 (g_mem M hM (k + 1))
  omega

lemma g_ge (hM : 0 < M) (h2 : 2 ∣ M) (k j : ℕ) : g M k + 2 ≤ g M (k + j + 1) :=
  le_trans (g_passo M hM h2 k) ((g_strictMono M hM).monotone (by omega))

lemma phi_pos (hM : 0 < M) : 0 < phi M := by
  unfold phi
  rcases Nat.lt_or_ge 1 M with h | h
  · have h1 : Un M 1 := Nat.coprime_one_left M
    have hc : Nat.count (Un M) 2 ≤ Nat.count (Un M) M := Nat.count_monotone _ h
    have hc2 : 0 < Nat.count (Un M) 2 := by
      rw [Nat.count_succ, if_pos h1]
      omega
    omega
  · have hM1 : M = 1 := by omega
    subst hM1
    decide

instance phi_neZero [NeZero M] : NeZero (phi M) :=
  ⟨(phi_pos M (Nat.pos_of_ne_zero (NeZero.ne M))).ne'⟩

lemma Q_periodico (hM : 0 < M) (x : ℕ) : Qm M (x + phi M) ↔ Qm M x := by
  show g M (x + phi M + 1) = g M (x + phi M) + 2 ↔ g M (x + 1) = g M x + 2
  rw [show x + phi M + 1 = (x + 1) + phi M by ring, g_add_phi M hM, g_add_phi M hM]
  constructor <;> intro h <;> omega

lemma Q_add_mul (hM : 0 < M) (y j : ℕ) : Qm M (y + phi M * j) ↔ Qm M y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show y + phi M * (j + 1) = (y + phi M * j) + phi M by ring, Q_periodico M hM]
    exact ih

lemma Q_mod (hM : 0 < M) (x : ℕ) : Qm M x ↔ Qm M (x % phi M) := by
  have h := Q_add_mul M hM (x % phi M) (x / phi M)
  rw [Nat.mod_add_div] at h
  exact h

/-- Dois mínimos consecutivos dariam três unidades `m, m + 2, m + 4`; uma delas é múltipla de 3. -/
lemma Q_sep (hM : 0 < M) (h3 : 3 ∣ M) (x : ℕ) (hx : Qm M x) : ¬ Qm M (x + 1) := by
  intro hx1
  have u0 := g_mem M hM x
  have u1 := g_mem M hM (x + 1)
  have u2 := g_mem M hM (x + 1 + 1)
  have e1 : g M (x + 1) = g M x + 2 := hx
  have e2 : g M (x + 1 + 1) = g M (x + 1) + 2 := hx1
  rw [e2, e1] at u2
  rw [e1] at u1
  have h3' : ∀ m, Un M m → m % 3 ≠ 0 := fun m hm h =>
    Nat.not_coprime_of_dvd_of_dvd (by norm_num) (show 3 ∣ m by omega) h3 hm
  have a0 := h3' _ u0
  have a1 := h3' _ u1
  have a2 := h3' _ u2
  omega

lemma Q_iff (hM : 0 < M) (h2 : 2 ∣ M) (x : ℕ) : Qm M x ↔ Un M (g M x + 2) := by
  constructor
  · intro h
    have e : g M (x + 1) = g M x + 2 := h
    rw [← e]
    exact g_mem M hM (x + 1)
  · intro h
    show g M (x + 1) = g M x + 2
    have hodd := un_impar M h2 (g_mem M hM x)
    have hnot : ¬ Un M (g M x + 1) := fun h' => by have := un_impar M h2 h'; omega
    have hc : Nat.count (Un M) (g M x + 2) = x + 1 := by
      rw [show g M x + 2 = (g M x + 1) + 1 by ring, Nat.count_succ, Nat.count_succ, count_g M hM,
        if_pos (g_mem M hM x), if_neg hnot]
    rw [← hc, g_count M h]

/-- Há pelo menos um mínimo por volta: `M - 1` e `M + 1` são unidades. -/
lemma tRoda_pos (hM : 0 < M) (h2 : 2 ∣ M) : 0 < tRoda M := by
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hu : Un M (M - 1) := by
    show Nat.Coprime (M - 1) M
    exact (Nat.coprime_self_sub_left (show 1 ≤ M by omega)).2 (Nat.coprime_one_left M)
  have hu2 : Un M (M - 1 + 2) := by
    show Nat.Coprime (M - 1 + 2) M
    rw [show M - 1 + 2 = 1 + M by omega, Nat.coprime_add_self_left]
    exact Nat.coprime_one_left M
  have hgx : g M (Nat.count (Un M) (M - 1)) = M - 1 := g_count M hu
  have hQ : Qm M (Nat.count (Un M) (M - 1)) := (Q_iff M hM h2 _).2 (by rw [hgx]; exact hu2)
  have hxlt : Nat.count (Un M) (M - 1) < phi M := Nat.count_strict_mono hu (by omega)
  have hmono : Nat.count (Qm M) (Nat.count (Un M) (M - 1) + 1) ≤ Nat.count (Qm M) (phi M) :=
    Nat.count_monotone _ hxlt
  rw [Nat.count_succ, if_pos hQ] at hmono
  unfold tRoda
  omega

lemma tRoda_le_phi : tRoda M ≤ phi M := Nat.count_le _

/-- **Contagem exata dos mínimos por volta**: `t(M) = Z M M` (contagem do código do crivo). -/
theorem tRoda_eq_Z (hM : 0 < M) (h2 : 2 ∣ M) : tRoda M = LinhasDoCodigo.Z M M := by
  unfold tRoda LinhasDoCodigo.Z
  rw [Nat.count_eq_card_filter_range, Finset.sum_boole, Nat.cast_id]
  apply Finset.card_bij' (fun x _ => g M x) (fun m _ => Nat.count (Un M) m)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨Nat.nth_lt_of_lt_count hx.1, g_mem M hM x, (Q_iff M hM h2 x).1 hx.2⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    refine ⟨Nat.count_strict_mono hm.2.1 hm.1, ?_⟩
    rw [Q_iff M hM h2, g_count M hm.2.1]
    exact hm.2.2
  · intro x _
    exact count_g M hM x
  · intro m hm
    simp only [Finset.mem_filter] at hm
    exact g_count M hm.2.1

end Roda

instance primorial_neZero (z : ℕ) : NeZero (primorial z) := ⟨primorial_ne_zero z⟩

/-- Para `M = P(z)`: `t(P(z)) = ∏_{p ≤ z primo} (se p = 2 então 1 senão p - 2)`. -/
theorem tRoda_primorial (z : ℕ) (hz : 2 ≤ z) :
    tRoda (primorial z) = ∏ p ∈ (range (z + 1)).filter Nat.Prime, (if p = 2 then 1 else p - 2) := by
  rw [tRoda_eq_Z _ (primorial_pos z) ((Nat.prime_two.dvd_primorial_iff).2 hz),
    LinhasDoCodigo.contagem_nas_posicoes]

/-! ## 3. Fuga na roda, para a frente e para trás -/

lemma count_congr' {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ k, p k ↔ q k)
    (n : ℕ) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
    Finset.filter_congr (fun k _ => h k)]

/-- Uma bijeção de `ZMod φ` não muda a contagem de um predicado sobre os representantes. -/
lemma count_equiv_zmod (φ : ℕ) [NeZero φ] (Q : ℕ → Prop) [DecidablePred Q] (σ : ZMod φ ≃ ZMod φ) :
    Nat.count (fun k => Q (σ (k : ZMod φ)).val) φ = Nat.count Q φ := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply Finset.card_bij' (fun (k : ℕ) _ => (σ (k : ZMod φ)).val)
    (fun (y : ℕ) _ => (σ.symm (y : ZMod φ)).val)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨ZMod.val_lt _, hk.2⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
    refine ⟨ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val, Equiv.apply_symm_apply, ZMod.val_natCast_of_lt hy.1]
    exact hy.2
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    rw [ZMod.natCast_zmod_val, Equiv.symm_apply_apply, ZMod.val_natCast_of_lt hk.1]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    rw [ZMod.natCast_zmod_val, Equiv.apply_symm_apply, ZMod.val_natCast_of_lt hy.1]

section Modelo

variable (M : ℕ) [NeZero M]

/-- Lacuna normalizada a partir da unidade de índice `c` (módulo `φ`), saltando `k` unidades:
`(g(c + k + 1) - g(c))/2 - 1`. -/
noncomputable def H (c : ZMod (phi M)) (k : ℕ) : ℕ := (g M (c.val + k + 1) - g M c.val - 2) / 2

lemma H_nat (s k : ℕ) : H M (s : ZMod (phi M)) k = (g M (s + k + 1) - g M s - 2) / 2 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  unfold H
  rw [ZMod.val_natCast]
  have hd := Nat.mod_add_div s (phi M)
  have h1 : g M (s + k + 1) = g M (s % phi M + k + 1) + M * (s / phi M) := by
    rw [← g_add_phi_mul M hM]
    congr 1
    omega
  have h2 : g M s = g M (s % phi M) + M * (s / phi M) := by
    rw [← g_add_phi_mul M hM]
    congr 1
    omega
  rw [h1, h2]
  generalize M * (s / phi M) = c
  omega

lemma H_le (c : ZMod (phi M)) (k : ℕ) : H M c k ≤ M * (k + 1) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  unfold H
  have hk : k + 1 ≤ phi M * (k + 1) := Nat.le_mul_of_pos_left (k + 1) (phi_pos M hM)
  have h1 : g M (c.val + k + 1) ≤ g M (c.val + phi M * (k + 1)) :=
    (g_strictMono M hM).monotone (by omega)
  rw [g_add_phi_mul M hM] at h1
  generalize M * (k + 1) = B at h1 ⊢
  omega

/-- **Fuga para a frente na roda.** -/
theorem fuga_frente (h2 : 2 ∣ M) (h3 : 3 ∣ M) (p : unitInterval) (hp : p ≠ 0)
    (c : ZMod (phi M)) (A : Set ℕ) (hA : DoisSeparado A) :
    (geometricMeasure p).real {k | H M c k ∈ A} ≤
      1 - (tRoda M / phi M : ℝ) * (1 - (p : ℝ)) ^ phi M := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hS_iff : ∀ k : ℕ, Qm M (c + 1 + (k : ZMod (phi M))).val ↔ Qm M (c.val + k + 1) := by
    intro k
    have hc : c + 1 + (k : ZMod (phi M)) = ((c.val + k + 1 : ℕ) : ZMod (phi M)) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [hc, ZMod.val_natCast, ← Q_mod M hM]
  apply fuga_periodica p hp (H M c) A hA {k | Qm M (c + 1 + (k : ZMod (phi M))).val} (phi M) (tRoda M)
    (phi_pos M hM)
  · intro k hk
    have hq : g M (c.val + k + 1 + 1) = g M (c.val + k + 1) + 2 := (hS_iff k).1 hk
    have hge := g_ge M hM h2 c.val k
    unfold H
    rw [show c.val + (k + 1) + 1 = c.val + k + 1 + 1 by ring, hq]
    omega
  · intro k hk hk1
    have a := (hS_iff k).1 hk
    have b := (hS_iff (k + 1)).1 hk1
    rw [show c.val + (k + 1) + 1 = (c.val + k + 1) + 1 by ring] at b
    exact Q_sep M hM h3 _ a b
  · intro k
    simp only [Set.mem_setOf_eq]
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · unfold tRoda
    rw [← count_equiv_zmod (phi M) (Qm M) (Equiv.addLeft (c + 1))]
    apply le_of_eq
    apply count_congr'
    intro k
    simp only [Set.mem_setOf_eq, Equiv.coe_addLeft]

/-- **Fuga para trás na roda**: a lacuna que termina na unidade de índice `c`. -/
theorem fuga_tras (h2 : 2 ∣ M) (h3 : 3 ∣ M) (p : unitInterval) (hp : p ≠ 0)
    (c : ZMod (phi M)) (A : Set ℕ) (hA : DoisSeparado A) :
    (geometricMeasure p).real {v | H M (c - ((v + 1 : ℕ) : ZMod (phi M))) v ∈ A} ≤
      1 - (tRoda M / phi M : ℝ) * (1 - (p : ℝ)) ^ phi M := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hφ := phi_pos M hM
  apply fuga_periodica p hp (fun v => H M (c - ((v + 1 : ℕ) : ZMod (phi M))) v) A hA
    {v | Qm M (c - 2 - (v : ZMod (phi M))).val} (phi M) (tRoda M) hφ
  · intro v hv
    simp only [Set.mem_setOf_eq] at hv
    set y := (c - 2 - (v : ZMod (phi M))).val with hy
    have hyc : ((y : ℕ) : ZMod (phi M)) = c - 2 - (v : ZMod (phi M)) := ZMod.natCast_zmod_val _
    have e1 : c - ((v + 1 + 1 : ℕ) : ZMod (phi M)) = ((y : ℕ) : ZMod (phi M)) := by
      rw [hyc]; push_cast; ring
    have e2 : c - ((v + 1 : ℕ) : ZMod (phi M)) = ((y + 1 : ℕ) : ZMod (phi M)) := by
      push_cast; rw [hyc]; ring
    show H M (c - ((v + 1 + 1 : ℕ) : ZMod (phi M))) (v + 1) =
      H M (c - ((v + 1 : ℕ) : ZMod (phi M))) v + 1
    rw [e1, e2, H_nat, H_nat]
    have hq : g M (y + 1) = g M y + 2 := hv
    have hge := g_ge M hM h2 (y + 1) v
    rw [show y + (v + 1) + 1 = y + 1 + v + 1 by ring]
    omega
  · intro v hv hv1
    simp only [Set.mem_setOf_eq] at hv hv1
    set y := (c - 2 - (v : ZMod (phi M))).val with hy
    have hyc : ((y : ℕ) : ZMod (phi M)) = c - 2 - (v : ZMod (phi M)) := ZMod.natCast_zmod_val _
    have hz : (c - 2 - ((v + 1 : ℕ) : ZMod (phi M))) = ((y + phi M - 1 : ℕ) : ZMod (phi M)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ y + phi M), Nat.cast_add y (phi M), ZMod.natCast_self, hyc]
      push_cast
      ring
    rw [hz, ZMod.val_natCast, ← Q_mod M hM] at hv1
    have hv' : Qm M (y + phi M) := (Q_periodico M hM y).2 hv
    rw [show y + phi M = (y + phi M - 1) + 1 by omega] at hv'
    exact Q_sep M hM h3 _ hv1 hv'
  · intro v
    simp only [Set.mem_setOf_eq]
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · unfold tRoda
    rw [← count_equiv_zmod (phi M) (Qm M) (Equiv.subLeft (c - 2))]
    apply le_of_eq
    apply count_congr'
    intro k
    simp only [Set.mem_setOf_eq, Equiv.subLeft_apply]

/-! ## 4. O modelo de Cramér–Granville da roda -/

/-- Índice, módulo `φ`, da unidade de partida do passo `t` (partindo do índice `r`). -/
def posR (r : ZMod (phi M)) (K : ℕ → ℕ) (t : ℕ) : ZMod (phi M) :=
  r + ∑ j ∈ range t, ((K j + 1 : ℕ) : ZMod (phi M))

/-- As lacunas normalizadas do modelo da roda. -/
noncomputable def XR (t : ℕ) (ω : ZMod (phi M) × (ℕ → ℕ)) : ℕ := H M (posR M ω.1 ω.2 t) (ω.2 t)

/-- Os "primos" aleatórios do modelo: partindo da unidade de índice `r`, cada passo salta
`K t` unidades e para na seguinte. -/
noncomputable def primoR (ω : ZMod (phi M) × (ℕ → ℕ)) (t : ℕ) : ℕ :=
  g M (ω.1.val + ∑ j ∈ range t, (ω.2 j + 1))

/-- Resto inicial uniforme. -/
noncomputable def μ₀R : Measure (ZMod (phi M)) := (PMF.uniformOfFintype (ZMod (phi M))).toMeasure

instance : IsProbabilityMeasure (μ₀R M) := by
  unfold μ₀R
  infer_instance

/-- O modelo: resto inicial uniforme e saltos `K t ~ Geom(p t)` independentes. -/
noncomputable def μR (p : ℕ → unitInterval) : Measure (ZMod (phi M) × (ℕ → ℕ)) :=
  (μ₀R M).prod (Measure.infinitePi (fun n => geometricMeasure (p n)))

instance (p : ℕ → unitInterval) : IsProbabilityMeasure (μR M p) := by
  unfold μR
  infer_instance

lemma posR_eq_cast (r : ZMod (phi M)) (K : ℕ → ℕ) (t : ℕ) :
    posR M r K t = ((r.val + ∑ j ∈ range t, (K j + 1) : ℕ) : ZMod (phi M)) := by
  unfold posR
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- As `XR` são exatamente as lacunas normalizadas `(q_{t+1} - q_t)/2 - 1` dos primos aleatórios. -/
theorem XR_eq_lacuna (h2 : 2 ∣ M) (ω : ZMod (phi M) × (ℕ → ℕ)) (t : ℕ) :
    XR M t ω = (primoR M ω (t + 1) - primoR M ω t) / 2 - 1 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  unfold XR primoR
  rw [posR_eq_cast, H_nat, Finset.sum_range_succ,
    show ω.1.val + (∑ j ∈ range t, (ω.2 j + 1) + (ω.2 t + 1)) =
      (ω.1.val + ∑ j ∈ range t, (ω.2 j + 1)) + ω.2 t + 1 by ring]
  have := g_ge M hM h2 (ω.1.val + ∑ j ∈ range t, (ω.2 j + 1)) (ω.2 t)
  omega

omit [NeZero M] in
lemma posR_depende (r : ZMod (phi M)) (K₁ K₂ : ℕ → ℕ) (t : ℕ) (h : ∀ j < t, K₁ j = K₂ j) :
    posR M r K₁ t = posR M r K₂ t := by
  unfold posR
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.1 hj)])

omit [NeZero M] in
lemma XR_depende (t : ℕ) {ω₁ ω₂ : ZMod (phi M) × (ℕ → ℕ)} (h1 : ω₁.1 = ω₂.1)
    (h2 : ∀ j ≤ t, ω₁.2 j = ω₂.2 j) : XR M t ω₁ = XR M t ω₂ := by
  unfold XR
  rw [h1, posR_depende M ω₂.1 ω₁.2 ω₂.2 t (fun j hj => h2 j hj.le), h2 t le_rfl]

lemma XR_le (t : ℕ) (ω : ZMod (phi M) × (ℕ → ℕ)) : XR M t ω ≤ M * (ω.2 t + 1) := H_le M _ _

/-- Reversão do tempo no passo `i`: a nova primeira coordenada é o índice de chegada do passo `i`. -/
def Psi (i : ℕ) (ω : ZMod (phi M) × (ℕ → ℕ)) : ZMod (phi M) × (ℕ → ℕ) :=
  (ω.1 - ∑ j ∈ range (i + 1), ((ω.2 j + 1 : ℕ) : ZMod (phi M)), ω.2)

lemma measurable_Psi (i : ℕ) : Measurable (Psi M i) := by
  have hF : Measurable (fun K : ℕ → ℕ => ∑ j ∈ range (i + 1), ((K j + 1 : ℕ) : ZMod (phi M))) :=
    Finset.measurable_sum _ (fun j _ =>
      (Measurable.of_discrete (f := fun m : ℕ => ((m + 1 : ℕ) : ZMod (phi M)))).comp
        (measurable_pi_apply j))
  exact (measurable_fst.sub (hF.comp measurable_snd)).prodMk measurable_snd

lemma μ₀R_map_add (c : ZMod (phi M)) : (μ₀R M).map (fun r => r + c) = μ₀R M := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton a)]
  have hpre : (fun r : ZMod (phi M) => r + c) ⁻¹' {a} = {a - c} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  rw [hpre]
  unfold μ₀R
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), PMF.uniformOfFintype_apply,
    PMF.uniformOfFintype_apply]

/-- **A reversão do tempo preserva a medida** (o resto inicial é uniforme). -/
lemma Psi_preserva (p : ℕ → unitInterval) (i : ℕ) {S : Set (ZMod (phi M) × (ℕ → ℕ))}
    (hS : MeasurableSet S) : (μR M p) (Psi M i ⁻¹' S) = (μR M p) S := by
  unfold μR
  rw [Measure.prod_apply_symm (measurable_Psi M i hS), Measure.prod_apply_symm hS]
  refine lintegral_congr (fun K => ?_)
  have hpre : (fun r => (r, K)) ⁻¹' (Psi M i ⁻¹' S) =
      (fun r => r + -(∑ j ∈ range (i + 1), ((K j + 1 : ℕ) : ZMod (phi M)))) ⁻¹'
        ((fun r => (r, K)) ⁻¹' S) := by
    ext r
    simp [Psi, sub_eq_add_neg]
  rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, μ₀R_map_add]

lemma Psi_preserva_real (p : ℕ → unitInterval) (i : ℕ) {S : Set (ZMod (phi M) × (ℕ → ℕ))}
    (hS : MeasurableSet S) : (μR M p).real (Psi M i ⁻¹' S) = (μR M p).real S := by
  rw [measureReal_def, measureReal_def, Psi_preserva M p i hS]

omit [NeZero M] in
lemma XR_Psi_futuro (i t : ℕ) (hit : i < t) (ω : ZMod (phi M) × (ℕ → ℕ)) :
    XR M t (Psi M i ω) =
      H M (ω.1 + ∑ j ∈ Ico (i + 1) t, ((ω.2 j + 1 : ℕ) : ZMod (phi M))) (ω.2 t) := by
  unfold XR posR Psi
  congr 1
  rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ t by omega)]
  ring

omit [NeZero M] in
lemma XR_Psi_i (i : ℕ) (ω : ZMod (phi M) × (ℕ → ℕ)) :
    XR M i (Psi M i ω) = H M (ω.1 - ((ω.2 i + 1 : ℕ) : ZMod (phi M))) (ω.2 i) := by
  unfold XR posR Psi
  congr 1
  rw [Finset.sum_range_succ]
  ring

lemma eps_roda_le_one (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (tRoda M / phi M : ℝ) * (1 - q) ^ phi M ≤ 1 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hφ : (0 : ℝ) < phi M := by exact_mod_cast phi_pos M hM
  have ht : (tRoda M : ℝ) ≤ phi M := by exact_mod_cast tRoda_le_phi M
  have h1 : (tRoda M / phi M : ℝ) ≤ 1 := by rw [div_le_one hφ]; exact ht
  have h2 : (1 - q) ^ phi M ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  calc (tRoda M / phi M : ℝ) * (1 - q) ^ phi M ≤ 1 * 1 :=
        mul_le_mul h1 h2 (pow_nonneg (by linarith) _) zero_le_one
    _ = 1 := one_mul 1

omit [NeZero M] in
lemma cota_mono_q (q pi : ℝ) (hpi : pi ≤ q) (hq1 : q ≤ 1) :
    1 - (tRoda M / phi M : ℝ) * (1 - pi) ^ phi M ≤ 1 - (tRoda M / phi M : ℝ) * (1 - q) ^ phi M := by
  have h1 : (1 - q) ^ phi M ≤ (1 - pi) ^ phi M := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h0 : 0 ≤ (tRoda M / phi M : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h0]

/-- **Fuga condicional no modelo da roda** (para a frente e para trás). -/
theorem fugaCondicional_roda (h2 : 2 ∣ M) (h3 : 3 ∣ M) (p : ℕ → unitInterval)
    (hp0 : ∀ n, p n ≠ 0) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i₀ : ℕ)
    (hhigh : ∀ n ≥ i₀, (p n : ℝ) ≤ q) (n : ℕ) :
    FugaCondicional (μR M p) (XR M)
      (fun i => if i < i₀ then 1 else 1 - (tRoda M / phi M : ℝ) * (1 - q) ^ phi M) n where
  hρ0 := by
    intro i _
    split_ifs
    · norm_num
    · exact sub_nonneg.2 (eps_roda_le_one M q hq0 hq1)
  hρ1 := by
    intro i _
    split_ifs
    · exact le_rfl
    · have : 0 ≤ (tRoda M / phi M : ℝ) * (1 - q) ^ phi M :=
        mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
      linarith
  hbwd := by
    intro i hi B A hB hA hsep
    by_cases hi0 : i < i₀
    · rw [if_pos hi0, one_mul]
      exact measureReal_mono Set.inter_subset_left
    · rw [if_neg hi0]
      have hpi : (p i : ℝ) ≤ q := hhigh i (by omega)
      have hBdep : ∀ ω₁ ω₂ : ZMod (phi M) × (ℕ → ℕ), ω₁.1 = ω₂.1 → (∀ j < n, ω₁.2 j = ω₂.2 j) →
          (ω₁ ∈ B ↔ ω₂ ∈ B) :=
        fun ω₁ ω₂ e1 e2 => hB ω₁ ω₂ (fun t _ ht => XR_depende M t e1 (fun j hj => e2 j (by omega)))
      have hBm : MeasurableSet B := mensuravel_de_depende n B hBdep
      have hEm : MeasurableSet (B ∩ {ω | XR M i ω ∈ A (fun t => XR M t ω)}) := by
        apply mensuravel_de_depende n
        intro ω₁ ω₂ e1 e2
        have hX : ∀ t < n, XR M t ω₁ = XR M t ω₂ :=
          fun t ht => XR_depende M t e1 (fun j hj => e2 j (by omega))
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
        rw [hBdep ω₁ ω₂ e1 e2, hX i hi,
          hA (fun t => XR M t ω₁) (fun t => XR M t ω₂) (fun t _ ht => hX t ht)]
      rw [← Psi_preserva_real M p i hEm, ← Psi_preserva_real M p i hBm]
      have hpre : Psi M i ⁻¹' (B ∩ {ω | XR M i ω ∈ A (fun t => XR M t ω)}) =
          Psi M i ⁻¹' B ∩ {ω | ω.2 i ∈
            {v | H M (ω.1 - ((v + 1 : ℕ) : ZMod (phi M))) v ∈ A (fun t => XR M t (Psi M i ω))}} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
        rw [XR_Psi_i]
      rw [hpre]
      -- agreement of the reversed configurations on the coordinates below `n`
      have hPsi_dep : ∀ ω₁ ω₂ : ZMod (phi M) × (ℕ → ℕ), ω₁.1 = ω₂.1 → (∀ j < n, ω₁.2 j = ω₂.2 j) →
          ∀ t < n, XR M t (Psi M i ω₁) = XR M t (Psi M i ω₂) := by
        intro ω₁ ω₂ e1 e2 t ht
        apply XR_depende M t
        · simp only [Psi]
          rw [e1]
          congr 1
          exact Finset.sum_congr rfl (fun j hj => by
            rw [e2 j (by simp only [Finset.mem_range] at hj; omega)])
        · intro j hj
          exact e2 j (by omega)
      have hupd : ∀ (r : ZMod (phi M)) (K : ℕ → ℕ) (v t : ℕ), i < t →
          XR M t (Psi M i (r, Function.update K i v)) = XR M t (Psi M i (r, K)) := by
        intro r K v t hit
        rw [XR_Psi_futuro M i t hit, XR_Psi_futuro M i t hit]
        simp only
        rw [Function.update_of_ne (by omega)]
        congr 2
        exact Finset.sum_congr rfl (fun j hj => by
          rw [Function.update_of_ne (by simp only [Finset.mem_Ico] at hj; omega)])
      refine fuga_restrita (μ₀R M) (fun n => geometricMeasure (p n)) hi _
        (sub_nonneg.2 (eps_roda_le_one M q hq0 hq1)) (Psi M i ⁻¹' B)
        (fun ω => {v | H M (ω.1 - ((v + 1 : ℕ) : ZMod (phi M))) v ∈ A (fun t => XR M t (Psi M i ω))})
        ?_ ?_ ?_ ?_ ?_
      · intro ω₁ ω₂ e1 e2
        simp only [Set.mem_preimage]
        exact hB _ _ (fun t _ ht => hPsi_dep ω₁ ω₂ e1 e2 t ht)
      · intro ω₁ ω₂ e1 e2
        ext v
        simp only [Set.mem_setOf_eq]
        rw [e1, hA (fun t => XR M t (Psi M i ω₁)) (fun t => XR M t (Psi M i ω₂))
          (fun t _ ht => hPsi_dep ω₁ ω₂ e1 e2 t ht)]
      · intro r K v
        simp only [Set.mem_preimage]
        exact hB _ _ (fun t hit _ => hupd r K v t hit)
      · intro r K v
        ext w
        simp only [Set.mem_setOf_eq]
        rw [hA (fun t => XR M t (Psi M i (r, Function.update K i v)))
          (fun t => XR M t (Psi M i (r, K))) (fun t hit _ => hupd r K v t hit)]
      · intro ω
        exact le_trans (fuga_tras M h2 h3 (p i) (hp0 i) ω.1 _ (hsep _))
          (cota_mono_q M q (p i) hpi hq1)
  hfwd := by
    intro i hi B A hB hA hsep
    by_cases hi0 : i < i₀
    · rw [if_pos hi0, one_mul]
      exact measureReal_mono Set.inter_subset_left
    · rw [if_neg hi0]
      have hpi : (p i : ℝ) ≤ q := hhigh i (by omega)
      refine fuga_restrita (μ₀R M) (fun n => geometricMeasure (p n)) hi _
        (sub_nonneg.2 (eps_roda_le_one M q hq0 hq1)) B
        (fun ω => {v | H M (posR M ω.1 ω.2 i) v ∈ A (fun t => XR M t ω)}) ?_ ?_ ?_ ?_ ?_
      · intro ω₁ ω₂ e1 e2
        exact hB ω₁ ω₂ (fun t ht => XR_depende M t e1 (fun j hj => e2 j (by omega)))
      · intro ω₁ ω₂ e1 e2
        ext v
        simp only [Set.mem_setOf_eq]
        rw [hA (fun t => XR M t ω₁) (fun t => XR M t ω₂)
            (fun t ht => XR_depende M t e1 (fun j hj => e2 j (by omega))),
          e1, posR_depende M ω₂.1 ω₁.2 ω₂.2 i (fun j hj => e2 j (by omega))]
      · intro r K v
        exact hB _ _ (fun t ht => XR_depende M t rfl
          (fun j hj => Function.update_of_ne (by omega) _ _))
      · intro r K v
        ext w
        simp only [Set.mem_setOf_eq]
        rw [hA (fun t => XR M t (r, Function.update K i v)) (fun t => XR M t (r, K))
            (fun t ht => XR_depende M t rfl (fun j hj => Function.update_of_ne (by omega) _ _)),
          posR_depende M r (Function.update K i v) K i (fun j hj => Function.update_of_ne (by omega) _ _)]
      · intro ω
        exact le_trans (fuga_frente M h2 h3 (p i) (hp0 i) _ _ (hsep _))
          (cota_mono_q M q (p i) hpi hq1)

/-- Axioma (i) para o modelo da roda: quase certamente `XR n ≤ δ n` eventualmente. -/
lemma cauda_roda (p : ℕ → unitInterval) (hp0 : ∀ n, p n ≠ 0) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ n : ℕ, c / (2 + Real.log (n + 1)) ≤ (p n : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂(μR M p), ∀ᶠ n in atTop, (XR M n ω : ℝ) ≤ δ * n := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hδ'0 : 0 < δ / (2 * M) := by positivity
  have hK := cauda_geom_ae p hp0 c hc hlow hδ'0
  have hmap : (μR M p).map Prod.snd = Measure.infinitePi (fun n => geometricMeasure (p n)) := by
    unfold μR
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [← hmap] at hK
  have hK' := ae_of_ae_map measurable_snd.aemeasurable hK
  filter_upwards [hK'] with ω hω
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * M / δ)
  filter_upwards [hω, eventually_ge_atTop N₁] with n hn hnN
  have hX : (XR M n ω : ℝ) ≤ M * ((ω.2 n : ℝ) + 1) := by exact_mod_cast XR_le M n ω
  have hnN' : 2 * (M : ℝ) / δ < n := lt_of_lt_of_le hN₁ (by exact_mod_cast hnN)
  have h2M : 2 * (M : ℝ) < δ * n := by
    rw [div_lt_iff₀ hδ] at hnN'
    linarith
  have hKn : (ω.2 n : ℝ) ≤ δ / (2 * M) * n := hn
  have hstep : (M : ℝ) * ((ω.2 n : ℝ) + 1) ≤ M * (δ / (2 * M) * n + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hM'.le
  have heq : (M : ℝ) * (δ / (2 * M) * n + 1) = δ * n / 2 + M := by
    field_simp
  linarith

/-- **Teorema (Gilbreath no modelo de Cramér–Granville da roda, resto inicial uniforme).** -/
theorem gilbreath_roda_unif (h2 : 2 ∣ M) (h3 : 3 ∣ M) (p : ℕ → unitInterval)
    (hp0 : ∀ n, p n ≠ 0) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ n : ℕ, c / (2 + Real.log (n + 1)) ≤ (p n : ℝ))
    (q : ℝ) (hq : q < 1) (i₀ : ℕ) (hhigh : ∀ n ≥ i₀, (p n : ℝ) ≤ q) :
    ∀ᵐ ω ∂(μR M p), ∀ᶠ n in atTop, E (fun t => XR M t ω) (n - 1) 0 ≤ 1 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hqpos : 0 < q := lt_of_lt_of_le (unit_pos (hp0 i₀)) (hhigh i₀ le_rfl)
  have hφ : (0 : ℝ) < phi M := by exact_mod_cast phi_pos M hM
  have hε0 : 0 < (tRoda M / phi M : ℝ) * (1 - q) ^ phi M := by
    have ht : (0 : ℝ) < tRoda M := by exact_mod_cast tRoda_pos M hM h2
    have h1q : 0 < 1 - q := by linarith
    positivity
  have hε1 : (tRoda M / phi M : ℝ) * (1 - q) ^ phi M < 1 := by
    have ht : (tRoda M : ℝ) ≤ phi M := by exact_mod_cast tRoda_le_phi M
    have h1 : (tRoda M / phi M : ℝ) ≤ 1 := by rw [div_le_one hφ]; exact ht
    have h2' : (1 - q) ^ phi M < 1 := pow_lt_one₀ (by linarith) (by linarith) (phi_pos M hM).ne'
    calc (tRoda M / phi M : ℝ) * (1 - q) ^ phi M ≤ 1 * (1 - q) ^ phi M :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)
      _ < 1 := by rw [one_mul]; exact h2'
  obtain ⟨δ, hδ, hthm⟩ := teorema_1_3_geral _ hε0 hε1
  exact hthm (XR M) i₀ (cauda_roda M p hp0 c hc hlow hδ)
    (fun n => fugaCondicional_roda M h2 h3 p hp0 q hqpos.le hq.le i₀ hhigh n)

/-- **Teorema (Gilbreath no modelo de Cramér–Granville da roda, resto inicial determinístico).** -/
theorem gilbreath_roda (h2 : 2 ∣ M) (h3 : 3 ∣ M) (p : ℕ → unitInterval)
    (hp0 : ∀ n, p n ≠ 0) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ n : ℕ, c / (2 + Real.log (n + 1)) ≤ (p n : ℝ))
    (q : ℝ) (hq : q < 1) (i₀ : ℕ) (hhigh : ∀ n ≥ i₀, (p n : ℝ) ≤ q) (r₀ : ZMod (phi M)) :
    ∀ᵐ K ∂(Measure.infinitePi (fun n => geometricMeasure (p n))),
      ∀ᶠ n in atTop, E (fun t => XR M t (r₀, K)) (n - 1) 0 ≤ 1 := by
  have h := gilbreath_roda_unif M h2 h3 p hp0 c hc hlow q hq i₀ hhigh
  unfold μR at h
  have h' := Measure.ae_ae_of_ae_prod h
  rw [ae_iff] at h'
  by_contra hcon
  have hpos : (μ₀R M) {r₀} ≠ 0 := by
    unfold μ₀R
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), PMF.uniformOfFintype_apply]
    simp
  exact hpos (measure_mono_null (fun r hr => by
    simp only [Set.mem_singleton_iff] at hr
    subst hr
    exact hcon) h')

end Modelo

/-- **Corolário para `M = P(z)`, `z ≥ 3`, com os parâmetros do Teorema 1.2.** -/
theorem gilbreath_roda_primorial (z : ℕ) (hz : 3 ≤ z) (r₀ : ZMod (phi (primorial z))) :
    ∀ᵐ K ∂(Measure.infinitePi (fun n => geometricMeasure (pCramer n))),
      ∀ᶠ n in atTop, E (fun t => XR (primorial z) t (r₀, K)) (n - 1) 0 ≤ 1 :=
  gilbreath_roda (primorial z) ((Nat.prime_two.dvd_primorial_iff).2 (by omega))
    ((Nat.prime_three.dvd_primorial_iff).2 hz) pCramer pCramer_ne_zero 2 (by norm_num)
    (fun n => le_of_eq (pCramer_val n).symm) (1 / 2) (by norm_num) 8
    (fun n hn => pCramer_le_metade hn) r₀

end GilbreathCHT

#print axioms GilbreathCHT.teorema_1_2_cramer
#print axioms GilbreathCHT.tRoda_eq_Z
#print axioms GilbreathCHT.tRoda_primorial
#print axioms GilbreathCHT.XR_eq_lacuna
#print axioms GilbreathCHT.gilbreath_roda_unif
#print axioms GilbreathCHT.gilbreath_roda
#print axioms GilbreathCHT.gilbreath_roda_primorial
