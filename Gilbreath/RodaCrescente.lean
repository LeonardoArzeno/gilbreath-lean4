/-
RodaCrescente.lean — Modelo de Cramér–Granville com nível de crivo CRESCENTE `M k → ∞`
(em particular `M k = P(k + 3)`, onde todo primo eventualmente entra na roda).

O que este arquivo prova (zero `sorry`, axiomas padrão):
1. `equivUnidades`, `kerFibra`, `liftFibra`, `liftFibra_compat` :
   para `M₁ ∣ M₂`, levantamento bijetivo exato por fibras CRT
   `ZMod (phi M₁) × kerFibra M₁ M₂ hdiv ≃ ZMod (phi M₂)` compatível com a redução módulo `M₁`
   (`ZMod.unitsMap_surjective`).
2. `SistemaEpocas` + espaço de probabilidade `ΩGlobal`, medida `μGlobal`, processo de lacunas `XE` :
   em cada época `k` (`T k ≤ t < T (k + 1)`), o processo caminha na roda `U_{M k}` com saltos
   geométricos independentes `K t ~ Geom(pCramer t)` e, na fronteira `T (k + 1)`, levanta
   uniformemente o resíduo para a fibra compatível em `U_{M (k + 1)}`.
3. `medida_epoca_uniforme` : para toda época `k`, o estado de entrada `sIni k` tem distribuição
   exatamente uniforme em `ZMod (phi (M k))` e é independente de todas as fibras e saltos futuros.
4. `fugaCondicional_epoca` : para toda época `k` e todo `n`, `XE` satisfaz `FugaCondicional` com
   escape local `1 - p (1 - p)^(G k + 1)` ativo em `[T k, min n (T (k + 1)))` (`FugaLocal`).
5. `gilbreath_roda_crescente_unif` e `gilbreath_roda_crescente` : quase certamente (tanto sob
   resto inicial uniforme quanto para TODO resto inicial determinístico `r₀ : ZMod (phi (M 0))`),
   a diagonal esquerda de Gilbreath de `XE` cai em `{0, 1}` após finitas linhas.
6. `gilbreath_roda_primorial_crescente` : instanciação explícita com `M k = P(k + 3)`, provando
   que todo primo `p` eventualmente divide o módulo da roda e a Conjectura de Gilbreath vale q.c.

Hipóteses de tamanho (versão com fuga local). Em vez de `4 * M k ≤ 2 + log (T k + 1)` (v1.0.0),
`SistemaEpocas` pede duas condições mais fracas, expressas por uma janela gêmea `G k`
(`JanelaGemea`) e por uma cota `J k` para a lacuna entre unidades (`LacunaMax`):
`4 * (G k + 1) ≤ log (T k + 1) ^ 2` e `J k ≤ 2 * (2 + log (T k + 1))`; `3 ∣ M k` não é mais
necessário. A fuga vem de `FugaLocal`: `1 - p (1 - p)^(G k + 1)`, `p = pCramer i`, em vez de
`1 - 1 / (2 * M k)`; na época ativa isto é `≤ 1 - pCramer n / √(n + 1)` (`fator_fuga_ge`), o que
ainda vence a contagem de torres (`cota_torres_polilog`, agora com `exp (-n / (4 L √(n + 1)))`).
`SistemaEpocas.ofLog` recupera a hipótese original (`G = φ - 1`, `J = M`), de modo que os itens 5–6
acima são obtidos com o mesmo enunciado, e a §7 acrescenta `sistemaPrimorialLocal`, cujas épocas
são ditadas por `G2` e `Jac`.
-/
import Gilbreath.FugaLocal
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

namespace GilbreathCHT

open Finset MeasureTheory ProbabilityTheory Filter TeoremaInverso
open scoped ENNReal

/-! ## 1. Levantamento bijetivo exato por fibras CRT (`M₁ ∣ M₂`) -/

section FibrasCRT

/-- Bijeção entre o índice da roda `ZMod (phi M)` e o grupo de unidades `(ZMod M)ˣ`. -/
noncomputable def equivUnidades (M : ℕ) [NeZero M] : ZMod (phi M) ≃ (ZMod M)ˣ where
  toFun r := ZMod.unitOfCoprime (g M r.val) (g_mem M (Nat.pos_of_ne_zero (NeZero.ne M)) r.val)
  invFun u := (Nat.count (Un M) u.val.val : ZMod (phi M))
  left_inv r := by
    have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hlt : g M r.val < M := Nat.nth_lt_of_lt_count (ZMod.val_lt r)
    have hval : (ZMod.unitOfCoprime (g M r.val) (g_mem M hM r.val)).val.val = g M r.val := by
      simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    dsimp only
    rw [hval, count_g M hM r.val, ZMod.natCast_zmod_val]
  right_inv u := by
    have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hcop : Un M u.val.val := ZMod.val_coe_unit_coprime u
    have hlt : Nat.count (Un M) u.val.val < phi M := Nat.count_strict_mono hcop (ZMod.val_lt u.val)
    apply Units.ext
    simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt, g_count M hcop, ZMod.natCast_zmod_val]

/-- Fibra (núcleo) da projeção canônica `(ZMod M₂)ˣ →* (ZMod M₁)ˣ` para `M₁ ∣ M₂`. -/
abbrev kerFibra {M₁ M₂ : ℕ} (hdiv : M₁ ∣ M₂) : Type := (ZMod.unitsMap hdiv).ker

noncomputable instance {M₁ M₂ : ℕ} [NeZero M₂] (hdiv : M₁ ∣ M₂) : Fintype (kerFibra hdiv) :=
  Subtype.fintype _

instance {M₁ M₂ : ℕ} (hdiv : M₁ ∣ M₂) : Nonempty (kerFibra hdiv) := ⟨1⟩

instance {M₁ M₂ : ℕ} (hdiv : M₁ ∣ M₂) : MeasurableSpace (kerFibra hdiv) := ⊤

instance {M₁ M₂ : ℕ} (hdiv : M₁ ∣ M₂) : DiscreteMeasurableSpace (kerFibra hdiv) := ⟨fun _ => trivial⟩

/-- Seção escolhida de `ZMod.unitsMap hdiv` (pela sobrejetividade `ZMod.unitsMap_surjective`). -/
noncomputable def secFibra {M₁ M₂ : ℕ} [NeZero M₂] (hdiv : M₁ ∣ M₂) (y : (ZMod M₁)ˣ) : (ZMod M₂)ˣ :=
  Classical.choose (ZMod.unitsMap_surjective hdiv y)

lemma secFibra_spec {M₁ M₂ : ℕ} [NeZero M₂] (hdiv : M₁ ∣ M₂) (y : (ZMod M₁)ˣ) :
    ZMod.unitsMap hdiv (secFibra hdiv y) = y :=
  Classical.choose_spec (ZMod.unitsMap_surjective hdiv y)

/-- Bijeção de grupos `(ZMod M₁)ˣ × kerFibra hdiv ≃ (ZMod M₂)ˣ` induzida pela seção `secFibra`. -/
noncomputable def liftUnits {M₁ M₂ : ℕ} [NeZero M₂] (hdiv : M₁ ∣ M₂) :
    (ZMod M₁)ˣ × kerFibra hdiv ≃ (ZMod M₂)ˣ where
  toFun p := secFibra hdiv p.1 * p.2.1
  invFun x := (ZMod.unitsMap hdiv x, ⟨(secFibra hdiv (ZMod.unitsMap hdiv x))⁻¹ * x, by
    show ZMod.unitsMap hdiv ((secFibra hdiv (ZMod.unitsMap hdiv x))⁻¹ * x) = 1
    rw [map_mul, map_inv, secFibra_spec, inv_mul_cancel]⟩)
  left_inv := fun ⟨y, ⟨k, hk⟩⟩ => by
    have hfy : ZMod.unitsMap hdiv (secFibra hdiv y * k) = y := by
      rw [map_mul, secFibra_spec, hk, mul_one]
    apply Prod.ext
    · exact hfy
    · apply Subtype.ext; dsimp only; rw [hfy, inv_mul_cancel_left]
  right_inv x := by dsimp only; rw [mul_inv_cancel_left]

/-- Levantamento bijetivo `ZMod (phi M₁) × kerFibra hdiv ≃ ZMod (phi M₂)` compatível com a redução
módulo `M₁`. -/
noncomputable def liftFibra {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (hdiv : M₁ ∣ M₂) :
    ZMod (phi M₁) × kerFibra hdiv ≃ ZMod (phi M₂) :=
  (Equiv.prodCongr (equivUnidades M₁) (Equiv.refl _)).trans
    ((liftUnits hdiv).trans (equivUnidades M₂).symm)

/-- **Compatibilidade CRT exata**: para todo `(r₁, f)`, a unidade levantada em `U_{M₂}` reduz módulo
`M₁` exatamente à unidade de `r₁` em `U_{M₁}`. -/
theorem liftFibra_compat {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (hdiv : M₁ ∣ M₂)
    (r₁ : ZMod (phi M₁)) (k : kerFibra hdiv) :
    ZMod.unitsMap hdiv (equivUnidades M₂ (liftFibra hdiv (r₁, k))) = equivUnidades M₁ r₁ := by
  simp only [liftFibra, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
    Equiv.apply_symm_apply]
  change ZMod.unitsMap hdiv (secFibra hdiv (equivUnidades M₁ r₁) * k.1) = equivUnidades M₁ r₁
  rw [map_mul, secFibra_spec, k.2, mul_one]

/-- Medida uniforme sobre qualquer tipo finito não vazio. -/
noncomputable def μUnif (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] : Measure α :=
  (PMF.uniformOfFintype α).toMeasure

instance (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (μUnif α) := by
  unfold μUnif; infer_instance

/-- Toda bijeção entre tipos finitos preserva a medida uniforme. -/
lemma map_equiv_unif {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (e : α ≃ β) : (μUnif α).map e = μUnif β := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton b)]
  have hpre : e ⁻¹' {b} = {e.symm b} := by
    ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => by rw [← h, e.symm_apply_apply], fun h => by rw [h, e.apply_symm_apply]⟩
  rw [hpre]
  unfold μUnif
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]

/-- O produto de medidas uniformes é a medida uniforme no produto. -/
lemma prod_unif_eq_unif {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] :
    (μUnif α).prod (μUnif β) = μUnif (α × β) := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  conv_lhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  unfold μUnif
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
    Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

/-- O levantamento por fibras leva `μ₀R M₁ ⊗ μUnif (kerFibra hdiv)` exatamente em `μ₀R M₂`. -/
lemma liftFibra_preserva_unif {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (hdiv : M₁ ∣ M₂) :
    ((μ₀R M₁).prod (μUnif (kerFibra hdiv))).map (liftFibra hdiv) = μ₀R M₂ := by
  have h1 : μ₀R M₁ = μUnif (ZMod (phi M₁)) := rfl
  have h2 : μ₀R M₂ = μUnif (ZMod (phi M₂)) := rfl
  rw [h1, h2, prod_unif_eq_unif]
  exact map_equiv_unif (liftFibra hdiv)

end FibrasCRT

/-! ## 2. Sistema de épocas crescentes e o processo `XE` -/

/-- Um sistema de épocas com módulos crescentes `M k` (`0 < M k`, `2 ∣ M k`, `M k ∣ M (k + 1)`)
em intervalos `[T k, T (k + 1))` satisfazendo `T 0 = 0`, `2 ≤ T 1`, `2 * T k ≤ T (k + 1)` e, para
toda época `k ≥ 1`, as condições locais `4 * (G k + 1) ≤ log (T k + 1) ^ 2` (fuga local
`≥ p / √(T k + 1)` sob `pCramer`, com `G k` uma janela gêmea da roda `M k`) e `J k ≤ 2 * (2 + log (T k + 1))` (cauda
polilogarítmica, com `J k` uma cota para a lacuna entre unidades consecutivas). -/
structure SistemaEpocas where
  M : ℕ → ℕ
  hpos : ∀ k, 0 < M k
  h2 : ∀ k, 2 ∣ M k
  hdiv : ∀ k, M k ∣ M (k + 1)
  T : ℕ → ℕ
  hT0 : T 0 = 0
  hT1 : 2 ≤ T 1
  hTdouble : ∀ k, 2 * T k ≤ T (k + 1)
  G : ℕ → ℕ
  hG : ∀ k, JanelaGemea (M k) (G k)
  J : ℕ → ℕ
  hJ : ∀ k, LacunaMax (M k) (J k)
  hG_le_log : ∀ k, 1 ≤ k → 4 * ((G k : ℝ) + 1) ≤ Real.log ((T k : ℝ) + 1) ^ 2
  hJ_le_log : ∀ k, 1 ≤ k → (J k : ℝ) ≤ 2 * (2 + Real.log ((T k : ℝ) + 1))

namespace SistemaEpocas

variable (S : SistemaEpocas)

instance (k : ℕ) : NeZero (S.M k) := ⟨(S.hpos k).ne'⟩

lemma M_mono : Monotone S.M := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega)) (Nat.le_of_dvd (S.hpos (b + 1)) (S.hdiv b))

lemma T_pos {k : ℕ} (hk : 1 ≤ k) : 2 ≤ S.T k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · exact S.hT1
    · have := ih hk'; have := S.hTdouble k; omega

lemma T_strictMono : StrictMono S.T := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · change S.T 0 < S.T 1; rw [S.hT0]; have := S.hT1; omega
  · have := S.T_pos hk; have := S.hTdouble k; omega

lemma T_ge (k : ℕ) : k ≤ S.T k := S.T_strictMono.id_le k

/-- A época única `ep t` tal que `T (ep t) ≤ t < T (ep t + 1)`. -/
noncomputable def ep (t : ℕ) : ℕ :=
  Nat.find (show ∃ k, t < S.T (k + 1) from ⟨t, lt_of_le_of_lt (S.T_ge t) (S.T_strictMono (Nat.lt_succ_self t))⟩)

lemma lt_T_ep_succ (t : ℕ) : t < S.T (S.ep t + 1) :=
  Nat.find_spec (show ∃ k, t < S.T (k + 1) from ⟨t, lt_of_le_of_lt (S.T_ge t) (S.T_strictMono (Nat.lt_succ_self t))⟩)

lemma T_ep_le (t : ℕ) : S.T (S.ep t) ≤ t := by
  cases h : S.ep t with
  | zero => rw [S.hT0]; exact Nat.zero_le t
  | succ k =>
    have hmin := Nat.find_min
      (show ∃ k, t < S.T (k + 1) from ⟨t, lt_of_le_of_lt (S.T_ge t) (S.T_strictMono (Nat.lt_succ_self t))⟩)
      (show k < S.ep t by rw [h]; omega)
    omega

lemma ep_eq_of_mem {t k : ℕ} (h1 : S.T k ≤ t) (h2 : t < S.T (k + 1)) : S.ep t = k := by
  have ha := S.T_ep_le t
  have hb := S.lt_T_ep_succ t
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : S.T (S.ep t + 1) ≤ S.T k := S.T_strictMono.monotone (by omega)
    omega
  · have : S.T (k + 1) ≤ S.T (S.ep t) := S.T_strictMono.monotone (by omega)
    omega

lemma ep_mono : Monotone S.ep := by
  intro a b hab
  by_contra hgt
  push Not at hgt
  have h1 : S.T (S.ep b + 1) ≤ S.T (S.ep a) := S.T_strictMono.monotone (by omega)
  have h2 := S.lt_T_ep_succ b
  have h3 := S.T_ep_le a
  omega

lemma ep_le (t : ℕ) : S.ep t ≤ t := le_trans (S.T_ge (S.ep t)) (S.T_ep_le t)

/-- Espaço de fibras `F_k = kerFibra (S.hdiv k)`. -/
abbrev Fibra (k : ℕ) : Type := kerFibra (S.hdiv k)

/-- Espaço global do modelo de roda crescente:
`(resto inicial em U_{M 0}, escolhas de fibra F_k em cada transição, saltos geométricos K_t)`. -/
abbrev ΩGlobal : Type :=
  ZMod (phi (S.M 0)) × (Π k : ℕ, S.Fibra k) × (ℕ → ℕ)

/-- Medida nas escolhas de fibra `Π k, Fibra k`. -/
noncomputable def μFibras : Measure (Π k : ℕ, S.Fibra k) :=
  Measure.infinitePi (fun k => μUnif (S.Fibra k))

instance : IsProbabilityMeasure S.μFibras := by
  unfold μFibras; infer_instance

/-- Medida global do modelo de roda crescente sob parâmetros `pCramer`. -/
noncomputable def μGlobal : Measure S.ΩGlobal :=
  (μ₀R (S.M 0)).prod (S.μFibras.prod μCramer)

instance : IsProbabilityMeasure S.μGlobal := by
  unfold μGlobal; infer_instance

/-- Posição de entrada `sIni k` na época `k` em `ZMod (phi (S.M k))`, definida recursivamente por
translação dentro de cada época e levantamento por fibra CRT `liftFibra` na fronteira. -/
noncomputable def sIni (S : SistemaEpocas) :
    ∀ k : ℕ, ZMod (phi (S.M 0)) → (Π m : ℕ, S.Fibra m) → (ℕ → ℕ) → ZMod (phi (S.M k))
  | 0, r₀, _, _ => r₀
  | k + 1, r₀, F, K =>
    liftFibra (S.hdiv k)
      (S.sIni k r₀ F K + ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((K j + 1 : ℕ) : ZMod (phi (S.M k))), F k)

/-- Evolução a partir de um estado de entrada `r_k : ZMod (phi (S.M k))` na época `k` até uma época
`k' ≥ k` (sem consultar nada anterior à época `k`!). -/
noncomputable def sDesde (S : SistemaEpocas) (k : ℕ) (rk : ZMod (phi (S.M k)))
    (F : Π m : ℕ, S.Fibra m) (K : ℕ → ℕ) :
    ∀ d : ℕ, ZMod (phi (S.M (k + d)))
  | 0 => rk
  | d + 1 =>
    liftFibra (S.hdiv (k + d))
      (S.sDesde k rk F K d +
        ∑ j ∈ Ico (S.T (k + d)) (S.T (k + d + 1)), ((K j + 1 : ℕ) : ZMod (phi (S.M (k + d)))),
        F (k + d))

lemma sDesde_eq_sIni (S : SistemaEpocas) (k : ℕ) (r₀ : ZMod (phi (S.M 0)))
    (F : Π m : ℕ, S.Fibra m) (K : ℕ → ℕ) :
    ∀ d : ℕ, S.sDesde k (S.sIni k r₀ F K) F K d = S.sIni (k + d) r₀ F K
  | 0 => rfl
  | d + 1 => by
    change liftFibra (S.hdiv (k + d))
        (S.sDesde k (S.sIni k r₀ F K) F K d +
          ∑ j ∈ Ico (S.T (k + d)) (S.T (k + d + 1)), ((K j + 1 : ℕ) : ZMod (phi (S.M (k + d)))),
          F (k + d)) =
      liftFibra (S.hdiv (k + d))
        (S.sIni (k + d) r₀ F K +
          ∑ j ∈ Ico (S.T (k + d)) (S.T (k + d + 1)), ((K j + 1 : ℕ) : ZMod (phi (S.M (k + d)))),
          F (k + d))
    rw [S.sDesde_eq_sIni k r₀ F K d]

/-- Lacuna normalizada no instante `t` do processo global de roda crescente. -/
noncomputable def XE (t : ℕ) (ω : S.ΩGlobal) : ℕ :=
  H (S.M (S.ep t))
    (S.sIni (S.ep t) ω.1 ω.2.1 ω.2.2 +
      ∑ j ∈ Ico (S.T (S.ep t)) t, ((ω.2.2 j + 1 : ℕ) : ZMod (phi (S.M (S.ep t)))))
    (ω.2.2 t)

/-- Lacuna no instante `t ≥ T k` calculada a partir do estado `rk` da época `k`, das fibras e dos saltos. -/
noncomputable def XDesde (k t : ℕ) (rk : ZMod (phi (S.M k))) (F : Π m : ℕ, S.Fibra m) (K : ℕ → ℕ) : ℕ :=
  H (S.M (k + (S.ep t - k)))
    (S.sDesde k rk F K (S.ep t - k) +
      ∑ j ∈ Ico (S.T (k + (S.ep t - k))) t, ((K j + 1 : ℕ) : ZMod (phi (S.M (k + (S.ep t - k))))))
    (K t)

lemma XDesde_eq_XE {k t : ℕ} (ht : S.T k ≤ t) (ω : S.ΩGlobal) :
    S.XDesde k t (S.sIni k ω.1 ω.2.1 ω.2.2) ω.2.1 ω.2.2 = S.XE t ω := by
  have hle : k ≤ S.ep t := by
    by_contra hlt; push Not at hlt
    have h1 : S.T (S.ep t + 1) ≤ S.T k := S.T_strictMono.monotone (by omega)
    have h2 := S.lt_T_ep_succ t
    omega
  have hkd : k + (S.ep t - k) = S.ep t := by omega
  unfold XDesde XE
  rw [S.sDesde_eq_sIni, hkd]

lemma sIni_depende (k : ℕ) {r₁ r₂ : ZMod (phi (S.M 0))} {F₁ F₂ : Π m : ℕ, S.Fibra m} {K₁ K₂ : ℕ → ℕ}
    (hr : r₁ = r₂) (hF : ∀ m < k, F₁ m = F₂ m) (hK : ∀ j < S.T k, K₁ j = K₂ j) :
    S.sIni k r₁ F₁ K₁ = S.sIni k r₂ F₂ K₂ := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    simp only [sIni]
    have hprev := ih (fun m hm => hF m (by omega))
      (fun j hj => hK j (lt_of_lt_of_le hj (S.T_strictMono.monotone (Nat.le_succ k))))
    have hsum : ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((K₁ j + 1 : ℕ) : ZMod (phi (S.M k))) =
        ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((K₂ j + 1 : ℕ) : ZMod (phi (S.M k))) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [hK j (Finset.mem_Ico.1 hj).2]
    rw [hprev, hsum, hF k (Nat.lt_succ_self k)]

lemma sDesde_depende (k d : ℕ) {rk₁ rk₂ : ZMod (phi (S.M k))} {F₁ F₂ : Π m : ℕ, S.Fibra m}
    {K₁ K₂ : ℕ → ℕ} (hr : rk₁ = rk₂)
    (hF : ∀ m, k ≤ m → m < k + d → F₁ m = F₂ m)
    (hK : ∀ j, S.T k ≤ j → j < S.T (k + d) → K₁ j = K₂ j) :
    S.sDesde k rk₁ F₁ K₁ d = S.sDesde k rk₂ F₂ K₂ d := by
  induction d with
  | zero => exact hr
  | succ d ih =>
    simp only [sDesde]
    have hprev := ih (fun m h1 h2 => hF m h1 (by omega))
      (fun j h1 h2 => hK j h1 (lt_of_lt_of_le h2 (S.T_strictMono.monotone (by omega))))
    have hsum : ∑ j ∈ Ico (S.T (k + d)) (S.T (k + d + 1)), ((K₁ j + 1 : ℕ) : ZMod (phi (S.M (k + d)))) =
        ∑ j ∈ Ico (S.T (k + d)) (S.T (k + d + 1)), ((K₂ j + 1 : ℕ) : ZMod (phi (S.M (k + d)))) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have h1 : S.T k ≤ j := le_trans (S.T_strictMono.monotone (by omega)) (Finset.mem_Ico.1 hj).1
      rw [hK j h1 (Finset.mem_Ico.1 hj).2]
    rw [hprev, hsum, hF (k + d) (by omega) (by omega)]

lemma XE_depende (t : ℕ) {ω₁ ω₂ : S.ΩGlobal}
    (hr : ω₁.1 = ω₂.1)
    (hF : ∀ m < S.ep t, ω₁.2.1 m = ω₂.2.1 m)
    (hK : ∀ j ≤ t, ω₁.2.2 j = ω₂.2.2 j) :
    S.XE t ω₁ = S.XE t ω₂ := by
  unfold XE
  have hs := S.sIni_depende (S.ep t) hr hF (fun j hj => hK j (le_trans hj.le (S.T_ep_le t)))
  have hsum : ∑ j ∈ Ico (S.T (S.ep t)) t, ((ω₁.2.2 j + 1 : ℕ) : ZMod (phi (S.M (S.ep t)))) =
      ∑ j ∈ Ico (S.T (S.ep t)) t, ((ω₂.2.2 j + 1 : ℕ) : ZMod (phi (S.M (S.ep t)))) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hK j (Finset.mem_Ico.1 hj).2.le]
  rw [hs, hsum, hK t le_rfl]

lemma XE_le (t : ℕ) (ω : S.ΩGlobal) : S.XE t ω ≤ S.M (S.ep t) * (ω.2.2 t + 1) := H_le _ _ _

lemma XE_le_J (t : ℕ) (ω : S.ΩGlobal) : 2 * S.XE t ω ≤ S.J (S.ep t) * (ω.2.2 t + 1) :=
  H_le_of_lacuna _ (S.hJ (S.ep t)) _ _

/-! ## 3. Estacionariedade uniforme de `sIni k` e reversão temporal na época `k` -/

/-- Medida `μk k` no espaço `ZMod (phi (S.M k)) × (Π m, Fibra m) × (ℕ → ℕ)`. -/
noncomputable def μEpoca (k : ℕ) : Measure (ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ)) :=
  (μ₀R (S.M k)).prod (S.μFibras.prod μCramer)

instance (k : ℕ) : IsProbabilityMeasure (S.μEpoca k) := by
  unfold μEpoca; infer_instance

/-- Restrição finita das fibras `Π m, Fibra m → Π m : Fin N, Fibra m`. -/
def restrFibras (N : ℕ) (F : Π m : ℕ, S.Fibra m) : Π m : Fin N, S.Fibra m.val :=
  fun m => F m.val

/-- Extensão por `1 : Fibra m` das fibras finitas. -/
def estendeFibras (N : ℕ) (f : Π m : Fin N, S.Fibra m.val) : Π m : ℕ, S.Fibra m :=
  fun m => if h : m < N then f ⟨m, h⟩ else 1

lemma measurable_restrFibras (N : ℕ) : Measurable (S.restrFibras N) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)

lemma map_restrFibras (N : ℕ) :
    S.μFibras.map (S.restrFibras N) = Measure.pi (fun j : Fin N => μUnif (S.Fibra j.val)) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (S.measurable_restrFibras N) (MeasurableSet.univ_pi hs)]
  have hpre : S.restrFibras N ⁻¹' Set.univ.pi s =
      (↑(range N) : Set ℕ).pi (fun m => if h : m < N then s ⟨m, h⟩ else Set.univ) := by
    ext F
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, coe_range, Set.mem_Iio, restrFibras]
    constructor
    · intro hF m hm; rw [dif_pos hm]; exact hF ⟨m, hm⟩
    · intro hF j; have h := hF j.val j.isLt; rwa [dif_pos j.isLt] at h
  have hmeas : ∀ m ∈ range N, MeasurableSet (if h : m < N then s ⟨m, h⟩ else Set.univ) := by
    intro m _; split_ifs; exact hs _; exact MeasurableSet.univ
  rw [hpre, μFibras, Measure.infinitePi_pi _ hmeas,
    ← Fin.prod_univ_eq_prod_range (fun m => μUnif (S.Fibra m) (if h : m < N then s ⟨m, h⟩ else Set.univ)) N]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [dif_pos j.isLt]

/-- Mensurabilidade de um evento em `ZMod (phi (M k)) × (Π m, Fibra m) × (ℕ → ℕ)` que depende
apenas das primeiras `N` fibras e dos primeiros `N` saltos. -/
lemma mensuravel_epoca (k N : ℕ)
    (E : Set (ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ)))
    (hE : ∀ r F₁ F₂ K₁ K₂, (∀ m < N, F₁ m = F₂ m) → (∀ j < N, K₁ j = K₂ j) →
      ((r, F₁, K₁) ∈ E ↔ (r, F₂, K₂) ∈ E)) :
    MeasurableSet E := by
  let proj : ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ) →
      ZMod (phi (S.M k)) × (Π m : Fin N, S.Fibra m.val) × (Fin N → ℕ) :=
    fun ω => (ω.1, S.restrFibras N ω.2.1, fun j => ω.2.2 j.val)
  let ext : ZMod (phi (S.M k)) × (Π m : Fin N, S.Fibra m.val) × (Fin N → ℕ) →
      ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ) :=
    fun p => (p.1, S.estendeFibras N p.2.1, fun j => if h : j < N then p.2.2 ⟨j, h⟩ else 0)
  have hmeas : Measurable proj :=
    measurable_fst.prodMk
      (((S.measurable_restrFibras N).comp measurable_fst).prodMk
        ((measurable_primeiras N).comp measurable_snd) |>.comp measurable_snd)
  have hEq : E = proj ⁻¹' (ext ⁻¹' E) := by
    ext ⟨r, F, K⟩
    exact hE r F _ K _ (fun m hm => by simp [estendeFibras, proj, restrFibras, hm])
      (fun j hj => by simp [proj, hj])
  rw [hEq]
  exact hmeas MeasurableSet.of_discrete

/-- Passo local de estacionariedade: para todo evento `E` que depende só das `N` primeiras fibras
e saltos e **não depende da fibra `F k`**, o passo `k → k + 1` preserva a medida `μEpoca`. -/
lemma step_preserva_epoca (k N : ℕ) (hkN : k < N)
    (E : Set (ZMod (phi (S.M (k + 1))) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ)))
    (hEN : ∀ r F₁ F₂ K₁ K₂, (∀ m < N, F₁ m = F₂ m) → (∀ j < N, K₁ j = K₂ j) →
      ((r, F₁, K₁) ∈ E ↔ (r, F₂, K₂) ∈ E))
    (hE_notk : ∀ r F K f, ((r, Function.update F k f, K) ∈ E) ↔ ((r, F, K) ∈ E)) :
    S.μEpoca k {p | (liftFibra (S.hdiv k)
      (p.1 + ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((p.2.2 j + 1 : ℕ) : ZMod (phi (S.M k))), p.2.1 k),
      p.2.1, p.2.2) ∈ E} = S.μEpoca (k + 1) E := by
  let N' := max N (S.T (k + 1))
  have hE_meas : MeasurableSet E := S.mensuravel_epoca (k + 1) N E hEN
  let E0 : Set (ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ)) :=
    {p | (liftFibra (S.hdiv k) (p.1, p.2.1 k), p.2.1, p.2.2) ∈ E}
  let E1 : Set (ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ)) :=
    {p | (liftFibra (S.hdiv k)
      (p.1 + ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((p.2.2 j + 1 : ℕ) : ZMod (phi (S.M k))), p.2.1 k),
      p.2.1, p.2.2) ∈ E}
  have hE0_meas : MeasurableSet E0 := by
    refine S.mensuravel_epoca k N E0 (fun r F₁ F₂ K₁ K₂ hF hK => ?_)
    simp only [E0, Set.mem_setOf_eq]
    rw [hF k hkN]
    exact hEN _ F₁ F₂ K₁ K₂ hF hK
  have hE1_meas : MeasurableSet E1 := by
    refine S.mensuravel_epoca k N' E1 (fun r F₁ F₂ K₁ K₂ hF hK => ?_)
    simp only [E1, Set.mem_setOf_eq]
    have hsum : ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((K₁ j + 1 : ℕ) : ZMod (phi (S.M k))) =
        ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((K₂ j + 1 : ℕ) : ZMod (phi (S.M k))) :=
      Finset.sum_congr rfl (fun j hj => by rw [hK j (lt_of_lt_of_le (Finset.mem_Ico.1 hj).2 (le_max_right _ _))])
    rw [hsum, hF k (lt_of_lt_of_le hkN (le_max_left _ _))]
    exact hEN _ F₁ F₂ K₁ K₂ (fun m hm => hF m (lt_of_lt_of_le hm (le_max_left _ _)))
      (fun j hj => hK j (lt_of_lt_of_le hj (le_max_left _ _)))
  have htrans : S.μEpoca k E1 = S.μEpoca k E0 := by
    unfold μEpoca
    rw [Measure.prod_apply_symm hE1_meas, Measure.prod_apply_symm hE0_meas]
    refine lintegral_congr (fun ⟨F, K⟩ => ?_)
    have hpre : (fun r => (r, F, K)) ⁻¹' E1 =
        (fun r => r + ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((K j + 1 : ℕ) : ZMod (phi (S.M k)))) ⁻¹'
          ((fun r => (r, F, K)) ⁻¹' E0) := by
      ext r; rfl
    rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, μ₀R_map_add]
  rw [show {p : ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ) | (liftFibra (S.hdiv k)
      (p.1 + ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((p.2.2 j + 1 : ℕ) : ZMod (phi (S.M k))), p.2.1 k),
      p.2.1, p.2.2) ∈ E} = E1 from rfl, htrans]
  unfold μEpoca
  have hassoc : ∀ (M' : ℕ) [NeZero M'] (A : Set (ZMod (phi M') × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ))),
      MeasurableSet A →
      ((μ₀R M').prod (S.μFibras.prod μCramer)) A =
        ∫⁻ K, ((μ₀R M').prod S.μFibras) {q | (q.1, q.2, K) ∈ A} ∂μCramer := by
    intro M' _ A hA
    let eA := MeasurableEquiv.prodAssoc (α := ZMod (phi M')) (β := Π m : ℕ, S.Fibra m) (γ := ℕ → ℕ)
    have hmp := MeasureTheory.measurePreserving_prodAssoc (μ₀R M') S.μFibras μCramer
    rw [← hmp.map_eq, Measure.map_apply eA.measurable hA, Measure.prod_apply_symm (eA.measurable hA)]
    rfl
  rw [hassoc (S.M k) E0 hE0_meas, hassoc (S.M (k + 1)) E hE_meas]
  refine lintegral_congr (fun K => ?_)
  let proj_k : ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) →
      ZMod (phi (S.M k)) × (Π m : Fin N, S.Fibra m.val) := Prod.map id (S.restrFibras N)
  let proj_k1 : ZMod (phi (S.M (k + 1))) × (Π m : ℕ, S.Fibra m) →
      ZMod (phi (S.M (k + 1))) × (Π m : Fin N, S.Fibra m.val) := Prod.map id (S.restrFibras N)
  set μF_fin := Measure.pi (fun j : Fin N => μUnif (S.Fibra j.val))
  have hmap_k : ((μ₀R (S.M k)).prod S.μFibras).map proj_k = (μ₀R (S.M k)).prod μF_fin := by
    rw [← Measure.map_prod_map _ _ measurable_id (S.measurable_restrFibras N), Measure.map_id, S.map_restrFibras N]
  have hmap_k1 : ((μ₀R (S.M (k + 1))).prod S.μFibras).map proj_k1 = (μ₀R (S.M (k + 1))).prod μF_fin := by
    rw [← Measure.map_prod_map _ _ measurable_id (S.measurable_restrFibras N), Measure.map_id, S.map_restrFibras N]
  let A_fin : Set (ZMod (phi (S.M (k + 1))) × (Π m : Fin N, S.Fibra m.val)) :=
    {q | (q.1, S.estendeFibras N q.2, K) ∈ E}
  let A0_fin : Set (ZMod (phi (S.M k)) × (Π m : Fin N, S.Fibra m.val)) :=
    {q | (liftFibra (S.hdiv k) (q.1, q.2 ⟨k, hkN⟩), S.estendeFibras N q.2, K) ∈ E}
  have hpre0 : {q : ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) | (q.1, q.2, K) ∈ E0} = proj_k ⁻¹' A0_fin := by
    ext ⟨r, F⟩
    simp only [E0, A0_fin, proj_k, Set.mem_setOf_eq, Set.mem_preimage, Prod.map_apply, id_eq, restrFibras]
    exact hEN _ F (S.estendeFibras N (fun m : Fin N => F m.val)) K K
      (fun m hm => by simp [estendeFibras, hm]) (fun _ _ => rfl)
  have hpre1 : {q : ZMod (phi (S.M (k + 1))) × (Π m : ℕ, S.Fibra m) | (q.1, q.2, K) ∈ E} = proj_k1 ⁻¹' A_fin := by
    ext ⟨r, F⟩
    simp only [A_fin, proj_k1, Set.mem_setOf_eq, Set.mem_preimage, Prod.map_apply, id_eq]
    exact hEN r F (S.estendeFibras N (fun m : Fin N => F m.val)) K K
      (fun m hm => by simp [estendeFibras, hm]) (fun _ _ => rfl)
  rw [hpre0, hpre1, ← Measure.map_apply (measurable_id.prodMap (S.measurable_restrFibras N)) MeasurableSet.of_discrete,
    ← Measure.map_apply (measurable_id.prodMap (S.measurable_restrFibras N)) MeasurableSet.of_discrete,
    hmap_k, hmap_k1]
  obtain ⟨mN, rfl⟩ : ∃ mN, N = mN + 1 := ⟨N - 1, by omega⟩
  let ki : Fin (mN + 1) := ⟨k, hkN⟩
  let eF := MeasurableEquiv.piFinSuccAbove (fun j : Fin (mN + 1) => S.Fibra j.val) ki
  have hmpF := MeasureTheory.measurePreserving_piFinSuccAbove (fun j : Fin (mN + 1) => μUnif (S.Fibra j.val)) ki
  set μrest := Measure.pi (fun j : Fin mN => μUnif (S.Fibra (ki.succAbove j).val))
  have hrewrite : ∀ (M' : ℕ) [NeZero M'] (B : Set (ZMod (phi M') × (Π m : Fin (mN + 1), S.Fibra m.val))),
      ((μ₀R M').prod μF_fin) B =
        ∫⁻ y, ((μ₀R M').prod (μUnif (S.Fibra k))) {p | (p.1, eF.symm (p.2, y)) ∈ B} ∂μrest := by
    intro M' _ B
    have hmap2 : ((μ₀R M').prod (μF_fin.map eF)) (Prod.map id eF.symm ⁻¹' B) =
        ((μ₀R M').prod μF_fin) B := by
      have hpm : ((μ₀R M').prod μF_fin).map (Prod.map id eF) = (μ₀R M').prod (μF_fin.map eF) := by
        rw [← Measure.map_prod_map _ _ measurable_id eF.measurable, Measure.map_id]
      rw [← hpm, Measure.map_apply (measurable_id.prodMap eF.measurable) MeasurableSet.of_discrete]
      congr 1; ext ⟨r, f⟩; simp only [Set.mem_preimage, Prod.map_apply, id_eq, eF.symm_apply_apply]
    rw [← hmap2, hmpF.map_eq]
    let eAssoc := MeasurableEquiv.prodAssoc (α := ZMod (phi M')) (β := S.Fibra k)
      (γ := Π j : Fin mN, S.Fibra (ki.succAbove j).val)
    have hmpA := MeasureTheory.measurePreserving_prodAssoc (μ₀R M') (μUnif (S.Fibra k)) μrest
    rw [← hmpA.map_eq, Measure.map_apply eAssoc.measurable MeasurableSet.of_discrete,
      Measure.prod_apply_symm MeasurableSet.of_discrete]
    rfl
  rw [hrewrite (S.M k) A0_fin, hrewrite (S.M (k + 1)) A_fin]
  refine lintegral_congr (fun y => ?_)
  let f0 : Π m : Fin (mN + 1), S.Fibra m.val := eF.symm (1, y)
  have heF_self : ∀ v : S.Fibra k, (eF.symm (v, y)) ki = v := fun v => by
    simp [eF, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have heF_ne : ∀ (v : S.Fibra k) (j : Fin (mN + 1)), j ≠ ki → (eF.symm (v, y)) j = f0 j := by
    intro v j hne
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hne
    simp [eF, f0, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hf_upd : ∀ v : S.Fibra k, S.estendeFibras (mN + 1) (eF.symm (v, y)) =
      Function.update (S.estendeFibras (mN + 1) f0) k v := by
    intro v; funext m
    by_cases hmk : m = k
    · subst hmk
      simp only [estendeFibras, dif_pos hkN, Function.update_self]
      exact heF_self v
    · rw [Function.update_of_ne hmk]
      by_cases hmN : m < mN + 1
      · simp only [estendeFibras, dif_pos hmN]
        exact heF_ne v ⟨m, hmN⟩ (fun h => hmk (congrArg Fin.val h))
      · simp [estendeFibras, hmN]
  have h1 : {p : ZMod (phi (S.M k)) × S.Fibra k | (p.1, eF.symm (p.2, y)) ∈ A0_fin} =
      liftFibra (S.hdiv k) ⁻¹' {r' | (r', S.estendeFibras (mN + 1) f0, K) ∈ E} := by
    ext ⟨r, v⟩
    simp only [A0_fin, Set.mem_setOf_eq, Set.mem_preimage]
    rw [heF_self v, hf_upd v]
    exact hE_notk _ _ K v
  have h2 : {p : ZMod (phi (S.M (k + 1))) × S.Fibra k | (p.1, eF.symm (p.2, y)) ∈ A_fin} =
      {r' | (r', S.estendeFibras (mN + 1) f0, K) ∈ E} ×ˢ Set.univ := by
    ext ⟨r', v⟩
    simp only [A_fin, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
    rw [hf_upd v]
    exact hE_notk r' _ K v
  rw [h1, h2, Measure.prod_prod, measure_univ, mul_one,
    ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, liftFibra_preserva_unif]

/-- **Teorema de estacionariedade por época**: para todo `k`, todo `N`, e todo evento `E` que depende
apenas de `r`, `(F m)_{k ≤ m < N}` e `(K j)_{T k ≤ j < N}`, o estado de entrada `sIni k` tem lei
exatamente uniforme `μ₀R (M k)` e independente das fibras e saltos futuros! -/
theorem medida_epoca_uniforme :
    ∀ k N : ℕ, ∀ E : Set (ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ)),
      (∀ r F₁ F₂ K₁ K₂,
        (∀ m, k ≤ m → m < N → F₁ m = F₂ m) →
        (∀ j, S.T k ≤ j → j < N → K₁ j = K₂ j) →
        ((r, F₁, K₁) ∈ E ↔ (r, F₂, K₂) ∈ E)) →
      S.μGlobal {ω | (S.sIni k ω.1 ω.2.1 ω.2.2, ω.2.1, ω.2.2) ∈ E} = S.μEpoca k E := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro N E hE
    set N' := max N (S.T (k + 1))
    have hkN' : k < N' := lt_of_le_of_lt (S.T_ge k)
      (lt_of_lt_of_le (S.T_strictMono (Nat.lt_succ_self k)) (le_max_right _ _))
    let E_prev : Set (ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ)) :=
      {p | (liftFibra (S.hdiv k)
        (p.1 + ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((p.2.2 j + 1 : ℕ) : ZMod (phi (S.M k))), p.2.1 k),
        p.2.1, p.2.2) ∈ E}
    have hset : {ω : S.ΩGlobal | (S.sIni (k + 1) ω.1 ω.2.1 ω.2.2, ω.2.1, ω.2.2) ∈ E} =
        {ω : S.ΩGlobal | (S.sIni k ω.1 ω.2.1 ω.2.2, ω.2.1, ω.2.2) ∈ E_prev} := rfl
    rw [hset, ih N' E_prev]
    · exact S.step_preserva_epoca k N' hkN' E
        (fun r F₁ F₂ K₁ K₂ hF hK => hE r F₁ F₂ K₁ K₂
          (fun m _ hm => hF m (lt_of_lt_of_le hm (le_max_left _ _)))
          (fun j _ hj => hK j (lt_of_lt_of_le hj (le_max_left _ _))))
        (fun r F K f => hE r (Function.update F k f) F K K
          (fun m hm _ => Function.update_of_ne (by omega) _ _) (fun _ _ _ => rfl))
    · intro r F₁ F₂ K₁ K₂ hF hK
      simp only [E_prev, Set.mem_setOf_eq]
      have hFk : F₁ k = F₂ k := hF k le_rfl hkN'
      have hsum : ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((K₁ j + 1 : ℕ) : ZMod (phi (S.M k))) =
          ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((K₂ j + 1 : ℕ) : ZMod (phi (S.M k))) :=
        Finset.sum_congr rfl (fun j hj => by
          rw [hK j (Finset.mem_Ico.1 hj).1 (lt_of_lt_of_le (Finset.mem_Ico.1 hj).2 (le_max_right _ _))])
      rw [hFk, hsum]
      exact hE _ F₁ F₂ K₁ K₂
        (fun m hm1 hm2 => hF m (by omega) (lt_of_lt_of_le hm2 (le_max_left _ _)))
        (fun j hj1 hj2 => hK j (le_trans (S.T_strictMono.monotone (Nat.le_succ k)) hj1)
          (lt_of_lt_of_le hj2 (le_max_left _ _)))

/-! ## 4. `FugaCondicional` na época ativa `k` (para a frente e para trás) -/

/-- Reversão temporal dentro da época `k` no passo `i` (`T k ≤ i < T (k + 1)`):
subtrai `∑_{j ∈ [T k, i]} (K j + 1)` da primeira coordenada `r : ZMod (phi (S.M k))`. -/
def PsiEp (k i : ℕ) (p : ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ)) :
    ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ) :=
  (p.1 - ∑ j ∈ Ico (S.T k) (i + 1), ((p.2.2 j + 1 : ℕ) : ZMod (phi (S.M k))), p.2.1, p.2.2)

lemma measurable_PsiEp (k i : ℕ) : Measurable (S.PsiEp k i) := by
  have hF : Measurable (fun K : ℕ → ℕ =>
      ∑ j ∈ Ico (S.T k) (i + 1), ((K j + 1 : ℕ) : ZMod (phi (S.M k)))) :=
    Finset.measurable_sum _ (fun j _ =>
      (Measurable.of_discrete (f := fun m : ℕ => ((m + 1 : ℕ) : ZMod (phi (S.M k))))).comp
        (measurable_pi_apply j))
  exact (measurable_fst.sub (hF.comp (measurable_snd.comp measurable_snd))).prodMk measurable_snd

lemma PsiEp_preserva (k i : ℕ) {A : Set (ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ))}
    (hA : MeasurableSet A) : S.μEpoca k (S.PsiEp k i ⁻¹' A) = S.μEpoca k A := by
  unfold μEpoca
  rw [Measure.prod_apply_symm (S.measurable_PsiEp k i hA), Measure.prod_apply_symm hA]
  refine lintegral_congr (fun ⟨F, K⟩ => ?_)
  have hpre : (fun r => (r, F, K)) ⁻¹' (S.PsiEp k i ⁻¹' A) =
      (fun r => r + -(∑ j ∈ Ico (S.T k) (i + 1), ((K j + 1 : ℕ) : ZMod (phi (S.M k))))) ⁻¹'
        ((fun r => (r, F, K)) ⁻¹' A) := by
    ext r; simp [PsiEp, sub_eq_add_neg]
  rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, μ₀R_map_add]

/-- Sob `PsiEp k i`, para todo `t > i` (mesmo em épocas futuras `ep t > k`!), `XDesde k t` NÃO depende
de `K i` (nem de qualquer `K j` com `j ≤ i`)! -/
lemma XDesde_PsiEp_futuro {k i t : ℕ} (hi1 : S.T k ≤ i) (hi2 : i < S.T (k + 1)) (hit : i < t)
    (r : ZMod (phi (S.M k))) (F : Π m : ℕ, S.Fibra m) (K : ℕ → ℕ) (v : ℕ) :
    S.XDesde k t (S.PsiEp k i (r, F, Function.update K i v)).1 F (Function.update K i v) =
    S.XDesde k t (S.PsiEp k i (r, F, K)).1 F K := by
  have ht_ge : S.T k ≤ t := by omega
  have hle : k ≤ S.ep t := by
    by_contra hlt; push Not at hlt
    have : S.T (S.ep t + 1) ≤ S.T k := S.T_strictMono.monotone (by omega)
    have := S.lt_T_ep_succ t; omega
  unfold XDesde
  by_cases hsame : S.ep t = k
  · have hd : S.ep t - k = 0 := by omega
    generalize S.ep t - k = d at hd ⊢
    subst hd
    simp only [add_zero, sDesde, PsiEp]
    rw [Function.update_of_ne (by omega)]
    congr 1
    have hsplit : ∀ K' : ℕ → ℕ,
        r - ∑ j ∈ Ico (S.T k) (i + 1), ((K' j + 1 : ℕ) : ZMod (phi (S.M k))) +
          ∑ j ∈ Ico (S.T k) t, ((K' j + 1 : ℕ) : ZMod (phi (S.M k))) =
        r + ∑ j ∈ Ico (i + 1) t, ((K' j + 1 : ℕ) : ZMod (phi (S.M k))) := fun K' => by
      rw [← Finset.sum_Ico_consecutive _ (show S.T k ≤ i + 1 by omega) (show i + 1 ≤ t by omega)]
      ring
    rw [hsplit, hsplit]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (by have := (Finset.mem_Ico.1 hj).1; omega)])
  · obtain ⟨d', hd'⟩ : ∃ d', S.ep t - k = d' + 1 := ⟨S.ep t - k - 1, by omega⟩
    generalize S.ep t - k = d at hd' ⊢
    subst hd'
    have hs1 : S.sDesde k (S.PsiEp k i (r, F, Function.update K i v)).1 F (Function.update K i v) 1 =
        S.sDesde k (S.PsiEp k i (r, F, K)).1 F K 1 := by
      simp only [sDesde, add_zero]
      congr 1; congr 1
      have hsplit : ∀ K' : ℕ → ℕ,
          r - ∑ j ∈ Ico (S.T k) (i + 1), ((K' j + 1 : ℕ) : ZMod (phi (S.M k))) +
            ∑ j ∈ Ico (S.T k) (S.T (k + 1)), ((K' j + 1 : ℕ) : ZMod (phi (S.M k))) =
          r + ∑ j ∈ Ico (i + 1) (S.T (k + 1)), ((K' j + 1 : ℕ) : ZMod (phi (S.M k))) := fun K' => by
        rw [← Finset.sum_Ico_consecutive _ (show S.T k ≤ i + 1 by omega) (show i + 1 ≤ S.T (k + 1) by omega)]
        ring
      dsimp only [PsiEp]
      rw [hsplit, hsplit]
      congr 1
      exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (by have := (Finset.mem_Ico.1 hj).1; omega)])
    have hsd : ∀ m, S.sDesde k (S.PsiEp k i (r, F, Function.update K i v)).1 F (Function.update K i v) (m + 1) =
        S.sDesde k (S.PsiEp k i (r, F, K)).1 F K (m + 1) := by
      intro m
      induction m with
      | zero => exact hs1
      | succ m ihm =>
        change liftFibra (S.hdiv (k + (m + 1)))
            (S.sDesde k (S.PsiEp k i (r, F, Function.update K i v)).1 F (Function.update K i v) (m + 1) +
              ∑ j ∈ Ico (S.T (k + (m + 1))) (S.T (k + (m + 1) + 1)),
                ((Function.update K i v j + 1 : ℕ) : ZMod (phi (S.M (k + (m + 1))))),
              F (k + (m + 1))) =
          liftFibra (S.hdiv (k + (m + 1)))
            (S.sDesde k (S.PsiEp k i (r, F, K)).1 F K (m + 1) +
              ∑ j ∈ Ico (S.T (k + (m + 1))) (S.T (k + (m + 1) + 1)),
                ((K j + 1 : ℕ) : ZMod (phi (S.M (k + (m + 1))))),
              F (k + (m + 1)))
        rw [ihm]
        congr 1; congr 1; congr 1
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj1 : S.T (k + 1) ≤ j := le_trans (S.T_strictMono.monotone (by omega)) (Finset.mem_Ico.1 hj).1
        rw [Function.update_of_ne (by omega)]
    rw [hsd d', Function.update_of_ne (by omega)]
    congr 1; congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj1 : S.T (k + 1) ≤ j := le_trans (S.T_strictMono.monotone (by omega)) (Finset.mem_Ico.1 hj).1
    rw [Function.update_of_ne (by omega)]

/-- Sob `PsiEp k i`, no próprio passo `i`, `XDesde k i` é exatamente o salto para trás
`H (S.M k) (r - (K i + 1)) (K i)`. -/
lemma XDesde_PsiEp_i {k i : ℕ} (hi1 : S.T k ≤ i) (hi2 : i < S.T (k + 1))
    (r : ZMod (phi (S.M k))) (F : Π m : ℕ, S.Fibra m) (K : ℕ → ℕ) :
    S.XDesde k i (S.PsiEp k i (r, F, K)).1 F K =
      H (S.M k) (r - ((K i + 1 : ℕ) : ZMod (phi (S.M k)))) (K i) := by
  have hep : S.ep i = k := S.ep_eq_of_mem hi1 hi2
  have hd : S.ep i - k = 0 := by omega
  unfold XDesde
  generalize S.ep i - k = d at hd ⊢
  subst hd
  simp only [add_zero, sDesde, PsiEp]
  congr 1
  rw [Finset.sum_Ico_succ_top hi1]
  ring

/-- Helper: aplica `fuga_restrita` diretamente à medida `μEpoca k` (projetando as `N` primeiras
fibras para `α = ZMod (phi (M k)) × (Π m : Fin N, Fibra m)`). -/
lemma fuga_restrita_epoca (k N i : ℕ) (hi : i < N) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (B : Set (ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ)))
    (A : ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ) → Set ℕ)
    (hBN : ∀ r F₁ F₂ K₁ K₂, (∀ m < N, F₁ m = F₂ m) → (∀ j < N, K₁ j = K₂ j) →
      ((r, F₁, K₁) ∈ B ↔ (r, F₂, K₂) ∈ B))
    (hAN : ∀ r F₁ F₂ K₁ K₂, (∀ m < N, F₁ m = F₂ m) → (∀ j < N, K₁ j = K₂ j) →
      A (r, F₁, K₁) = A (r, F₂, K₂))
    (hBi : ∀ r F K v, (r, F, Function.update K i v) ∈ B ↔ (r, F, K) ∈ B)
    (hAi : ∀ r F K v, A (r, F, Function.update K i v) = A (r, F, K))
    (hbound : ∀ p, (geometricMeasure (pCramer i)).real (A p) ≤ ρ) :
    (S.μEpoca k).real (B ∩ {p | p.2.2 i ∈ A p}) ≤ ρ * (S.μEpoca k).real B := by
  let α := ZMod (phi (S.M k)) × (Π m : Fin N, S.Fibra m.val)
  let μα : Measure α := (μ₀R (S.M k)).prod (Measure.pi (fun j : Fin N => μUnif (S.Fibra j.val)))
  haveI : IsProbabilityMeasure μα := by dsimp [μα]; infer_instance
  let proj : ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ) → α × (ℕ → ℕ) :=
    fun p => ((p.1, S.restrFibras N p.2.1), p.2.2)
  let ext : α × (ℕ → ℕ) → ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ) :=
    fun q => (q.1.1, S.estendeFibras N q.1.2, q.2)
  have hproj_meas : Measurable proj :=
    (measurable_fst.prodMk ((S.measurable_restrFibras N).comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  have hmap : (S.μEpoca k).map proj = μα.prod μCramer := by
    let eAssoc := MeasurableEquiv.prodAssoc (α := ZMod (phi (S.M k))) (β := Π m : ℕ, S.Fibra m) (γ := ℕ → ℕ)
    have hmpA := MeasureTheory.measurePreserving_prodAssoc (μ₀R (S.M k)) S.μFibras μCramer
    have hcomp : proj = (Prod.map (Prod.map id (S.restrFibras N)) id) ∘ eAssoc.symm := rfl
    rw [hcomp, ← Measure.map_map ((measurable_id.prodMap (S.measurable_restrFibras N)).prodMap measurable_id)
      eAssoc.symm.measurable]
    have hsymm : (S.μEpoca k).map eAssoc.symm = ((μ₀R (S.M k)).prod S.μFibras).prod μCramer := by
      unfold μEpoca
      rw [← hmpA.map_eq, Measure.map_map eAssoc.symm.measurable eAssoc.measurable]
      simp [eAssoc]
    rw [hsymm, ← Measure.map_prod_map _ _ (measurable_id.prodMap (S.measurable_restrFibras N)) measurable_id,
      Measure.map_id, ← Measure.map_prod_map _ _ measurable_id (S.measurable_restrFibras N),
      Measure.map_id, S.map_restrFibras N]
  let B' : Set (α × (ℕ → ℕ)) := ext ⁻¹' B
  let A' : α × (ℕ → ℕ) → Set ℕ := fun q => A (ext q)
  have hB_pre : B = proj ⁻¹' B' := by
    ext ⟨r, F, K⟩
    exact hBN r F _ K K (fun m hm => by simp [estendeFibras, proj, restrFibras, hm]) (fun _ _ => rfl)
  have hE_pre : B ∩ {p | p.2.2 i ∈ A p} = proj ⁻¹' (B' ∩ {q | q.2 i ∈ A' q}) := by
    ext ⟨r, F, K⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, B', A']
    have hF_eq : ∀ m < N, F m = S.estendeFibras N (S.restrFibras N F) m := fun m hm => by
      simp [estendeFibras, restrFibras, hm]
    rw [hBN r F _ K K hF_eq (fun _ _ => rfl), hAN r F _ K K hF_eq (fun _ _ => rfl)]
  have hB'_meas : MeasurableSet B' := by
    refine mensuravel_de_depende N B' (fun ⟨a₁, K₁⟩ ⟨a₂, K₂⟩ h1 h2 => ?_)
    dsimp only at h1; subst h1
    exact hBN a₁.1 _ _ K₁ K₂ (fun _ _ => rfl) h2
  have hE'_meas : MeasurableSet (B' ∩ {q | q.2 i ∈ A' q}) := by
    refine mensuravel_de_depende N _ (fun ⟨a₁, K₁⟩ ⟨a₂, K₂⟩ h1 h2 => ?_)
    dsimp only at h1 h2; subst h1
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, B', A', Set.mem_preimage]
    rw [h2 i hi, hBN a₁.1 _ _ K₁ K₂ (fun _ _ => rfl) h2, hAN a₁.1 _ _ K₁ K₂ (fun _ _ => rfl) h2]
  rw [hE_pre, hB_pre, measureReal_def, measureReal_def,
    ← Measure.map_apply hproj_meas hE'_meas, ← Measure.map_apply hproj_meas hB'_meas, hmap,
    ← measureReal_def, ← measureReal_def]
  refine fuga_restrita μα (fun t => geometricMeasure (pCramer t)) hi ρ hρ0 B' A' ?_ ?_ ?_ ?_ ?_
  · intro q₁ q₂ h1 h2
    simp only [B', ext, Set.mem_preimage]; rw [h1]; exact hBN _ _ _ q₁.2 q₂.2 (fun _ _ => rfl) h2
  · intro q₁ q₂ h1 h2
    simp only [A', ext]; rw [h1]; exact hAN _ _ _ q₁.2 q₂.2 (fun _ _ => rfl) h2
  · intro a K v; exact hBi a.1 _ K v
  · intro a K v; exact hAi a.1 _ K v
  · intro q; exact hbound (ext q)

/-- **Fuga condicional na época `k`**: para todo `k` e todo `n`, `XE` satisfaz `FugaCondicional` com
escape `1 - p (1 - p)^(G k + 1)`, `p = pCramer i`, em todo `i ∈ [T k, min n (T (k + 1)))` e `1` fora
(fuga local: basta um par gêmeo de unidades a distância `≤ G k` em índices; nenhuma hipótese de
tamanho é usada aqui). -/
theorem fugaCondicional_epoca (k : ℕ) (n : ℕ) :
    FugaCondicional S.μGlobal S.XE
      (fun i => if S.T k ≤ i ∧ i < S.T (k + 1)
        then 1 - (pCramer i : ℝ) * (1 - (pCramer i : ℝ)) ^ (S.G k + 1) else 1) n := by
  have hpq : ∀ i : ℕ, 0 ≤ (pCramer i : ℝ) * (1 - (pCramer i : ℝ)) ^ (S.G k + 1) ∧
      (pCramer i : ℝ) * (1 - (pCramer i : ℝ)) ^ (S.G k + 1) ≤ 1 := by
    intro i
    have h0 : 0 ≤ (pCramer i : ℝ) := (pCramer i).2.1
    have h1 : (pCramer i : ℝ) ≤ 1 := (pCramer i).2.2
    have hq0 : 0 ≤ (1 - (pCramer i : ℝ)) ^ (S.G k + 1) := pow_nonneg (by linarith) _
    have hq1 : (1 - (pCramer i : ℝ)) ^ (S.G k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have := mul_le_mul h1 hq1 hq0 zero_le_one
    exact ⟨mul_nonneg h0 hq0, by linarith⟩
  have hρ0 : ∀ i : ℕ, 0 ≤ 1 - (pCramer i : ℝ) * (1 - (pCramer i : ℝ)) ^ (S.G k + 1) :=
    fun i => by linarith [(hpq i).2]
  have hρ1 : ∀ i : ℕ, 1 - (pCramer i : ℝ) * (1 - (pCramer i : ℝ)) ^ (S.G k + 1) ≤ 1 :=
    fun i => by linarith [(hpq i).1]
  refine ⟨fun i _ => by split_ifs; exact hρ0 i; norm_num,
          fun i _ => by split_ifs; exact hρ1 i; norm_num, ?_, ?_⟩
  · intro i hi B A hB hA hsep
    by_cases hin : S.T k ≤ i ∧ i < S.T (k + 1)
    · rw [if_pos hin]
      obtain ⟨hi1, hi2⟩ := hin
      set N := max n (S.T (k + 1))
      have hiN : i < N := lt_of_lt_of_le hi (le_max_left _ _)
      let seqDesde : ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ) → ℕ → ℕ :=
        fun p t => S.XDesde k t p.1 p.2.1 p.2.2
      let Bs : Set (ℕ → ℕ) := {f | ∃ ω ∈ B, ∀ t, i < t → t < n → S.XE t ω = f t}
      have hB_iff : ∀ ω, ω ∈ B ↔ (fun t => S.XE t ω) ∈ Bs := fun ω =>
        ⟨fun h => ⟨ω, h, fun _ _ _ => rfl⟩,
         fun ⟨ω', hω', heq⟩ => (hB ω ω' (fun t h1 h2 => (heq t h1 h2).symm)).2 hω'⟩
      let Be : Set (ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ)) :=
        {p | seqDesde p ∈ Bs}
      let Ee : Set (ZMod (phi (S.M k)) × (Π m : ℕ, S.Fibra m) × (ℕ → ℕ)) :=
        Be ∩ {p | S.XDesde k i p.1 p.2.1 p.2.2 ∈ A (seqDesde p)}
      have hBe_eq : B = {ω | (S.sIni k ω.1 ω.2.1 ω.2.2, ω.2.1, ω.2.2) ∈ Be} := by
        ext ω
        rw [hB_iff ω]
        simp only [Be, Bs, seqDesde, Set.mem_setOf_eq]
        constructor
        · rintro ⟨ω', hω', heq⟩
          refine ⟨ω', hω', fun t h1 h2 => ?_⟩
          have hx := S.XDesde_eq_XE (show S.T k ≤ t by omega) ω
          rw [hx]; exact heq t h1 h2
        · rintro ⟨ω', hω', heq⟩
          refine ⟨ω', hω', fun t h1 h2 => ?_⟩
          have hx := S.XDesde_eq_XE (show S.T k ≤ t by omega) ω
          rw [← hx]; exact heq t h1 h2
      have hEe_eq : B ∩ {ω | S.XE i ω ∈ A (fun t => S.XE t ω)} =
          {ω | (S.sIni k ω.1 ω.2.1 ω.2.2, ω.2.1, ω.2.2) ∈ Ee} := by
        ext ω
        simp only [Ee, Set.mem_inter_iff, Set.mem_setOf_eq]
        have h1 : ω ∈ B ↔ (S.sIni k ω.1 ω.2.1 ω.2.2, ω.2.1, ω.2.2) ∈ Be := by rw [hBe_eq]; rfl
        have h2 : S.XE i ω = S.XDesde k i (S.sIni k ω.1 ω.2.1 ω.2.2) ω.2.1 ω.2.2 :=
          (S.XDesde_eq_XE hi1 ω).symm
        have h3 : A (fun t => S.XE t ω) = A (seqDesde (S.sIni k ω.1 ω.2.1 ω.2.2, ω.2.1, ω.2.2)) :=
          hA _ _ (fun t h1' _ => (S.XDesde_eq_XE (show S.T k ≤ t by omega) ω).symm)
        rw [h1, h2, h3]
      have hXD_dep : ∀ t, S.T k ≤ t → t < n →
          ∀ r F₁ F₂ K₁ K₂,
            (∀ m, k ≤ m → m < n → F₁ m = F₂ m) →
            (∀ j, S.T k ≤ j → j < n → K₁ j = K₂ j) →
            S.XDesde k t r F₁ K₁ = S.XDesde k t r F₂ K₂ := by
        intro t ht1 ht2 r F₁ F₂ K₁ K₂ hF hK
        have hle : k ≤ S.ep t := by
          by_contra hlt; push Not at hlt
          have : S.T (S.ep t + 1) ≤ S.T k := S.T_strictMono.monotone (by omega)
          have := S.lt_T_ep_succ t; omega
        have hep_lt : S.ep t < n := lt_of_le_of_lt (S.ep_le t) ht2
        have hTep : S.T (S.ep t) ≤ t := S.T_ep_le t
        unfold XDesde
        have hkd : k + (S.ep t - k) = S.ep t := by omega
        have hTkd : S.T (k + (S.ep t - k)) = S.T (S.ep t) := by rw [hkd]
        have hs := S.sDesde_depende k (S.ep t - k) (rk₁ := r) (rk₂ := r) rfl
          (fun m h1 h2 => hF m h1 (by omega))
          (fun j h1 h2 => hK j h1 (by omega))
        have hsum : ∑ j ∈ Ico (S.T (k + (S.ep t - k))) t, ((K₁ j + 1 : ℕ) : ZMod (phi (S.M (k + (S.ep t - k))))) =
            ∑ j ∈ Ico (S.T (k + (S.ep t - k))) t, ((K₂ j + 1 : ℕ) : ZMod (phi (S.M (k + (S.ep t - k))))) :=
          Finset.sum_congr rfl (fun j hj => by
            have hj1 : S.T k ≤ j := le_trans (S.T_strictMono.monotone (by omega)) (Finset.mem_Ico.1 hj).1
            rw [hK j hj1 (lt_trans (Finset.mem_Ico.1 hj).2 ht2)])
        rw [hs, hsum, hK t ht1 ht2]
      have hBe_dep : ∀ r F₁ F₂ K₁ K₂,
          (∀ m, k ≤ m → m < n → F₁ m = F₂ m) →
          (∀ j, S.T k ≤ j → j < n → K₁ j = K₂ j) →
          ((r, F₁, K₁) ∈ Be ↔ (r, F₂, K₂) ∈ Be) := by
        intro r F₁ F₂ K₁ K₂ hF hK
        simp only [Be, Bs, seqDesde, Set.mem_setOf_eq]
        constructor
        · rintro ⟨ω', hω', heq⟩
          refine ⟨ω', hω', fun t h1 h2 => ?_⟩
          rw [← hXD_dep t (by omega) h2 r F₁ F₂ K₁ K₂ hF hK]
          exact heq t h1 h2
        · rintro ⟨ω', hω', heq⟩
          refine ⟨ω', hω', fun t h1 h2 => ?_⟩
          rw [hXD_dep t (by omega) h2 r F₁ F₂ K₁ K₂ hF hK]
          exact heq t h1 h2
      have hEe_dep : ∀ r F₁ F₂ K₁ K₂,
          (∀ m, k ≤ m → m < n → F₁ m = F₂ m) →
          (∀ j, S.T k ≤ j → j < n → K₁ j = K₂ j) →
          ((r, F₁, K₁) ∈ Ee ↔ (r, F₂, K₂) ∈ Ee) := by
        intro r F₁ F₂ K₁ K₂ hF hK
        simp only [Ee, Set.mem_inter_iff, Set.mem_setOf_eq]
        rw [hBe_dep r F₁ F₂ K₁ K₂ hF hK,
          hXD_dep i hi1 hi r F₁ F₂ K₁ K₂ hF hK,
          hA _ _ (fun t h1 h2 => hXD_dep t (by omega) h2 r F₁ F₂ K₁ K₂ hF hK)]
      rw [hEe_eq, hBe_eq, measureReal_def, measureReal_def,
        S.medida_epoca_uniforme k n Ee hEe_dep, S.medida_epoca_uniforme k n Be hBe_dep]
      have hBe_meas : MeasurableSet Be := S.mensuravel_epoca k n Be
        (fun r F₁ F₂ K₁ K₂ hF hK => hBe_dep r F₁ F₂ K₁ K₂ (fun m _ hm => hF m hm) (fun j _ hj => hK j hj))
      have hEe_meas : MeasurableSet Ee := S.mensuravel_epoca k n Ee
        (fun r F₁ F₂ K₁ K₂ hF hK => hEe_dep r F₁ F₂ K₁ K₂ (fun m _ hm => hF m hm) (fun j _ hj => hK j hj))
      rw [← S.PsiEp_preserva k i hEe_meas, ← S.PsiEp_preserva k i hBe_meas, ← measureReal_def, ← measureReal_def]
      have hpre_Ee : S.PsiEp k i ⁻¹' Ee =
          S.PsiEp k i ⁻¹' Be ∩ {p | p.2.2 i ∈
            {v | H (S.M k) (p.1 - ((v + 1 : ℕ) : ZMod (phi (S.M k)))) v ∈ A (seqDesde (S.PsiEp k i p))}} := by
        ext ⟨r, F, K⟩
        simp only [Ee, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
        have hx := S.XDesde_PsiEp_i hi1 hi2 r F K
        have hF' : (S.PsiEp k i (r, F, K)).2.1 = F := rfl
        have hK' : (S.PsiEp k i (r, F, K)).2.2 = K := rfl
        rw [hF', hK', hx]
      rw [hpre_Ee]
      refine S.fuga_restrita_epoca k N i hiN _ (hρ0 i) (S.PsiEp k i ⁻¹' Be)
        (fun p => {v | H (S.M k) (p.1 - ((v + 1 : ℕ) : ZMod (phi (S.M k)))) v ∈ A (seqDesde (S.PsiEp k i p))})
        ?_ ?_ ?_ ?_ ?_
      · intro r F₁ F₂ K₁ K₂ hF hK
        simp only [Set.mem_preimage]
        have hpsi : (S.PsiEp k i (r, F₁, K₁)).1 = (S.PsiEp k i (r, F₂, K₂)).1 := by
          simp only [PsiEp]; congr 1
          exact Finset.sum_congr rfl (fun j hj => by
            rw [hK j (lt_of_lt_of_le (lt_of_lt_of_le (Finset.mem_Ico.1 hj).2 (by omega : i + 1 ≤ S.T (k + 1))) (le_max_right _ _))])
        have h1 : (S.PsiEp k i (r, F₁, K₁)) = ((S.PsiEp k i (r, F₂, K₂)).1, F₁, K₁) := by
          simp only [PsiEp] at hpsi ⊢; exact Prod.ext hpsi rfl
        rw [h1]
        exact hBe_dep _ F₁ F₂ K₁ K₂ (fun m _ hm => hF m (lt_of_lt_of_le hm (le_max_left _ _)))
          (fun j _ hj => hK j (lt_of_lt_of_le hj (le_max_left _ _)))
      · intro r F₁ F₂ K₁ K₂ hF hK
        ext v; simp only [Set.mem_setOf_eq]
        have hpsi : (S.PsiEp k i (r, F₁, K₁)).1 = (S.PsiEp k i (r, F₂, K₂)).1 := by
          simp only [PsiEp]; congr 1
          exact Finset.sum_congr rfl (fun j hj => by
            rw [hK j (lt_of_lt_of_le (lt_of_lt_of_le (Finset.mem_Ico.1 hj).2 (by omega : i + 1 ≤ S.T (k + 1))) (le_max_right _ _))])
        have hAeq : A (seqDesde (S.PsiEp k i (r, F₁, K₁))) = A (seqDesde (S.PsiEp k i (r, F₂, K₂))) := by
          refine hA _ _ (fun t h1 h2 => ?_)
          simp only [seqDesde]
          have h1' : (S.PsiEp k i (r, F₁, K₁)).1 = (S.PsiEp k i (r, F₂, K₂)).1 := hpsi
          rw [h1']
          exact hXD_dep t (by omega) h2 _ F₁ F₂ K₁ K₂
            (fun m _ hm => hF m (lt_of_lt_of_le hm (le_max_left _ _)))
            (fun j _ hj => hK j (lt_of_lt_of_le hj (le_max_left _ _)))
        rw [hAeq]
      · intro r F K v
        simp only [Set.mem_preimage, Be, Bs, seqDesde, Set.mem_setOf_eq]
        constructor
        · rintro ⟨ω', hω', heq⟩
          refine ⟨ω', hω', fun t h1 h2 => ?_⟩
          have hx := S.XDesde_PsiEp_futuro hi1 hi2 h1 r F K v
          have h0 := heq t h1 h2
          change S.XE t ω' = S.XDesde k t (S.PsiEp k i (r, F, Function.update K i v)).1 F (Function.update K i v) at h0
          change S.XE t ω' = S.XDesde k t (S.PsiEp k i (r, F, K)).1 F K
          rw [← hx]; exact h0
        · rintro ⟨ω', hω', heq⟩
          refine ⟨ω', hω', fun t h1 h2 => ?_⟩
          have hx := S.XDesde_PsiEp_futuro hi1 hi2 h1 r F K v
          have h0 := heq t h1 h2
          change S.XE t ω' = S.XDesde k t (S.PsiEp k i (r, F, K)).1 F K at h0
          change S.XE t ω' = S.XDesde k t (S.PsiEp k i (r, F, Function.update K i v)).1 F (Function.update K i v)
          rw [hx]; exact h0
      · intro r F K v
        ext w; simp only [Set.mem_setOf_eq]
        have hAeq : A (seqDesde (S.PsiEp k i (r, F, Function.update K i v))) = A (seqDesde (S.PsiEp k i (r, F, K))) := by
          refine hA _ _ (fun t h1 _ => ?_)
          exact S.XDesde_PsiEp_futuro hi1 hi2 h1 r F K v
        rw [hAeq]
      · intro p
        exact fuga_tras_local (S.M k) (S.h2 k) (pCramer i) (pCramer_ne_zero i) (S.G k) (S.hG k)
          p.1 _ (hsep _)
    · rw [if_neg hin, one_mul]
      exact measureReal_mono Set.inter_subset_left
  · intro i hi B A hB hA hsep
    by_cases hin : S.T k ≤ i ∧ i < S.T (k + 1)
    · rw [if_pos hin]
      obtain ⟨hi1, hi2⟩ := hin
      have hep_i : S.ep i = k := S.ep_eq_of_mem hi1 hi2
      let pos_i : S.ΩGlobal → ZMod (phi (S.M k)) := fun ω =>
        S.sIni k ω.1 ω.2.1 ω.2.2 + ∑ j ∈ Ico (S.T k) i, ((ω.2.2 j + 1 : ℕ) : ZMod (phi (S.M k)))
      have hXE_i : ∀ ω, S.XE i ω = H (S.M k) (pos_i ω) (ω.2.2 i) := fun ω => by
        unfold XE; generalize S.ep i = k' at hep_i ⊢; subst hep_i; rfl
      have hset : B ∩ {ω | S.XE i ω ∈ A (fun t => S.XE t ω)} =
          B ∩ {ω | ω.2.2 i ∈ {v | H (S.M k) (pos_i ω) v ∈ A (fun t => S.XE t ω)}} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hXE_i ω]
      rw [hset]
      change (S.μEpoca 0).real _ ≤ _ * (S.μEpoca 0).real B
      refine S.fuga_restrita_epoca 0 n i hi _ (hρ0 i) B
        (fun ω => {v | H (S.M k) (pos_i ω) v ∈ A (fun t => S.XE t ω)}) ?_ ?_ ?_ ?_ ?_
      · intro r F₁ F₂ K₁ K₂ hF hK
        exact hB (r, F₁, K₁) (r, F₂, K₂) (fun t ht => S.XE_depende t rfl
          (fun m hm => hF m (lt_of_lt_of_le hm (le_trans (S.ep_le t) (by omega))))
          (fun j hj => hK j (by omega)))
      · intro r F₁ F₂ K₁ K₂ hF hK
        ext v; simp only [Set.mem_setOf_eq]
        have hpos : pos_i (r, F₁, K₁) = pos_i (r, F₂, K₂) := by
          dsimp only [pos_i]
          have hs := S.sIni_depende k (r₁ := r) (r₂ := r) rfl
            (fun m hm => hF m (lt_of_lt_of_le hm (le_trans (by rw [← hep_i]; exact S.ep_le i) hi.le)))
            (fun j hj => hK j (by omega))
          have hsum : ∑ j ∈ Ico (S.T k) i, ((K₁ j + 1 : ℕ) : ZMod (phi (S.M k))) =
              ∑ j ∈ Ico (S.T k) i, ((K₂ j + 1 : ℕ) : ZMod (phi (S.M k))) :=
            Finset.sum_congr rfl (fun j hj => by rw [hK j (lt_trans (Finset.mem_Ico.1 hj).2 hi)])
          rw [hs, hsum]
        have hAeq : A (fun t => S.XE t (r, F₁, K₁)) = A (fun t => S.XE t (r, F₂, K₂)) :=
          hA _ _ (fun t ht => S.XE_depende t rfl
            (fun m hm => hF m (lt_of_lt_of_le hm (le_trans (S.ep_le t) (by omega))))
            (fun j hj => hK j (by omega)))
        rw [hpos, hAeq]
      · intro r F K v
        exact hB (r, F, Function.update K i v) (r, F, K) (fun t ht => S.XE_depende t rfl
          (fun _ _ => rfl) (fun j hj => Function.update_of_ne (by omega) _ _))
      · intro r F K v
        ext w; simp only [Set.mem_setOf_eq]
        have hpos : pos_i (r, F, Function.update K i v) = pos_i (r, F, K) := by
          dsimp only [pos_i]
          have hs := S.sIni_depende k (r₁ := r) (r₂ := r) (F₁ := F) (F₂ := F)
            (K₁ := Function.update K i v) (K₂ := K) rfl (fun _ _ => rfl)
            (fun j hj => Function.update_of_ne (show j ≠ i by omega) v K)
          have hsum : ∑ j ∈ Ico (S.T k) i, ((Function.update K i v j + 1 : ℕ) : ZMod (phi (S.M k))) =
              ∑ j ∈ Ico (S.T k) i, ((K j + 1 : ℕ) : ZMod (phi (S.M k))) :=
            Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (by have := (Finset.mem_Ico.1 hj).2; omega)])
          rw [hs, hsum]
        have hAeq : A (fun t => S.XE t (r, F, Function.update K i v)) = A (fun t => S.XE t (r, F, K)) :=
          hA _ _ (fun t ht => S.XE_depende t rfl (fun _ _ => rfl)
            (fun j hj => Function.update_of_ne (by omega) _ _))
        rw [hpos, hAeq]
      · intro ω
        exact fuga_frente_local (S.M k) (S.h2 k) (pCramer i) (pCramer_ne_zero i) (S.G k) (S.hG k)
          (pos_i ω) _ (hsep _)
    · rw [if_neg hin, one_mul]
      exact measureReal_mono Set.inter_subset_left

/-- **Fator de fuga na época `k ≥ 1`**: como `4 (G k + 1) ≤ log² (T k + 1)`, vale
`(1 - pCramer i)^(G k + 1) ≥ exp (-log (T k + 1) / 2) = (T k + 1)^(-1/2)` para todo `i ≥ T k`. -/
lemma fator_fuga_ge (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : S.T k ≤ i) :
    Real.exp (-(Real.log ((S.T k : ℝ) + 1) / 2)) ≤ (1 - (pCramer i : ℝ)) ^ (S.G k + 1) := by
  have hT2 : (2 : ℝ) ≤ S.T k := by exact_mod_cast S.T_pos hk
  have hG := S.hG_le_log k hk
  have hlog_mono : Real.log ((S.T k : ℝ) + 1) ≤ Real.log ((i : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show S.T k + 1 ≤ i + 1 by omega))
  have hℓ0 : 0 < Real.log ((S.T k : ℝ) + 1) := Real.log_pos (by linarith)
  have hpi : (pCramer i : ℝ) ≤ 2 / (2 + Real.log ((S.T k : ℝ) + 1)) := by
    rw [pCramer_val]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  generalize Real.log ((S.T k : ℝ) + 1) = ℓ at hG hℓ0 hpi ⊢
  have h2ℓ : (2 + ℓ) ≠ 0 := by linarith
  have hpT1 : 2 / (2 + ℓ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hq : 1 - 2 / (2 + ℓ) = ℓ / (2 + ℓ) := by
    rw [eq_div_iff h2ℓ, sub_mul, div_mul_cancel₀ _ h2ℓ]; ring
  have hratio : 2 / (2 + ℓ) / (1 - 2 / (2 + ℓ)) = 2 / ℓ := by
    rw [hq, div_div_eq_mul_div, div_mul_cancel₀ _ h2ℓ]
  have h1 := exp_neg_le_pow (2 / (2 + ℓ)) hpT1 (S.G k + 1)
  rw [hratio] at h1
  have h2 : (1 - 2 / (2 + ℓ)) ^ (S.G k + 1) ≤ (1 - (pCramer i : ℝ)) ^ (S.G k + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  refine le_trans (Real.exp_le_exp.2 ?_) (le_trans h1 h2)
  have hmul : ((S.G k + 1 : ℕ) : ℝ) * (2 / ℓ) ≤ ℓ / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hℓ0]
    push_cast
    nlinarith
  linarith

/-! ## 5. Cauda polilogarítmica e Teorema Principal (`gilbreath_roda_crescente`) -/

/-- Cauda polilogarítmica sob `μCramer`: quase certamente `K t ≤ (2 + log (t + 1))^2` eventualmente. -/
lemma cauda_cramer_log2_ae :
    ∀ᵐ K ∂μCramer, ∀ᶠ t : ℕ in atTop, (K t : ℝ) ≤ (2 + Real.log ((t : ℝ) + 1)) ^ 2 := by
  let Ebad : ℕ → Set (ℕ → ℕ) := fun t => {K | (2 + Real.log ((t : ℝ) + 1)) ^ 2 < (K t : ℝ)}
  have hbound : ∀ t : ℕ, μCramer.real (Ebad t) ≤ 1 / ((t : ℝ) + 1) ^ 2 := by
    intro t
    have hlog0 : 0 ≤ Real.log ((t : ℝ) + 1) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) t; linarith)
    set L := 2 + Real.log ((t : ℝ) + 1)
    have hLpos : 0 < L := by dsimp [L]; linarith
    have hmap : μCramer.map (fun K : ℕ → ℕ => K t) = geometricMeasure (pCramer t) :=
      Measure.infinitePi_map_eval _ t
    have hset : Ebad t = (fun K : ℕ → ℕ => K t) ⁻¹' {v : ℕ | Nat.floor (L ^ 2) + 1 ≤ v} := by
      ext K; simp only [Ebad, Set.mem_setOf_eq, Set.mem_preimage]
      constructor
      · intro h; have := (Nat.floor_lt (sq_nonneg L)).2 h; omega
      · intro h; exact lt_of_lt_of_le (Nat.lt_floor_add_one (L ^ 2)) (by exact_mod_cast h)
    rw [hset, measureReal_def, ← Measure.map_apply (measurable_pi_apply t) MeasurableSet.of_discrete,
      hmap, ← measureReal_def, geom_cauda (pCramer t) (pCramer_ne_zero t)]
    set m := Nat.floor (L ^ 2) + 1
    have hm : L ^ 2 ≤ (m : ℝ) := by
      have := Nat.lt_floor_add_one (L ^ 2); push_cast [m]; linarith
    have h1 : 1 - (pCramer t : ℝ) ≤ Real.exp (-(pCramer t : ℝ)) := by
      linarith [Real.add_one_le_exp (-(pCramer t : ℝ))]
    have hpow : (1 - (pCramer t : ℝ)) ^ m ≤ (Real.exp (-(pCramer t : ℝ))) ^ m :=
      pow_le_pow_left₀ (by have := (pCramer t).2.2; linarith) h1 m
    rw [← Real.exp_nat_mul] at hpow
    have harg : 2 * L ≤ (m : ℝ) * (pCramer t : ℝ) := by
      rw [pCramer_val]
      have : 2 * L = L ^ 2 * (2 / L) := by field_simp [hLpos.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    have hexp : Real.exp ((m : ℝ) * -(pCramer t : ℝ)) ≤ Real.exp (-(2 * Real.log ((t : ℝ) + 1))) :=
      Real.exp_le_exp.2 (by dsimp [L] at harg; linarith)
    have hval : Real.exp (-(2 * Real.log ((t : ℝ) + 1))) = 1 / ((t : ℝ) + 1) ^ 2 := by
      rw [show -(2 * Real.log ((t : ℝ) + 1)) = -Real.log (((t : ℝ) + 1) ^ 2) by
            rw [Real.log_pow]; push_cast; ring,
        Real.exp_neg, Real.exp_log (by positivity), one_div]
    exact le_trans (le_trans hpow hexp) (le_of_eq hval)
  have htsum : (∑' t, μCramer (Ebad t)) ≠ ⊤ := tsum_ne_top_inv_sq Ebad 0 (fun t _ => hbound t)
  have hbc : ∀ᵐ K ∂μCramer, ∀ᶠ t in atTop, K ∉ Ebad t := by
    have h0 : μCramer (limsup Ebad atTop) = 0 := measure_limsup_atTop_eq_zero htsum
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro K hK
    simp only [Set.mem_setOf_eq, not_eventually, Classical.not_not] at hK
    exact mem_limsup_iff_frequently_mem.2 hK
  filter_upwards [hbc] with K hK
  filter_upwards [hK] with t ht
  simp only [Ebad, Set.mem_setOf_eq, not_lt] at ht
  exact ht

/-- Cota elementar de crescimento polilogarítmico contra potência:
`log t ≤ 16 * t^(1/16)` para `t ≥ 1` (usando 4 raízes quadradas). -/
lemma log_le_dezesseis (t : ℝ) (ht : 1 ≤ t) :
    Real.log t ≤ 16 * Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt t))) := by
  have h1 : 0 < Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt t))) :=
    Real.sqrt_pos.2 (Real.sqrt_pos.2 (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))))
  have h2 := Real.log_le_sub_one_of_pos h1
  rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (Real.sqrt_nonneg _),
    Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by linarith)] at h2
  linarith

/-- Cota assintótica principal: para `D n = ⌊(2 + log(n + 1))^4⌋ + 1` e `n` suficientemente grande,
`2^(D n) * (e * n / D n + e)^(2 * D n) * exp (- n / (4 * (2 + log (n + 1)) * √(n + 1))) ≤ 1 / (n + 1)^2`. -/
lemma cota_torres_polilog :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let D := Nat.floor ((2 + Real.log ((n : ℝ) + 1)) ^ 4) + 1
      (2 : ℝ) ^ D * (Real.exp 1 * (n : ℝ) / D + Real.exp 1) ^ (2 * D) *
        Real.exp (-((n : ℝ) / (4 * (2 + Real.log ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1)))) ≤
        1 / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((10 ^ 10 : ℝ) ^ 8 + 16)
  refine ⟨N₀, fun n hn => ?_⟩
  dsimp only
  set L : ℝ := 2 + Real.log ((n : ℝ) + 1)
  set D : ℕ := Nat.floor (L ^ 4) + 1
  have hn_ge : (10 ^ 10 : ℝ) ^ 8 + 16 < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg hn1
  have hL2 : 2 ≤ L := by dsimp [L]; linarith
  have hD_pos : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hD_le : (D : ℝ) ≤ 2 * L ^ 4 := by
    have hfl : (Nat.floor (L ^ 4) : ℝ) ≤ L ^ 4 := Nat.floor_le (by positivity)
    have hL4 : (1 : ℝ) ≤ L ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL2 4)
    dsimp [D]; push_cast; linarith
  have hbase : Real.exp 1 * (n : ℝ) / D + Real.exp 1 ≤ Real.exp L := by
    have h1 : Real.exp 1 * (n : ℝ) / D ≤ Real.exp 1 * (n : ℝ) :=
      div_le_self (by positivity) hD_pos
    have h2 : Real.exp 1 * ((n : ℝ) + 1) ≤ Real.exp L := by
      have hLexp : Real.exp L = Real.exp 2 * ((n : ℝ) + 1) := by
        dsimp [L]; rw [Real.exp_add, Real.exp_log (by linarith)]
      rw [hLexp]
      have he : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.2 (by norm_num)
      nlinarith
    linarith
  have hcomb : (2 : ℝ) ^ D * (Real.exp 1 * (n : ℝ) / D + Real.exp 1) ^ (2 * D) ≤ Real.exp (3 * L * D) := by
    have h2e : (2 : ℝ) ≤ Real.exp L := by
      calc (2 : ℝ) ≤ L := hL2
        _ ≤ L + 1 := by linarith
        _ ≤ Real.exp L := Real.add_one_le_exp L
    have h1 : (2 : ℝ) ^ D ≤ (Real.exp L) ^ D := pow_le_pow_left₀ (by norm_num) h2e D
    have h2 : (Real.exp 1 * (n : ℝ) / D + Real.exp 1) ^ (2 * D) ≤ (Real.exp L) ^ (2 * D) :=
      pow_le_pow_left₀ (by positivity) hbase (2 * D)
    calc (2 : ℝ) ^ D * (Real.exp 1 * (n : ℝ) / D + Real.exp 1) ^ (2 * D)
        ≤ (Real.exp L) ^ D * (Real.exp L) ^ (2 * D) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Real.exp ((D : ℝ) * L) * Real.exp (((2 * D : ℕ) : ℝ) * L) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      _ = Real.exp (3 * L * D) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
  -- `v = (n + 1)^(1/16)`, so `v^8 = √(n + 1)` and `v^16 = n + 1`
  set v := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ((n : ℝ) + 1))))
  have hv8 : v ^ 8 = Real.sqrt ((n : ℝ) + 1) := by
    have h1 : v ^ 2 = Real.sqrt (Real.sqrt (Real.sqrt ((n : ℝ) + 1))) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (v ^ 2) ^ 2 = Real.sqrt (Real.sqrt ((n : ℝ) + 1)) := by rw [h1]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
    have h3 : ((v ^ 2) ^ 2) ^ 2 = Real.sqrt ((n : ℝ) + 1) := by rw [h2]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
    linarith [show ((v ^ 2) ^ 2) ^ 2 = v ^ 8 by ring]
  have hv16 : v ^ 16 = (n : ℝ) + 1 := by
    have h4 : (v ^ 8) ^ 2 = (n : ℝ) + 1 := by rw [hv8]; exact Real.sq_sqrt (by linarith)
    linarith [show (v ^ 8) ^ 2 = v ^ 16 by ring]
  have hv_gt : (10 ^ 10 : ℝ) < v ^ 2 := by
    have h1 : (10 ^ 10 : ℝ) ^ 8 < (v ^ 2) ^ 8 := by
      have : (v ^ 2) ^ 8 = v ^ 16 := by ring
      rw [this, hv16]; linarith
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle 8
    linarith
  have hv1 : 1 ≤ v :=
    Real.one_le_sqrt.2 (Real.one_le_sqrt.2 (Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hn1)))
  have hL_le : L ≤ 18 * v := by
    have := log_le_dezesseis ((n : ℝ) + 1) hn1
    dsimp [L, v]; linarith
  have hspos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  have hexp_cmp : 4 * L * Real.sqrt ((n : ℝ) + 1) * (3 * L * D + 2 * L) ≤ (n : ℝ) := by
    have h1 : 3 * L * D + 2 * L ≤ 8 * L ^ 5 := by
      have hL4 : (1 : ℝ) ≤ L ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL2 4)
      have hL5 : L ≤ L ^ 5 := by
        calc L = L * 1 := (mul_one L).symm
          _ ≤ L * L ^ 4 := mul_le_mul_of_nonneg_left hL4 (by linarith)
          _ = L ^ 5 := by ring
      have hLD : L * D ≤ 2 * L ^ 5 := by
        calc L * D ≤ L * (2 * L ^ 4) := mul_le_mul_of_nonneg_left hD_le (by linarith)
          _ = 2 * L ^ 5 := by ring
      linarith
    have hv8nn : 0 ≤ v ^ 8 := by rw [hv8]; exact hspos.le
    have h2 : 4 * L * Real.sqrt ((n : ℝ) + 1) * (3 * L * D + 2 * L) ≤ 32 * L ^ 6 * v ^ 8 := by
      rw [← hv8]
      calc 4 * L * v ^ 8 * (3 * L * D + 2 * L) ≤ 4 * L * v ^ 8 * (8 * L ^ 5) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) hv8nn)
        _ = 32 * L ^ 6 * v ^ 8 := by ring
    have h3 : L ^ 6 ≤ (18 * v) ^ 6 := pow_le_pow_left₀ (by linarith) hL_le 6
    have h7 : 32 * L ^ 6 * v ^ 8 ≤ 32 * (18 * v) ^ 6 * v ^ 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) hv8nn
    have h4 : 32 * (18 * v) ^ 6 * v ^ 8 ≤ v ^ 16 / 2 := by
      have h5 : 32 * (18 * v) ^ 6 * v ^ 8 = 32 * 18 ^ 6 * v ^ 14 := by ring
      have h6 : v ^ 16 = v ^ 14 * v ^ 2 := by ring
      rw [h5, h6]
      have hv14 : 0 < v ^ 14 := by positivity
      nlinarith [mul_pos hv14 (sub_pos.2 hv_gt)]
    linarith
  have hexp_le : 3 * L * D - (n : ℝ) / (4 * L * Real.sqrt ((n : ℝ) + 1)) ≤
      -(2 * Real.log ((n : ℝ) + 1)) := by
    have hdiv : 3 * L * D + 2 * L ≤ (n : ℝ) / (4 * L * Real.sqrt ((n : ℝ) + 1)) := by
      rw [le_div_iff₀ (mul_pos (by linarith) hspos)]
      have hcomm : (3 * L * D + 2 * L) * (4 * L * Real.sqrt ((n : ℝ) + 1)) =
          4 * L * Real.sqrt ((n : ℝ) + 1) * (3 * L * D + 2 * L) := by ring
      rw [hcomm]; exact hexp_cmp
    dsimp [L] at hdiv ⊢
    linarith
  calc (2 : ℝ) ^ D * (Real.exp 1 * (n : ℝ) / D + Real.exp 1) ^ (2 * D) *
        Real.exp (-((n : ℝ) / (4 * L * Real.sqrt ((n : ℝ) + 1))))
      ≤ Real.exp (3 * L * D) * Real.exp (-((n : ℝ) / (4 * L * Real.sqrt ((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_right hcomb (Real.exp_nonneg _)
    _ = Real.exp (3 * L * D - (n : ℝ) / (4 * L * Real.sqrt ((n : ℝ) + 1))) := by
        rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp (-(2 * Real.log ((n : ℝ) + 1))) := Real.exp_le_exp.2 hexp_le
    _ = 1 / ((n : ℝ) + 1) ^ 2 := by
        rw [show -(2 * Real.log ((n : ℝ) + 1)) = -Real.log (((n : ℝ) + 1) ^ 2) by
              rw [Real.log_pow]; push_cast; ring,
          Real.exp_neg, Real.exp_log (by positivity), one_div]

/-- **TEOREMA NOVO (Cramér–Granville com nível de crivo crescente `M k → ∞`, resto inicial uniforme):**
para qualquer `SistemaEpocas` `S`, quase certamente a diagonal esquerda de Gilbreath do processo
de lacunas `S.XE` cai em `{0, 1}` após finitas linhas. -/
theorem gilbreath_roda_crescente_unif :
    ∀ᵐ ω ∂S.μGlobal, ∀ᶠ n in atTop, E (fun t => S.XE t ω) (n - 1) 0 ≤ 1 := by
  let D_of : ℕ → ℕ := fun n => Nat.floor ((2 + Real.log ((n : ℝ) + 1)) ^ 4) + 1
  have hcauda : ∀ᵐ ω ∂S.μGlobal, ∀ᶠ n in atTop, ∀ t < n, S.XE t ω ≤ D_of n := by
    have hmap : S.μGlobal.map (fun ω : S.ΩGlobal => ω.2.2) = μCramer := by
      unfold μGlobal
      rw [show (fun ω : S.ΩGlobal => ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
        ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
        Measure.map_snd_prod, measure_univ, one_smul]
    have hK := ae_of_ae_map (measurable_snd.comp measurable_snd).aemeasurable
      (hmap.symm ▸ cauda_cramer_log2_ae)
    filter_upwards [hK] with ω hω
    rw [eventually_atTop] at hω ⊢
    obtain ⟨N₁, hN₁⟩ := hω
    let B₀ : ℕ := (range N₁).sup (fun t => S.XE t ω)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.exp (B₀ + S.M 0 + 16))
    refine ⟨max (max N₁ N₂) (2 * S.T 1), fun n hn t ht => ?_⟩
    have hn_ge2 : 2 * S.T 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_geN2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hlog_big : (B₀ : ℝ) + S.M 0 + 16 ≤ Real.log ((n : ℝ) + 1) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have : (N₂ : ℝ) ≤ n := by exact_mod_cast hn_geN2
      linarith
    have hn1' : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hL : 2 ≤ 2 + Real.log ((n : ℝ) + 1) := by
      have := Real.log_nonneg hn1'; linarith
    by_cases ht1 : t < N₁
    · have hle : S.XE t ω ≤ B₀ := Finset.le_sup (f := fun t => S.XE t ω) (Finset.mem_range.2 ht1)
      have h1 : (B₀ : ℝ) ≤ (2 + Real.log ((n : ℝ) + 1)) ^ 4 := by
        have hB_le : (B₀ : ℝ) ≤ 2 + Real.log ((n : ℝ) + 1) := by linarith
        have hL3 : (1 : ℝ) ≤ (2 + Real.log ((n : ℝ) + 1)) ^ 3 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 3)
        have hpow : (2 + Real.log ((n : ℝ) + 1)) ≤ (2 + Real.log ((n : ℝ) + 1)) ^ 4 := by
          calc (2 + Real.log ((n : ℝ) + 1)) = (2 + Real.log ((n : ℝ) + 1)) * 1 := (mul_one _).symm
            _ ≤ (2 + Real.log ((n : ℝ) + 1)) * (2 + Real.log ((n : ℝ) + 1)) ^ 3 :=
                mul_le_mul_of_nonneg_left hL3 (by linarith)
            _ = (2 + Real.log ((n : ℝ) + 1)) ^ 4 := by ring
        linarith
      have h2 : (S.XE t ω : ℝ) < (D_of n : ℝ) := by
        dsimp [D_of]; push_cast
        exact lt_of_le_of_lt (le_trans (by exact_mod_cast hle) h1) (Nat.lt_floor_add_one _)
      exact_mod_cast h2.le
    · have hKt : (ω.2.2 t : ℝ) ≤ (2 + Real.log ((t : ℝ) + 1)) ^ 2 := hN₁ t (by omega)
      have hlog_t : Real.log ((t : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show t + 1 ≤ n + 1 by omega))
      have ht1' : (1 : ℝ) ≤ (t : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) t; linarith
      have hKt_L : (ω.2.2 t : ℝ) ≤ (2 + Real.log ((n : ℝ) + 1)) ^ 2 :=
        le_trans hKt (pow_le_pow_left₀ (by have := Real.log_nonneg ht1'; linarith)
          (by linarith) 2)
      have hX_le : (S.XE t ω : ℝ) ≤ (2 + Real.log ((n : ℝ) + 1)) * ((ω.2.2 t : ℝ) + 1) := by
        have hK0 : (0 : ℝ) ≤ (ω.2.2 t : ℝ) + 1 := by positivity
        by_cases he0 : S.ep t = 0
        · have h0 : (S.XE t ω : ℝ) ≤ (S.M (S.ep t) : ℝ) * ((ω.2.2 t : ℝ) + 1) := by
            exact_mod_cast S.XE_le t ω
          rw [he0] at h0
          have hB0 : (0 : ℝ) ≤ B₀ := Nat.cast_nonneg _
          exact le_trans h0 (mul_le_mul_of_nonneg_right (by linarith) hK0)
        · have h1 := S.hJ_le_log (S.ep t) (by omega)
          have hT_le : S.T (S.ep t) ≤ n := le_trans (S.T_ep_le t) ht.le
          have hlog_T : Real.log ((S.T (S.ep t) : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (show S.T (S.ep t) + 1 ≤ n + 1 by omega))
          have h2 : 2 * (S.XE t ω : ℝ) ≤ (S.J (S.ep t) : ℝ) * ((ω.2.2 t : ℝ) + 1) := by
            exact_mod_cast S.XE_le_J t ω
          have h3 : (S.J (S.ep t) : ℝ) * ((ω.2.2 t : ℝ) + 1) ≤
              2 * (2 + Real.log ((n : ℝ) + 1)) * ((ω.2.2 t : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) hK0
          linarith
      have hL3 : (2 + Real.log ((n : ℝ) + 1)) * ((ω.2.2 t : ℝ) + 1) ≤ (2 + Real.log ((n : ℝ) + 1)) ^ 4 := by
        set L := 2 + Real.log ((n : ℝ) + 1)
        have h1 : L * ((ω.2.2 t : ℝ) + 1) ≤ L * (L ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2 : L * (L ^ 2 + 1) ≤ L ^ 4 := by
          have : L ^ 2 + 1 ≤ L ^ 3 := by nlinarith
          calc L * (L ^ 2 + 1) ≤ L * L ^ 3 := mul_le_mul_of_nonneg_left this (by linarith)
            _ = L ^ 4 := by ring
        linarith
      have hfin : (S.XE t ω : ℝ) < (D_of n : ℝ) := by
        dsimp [D_of]; push_cast
        exact lt_of_le_of_lt (le_trans hX_le hL3) (Nat.lt_floor_add_one _)
      exact_mod_cast hfin.le
  let Bad : ℕ → Set S.ΩGlobal := fun n =>
    {ω | (∀ t < n, S.XE t ω ≤ D_of n) ∧ 2 ≤ E (fun t => S.XE t ω) (n - 1) 0}
  obtain ⟨N₀, hN₀⟩ := cota_torres_polilog
  have hbad_bound : ∀ n ≥ max N₀ (2 * S.T 1), S.μGlobal.real (Bad n) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n hn
    have hn_ge2 : 2 * S.T 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_N0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : 1 ≤ n := by have := S.hT1; omega
    set k := S.ep (n - 1)
    have hTk_lt : S.T k < n := by have h := S.T_ep_le (n - 1); change S.T k ≤ n - 1 at h; omega
    have hn_le_Tk1 : n ≤ S.T (k + 1) := by have h := S.lt_T_ep_succ (n - 1); change n - 1 < S.T (k + 1) at h; omega
    have hk_ge1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have h1 : n ≤ S.T 1 := by simpa [hk0] using hn_le_Tk1
      have := S.hT1; omega
    have hex_active : ∃ ks : ℕ, 1 ≤ ks ∧ S.T ks < n ∧
        n ≤ 4 * ((range n).filter (fun i => S.T ks ≤ i ∧ i < S.T (ks + 1))).card := by
      by_cases h2T : 2 * S.T k ≤ n
      · refine ⟨k, hk_ge1, hTk_lt, ?_⟩
        have hsub : Ico (S.T k) n ⊆ (range n).filter (fun i => S.T k ≤ i ∧ i < S.T (k + 1)) := by
          intro i hi; simp only [mem_Ico] at hi
          simp only [mem_filter, mem_range]; exact ⟨hi.2, hi.1, lt_of_lt_of_le hi.2 hn_le_Tk1⟩
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Ico] at hc; omega
      · have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by omega
          rw [hk1] at h2T; omega
        refine ⟨k - 1, by omega, lt_trans (S.T_strictMono (by omega)) hTk_lt, ?_⟩
        have hsub : Ico (S.T (k - 1)) (S.T k) ⊆
            (range n).filter (fun i => S.T (k - 1) ≤ i ∧ i < S.T (k - 1 + 1)) := by
          intro i hi; simp only [mem_Ico] at hi
          simp only [mem_filter, mem_range]
          exact ⟨lt_trans hi.2 hTk_lt, hi.1, by rw [show k - 1 + 1 = k by omega]; exact hi.2⟩
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Ico] at hc
        have hdb := S.hTdouble (k - 1)
        rw [show k - 1 + 1 = k by omega] at hdb
        omega
    obtain ⟨ks, hks1, hTks_lt, hcard⟩ := hex_active
    have hD_ge1 : 1 ≤ D_of n := Nat.succ_le_succ (Nat.zero_le _)
    have hprop := proposicao_4_1_geral hn_pos hD_ge1 (S.fugaCondicional_epoca ks n)
    set A := (range n).filter (fun i => S.T ks ≤ i ∧ i < S.T (ks + 1))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hlogn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hLpos : 0 < 2 + Real.log ((n : ℝ) + 1) := by linarith
    have hs_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
    have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
    -- uniform escape on the active epoch: `c = pCramer n / √(n + 1)`
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 / (2 + Real.log ((n : ℝ) + 1)) * (1 / Real.sqrt ((n : ℝ) + 1)) :=
      ⟨_, rfl⟩
    have h2L : 2 / (2 + Real.log ((n : ℝ) + 1)) ≤ 1 := by rw [div_le_one hLpos]; linarith
    have h2L0 : 0 ≤ 2 / (2 + Real.log ((n : ℝ) + 1)) := (div_pos (by norm_num) hLpos).le
    have hinv0 : 0 ≤ 1 / Real.sqrt ((n : ℝ) + 1) := (div_pos one_pos hs_pos).le
    have hinv1 : 1 / Real.sqrt ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hs_pos]; exact hs1
    have hc0 : 0 ≤ c := by rw [hc]; exact mul_nonneg h2L0 hinv0
    have hc1 : c ≤ 1 := by
      rw [hc]
      have := mul_le_mul h2L hinv1 hinv0 zero_le_one
      linarith
    have hp_ge : ∀ i < n, 2 / (2 + Real.log ((n : ℝ) + 1)) ≤ (pCramer i : ℝ) := by
      intro i hi
      rw [pCramer_val]
      have h0 : 0 ≤ Real.log ((i : ℝ) + 1) :=
        Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) i; linarith)
      have hle : Real.log ((i : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show i + 1 ≤ n + 1 by omega))
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hq_ge : ∀ i, S.T ks ≤ i →
        1 / Real.sqrt ((n : ℝ) + 1) ≤ (1 - (pCramer i : ℝ)) ^ (S.G ks + 1) := by
      intro i hi
      refine le_trans ?_ (S.fator_fuga_ge ks hks1 i hi)
      have hTn : Real.log ((S.T ks : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show S.T ks + 1 ≤ n + 1 by omega))
      have hsq : Real.exp (-(Real.log ((n : ℝ) + 1) / 2)) = 1 / Real.sqrt ((n : ℝ) + 1) := by
        rw [Real.exp_neg, Real.exp_half, Real.exp_log (by linarith), one_div]
      rw [← hsq]
      exact Real.exp_le_exp.2 (by linarith)
    have hprod_le : ∏ i ∈ range n,
        (if S.T ks ≤ i ∧ i < S.T (ks + 1)
          then 1 - (pCramer i : ℝ) * (1 - (pCramer i : ℝ)) ^ (S.G ks + 1) else 1) ≤
        (1 - c) ^ A.card := by
      rw [← Finset.prod_filter]
      have hconst : (1 - c) ^ A.card = ∏ _i ∈ A, (1 - c) := by rw [Finset.prod_const]
      rw [hconst]
      refine Finset.prod_le_prod (fun i _ => ?_) (fun i hi => ?_)
      · have h0 : 0 ≤ (pCramer i : ℝ) := (pCramer i).2.1
        have h1 : (pCramer i : ℝ) ≤ 1 := (pCramer i).2.2
        have hq0 : 0 ≤ (1 - (pCramer i : ℝ)) ^ (S.G ks + 1) := pow_nonneg (by linarith) _
        have hq1 : (1 - (pCramer i : ℝ)) ^ (S.G ks + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have := mul_le_mul h1 hq1 hq0 zero_le_one
        linarith
      · have hmem := Finset.mem_filter.1 hi
        have hin : i < n := Finset.mem_range.1 hmem.1
        have hcle : c ≤ (pCramer i : ℝ) * (1 - (pCramer i : ℝ)) ^ (S.G ks + 1) := by
          rw [hc]
          exact mul_le_mul (hp_ge i hin) (hq_ge i hmem.2.1) hinv0 (pCramer i).2.1
        linarith
    have hpow_exp : (1 - c) ^ A.card ≤ Real.exp (-((A.card : ℝ) * c)) := by
      calc (1 - c) ^ A.card
          ≤ (Real.exp (-c)) ^ A.card :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) _
        _ = Real.exp ((A.card : ℝ) * -c) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((A.card : ℝ) * c)) := by ring_nf
    have hsqrt_exp : Real.sqrt (∏ i ∈ range n,
        (if S.T ks ≤ i ∧ i < S.T (ks + 1)
          then 1 - (pCramer i : ℝ) * (1 - (pCramer i : ℝ)) ^ (S.G ks + 1) else 1)) ≤
        Real.exp (-((n : ℝ) / (4 * (2 + Real.log ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1)))) := by
      have h1 : Real.sqrt (∏ i ∈ range n,
          (if S.T ks ≤ i ∧ i < S.T (ks + 1)
            then 1 - (pCramer i : ℝ) * (1 - (pCramer i : ℝ)) ^ (S.G ks + 1) else 1)) ≤
          Real.sqrt (Real.exp (-((A.card : ℝ) * c))) :=
        Real.sqrt_le_sqrt (le_trans hprod_le hpow_exp)
      rw [← Real.exp_half] at h1
      refine le_trans h1 (Real.exp_le_exp.2 ?_)
      have hc' : (n : ℝ) ≤ 4 * (A.card : ℝ) := by exact_mod_cast hcard
      have hLs : 0 < (2 + Real.log ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1) := mul_pos hLpos hs_pos
      have hhalf : (A.card : ℝ) * c / 2 =
          (A.card : ℝ) / ((2 + Real.log ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1)) := by
        rw [hc, div_mul_div_comm, mul_one]
        generalize (2 + Real.log ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1) = W
        ring
      have hkey : (n : ℝ) / (4 * (2 + Real.log ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1)) ≤
          (A.card : ℝ) * c / 2 := by
        rw [hhalf, div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hLpos) hs_pos) hLs]
        calc (n : ℝ) * ((2 + Real.log ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1))
            ≤ (4 * (A.card : ℝ)) * ((2 + Real.log ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hc' hLs.le
          _ = (A.card : ℝ) * (4 * (2 + Real.log ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1)) := by ring
      linarith
    have hcomb_nn : 0 ≤ (2 : ℝ) ^ D_of n * (Real.exp 1 * (n : ℝ) / D_of n + Real.exp 1) ^ (2 * D_of n) := by
      positivity
    exact le_trans (le_trans hprop (mul_le_mul_of_nonneg_left hsqrt_exp hcomb_nn)) (hN₀ n hn_N0)
  have htsum : (∑' n, S.μGlobal (Bad n)) ≠ ⊤ :=
    tsum_ne_top_inv_sq Bad (max N₀ (2 * S.T 1)) hbad_bound
  have hbc : ∀ᵐ ω ∂S.μGlobal, ∀ᶠ n in atTop, ω ∉ Bad n := by
    have h0 : S.μGlobal (limsup Bad atTop) = 0 := measure_limsup_atTop_eq_zero htsum
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro ω hω
    simp only [Set.mem_setOf_eq, not_eventually, Classical.not_not] at hω
    exact mem_limsup_iff_frequently_mem.2 hω
  filter_upwards [hcauda, hbc] with ω hc hb
  filter_upwards [hc, hb] with n hcn hbn
  simp only [Bad, Set.mem_setOf_eq, not_and, not_le] at hbn
  have := hbn hcn
  omega

/-- **TEOREMA NOVO (Cramér–Granville com nível de crivo crescente `M k → ∞`, para TODO resto
inicial determinístico `r₀ : ZMod (phi (S.M 0))`):**
quase certamente sob `(S.μFibras).prod μCramer`, a diagonal esquerda de Gilbreath de `S.XE` cai
em `{0, 1}` após finitas linhas. -/
theorem gilbreath_roda_crescente (r₀ : ZMod (phi (S.M 0))) :
    ∀ᵐ FK ∂(S.μFibras.prod μCramer),
      ∀ᶠ n in atTop, E (fun t => S.XE t (r₀, FK)) (n - 1) 0 ≤ 1 := by
  have h := S.gilbreath_roda_crescente_unif
  unfold μGlobal at h
  have h' := Measure.ae_ae_of_ae_prod h
  rw [ae_iff] at h'
  by_contra hcon
  have hpos : (μ₀R (S.M 0)) {r₀} ≠ 0 := by
    unfold μ₀R
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), PMF.uniformOfFintype_apply]
    simp
  exact hpos (measure_mono_null (fun r hr => by
    simp only [Set.mem_singleton_iff] at hr; subst hr; exact hcon) h')

end SistemaEpocas

/-! ## 6. Instanciação explícita: roda primorial crescente `M k = P(k + 3)` (todo primo entra na roda!) -/

/-- A hipótese original `4 * M k ≤ 2 + log (T k + 1)` dá um `SistemaEpocas`: janela gêmea
`G k = φ(M k) - 1` (`janela_phi`) e cota de lacuna `J k = M k` (`lacuna_M`); de fato
`4 φ ≤ 4 M ≤ 2 + ℓ ≤ ℓ²` pois `ℓ = log (T k + 1) ≥ 2`. -/
noncomputable def SistemaEpocas.ofLog (M : ℕ → ℕ) (hpos : ∀ k, 0 < M k) (h2 : ∀ k, 2 ∣ M k)
    (hdiv : ∀ k, M k ∣ M (k + 1)) (T : ℕ → ℕ) (hT0 : T 0 = 0) (hT1 : 2 ≤ T 1)
    (hTdouble : ∀ k, 2 * T k ≤ T (k + 1))
    (hM_le_log : ∀ k, 1 ≤ k → 4 * (M k : ℝ) ≤ 2 + Real.log ((T k : ℝ) + 1)) : SistemaEpocas where
  M := M
  hpos := hpos
  h2 := h2
  hdiv := hdiv
  T := T
  hT0 := hT0
  hT1 := hT1
  hTdouble := hTdouble
  G k := phi (M k) - 1
  hG k := by
    haveI : NeZero (M k) := ⟨(hpos k).ne'⟩
    exact janela_phi (M k) (h2 k)
  J k := M k
  hJ k := lacuna_M (M k) (hpos k)
  hG_le_log k hk := by
    have h := hM_le_log k hk
    have hφ : 1 ≤ phi (M k) := phi_pos (M k) (hpos k)
    have hφM : (phi (M k) : ℝ) ≤ M k := by exact_mod_cast Nat.count_le (p := Un (M k))
    have hM1 : (1 : ℝ) ≤ M k := by exact_mod_cast hpos k
    have hcast : ((phi (M k) - 1 : ℕ) : ℝ) + 1 = (phi (M k) : ℝ) := by
      rw [Nat.cast_sub hφ]; push_cast; ring
    rw [hcast]
    generalize Real.log ((T k : ℝ) + 1) = ℓ at h ⊢
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ ℓ - 2 by linarith) (show (0 : ℝ) ≤ ℓ + 1 by linarith)]
  hJ_le_log k hk := by
    have h := hM_le_log k hk
    have hM0 : (0 : ℝ) ≤ M k := Nat.cast_nonneg _
    linarith

/-- Tempos de troca das épocas para `M k = P(k + 3)`: `T 0 = 0`, `T (k + 1) = max (2 * T k) (⌈exp (4 * P(k + 4))⌉ + 2)`. -/
noncomputable def TPrimorial : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (2 * TPrimorial k) (Nat.ceil (Real.exp (4 * (primorial (k + 4) : ℝ))) + 2)

/-- Sistema de épocas explícito com módulos primoriais `M k = P(k + 3)`. -/
noncomputable def sistemaPrimorial : SistemaEpocas :=
  SistemaEpocas.ofLog (fun k => primorial (k + 3)) (fun k => primorial_pos (k + 3))
    (fun k => (Nat.prime_two.dvd_primorial_iff).2 (by omega))
    (fun k => primorial_dvd_primorial (by omega))
    TPrimorial rfl
    (by simp only [TPrimorial]; exact le_trans (by omega) (le_max_right _ _))
    (fun k => le_max_left _ _)
    (fun k hk => by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hT_ge : Real.exp (4 * (primorial (m + 4) : ℝ)) ≤ (TPrimorial (m + 1) : ℝ) + 1 := by
        have h1 : Nat.ceil (Real.exp (4 * (primorial (m + 4) : ℝ))) ≤ TPrimorial (m + 1) := by
          simp only [TPrimorial]; exact le_trans (Nat.le_add_right _ 2) (le_max_right _ _)
        have h2 := Nat.le_ceil (Real.exp (4 * (primorial (m + 4) : ℝ)))
        have h3 : (Nat.ceil (Real.exp (4 * (primorial (m + 4) : ℝ))) : ℝ) ≤ TPrimorial (m + 1) := by
          exact_mod_cast h1
        linarith
      have hlog : 4 * (primorial (m + 4) : ℝ) ≤ Real.log ((TPrimorial (m + 1) : ℝ) + 1) :=
        (Real.le_log_iff_exp_le (by positivity)).2 hT_ge
      show 4 * ((primorial (m + 1 + 3) : ℕ) : ℝ) ≤ 2 + Real.log ((TPrimorial (m + 1) : ℝ) + 1)
      have heq : m + 1 + 3 = m + 4 := by omega
      rw [heq]; linarith)

/-- **Todo primo eventualmente divide o módulo da roda** em `sistemaPrimorial`. -/
theorem sistemaPrimorial_todo_primo_entra (p : ℕ) (hp : Nat.Prime p) :
    ∃ k₀, ∀ k ≥ k₀, p ∣ sistemaPrimorial.M k := by
  refine ⟨p, fun k hk => ?_⟩
  show p ∣ primorial (k + 3)
  exact (hp.dvd_primorial_iff).2 (by omega)

/-- **Corolário explícito (Cramér–Granville primorial crescente, todo resto inicial `r₀`):**
na roda primorial crescente `M k = P(k + 3)` (onde todo primo eventualmente entra na roda),
quase certamente a diagonal esquerda de Gilbreath cai em `{0, 1}` após finitas linhas. -/
theorem gilbreath_roda_primorial_crescente (r₀ : ZMod (phi (sistemaPrimorial.M 0))) :
    ∀ᵐ FK ∂(sistemaPrimorial.μFibras.prod μCramer),
      ∀ᶠ n in atTop, E (fun t => sistemaPrimorial.XE t (r₀, FK)) (n - 1) 0 ≤ 1 :=
  sistemaPrimorial.gilbreath_roda_crescente r₀

/-! ## 7. Roda primorial com épocas ditadas por `G2` e `Jac` (fuga local) -/

/-- Tempos de troca para `M k = P(k + 3)` com a condição local: `T 0 = 0`,
`T (k + 1) = max (2 * T k) (⌈exp (max (2 * √(G2 (P(k + 4)) + 1)) (Jac (P(k + 4)) / 2))⌉ + 2)`. -/
noncomputable def TPrimorialLocal : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (2 * TPrimorialLocal k)
      (Nat.ceil (Real.exp (max (2 * Real.sqrt ((G2 (primorial (k + 4)) : ℝ) + 1))
        ((Jac (primorial (k + 4)) : ℝ) / 2))) + 2)

lemma TPrimorialLocal_log (m : ℕ) :
    max (2 * Real.sqrt ((G2 (primorial (m + 4)) : ℝ) + 1)) ((Jac (primorial (m + 4)) : ℝ) / 2) ≤
      Real.log ((TPrimorialLocal (m + 1) : ℝ) + 1) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 : Nat.ceil (Real.exp (max (2 * Real.sqrt ((G2 (primorial (m + 4)) : ℝ) + 1))
      ((Jac (primorial (m + 4)) : ℝ) / 2))) ≤ TPrimorialLocal (m + 1) := by
    simp only [TPrimorialLocal]; exact le_trans (Nat.le_add_right _ 2) (le_max_right _ _)
  have h2 := Nat.le_ceil (Real.exp (max (2 * Real.sqrt ((G2 (primorial (m + 4)) : ℝ) + 1))
    ((Jac (primorial (m + 4)) : ℝ) / 2)))
  have h3 : (Nat.ceil (Real.exp (max (2 * Real.sqrt ((G2 (primorial (m + 4)) : ℝ) + 1))
      ((Jac (primorial (m + 4)) : ℝ) / 2))) : ℝ) ≤ TPrimorialLocal (m + 1) := by
    exact_mod_cast h1
  linarith

/-- Sistema de épocas primorial `M k = P(k + 3)` cujas épocas só dependem da janela gêmea mínima
`G2 (M k)` e da lacuna máxima `Jac (M k)` da roda (em vez do módulo `M k`). -/
noncomputable def sistemaPrimorialLocal : SistemaEpocas where
  M k := primorial (k + 3)
  hpos k := primorial_pos (k + 3)
  h2 k := (Nat.prime_two.dvd_primorial_iff).2 (by omega)
  hdiv k := primorial_dvd_primorial (by omega)
  T := TPrimorialLocal
  hT0 := rfl
  hT1 := by simp only [TPrimorialLocal]; exact le_trans (by omega) (le_max_right _ _)
  hTdouble k := le_max_left _ _
  G k := G2 (primorial (k + 3))
  hG k := janela_G2 (primorial (k + 3)) ((Nat.prime_two.dvd_primorial_iff).2 (by omega))
  J k := Jac (primorial (k + 3))
  hJ k := lacuna_Jac (primorial (k + 3)) (primorial_pos (k + 3))
  hG_le_log k hk := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hlog := TPrimorialLocal_log m
    have hmax := le_max_left (2 * Real.sqrt ((G2 (primorial (m + 4)) : ℝ) + 1))
      ((Jac (primorial (m + 4)) : ℝ) / 2)
    show 4 * ((G2 (primorial (m + 1 + 3)) : ℝ) + 1) ≤ Real.log ((TPrimorialLocal (m + 1) : ℝ) + 1) ^ 2
    have heq : m + 1 + 3 = m + 4 := by omega
    rw [heq]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (G2 (primorial (m + 4)) : ℝ) + 1 by positivity)
    have hs0 := Real.sqrt_nonneg ((G2 (primorial (m + 4)) : ℝ) + 1)
    have h2 := le_trans hmax hlog
    nlinarith [mul_self_le_mul_self (by positivity) h2]
  hJ_le_log k hk := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hlog := TPrimorialLocal_log m
    have hmax := le_max_right (2 * Real.sqrt ((G2 (primorial (m + 4)) : ℝ) + 1))
      ((Jac (primorial (m + 4)) : ℝ) / 2)
    show (Jac (primorial (m + 1 + 3)) : ℝ) ≤ 2 * (2 + Real.log ((TPrimorialLocal (m + 1) : ℝ) + 1))
    have heq : m + 1 + 3 = m + 4 := by omega
    rw [heq]; linarith

/-- **Todo primo eventualmente divide o módulo da roda** em `sistemaPrimorialLocal`. -/
theorem sistemaPrimorialLocal_todo_primo_entra (p : ℕ) (hp : Nat.Prime p) :
    ∃ k₀, ∀ k ≥ k₀, p ∣ sistemaPrimorialLocal.M k := by
  refine ⟨p, fun k hk => ?_⟩
  show p ∣ primorial (k + 3)
  exact (hp.dvd_primorial_iff).2 (by omega)

/-- **Roda primorial crescente com épocas locais:** com `M k = P(k + 3)` e tempos de troca
`TPrimorialLocal` (de ordem `exp (max (2 √(G2 + 1)) (Jac / 2))` em vez de `exp (4 P)`), quase certamente
a diagonal esquerda de Gilbreath cai em `{0, 1}` após finitas linhas, para todo resto inicial. -/
theorem gilbreath_roda_primorial_local (r₀ : ZMod (phi (sistemaPrimorialLocal.M 0))) :
    ∀ᵐ FK ∂(sistemaPrimorialLocal.μFibras.prod μCramer),
      ∀ᶠ n in atTop, E (fun t => sistemaPrimorialLocal.XE t (r₀, FK)) (n - 1) 0 ≤ 1 :=
  sistemaPrimorialLocal.gilbreath_roda_crescente r₀

end GilbreathCHT

#print axioms GilbreathCHT.sistemaPrimorialLocal_todo_primo_entra
#print axioms GilbreathCHT.gilbreath_roda_primorial_local
#print axioms GilbreathCHT.liftFibra_compat
#print axioms GilbreathCHT.SistemaEpocas.medida_epoca_uniforme
#print axioms GilbreathCHT.SistemaEpocas.fugaCondicional_epoca
#print axioms GilbreathCHT.SistemaEpocas.gilbreath_roda_crescente_unif
#print axioms GilbreathCHT.SistemaEpocas.gilbreath_roda_crescente
#print axioms GilbreathCHT.sistemaPrimorial_todo_primo_entra
#print axioms GilbreathCHT.gilbreath_roda_primorial_crescente


