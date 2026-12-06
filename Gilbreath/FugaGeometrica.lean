/-
FugaGeometrica.lean — ferramentas de probabilidade para os modelos aleatórios de Chase–Hunter–Tao
(arXiv:2607.08712): a distribuição geométrica, a fuga de conjuntos 2-separados e o produto de medidas.

O que este arquivo prova:
* `geom_real_eq_tsum`   : `P(K ∈ A) = ∑' k, 1_A(k)·(1 - p)^k·p` para `K ~ Geom(p)`.
* `geom_cauda`          : `P(K ≥ m) = (1 - p)^m`.
* `fuga_geom_indep`     : `P(K ∈ A) ≤ 1 / (2 - p)` para todo `A` 2-separado.
* `fuga_periodica`      : se `f(k + 1) = f(k) + 1` para `k` num conjunto `S` de período `φ`, sem dois
                          elementos consecutivos e com pelo menos `t` elementos por período, então
                          `P(f(K) ∈ A) ≤ 1 - (t/φ)·(1 - p)^φ` para todo `A` 2-separado.
* `fuga_restrita`       : cota condicional numa coordenada do produto `μ₀ ⊗ (⨂ⱼ νⱼ)` para eventos que
                          dependem de finitas coordenadas (redução ao produto finito `Fin n`).
* `fuga_indep`          : o mesmo para o produto infinito puro `⨂ⱼ νⱼ`.
* `cauda_geom_ae`       : se `p_n ≥ c / (2 + log(n + 1))`, quase certamente `K_n ≤ δ n` eventualmente.

Compilação: ver `compila.txt`.
-/
import Gilbreath.ContagemTorres
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

namespace GilbreathCHT

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-! ## 1. A geométrica como série -/

lemma unit_pos {p : unitInterval} (hp : p ≠ 0) : (0 : ℝ) < p :=
  lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))

lemma geom_summable (p : unitInterval) (hp : p ≠ 0) :
    Summable (fun k : ℕ => (1 - (p : ℝ)) ^ k * p) :=
  (hasSum_one_geometricMeasure hp).summable

lemma geom_tsum (p : unitInterval) (hp : p ≠ 0) :
    ∑' k : ℕ, (1 - (p : ℝ)) ^ k * p = 1 :=
  (hasSum_one_geometricMeasure hp).tsum_eq

lemma geom_real_eq_tsum (p : unitInterval) (hp : p ≠ 0) (A : Set ℕ) :
    (geometricMeasure p).real A = ∑' k, A.indicator (fun k => (1 - (p : ℝ)) ^ k * p) k := by
  have h := Measure.tsum_indicator_apply_singleton (geometricMeasure p) A MeasurableSet.of_discrete
  rw [measureReal_def, ← h, ENNReal.tsum_toReal_eq]
  · congr 1
    funext k
    by_cases hk : k ∈ A
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, geometricMeasure_singleton hp,
        ENNReal.toReal_ofReal (geometricMeasure_nonneg p k)]
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, ENNReal.toReal_zero]
  · intro k
    by_cases hk : k ∈ A
    · rw [Set.indicator_of_mem hk]; exact measure_ne_top _ _
    · rw [Set.indicator_of_notMem hk]; exact ENNReal.zero_ne_top

lemma geom_compl (p : unitInterval) (hp : p ≠ 0) (A : Set ℕ) :
    (geometricMeasure p).real A = 1 - ∑' k, Aᶜ.indicator (fun k => (1 - (p : ℝ)) ^ k * p) k := by
  rw [geom_real_eq_tsum p hp A]
  have hs := geom_summable p hp
  have h := (hs.indicator A).tsum_add (hs.indicator Aᶜ)
  simp only [Set.indicator_self_add_compl_apply] at h
  rw [geom_tsum p hp] at h
  linarith

/-- Cauda exata: `P(K ≥ m) = (1 - p)^m`. -/
lemma geom_cauda (p : unitInterval) (hp : p ≠ 0) (m : ℕ) :
    (geometricMeasure p).real {k | m ≤ k} = (1 - (p : ℝ)) ^ m := by
  rw [geom_real_eq_tsum p hp]
  have hs := geom_summable p hp
  rw [← (hs.indicator {k | m ≤ k}).sum_add_tsum_nat_add m]
  have h0 : ∑ k ∈ range m, {k : ℕ | m ≤ k}.indicator (fun k => (1 - (p : ℝ)) ^ k * p) k = 0 := by
    refine Finset.sum_eq_zero (fun k hk => Set.indicator_of_notMem ?_ _)
    simp only [Finset.mem_range] at hk
    simp only [Set.mem_setOf_eq]
    omega
  rw [h0, zero_add]
  have h1 : (fun j => {k : ℕ | m ≤ k}.indicator (fun k => (1 - (p : ℝ)) ^ k * p) (j + m)) =
      fun j => (1 - (p : ℝ)) ^ m * ((1 - (p : ℝ)) ^ j * p) := by
    funext j
    rw [Set.indicator_of_mem (by simp), pow_add]
    ring
  rw [h1, tsum_mul_left, geom_tsum p hp, mul_one]

/-! ## 2. Fuga de conjuntos 2-separados -/

/-- **Fuga para a geométrica pura**: `P(K ∈ A) ≤ 1 / (2 - p)` para todo `A` 2-separado. -/
theorem fuga_geom_indep (p : unitInterval) (hp : p ≠ 0) (A : Set ℕ) (hA : DoisSeparado A) :
    (geometricMeasure p).real A ≤ 1 / (2 - (p : ℝ)) := by
  set w : ℕ → ℝ := fun k => (1 - (p : ℝ)) ^ k * p with hw
  have hp0 := unit_pos hp
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hs : Summable w := geom_summable p hp
  have hw_nn : ∀ k, 0 ≤ w k := fun k => geometricMeasure_nonneg p k
  have hcompl := geom_compl p hp A
  rw [geom_real_eq_tsum p hp A] at hcompl ⊢
  have hshift : (1 - (p : ℝ)) * ∑' k, A.indicator w k ≤ ∑' k, Aᶜ.indicator w k := by
    rw [← tsum_mul_left]
    calc ∑' k, (1 - (p : ℝ)) * A.indicator w k ≤ ∑' k, Aᶜ.indicator w (k + 1) := by
          refine Summable.tsum_le_tsum (fun k => ?_) ((hs.indicator A).mul_left _)
            ((summable_nat_add_iff 1).2 (hs.indicator Aᶜ))
          by_cases hk : k ∈ A
          · have hk1 : k + 1 ∈ Aᶜ := fun h => hA k ⟨hk, h⟩
            rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk1]
            apply le_of_eq
            simp only [hw]
            ring
          · rw [Set.indicator_of_notMem hk, mul_zero]
            exact Set.indicator_nonneg (fun j _ => hw_nn j) _
      _ ≤ ∑' k, Aᶜ.indicator w k := by
          have h := (hs.indicator Aᶜ).sum_add_tsum_nat_add 1
          have h0 : 0 ≤ ∑ k ∈ range 1, Aᶜ.indicator w k :=
            Finset.sum_nonneg (fun k _ => Set.indicator_nonneg (fun j _ => hw_nn j) _)
          linarith
  have h2 : (0 : ℝ) < 2 - p := by linarith
  rw [le_div_iff₀ h2]
  nlinarith [hcompl, hshift]

/-- **Fuga periódica** (forma abstrata da roda): se `f` sobe exatamente uma unidade em cada ponto
de um conjunto `S` de período `φ`, sem dois pontos consecutivos e com pelo menos `t` pontos por
período, então `P(f(K) ∈ A) ≤ 1 - (t/φ)·(1 - p)^φ` para todo `A` 2-separado. -/
theorem fuga_periodica (p : unitInterval) (hp : p ≠ 0) (f : ℕ → ℕ) (A : Set ℕ) (hA : DoisSeparado A)
    (S : Set ℕ) [DecidablePred (· ∈ S)] (φ t : ℕ) (hφ : 0 < φ)
    (hS : ∀ k ∈ S, f (k + 1) = f k + 1) (hSsep : ∀ k ∈ S, k + 1 ∉ S)
    (hSper : ∀ k, k ∈ S ↔ k + φ ∈ S) (ht : t ≤ Nat.count (· ∈ S) φ) :
    (geometricMeasure p).real {k | f k ∈ A} ≤ 1 - (t / φ) * (1 - (p : ℝ)) ^ φ := by
  classical
  set w : ℕ → ℝ := fun k => (1 - (p : ℝ)) ^ k * p with hw
  have hp0 := unit_pos hp
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hq0 : 0 ≤ 1 - (p : ℝ) := by linarith
  have hq1 : 1 - (p : ℝ) ≤ 1 := by linarith
  have hs : Summable w := geom_summable p hp
  have hw_nn : ∀ k, 0 ≤ w k := fun k => geometricMeasure_nonneg p k
  have hw_anti : ∀ a b, a ≤ b → w b ≤ w a := fun a b hab =>
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hab) hp0.le
  set A' : Set ℕ := {k | f k ∈ A} with hA'
  rw [geom_compl p hp A']
  -- injeção dos pontos "perdidos": em cada `k ∈ S`, um de `k`, `k + 1` cai fora de `A'`
  let miss : S → ℕ := fun k => if f k.1 ∈ A then k.1 + 1 else k.1
  have hmiss_out : ∀ k : S, miss k ∈ A'ᶜ := by
    intro k
    simp only [miss]
    split_ifs with h
    · show f (k.1 + 1) ∉ A
      rw [hS k.1 k.2]
      exact fun h' => hA (f k.1) ⟨h, h'⟩
    · exact h
  have hmiss_inj : Function.Injective miss := by
    intro a b hab
    apply Subtype.ext
    simp only [miss] at hab
    rcases Classical.em (f a.1 ∈ A) with h1 | h1 <;> rcases Classical.em (f b.1 ∈ A) with h2 | h2
    · rw [if_pos h1, if_pos h2] at hab; omega
    · rw [if_pos h1, if_neg h2] at hab
      exact absurd (show a.1 + 1 ∈ S by rw [hab]; exact b.2) (hSsep a.1 a.2)
    · rw [if_neg h1, if_pos h2] at hab
      exact absurd (show b.1 + 1 ∈ S by rw [← hab]; exact a.2) (hSsep b.1 b.2)
    · rw [if_neg h1, if_neg h2] at hab; exact hab
  have hmiss_ge : ∀ k : S, w (k.1 + 1) ≤ A'ᶜ.indicator w (miss k) := by
    intro k
    rw [Set.indicator_of_mem (hmiss_out k)]
    apply hw_anti
    simp only [miss]
    split_ifs <;> omega
  have hs1 : Summable (fun j => w (j + 1)) := (summable_nat_add_iff 1).2 hs
  have hsub : Summable (fun k : S => w (k.1 + 1)) := hs1.subtype S
  have hT : ∑' k : S, w (k.1 + 1) ≤ ∑' k, A'ᶜ.indicator w k :=
    hsub.tsum_le_tsum_of_inj miss hmiss_inj
      (fun c _ => Set.indicator_nonneg (fun j _ => hw_nn j) c) hmiss_ge (hs.indicator _)
  -- cota inferior pela periodicidade
  set F : ℕ → ℝ := S.indicator (fun k => w (k + 1)) with hF
  have hFs : Summable F := hs1.indicator S
  have hTF : ∑' k : S, w (k.1 + 1) = ∑' k, F k := tsum_subtype S (fun k => w (k + 1))
  set q : ℝ := (1 - (p : ℝ)) ^ φ with hq
  have hFper : ∀ j, F (j + φ) = q * F j := by
    intro j
    by_cases hj : j ∈ S
    · rw [hF, Set.indicator_of_mem ((hSper j).1 hj), Set.indicator_of_mem hj]
      simp only [hw, hq]
      rw [show j + φ + 1 = (j + 1) + φ by ring, pow_add]
      ring
    · rw [hF, Set.indicator_of_notMem (fun h => hj ((hSper j).2 h)), Set.indicator_of_notMem hj,
        mul_zero]
  have hsplit := hFs.sum_add_tsum_nat_add φ
  have hshift : ∑' j, F (j + φ) = q * ∑' j, F j := by
    rw [← tsum_mul_left]; exact tsum_congr hFper
  rw [hshift] at hsplit
  set T := ∑' k, F k with hTdef
  set T0 := ∑ k ∈ range φ, F k with hT0def
  have hT_nn : 0 ≤ T := tsum_nonneg (fun k => Set.indicator_nonneg (fun j _ => hw_nn (j + 1)) k)
  have hT0 : (t : ℝ) * (q * p) ≤ T0 := by
    have h1 : ∀ k ∈ range φ, S.indicator (fun _ => q * (p : ℝ)) k ≤ F k := by
      intro k hk
      simp only [Finset.mem_range] at hk
      by_cases hkS : k ∈ S
      · rw [Set.indicator_of_mem hkS, hF, Set.indicator_of_mem hkS]
        simp only [hw, hq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 (by omega)) hp0.le
      · rw [Set.indicator_of_notMem hkS, hF, Set.indicator_of_notMem hkS]
    have h2 := Finset.sum_le_sum h1
    have h3 : ∑ k ∈ range φ, S.indicator (fun _ => q * (p : ℝ)) k =
        (Nat.count (· ∈ S) φ : ℝ) * (q * p) := by
      rw [Nat.count_eq_card_filter_range, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hk : k ∈ S
      · rw [Set.indicator_of_mem hk, if_pos hk]; simp
      · rw [Set.indicator_of_notMem hk, if_neg hk]; simp
    have h4 : (t : ℝ) ≤ Nat.count (· ∈ S) φ := by exact_mod_cast ht
    have hqp : 0 ≤ q * (p : ℝ) := mul_nonneg (pow_nonneg hq0 _) hp0.le
    nlinarith
  have hφpos : (0 : ℝ) < φ := by exact_mod_cast hφ
  have hbern : 1 - q ≤ φ * (p : ℝ) := by
    have h := one_add_mul_le_pow (a := -(p : ℝ)) (by linarith) φ
    rw [← sub_eq_add_neg] at h
    simp only [hq]
    linarith
  have hkey : (t : ℝ) * q * p ≤ T * (φ * p) := by
    have hTq : T * (1 - q) = T0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hbern hT_nn]
  have hfinal : (t / φ : ℝ) * q ≤ T := by
    have hrw : (t / φ : ℝ) * q = (t * q * p) / (φ * p) := by field_simp
    rw [hrw, div_le_iff₀ (by positivity)]
    exact hkey
  linarith

/-! ## 3. Produto infinito restrito às primeiras `n` coordenadas -/

lemma measurable_primeiras (n : ℕ) : Measurable (fun K : ℕ → ℕ => fun j : Fin n => K j) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply (j : ℕ))

lemma map_primeiras (ν : ℕ → Measure ℕ) [∀ m, IsProbabilityMeasure (ν m)] (n : ℕ) :
    (Measure.infinitePi ν).map (fun K : ℕ → ℕ => fun j : Fin n => K j) =
      Measure.pi (fun j : Fin n => ν j) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_primeiras n) (MeasurableSet.univ_pi hs)]
  have hpre : (fun K : ℕ → ℕ => fun j : Fin n => K j) ⁻¹' Set.univ.pi s =
      (↑(range n) : Set ℕ).pi (fun m => if h : m < n then s ⟨m, h⟩ else Set.univ) := by
    ext K
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, coe_range, Set.mem_Iio]
    constructor
    · intro hK m hm
      rw [dif_pos hm]
      exact hK ⟨m, hm⟩
    · intro hK j
      have h := hK j.1 j.2
      rwa [dif_pos j.2] at h
  have hmeas : ∀ m ∈ range n, MeasurableSet (if h : m < n then s ⟨m, h⟩ else Set.univ) := by
    intro m _
    split_ifs
    · exact hs _
    · exact MeasurableSet.univ
  rw [hpre, Measure.infinitePi_pi _ hmeas,
    ← Fin.prod_univ_eq_prod_range (fun m => ν m (if h : m < n then s ⟨m, h⟩ else Set.univ)) n]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [dif_pos j.2]

/-- Restrição de `α × (ℕ → ℕ)` às primeiras `n` coordenadas. -/
def restr {α : Type*} (n : ℕ) (ω : α × (ℕ → ℕ)) : α × (Fin n → ℕ) := (ω.1, fun j => ω.2 j)

/-- Extensão por zero de `α × (Fin n → ℕ)` para `α × (ℕ → ℕ)`. -/
def estende {α : Type*} (n : ℕ) (ω : α × (Fin n → ℕ)) : α × (ℕ → ℕ) :=
  (ω.1, fun j => if h : j < n then ω.2 ⟨j, h⟩ else 0)

lemma measurable_restr {α : Type*} [MeasurableSpace α] (n : ℕ) : Measurable (restr (α := α) n) :=
  measurable_fst.prodMk ((measurable_primeiras n).comp measurable_snd)

lemma estende_restr_fst {α : Type*} (n : ℕ) (ω : α × (ℕ → ℕ)) : (estende n (restr n ω)).1 = ω.1 :=
  rfl

lemma estende_restr_snd {α : Type*} (n : ℕ) (ω : α × (ℕ → ℕ)) {j : ℕ} (hj : j < n) :
    (estende n (restr n ω)).2 j = ω.2 j := by
  simp [estende, restr, hj]

lemma estende_update {α : Type*} {n i : ℕ} (hi : i < n) (r : α) (k : Fin n → ℕ) (v : ℕ) :
    estende n (r, Function.update k ⟨i, hi⟩ v) = (r, Function.update (estende n (r, k)).2 i v) := by
  simp only [estende, Prod.mk.injEq, true_and]
  funext j
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · by_cases hjn : j < n
    · rw [dif_pos hjn, Function.update_of_ne hj, dif_pos hjn, Function.update_of_ne]
      intro h
      exact hj (congrArg Fin.val h)
    · rw [dif_neg hjn, Function.update_of_ne hj, dif_neg hjn]

lemma map_restr {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (ν : ℕ → Measure ℕ) [∀ m, IsProbabilityMeasure (ν m)] (n : ℕ) :
    (μ₀.prod (Measure.infinitePi ν)).map (restr n) =
      μ₀.prod (Measure.pi (fun j : Fin n => ν j)) := by
  have h := Measure.map_prod_map μ₀ (Measure.infinitePi ν) measurable_id (measurable_primeiras n)
  rw [Measure.map_id, map_primeiras] at h
  rw [h]
  rfl

/-- Um evento que depende só da primeira coordenada e das `n` primeiras coordenadas da segunda é
mensurável. -/
lemma mensuravel_de_depende {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (n : ℕ) (E : Set (α × (ℕ → ℕ)))
    (hE : ∀ ω₁ ω₂ : α × (ℕ → ℕ), ω₁.1 = ω₂.1 → (∀ j < n, ω₁.2 j = ω₂.2 j) → (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    MeasurableSet E := by
  have hEq : E = restr n ⁻¹' (estende n ⁻¹' E) := by
    ext ω
    exact hE ω (estende n (restr n ω)) rfl (fun j hj => (estende_restr_snd n ω hj).symm)
  rw [hEq]
  exact measurable_restr n MeasurableSet.of_discrete

/-- Cota condicional numa coordenada para o produto finito `μ₀ ⊗ (⨂_{j < n} νⱼ)`. -/
lemma prod_pi_discreto_fuga {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (ν : ℕ → Measure ℕ) [∀ m, IsProbabilityMeasure (ν m)]
    {n : ℕ} (i : Fin n) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (B : Set (α × (Fin n → ℕ)))
    (A : α × (Fin n → ℕ) → Set ℕ)
    (hB : ∀ r k v, ((r, Function.update k i v) ∈ B) ↔ ((r, k) ∈ B))
    (hA : ∀ r k v, A (r, Function.update k i v) = A (r, k))
    (hbound : ∀ r k, (ν i.val).real (A (r, k)) ≤ ρ) :
    (μ₀.prod (Measure.pi (fun j : Fin n => ν j.val))).real (B ∩ {p | p.2 i ∈ A p}) ≤
      ρ * (μ₀.prod (Measure.pi (fun j : Fin n => ν j.val))).real B := by
  set μp := Measure.pi (fun j : Fin n => ν j.val)
  set μ := μ₀.prod μp
  have hmeas_int : MeasurableSet (B ∩ {p | p.2 i ∈ A p}) := MeasurableSet.of_discrete
  have hmeas_B : MeasurableSet B := MeasurableSet.of_discrete
  have henn : μ (B ∩ {p | p.2 i ∈ A p}) ≤ ENNReal.ofReal ρ * μ B := by
    rw [Measure.prod_apply hmeas_int, Measure.prod_apply hmeas_B,
      ← lintegral_const_mul _ Measurable.of_discrete]
    refine lintegral_mono (fun r => ?_)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℕ) i
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun j : Fin (m + 1) => ν j.val) i
    set μrest := Measure.pi (fun j : Fin m => ν (i.succAbove j).val)
    let S1 : Set (Fin (m + 1) → ℕ) := Prod.mk r ⁻¹' (B ∩ {p | p.2 i ∈ A p})
    let S2 : Set (Fin (m + 1) → ℕ) := Prod.mk r ⁻¹' B
    have h1 : μp S1 = ((ν i.val).prod μrest) (e.symm ⁻¹' S1) := by
      rw [← hmp.map_eq, Measure.map_apply e.measurable MeasurableSet.of_discrete]
      congr 1
      ext k
      simp [e]
    have h2 : μp S2 = ((ν i.val).prod μrest) (e.symm ⁻¹' S2) := by
      rw [← hmp.map_eq, Measure.map_apply e.measurable MeasurableSet.of_discrete]
      congr 1
      ext k
      simp [e]
    rw [h1, h2, Measure.prod_apply_symm MeasurableSet.of_discrete,
      Measure.prod_apply_symm MeasurableSet.of_discrete,
      ← lintegral_const_mul _ Measurable.of_discrete]
    refine lintegral_mono (fun y => ?_)
    let k0 : Fin (m + 1) → ℕ := e.symm (0, y)
    have heq_upd : ∀ v : ℕ, e.symm (v, y) = Function.update k0 i v := by
      intro v
      funext j
      by_cases hj : j = i
      · subst hj
        simp [e, k0]
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        simp [e, k0, MeasurableEquiv.piFinSuccAbove_symm_apply, hj]
    by_cases hmem : (r, k0) ∈ B
    · have hS2 : (fun v => (v, y)) ⁻¹' (e.symm ⁻¹' S2) = Set.univ := by
        ext v
        simp only [S2, Set.mem_preimage, Set.mem_univ, iff_true]
        rw [heq_upd v, hB r k0 v]
        exact hmem
      have hS1 : (fun v => (v, y)) ⁻¹' (e.symm ⁻¹' S1) = A (r, k0) := by
        ext v
        simp only [S1, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
        rw [heq_upd v, hB r k0 v, hA r k0 v, Function.update_self]
        simp [hmem]
      rw [hS1, hS2, measure_univ, mul_one]
      have hb := hbound r k0
      rw [← ofReal_measureReal (measure_ne_top (ν i.val) (A (r, k0)))]
      exact ENNReal.ofReal_le_ofReal hb
    · have hS1 : (fun v => (v, y)) ⁻¹' (e.symm ⁻¹' S1) = ∅ := by
        ext v
        simp only [S1, Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rw [heq_upd v, hB r k0 v]
        exact fun h => hmem h.1
      rw [hS1, measure_empty]
      exact bot_le
  have htop : ENNReal.ofReal ρ * μ B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ B)
  have hto := ENNReal.toReal_mono htop henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ0] at hto
  exact hto

/-- **Cota condicional numa coordenada do produto `μ₀ ⊗ (⨂ⱼ νⱼ)`** para eventos que dependem só da
primeira coordenada e das `n` primeiras coordenadas da segunda. -/
theorem fuga_restrita {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (ν : ℕ → Measure ℕ) [∀ m, IsProbabilityMeasure (ν m)]
    {n i : ℕ} (hi : i < n) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (B : Set (α × (ℕ → ℕ))) (A : α × (ℕ → ℕ) → Set ℕ)
    (hBn : ∀ ω₁ ω₂ : α × (ℕ → ℕ), ω₁.1 = ω₂.1 → (∀ j < n, ω₁.2 j = ω₂.2 j) → (ω₁ ∈ B ↔ ω₂ ∈ B))
    (hAn : ∀ ω₁ ω₂ : α × (ℕ → ℕ), ω₁.1 = ω₂.1 → (∀ j < n, ω₁.2 j = ω₂.2 j) → A ω₁ = A ω₂)
    (hBi : ∀ r K v, (r, Function.update K i v) ∈ B ↔ (r, K) ∈ B)
    (hAi : ∀ r K v, A (r, Function.update K i v) = A (r, K))
    (hbound : ∀ ω, (ν i).real (A ω) ≤ ρ) :
    (μ₀.prod (Measure.infinitePi ν)).real (B ∩ {ω | ω.2 i ∈ A ω}) ≤
      ρ * (μ₀.prod (Measure.infinitePi ν)).real B := by
  set B' : Set (α × (Fin n → ℕ)) := estende n ⁻¹' B with hB'
  set A' : α × (Fin n → ℕ) → Set ℕ := fun ω' => A (estende n ω') with hA'
  have hB_eq : B = restr n ⁻¹' B' := by
    ext ω
    exact hBn ω (estende n (restr n ω)) rfl (fun j hj => (estende_restr_snd n ω hj).symm)
  have hE_eq : B ∩ {ω | ω.2 i ∈ A ω} = restr n ⁻¹' (B' ∩ {ω' | ω'.2 ⟨i, hi⟩ ∈ A' ω'}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, hB', hA']
    rw [hBn ω (estende n (restr n ω)) rfl (fun j hj => (estende_restr_snd n ω hj).symm),
      hAn (estende n (restr n ω)) ω rfl (fun j hj => estende_restr_snd n ω hj)]
    rfl
  have hreal : ∀ S : Set (α × (Fin n → ℕ)), (μ₀.prod (Measure.infinitePi ν)).real (restr n ⁻¹' S) =
      (μ₀.prod (Measure.pi (fun j : Fin n => ν j))).real S := by
    intro S
    rw [measureReal_def, measureReal_def, ← map_restr μ₀ ν n,
      Measure.map_apply (measurable_restr n) MeasurableSet.of_discrete]
  rw [hE_eq, hreal]
  conv_rhs => rw [hB_eq, hreal]
  refine prod_pi_discreto_fuga μ₀ ν ⟨i, hi⟩ ρ hρ0 B' A' ?_ ?_ ?_
  · intro r k v
    show estende n (r, Function.update k ⟨i, hi⟩ v) ∈ B ↔ estende n (r, k) ∈ B
    rw [estende_update hi]
    exact hBi _ _ _
  · intro r k v
    show A (estende n (r, Function.update k ⟨i, hi⟩ v)) = A (estende n (r, k))
    rw [estende_update hi]
    exact hAi _ _ _
  · intro r k
    exact hbound _

/-- **Cota condicional numa coordenada do produto infinito puro `⨂ⱼ νⱼ`.** -/
theorem fuga_indep (ν : ℕ → Measure ℕ) [∀ m, IsProbabilityMeasure (ν m)] {n i : ℕ} (hi : i < n)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (B : Set (ℕ → ℕ)) (A : (ℕ → ℕ) → Set ℕ)
    (hBn : ∀ K₁ K₂ : ℕ → ℕ, (∀ j < n, K₁ j = K₂ j) → (K₁ ∈ B ↔ K₂ ∈ B))
    (hAn : ∀ K₁ K₂ : ℕ → ℕ, (∀ j < n, K₁ j = K₂ j) → A K₁ = A K₂)
    (hBi : ∀ K v, Function.update K i v ∈ B ↔ K ∈ B)
    (hAi : ∀ K v, A (Function.update K i v) = A K)
    (hbound : ∀ K, (ν i).real (A K) ≤ ρ) :
    (Measure.infinitePi ν).real (B ∩ {K | K i ∈ A K}) ≤ ρ * (Measure.infinitePi ν).real B := by
  have h := fuga_restrita (Measure.dirac ()) ν hi ρ hρ0 (Prod.snd ⁻¹' B) (fun ω => A ω.2)
    (fun ω₁ ω₂ _ h => hBn _ _ h) (fun ω₁ ω₂ _ h => hAn _ _ h) (fun _ K v => hBi K v)
    (fun _ K v => hAi K v) (fun ω => hbound _)
  have hsnd : ∀ S : Set (ℕ → ℕ),
      ((Measure.dirac ()).prod (Measure.infinitePi ν)).real (Prod.snd ⁻¹' S) =
        (Measure.infinitePi ν).real S := by
    intro S
    rw [measureReal_def, measureReal_def, ← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul]
  have hE : (Prod.snd ⁻¹' B ∩ {ω : Unit × (ℕ → ℕ) | ω.2 i ∈ A ω.2}) =
      Prod.snd ⁻¹' (B ∩ {K | K i ∈ A K}) := rfl
  rw [hE, hsnd, hsnd] at h
  exact h

/-! ## 4. Cauda quase certa -/

lemma log_le_quarta (t : ℝ) (ht : 1 ≤ t) : Real.log t ≤ 4 * Real.sqrt (Real.sqrt t) := by
  have h1 : 0 < Real.sqrt (Real.sqrt t) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have h2 := Real.log_le_sub_one_of_pos h1
  rw [Real.log_sqrt (Real.sqrt_nonneg t), Real.log_sqrt (by linarith)] at h2
  linarith

/-- Para `a > 0`, eventualmente `exp(-(a n / (2 + log(n + 1)))) ≤ 1 / (n + 1)^2`. -/
lemma cota_exp (a : ℝ) (ha : 0 < a) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    Real.exp (-(a * n / (2 + Real.log (n + 1)))) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((96 / a) ^ 2 + 4)
  refine ⟨N, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n + 1 := by linarith
  have hnN : (96 / a) ^ 2 + 4 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hsq96 : 0 ≤ (96 / a) ^ 2 := sq_nonneg _
  set u := Real.sqrt (Real.sqrt ((n : ℝ) + 1)) with hu
  have hu1 : 1 ≤ u := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hn1)
  have hu2 : u * u = Real.sqrt ((n : ℝ) + 1) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hlog : Real.log ((n : ℝ) + 1) ≤ 4 * u := log_le_quarta _ hn1
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg hn1
  have hsq : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt n := by
    have h4 : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt n := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_le_sqrt (by linarith)
  have h96 : 96 / a < Real.sqrt n := by
    rw [Real.lt_sqrt (by positivity)]
    linarith
  have hsn : 96 < a * Real.sqrt n := by
    have := (div_lt_iff₀ ha).1 h96
    linarith
  have han : 96 * Real.sqrt n ≤ a * n := by
    have hss := Real.mul_self_sqrt hn0
    have hsq0 := Real.sqrt_nonneg (n : ℝ)
    nlinarith
  have h6 : 2 + Real.log ((n : ℝ) + 1) ≤ 6 * u := by linarith
  have hmain : 2 * Real.log ((n : ℝ) + 1) * (2 + Real.log ((n : ℝ) + 1)) ≤ a * n := by
    calc 2 * Real.log ((n : ℝ) + 1) * (2 + Real.log ((n : ℝ) + 1)) ≤ 2 * (4 * u) * (6 * u) := by
          apply mul_le_mul (by linarith) h6 (by linarith) (by linarith)
      _ = 48 * (u * u) := by ring
      _ = 48 * Real.sqrt ((n : ℝ) + 1) := by rw [hu2]
      _ ≤ 96 * Real.sqrt n := by linarith
      _ ≤ a * n := han
  have hpos : 0 < 2 + Real.log ((n : ℝ) + 1) := by linarith
  have hle : 2 * Real.log ((n : ℝ) + 1) ≤ a * n / (2 + Real.log ((n : ℝ) + 1)) := by
    rw [le_div_iff₀ hpos]
    linarith
  calc Real.exp (-(a * n / (2 + Real.log (n + 1)))) ≤ Real.exp (-(2 * Real.log ((n : ℝ) + 1))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 1 / ((n : ℝ) + 1) ^ 2 := by
        rw [show -(2 * Real.log ((n : ℝ) + 1)) = -Real.log (((n : ℝ) + 1) ^ 2) by
              rw [Real.log_pow]; push_cast; ring,
          Real.exp_neg, Real.exp_log (by positivity), one_div]

lemma tsum_ne_top_inv_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (B : ℕ → Set Ω) (N : ℕ) (hB : ∀ n ≥ N, μ.real (B n) ≤ 1 / ((n : ℝ) + 1) ^ 2) :
    (∑' n, μ (B n)) ≠ ⊤ := by
  have hsq : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    refine h.congr (fun n => ?_)
    push_cast
    ring
  have hsumm : Summable (fun n => μ.real (B n)) := by
    rw [← summable_nat_add_iff N]
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun k => hB (k + N) (by omega)) ((summable_nat_add_iff N).2 hsq)
  have hts : ENNReal.ofReal (∑' n, μ.real (B n)) = ∑' n, μ (B n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsumm]
    exact tsum_congr (fun n => ofReal_measureReal (measure_ne_top μ (B n)))
  rw [← hts]
  exact ENNReal.ofReal_ne_top

/-- **Cauda quase certa**: se `p_n ≥ c / (2 + log(n + 1))` e `K_n ~ Geom(p_n)` são independentes,
então para todo `δ > 0`, quase certamente `K_n ≤ δ n` para todo `n` suficientemente grande. -/
theorem cauda_geom_ae (p : ℕ → unitInterval) (hp0 : ∀ n, p n ≠ 0) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ n : ℕ, c / (2 + Real.log (n + 1)) ≤ (p n : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ K ∂(Measure.infinitePi (fun n => geometricMeasure (p n))),
      ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ δ * (n : ℝ) := by
  set P := Measure.infinitePi (fun n => geometricMeasure (p n)) with hP
  let Ebad : ℕ → Set (ℕ → ℕ) := fun n : ℕ => {K | δ * (n : ℝ) < (K n : ℝ)}
  have hbound : ∀ n : ℕ, P.real (Ebad n) ≤ Real.exp (-(c * δ * n / (2 + Real.log (n + 1)))) := by
    intro n
    have hmap : P.map (fun K : ℕ → ℕ => K n) = geometricMeasure (p n) :=
      Measure.infinitePi_map_eval _ n
    have hδn : 0 ≤ δ * n := by positivity
    have hset : Ebad n = (fun K : ℕ → ℕ => K n) ⁻¹' {k : ℕ | Nat.floor (δ * n) + 1 ≤ k} := by
      ext K
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Ebad]
      constructor
      · intro h
        have := (Nat.floor_lt hδn).2 h
        omega
      · intro h
        exact lt_of_lt_of_le (Nat.lt_floor_add_one (δ * n)) (by exact_mod_cast h)
    rw [hset, measureReal_def, ← Measure.map_apply (measurable_pi_apply n) MeasurableSet.of_discrete,
      hmap, ← measureReal_def, geom_cauda (p n) (hp0 n)]
    set m := Nat.floor (δ * n) + 1
    have hp0' := unit_pos (hp0 n)
    have hp1 : (p n : ℝ) ≤ 1 := (p n).2.2
    have h1 : 1 - (p n : ℝ) ≤ Real.exp (-(p n : ℝ)) := by
      linarith [Real.add_one_le_exp (-(p n : ℝ))]
    have hpow : (1 - (p n : ℝ)) ^ m ≤ (Real.exp (-(p n : ℝ))) ^ m :=
      pow_le_pow_left₀ (by linarith) h1 m
    rw [← Real.exp_nat_mul] at hpow
    have hm : δ * n ≤ m := by
      have := Nat.lt_floor_add_one (δ * n)
      push_cast [m]
      linarith
    have hlog0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have hpos : 0 < 2 + Real.log ((n : ℝ) + 1) := by linarith
    have hpl : c * δ * n / (2 + Real.log ((n : ℝ) + 1)) ≤ (p n : ℝ) * m := by
      have h2 : c / (2 + Real.log ((n : ℝ) + 1)) * (δ * n) ≤ (p n : ℝ) * (δ * n) :=
        mul_le_mul_of_nonneg_right (hlow n) hδn
      have h3 : (p n : ℝ) * (δ * n) ≤ (p n : ℝ) * m := mul_le_mul_of_nonneg_left hm hp0'.le
      have h4 : c * δ * n / (2 + Real.log ((n : ℝ) + 1)) = c / (2 + Real.log ((n : ℝ) + 1)) * (δ * n) := by
        ring
      linarith
    calc (1 - (p n : ℝ)) ^ m ≤ Real.exp (m * -(p n : ℝ)) := hpow
      _ ≤ Real.exp (-(c * δ * n / (2 + Real.log (n + 1)))) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨N, hN⟩ := cota_exp (c * δ) (mul_pos hc hδ)
  have htsum : (∑' n, P (Ebad n)) ≠ ⊤ :=
    tsum_ne_top_inv_sq Ebad N (fun n hn => le_trans (hbound n) (hN n hn))
  have hbc : ∀ᵐ K ∂P, ∀ᶠ n in atTop, K ∉ Ebad n := by
    have h0 : P (limsup Ebad atTop) = 0 := measure_limsup_atTop_eq_zero htsum
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro K hK
    simp only [Set.mem_setOf_eq, not_eventually, Classical.not_not] at hK
    exact mem_limsup_iff_frequently_mem.2 hK
  filter_upwards [hbc] with K hK
  filter_upwards [hK] with n hn
  simp only [Ebad, Set.mem_setOf_eq, not_lt] at hn
  exact hn

end GilbreathCHT
