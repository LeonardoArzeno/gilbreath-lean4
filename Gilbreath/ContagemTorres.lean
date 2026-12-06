/-
ContagemTorres.lean — Seção 4 de Chase–Hunter–Tao (arXiv:2607.08712):
Lemma 4.4, Lemma 4.3 (forma condicional/Markov geral), Proposition 4.1 e Theorem 1.3 (geral e independente).

Teoremas principais (zero `sorry`, axiomas padrão):
* `lema_4_4_altura`      : Lemma 4.4 — número de torres de complexidade `D` e altura `k` em `∇(0, 0, n)`
                           é `≤ C(D - 1, k) · C(n - 1, k - 1) · C(n + k - 1, k - 1)`.
* `contagem_torres_real` : cota somada `≤ 2^D · (e·n/D + e)^(2D)` (para `1 ≤ D`).
* `lema_4_3_geral`       : Lemma 4.3 generalizado para sequências com cota condicional 2-separada
                           para a frente e para trás (cobre tanto i.i.d. quanto cadeias de Markov).
* `proposicao_4_1_geral` : Proposition 4.1 generalizada (sem precisar de truncamento auxiliar!).
* `teorema_1_3_geral`    : Theorem 1.3 generalizado via primeiro lema de Borel–Cantelli.

Zero `sorry`, apenas axiomas padrão.
-/
import Gilbreath.BaseCombinatoria
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

namespace GilbreathCHT

open Finset MeasureTheory Filter TeoremaInverso
open scoped ENNReal

/-! ## 1. Contagem de torres (Lemma 4.4) -/

/-- Igualdade extensional de duas torres da mesma altura `k`. -/
lemma torre_ext_same_k {i₀ j₀ len₀ D : ℕ} {T₁ T₂ : Torre i₀ j₀ len₀ D}
    (hk : T₁.k = T₂.k)
    (hd : ∀ (s : ℕ) (h1 : s < T₁.k) (h2 : s < T₂.k), T₁.d ⟨s, h1⟩ = T₂.d ⟨s, h2⟩)
    (hI : ∀ (s : ℕ) (h1 : s < T₁.k) (h2 : s < T₂.k), T₁.topI ⟨s, h1⟩ = T₂.topI ⟨s, h2⟩)
    (hJ : ∀ (s : ℕ) (h1 : s < T₁.k) (h2 : s < T₂.k), T₁.topJ ⟨s, h1⟩ = T₂.topJ ⟨s, h2⟩)
    (hL : ∀ (s : ℕ) (h1 : s < T₁.k) (h2 : s < T₂.k), T₁.topL ⟨s, h1⟩ = T₂.topL ⟨s, h2⟩) :
    T₁ = T₂ := by
  cases T₁; cases T₂
  simp only at hk
  subst hk
  congr 1
  · funext s; exact hd s.val s.isLt s.isLt
  · funext s; exact hI s.val s.isLt s.isLt
  · funext s; exact hJ s.val s.isLt s.isLt
  · funext s; exact hL s.val s.isLt s.isLt

/-- Em uma torre, `topI` é estritamente decrescente. -/
lemma torre_topI_anti {i₀ j₀ len₀ D : ℕ} (T : Torre i₀ j₀ len₀ D) :
    StrictAnti T.topI := by
  have hstep : ∀ (s : ℕ) (hs : s + 1 < T.k), T.topI ⟨s + 1, hs⟩ < T.topI ⟨s, by omega⟩ := by
    intro s hs
    have h1 := T.h_step_i s hs
    have h2 := T.hL_pos ⟨s + 1, hs⟩
    omega
  intro a b hab
  have haux : ∀ d (s : ℕ) (hs : s + d + 1 < T.k), T.topI ⟨s + d + 1, hs⟩ < T.topI ⟨s, by omega⟩ := by
    intro d
    induction d with
    | zero => intro s hs; exact hstep s hs
    | succ d ih =>
      intro s hs
      exact lt_trans (hstep (s + d + 1) hs) (ih s (by omega))
  have hab' : a.val < b.val := hab
  have h := haux (b.val - a.val - 1) a.val (by omega)
  have heq : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin T.k) = b := by ext; dsimp; omega
  rw [heq] at h
  exact h

/-- Em uma torre, `topJ` é monótona não-decrescente. -/
lemma torre_topJ_mono {i₀ j₀ len₀ D : ℕ} (T : Torre i₀ j₀ len₀ D) :
    Monotone T.topJ := by
  have hstep : ∀ (s : ℕ) (hs : s + 1 < T.k), T.topJ ⟨s, by omega⟩ ≤ T.topJ ⟨s + 1, hs⟩ :=
    fun s hs => (T.h_step_j s hs).1
  intro a b hab
  have haux : ∀ d (s : ℕ) (hs : s + d < T.k), T.topJ ⟨s, by omega⟩ ≤ T.topJ ⟨s + d, hs⟩ := by
    intro d
    induction d with
    | zero => intro s hs; exact le_refl _
    | succ d ih =>
      intro s hs
      exact le_trans (ih s (by omega)) (hstep (s + d) hs)
  have hab' : a.val ≤ b.val := hab
  have h := haux (b.val - a.val) a.val (by omega)
  have heq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin T.k) = b := by ext; dsimp; omega
  rw [heq] at h
  exact h

/-- `topL` é unicamente determinado por `topI` na torre `Torre 0 0 n D`. -/
lemma torre_topL_det {n D : ℕ} {T₁ T₂ : Torre 0 0 n D} (hk : T₁.k = T₂.k)
    (hI : ∀ (s : ℕ) (h1 : s < T₁.k) (h2 : s < T₂.k), T₁.topI ⟨s, h1⟩ = T₂.topI ⟨s, h2⟩) :
    ∀ (s : ℕ) (h1 : s < T₁.k) (h2 : s < T₂.k), T₁.topL ⟨s, h1⟩ = T₂.topL ⟨s, h2⟩ := by
  intro s h1 h2
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · have hb1 := T₁.h_base_i
    have hb2 := T₂.h_base_i
    have hi0 := hI 0 h1 h2
    omega
  · have hs1 := T₁.h_step_i (s - 1) (by omega)
    have hs2 := T₂.h_step_i (s - 1) (by omega)
    have hi1 := hI (s - 1) (by omega) (by omega)
    have hi2 := hI s h1 h2
    have heq1 : (⟨s - 1 + 1, by omega⟩ : Fin T₁.k) = ⟨s, h1⟩ := by ext; dsimp; omega
    have heq2 : (⟨s - 1 + 1, by omega⟩ : Fin T₂.k) = ⟨s, h2⟩ := by ext; dsimp; omega
    rw [heq1] at hs1; rw [heq2] at hs2
    omega

/-- Se duas funções estritamente crescentes `f, g : Fin m → ℕ` têm a mesma imagem, são iguais. -/
lemma eq_of_strictMono_image_eq {m : ℕ} {f g : Fin m → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have haux : ∀ (s : ℕ) (hs : s < m), f ⟨s, hs⟩ = g ⟨s, hs⟩ := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs
      have hmem_f : f ⟨s, hs⟩ ∈ Finset.univ.image g := by
        rw [← him]; exact mem_image_of_mem f (mem_univ _)
      obtain ⟨b, _, hgb⟩ := mem_image.1 hmem_f
      have hmem_g : g ⟨s, hs⟩ ∈ Finset.univ.image f := by
        rw [him]; exact mem_image_of_mem g (mem_univ _)
      obtain ⟨a, _, hfa⟩ := mem_image.1 hmem_g
      have hb_ge : s ≤ b.val := by
        by_contra hlt
        have heq := ih b.val (by omega) b.isLt
        have heq' : f ⟨b.val, b.isLt⟩ = g b := heq
        have : f ⟨b.val, b.isLt⟩ < f ⟨s, hs⟩ := hf (by change b.val < s; omega)
        omega
      have ha_ge : s ≤ a.val := by
        by_contra hlt
        have heq := ih a.val (by omega) a.isLt
        have heq' : f a = g ⟨a.val, a.isLt⟩ := heq
        have : g ⟨a.val, a.isLt⟩ < g ⟨s, hs⟩ := hg (by change a.val < s; omega)
        omega
      have h1 : g ⟨s, hs⟩ ≤ f ⟨s, hs⟩ := by
        rw [← hgb]; exact hg.monotone (by change s ≤ b.val; omega)
      have h2 : f ⟨s, hs⟩ ≤ g ⟨s, hs⟩ := by
        rw [← hfa]; exact hf.monotone (by change s ≤ a.val; omega)
      omega
  funext s
  exact haux s.val s.isLt

/-- Codificação injetiva de uma torre de altura `k` em `∇(0, 0, n)` de complexidade `D` em três
subconjuntos de cardinalidade fixa (estrelas e barras). -/
noncomputable def codificaTorre (n D k : ℕ) (T : {T : Torre 0 0 n D // T.k = k}) :
    {s : Finset (Fin (D - 1)) // s.card = k} ×
    {s : Finset (Fin (n - 1)) // s.card = k - 1} ×
    {s : Finset (Fin (n + k - 1)) // s.card = k - 1} :=
  let hTk := T.2
  let hk : 1 ≤ k := hTk ▸ T.1.hk
  let fd : Fin k → Fin (D - 1) := fun s =>
    ⟨T.1.d ⟨s.val, by omega⟩ - 2, by
      have h1 := T.1.hd_ge ⟨s.val, by omega⟩
      have h2 := T.1.hd_le ⟨s.val, by omega⟩
      omega⟩
  let fi : Fin (k - 1) → Fin (n - 1) := fun s =>
    ⟨T.1.topI ⟨s.val, by omega⟩ - 1, by
      have hpos : 0 < T.1.topI ⟨s.val, by omega⟩ := by
        have hlt := torre_topI_anti T.1 (show (⟨s.val, by omega⟩ : Fin T.1.k) < ⟨T.1.k - 1, by omega⟩ by
          change s.val < T.1.k - 1; omega)
        rw [T.1.h_top] at hlt
        exact hlt
      have hin := (T.1.h_in ⟨s.val, by omega⟩).2.2
      have hL := T.1.hL_pos ⟨s.val, by omega⟩
      omega⟩
  let fj : Fin (k - 1) → Fin (n + k - 1) := fun s =>
    ⟨T.1.topJ ⟨s.val + 1, by omega⟩ + s.val, by
      have hin := (T.1.h_in ⟨s.val + 1, by omega⟩).2.2
      have hL := T.1.hL_pos ⟨s.val + 1, by omega⟩
      omega⟩
  (⟨univ.image fd, by
      rw [card_image_of_injective _ (fun a b h => by
        have hv : T.1.d ⟨a.val, by omega⟩ - 2 = T.1.d ⟨b.val, by omega⟩ - 2 := congrArg Fin.val h
        have ha := T.1.hd_ge ⟨a.val, by omega⟩
        have hb := T.1.hd_ge ⟨b.val, by omega⟩
        have heq := T.1.hd_mono.injective (show T.1.d ⟨a.val, by omega⟩ = T.1.d ⟨b.val, by omega⟩ by omega)
        exact Fin.ext (congrArg (Fin.val : Fin T.1.k → ℕ) heq)), card_univ, Fintype.card_fin]⟩,
   ⟨univ.image fi, by
      rw [card_image_of_injective _ (fun a b h => by
        have hv : T.1.topI ⟨a.val, by omega⟩ - 1 = T.1.topI ⟨b.val, by omega⟩ - 1 := congrArg Fin.val h
        have ha : 0 < T.1.topI ⟨a.val, by omega⟩ := by
          have hlt := torre_topI_anti T.1 (show (⟨a.val, by omega⟩ : Fin T.1.k) < ⟨T.1.k - 1, by omega⟩ by
            change a.val < T.1.k - 1; omega)
          rw [T.1.h_top] at hlt; exact hlt
        have hb : 0 < T.1.topI ⟨b.val, by omega⟩ := by
          have hlt := torre_topI_anti T.1 (show (⟨b.val, by omega⟩ : Fin T.1.k) < ⟨T.1.k - 1, by omega⟩ by
            change b.val < T.1.k - 1; omega)
          rw [T.1.h_top] at hlt; exact hlt
        have heq := (torre_topI_anti T.1).injective
          (show T.1.topI ⟨a.val, by omega⟩ = T.1.topI ⟨b.val, by omega⟩ by omega)
        exact Fin.ext (congrArg (Fin.val : Fin T.1.k → ℕ) heq)), card_univ, Fintype.card_fin]⟩,
   ⟨univ.image fj, by
      rw [card_image_of_injective _ (fun a b h => by
        have hv : T.1.topJ ⟨a.val + 1, by omega⟩ + a.val = T.1.topJ ⟨b.val + 1, by omega⟩ + b.val :=
          congrArg Fin.val h
        rcases lt_trichotomy a.val b.val with hlt | heq | hgt
        · have hm := torre_topJ_mono T.1 (show (⟨a.val + 1, by omega⟩ : Fin T.1.k) ≤ ⟨b.val + 1, by omega⟩ by
            change a.val + 1 ≤ b.val + 1; omega)
          omega
        · exact Fin.ext heq
        · have hm := torre_topJ_mono T.1 (show (⟨b.val + 1, by omega⟩ : Fin T.1.k) ≤ ⟨a.val + 1, by omega⟩ by
            change b.val + 1 ≤ a.val + 1; omega)
          omega), card_univ, Fintype.card_fin]⟩)

/-- A codificação `codificaTorre` é injetiva. -/
theorem codificaTorre_injective (n D k : ℕ) : Function.Injective (codificaTorre n D k) := by
  intro ⟨T₁, hk₁⟩ ⟨T₂, hk₂⟩ h
  have hk_eq : T₁.k = T₂.k := hk₁.trans hk₂.symm
  have hk1 : 1 ≤ k := hk₁ ▸ T₁.hk
  have h1 := congrArg (fun p => p.1.1.image Fin.val) h
  have h2 := congrArg (fun p => p.2.1.1.image Fin.val) h
  have h3 := congrArg (fun p => p.2.2.1.image Fin.val) h
  simp only [codificaTorre, Finset.image_image] at h1 h2 h3
  -- 1. Recupera `d`
  have hd_eq : ∀ (s : ℕ) (hs1 : s < T₁.k) (hs2 : s < T₂.k), T₁.d ⟨s, hs1⟩ = T₂.d ⟨s, hs2⟩ := by
    have hsm1 : StrictMono (fun s : Fin k => T₁.d ⟨s.val, by omega⟩ - 2) := fun a b hab => by
      dsimp only
      have hlt := T₁.hd_mono (show (⟨a.val, by omega⟩ : Fin T₁.k) < ⟨b.val, by omega⟩ by exact hab)
      have ha := T₁.hd_ge ⟨a.val, by omega⟩; omega
    have hsm2 : StrictMono (fun s : Fin k => T₂.d ⟨s.val, by omega⟩ - 2) := fun a b hab => by
      dsimp only
      have hlt := T₂.hd_mono (show (⟨a.val, by omega⟩ : Fin T₂.k) < ⟨b.val, by omega⟩ by exact hab)
      have ha := T₂.hd_ge ⟨a.val, by omega⟩; omega
    have hfun := eq_of_strictMono_image_eq hsm1 hsm2 h1
    intro s hs1 hs2
    have hval := congrFun hfun ⟨s, by omega⟩
    dsimp at hval
    have ha := T₁.hd_ge ⟨s, hs1⟩; have hb := T₂.hd_ge ⟨s, hs2⟩
    omega
  -- 2. Recupera `topI` (revertendo para ficar estritamente crescente)
  have hI_eq : ∀ (s : ℕ) (hs1 : s < T₁.k) (hs2 : s < T₂.k), T₁.topI ⟨s, hs1⟩ = T₂.topI ⟨s, hs2⟩ := by
    let rev1 : Fin (k - 1) → ℕ := fun s => T₁.topI ⟨k - 2 - s.val, by omega⟩ - 1
    let rev2 : Fin (k - 1) → ℕ := fun s => T₂.topI ⟨k - 2 - s.val, by omega⟩ - 1
    have hpos1 : ∀ (t : ℕ) (ht : t < k - 1), 0 < T₁.topI ⟨t, by omega⟩ := fun t ht => by
      have hlt := torre_topI_anti T₁ (show (⟨t, by omega⟩ : Fin T₁.k) < ⟨T₁.k - 1, by omega⟩ by
        change t < T₁.k - 1; omega)
      rw [T₁.h_top] at hlt; exact hlt
    have hpos2 : ∀ (t : ℕ) (ht : t < k - 1), 0 < T₂.topI ⟨t, by omega⟩ := fun t ht => by
      have hlt := torre_topI_anti T₂ (show (⟨t, by omega⟩ : Fin T₂.k) < ⟨T₂.k - 1, by omega⟩ by
        change t < T₂.k - 1; omega)
      rw [T₂.h_top] at hlt; exact hlt
    have hsm1 : StrictMono rev1 := fun a b hab => by
      have ha_lt : a.val < k - 1 := a.isLt
      have hb_lt : b.val < k - 1 := b.isLt
      have hab' : a.val < b.val := hab
      have hsub_lt : k - 2 - b.val < k - 2 - a.val := by omega
      have hlt := torre_topI_anti T₁ (show (⟨k - 2 - b.val, by omega⟩ : Fin T₁.k) < ⟨k - 2 - a.val, by omega⟩ from hsub_lt)
      have hp := hpos1 (k - 2 - a.val) (by omega)
      dsimp only [rev1]; omega
    have hsm2 : StrictMono rev2 := fun a b hab => by
      have ha_lt : a.val < k - 1 := a.isLt
      have hb_lt : b.val < k - 1 := b.isLt
      have hab' : a.val < b.val := hab
      have hsub_lt : k - 2 - b.val < k - 2 - a.val := by omega
      have hlt := torre_topI_anti T₂ (show (⟨k - 2 - b.val, by omega⟩ : Fin T₂.k) < ⟨k - 2 - a.val, by omega⟩ from hsub_lt)
      have hp := hpos2 (k - 2 - a.val) (by omega)
      dsimp only [rev2]; omega
    have him_eq : univ.image rev1 = univ.image rev2 := by
      have hrev_im : ∀ (f : Fin (k - 1) → ℕ),
          univ.image (fun s : Fin (k - 1) => f ⟨k - 2 - s.val, by omega⟩) = univ.image f := by
        intro f; ext x; simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨s, rfl⟩; exact ⟨⟨k - 2 - s.val, by omega⟩, rfl⟩
        · rintro ⟨s, rfl⟩; refine ⟨⟨k - 2 - s.val, by omega⟩, ?_⟩
          congr 1; ext; dsimp; have := s.isLt; omega
      have h1' := hrev_im (fun s : Fin (k - 1) => T₁.topI ⟨s.val, by omega⟩ - 1)
      have h2' := hrev_im (fun s : Fin (k - 1) => T₂.topI ⟨s.val, by omega⟩ - 1)
      exact h1'.trans (h2.trans h2'.symm)
    have hfun := eq_of_strictMono_image_eq hsm1 hsm2 him_eq
    intro s hs1 hs2
    by_cases hlast : s = k - 1
    · have he1 : (⟨s, hs1⟩ : Fin T₁.k) = ⟨T₁.k - 1, by omega⟩ := by ext; dsimp; omega
      have he2 : (⟨s, hs2⟩ : Fin T₂.k) = ⟨T₂.k - 1, by omega⟩ := by ext; dsimp; omega
      rw [he1, he2, T₁.h_top, T₂.h_top]
    · have hval := congrFun hfun ⟨k - 2 - s, by omega⟩
      dsimp [rev1, rev2] at hval
      have hkk : k - 2 - (k - 2 - s) = s := by omega
      have he1 : (⟨k - 2 - (k - 2 - s), by omega⟩ : Fin T₁.k) = ⟨s, hs1⟩ := by ext; dsimp; omega
      have he2 : (⟨k - 2 - (k - 2 - s), by omega⟩ : Fin T₂.k) = ⟨s, hs2⟩ := by ext; dsimp; omega
      rw [he1, he2] at hval
      have hp1 := hpos1 s (by omega); have hp2 := hpos2 s (by omega)
      omega
  -- 3. Recupera `topJ`
  have hJ_eq : ∀ (s : ℕ) (hs1 : s < T₁.k) (hs2 : s < T₂.k), T₁.topJ ⟨s, hs1⟩ = T₂.topJ ⟨s, hs2⟩ := by
    have hsm1 : StrictMono (fun s : Fin (k - 1) => T₁.topJ ⟨s.val + 1, by omega⟩ + s.val) := fun a b hab => by
      dsimp only
      have ha_lt := a.isLt; have hb_lt := b.isLt; have hab' : a.val < b.val := hab
      have hm := torre_topJ_mono T₁ (show (⟨a.val + 1, by omega⟩ : Fin T₁.k) ≤ ⟨b.val + 1, by omega⟩ by
        change a.val + 1 ≤ b.val + 1; omega)
      omega
    have hsm2 : StrictMono (fun s : Fin (k - 1) => T₂.topJ ⟨s.val + 1, by omega⟩ + s.val) := fun a b hab => by
      dsimp only
      have ha_lt := a.isLt; have hb_lt := b.isLt; have hab' : a.val < b.val := hab
      have hm := torre_topJ_mono T₂ (show (⟨a.val + 1, by omega⟩ : Fin T₂.k) ≤ ⟨b.val + 1, by omega⟩ by
        change a.val + 1 ≤ b.val + 1; omega)
      omega
    have hfun := eq_of_strictMono_image_eq hsm1 hsm2 h3
    intro s hs1 hs2
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · have hb1 := T₁.h_base_j; have hb2 := T₂.h_base_j; exact hb1.trans hb2.symm
    · have hval := congrFun hfun ⟨s - 1, by omega⟩
      dsimp at hval
      have he1 : (⟨s - 1 + 1, by omega⟩ : Fin T₁.k) = ⟨s, hs1⟩ := by ext; dsimp; omega
      have he2 : (⟨s - 1 + 1, by omega⟩ : Fin T₂.k) = ⟨s, hs2⟩ := by ext; dsimp; omega
      rw [he1, he2] at hval
      omega
  -- 4. Recupera `topL` e conclui
  have hL_eq := torre_topL_det hk_eq hI_eq
  exact Subtype.ext (torre_ext_same_k hk_eq hd_eq hI_eq hJ_eq hL_eq)

/-- **Lemma 4.4** (Número de torres de altura `k` e complexidade `D`):
há no máximo `C(D - 1, k) · C(n - 1, k - 1) · C(n + k - 1, k - 1)` torres. -/
theorem lema_4_4_altura (n D k : ℕ) :
    Finite {T : Torre 0 0 n D // T.k = k} ∧
    Nat.card {T : Torre 0 0 n D // T.k = k} ≤
      (D - 1).choose k * (n - 1).choose (k - 1) * (n + k - 1).choose (k - 1) := by
  have hfin : Finite {T : Torre 0 0 n D // T.k = k} :=
    Finite.of_injective (codificaTorre n D k) (codificaTorre_injective n D k)
  refine ⟨hfin, ?_⟩
  have hle := Nat.card_le_card_of_injective (codificaTorre n D k) (codificaTorre_injective n D k)
  rw [Nat.card_prod, Nat.card_prod] at hle
  have hcard : ∀ (m r : ℕ), Nat.card {s : Finset (Fin m) // s.card = r} = m.choose r := by
    intro m r
    rw [Nat.card_eq_fintype_card]
    have e : {s : Finset (Fin m) // s.card = r} ≃ (univ : Finset (Fin m)).powersetCard r :=
      Equiv.subtypeEquivRight (fun s => by simp [mem_powersetCard])
    rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  rw [hcard, hcard, hcard] at hle
  linarith

/-- Toda torre em `∇(0, 0, n)` de complexidade `D` tem altura `1 ≤ k ≤ D`. -/
lemma torre_k_le_D {n D : ℕ} (T : Torre 0 0 n D) : T.k ≤ D := by
  have h1 := torre_altura_le T
  have h2 := T.hd_ge ⟨0, T.hk⟩
  omega

/-- O tipo `Torre 0 0 n D` é finito e tem cardinalidade `≤ 2^D · C(n + D, D)^2`. -/
theorem contagem_torres_nat (n D : ℕ) :
    Finite (Torre 0 0 n D) ∧
    Nat.card (Torre 0 0 n D) ≤ 2 ^ D * ((n + D).choose D) ^ 2 := by
  -- Decomposição em união disjunta por altura `k ∈ Fin (D + 1)`
  let e : Torre 0 0 n D ≃ Σ k : Fin (D + 1), {T : Torre 0 0 n D // T.k = k.val} :=
    { toFun := fun T => ⟨⟨T.k, by have := torre_k_le_D T; omega⟩, ⟨T, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨kv, hkv⟩, ⟨T, hk⟩⟩ => by
        dsimp only at hk ⊢
        subst hk
        rfl }
  haveI : ∀ k : Fin (D + 1), Finite {T : Torre 0 0 n D // T.k = k.val} :=
    fun k => (lema_4_4_altura n D k.val).1
  have hfin : Finite (Torre 0 0 n D) := Finite.of_equiv _ e.symm
  refine ⟨hfin, ?_⟩
  rw [Nat.card_congr e]
  haveI : ∀ k : Fin (D + 1), Fintype {T : Torre 0 0 n D // T.k = k.val} :=
    fun _ => Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hbound : ∀ k : Fin (D + 1),
      Fintype.card {T : Torre 0 0 n D // T.k = k.val} ≤
        (D - 1).choose k.val * ((n + D).choose D) ^ 2 := by
    intro k
    rw [← Nat.card_eq_fintype_card]
    have h44 := (lema_4_4_altura n D k.val).2
    by_cases hk0 : k.val = 0
    · -- não existe torre de altura 0
      have hemp : IsEmpty {T : Torre 0 0 n D // T.k = k.val} :=
        ⟨fun ⟨T, hT⟩ => by have := T.hk; omega⟩
      rw [Nat.card_eq_zero.2 (Or.inl hemp)]
      exact Nat.zero_le _
    · have hkD : k.val ≤ D := Nat.lt_succ_iff.1 k.isLt
      have hc1 : (n - 1).choose (k.val - 1) ≤ (n + D).choose D := by
        have h1 : (n - 1).choose (k.val - 1) ≤ (n + (k.val - 1)).choose (k.val - 1) :=
          Nat.choose_le_choose _ (by omega)
        have h2 : ∀ a b c : ℕ, b ≤ c → (a + b).choose b ≤ (a + c).choose c := by
          intro a b c hbc
          induction hbc with
          | refl => exact le_refl _
          | @step m hbm ih =>
            calc (a + b).choose b ≤ (a + m).choose m := ih
              _ ≤ (a + m + 1).choose (m + 1) := by
                rw [Nat.choose_succ_succ]
                omega
        exact le_trans h1 (h2 n (k.val - 1) D (by omega))
      have hc2 : (n + k.val - 1).choose (k.val - 1) ≤ (n + D).choose D := by
        have h1 : (n + k.val - 1).choose (k.val - 1) ≤ (n + (k.val - 1)).choose (k.val - 1) := by
          rw [show n + k.val - 1 = n + (k.val - 1) by omega]
        have h2 : ∀ a b c : ℕ, b ≤ c → (a + b).choose b ≤ (a + c).choose c := by
          intro a b c hbc
          induction hbc with
          | refl => exact le_refl _
          | @step m hbm ih =>
            calc (a + b).choose b ≤ (a + m).choose m := ih
              _ ≤ (a + m + 1).choose (m + 1) := by
                rw [Nat.choose_succ_succ]
                omega
        exact le_trans h1 (h2 n (k.val - 1) D (by omega))
      have hsq : (n - 1).choose (k.val - 1) * (n + k.val - 1).choose (k.val - 1) ≤
          ((n + D).choose D) ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul hc1 hc2
      calc Nat.card {T : Torre 0 0 n D // T.k = k.val}
          ≤ (D - 1).choose k.val * (n - 1).choose (k.val - 1) * (n + k.val - 1).choose (k.val - 1) := h44
        _ = (D - 1).choose k.val * ((n - 1).choose (k.val - 1) * (n + k.val - 1).choose (k.val - 1)) := by ring
        _ ≤ (D - 1).choose k.val * ((n + D).choose D) ^ 2 := Nat.mul_le_mul_left _ hsq
  calc ∑ k : Fin (D + 1), Fintype.card {T : Torre 0 0 n D // T.k = k.val}
      ≤ ∑ k : Fin (D + 1), (D - 1).choose k.val * ((n + D).choose D) ^ 2 :=
        Finset.sum_le_sum (fun k _ => hbound k)
    _ = (∑ k ∈ range (D + 1), (D - 1).choose k) * ((n + D).choose D) ^ 2 := by
        rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
    _ ≤ 2 ^ D * ((n + D).choose D) ^ 2 := by
        apply Nat.mul_le_mul_right
        have hsub : range D ⊆ range (D + 1) := range_mono (Nat.le_succ D)
        have hsum : ∑ k ∈ range (D + 1), (D - 1).choose k = 2 ^ (D - 1) := by
          rcases Nat.eq_zero_or_pos D with rfl | hD
          · simp
          · rw [show D + 1 = (D - 1 + 1) + 1 by omega, sum_range_succ,
              Nat.choose_eq_zero_of_lt (by omega), add_zero, Nat.sum_range_choose]
        rw [hsum]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le D 1)

/-- Cota padrão `C(m, s) ≤ (e·m / s)^s` em `ℝ` (para `1 ≤ s`). -/
theorem choose_le_exp_pow {m s : ℕ} (hs : 1 ≤ s) :
    (m.choose s : ℝ) ≤ (Real.exp 1 * m / s) ^ s := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hfact_pos : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have h1 : (m.choose s : ℝ) * s.factorial ≤ (m : ℝ) ^ s := by
    have hnat : m.choose s * s.factorial ≤ m ^ s := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m s
    exact_mod_cast hnat
  have h2 : (s : ℝ) ^ s / s.factorial ≤ Real.exp s := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ s by positivity) (s + 1)
    have hterm : (s : ℝ) ^ s / s.factorial ≤ ∑ k ∈ range (s + 1), (s : ℝ) ^ k / k.factorial :=
      Finset.single_le_sum (f := fun k : ℕ => (s : ℝ) ^ k / k.factorial)
        (fun k _ => by positivity) (mem_range.2 (Nat.lt_succ_self s))
    exact le_trans hterm hsum
  have hexp : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at h2
  have h3 : (m.choose s : ℝ) ≤ (m : ℝ) ^ s / s.factorial := (le_div_iff₀ hfact_pos).2 h1
  have h4 : (m : ℝ) ^ s / s.factorial = (m : ℝ) ^ s / (s : ℝ) ^ s * ((s : ℝ) ^ s / s.factorial) := by
    field_simp
  rw [h4] at h3
  have h5 : (m : ℝ) ^ s / (s : ℝ) ^ s * ((s : ℝ) ^ s / s.factorial) ≤
      (m : ℝ) ^ s / (s : ℝ) ^ s * (Real.exp 1) ^ s :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h6 : (m : ℝ) ^ s / (s : ℝ) ^ s * (Real.exp 1) ^ s = (Real.exp 1 * m / s) ^ s := by
    rw [div_pow, mul_pow]; ring
  exact le_trans h3 (h6 ▸ h5)

/-- **Cota real do número de torres**: `|T(n, D)| ≤ 2^D · (e·n/D + e)^(2D)` (para `1 ≤ D`). -/
theorem contagem_torres_real {n D : ℕ} (hD : 1 ≤ D) :
    (Nat.card (Torre 0 0 n D) : ℝ) ≤ 2 ^ D * (Real.exp 1 * n / D + Real.exp 1) ^ (2 * D) := by
  have hnat : (Nat.card (Torre 0 0 n D) : ℝ) ≤ 2 ^ D * ((n + D).choose D : ℝ) ^ 2 := by
    exact_mod_cast (contagem_torres_nat n D).2
  have hch := choose_le_exp_pow (m := n + D) (s := D) hD
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have heq : Real.exp 1 * ((n + D : ℕ) : ℝ) / D = Real.exp 1 * n / D + Real.exp 1 := by
    push_cast; field_simp
  rw [heq] at hch
  have hsq : ((n + D).choose D : ℝ) ^ 2 ≤ ((Real.exp 1 * n / D + Real.exp 1) ^ D) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hch 2
  rw [← pow_mul, mul_comm D 2] at hsq
  exact le_trans hnat (mul_le_mul_of_nonneg_left hsq (by positivity))

/-! ## 2. Cota probabilística condicional para uma torre (Lemma 4.3, Prop. 4.1 e Theorem 1.3 gerais) -/

/-- Propriedade de fuga 2-separada condicional à esquerda (para trás) e à direita (para a frente):
vale tanto para variáveis independentes quanto para cadeias de Markov reversíveis (como a nossa roda
de Cramér–Granville!). -/
structure FugaCondicional {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℕ) (ρ : ℕ → ℝ) (n : ℕ) : Prop where
  hρ0 : ∀ i < n, 0 ≤ ρ i
  hρ1 : ∀ i < n, ρ i ≤ 1
  -- Cota para trás (sombra esquerda): evento que depende de `X (i+1), …, X (n-1)`
  hbwd : ∀ i < n, ∀ (B : Set Ω) (A : (ℕ → ℕ) → Set ℕ),
    (∀ ω₁ ω₂, (∀ t, i < t → t < n → X t ω₁ = X t ω₂) → (ω₁ ∈ B ↔ ω₂ ∈ B)) →
    (∀ f₁ f₂, (∀ t, i < t → t < n → f₁ t = f₂ t) → A f₁ = A f₂) →
    (∀ f, DoisSeparado (A f)) →
    μ.real (B ∩ {ω | X i ω ∈ A (fun t => X t ω)}) ≤ ρ i * μ.real B
  -- Cota para frente (sombra direita): evento que depende de `X 0, …, X (i-1)`
  hfwd : ∀ i < n, ∀ (B : Set Ω) (A : (ℕ → ℕ) → Set ℕ),
    (∀ ω₁ ω₂, (∀ t < i, X t ω₁ = X t ω₂) → (ω₁ ∈ B ↔ ω₂ ∈ B)) →
    (∀ f₁ f₂, (∀ t < i, f₁ t = f₂ t) → A f₁ = A f₂) →
    (∀ f, DoisSeparado (A f)) →
    μ.real (B ∩ {ω | X i ω ∈ A (fun t => X t ω)}) ≤ ρ i * μ.real B

/-- **Lemma 4.3 (geral)**: sob `FugaCondicional μ X ρ n`, a probabilidade de uma torre fixa `T` ser
atingida é no máximo `√(∏_{i < n} ρ i)`. -/
theorem lema_4_3_geral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℕ} {ρ : ℕ → ℝ} {n D : ℕ}
    (hfc : FugaCondicional μ X ρ n) (T : Torre 0 0 n D) :
    μ.real {ω | torre_atingida (fun t => X t ω) T} ≤ Real.sqrt (∏ i ∈ range n, ρ i) := by
  classical
  let hasL : ℕ → Prop := fun i => ∃ s : Fin T.k, T.topJ s ≤ i ∧ i < T.topJ s + T.topL s
  let hasR : ℕ → Prop := fun i => ∃ s : Fin T.k, ∃ j',
    T.topJ s ≤ j' ∧ j' < T.topJ s + T.topL s ∧ j' + T.topI s = i
  have hcov : ∀ i ∈ range n, hasL i ∨ hasR i := by
    intro i hi
    obtain ⟨s, j', h1, h2, hlr⟩ := torre_sombra_grande T i (mem_range.1 hi)
    simp only [zero_add, add_zero] at hlr
    rcases hlr with rfl | hr
    · exact Or.inl ⟨s, h1, h2⟩
    · exact Or.inr ⟨s, j', h1, h2, hr⟩
  let SL := (range n).filter hasL
  let SR := (range n).filter hasR
  have hprod_nn : ∀ S : Finset ℕ, S ⊆ range n → 0 ≤ ∏ i ∈ S, ρ i :=
    fun S hS => Finset.prod_nonneg (fun i hi => hfc.hρ0 i (mem_range.1 (hS hi)))
  have hprod_le1 : ∀ S : Finset ℕ, S ⊆ range n → ∏ i ∈ S, ρ i ≤ 1 :=
    fun S hS => Finset.prod_le_one (fun i hi => hfc.hρ0 i (mem_range.1 (hS hi)))
      (fun i hi => hfc.hρ1 i (mem_range.1 (hS hi)))
  have hprod_le : (∏ i ∈ SL, ρ i) * (∏ i ∈ SR, ρ i) ≤ ∏ i ∈ range n, ρ i := by
    have hunion : SL ∪ SR = range n := by
      ext i; simp only [SL, SR, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hi; rcases hcov i hi with h | h; exact Or.inl ⟨hi, h⟩; exact Or.inr ⟨hi, h⟩
    have hinter : SL ∩ SR ⊆ range n := fun i hi => (mem_filter.1 (mem_inter.1 hi).1).1
    rw [← Finset.prod_union_inter, hunion]
    calc (∏ i ∈ range n, ρ i) * (∏ i ∈ SL ∩ SR, ρ i)
        ≤ (∏ i ∈ range n, ρ i) * 1 :=
          mul_le_mul_of_nonneg_left (hprod_le1 _ hinter) (hprod_nn _ (Subset.refl _))
      _ = ∏ i ∈ range n, ρ i := mul_one _
  have hmin : ∏ i ∈ SL, ρ i ≤ Real.sqrt (∏ i ∈ range n, ρ i) ∨
      ∏ i ∈ SR, ρ i ≤ Real.sqrt (∏ i ∈ range n, ρ i) := by
    by_contra hboth
    push Not at hboth
    have hmul := mul_lt_mul'' hboth.1 hboth.2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (hprod_nn _ (Subset.refl _))] at hmul
    linarith
  -- Cota para o lado esquerdo `SL` (indução reversa de `n` até `0`)
  have hboundL : μ.real {ω | torre_atingida (fun t => X t ω) T} ≤ ∏ i ∈ SL, ρ i := by
    let EvL : ℕ → Set Ω := fun m =>
      {ω | ∀ i, m ≤ i → i < n → ∀ (hi : hasL i),
        E (fun t => X t ω) (T.topI (Classical.choose hi)) i = 0 ∨
        E (fun t => X t ω) (T.topI (Classical.choose hi)) i = T.d (Classical.choose hi)}
    have hind : ∀ r, r ≤ n → μ.real (EvL (n - r)) ≤ ∏ i ∈ SL.filter (fun i => n - r ≤ i), ρ i := by
      intro r
      induction r with
      | zero =>
        intro _
        have hev : EvL (n - 0) = Set.univ := by
          ext ω; simp only [EvL, Nat.sub_zero, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          intro i hi1 hi2; omega
        have hfil : SL.filter (fun i => n - 0 ≤ i) = ∅ := by
          ext i; simp only [SL, mem_filter, mem_range, notMem_empty, iff_false]; omega
        rw [hev, hfil, prod_empty]
        simp [measureReal_def]
      | succ r ih =>
        intro hr
        set m := n - (r + 1)
        have hm1 : n - r = m + 1 := by omega
        have hprev := ih (by omega)
        rw [hm1] at hprev
        by_cases hmL : hasL m
        · let s := Classical.choose hmL
          have hs_spec : T.topJ s ≤ m ∧ m < T.topJ s + T.topL s := Classical.choose_spec hmL
          have hs_in : m + T.topI s < n := by
            have := (T.h_in s).2.2; omega
          let A : (ℕ → ℕ) → Set ℕ := fun f =>
            {v : ℕ | E (Function.update f m v) (T.topI s) m = 0 ∨
                     E (Function.update f m v) (T.topI s) m = T.d s}
          have heq_set : EvL m = EvL (m + 1) ∩ {ω | X m ω ∈ A (fun t => X t ω)} := by
            ext ω
            simp only [EvL, A, Set.mem_inter_iff, Set.mem_setOf_eq, Function.update_eq_self]
            constructor
            · intro h
              exact ⟨fun i hi1 hi2 hi => h i (by omega) hi2 hi, h m (le_refl m) (by omega) hmL⟩
            · rintro ⟨h1, h2⟩ i hi1 hi2 hi
              by_cases him : i = m
              · subst him; exact h2
              · exact h1 i (by omega) hi2 hi
          have hB_dep : ∀ ω₁ ω₂, (∀ t, m < t → t < n → X t ω₁ = X t ω₂) → (ω₁ ∈ EvL (m + 1) ↔ ω₂ ∈ EvL (m + 1)) := by
            intro ω₁ ω₂ hX
            have hloc : ∀ i, m + 1 ≤ i → i < n → ∀ (hi : hasL i),
                E (fun t => X t ω₁) (T.topI (Classical.choose hi)) i =
                E (fun t => X t ω₂) (T.topI (Classical.choose hi)) i := by
              intro i hi1 hi2 hi
              have hsp := Classical.choose_spec hi
              have hin := (T.h_in (Classical.choose hi)).2.2
              exact E_local _ _ _ _ (fun t ht => hX (i + t) (by omega) (by omega))
            simp only [EvL, Set.mem_setOf_eq]
            constructor <;> (intro h i hi1 hi2 hi; have := hloc i hi1 hi2 hi; have := h i hi1 hi2 hi; omega)
          have hA_dep : ∀ f₁ f₂, (∀ t, m < t → t < n → f₁ t = f₂ t) → A f₁ = A f₂ := by
            intro f₁ f₂ hf
            ext v
            simp only [A, Set.mem_setOf_eq]
            have hloc : E (Function.update f₁ m v) (T.topI s) m = E (Function.update f₂ m v) (T.topI s) m := by
              apply E_local
              intro t ht
              rcases Nat.eq_zero_or_pos t with rfl | hpos
              · simp
              · simp [Function.update, hf (m + t) (by omega) (by omega)]
            rw [hloc]
          have hA_sep : ∀ f, DoisSeparado (A f) := fun f =>
            separacao_esq f (T.topI s) m _ (doisSeparado_zero_d (T.hd_ge s))
          have hstep := hfc.hbwd m (by omega) (EvL (m + 1)) A hB_dep hA_dep hA_sep
          rw [← heq_set] at hstep
          have hfil_ins : SL.filter (fun i => m ≤ i) = insert m (SL.filter (fun i => m + 1 ≤ i)) := by
            ext i; simp only [SL, mem_filter, mem_insert, mem_range]
            constructor
            · rintro ⟨⟨hi1, hi2⟩, hmi⟩
              by_cases him : i = m
              · exact Or.inl him
              · exact Or.inr ⟨⟨hi1, hi2⟩, by omega⟩
            · rintro (rfl | ⟨⟨hi1, hi2⟩, hmi⟩)
              · exact ⟨⟨by omega, hmL⟩, le_refl m⟩
              · exact ⟨⟨hi1, hi2⟩, by omega⟩
          have hm_not : m ∉ SL.filter (fun i => m + 1 ≤ i) := by simp
          rw [hfil_ins, prod_insert hm_not]
          exact le_trans hstep (mul_le_mul_of_nonneg_left hprev (hfc.hρ0 m (by omega)))
        · have heq_set : EvL m = EvL (m + 1) := by
            ext ω; simp only [EvL, Set.mem_setOf_eq]
            constructor
            · intro h i hi1 hi2 hi; exact h i (by omega) hi2 hi
            · intro h i hi1 hi2 hi
              by_cases him : i = m
              · subst him; exact absurd hi hmL
              · exact h i (by omega) hi2 hi
          have hfil_eq : SL.filter (fun i => m ≤ i) = SL.filter (fun i => m + 1 ≤ i) := by
            ext i; simp only [SL, mem_filter, mem_range]
            constructor
            · rintro ⟨⟨hi1, hi2⟩, hmi⟩
              refine ⟨⟨hi1, hi2⟩, ?_⟩
              by_contra hlt
              have him : i = m := by omega
              rw [him] at hi2
              exact hmL hi2
            · rintro ⟨⟨hi1, hi2⟩, hmi⟩; exact ⟨⟨hi1, hi2⟩, by omega⟩
          rw [heq_set, hfil_eq]
          exact hprev
    have hsub : {ω | torre_atingida (fun t => X t ω) T} ⊆ EvL 0 := by
      intro ω hT i _ hi2 hi
      have hsp := Classical.choose_spec hi
      have h := (hT (Classical.choose hi)).1 (i - T.topJ (Classical.choose hi)) (by omega)
      rwa [show T.topJ (Classical.choose hi) + (i - T.topJ (Classical.choose hi)) = i by omega] at h
    have h0 := hind n (le_refl n)
    simp only [Nat.sub_self, Nat.zero_le, filter_true] at h0
    exact le_trans (measureReal_mono hsub) h0
  -- Cota para o lado direito `SR` (indução para a frente de `0` até `n`)
  have hboundR : μ.real {ω | torre_atingida (fun t => X t ω) T} ≤ ∏ i ∈ SR, ρ i := by
    let EvR : ℕ → Set Ω := fun m =>
      {ω | ∀ i, i < m → ∀ (hi : hasR i),
        let s := Classical.choose hi
        let j' := Classical.choose (Classical.choose_spec hi)
        E (fun t => X t ω) (T.topI s) j' = 0 ∨
        E (fun t => X t ω) (T.topI s) j' = T.d s}
    have hind : ∀ m, m ≤ n → μ.real (EvR m) ≤ ∏ i ∈ SR.filter (fun i => i < m), ρ i := by
      intro m
      induction m with
      | zero =>
        intro _
        have hev : EvR 0 = Set.univ := by
          ext ω; simp only [EvR, Set.mem_setOf_eq, Set.mem_univ, iff_true]; intro i hi; omega
        have hfil : SR.filter (fun i => i < 0) = ∅ := by ext i; simp
        rw [hev, hfil, prod_empty]
        simp [measureReal_def]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        by_cases hmR : hasR m
        · let s := Classical.choose hmR
          let j' := Classical.choose (Classical.choose_spec hmR)
          have hsp : T.topJ s ≤ j' ∧ j' < T.topJ s + T.topL s ∧ j' + T.topI s = m :=
            Classical.choose_spec (Classical.choose_spec hmR)
          let A : (ℕ → ℕ) → Set ℕ := fun f =>
            {v : ℕ | E (Function.update f m v) (T.topI s) j' = 0 ∨
                     E (Function.update f m v) (T.topI s) j' = T.d s}
          have heq_set : EvR (m + 1) = EvR m ∩ {ω | X m ω ∈ A (fun t => X t ω)} := by
            ext ω
            simp only [EvR, A, Set.mem_inter_iff, Set.mem_setOf_eq, Function.update_eq_self]
            constructor
            · intro h
              exact ⟨fun i hi1 hi => h i (by omega) hi, h m (Nat.lt_succ_self m) hmR⟩
            · rintro ⟨h1, h2⟩ i hi1 hi
              by_cases him : i = m
              · subst him; exact h2
              · exact h1 i (by omega) hi
          have hB_dep : ∀ ω₁ ω₂, (∀ t < m, X t ω₁ = X t ω₂) → (ω₁ ∈ EvR m ↔ ω₂ ∈ EvR m) := by
            intro ω₁ ω₂ hX
            have hloc : ∀ i, i < m → ∀ (hi : hasR i),
                E (fun t => X t ω₁) (T.topI (Classical.choose hi)) (Classical.choose (Classical.choose_spec hi)) =
                E (fun t => X t ω₂) (T.topI (Classical.choose hi)) (Classical.choose (Classical.choose_spec hi)) := by
              intro i hi1 hi
              have hsp' := Classical.choose_spec (Classical.choose_spec hi)
              exact E_local _ _ _ _ (fun t ht => hX (Classical.choose (Classical.choose_spec hi) + t) (by omega))
            simp only [EvR, Set.mem_setOf_eq]
            constructor <;> (intro h i hi1 hi; have := hloc i hi1 hi; have := h i hi1 hi; omega)
          have hA_dep : ∀ f₁ f₂, (∀ t < m, f₁ t = f₂ t) → A f₁ = A f₂ := by
            intro f₁ f₂ hf
            ext v
            simp only [A, Set.mem_setOf_eq]
            have hloc : E (Function.update f₁ m v) (T.topI s) j' = E (Function.update f₂ m v) (T.topI s) j' := by
              apply E_local
              intro t ht
              by_cases hlast : j' + t = m
              · simp [hlast]
              · simp [Function.update, hlast, hf (j' + t) (by omega)]
            rw [hloc]
          have hA_sep : ∀ f, DoisSeparado (A f) := fun f => by
            have := separacao_dir f (T.topI s) j' _ (doisSeparado_zero_d (T.hd_ge s))
            rwa [hsp.2.2] at this
          have hstep := hfc.hfwd m (by omega) (EvR m) A hB_dep hA_dep hA_sep
          rw [← heq_set] at hstep
          have hfil_ins : SR.filter (fun i => i < m + 1) = insert m (SR.filter (fun i => i < m)) := by
            ext i; simp only [SR, mem_filter, mem_insert, mem_range]
            constructor
            · rintro ⟨⟨hi1, hi2⟩, hmi⟩
              by_cases him : i = m
              · exact Or.inl him
              · exact Or.inr ⟨⟨hi1, hi2⟩, by omega⟩
            · rintro (rfl | ⟨⟨hi1, hi2⟩, hmi⟩)
              · exact ⟨⟨by omega, hmR⟩, Nat.lt_succ_self _⟩
              · exact ⟨⟨hi1, hi2⟩, by omega⟩
          have hm_not : m ∉ SR.filter (fun i => i < m) := by simp
          rw [hfil_ins, prod_insert hm_not]
          exact le_trans hstep (mul_le_mul_of_nonneg_left hprev (hfc.hρ0 m (by omega)))
        · have heq_set : EvR (m + 1) = EvR m := by
            ext ω; simp only [EvR, Set.mem_setOf_eq]
            constructor
            · intro h i hi1 hi; exact h i (by omega) hi
            · intro h i hi1 hi
              by_cases him : i = m
              · subst him; exact absurd hi hmR
              · exact h i (by omega) hi
          have hfil_eq : SR.filter (fun i => i < m + 1) = SR.filter (fun i => i < m) := by
            ext i; simp only [SR, mem_filter, mem_range]
            constructor
            · rintro ⟨⟨hi1, hi2⟩, hmi⟩
              refine ⟨⟨hi1, hi2⟩, ?_⟩
              by_contra hlt
              have him : i = m := by omega
              rw [him] at hi2
              exact hmR hi2
            · rintro ⟨⟨hi1, hi2⟩, hmi⟩; exact ⟨⟨hi1, hi2⟩, by omega⟩
          rw [heq_set, hfil_eq]
          exact hprev
    have hsub : {ω | torre_atingida (fun t => X t ω) T} ⊆ EvR n := by
      intro ω hT i _ hi
      have hsp := Classical.choose_spec (Classical.choose_spec hi)
      have h := (hT (Classical.choose hi)).1 (Classical.choose (Classical.choose_spec hi) - T.topJ (Classical.choose hi))
        (by omega)
      rwa [show T.topJ (Classical.choose hi) + (Classical.choose (Classical.choose_spec hi) - T.topJ (Classical.choose hi))
        = Classical.choose (Classical.choose_spec hi) by omega] at h
    have h0 := hind n (le_refl n)
    have hfil_all : SR.filter (fun i => i < n) = SR := by
      ext i; simp only [SR, mem_filter, mem_range]; tauto
    rw [hfil_all] at h0
    exact le_trans (measureReal_mono hsub) h0
  rcases hmin with hL | hR
  · exact le_trans hboundL hL
  · exact le_trans hboundR hR

/-- **Proposition 4.1 (geral, sem truncamento auxiliar)**: sob `FugaCondicional μ X ρ n`, para `1 ≤ D`
e `1 ≤ n`:
`μ({∀ i < n, X i ≤ D} ∩ {E X (n - 1) 0 > 1}) ≤ 2^D · (e·n/D + e)^(2D) · √(∏_{i < n} ρ i)`. -/
theorem proposicao_4_1_geral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℕ} {ρ : ℕ → ℝ} {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D)
    (hfc : FugaCondicional μ X ρ n) :
    μ.real {ω | (∀ i < n, X i ω ≤ D) ∧ 2 ≤ E (fun t => X t ω) (n - 1) 0} ≤
      2 ^ D * (Real.exp 1 * n / D + Real.exp 1) ^ (2 * D) * Real.sqrt (∏ i ∈ range n, ρ i) := by
  haveI : Finite (Torre 0 0 n D) := (contagem_torres_nat n D).1
  haveI : Fintype (Torre 0 0 n D) := Fintype.ofFinite _
  have hsub : {ω | (∀ i < n, X i ω ≤ D) ∧ 2 ≤ E (fun t => X t ω) (n - 1) 0} ⊆
      ⋃ T : Torre 0 0 n D, {ω | torre_atingida (fun t => X t ω) T} := by
    intro ω ⟨hle0, hfundo⟩
    have hle_tri := heranca_le (fun t => X t ω) 0 0 n D (fun h hh => by simpa using hle0 h hh)
    obtain ⟨T, hT, _⟩ := existe_torre_atingida (fun t => X t ω) 0 0 n D hn hle_tri (by simpa using hfundo)
    exact Set.mem_iUnion.2 ⟨T, hT⟩
  have hunion : μ.real (⋃ T : Torre 0 0 n D, {ω | torre_atingida (fun t => X t ω) T}) ≤
      ∑ T : Torre 0 0 n D, μ.real {ω | torre_atingida (fun t => X t ω) T} := by
    have heq : (⋃ T : Torre 0 0 n D, {ω | torre_atingida (fun t => X t ω) T}) =
        ⋃ T ∈ (univ : Finset (Torre 0 0 n D)), {ω | torre_atingida (fun t => X t ω) T} := by
      simp
    rw [heq]
    exact measureReal_biUnion_finset_le univ _
  have hsum_le : ∑ T : Torre 0 0 n D, μ.real {ω | torre_atingida (fun t => X t ω) T} ≤
      (Nat.card (Torre 0 0 n D) : ℝ) * Real.sqrt (∏ i ∈ range n, ρ i) := by
    calc ∑ T : Torre 0 0 n D, μ.real {ω | torre_atingida (fun t => X t ω) T}
        ≤ ∑ _T : Torre 0 0 n D, Real.sqrt (∏ i ∈ range n, ρ i) :=
          Finset.sum_le_sum (fun T _ => lema_4_3_geral hfc T)
      _ = (Fintype.card (Torre 0 0 n D) : ℝ) * Real.sqrt (∏ i ∈ range n, ρ i) := by simp
      _ = (Nat.card (Torre 0 0 n D) : ℝ) * Real.sqrt (∏ i ∈ range n, ρ i) := by
          rw [Nat.card_eq_fintype_card]
  have h1 := le_trans (measureReal_mono hsub) (le_trans hunion hsum_le)
  exact le_trans h1 (mul_le_mul_of_nonneg_right (contagem_torres_real hD) (Real.sqrt_nonneg _))

/-- Cota analítica da Proposição 4.1: para todo `ε ∈ (0, 1)`, existe `δ > 0` tal que para `D = ⌊δ n⌋`
o fator `2^D · (e·n/D + e)^(2D) · (1 - ε)^((n - i₀)/2)` é somável em `n` (decai exponencialmente). -/
lemma decaimento_exponencial (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ∀ i₀ : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ Nat.floor (δ * n) → i₀ ≤ n →
          let D := Nat.floor (δ * n)
          2 ^ D * (Real.exp 1 * n / D + Real.exp 1) ^ (2 * D) *
            Real.sqrt ((1 - ε) ^ (n - i₀)) ≤ C * r ^ n := by
  -- Como `x ↦ x * log(2 * (e/x + e)^2) → 0` quando `x → 0⁺`, escolhemos `δ` pequeno o bastante
  -- para que `δ * log(2 * (2e/δ)^2) < -(1/4) * log(1 - ε)`.
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hlog_neg : Real.log (1 - ε) < 0 := Real.log_neg h1mε_pos (by linarith)
  set α := -(Real.log (1 - ε)) / 4
  have hα_pos : 0 < α := by dsimp [α]; linarith
  -- Escolha explícita via limite `x * log (1 / x) → 0`: basta tomar `δ = min (1/2) ...`
  -- Mais direto: para todo `x > 0`, `log (2 * (2e / x + e)^2) ≤ log (18 * e^2 / x^2)` se `x ≤ 1`,
  -- e `x * log(1/x) ≤ √x` (pois `log t ≤ √t` para `t ≥ 1` — na verdade `log t ≤ 2 * √t` para `t > 0`!).
  -- Logo `x * log(18 e^2 / x^2) ≤ x * log(18 e^2) + 2 * x * (2 / √x) = x * log(18 e^2) + 4 * √x`!
  -- Basta escolher `√δ < min(1/2, α / (log(18 e^2) + 5))`!
  have hlog_le_two_sqrt : ∀ t : ℝ, 0 < t → Real.log t ≤ 2 * Real.sqrt t := by
    intro t ht
    have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)
    have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
      rw [Real.log_sqrt ht.le]; ring
    linarith
  set K := max (Real.log (18 * Real.exp 2)) 0 + 5
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set s := min (1 / 4 : ℝ) (α / (2 * K))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hα_pos (by positivity))
  have hs_le : s ≤ 1 / 4 := min_le_left _ _
  set δ := s ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos hs_pos
  have hδ_lt1 : δ < 1 := by dsimp [δ]; nlinarith
  set r := Real.exp (-α)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨δ, hδ_pos, hδ_lt1, r, hr_pos, hr_lt1, fun i₀ => ?_⟩
  refine ⟨(1 - ε) ^ (-(i₀ : ℝ) / 2), fun n hD1 hi0 => ?_⟩
  dsimp only
  set D := Nat.floor (δ * n)
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hD_le : (D : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  have hD_gt : δ * n / 2 ≤ D := by
    have h1 : δ * n < (D : ℝ) + 1 := Nat.lt_floor_add_one (δ * n)
    have h2 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    linarith
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < δ * n := lt_of_lt_of_le hD_pos hD_le
    nlinarith
  have hbase : Real.exp 1 * n / D + Real.exp 1 ≤ 3 * Real.exp 1 / δ := by
    have h1 : (n : ℝ) / D ≤ 2 / δ := by
      rw [div_le_div_iff₀ hD_pos hδ_pos]
      linarith
    have h2 : Real.exp 1 * n / D = Real.exp 1 * (n / D) := by ring
    have h3 : Real.exp 1 ≤ Real.exp 1 / δ := by
      rw [le_div_iff₀ hδ_pos]
      nlinarith [Real.exp_pos 1]
    rw [h2]
    have h4 : Real.exp 1 * (n / D) ≤ Real.exp 1 * (2 / δ) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
    linarith [show Real.exp 1 * (2 / δ) + Real.exp 1 / δ = 3 * Real.exp 1 / δ by ring]
  have hcomb : 2 ^ D * (Real.exp 1 * n / D + Real.exp 1) ^ (2 * D) ≤
      (18 * Real.exp 2 / δ ^ 2) ^ D := by
    have hpow : (Real.exp 1 * n / D + Real.exp 1) ^ (2 * D) ≤ (3 * Real.exp 1 / δ) ^ (2 * D) :=
      pow_le_pow_left₀ (by positivity) hbase (2 * D)
    have hsq : (3 * Real.exp 1 / δ) ^ (2 * D) = (9 * Real.exp 2 / δ ^ 2) ^ D := by
      rw [pow_mul]
      congr 1
      rw [div_pow, mul_pow, ← Real.exp_nat_mul]
      norm_num
    rw [hsq] at hpow
    calc 2 ^ D * (Real.exp 1 * n / D + Real.exp 1) ^ (2 * D)
        ≤ 2 ^ D * (9 * Real.exp 2 / δ ^ 2) ^ D := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 * (9 * Real.exp 2 / δ ^ 2)) ^ D := by rw [← mul_pow]
      _ = (18 * Real.exp 2 / δ ^ 2) ^ D := by ring_nf
  have hlog_comb : Real.log (18 * Real.exp 2 / δ ^ 2) ≤ K / s := by
    have hpos1 : (0 : ℝ) < 18 * Real.exp 2 := by positivity
    have hpos2 : (0 : ℝ) < δ ^ 2 := by positivity
    rw [Real.log_div hpos1.ne' hpos2.ne', Real.log_pow]
    have hlog_inv : -Real.log δ = Real.log (1 / δ) := by
      rw [one_div, Real.log_inv]
    have h1 : Real.log (1 / δ) ≤ 2 * Real.sqrt (1 / δ) := hlog_le_two_sqrt (1 / δ) (by positivity)
    have hsq_inv : Real.sqrt (1 / δ) = 1 / s := by
      rw [one_div, Real.sqrt_inv, show δ = s ^ 2 from rfl, Real.sqrt_sq hs_pos.le, one_div]
    rw [hsq_inv] at h1
    have hleK : Real.log (18 * Real.exp 2) ≤ max (Real.log (18 * Real.exp 2)) 0 := le_max_left _ _
    have hle1 : max (Real.log (18 * Real.exp 2)) 0 ≤ max (Real.log (18 * Real.exp 2)) 0 / s := by
      rw [le_div_iff₀ hs_pos]
      have : 0 ≤ max (Real.log (18 * Real.exp 2)) 0 := le_max_right _ _
      nlinarith
    have h_eq : K / s = max (Real.log (18 * Real.exp 2)) 0 / s + 5 / s := by dsimp [K]; ring
    have h45 : 2 * (2 * (1 / s)) ≤ 5 / s := by
      have : 0 < 1 / s := one_div_pos.2 hs_pos
      linarith [show 5 / s = 5 * (1 / s) by ring]
    push_cast
    linarith
  have hD_log : (D : ℝ) * Real.log (18 * Real.exp 2 / δ ^ 2) ≤ α * n := by
    have h1 : (D : ℝ) * Real.log (18 * Real.exp 2 / δ ^ 2) ≤ (δ * n) * (K / s) := by
      have hnonneg : 0 ≤ Real.log (18 * Real.exp 2 / δ ^ 2) := by
        apply Real.log_nonneg
        have : δ ^ 2 ≤ 1 := by nlinarith
        have : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        rw [le_div_iff₀ (by positivity)]; nlinarith
      exact mul_le_mul hD_le hlog_comb hnonneg (by positivity)
    have h2 : (δ * n) * (K / s) = (s * K) * n := by
      dsimp [δ]; field_simp [hs_pos.ne']
    have hsK : s * K ≤ α := by
      have hs2 : s ≤ α / (2 * K) := min_le_right _ _
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).1 hs2
      linarith
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hsK hn_pos.le)
  have hexp_comb : (18 * Real.exp 2 / δ ^ 2) ^ D ≤ Real.exp (α * n) := by
    rw [← Real.exp_log (show (0 : ℝ) < (18 * Real.exp 2 / δ ^ 2) ^ D by positivity), Real.log_pow]
    exact Real.exp_le_exp.2 hD_log
  have hsqrt_eq : Real.sqrt ((1 - ε) ^ (n - i₀)) =
      (1 - ε) ^ (-(i₀ : ℝ) / 2) * Real.exp (-2 * α * n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1mε_pos.le]
    have hsub_cast : ((n - i₀ : ℕ) : ℝ) = (n : ℝ) - (i₀ : ℝ) := Nat.cast_sub hi0
    rw [hsub_cast]
    have hsplit : ((n : ℝ) - (i₀ : ℝ)) * (1 / 2 : ℝ) = (-(i₀ : ℝ) / 2) + (n : ℝ) / 2 := by ring
    rw [hsplit, Real.rpow_add h1mε_pos]
    congr 1
    rw [Real.rpow_def_of_pos h1mε_pos]
    congr 1
    dsimp [α]; ring
  have hfinal : Real.exp (α * n) * Real.exp (-2 * α * n) = r ^ n := by
    rw [← Real.exp_add, show α * n + -2 * α * n = (n : ℝ) * (-α) by ring, Real.exp_nat_mul]
  calc 2 ^ D * (Real.exp 1 * n / D + Real.exp 1) ^ (2 * D) * Real.sqrt ((1 - ε) ^ (n - i₀))
      ≤ (18 * Real.exp 2 / δ ^ 2) ^ D * Real.sqrt ((1 - ε) ^ (n - i₀)) :=
        mul_le_mul_of_nonneg_right hcomb (Real.sqrt_nonneg _)
    _ ≤ Real.exp (α * n) * Real.sqrt ((1 - ε) ^ (n - i₀)) :=
        mul_le_mul_of_nonneg_right hexp_comb (Real.sqrt_nonneg _)
    _ = (1 - ε) ^ (-(i₀ : ℝ) / 2) * (Real.exp (α * n) * Real.exp (-2 * α * n)) := by
        rw [hsqrt_eq]; ring
    _ = (1 - ε) ^ (-(i₀ : ℝ) / 2) * r ^ n := by rw [hfinal]

lemma tsum_measure_ne_top_of_eventually_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (B : ℕ → Set Ω) (C r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N1 : ℕ)
    (hB : ∀ n ≥ N1, μ.real (B n) ≤ C * r ^ n) : (∑' n, μ (B n)) ≠ ⊤ := by
  have hgeom : Summable (fun n => C * r ^ n) := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hsumm : Summable (fun n => μ.real (B n)) := by
    rw [← summable_nat_add_iff N1]
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun k => hB (k + N1) (by omega)) ((summable_nat_add_iff N1).2 hgeom)
  have hts : ENNReal.ofReal (∑' n, μ.real (B n)) = ∑' n, μ (B n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsumm]
    exact tsum_congr (fun n => ofReal_measureReal (measure_ne_top μ (B n)))
  rw [← hts]
  exact ENNReal.ofReal_ne_top

/-- **Theorem 1.3 (geral, para sequências com fuga condicional 2-separada — cobre i.i.d. e cadeias de
Markov reversíveis)**: para todo `ε ∈ (0, 1)`, existe `δ > 0` tal que se `X n ≤ δ n` eventualmente q.c.
e `X` satisfaz `FugaCondicional` com `ρ i ≤ 1 - ε` para `i ≥ i₀`, então quase certamente
`E (fun t => X t ω) (n - 1) 0 ≤ 1` para todo `n` suficientemente grande. -/
theorem teorema_1_3_geral (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (X : ℕ → Ω → ℕ) (i₀ : ℕ),
        (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (X n ω : ℝ) ≤ δ * n) →
        (∀ n, FugaCondicional μ X (fun i => if i < i₀ then 1 else 1 - ε) n) →
        ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, E (fun t => X t ω) (n - 1) 0 ≤ 1 := by
  obtain ⟨δ, hδ0, hδ1, r, hr0, hr1, hdec⟩ := decaimento_exponencial ε hε0 hε1
  refine ⟨δ / 2, by linarith, ?_⟩
  intro Ω _ μ _ X i₀ hae hfc
  -- Define os eventos ruins `B n := {∀ i < n, X i ≤ ⌊δ n⌋} ∩ {E X (n - 1) 0 ≥ 2}`
  let B : ℕ → Set Ω := fun n =>
    {ω | (∀ i < n, X i ω ≤ Nat.floor (δ * n)) ∧ 2 ≤ E (fun t => X t ω) (n - 1) 0}
  obtain ⟨C, hC⟩ := hdec i₀
  have hC_nn : 0 ≤ C := by
    have hN : ∃ N : ℕ, 1 ≤ Nat.floor (δ * N) ∧ i₀ ≤ N := by
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
      refine ⟨max M i₀, ?_, le_max_right _ _⟩
      rw [Nat.one_le_floor_iff]
      have h1 : (1 : ℝ) < (M : ℝ) * δ := (div_lt_iff₀ hδ0).1 hM
      have h2 : (M : ℝ) ≤ (max M i₀ : ℕ) := by exact_mod_cast le_max_left M i₀
      nlinarith
    obtain ⟨N, hN1, hN2⟩ := hN
    have := hC N hN1 hN2
    have hpos : (0 : ℝ) < r ^ N := pow_pos hr0 N
    have hnn : 0 ≤ 2 ^ Nat.floor (δ * N) *
        (Real.exp 1 * N / Nat.floor (δ * N) + Real.exp 1) ^ (2 * Nat.floor (δ * N)) *
        Real.sqrt ((1 - ε) ^ (N - i₀)) := by positivity
    nlinarith
  -- Cota `μ (B n)` para `n` grande, provando `∑' n, μ (B n) < ∞`
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  set N1 := max (max N₀ i₀) 1
  have hB_bound : ∀ n ≥ N1, μ.real (B n) ≤ C * r ^ n := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hni0 : i₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hD1 : 1 ≤ Nat.floor (δ * n) := by
      rw [Nat.one_le_floor_iff]
      have h1 : (1 : ℝ) < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ0).1 hN₀
      have h2 : (N₀ : ℝ) ≤ n := by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      nlinarith
    have hp := proposicao_4_1_geral hn1 hD1 (hfc n)
    have hprod_eq : ∏ i ∈ range n, (if i < i₀ then (1 : ℝ) else 1 - ε) = (1 - ε) ^ (n - i₀) := by
      have hsplit : range n = range i₀ ∪ (range n \ range i₀) := by
        ext i; simp only [mem_union, Finset.mem_sdiff, mem_range]; omega
      rw [hsplit, prod_union disjoint_sdiff_self_right]
      have h1 : ∏ i ∈ range i₀, (if i < i₀ then (1 : ℝ) else 1 - ε) = 1 := by
        apply Finset.prod_eq_one; intro i hi; rw [if_pos (mem_range.1 hi)]
      have h2 : ∏ i ∈ range n \ range i₀, (if i < i₀ then (1 : ℝ) else 1 - ε) = (1 - ε) ^ (n - i₀) := by
        have hcongr : ∏ i ∈ range n \ range i₀, (if i < i₀ then (1 : ℝ) else 1 - ε) =
            ∏ _i ∈ range n \ range i₀, (1 - ε) := by
          apply Finset.prod_congr rfl; intro i hi
          rw [if_neg]; intro hlt; exact (Finset.mem_sdiff.1 hi).2 (mem_range.2 hlt)
        rw [hcongr, prod_const, Finset.card_sdiff, Finset.inter_eq_left.2 (range_mono hni0),
          card_range, card_range]
      rw [h1, one_mul, h2]
    rw [hprod_eq] at hp
    exact le_trans hp (hC n hD1 hni0)
  have htsum_ne_top : (∑' n, μ (B n)) ≠ ⊤ :=
    tsum_measure_ne_top_of_eventually_le B C r hr0.le hr1 N1 hB_bound
  -- Primeiro lema de Borel–Cantelli: `μ (limsup B atTop) = 0`, logo q.c. `∀ᶠ n, ω ∉ B n`
  have hbc : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ B n := by
    have h0 : μ (limsup B atTop) = 0 := measure_limsup_atTop_eq_zero htsum_ne_top
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro ω hω
    simp only [Set.mem_setOf_eq, not_eventually, Classical.not_not] at hω
    exact mem_limsup_iff_frequently_mem.2 hω
  -- Junta com `X n ≤ (δ/2) * n` eventualmente ⇒ `∀ i < n, X i ≤ ⌊δ n⌋` para `n` grande
  filter_upwards [hae, hbc] with ω hgrow hnotB
  rw [eventually_atTop] at hgrow hnotB ⊢
  obtain ⟨M₁, hM₁⟩ := hgrow
  obtain ⟨M₂, hM₂⟩ := hnotB
  set K₀ := (range M₁).sup (fun i => X i ω)
  obtain ⟨M₃, hM₃⟩ := exists_nat_gt ((K₀ + 1 : ℝ) / δ)
  obtain ⟨M₄, hM₄⟩ := exists_nat_gt (2 / δ)
  refine ⟨max (max M₁ M₂) (max M₃ M₄), fun n hn => ?_⟩
  have hnB := hM₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hall_le : ∀ i < n, X i ω ≤ Nat.floor (δ * n) := by
    intro i hi
    apply Nat.le_floor
    by_cases hi1 : i < M₁
    · have hleK : X i ω ≤ K₀ := Finset.le_sup (f := fun j => X j ω) (mem_range.2 hi1)
      have h1 : (K₀ + 1 : ℝ) < (M₃ : ℝ) * δ := (div_lt_iff₀ hδ0).1 hM₃
      have h2 : (M₃ : ℝ) ≤ n := by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have h3 : (X i ω : ℝ) ≤ K₀ := by exact_mod_cast hleK
      have h4 : (M₃ : ℝ) * δ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right h2 hδ0.le
      linarith
    · have hle_half : (X i ω : ℝ) ≤ (δ / 2) * (i : ℝ) := hM₁ i (by omega)
      have hi_le_n : (i : ℝ) ≤ n := by exact_mod_cast hi.le
      have hmul : (δ / 2) * (i : ℝ) ≤ (δ / 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hi_le_n (by linarith)
      have hhalf : (δ / 2) * (n : ℝ) ≤ δ * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
      exact le_trans hle_half (le_trans hmul hhalf)
  by_contra hgt
  exact hnB ⟨hall_le, by omega⟩

end GilbreathCHT

#print axioms GilbreathCHT.lema_4_4_altura
#print axioms GilbreathCHT.contagem_torres_nat
#print axioms GilbreathCHT.contagem_torres_real
#print axioms GilbreathCHT.lema_4_3_geral
#print axioms GilbreathCHT.proposicao_4_1_geral
#print axioms GilbreathCHT.teorema_1_3_geral

