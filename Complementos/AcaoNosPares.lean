/-
AcaoNosPares.lean — 06/12/2026

Objetivo: expressar em Lean, de forma clara e sem tautologia, a estrutura seguinte
(o grupo da unidade agindo nos pares: mesma abertura, pontos de início diferentes).

`A` é um anel comutativo em que 2 é invertível (por exemplo, os inteiros módulo um ímpar).

Definições do arquivo:
* `Par A`      : dois elementos `a`, `b` do grupo da unidade de `A` cuja diferença também é unidade.
* a ação       : `u • (a, b) = (u * a, u * b)`.
* `k p`        : `(b − a) * ⅟2`.
* `abertura p` : `b / a`, no grupo da unidade.
* `Minimo A`   : os pares com `k = 1`.

Teoremas do arquivo:
* `operacao`              : `((a + b) * ⅟2) ^ 2 − a * b = k ^ 2`.
* `k_smul`                : `k (u • p) = u * k p`.
* `acao_livre`            : `u • p = p → u = 1`.
* `um_inicio_por_orbita`  : para todo par `p` existe um único `u` com `k (u • p) = 1`.
* `abertura_smul`         : `abertura (u • p) = abertura p`.
* `abertura_completa`     : `abertura p = abertura q ↔ ∃ u, u • p = q`.
* `decomposicao`          : `Par A ≃ Aˣ × Minimo A` (cada par é, de um só modo, uma unidade vezes um par de mínimo).
* `contagem`              : `Nat.card (Par A) = Nat.card Aˣ * Nat.card (Minimo A)`.

Compila sozinho, na raiz do projeto: `lake env lean Complementos/AcaoNosPares.lean`; zero `sorry`.
-/
import Mathlib.Tactic
import Mathlib.Algebra.Ring.Invertible
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace AcaoNosPares

/-- dois elementos do grupo da unidade cuja diferença também é unidade -/
@[ext]
structure Par (A : Type*) [CommRing A] where
  a : Aˣ
  b : Aˣ
  dif : IsUnit ((b : A) - (a : A))

variable {A : Type*} [CommRing A]

instance : SMul Aˣ (Par A) :=
  ⟨fun u p => ⟨u * p.a, u * p.b, by
    rw [Units.val_mul, Units.val_mul, ← mul_sub]
    exact u.isUnit.mul p.dif⟩⟩

@[simp] theorem smul_a (u : Aˣ) (p : Par A) : (u • p).a = u * p.a := rfl

@[simp] theorem smul_b (u : Aˣ) (p : Par A) : (u • p).b = u * p.b := rfl

instance : MulAction Aˣ (Par A) where
  one_smul p := by ext <;> simp
  mul_smul u v p := by ext <;> simp [mul_assoc]

/-- **a ação é livre**: só o 1 deixa um par parado -/
theorem acao_livre (u : Aˣ) (p : Par A) (h : u • p = p) : u = 1 := by
  have h1 : u * p.a = p.a := congrArg Par.a h
  exact mul_right_cancel (h1.trans (one_mul _).symm)

/-- a abertura do par: `b / a` no grupo da unidade -/
def abertura (p : Par A) : Aˣ := p.b / p.a

/-- **a ação não muda a abertura** -/
theorem abertura_smul (u : Aˣ) (p : Par A) : abertura (u • p) = abertura p :=
  mul_div_mul_left_eq_div p.b p.a u

/-- **a abertura decide a órbita** -/
theorem abertura_completa (p q : Par A) : abertura p = abertura q ↔ ∃ u : Aˣ, u • p = q := by
  constructor
  · intro h
    refine ⟨q.a / p.a, Par.ext ?_ ?_⟩
    · show q.a / p.a * p.a = q.a
      exact div_mul_cancel _ _
    · show q.a / p.a * p.b = q.b
      have hb : q.b = p.b / p.a * q.a := by
        have h' : q.b / q.a = p.b / p.a := h.symm
        exact div_eq_iff_eq_mul.1 h'
      rw [hb]
      simp only [div_eq_mul_inv]
      ac_rfl
  · rintro ⟨u, rfl⟩
    exact (abertura_smul u p).symm

variable [Invertible (2 : A)]

/-- a razão `k` do par -/
def k (p : Par A) : A := ((p.b : A) - (p.a : A)) * ⅟2

theorem k_isUnit (p : Par A) : IsUnit (k p) := p.dif.mul (isUnit_of_invertible (⅟(2 : A)))

/-- a operação ponto a ponto, no anel: quadrado da meia soma, menos o produto, é `k²` -/
theorem operacao (p : Par A) : (((p.a : A) + (p.b : A)) * ⅟2) ^ 2 - (p.a : A) * (p.b : A) = k p ^ 2 := by
  have h : (2 : A) * ⅟2 = 1 := mul_invOf_self 2
  unfold k
  linear_combination ((p.a : A) * (p.b : A) * (2 * ⅟2 + 1)) * h

/-- **a operação acompanha a ação** -/
theorem k_smul (u : Aˣ) (p : Par A) : k (u • p) = (u : A) * k p := by
  unfold k
  rw [smul_a, smul_b, Units.val_mul, Units.val_mul]
  ring

/-- **em cada órbita, um único ponto de início dá `k = 1`** -/
theorem um_inicio_por_orbita (p : Par A) : ∃! u : Aˣ, k (u • p) = 1 := by
  refine ⟨(k_isUnit p).unit⁻¹, ?_, ?_⟩
  · show k ((k_isUnit p).unit⁻¹ • p) = 1
    rw [k_smul]
    exact (k_isUnit p).val_inv_mul
  · intro u hu
    rw [k_smul] at hu
    have h0 : (((k_isUnit p).unit⁻¹ : Aˣ) : A) * k p = 1 := (k_isUnit p).val_inv_mul
    exact Units.ext ((k_isUnit p).mul_left_inj.1 (hu.trans h0.symm))

/-- os pares de mínimo -/
def Minimo (A : Type*) [CommRing A] [Invertible (2 : A)] := {p : Par A // k p = 1}

theorem unidade_de_k_smul (u : Aˣ) (m : Minimo A) : (k_isUnit (u • m.1)).unit = u := by
  apply Units.ext
  show k (u • m.1) = (u : A)
  rw [k_smul, m.2, mul_one]

/-- **cada par é, de um só modo, uma unidade vezes um par de mínimo** -/
noncomputable def decomposicao : Par A ≃ Aˣ × Minimo A where
  toFun p := ((k_isUnit p).unit, ⟨(k_isUnit p).unit⁻¹ • p, by
    rw [k_smul]
    exact (k_isUnit p).val_inv_mul⟩)
  invFun w := w.1 • w.2.1
  left_inv p := by
    show (k_isUnit p).unit • ((k_isUnit p).unit⁻¹ • p) = p
    rw [smul_smul, mul_inv_cancel, one_smul]
  right_inv w := by
    obtain ⟨u, m⟩ := w
    refine Prod.ext (unidade_de_k_smul u m) (Subtype.ext ?_)
    show (k_isUnit (u • m.1)).unit⁻¹ • (u • m.1) = m.1
    rw [unidade_de_k_smul u m, smul_smul, inv_mul_cancel, one_smul]

/-- a contagem: pares = unidades × pares de mínimo -/
theorem contagem : Nat.card (Par A) = Nat.card Aˣ * Nat.card (Minimo A) := by
  rw [Nat.card_congr (decomposicao (A := A)), Nat.card_prod]

end AcaoNosPares

#print axioms AcaoNosPares.acao_livre
#print axioms AcaoNosPares.um_inicio_por_orbita
#print axioms AcaoNosPares.abertura_completa
#print axioms AcaoNosPares.decomposicao
#print axioms AcaoNosPares.contagem
