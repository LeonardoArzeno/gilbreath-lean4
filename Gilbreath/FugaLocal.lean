/-
FugaLocal.lean — local escape for the wheel model (extension of Arzeno's formalization of
Chase–Hunter–Tao, arXiv:2607.08712).

The periodic escape bound `fuga_periodica` averages over a whole wheel period and gives
`P(H ∈ A) ≤ 1 - (t/φ)(1 - p)^φ`, which degenerates once `p·φ(M) ≫ 1`. Escape only needs one
twin pair of units close to the current position:

* `fuga_local`        : if `f (k₀ + 1) = f k₀ + 1`, then `P(f(K) ∈ A) ≤ 1 - p (1 - p)^(k₀ + 1)` for every
                        2-separated `A`, `K ~ Geom(p)`.
* `fuga_local_G`      : the same with `k₀ ≤ G` replaced by the exponent `G + 1`.
* `exp_neg_one_le_pow`: `p (n + 1) ≤ 1 → exp(-1) ≤ (1 - p)^n`.
* `fuga_local_e`      : if moreover `p (G + 2) ≤ 1`, then `P(f(K) ∈ A) ≤ 1 - p·exp(-1)`.
* `exp_neg_le_pow`    : `exp(-n p / (1 - p)) ≤ (1 - p)^n` for `p < 1`.
* `JanelaGemea M G`   : every window of `G + 1` consecutive unit indices contains a twin start `Qm`.
* `janela_phi`, `G2`, `janela_G2` : such a window length exists (`G = φ - 1`); `G2 M` is the least one.
* `fuga_frente_local`, `fuga_tras_local` : forward / backward wheel escape `≤ 1 - p (1 - p)^(G + 1)`
                        under `JanelaGemea M G` — no factor `(1 - p)^φ`.
* `fuga_frente_local_e`, `fuga_tras_local_e` : `≤ 1 - p·exp(-1)` when `p (G + 2) ≤ 1`.
* `LacunaMax M J`, `lacuna_M`, `Jac`, `lacuna_Jac`, `Jac_le`, `H_le_of_lacuna` : caps on the gap between
                        consecutive units (`Jac M` = Jacobsthal's function) and `2 H(c, k) ≤ J (k + 1)`.
-/
import Gilbreath.CramerGranville

namespace GilbreathCHT

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## 1. Abstract local escape -/

/-- **Local escape.** If `f` increases by exactly one at `k₀`, a 2-separated set misses `f k₀` or
`f (k₀ + 1)`, so the geometric law puts mass at least `p (1 - p)^(k₀ + 1)` outside `{k | f k ∈ A}`. -/
theorem fuga_local (p : unitInterval) (hp : p ≠ 0) (f : ℕ → ℕ) (A : Set ℕ) (hA : DoisSeparado A)
    (k₀ : ℕ) (hk : f (k₀ + 1) = f k₀ + 1) :
    (geometricMeasure p).real {k | f k ∈ A} ≤ 1 - (p : ℝ) * (1 - (p : ℝ)) ^ (k₀ + 1) := by
  classical
  set w : ℕ → ℝ := fun k => (1 - (p : ℝ)) ^ k * p with hw
  have hp0 := unit_pos hp
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hs : Summable w := geom_summable p hp
  have hw_nn : ∀ k, 0 ≤ w k := fun k => geometricMeasure_nonneg p k
  set A' : Set ℕ := {k | f k ∈ A} with hA'
  rw [geom_compl p hp A']
  obtain ⟨m, hmA, hm⟩ : ∃ m, m ∈ A'ᶜ ∧ w (k₀ + 1) ≤ w m := by
    by_cases h : f k₀ ∈ A
    · refine ⟨k₀ + 1, ?_, le_rfl⟩
      show f (k₀ + 1) ∉ A
      rw [hk]
      exact fun h' => hA (f k₀) ⟨h, h'⟩
    · refine ⟨k₀, h, ?_⟩
      have hx : 0 ≤ (1 - (p : ℝ)) ^ k₀ * p := mul_nonneg (pow_nonneg (by linarith) _) hp0.le
      simp only [hw, pow_succ]
      nlinarith [mul_nonneg hx hp0.le]
  have hle : w m ≤ ∑' k, A'ᶜ.indicator w k := by
    have h1 : A'ᶜ.indicator w m = w m := Set.indicator_of_mem hmA w
    rw [← h1]
    exact (hs.indicator A'ᶜ).le_tsum m (fun j _ => Set.indicator_nonneg (fun i _ => hw_nn i) j)
  have hw1 : w (k₀ + 1) = (p : ℝ) * (1 - (p : ℝ)) ^ (k₀ + 1) := by simp only [hw]; ring
  linarith

/-- Local escape with a uniform offset bound `k₀ ≤ G`. -/
theorem fuga_local_G (p : unitInterval) (hp : p ≠ 0) (f : ℕ → ℕ) (A : Set ℕ) (hA : DoisSeparado A)
    (G k₀ : ℕ) (hk₀ : k₀ ≤ G) (hk : f (k₀ + 1) = f k₀ + 1) :
    (geometricMeasure p).real {k | f k ∈ A} ≤ 1 - (p : ℝ) * (1 - (p : ℝ)) ^ (G + 1) := by
  have h := fuga_local p hp f A hA k₀ hk
  have hp0 := unit_pos hp
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hpow : (1 - (p : ℝ)) ^ (G + 1) ≤ (1 - (p : ℝ)) ^ (k₀ + 1) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  nlinarith

/-- `(1 - p)^n ≥ exp(-1)` as soon as `p (n + 1) ≤ 1`. -/
lemma exp_neg_one_le_pow (p : ℝ) (n : ℕ) (h : p * (n + 1) ≤ 1) :
    Real.exp (-1) ≤ (1 - p) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < 1 - p := by nlinarith
  set q := 1 - p with hqdef
  -- `exp(-p/q) ≤ q`, from `p/q + 1 ≤ exp(p/q)` and `p/q + 1 = 1/q`
  have hkey : Real.exp (-(p / q)) ≤ q := by
    have h1 := Real.add_one_le_exp (p / q)
    have h2 : p / q + 1 = 1 / q := by field_simp; ring
    rw [h2] at h1
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) hq]
    simpa [one_div] using h1
  have hpow : Real.exp (-(p / q)) ^ n ≤ q ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le hkey n
  rw [← Real.exp_nat_mul] at hpow
  have hexp : -1 ≤ (n : ℝ) * -(p / q) := by
    have h3 : (n : ℝ) * p ≤ q := by nlinarith
    have h4 : (n : ℝ) * (p / q) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hq]; exact h3
    linarith
  exact le_trans (Real.exp_le_exp.mpr hexp) hpow

/-- `(1 - p)^n ≥ exp(-n p / (1 - p))` for `p < 1` (no smallness assumption on `n p`). -/
lemma exp_neg_le_pow (p : ℝ) (hp : p < 1) (n : ℕ) :
    Real.exp (-((n : ℝ) * (p / (1 - p)))) ≤ (1 - p) ^ n := by
  have hq : 0 < 1 - p := by linarith
  set q := 1 - p with hqdef
  have hkey : Real.exp (-(p / q)) ≤ q := by
    have h1 := Real.add_one_le_exp (p / q)
    have h2 : p / q + 1 = 1 / q := by field_simp; ring
    rw [h2] at h1
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) hq]
    simpa [one_div] using h1
  have hpow : Real.exp (-(p / q)) ^ n ≤ q ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le hkey n
  rw [← Real.exp_nat_mul] at hpow
  have heq : (n : ℝ) * -(p / q) = -((n : ℝ) * (p / q)) := by ring
  rw [heq] at hpow
  exact hpow

/-- Local escape in the regime `p (G + 2) ≤ 1`: the escape probability is at least `p / e`. -/
theorem fuga_local_e (p : unitInterval) (hp : p ≠ 0) (f : ℕ → ℕ) (A : Set ℕ) (hA : DoisSeparado A)
    (G k₀ : ℕ) (hk₀ : k₀ ≤ G) (hk : f (k₀ + 1) = f k₀ + 1) (hpG : (p : ℝ) * (G + 2) ≤ 1) :
    (geometricMeasure p).real {k | f k ∈ A} ≤ 1 - (p : ℝ) * Real.exp (-1) := by
  have h := fuga_local_G p hp f A hA G k₀ hk₀ hk
  have hp0 := unit_pos hp
  have he : Real.exp (-1) ≤ (1 - (p : ℝ)) ^ (G + 1) :=
    exp_neg_one_le_pow p (G + 1) (by push_cast; linarith)
  nlinarith

/-! ## 2. Twin windows on the wheel -/

section Roda

variable (M : ℕ)

/-- Every window of `G + 1` consecutive unit indices `x + 1, …, x + G + 1` contains a twin start. -/
def JanelaGemea (G : ℕ) : Prop := ∀ x : ℕ, ∃ k ≤ G, Qm M (x + k + 1)

/-- Windows of length `φ` always work (there is a twin start in every period). -/
theorem janela_phi [NeZero M] (h2 : 2 ∣ M) : JanelaGemea M (phi M - 1) := by
  classical
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hφ := phi_pos M hM
  have ht := tRoda_pos M hM h2
  unfold tRoda at ht
  rw [Nat.count_eq_card_filter_range, Finset.card_pos] at ht
  obtain ⟨y, hy⟩ := ht
  rw [Finset.mem_filter, Finset.mem_range] at hy
  intro x
  set k := ((y : ZMod (phi M)) - ((x + 1 : ℕ) : ZMod (phi M))).val with hk
  refine ⟨k, ?_, ?_⟩
  · have := ZMod.val_lt ((y : ZMod (phi M)) - ((x + 1 : ℕ) : ZMod (phi M)))
    omega
  · rw [Q_mod M hM]
    have hcast : ((x + k + 1 : ℕ) : ZMod (phi M)) = (y : ZMod (phi M)) := by
      have hkc : ((k : ℕ) : ZMod (phi M)) = (y : ZMod (phi M)) - ((x + 1 : ℕ) : ZMod (phi M)) :=
        ZMod.natCast_zmod_val _
      rw [show x + k + 1 = (x + 1) + k by ring, Nat.cast_add, hkc]
      ring
    have hmod : (x + k + 1) % phi M = y := by
      rw [← ZMod.val_natCast, hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hy.1]
    rw [hmod]
    exact hy.2

/-- `G2 M`: the least window length (in unit indices) that always contains a twin start. -/
noncomputable def G2 : ℕ := sInf {G | JanelaGemea M G}

theorem janela_G2 [NeZero M] (h2 : 2 ∣ M) : JanelaGemea M (G2 M) := by
  unfold G2
  exact Nat.sInf_mem (s := {G | JanelaGemea M G}) ⟨_, janela_phi M h2⟩

theorem G2_le_phi [NeZero M] (h2 : 2 ∣ M) : G2 M ≤ phi M - 1 := by
  unfold G2
  exact Nat.sInf_le (s := {G | JanelaGemea M G}) (janela_phi M h2)

/-- Windows are monotone in `G`. -/
theorem janela_mono {G G' : ℕ} (h : G ≤ G') (hG : JanelaGemea M G) : JanelaGemea M G' := by
  intro x
  obtain ⟨k, hk, hq⟩ := hG x
  exact ⟨k, le_trans hk h, hq⟩

/-! ## 3. Local escape on the wheel, forward and backward -/

variable [NeZero M]

/-- **Forward local escape on the wheel.** -/
theorem fuga_frente_local (h2 : 2 ∣ M) (p : unitInterval) (hp : p ≠ 0) (G : ℕ)
    (hG : JanelaGemea M G) (c : ZMod (phi M)) (A : Set ℕ) (hA : DoisSeparado A) :
    (geometricMeasure p).real {k | H M c k ∈ A} ≤ 1 - (p : ℝ) * (1 - (p : ℝ)) ^ (G + 1) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨k₀, hk₀, hq⟩ := hG c.val
  apply fuga_local_G p hp (H M c) A hA G k₀ hk₀
  have hq' : g M (c.val + k₀ + 1 + 1) = g M (c.val + k₀ + 1) + 2 := hq
  have hge := g_ge M hM h2 c.val k₀
  unfold H
  rw [show c.val + (k₀ + 1) + 1 = c.val + k₀ + 1 + 1 by ring, hq']
  omega

/-- **Backward local escape on the wheel**: the gap ending at the unit of index `c`. -/
theorem fuga_tras_local (h2 : 2 ∣ M) (p : unitInterval) (hp : p ≠ 0) (G : ℕ)
    (hG : JanelaGemea M G) (c : ZMod (phi M)) (A : Set ℕ) (hA : DoisSeparado A) :
    (geometricMeasure p).real {v | H M (c - ((v + 1 : ℕ) : ZMod (phi M))) v ∈ A} ≤
      1 - (p : ℝ) * (1 - (p : ℝ)) ^ (G + 1) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  -- a twin start at index `c - 2 - v₀` with `v₀ ≤ G`, from the window starting at `c - (G + 3)`
  set x := (c - ((G + 3 : ℕ) : ZMod (phi M))).val with hx
  obtain ⟨k, hkG, hq⟩ := hG x
  set v₀ := G - k with hv₀
  have hxc : ((x : ℕ) : ZMod (phi M)) = c - ((G + 3 : ℕ) : ZMod (phi M)) := ZMod.natCast_zmod_val _
  have hQ : Qm M (c - 2 - (v₀ : ZMod (phi M))).val := by
    have hc : c - 2 - ((v₀ : ℕ) : ZMod (phi M)) = ((x + k + 1 : ℕ) : ZMod (phi M)) := by
      rw [hv₀, Nat.cast_sub hkG]
      push_cast
      rw [hxc]
      push_cast
      ring
    rw [hc, ZMod.val_natCast, ← Q_mod M hM]
    exact hq
  apply fuga_local_G p hp (fun v => H M (c - ((v + 1 : ℕ) : ZMod (phi M))) v) A hA G v₀ (by omega)
  -- same index bookkeeping as in `fuga_tras`
  set y := (c - 2 - (v₀ : ZMod (phi M))).val with hy
  have hyc : ((y : ℕ) : ZMod (phi M)) = c - 2 - (v₀ : ZMod (phi M)) := ZMod.natCast_zmod_val _
  have e1 : c - ((v₀ + 1 + 1 : ℕ) : ZMod (phi M)) = ((y : ℕ) : ZMod (phi M)) := by
    rw [hyc]; push_cast; ring
  have e2 : c - ((v₀ + 1 : ℕ) : ZMod (phi M)) = ((y + 1 : ℕ) : ZMod (phi M)) := by
    push_cast; rw [hyc]; ring
  show H M (c - ((v₀ + 1 + 1 : ℕ) : ZMod (phi M))) (v₀ + 1) =
    H M (c - ((v₀ + 1 : ℕ) : ZMod (phi M))) v₀ + 1
  rw [e1, e2, H_nat, H_nat]
  have hq' : g M (y + 1) = g M y + 2 := hQ
  have hge := g_ge M hM h2 (y + 1) v₀
  rw [show y + (v₀ + 1) + 1 = y + 1 + v₀ + 1 by ring]
  omega

/-- Forward local escape, `p (G + 2) ≤ 1` regime: escape at least `p / e`. -/
theorem fuga_frente_local_e (h2 : 2 ∣ M) (p : unitInterval) (hp : p ≠ 0) (G : ℕ)
    (hG : JanelaGemea M G) (hpG : (p : ℝ) * (G + 2) ≤ 1) (c : ZMod (phi M)) (A : Set ℕ)
    (hA : DoisSeparado A) :
    (geometricMeasure p).real {k | H M c k ∈ A} ≤ 1 - (p : ℝ) * Real.exp (-1) := by
  have h := fuga_frente_local M h2 p hp G hG c A hA
  have he : Real.exp (-1) ≤ (1 - (p : ℝ)) ^ (G + 1) :=
    exp_neg_one_le_pow p (G + 1) (by push_cast; linarith)
  nlinarith [unit_pos hp]

/-- Backward local escape, `p (G + 2) ≤ 1` regime: escape at least `p / e`. -/
theorem fuga_tras_local_e (h2 : 2 ∣ M) (p : unitInterval) (hp : p ≠ 0) (G : ℕ)
    (hG : JanelaGemea M G) (hpG : (p : ℝ) * (G + 2) ≤ 1) (c : ZMod (phi M)) (A : Set ℕ)
    (hA : DoisSeparado A) :
    (geometricMeasure p).real {v | H M (c - ((v + 1 : ℕ) : ZMod (phi M))) v ∈ A} ≤
      1 - (p : ℝ) * Real.exp (-1) := by
  have h := fuga_tras_local M h2 p hp G hG c A hA
  have he : Real.exp (-1) ≤ (1 - (p : ℝ)) ^ (G + 1) :=
    exp_neg_one_le_pow p (G + 1) (by push_cast; linarith)
  nlinarith [unit_pos hp]

end Roda

/-! ## 4. Unit-gap caps (Jacobsthal-type bound) -/

section Lacuna

variable (M : ℕ)

/-- Consecutive units of the wheel differ by at most `J`. -/
def LacunaMax (J : ℕ) : Prop := ∀ x : ℕ, g M (x + 1) ≤ g M x + J

/-- `J = M` always works (one unit per period at least). -/
theorem lacuna_M (hM : 0 < M) : LacunaMax M M := by
  intro x
  have hφ := phi_pos M hM
  have h1 : g M (x + 1) ≤ g M (x + phi M) := (g_strictMono M hM).monotone (by omega)
  rw [g_add_phi M hM] at h1
  exact h1

/-- `Jac M`: the least cap on the gap between consecutive units (Jacobsthal's function of `M`). -/
noncomputable def Jac : ℕ := sInf {J | LacunaMax M J}

theorem lacuna_Jac (hM : 0 < M) : LacunaMax M (Jac M) := by
  unfold Jac
  exact Nat.sInf_mem (s := {J | LacunaMax M J}) ⟨_, lacuna_M M hM⟩

theorem Jac_le (hM : 0 < M) : Jac M ≤ M := by
  unfold Jac
  exact Nat.sInf_le (s := {J | LacunaMax M J}) (lacuna_M M hM)

lemma g_add_le_of_lacuna {J : ℕ} (hJ : LacunaMax M J) (s k : ℕ) : g M (s + k) ≤ g M s + J * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hJ (s + k)
    rw [show s + (k + 1) = s + k + 1 from rfl, Nat.mul_succ]
    omega

/-- A gap cap `J` bounds the normalized gap: `2 H(c, k) ≤ J (k + 1)` (compare `H_le`, which is `J = 2M`). -/
lemma H_le_of_lacuna [NeZero M] {J : ℕ} (hJ : LacunaMax M J) (c : ZMod (phi M)) (k : ℕ) :
    2 * H M c k ≤ J * (k + 1) := by
  unfold H
  have h := g_add_le_of_lacuna M hJ c.val (k + 1)
  rw [← add_assoc] at h
  generalize J * (k + 1) = B at h ⊢
  omega

end Lacuna

end GilbreathCHT
