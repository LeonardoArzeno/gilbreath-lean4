# Gilbreath's conjecture for random models & complete-box structure — Lean 4 formalization

This project formalizes, in Lean 4 with Mathlib, the main theorems of

> Z. Chase, Z. Hunter, T. Tao, *Gilbreath's conjecture: a Cramér random model and a deterministic
> analysis*, arXiv:2607.08712v1 (2026),

and proves new results in both probabilistic and deterministic directions:
1. Gilbreath's conjecture holds almost surely for a wheel-correlated Cramér–Granville model at any fixed modulus `M` with `6 ∣ M`, for every starting residue (`CramerGranville`);
2. Gilbreath's conjecture holds almost surely for a **growing primorial wheel** `M_k = P(k+3) → ∞` (where every prime eventually divides the wheel modulus) via exact CRT fiber lifting (`RodaCrescente`);
3. A deterministic **left-edge absorption theorem** and exact structural symmetries (odd sum, palindromic preservation, two forced antipodal zeros at every positive even depth) of the wheel word `W_{P(z)}` (`AbsorcaoCaixa`);
4. Companion structural theorems on the complete box `B_N = (N, N²]` (unconditional DC asymmetry via Hölder, exact wheel constant `2 C₂`, final-band prime cofactor, and exact bilinear Chowla identity in channel `(P, P)`) (`CaixaEstrutura`).

Accompanying manuscripts:
- Paper 1 (Gilbreath): [`paper/gilbreath_cramer_granville_lean4.tex`](paper/gilbreath_cramer_granville_lean4.tex) (`.pdf`)
- Paper 2 (Oscillating signal, unit-group action & complete box `B_N`): [`paper/oscillating_signal_complete_box.tex`](paper/oscillating_signal_complete_box.tex) (`.pdf`)

## What is proved

| Result | Lean name | Module |
|---|---|---|
| Theorem 1.6 of CHT (deterministic criterion) | `GilbreathCHT.teorema_1_6` | `CriterioDeterministico` |
| Lemma 5.7 of CHT, with a repaired proof step | `monotonicidade_estrita_esq`, `monotonicidade_estrita_dir` | `CriterioDeterministico` |
| Theorem 1.3 of CHT, conditional form (forward and backward escape) | `GilbreathCHT.teorema_1_3_geral` | `ContagemTorres` |
| Theorem 1.2 of CHT (Cramér model) | `GilbreathCHT.teorema_1_2_cramer` | `CramerGranville` |
| Exact escape bound on the wheel, forward and backward | `fuga_frente`, `fuga_tras` | `CramerGranville` |
| Number of twin units per period, `t(P(z)) = ∏_{3≤p≤z} (p − 2)` | `tRoda_eq_Z`, `tRoda_primorial` | `CramerGranville` |
| **New:** Gilbreath a.s. for the fixed wheel model, every starting residue | `gilbreath_roda`, `gilbreath_roda_primorial` | `CramerGranville` |
| **New:** Gilbreath a.s. for the growing primorial wheel `M_k = P(k+3) → ∞` | `liftFibra_compat`, `medida_epoca_uniforme`, `gilbreath_roda_primorial_crescente` | `RodaCrescente` |
| Local escape on the wheel: `P(H ∈ A) ≤ 1 − p(1−p)^(G+1)` when every window of `G+1` unit indices contains a twin start | `fuga_local`, `fuga_frente_local`, `fuga_tras_local`, `G2`, `Jac` | `FugaLocal` |
| Growing wheel under `4 (G_k + 1) ≤ log²(T_k + 1)` and `J_k ≤ 2 (2 + log(T_k + 1))`; the original hypothesis is the special case `SistemaEpocas.ofLog` | `gilbreath_roda_crescente`, `gilbreath_roda_primorial_local` | `RodaCrescente` |
| **New:** Left-edge absorption theorem and `W_{P(z)}` antipodal zeros | `teorema_absorcao_borda_esquerda`, `teorema_absorcao_palavra_circular`, `ducci_zeros_antipodas_par` | `AbsorcaoCaixa` |
| **New:** Oscillating-signal DC asymmetry, `2 C₂` wheel ratio, `p > N^{2/3}` cofactor, Chowla bilinear `(P, P)` | `cancelamento_dc_implica_infinitos_minimos`, `razao_densidades_roda`, `ultima_faixa_cofator_primo`, `chowla_canal_PP_bilinear` | `CaixaEstrutura` |
| Elementary constraints on the actual prime gap array (depths ≤ 2) | `B1`–`B7`, `ponte_palavra_circular_caixa` | `TeoremaInverso`, `CortesNosPrimos` |

All 80 audited theorems in `Verificacao.lean` depend only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.
There is no `sorry` and no compiler warning.

**Not claimed.** Gilbreath's conjecture for the actual primes, the Twin Prime Conjecture, Hardy–Littlewood, and Chowla remain open. The growing-wheel theorem requires `4 (G_k + 1) ≤ log²(T_k + 1)` and `J_k ≤ 2 (2 + log(T_k + 1))`, where `G_k` is a twin window and `J_k` a unit-gap cap of the wheel `M_k`; with the trivial values `G_k = φ(M_k) − 1`, `J_k = M_k` this is implied by `4 M_k ≤ 2 + log(T_k + 1)` (`z_n ≲ log log n`). No bound on `G2(P(z))` or `Jac(P(z))` is formalized, so no sieve level beyond `log log n` is claimed in Lean; Granville's scale `z_n = (log n)^{1 - o(1)}` is not reached, and the model resamples the CRT fiber uniformly at each epoch boundary. Section 2 of CHT (Theorem 1.4) and Remark 4.5 are not formalized.

## The wheel model in one paragraph

Let `u₀ < u₁ < …` be the positive integers coprime to `M` (`6 ∣ M`), `φ` the number of units per
period and `t` the number of pairs of units at distance 2 per period. Start at `u_{r₀}`; at step `n`
skip `Kₙ ~ Geom(pₙ)` units (independent) and stop at the next one. The normalized gaps
`aₙ = (q_{n+1} − qₙ)/2 − 1` of the resulting sequence `qₙ` are correlated through the residue modulo
`M`. If `pₙ ≥ c/(2 + log(n+1))` and eventually `pₙ ≤ q < 1`, then almost surely the left diagonal
of the Gilbreath array of `(aₙ)` is eventually `{0,1}`-valued. The key inputs are the escape bound
`P(gap ∈ A) ≤ 1 − (t/φ)(1 − p)^φ` for every 2-separated set `A`, and a measure-preserving time
reversal under a uniform starting residue.

## Modules

| Module | Lines | Content |
|---|---:|---|
| `TeoremaInverso` | 469 | primes, normalized gaps, the array `E`, depth-0 facts |
| `Persistencia` | 146 | locality, parity (Pascal mod 2) |
| `BaseCombinatoria` | 530 | CHT §3: inheritance, parentage, separation, towers |
| `CriterioDeterministico` | 1108 | CHT §5 and Theorem 1.6 |
| `LinhasDoCodigo` | 297 | counting pairs of units at distance 2 modulo `M` |
| `CortesNosPrimos` | 502 | elementary facts about the prime gap array |
| `ContagemTorres` | 1055 | CHT §4 and the conditional Theorem 1.3 |
| `FugaGeometrica` | 590 | geometric law, escape lemmas, finite products, tails |
| `CramerGranville` | 808 | Theorem 1.2 and the fixed-wheel model |
| `AbsorcaoCaixa` | 662 | left-edge absorption theorem and `W_{P(z)}` symmetries |
| `FugaLocal` | 304 | local escape on the wheel, twin windows `G2`, unit-gap cap `Jac` |
| `RodaCrescente` | 1703 | CRT fiber lifting, epoch stationarity, growing primorial wheel |
| `CaixaEstrutura` | 575 | complete-box DC asymmetry, `2 C₂` wheel ratio, final band, Chowla `(P, P)` |
| **Total (13 modules)** | **8749** | **80 audited theorems in `Verificacao.lean`**; 25 more declarations in `VerificacaoLocal.lean` |

Identifiers are in Portuguese: *fuga* = escape, *torre* = tower, *roda* = wheel, *lacuna* = gap,
*crivo* = sieve, *bloco bom* = good block, *herança* = inheritance, *cauda* = tail.

## Repository layout

```
Gilbreath/            the 13 Lean modules (imported by Gilbreath.lean)
Gilbreath.lean        root file
Verificacao.lean      prints the axioms of the 80 main theorems
VerificacaoLocal.lean prints statements and axioms of the local-escape declarations
compila_tudo.ps1      builds everything module by module (PowerShell); compila.txt: same steps, in Portuguese
Complementos/         two standalone Lean files used by Paper 2 (AcaoNosPares, DicionarioRaizMista)
paper/                the two manuscripts (.tex, .pdf), their figures, and the figure generator
bancada/              C++ sources, job files, raw CSV outputs and logs of the computations in Paper 2
scripts/ducci_D.py    Ducci collapse depths D(z) of the wheel word (table in Paper 1, Section 6)
```

## Building

Requirements: Lean `v4.32.0` (see `lean-toolchain`) and Mathlib `v4.32.0` (see `lake-manifest.json`).

The verification reported in the papers was done with the PowerShell script, from the project root:

```powershell
powershell -ExecutionPolicy Bypass -File .\compila_tudo.ps1
```

The script compiles all 13 modules in dependency order with `lake env lean`, writes the `.olean`
files to `.lake/build/lib/lean/`, then compiles `Gilbreath.lean` (imports everything) and
`Verificacao.lean`, which prints the axioms of all 80 main theorems. It takes about four minutes on a
desktop PC once Mathlib is available. The order and the one-module-at-a-time commands are also listed
in `compila.txt`.

On a fresh clone, the usual Lake workflow should also apply (not the one used for the reported runs):

```
lake exe cache get
lake build
lake env lean Verificacao.lean
```

The two files in `Complementos/` import only Mathlib and are checked one at a time:

```
lake env lean Complementos/AcaoNosPares.lean
lake env lean Complementos/DicionarioRaizMista.lean
```

## Reproducing the numerics

- **Paper 2, Section 5.** `bancada/artigo2_runs/` holds the three C++/OpenMP programs and
  `compila.bat` (MSVC, `/O2 /openmp /MT`). `bancada/jobs/` holds the job files 022 and 024–026, as run
  on the 32-thread workbench. Job 023 was superseded by 026 and never ran. `bancada/retorno/artigo2_runs/`
  holds the raw CSV outputs and the job logs.
- **Paper 2 figures.** `python paper/gera_figuras_paper2.py [csv_dir] [out_dir]` regenerates the
  three figures from those CSV files. By default it reads `bancada/retorno/artigo2_runs/` and writes
  to `paper/figuras/`.
- **Paper 1, Ducci depths.** `python scripts/ducci_D.py 3 5 7 11 13 17 19 23` prints D(z) and
  the other columns of the table in Section 6. z = 23 needs about 1 GB of memory.

## Note on CHT, Lemma 5.7

The written proof takes the block `K` to be the first `L + 1` elements of `J̃⁻`, which start at the
left end of the good block `J` containing `p`. When `J` extends to the left of `p`, a location of `K`
attaining `d'` can lie to the left of `p`, so the asserted bound `j_l(p) ≤ j_l(p')` does not follow.
Anchoring the block at `j_l(p)` and treating the case of fewer than `L + 1` available positions
separately repairs the argument. The statement of the lemma is unchanged. See Remark 3.3 of the
manuscript.

## License

- Lean sources, scripts and C++ programs: Apache License 2.0 (see `LICENSE`), the same license as Mathlib.
- Manuscripts, figures and data in `paper/` and `bancada/retorno/`: Creative Commons Attribution 4.0
  International (CC BY 4.0), see `paper/LICENSE.md`.

## Citation

Please cite the archived release, [doi:10.5281/zenodo.24897426](https://doi.org/10.5281/zenodo.24897426) (v1.0.0), and the two manuscripts in `paper/`.

## Zenodo records and commits

Each Zenodo record below corresponds to the source state of the commit next to it.

| Zenodo record | Commit |
|---|---|
| [10.5281/zenodo.24897426](https://doi.org/10.5281/zenodo.24897426) (v1.0.0, Lean 4 formalization) | [`1b58e1225e984097cfa2990d08393d42c34714fb`](https://github.com/LeonardoArzeno/gilbreath-lean4/tree/1b58e1225e984097cfa2990d08393d42c34714fb) (tag `v1.0.0`) |
| [10.5281/zenodo.24898544](https://doi.org/10.5281/zenodo.24898544) (oscillating prime-gap signal manuscript) | [`1b58e1225e984097cfa2990d08393d42c34714fb`](https://github.com/LeonardoArzeno/gilbreath-lean4/tree/1b58e1225e984097cfa2990d08393d42c34714fb) (tag `v1.0.0`) |
