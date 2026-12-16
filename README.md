# `SmallDivisorGame` — Lean 4 Formalization of the Small-Divisor Subtraction Game

Pure-kernel Lean 4 (`v4.35.0` + Mathlib) formalization of the one-heap normal-play impartial subtraction game parameterized by exponent `r ≥ 2`, in which a legal move takes a heap of `n` tokens to `n - d` for a divisor `d ∣ n` with `1 ≤ d` and `d ^ r ≤ n` (`d ≤ √n` when `r = 2`).

Companion page: https://mathdiscoveries.org/results/small-divisor-subtraction-game-g-n-min-v-2-n-flo

## Results (6 of 6 Compared Declarations; 14 of 14 Tracked Normal-Play Statements)

All 6 theorem specifications in `Challenge.lean` (`comparator.json`) are proved unconditionally in `Solution.lean` and the `SmallDivisorGame` library: **2 general value theorems** (Theorems 1–2 in the companion paper), **2 corollaries** (Corollaries 3–4, where Corollary 4 is the `r = 2` specialization of Theorem 1), and **2 supporting propositions** (Propositions 8–9). Together with the 8 supporting lemmas proved in `SmallDivisorGame/Mex.lean` and `SmallDivisorGame/Grundy.lean`, Lean 4 verifies **14 of 14 tracked normal-play statements** in the companion paper (`22` explicitly listed library theorems in `SmallDivisorGame/Verify.lean`, excluding the 27 `Sanity.lean` declarations). Supplementary remarks in the companion paper (the uncapped `r = 1` case, odd-divisor variant, and misère remarks) stay outside the Lean denominator.

### General Value Theorems (2)

| Theorem (`Challenge.lean`) | Companion Paper Role | Statement |
|---|---|---|
| `SmallDivisorGame.grundy_eq_min_padic_log` | Theorem 1 | `2 ≤ r → 2 ^ r ≤ n → grundy r n = min (padicValNat 2 n) (Nat.log (2 ^ r) n + 1)` |
| `SmallDivisorGame.grundy_eq_mod_two_of_lt` | Theorem 2 | `2 ≤ r → n < 2 ^ r → grundy r n = n % 2` |

### Corollaries (2)

| Theorem (`Challenge.lean`) | Companion Paper Role | Statement |
|---|---|---|
| `SmallDivisorGame.isLosing_iff_parity` | Corollary 3 (P-position classification) | `2 ≤ r → (IsLosing r n ↔ (n < 2 ^ r ∧ Even n) ∨ (2 ^ r ≤ n ∧ Odd n))` |
| `SmallDivisorGame.grundy_r2_eq` | Corollary 4 (`r = 2` specialization of Theorem 1) | `4 ≤ n → grundy 2 n = min (padicValNat 2 n) (Nat.log 4 n + 1)` |

### Supporting Propositions (2)

| Theorem (`Challenge.lean`) | Companion Paper Role | Statement |
|---|---|---|
| `SmallDivisorGame.isLosing_iff_grundy_eq_zero` | Proposition 8 (normal-play bridge) | `IsLosing r n ↔ grundy r n = 0` |
| `SmallDivisorGame.grundy_small_values_r2` | Proposition 9 (`r = 2` small-heap calibration) | `grundy 2 0 = 0 ∧ grundy 2 1 = 1 ∧ grundy 2 2 = 0 ∧ grundy 2 3 = 1` |

## Module Layout

| File | Contents |
|---|---|
| `Challenge.lean` | Standalone Mathlib-only specification of all 7 definitions and 6 compared theorems (intentional `sorry` placeholders for Palomar Comparator) |
| `Solution.lean` | Re-export of `SmallDivisorGame` proving all 6 compared theorems |
| `SmallDivisorGame.lean` | Library root re-exporting `Defs`, `Mex`, and `Grundy` |
| `SmallDivisorGame/Defs.lean` | Exact definitions of `mexAux`, `mex`, `legalDivisors`, `grundy`, `IsMove`, `IsWinning`, and `IsLosing` |
| `SmallDivisorGame/Mex.lean` | Elementary characterization of `mex` (`mex_not_mem`, `lt_mex_mem`, `mex_eq_of_forall_lt_of_not_mem`, `mex_eq_zero_iff`) |
| `SmallDivisorGame/Grundy.lean` | Strong-induction proof of the 2 general `r ≥ 2` Sprague–Grundy theorems, 2 corollaries (`r = 2` specialization and P-position classification), and supporting propositions/lemmas |
| `SmallDivisorGame/Verify.lean` | `#print axioms` audit across the 22 explicitly listed library theorems (excluding the 27 `Sanity.lean` declarations) |
| `SmallDivisorGame/Sanity.lean` | 27 checked declarations. The 13 witnesses cover 5 of the 6 compared results and 8 additional lemmas. The 14 calibration tests check one positive and one negative example for each of the 7 definitions in `Challenge.lean`. |
| `SmallDivisorGame/BARRIERS.md` | Explicit scope boundaries (`r = 1` exclusion, single-heap scope, supplementary remarks outside Lean, prior-work search and referee status) |

### Which statements have witnesses?

The 4 main results have explicit hypotheses. The first group in
`Sanity.lean` supplies an example satisfying the hypotheses of each.
The second group covers 9 supporting statements. It includes Proposition 8
(`isLosing_iff_grundy_eq_zero`), which is also compared, along with the
8 lemmas outside the comparison. Proposition 8 has two natural-number
parameters and no extra hypothesis. Its witness supplies those parameters.

That accounts for all 13 witnesses. The remaining result, Proposition 9
(`grundy_small_values_r2`), is a closed computation with no parameters
or hypotheses. These are the same 14 tracked statements counted above.

## Reproducing the Build, Axiom Audit, Sanity Checks, and Comparator

From this directory:

```bash
# Build the proved library, specification, solution, and sanity modules
lake build SmallDivisorGame SmallDivisorGame.Sanity Challenge Solution

# Replay the axiom audit across the 22 explicitly listed library theorems (excluding Sanity.lean)
lake env lean SmallDivisorGame/Verify.lean

# Replay the standalone Sanity module (13 non-vacuity witnesses + 14 definition tests)
lake env lean SmallDivisorGame/Sanity.lean

# Replay the Palomar Comparator specification check (requires comparator on PATH)
comparator comparator.json
```

## Prior Work

The game with the rule `d^r ≤ n` (`r ≥ 2`) and the formula `min(v_2(n), ⌊log_{2^r} n⌋ + 1)` were not found in the searches logged for the companion paper. Works accounted for in the companion paper and prior-work search log:

- **Thomas S. Ferguson**, [*Game Theory, Part I. Impartial Combinatorial Games*](https://www.inf.ufsc.br/~joao.dovicchi/pos-ed/pos/games/comb.pdf), undated course notes. Read directly on 2026-12-16, Section 3.5, Exercise 4(a,b), PDF page 19. Part (a) permits removing any positive divisor, including the whole heap. Part (b) permits only proper divisors of a positive heap. The terminal heaps are 0 and 1 respectively. The exercise asks for the values. The source for the unrestricted formula is Iannucci and Larsson, Theorem 2.
- **Douglas E. Iannucci and Urban Larsson**, *"Game values of arithmetic functions"* (`arXiv:2101.07608`, Integers 21B (2021) A14) — full arXiv text read. Saliquot (subtract any divisor) has Sprague–Grundy value `v_2(n) + 1` (Theorem 2), the uncapped `r = 1` baseline, which is outside `Challenge.lean`.
- **P. Ellis, J. Shi, T. A. Thanatipanonda and A. Tu**, *"Two games on arithmetic functions: SALIQUANT and NONTOTIENT"* (`doi:10.47443/dml.2023.154`, Discrete Math. Lett. 12 (2023) 209–216; `arXiv:2309.01231`, <https://arxiv.org/abs/2309.01231>) — full text of arXiv v1 read; journal version not read. Saliquant subtracts a non-divisor, the complementary move set. Theorem 3.1: for `a ≥ 0`, `b ≥ 1`, `SG((2a+1)2^b) = (2a+1)2^(b-1) - (d+1)/2` for some divisor `d` of `2a+1`; Corollary 3.2 gives two-sided bounds. The paper does not determine all the values, and its game is not the one in this package.
- **A. Meyerowitz**, *"Sprague–Grundy Functions for Certain Infinite Acyclic Graphs"* (`doi:10.1007/978-3-031-52969-6_33`, in *Combinatorics, Graph Theory and Computing* (SEICCGTC 2021), Springer Proc. Math. Stat. 448, Springer, Cham (2024) 393–402) — full text read in the NSF Public Access Repository copy <https://par.nsf.gov/servlets/purl/10573267>. Claim 3: in SAD (subtract a proper divisor) the Sprague–Grundy value is `v_2(n)`; Section 3 states this is not new and cites Iannucci and Larsson; SAD is saliquot without the move to 0. No size limit on the divisor, so it does not determine the values of the `d^r ≤ n` game.
- **R. Nohagi**, *"Sprague–Grundy value for common divisor Nim"* (`arXiv:2312.05466`) — read at abstract level. A multi-heap common-divisor game.
- **S. Tyagi**, *"Removing m from m-pile Divisor Nim"* (`arXiv:2610.06925`) — full arXiv text read. Multi-heap Divisor Nim; with one heap it is plain Nim.
- **Aaron N. Siegel**, *Combinatorial Game Theory* (`doi:10.1090/gsm/146`, AMS GSM 146, 2013) — subtraction games (general background; text not read in full).
- **Vladimir Gurvich and Nhan Bao Ho**, *"On tame, pet, domestic, and miserable impartial games"* (`doi:10.1016/j.dam.2017.12.006`, *Discrete Applied Mathematics* 243 (2018), 54–72; `Zbl 1391.91061`; `arXiv:1508.06343v3`, <https://arxiv.org/abs/1508.06343>) — full text of arXiv v3 read directly; journal version not read. Background for the supplementary misère-sum remark in the companion paper, outside `Challenge.lean`. Section 2 introduces swap positions just before Definition 1, which defines tame games. Theorem 10 describes the sum of two tame games. Corollary 1 gives the rule for finite sums.
- **R. Sprague** (1935–36), **P. M. Grundy** (1939), and **E. R. Berlekamp, J. H. Conway and R. K. Guy** (2001–2004) — classical background, listed in `formalization.yaml` sources and acknowledgements.

## Verification & Scope Notes

- **Pure-kernel Lean 4:** Zero `sorry` in `Solution.lean` and the `SmallDivisorGame` library (while `Challenge.lean` intentionally holds 6 Palomar Comparator `sorry` placeholders), zero `native_decide`, zero custom axioms (`propext`, `Quot.sound`, `Classical.choice` only).
- **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
