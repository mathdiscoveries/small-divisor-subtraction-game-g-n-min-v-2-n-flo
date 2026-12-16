# References Checked (`SmallDivisorGame`)

## Formalization & Dependency Provenance
- **Lean 4 & Mathlib (`v4.35.0`, rev `56a005855ea17e0b0958f73ec801ae140b0a1679`):** Verified in the Lean 4 kernel (`Mathlib.Algebra.Ring.Parity`, `Mathlib.Data.Nat.Log`, `Mathlib.NumberTheory.Padics.PadicVal.Basic`).

## Companion Prior-Work References & Read Depth
All references below match `formalization.yaml`, `README.md`, and the companion prior-work archive (`https://mathdiscoveries.org/results/small-divisor-subtraction-game-g-n-min-v-2-n-flo`):

- **Douglas E. Iannucci and Urban Larsson**, *Game values of arithmetic functions*, Integers 21B (2021) A14 (`arXiv:2101.07608`) — full arXiv text read; Theorem 2 proves `g_1(n) = v_2(n) + 1` for uncapped saliquot (`r = 1`), outside `Challenge.lean`.
- **Thomas S. Ferguson**, [*Game Theory, Part I. Impartial Combinatorial Games*](https://www.inf.ufsc.br/~joao.dovicchi/pos-ed/pos/games/comb.pdf), undated course notes. Read directly on 2026-12-16, Section 3.5, Exercise 4(a,b), PDF page 19. Part (a) permits removing any positive divisor, including the whole heap. Part (b) permits only proper divisors of a positive heap. The terminal heaps are 0 and 1 respectively. The exercise asks for the values. The source for the unrestricted formula is Iannucci and Larsson, Theorem 2.
- **P. Ellis, J. Shi, T. A. Thanatipanonda, and A. Tu**, *Two games on arithmetic functions: SALIQUANT and NONTOTIENT*, Discrete Math. Lett. 12 (2023) 209–216 (`doi:10.47443/dml.2023.154`, `arXiv:2309.01231`) — full text of arXiv v1 read; journal version not read.
- **A. Meyerowitz**, *Sprague–Grundy Functions for Certain Infinite Acyclic Graphs*, Springer Proc. Math. Stat. 448 (2024) 393–402 (`doi:10.1007/978-3-031-52969-6_33`) — full text read in the NSF Public Access Repository copy (<https://par.nsf.gov/servlets/purl/10573267>); Claim 3 covers proper-divisor SAD (`v_2(n)`), with no `d^r <= n` cap.
- **R. Nohagi**, *Sprague–Grundy value for common divisor Nim* (`arXiv:2312.05466`) — read at abstract level.
- **S. Tyagi**, *Removing m from m-pile Divisor Nim* (`arXiv:2610.06925`) — full arXiv text read.
- **Roland Sprague**, *Über mathematische Kampfspiele*, Tôhoku Math. J. 41 (1935/36) 438–444 (`zbl:0013.29004`) — classical background read through its zbMATH and JFM reviews (original full text not read).
- **Aaron N. Siegel**, *Combinatorial Game Theory*, Graduate Studies in Mathematics 146, AMS (2013) (`doi:10.1090/gsm/146`) — general subtraction-game background (full text not read).
- **Vladimir Gurvich and Nhan Bao Ho**, *On tame, pet, domestic, and miserable impartial games*, *Discrete Applied Mathematics* 243 (2018), 54–72 (`doi:10.1016/j.dam.2017.12.006`, `Zbl 1391.91061`, `arXiv:1508.06343v3`) — full text of `arXiv:1508.06343v3` read directly (journal version not read; metadata verified via Crossref and zbMATH); background for the supplementary misère-sum remark outside `Challenge.lean` in the companion paper. Section 2 introduces swap positions and Definition 1 defines tame games. Theorem 10 covers sums of two tame games and Corollary 1 covers finite sums.
- **P. M. Grundy** (1939). The original note was not read. The paper uses the standard name Sprague–Grundy theory.
- **E. R. Berlekamp, J. H. Conway, and R. K. Guy**, *Winning Ways for Your Mathematical Plays*, 2nd edition, volume 1 (2001). The zbMATH review (Zbl 1005.00004) was consulted. The paper cites the book for background on normal play and the XOR rule for sums. The proof of the cutoff formula and the direct sum argument are self-contained.

## Prior-Work Search Status
- Completed prior-work searches are logged in the companion paper archive (`https://mathdiscoveries.org/results/small-divisor-subtraction-game-g-n-min-v-2-n-flo`). The game with move rule `d^r <= n` (`r >= 2`) and the Sprague–Grundy formula `min(v_2(n), floor(log_{2^r} n) + 1)` were not found in the searches logged.
