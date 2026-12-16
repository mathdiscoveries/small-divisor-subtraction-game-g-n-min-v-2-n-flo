/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Tactic

/-!
# Definitions for the Small-Divisor Subtraction Game (`SmallDivisorGame.Defs`)

Exact definitions shared byte-for-byte with `Challenge.lean`.
-/

@[expose] public section

namespace SmallDivisorGame

/-- Fuelled linear search for the least natural number `≥ m` not belonging to `s`. -/
def mexAux (s : List ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | fuel + 1 => if m ∈ s then mexAux s (m + 1) fuel else m

/-- Minimum excluded natural number (`mex`) of a finite list `s`. -/
def mex (s : List ℕ) : ℕ := mexAux s 0 (s.length + 1)

/-- Legal divisors `d` of `n` satisfying `1 ≤ d` and `d ^ r ≤ n`. -/
def legalDivisors (r n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun d => decide (1 ≤ d ∧ d ∣ n ∧ d ^ r ≤ n)

/-- Sprague–Grundy value `grundy r n` of a heap of `n` tokens under threshold `d ^ r ≤ n`. -/
def grundy (r n : ℕ) : ℕ :=
  mex ((legalDivisors r n).attach.map fun ⟨d, _hd⟩ => grundy r (n - d))
termination_by n
decreasing_by
  have hmem := List.mem_filter.mp _hd
  have hlt : d < n + 1 := List.mem_range.mp hmem.1
  have hpos : 1 ≤ d := (of_decide_eq_true hmem.2).1
  omega

/-- Normal-play legal move relation: `n` moves to `n - d` for `1 ≤ d`, `d ∣ n`, `d ^ r ≤ n`. -/
def IsMove (r n m : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ∣ n ∧ d ^ r ≤ n ∧ m = n - d

/-- Normal-play winning position (N-position) by well-founded induction on heap size `n`. -/
def IsWinning (r n : ℕ) : Prop :=
  ∃ m, ∃ _hm : IsMove r n m, ¬ IsWinning r m
termination_by n
decreasing_by
  rcases _hm with ⟨d, h1, hdvd, hpow, rfl⟩
  have hpos : 0 < n := lt_of_lt_of_le (Nat.one_le_pow r d h1) hpow
  have hle : d ≤ n := Nat.le_of_dvd hpos hdvd
  omega

/-- Normal-play losing position (P-position): the player to move has no winning move. -/
def IsLosing (r n : ℕ) : Prop := ¬ IsWinning r n

end SmallDivisorGame
