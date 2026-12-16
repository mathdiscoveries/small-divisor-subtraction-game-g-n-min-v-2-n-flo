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
# Challenge: Small-Divisor Subtraction Game `g_r(n) = min(v_2(n), ⌊log_{2^r} n⌋ + 1)`
One-heap subtraction game: from `n` tokens, remove a divisor `d ∣ n` with `1 ≤ d` and `d ^ r ≤ n`.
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

/-- Small-divisor (`d ^ 2 ≤ n`, i.e. `d ≤ √n`) Sprague–Grundy formula for all `n ≥ 4`. -/
theorem grundy_r2_eq (n : ℕ) (hn : 4 ≤ n) :
    grundy 2 n = min (padicValNat 2 n) (Nat.log 4 n + 1) := by sorry
/-- Small-value calibration for `r = 2`: `g(0) = 0`, `g(1) = 1`, `g(2) = 0`, `g(3) = 1`. -/
theorem grundy_small_values_r2 :
    grundy 2 0 = 0 ∧ grundy 2 1 = 1 ∧ grundy 2 2 = 0 ∧ grundy 2 3 = 1 := by sorry
/-- General exponent theorem: for all `r ≥ 2` and `n ≥ 2 ^ r`, `g_r(n) = min(v_2(n), ⌊log_{2^r} n⌋ + 1)`. -/
theorem grundy_eq_min_padic_log (r n : ℕ) (hr : 2 ≤ r) (hn : 2 ^ r ≤ n) :
    grundy r n = min (padicValNat 2 n) (Nat.log (2 ^ r) n + 1) := by sorry
/-- Initial-segment parity formula: for all `r ≥ 2` and `n < 2 ^ r`, `g_r(n) = n % 2`. -/
theorem grundy_eq_mod_two_of_lt (r n : ℕ) (hr : 2 ≤ r) (hn : n < 2 ^ r) :
    grundy r n = n % 2 := by sorry
/-- Normal-play Sprague–Grundy equivalence: `n` is a losing position iff `grundy r n = 0`. -/
theorem isLosing_iff_grundy_eq_zero (r n : ℕ) :
    IsLosing r n ↔ grundy r n = 0 := by sorry
/-- Complete P-position classification for all `r ≥ 2`: even for `n < 2 ^ r`, odd for `n ≥ 2 ^ r`. -/
theorem isLosing_iff_parity (r n : ℕ) (hr : 2 ≤ r) :
    IsLosing r n ↔ (n < 2 ^ r ∧ Even n) ∨ (2 ^ r ≤ n ∧ Odd n) := by sorry
end SmallDivisorGame
