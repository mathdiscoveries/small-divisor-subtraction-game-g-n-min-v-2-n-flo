/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SmallDivisorGame.Defs
public import SmallDivisorGame.Mex
public import SmallDivisorGame.Grundy

/-!
# Small-Divisor Subtraction Game (`SmallDivisorGame`)

Pure-kernel Lean 4 + Mathlib formalization proving the exact Sprague–Grundy formula
`g_r(n) = min(v_2(n), ⌊log_{2^r} n⌋ + 1)` for every `r ≥ 2` and `n ≥ 2 ^ r`, the
initial-segment formula `g_r(n) = n % 2` for `n < 2 ^ r`, the `r = 2` small-value
calibration, and the normal-play P-position classification.
-/
