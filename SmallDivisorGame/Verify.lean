/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

import SmallDivisorGame

/-!
# Axiom Verification (`SmallDivisorGame.Verify`)

Audits `#print axioms` on all 22 public theorems of `SmallDivisorGame`, including all
6 compared theorems exposed in `Challenge.lean` / `Solution.lean` / `comparator.json`.
-/

-- Mex properties (7)
#print axioms SmallDivisorGame.mexAux_ge
#print axioms SmallDivisorGame.mexAux_lt_mem
#print axioms SmallDivisorGame.mexAux_not_mem
#print axioms SmallDivisorGame.mex_not_mem
#print axioms SmallDivisorGame.lt_mex_mem
#print axioms SmallDivisorGame.mex_eq_of_forall_lt_of_not_mem
#print axioms SmallDivisorGame.mex_eq_zero_iff

-- Grundy and number-theoretic bridge theorems (9)
#print axioms SmallDivisorGame.mem_legalDivisors_iff
#print axioms SmallDivisorGame.grundy_eq_mex_map
#print axioms SmallDivisorGame.grundy_zero
#print axioms SmallDivisorGame.grundy_two_pow
#print axioms SmallDivisorGame.sub_ge_two_pow_of_gt
#print axioms SmallDivisorGame.padicValNat_two_sub_eq_of_lt
#print axioms SmallDivisorGame.padicValNat_two_sub_gt_of_eq
#print axioms SmallDivisorGame.sub_ge_pow_log_of_eq_val
#print axioms SmallDivisorGame.sub_two_pow_ge_pow_pred

-- Compared theorems (6)
#print axioms SmallDivisorGame.grundy_r2_eq
#print axioms SmallDivisorGame.grundy_small_values_r2
#print axioms SmallDivisorGame.grundy_eq_min_padic_log
#print axioms SmallDivisorGame.grundy_eq_mod_two_of_lt
#print axioms SmallDivisorGame.isLosing_iff_grundy_eq_zero
#print axioms SmallDivisorGame.isLosing_iff_parity
