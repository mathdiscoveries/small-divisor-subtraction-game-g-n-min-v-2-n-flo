/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SmallDivisorGame
import Mathlib.Tactic

/-!
# Kernel Sanity & Calibration Tests (`SmallDivisorGame.Sanity`)

Provides:
- 4 hypothesis-satisfiability witnesses for the 4 quantified compared theorems with
  explicit hypotheses (`grundy_r2_eq`, `grundy_eq_min_padic_log`,
  `grundy_eq_mod_two_of_lt`, `isLosing_iff_parity`);
- 9 hypothesis-satisfiability witnesses for the supporting lemmas the paper
  cites (`mex_eq_of_forall_lt_of_not_mem`, `grundy_eq_mex_map`,
  `isLosing_iff_grundy_eq_zero`, `grundy_two_pow`, `sub_ge_two_pow_of_gt`,
  `padicValNat_two_sub_eq_of_lt`, `padicValNat_two_sub_gt_of_eq`,
  `sub_ge_pow_log_of_eq_val`, `sub_two_pow_ge_pow_pred`);
- 7 affirmative and 7 negative calibration tests covering all 7 definitions in
  `Challenge.lean` (`mexAux`, `mex`, `legalDivisors`, `grundy`, `IsMove`,
  `IsWinning`, `IsLosing`).
-/

@[expose] public section

namespace SmallDivisorGame

/-! ## Hypothesis-satisfiability witnesses -/

theorem grundy_r2_eq_nonvacuous : ∃ (n : ℕ) (_ : 4 ≤ n), True := ⟨4, le_rfl, trivial⟩

theorem grundy_eq_min_padic_log_nonvacuous : ∃ (r n : ℕ) (_ : 2 ≤ r) (_ : 2 ^ r ≤ n), True :=
  ⟨2, 4, le_rfl, by norm_num, trivial⟩

theorem grundy_eq_mod_two_of_lt_nonvacuous : ∃ (r n : ℕ) (_ : 2 ≤ r) (_ : n < 2 ^ r), True :=
  ⟨2, 3, le_rfl, by norm_num, trivial⟩

theorem isLosing_iff_parity_nonvacuous : ∃ (r : ℕ) (_ : ℕ) (_ : 2 ≤ r), True :=
  ⟨2, 0, le_rfl, trivial⟩

/-! ## Hypothesis-satisfiability witnesses for the supporting lemmas

Each witness lists the lemma's binders in signature order (implicit binders
included), then one anonymous binder per hypothesis. -/

theorem mex_eq_of_forall_lt_of_not_mem_nonvacuous :
    ∃ (s : List ℕ) (k : ℕ) (_ : ∀ t < k, t ∈ s) (_ : k ∉ s), True :=
  ⟨[0], 1, fun t ht => by simp only [List.mem_singleton]; omega, by decide,
    trivial⟩

theorem grundy_eq_mex_map_nonvacuous : ∃ (_ : ℕ) (_ : ℕ), True :=
  ⟨2, 0, trivial⟩

theorem isLosing_iff_grundy_eq_zero_nonvacuous : ∃ (_ : ℕ) (_ : ℕ), True :=
  ⟨2, 0, trivial⟩

theorem grundy_two_pow_nonvacuous : ∃ (r : ℕ) (_ : 2 ≤ r), True :=
  ⟨2, le_rfl, trivial⟩

theorem sub_ge_two_pow_of_gt_nonvacuous :
    ∃ (r : ℕ) (n : ℕ) (d : ℕ) (_ : 2 ≤ r) (_ : 2 ^ r < n) (_ : 1 ≤ d)
      (_ : d ∣ n) (_ : d ^ r ≤ n), True :=
  ⟨2, 5, 1, le_rfl, by norm_num, le_rfl, one_dvd 5, by norm_num, trivial⟩

theorem padicValNat_two_sub_eq_of_lt_nonvacuous :
    ∃ (n : ℕ) (d : ℕ) (_ : 0 < d) (_ : d < n)
      (_ : padicValNat 2 d < padicValNat 2 n), True := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨4, 1, Nat.one_pos, by norm_num, ?_, trivial⟩
  rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1),
    show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  norm_num

theorem padicValNat_two_sub_gt_of_eq_nonvacuous :
    ∃ (n : ℕ) (d : ℕ) (_ : 0 < d) (_ : d < n)
      (_ : padicValNat 2 d = padicValNat 2 n), True := by
  refine ⟨3, 1, Nat.one_pos, by norm_num, ?_, trivial⟩
  rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1),
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]

theorem sub_ge_pow_log_of_eq_val_nonvacuous :
    ∃ (r : ℕ) (n : ℕ) (d : ℕ) (_ : 2 ≤ r) (_ : 2 ^ r < n) (_ : 1 ≤ d)
      (_ : d ∣ n) (_ : d ^ r ≤ n)
      (_ : padicValNat 2 d = padicValNat 2 n), True := by
  refine ⟨2, 5, 1, le_rfl, by norm_num, le_rfl, one_dvd 5, by norm_num, ?_,
    trivial⟩
  rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1),
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)]

theorem sub_two_pow_ge_pow_pred_nonvacuous :
    ∃ (r : ℕ) (n : ℕ) (t : ℕ) (_ : 2 ≤ r) (_ : 1 ≤ t)
      (_ : t < padicValNat 2 n) (_ : t ≤ Nat.log (2 ^ r) n), True := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨2, 4, 1, le_rfl, le_rfl, ?_, Nat.log_pos (by norm_num) (by norm_num),
    trivial⟩
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  norm_num

/-! ## Affirmative and negative calibration tests for all 7 Spec definitions -/

theorem sanity_mexAux_pos : mexAux [0, 1] 0 3 = 2 := by decide

theorem sanity_mexAux_neg : mexAux [0, 1] 0 3 ≠ 1 := by decide

theorem sanity_mex_pos : mex [0, 2, 1] = 3 := by decide

theorem sanity_mex_neg : mex [0, 2, 1] ≠ 2 := by decide

theorem sanity_legalDivisors_pos : legalDivisors 2 16 = [1, 2, 4] := by decide

theorem sanity_legalDivisors_neg : legalDivisors 2 16 ≠ [1, 2, 4, 8] := by decide

theorem sanity_grundy_pos : grundy 2 16 = 3 := by
  rw [grundy_r2_eq 16 (by omega)]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
  have hlog : Nat.log 4 16 = 2 := by
    have : (16 : ℕ) = 4 ^ 2 := by norm_num
    rw [this, Nat.log_pow (by omega)]
  rw [hlog, h16, padicValNat.prime_pow]
  decide

theorem sanity_grundy_neg : grundy 2 16 ≠ 4 := by
  rw [sanity_grundy_pos]
  omega

theorem sanity_IsMove_pos : IsMove 2 4 2 :=
  ⟨2, by omega, by decide, by norm_num, rfl⟩

theorem sanity_IsMove_neg : ¬ IsMove 2 4 0 := by
  rintro ⟨d, h1, _, hpow, heq⟩
  have : d ≤ 2 := by
    by_contra h
    have : 3 ≤ d := by omega
    nlinarith
  omega

theorem sanity_IsWinning_pos : IsWinning 2 4 := by
  have hlos : IsLosing 2 4 ↔ grundy 2 4 = 0 := isLosing_iff_grundy_eq_zero 2 4
  have hg : grundy 2 4 = 2 := grundy_two_pow 2 le_rfl
  by_contra hnot
  have : grundy 2 4 = 0 := hlos.mp hnot
  omega

theorem sanity_IsWinning_neg : ¬ IsWinning 2 5 := by
  have h := (isLosing_iff_parity 2 5 le_rfl).mpr (Or.inr ⟨by norm_num, ⟨2, rfl⟩⟩)
  exact h

theorem sanity_IsLosing_pos : IsLosing 2 5 :=
  (isLosing_iff_parity 2 5 le_rfl).mpr (Or.inr ⟨by norm_num, ⟨2, rfl⟩⟩)

theorem sanity_IsLosing_neg : ¬ IsLosing 2 4 := by
  intro h
  exact h sanity_IsWinning_pos

end SmallDivisorGame
