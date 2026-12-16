/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SmallDivisorGame.Defs
public import SmallDivisorGame.Mex

import Mathlib.Tactic

/-!
# Sprague–Grundy Formula and P-Position Classification (`SmallDivisorGame.Grundy`)

Proves all 6 compared theorems in pure-kernel Lean 4 + Mathlib:
- `grundy_eq_mod_two_of_lt`: `g_r(n) = n % 2` for `r ≥ 2` and `n < 2 ^ r`;
- `grundy_small_values_r2`: `g_2(0) = 0`, `g_2(1) = 1`, `g_2(2) = 0`, `g_2(3) = 1`;
- `grundy_eq_min_padic_log`: `g_r(n) = min (padicValNat 2 n) (Nat.log (2 ^ r) n + 1)`
  for every `r ≥ 2` and `n ≥ 2 ^ r`;
- `grundy_r2_eq`: specialization to `r = 2` (`d ≤ √n`, `n ≥ 4`);
- `isLosing_iff_grundy_eq_zero`: normal-play equivalence `IsLosing r n ↔ grundy r n = 0`;
- `isLosing_iff_parity`: complete P-position classification for all `r ≥ 2`.
-/

@[expose] public section

namespace SmallDivisorGame

theorem mem_legalDivisors_iff {r n d : ℕ} :
    d ∈ legalDivisors r n ↔ 1 ≤ d ∧ d ∣ n ∧ d ^ r ≤ n := by
  simp only [legalDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨h1, hdvd, hpow⟩
    have hn : 0 < n := lt_of_lt_of_le (Nat.one_le_pow r d h1) hpow
    have hle : d ≤ n := Nat.le_of_dvd hn hdvd
    exact ⟨by omega, h1, hdvd, hpow⟩

private theorem list_attach_map_eq_map (l : List ℕ) (f : ℕ → ℕ) :
    l.attach.map (fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg (f a :: ·) (by simp [Function.comp_def, ih])

theorem grundy_eq_mex_map (r n : ℕ) :
    grundy r n = mex ((legalDivisors r n).map fun d => grundy r (n - d)) := by
  rw [grundy]
  congr 1
  exact list_attach_map_eq_map (legalDivisors r n) (fun d => grundy r (n - d))

theorem isLosing_iff_grundy_eq_zero (r n : ℕ) :
    IsLosing r n ↔ grundy r n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [IsLosing, IsWinning, grundy_eq_mex_map, mex_eq_zero_iff]
    simp only [List.mem_map, mem_legalDivisors_iff, not_exists, not_and, IsMove]
    constructor
    · rintro hwin d ⟨h1, hdvd, hpow⟩ hzero
      have hpos : 0 < n := lt_of_lt_of_le (Nat.one_le_pow r d h1) hpow
      have hle : d ≤ n := Nat.le_of_dvd hpos hdvd
      have hlt : n - d < n := by omega
      have hlos : IsLosing r (n - d) := (ih (n - d) hlt).mpr hzero
      exact hwin (n - d) ⟨d, h1, hdvd, hpow, rfl⟩ hlos
    · intro hmex m hm hnotwin
      rcases hm with ⟨d, h1, hdvd, hpow, rfl⟩
      have hpos : 0 < n := lt_of_lt_of_le (Nat.one_le_pow r d h1) hpow
      have hle : d ≤ n := Nat.le_of_dvd hpos hdvd
      have hlt : n - d < n := by omega
      have hzero : grundy r (n - d) = 0 := (ih (n - d) hlt).mp hnotwin
      exact hmex d ⟨h1, hdvd, hpow⟩ hzero

theorem grundy_zero (r : ℕ) : grundy r 0 = 0 := by
  rw [grundy_eq_mex_map, mex_eq_zero_iff]
  simp only [List.mem_map, mem_legalDivisors_iff, not_exists, not_and]
  rintro d ⟨h1, _, hpow⟩ _
  have := Nat.one_le_pow r d h1
  omega

theorem grundy_eq_mod_two_of_lt (r n : ℕ) (hr : 2 ≤ r) (hn : n < 2 ^ r) :
    grundy r n = n % 2 := by
  have _ : 2 ≤ r := hr
  induction n with
  | zero => exact grundy_zero r
  | succ k ih =>
    have hk : k < 2 ^ r := by omega
    have hih : grundy r k = k % 2 := ih hk
    rw [grundy_eq_mex_map]
    have hmem_iff : ∀ y, y ∈ (legalDivisors r (k + 1)).map (fun d => grundy r (k + 1 - d)) ↔
        y = k % 2 := by
      intro y
      simp only [List.mem_map, mem_legalDivisors_iff]
      constructor
      · rintro ⟨d, ⟨h1, _, hpow⟩, rfl⟩
        have hd1 : d = 1 := by
          by_contra hne
          have h2 : 2 ≤ d := by omega
          have hpow2 : 2 ^ r ≤ d ^ r := Nat.pow_le_pow_left h2 r
          omega
        subst hd1
        simpa using hih
      · rintro rfl
        refine ⟨1, ⟨le_rfl, one_dvd _, ?_⟩, ?_⟩
        · simp
        · simpa using hih
    by_cases hpar : k % 2 = 0
    · have hmod : (k + 1) % 2 = 1 := by omega
      rw [hmod]
      apply mex_eq_of_forall_lt_of_not_mem
      · intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        exact (hmem_iff 0).mpr hpar.symm
      · intro h1
        have := (hmem_iff 1).mp h1
        omega
    · have hpar1 : k % 2 = 1 := by omega
      have hmod : (k + 1) % 2 = 0 := by omega
      rw [hmod, mex_eq_zero_iff]
      intro h0
      have := (hmem_iff 0).mp h0
      omega

theorem grundy_small_values_r2 :
    grundy 2 0 = 0 ∧ grundy 2 1 = 1 ∧ grundy 2 2 = 0 ∧ grundy 2 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact grundy_eq_mod_two_of_lt 2 0 (by omega) (by norm_num)
  · exact grundy_eq_mod_two_of_lt 2 1 (by omega) (by norm_num)
  · exact grundy_eq_mod_two_of_lt 2 2 (by omega) (by norm_num)
  · exact grundy_eq_mod_two_of_lt 2 3 (by omega) (by norm_num)

private theorem two_pow_ge_four {r : ℕ} (hr : 2 ≤ r) : 4 ≤ 2 ^ r := by
  have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  omega

private theorem two_dvd_two_pow {r : ℕ} (hr : 1 ≤ r) : 2 ∣ 2 ^ r := by
  cases r with
  | zero => omega
  | succ k =>
    rw [pow_succ]
    exact dvd_mul_left 2 _

theorem grundy_two_pow (r : ℕ) (hr : 2 ≤ r) : grundy r (2 ^ r) = 2 := by
  have h4 : 4 ≤ 2 ^ r := two_pow_ge_four hr
  have h2dvd : 2 ∣ 2 ^ r := two_dvd_two_pow (by omega)
  rw [grundy_eq_mex_map]
  have h1mem : 1 ∈ legalDivisors r (2 ^ r) := by
    rw [mem_legalDivisors_iff]
    refine ⟨le_rfl, one_dvd _, ?_⟩
    simp; omega
  have h2mem : 2 ∈ legalDivisors r (2 ^ r) := by
    rw [mem_legalDivisors_iff]
    exact ⟨by omega, h2dvd, le_rfl⟩
  have hg1 : grundy r (2 ^ r - 1) = 1 := by
    rw [grundy_eq_mod_two_of_lt r (2 ^ r - 1) hr (by omega)]
    rcases h2dvd with ⟨q, hq⟩
    omega
  have hg2 : grundy r (2 ^ r - 2) = 0 := by
    rw [grundy_eq_mod_two_of_lt r (2 ^ r - 2) hr (by omega)]
    rcases h2dvd with ⟨q, hq⟩
    omega
  apply mex_eq_of_forall_lt_of_not_mem
  · intro t ht
    simp only [List.mem_map]
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨2, h2mem, hg2⟩
    · exact ⟨1, h1mem, hg1⟩
  · simp only [List.mem_map, mem_legalDivisors_iff, not_exists, not_and]
    rintro d ⟨h1, _, hpow⟩ hval
    have hdle2 : d ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ d := by omega
      have hlt : 2 ^ r < 3 ^ r := Nat.pow_lt_pow_left (by omega) (by omega)
      have hle : 3 ^ r ≤ d ^ r := Nat.pow_le_pow_left h3 r
      omega
    have hd12 : d = 1 ∨ d = 2 := by omega
    rcases hd12 with rfl | rfl
    · omega
    · omega

private theorem three_pow_sub_three_ge_two_pow {r : ℕ} (hr : 2 ≤ r) :
    2 ^ r + 3 ≤ 3 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have hk' := ih hk
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
    · have hk1 : k = 1 := by omega
      subst hk1
      norm_num

theorem sub_ge_two_pow_of_gt {r n d : ℕ} (hr : 2 ≤ r) (hn : 2 ^ r < n)
    (h1 : 1 ≤ d) (hdvd : d ∣ n) (hpow : d ^ r ≤ n) : 2 ^ r ≤ n - d := by
  by_cases hd1 : d = 1
  · omega
  · by_cases hd2 : d = 2
    · subst hd2
      have h2dvd_pow : 2 ∣ 2 ^ r := two_dvd_two_pow (by omega)
      rcases hdvd with ⟨a, ha⟩
      rcases h2dvd_pow with ⟨b, hb⟩
      omega
    · have hd3 : 3 ≤ d := by omega
      have h3r : 2 ^ r + 3 ≤ 3 ^ r := three_pow_sub_three_ge_two_pow hr
      have hrm1 : 1 ≤ r - 1 := by omega
      have hpow_pred : 3 ^ (r - 1) ≤ d ^ (r - 1) := Nat.pow_le_pow_left hd3 (r - 1)
      have h3ge1 : 1 ≤ 3 ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
      have hmul : 3 * (3 ^ (r - 1) - 1) ≤ d * (d ^ (r - 1) - 1) :=
        Nat.mul_le_mul hd3 (Nat.sub_le_sub_right hpow_pred 1)
      have h3eq : 3 * 3 ^ (r - 1) = 3 ^ r := by
        conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
      have hdeq : d * d ^ (r - 1) = d ^ r := by
        conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
      have h3sub : 3 * (3 ^ (r - 1) - 1) = 3 ^ r - 3 := by
        rw [Nat.mul_sub_left_distrib, h3eq, mul_one]
      have hdsub : d * (d ^ (r - 1) - 1) = d ^ r - d := by
        rw [Nat.mul_sub_left_distrib, hdeq, mul_one]
      omega

private theorem padicValNat_two_dvd_iff_le {a k : ℕ} (ha : a ≠ 0) :
    2 ^ k ∣ a ↔ k ≤ padicValNat 2 a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact padicValNat_dvd_iff_le ha

private theorem pow_succ_padicValNat_two_not_dvd {a : ℕ} (ha : a ≠ 0) :
    ¬ 2 ^ (padicValNat 2 a + 1) ∣ a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact pow_succ_padicValNat_not_dvd ha

theorem padicValNat_two_sub_eq_of_lt {n d : ℕ} (hdpos : 0 < d) (hdlt : d < n)
    (hvlt : padicValNat 2 d < padicValNat 2 n) :
    padicValNat 2 (n - d) = padicValNat 2 d := by
  set j := padicValNat 2 d
  have hd0 : d ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hsub0 : n - d ≠ 0 := by omega
  have hdj : 2 ^ j ∣ d := (padicValNat_two_dvd_iff_le hd0).mpr le_rfl
  have hnj1 : 2 ^ (j + 1) ∣ n := (padicValNat_two_dvd_iff_le hn0).mpr (by omega)
  have hnj : 2 ^ j ∣ n := dvd_trans (pow_dvd_pow 2 (Nat.le_succ j)) hnj1
  have hsub_dvd : 2 ^ j ∣ n - d := Nat.dvd_sub hnj hdj
  have hge : j ≤ padicValNat 2 (n - d) := (padicValNat_two_dvd_iff_le hsub0).mp hsub_dvd
  have hnot : ¬ j + 1 ≤ padicValNat 2 (n - d) := by
    intro hle
    have hsub_j1 : 2 ^ (j + 1) ∣ n - d := (padicValNat_two_dvd_iff_le hsub0).mpr hle
    have hd_eq : d = n - (n - d) := by omega
    have hdj1 : 2 ^ (j + 1) ∣ d := by
      rw [hd_eq]
      exact Nat.dvd_sub hnj1 hsub_j1
    exact pow_succ_padicValNat_two_not_dvd hd0 hdj1
  omega

theorem padicValNat_two_sub_gt_of_eq {n d : ℕ} (hdpos : 0 < d) (hdlt : d < n)
    (hveq : padicValNat 2 d = padicValNat 2 n) :
    padicValNat 2 n + 1 ≤ padicValNat 2 (n - d) := by
  set j := padicValNat 2 n
  have hd0 : d ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hsub0 : n - d ≠ 0 := by omega
  have hnj : 2 ^ j ∣ n := (padicValNat_two_dvd_iff_le hn0).mpr le_rfl
  have hdj : 2 ^ j ∣ d := (padicValNat_two_dvd_iff_le hd0).mpr (by omega)
  rcases hnj with ⟨a, ha⟩
  rcases hdj with ⟨b, hb⟩
  have hna : ¬ 2 ∣ a := by
    intro h2a
    rcases h2a with ⟨a', rfl⟩
    have hnotn : ¬ 2 ^ (j + 1) ∣ n := pow_succ_padicValNat_two_not_dvd hn0
    apply hnotn
    refine ⟨a', ?_⟩
    rw [ha, pow_succ]
    ring
  have hnb : ¬ 2 ∣ b := by
    intro h2b
    rcases h2b with ⟨b', rfl⟩
    have hnotd : ¬ 2 ^ (j + 1) ∣ d := by
      simpa [j, ← hveq] using pow_succ_padicValNat_two_not_dvd hd0
    apply hnotd
    refine ⟨b', ?_⟩
    rw [hb, pow_succ]
    ring
  have hab : 2 ∣ (a - b) := by
    have h1 : a % 2 = 1 := by omega
    have h2 : b % 2 = 1 := by omega
    omega
  rcases hab with ⟨c, hc⟩
  have hsub_dvd : 2 ^ (j + 1) ∣ n - d := by
    refine ⟨c, ?_⟩
    have hsub_eq : n - d = 2 ^ j * (a - b) := by
      rw [ha, hb, Nat.mul_sub_left_distrib]
    rw [hsub_eq, hc, pow_succ]
    ring
  exact (padicValNat_two_dvd_iff_le hsub0).mp hsub_dvd

theorem sub_ge_pow_log_of_eq_val {r n d : ℕ} (hr : 2 ≤ r) (hn : 2 ^ r < n)
    (h1 : 1 ≤ d) (hdvd : d ∣ n) (hpow : d ^ r ≤ n)
    (hveq : padicValNat 2 d = padicValNat 2 n) :
    (2 ^ r) ^ (padicValNat 2 n) ≤ n - d := by
  set j := padicValNat 2 n
  by_cases hj0 : j = 0
  · rw [hj0, pow_zero]
    have hsub := sub_ge_two_pow_of_gt hr hn h1 hdvd hpow
    have h4 := two_pow_ge_four hr
    omega
  · have hj1 : 1 ≤ j := by omega
    have h4 := two_pow_ge_four hr
    have hd0 : d ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    have hnj : 2 ^ j ∣ n := (padicValNat_two_dvd_iff_le hn0).mpr le_rfl
    have hdj : 2 ^ j ∣ d := (padicValNat_two_dvd_iff_le hd0).mpr (by omega)
    rcases hnj with ⟨a, ha⟩
    rcases hdj with ⟨b, hb⟩
    have h2j_pos : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
    have hb_pos : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0, mul_zero] at hb
      omega
    have hna : ¬ 2 ∣ a := by
      intro h2a
      rcases h2a with ⟨a', rfl⟩
      have hnotn : ¬ 2 ^ (j + 1) ∣ n := pow_succ_padicValNat_two_not_dvd hn0
      apply hnotn
      refine ⟨a', ?_⟩
      rw [ha, pow_succ]
      ring
    by_cases hb1 : b = 1
    · subst hb1
      have hd_eq : d = 2 ^ j := by simpa using hb
      have hexp : 2 ^ j * 2 ^ ((r - 1) * j) = (2 ^ r) ^ j := by
        rw [← pow_add, ← pow_mul]
        congr 1
        have : j + (r - 1) * j = r * j := by
          calc j + (r - 1) * j = (1 + (r - 1)) * j := by ring
            _ = r * j := by rw [show 1 + (r - 1) = r by omega]
        exact this
      have hpow_eq : d ^ r = (2 ^ r) ^ j := by
        rw [hd_eq, ← pow_mul, ← pow_mul, mul_comm]
      have hle_a : 2 ^ ((r - 1) * j) ≤ a := by
        have hmul : 2 ^ j * 2 ^ ((r - 1) * j) ≤ 2 ^ j * a := by
          rw [hexp, ← hpow_eq, ← ha]
          exact hpow
        exact Nat.le_of_mul_le_mul_left hmul h2j_pos
      have heven_pow : 2 ∣ 2 ^ ((r - 1) * j) := two_dvd_two_pow (by
        have : 1 ≤ r - 1 := by omega
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
      have hstrict : 2 ^ ((r - 1) * j) < a := by
        rcases eq_or_lt_of_le hle_a with heq | hlt
        · exfalso
          rw [← heq] at hna
          exact hna heven_pow
        · exact hlt
      have hsub_eq : n - d = 2 ^ j * (a - 1) := by
        rw [ha, hd_eq, Nat.mul_sub_left_distrib, mul_one]
      rw [hsub_eq, ← hexp]
      exact Nat.mul_le_mul_left (2 ^ j) (by omega)
    · have hb2 : 2 ≤ b := by omega
      have hdlt : d < n := by
        by_contra hge
        have hle : n ≤ d := by omega
        have hn2 : 2 ≤ n := by
          have := two_pow_ge_four hr
          omega
        have hnr : n < n ^ r := by
          calc n = n * 1 := (mul_one n).symm
            _ < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            _ = n ^ 2 := (sq n).symm
            _ ≤ n ^ r := Nat.pow_le_pow_right (by omega) hr
        have hnr_le : n ^ r ≤ d ^ r := Nat.pow_le_pow_left hle r
        omega
      rcases hdvd with ⟨q, hq⟩
      have hq2 : 2 ≤ q := by
        by_contra hqlt
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with rfl | rfl
        · simp at hq; omega
        · simp at hq; omega
      have h2d : 2 * d ≤ n := by
        rw [hq, mul_comm 2 d]
        exact Nat.mul_le_mul_left d hq2
      have hbr : 4 ≤ b ^ r := by
        have h2r := two_pow_ge_four hr
        have hle : 2 ^ r ≤ b ^ r := Nat.pow_le_pow_left hb2 r
        omega
      have hpow_fac : d ^ r = (2 ^ r) ^ j * b ^ r := by
        rw [hb, mul_pow, ← pow_mul, ← pow_mul, mul_comm j r]
      have h4le : 4 * (2 ^ r) ^ j ≤ n := by
        calc 4 * (2 ^ r) ^ j = (2 ^ r) ^ j * 4 := mul_comm _ _
          _ ≤ (2 ^ r) ^ j * b ^ r := Nat.mul_le_mul_left _ hbr
          _ = d ^ r := hpow_fac.symm
          _ ≤ n := hpow
      omega

theorem sub_two_pow_ge_pow_pred {r n t : ℕ} (hr : 2 ≤ r) (ht1 : 1 ≤ t)
    (htv : t < padicValNat 2 n) (htlog : t ≤ Nat.log (2 ^ r) n) :
    (2 ^ r) ^ (t - 1) ≤ n - 2 ^ t := by
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at htv
  have h2t1_dvd : 2 ^ (t + 1) ∣ n := (padicValNat_two_dvd_iff_le hn0).mpr (by omega)
  have h2t1_le : 2 * 2 ^ t ≤ n := by
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h2t1_dvd
    rw [pow_succ, mul_comm] at hle
    exact hle
  have hpow_le_n : (2 ^ r) ^ t ≤ n := Nat.pow_le_of_le_log hn0 htlog
  have h4 : 4 ≤ 2 ^ r := two_pow_ge_four hr
  have hfac : (2 ^ r) ^ t = 2 ^ r * (2 ^ r) ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm]
  have h4le : 4 * (2 ^ r) ^ (t - 1) ≤ n := by
    calc 4 * (2 ^ r) ^ (t - 1) ≤ 2 ^ r * (2 ^ r) ^ (t - 1) := Nat.mul_le_mul_right _ h4
      _ = (2 ^ r) ^ t := hfac.symm
      _ ≤ n := hpow_le_n
  omega

theorem grundy_eq_min_padic_log (r n : ℕ) (hr : 2 ≤ r) (hn : 2 ^ r ≤ n) :
    grundy r n = min (padicValNat 2 n) (Nat.log (2 ^ r) n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [grundy_two_pow r hr]
      have h4 : 4 ≤ 2 ^ r := two_pow_ge_four hr
      have hlog : Nat.log (2 ^ r) (2 ^ r) = 1 := by
        simpa using Nat.log_pow (b := 2 ^ r) (by omega) 1
      have hval : padicValNat 2 (2 ^ r) = r := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact padicValNat.prime_pow r
      rw [hlog, hval]
      omega
    · have h4 : 4 ≤ 2 ^ r := two_pow_ge_four hr
      have hn0 : n ≠ 0 := by omega
      set k0 := min (padicValNat 2 n) (Nat.log (2 ^ r) n + 1)
      rw [grundy_eq_mex_map]
      apply mex_eq_of_forall_lt_of_not_mem
      · intro t ht
        have htv : t < padicValNat 2 n := lt_of_lt_of_le ht (min_le_left _ _)
        have htlog : t ≤ Nat.log (2 ^ r) n := by
          have : t < Nat.log (2 ^ r) n + 1 := lt_of_lt_of_le ht (min_le_right _ _)
          omega
        have h2t_dvd : 2 ^ t ∣ n := (padicValNat_two_dvd_iff_le hn0).mpr (by omega)
        have h2t_pow : (2 ^ t) ^ r ≤ n := by
          have hle : (2 ^ r) ^ t ≤ n := Nat.pow_le_of_le_log hn0 htlog
          rwa [← pow_mul, mul_comm, pow_mul] at hle
        have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
        have h2t_mem : 2 ^ t ∈ legalDivisors r n :=
          mem_legalDivisors_iff.mpr ⟨h2t_pos, h2t_dvd, h2t_pow⟩
        have hsub_ge : 2 ^ r ≤ n - 2 ^ t :=
          sub_ge_two_pow_of_gt hr hgt h2t_pos h2t_dvd h2t_pow
        have h2t_le : 2 ^ t ≤ n := Nat.le_of_dvd (by omega) h2t_dvd
        have hsub_lt : n - 2 ^ t < n := by omega
        have hih := ih (n - 2 ^ t) hsub_lt hsub_ge
        have h2t_lt : 2 ^ t < n := by omega
        have hv2t : padicValNat 2 (2 ^ t) = t := by
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          exact padicValNat.prime_pow t
        have hvsub : padicValNat 2 (n - 2 ^ t) = t := by
          have hlt' : padicValNat 2 (2 ^ t) < padicValNat 2 n := by rwa [hv2t]
          rw [padicValNat_two_sub_eq_of_lt h2t_pos h2t_lt hlt', hv2t]
        have hlog_ge : t ≤ Nat.log (2 ^ r) (n - 2 ^ t) + 1 := by
          by_cases ht0 : t = 0
          · omega
          · have hpred := sub_two_pow_ge_pow_pred hr (by omega) htv htlog
            have hlog_pred : t - 1 ≤ Nat.log (2 ^ r) (n - 2 ^ t) :=
              Nat.le_log_of_pow_le (by omega) hpred
            omega
        have hval_eq : grundy r (n - 2 ^ t) = t := by
          rw [hih, hvsub]
          exact min_eq_left hlog_ge
        exact List.mem_map.mpr ⟨2 ^ t, h2t_mem, hval_eq⟩
      · simp only [List.mem_map, mem_legalDivisors_iff, not_exists, not_and]
        rintro d ⟨h1, hdvd, hpow⟩ hhit
        have hsub_ge : 2 ^ r ≤ n - d := sub_ge_two_pow_of_gt hr hgt h1 hdvd hpow
        have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
        have hsub_lt : n - d < n := by omega
        have hih := ih (n - d) hsub_lt hsub_ge
        have hd0 : d ≠ 0 := by omega
        set j := padicValNat 2 d
        have hj_le_v : j ≤ padicValNat 2 n := by
          have hdj : 2 ^ j ∣ d := (padicValNat_two_dvd_iff_le hd0).mpr le_rfl
          exact (padicValNat_two_dvd_iff_le hn0).mp (dvd_trans hdj hdvd)
        have h2j_le_d : 2 ^ j ≤ d :=
          Nat.le_of_dvd h1 ((padicValNat_two_dvd_iff_le hd0).mpr le_rfl)
        have hj_le_log : j ≤ Nat.log (2 ^ r) n := by
          apply Nat.le_log_of_pow_le (by omega)
          calc (2 ^ r) ^ j = (2 ^ j) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ d ^ r := Nat.pow_le_pow_left h2j_le_d r
            _ ≤ n := hpow
        rcases lt_or_eq_of_le hj_le_v with hjlt | hjeq
        · have hdlt : d < n := by omega
          have hvsub : padicValNat 2 (n - d) = j :=
            padicValNat_two_sub_eq_of_lt h1 hdlt hjlt
          have hglt : grundy r (n - d) ≤ j := by
            rw [hih, hvsub]
            exact min_le_left _ _
          have hjk0 : j < k0 := lt_min hjlt (by omega)
          omega
        · have hdlt : d < n := by omega
          have hk0_eq : k0 = j := by
            dsimp only [k0]
            rw [← hjeq]
            exact min_eq_left (by omega)
          have hvsub : padicValNat 2 n + 1 ≤ padicValNat 2 (n - d) :=
            padicValNat_two_sub_gt_of_eq h1 hdlt hjeq
          have hsub_pow : (2 ^ r) ^ (padicValNat 2 n) ≤ n - d :=
            sub_ge_pow_log_of_eq_val hr hgt h1 hdvd hpow hjeq
          have hlog_sub : padicValNat 2 n ≤ Nat.log (2 ^ r) (n - d) :=
            Nat.le_log_of_pow_le (by omega) hsub_pow
          have hge : j + 1 ≤ grundy r (n - d) := by
            rw [hih]
            exact le_min (by omega) (by omega)
          omega

theorem grundy_r2_eq (n : ℕ) (hn : 4 ≤ n) :
    grundy 2 n = min (padicValNat 2 n) (Nat.log 4 n + 1) :=
  grundy_eq_min_padic_log 2 n (by omega) (by simpa using hn)

theorem isLosing_iff_parity (r n : ℕ) (hr : 2 ≤ r) :
    IsLosing r n ↔ (n < 2 ^ r ∧ Even n) ∨ (2 ^ r ≤ n ∧ Odd n) := by
  rw [isLosing_iff_grundy_eq_zero]
  by_cases hlt : n < 2 ^ r
  · rw [grundy_eq_mod_two_of_lt r n hr hlt]
    have hnot : ¬ (2 ^ r ≤ n) := by omega
    simp only [hlt, true_and, hnot, false_and, or_false, Nat.even_iff]
  · have hge : 2 ^ r ≤ n := by omega
    have h4 : 4 ≤ 2 ^ r := two_pow_ge_four hr
    have hn0 : n ≠ 0 := by omega
    rw [grundy_eq_min_padic_log r n hr hge]
    simp only [hlt, false_and, false_or, hge, true_and]
    have hmin : min (padicValNat 2 n) (Nat.log (2 ^ r) n + 1) = 0 ↔ padicValNat 2 n = 0 := by
      omega
    rw [hmin]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd_iff : 2 ∣ n ↔ padicValNat 2 n ≠ 0 := dvd_iff_padicValNat_ne_zero hn0
    rw [Nat.odd_iff]
    constructor
    · intro hv0
      have hndvd : ¬ 2 ∣ n := by
        intro h2
        exact (hdvd_iff.mp h2) hv0
      omega
    · intro hodd
      by_contra hne
      have h2 : 2 ∣ n := hdvd_iff.mpr hne
      omega

end SmallDivisorGame
