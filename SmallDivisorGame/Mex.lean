/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SmallDivisorGame.Defs

import Mathlib.Tactic

/-!
# Minimum Excluded Value (`mex`) Properties (`SmallDivisorGame.Mex`)

Elementary characterization of `mex`: `mex s ∉ s`, every `x < mex s` belongs to `s`,
and `mex s = k` whenever every `t < k` belongs to `s` and `k ∉ s`.
-/

@[expose] public section

namespace SmallDivisorGame

private theorem filter_le_succ_le (s : List ℕ) (m : ℕ) :
    (s.filter (fun y => decide (m + 1 ≤ y))).length ≤
    (s.filter (fun y => decide (m ≤ y))).length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    by_cases h1 : m + 1 ≤ a
    · have h2 : m ≤ a := by omega
      simp only [decide_eq_true h1, decide_eq_true h2, ite_true, List.length_cons]
      omega
    · by_cases h2 : m ≤ a
      · simp only [decide_eq_false h1, decide_eq_true h2, Bool.false_eq_true, ite_false, ite_true,
          List.length_cons]
        omega
      · simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true, ite_false]
        exact ih

private theorem filter_le_succ_lt {s : List ℕ} {m : ℕ} (hm : m ∈ s) :
    (s.filter (fun y => decide (m + 1 ≤ y))).length <
    (s.filter (fun y => decide (m ≤ y))).length := by
  induction s with
  | nil => simp at hm
  | cons a t ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hm with rfl | hmt
    · have h1 : ¬ (m + 1 ≤ m) := by omega
      have h2 : m ≤ m := le_rfl
      simp only [decide_eq_false h1, decide_eq_true h2, Bool.false_eq_true, ite_false, ite_true,
        List.length_cons]
      exact Nat.lt_succ_of_le (filter_le_succ_le t m)
    · have hlt := ih hmt
      by_cases h1 : m + 1 ≤ a
      · have h2 : m ≤ a := by omega
        simp only [decide_eq_true h1, decide_eq_true h2, ite_true, List.length_cons]
        omega
      · by_cases h2 : m ≤ a
        · simp only [decide_eq_false h1, decide_eq_true h2, Bool.false_eq_true, ite_false, ite_true,
            List.length_cons]
          omega
        · simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true, ite_false]
          exact hlt

theorem mexAux_ge (s : List ℕ) (m fuel : ℕ) : m ≤ mexAux s m fuel := by
  induction fuel generalizing m with
  | zero => simp [mexAux]
  | succ f ih =>
    simp only [mexAux]
    split
    · exact Nat.le_trans (Nat.le_succ m) (ih (m + 1))
    · exact le_rfl

theorem mexAux_lt_mem (s : List ℕ) (m fuel x : ℕ)
    (h1 : m ≤ x) (h2 : x < mexAux s m fuel) : x ∈ s := by
  induction fuel generalizing m with
  | zero =>
    simp [mexAux] at h2
    omega
  | succ f ih =>
    simp only [mexAux] at h2
    split at h2
    · rcases eq_or_lt_of_le h1 with rfl | hlt
      · assumption
      · exact ih (m + 1) hlt h2
    · omega

theorem mexAux_not_mem (s : List ℕ) (m fuel : ℕ)
    (hfuel : (s.filter (fun y => decide (m ≤ y))).length < fuel) :
    mexAux s m fuel ∉ s := by
  induction fuel generalizing m with
  | zero => omega
  | succ f ih =>
    simp only [mexAux]
    split
    · rename_i hm
      have hlt := filter_le_succ_lt hm
      exact ih (m + 1) (by omega)
    · assumption

theorem mex_not_mem (s : List ℕ) : mex s ∉ s := by
  apply mexAux_not_mem
  have hle : (s.filter (fun y => decide (0 ≤ y))).length ≤ s.length :=
    List.length_filter_le _ _
  omega

theorem lt_mex_mem (s : List ℕ) {x : ℕ} (hx : x < mex s) : x ∈ s :=
  mexAux_lt_mem s 0 (s.length + 1) x (Nat.zero_le x) hx

theorem mex_eq_of_forall_lt_of_not_mem (s : List ℕ) (k : ℕ)
    (hlt : ∀ t < k, t ∈ s) (hnot : k ∉ s) : mex s = k := by
  rcases lt_trichotomy (mex s) k with h | h | h
  · exact absurd (hlt (mex s) h) (mex_not_mem s)
  · exact h
  · exact absurd (lt_mex_mem s h) hnot

theorem mex_eq_zero_iff (s : List ℕ) : mex s = 0 ↔ 0 ∉ s := by
  constructor
  · intro h
    rw [← h]
    exact mex_not_mem s
  · intro h
    exact mex_eq_of_forall_lt_of_not_mem s 0 (fun t ht => by omega) h

end SmallDivisorGame
