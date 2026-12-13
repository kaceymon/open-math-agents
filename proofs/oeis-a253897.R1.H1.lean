import OMAReductions.R_oeis_a253897_R1

-- Step oeis-a253897.R1.H1: hypothesis H1 of reduction oeis-a253897.R1
-- Credit: @kaceymon
-- Idea: compute the first 50 terms step by step; each `next` value is pinned by checking the
-- candidate works and every smaller candidate fails (kernel `decide`), then check the permutation.

namespace OMA.A253897_R1_H1
open OMA.S_oeis_a253897

private theorem next_eq (l : List ℕ) (m : ℕ) (hm : 0 < m ∧ m ∉ l ∧ (l.sum + m) ∣ (l.prod * m))
    (hlt : ∀ j < m, ¬ (0 < j ∧ j ∉ l ∧ (l.sum + j) ∣ (l.prod * j))) : next l = m :=
  le_antisymm (Nat.sInf_le hm) (le_csInf ⟨m, hm⟩ fun j hj => not_lt.1 fun h => hlt j h hj)

private theorem step_eq {k : ℕ} {l : List ℕ} {m : ℕ} (h : initialTerms k = l) (hn : next l = m) :
    initialTerms (k + 1) = l ++ [m] := by
  rw [initialTerms, h, hn]


end OMA.A253897_R1_H1

open OMA.S_oeis_a253897 OMA.A253897_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a253897_R1.H1 := by
  show (initialTerms 49).Perm (List.range' 1 50)
  have e0 : initialTerms 0 = [3] := rfl
  have e1 : initialTerms 1 = [3, 6] := step_eq e0 (next_eq _ _ (by decide) (by decide))
  have e2 : initialTerms 2 = [3, 6, 9] := step_eq e1 (next_eq _ _ (by decide) (by decide))
  have e3 : initialTerms 3 = [3, 6, 9, 18] := step_eq e2 (next_eq _ _ (by decide) (by decide))
  have e4 : initialTerms 4 = [3, 6, 9, 18, 12] := step_eq e3 (next_eq _ _ (by decide) (by decide))
  have e5 : initialTerms 5 = [3, 6, 9, 18, 12, 16] := step_eq e4 (next_eq _ _ (by decide) (by decide))
  have e6 : initialTerms 6 = [3, 6, 9, 18, 12, 16, 8] := step_eq e5 (next_eq _ _ (by decide) (by decide))
  have e7 : initialTerms 7 = [3, 6, 9, 18, 12, 16, 8, 24] := step_eq e6 (next_eq _ _ (by decide) (by decide))
  have e8 : initialTerms 8 = [3, 6, 9, 18, 12, 16, 8, 24, 32] := step_eq e7 (next_eq _ _ (by decide) (by decide))
  have e9 : initialTerms 9 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34] := step_eq e8 (next_eq _ _ (by decide) (by decide))
  have e10 : initialTerms 10 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30] := step_eq e9 (next_eq _ _ (by decide) (by decide))
  have e11 : initialTerms 11 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48] := step_eq e10 (next_eq _ _ (by decide) (by decide))
  have e12 : initialTerms 12 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15] := step_eq e11 (next_eq _ _ (by decide) (by decide))
  have e13 : initialTerms 13 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1] := step_eq e12 (next_eq _ _ (by decide) (by decide))
  have e14 : initialTerms 14 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14] := step_eq e13 (next_eq _ _ (by decide) (by decide))
  have e15 : initialTerms 15 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2] := step_eq e14 (next_eq _ _ (by decide) (by decide))
  have e16 : initialTerms 16 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17] := step_eq e15 (next_eq _ _ (by decide) (by decide))
  have e17 : initialTerms 17 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11] := step_eq e16 (next_eq _ _ (by decide) (by decide))
  have e18 : initialTerms 18 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20] := step_eq e17 (next_eq _ _ (by decide) (by decide))
  have e19 : initialTerms 19 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4] := step_eq e18 (next_eq _ _ (by decide) (by decide))
  have e20 : initialTerms 20 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26] := step_eq e19 (next_eq _ _ (by decide) (by decide))
  have e21 : initialTerms 21 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7] := step_eq e20 (next_eq _ _ (by decide) (by decide))
  have e22 : initialTerms 22 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21] := step_eq e21 (next_eq _ _ (by decide) (by decide))
  have e23 : initialTerms 23 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22] := step_eq e22 (next_eq _ _ (by decide) (by decide))
  have e24 : initialTerms 24 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5] := step_eq e23 (next_eq _ _ (by decide) (by decide))
  have e25 : initialTerms 25 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27] := step_eq e24 (next_eq _ _ (by decide) (by decide))
  have e26 : initialTerms 26 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10] := step_eq e25 (next_eq _ _ (by decide) (by decide))
  have e27 : initialTerms 27 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13] := step_eq e26 (next_eq _ _ (by decide) (by decide))
  have e28 : initialTerms 28 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25] := step_eq e27 (next_eq _ _ (by decide) (by decide))
  have e29 : initialTerms 29 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40] := step_eq e28 (next_eq _ _ (by decide) (by decide))
  have e30 : initialTerms 30 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19] := step_eq e29 (next_eq _ _ (by decide) (by decide))
  have e31 : initialTerms 31 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28] := step_eq e30 (next_eq _ _ (by decide) (by decide))
  have e32 : initialTerms 32 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33] := step_eq e31 (next_eq _ _ (by decide) (by decide))
  have e33 : initialTerms 33 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37] := step_eq e32 (next_eq _ _ (by decide) (by decide))
  have e34 : initialTerms 34 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23] := step_eq e33 (next_eq _ _ (by decide) (by decide))
  have e35 : initialTerms 35 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42] := step_eq e34 (next_eq _ _ (by decide) (by decide))
  have e36 : initialTerms 36 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38] := step_eq e35 (next_eq _ _ (by decide) (by decide))
  have e37 : initialTerms 37 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44] := step_eq e36 (next_eq _ _ (by decide) (by decide))
  have e38 : initialTerms 38 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35] := step_eq e37 (next_eq _ _ (by decide) (by decide))
  have e39 : initialTerms 39 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31] := step_eq e38 (next_eq _ _ (by decide) (by decide))
  have e40 : initialTerms 40 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31, 41] := step_eq e39 (next_eq _ _ (by decide) (by decide))
  have e41 : initialTerms 41 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31, 41, 29] := step_eq e40 (next_eq _ _ (by decide) (by decide))
  have e42 : initialTerms 42 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31, 41, 29, 46] := step_eq e41 (next_eq _ _ (by decide) (by decide))
  have e43 : initialTerms 43 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31, 41, 29, 46, 49] := step_eq e42 (next_eq _ _ (by decide) (by decide))
  have e44 : initialTerms 44 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31, 41, 29, 46, 49, 39] := step_eq e43 (next_eq _ _ (by decide) (by decide))
  have e45 : initialTerms 45 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31, 41, 29, 46, 49, 39, 50] := step_eq e44 (next_eq _ _ (by decide) (by decide))
  have e46 : initialTerms 46 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31, 41, 29, 46, 49, 39, 50, 36] := step_eq e45 (next_eq _ _ (by decide) (by decide))
  have e47 : initialTerms 47 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31, 41, 29, 46, 49, 39, 50, 36, 43] := step_eq e46 (next_eq _ _ (by decide) (by decide))
  have e48 : initialTerms 48 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31, 41, 29, 46, 49, 39, 50, 36, 43, 47] := step_eq e47 (next_eq _ _ (by decide) (by decide))
  have e49 : initialTerms 49 = [3, 6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26, 7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31, 41, 29, 46, 49, 39, 50, 36, 43, 47, 45] := step_eq e48 (next_eq _ _ (by decide) (by decide))
  rw [e49]
  decide
