import OMAStatements.S_arxiv_2403_03754
import Mathlib

namespace OMA.P_arxiv_2403_03754

open Polynomial OMA.S_arxiv_2403_03754

noncomputable def Pf (n m : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] := fun i j =>
  if (i : ℕ) = 0 then
    (if (j : ℕ) = m then X ^ m else if (j : ℕ) < m then (1 - X) * X ^ (j : ℕ) else 0)
  else if (i : ℕ) ≤ m then (if (j : ℕ) + 1 = i then 1 else 0)
  else (if (j : ℕ) = i then 1 else 0)

noncomputable def Q (n k i j : ℕ) : ℤ[X] :=
  if k ≤ i then (if j + k = i then 1 else 0)
  else (if j + k = i + n then X ^ n else 0) + (1 - X) * X ^ j

lemma sum_single (n a : ℕ) (g : Fin n → ℤ[X]) :
    ∑ l : Fin n, (if (l : ℕ) = a then g l else 0) = if h : a < n then g ⟨a, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (Fin.ext e)
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · apply Finset.sum_eq_zero
    intro l _
    rw [if_neg]
    have := l.isLt
    omega

lemma sigma_col (n k : ℕ) (l j : Fin n) :
    sigma n k l j =
      (if (l : ℕ) + 1 = k then
          (if (j : ℕ) + 1 = k then 1 - X else if (j : ℕ) = k then X else 0) else 0) +
      (if (l : ℕ) = k then (if (j : ℕ) + 1 = k then 1 else 0) else 0) +
      (if (l : ℕ) = (j : ℕ) then
          (if (j : ℕ) + 1 ≠ k ∧ (j : ℕ) ≠ k then 1 else 0) else 0) := by
  unfold sigma
  split_ifs <;> first | omega | simp

lemma col_mul (n k : ℕ) (hk1 : 1 ≤ k) (hk : k < n) (A : Matrix (Fin n) (Fin n) ℤ[X])
    (i j : Fin n) :
    (A * sigma n k) i j =
      if (j : ℕ) + 1 = k then (1 - X) * A i ⟨k - 1, by omega⟩ + A i ⟨k, hk⟩
      else if (j : ℕ) = k then X * A i ⟨k - 1, by omega⟩ else A i j := by
  rw [Matrix.mul_apply]
  simp_rw [sigma_col, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  have e1 : ∀ l : Fin n, ((l : ℕ) + 1 = k) = ((l : ℕ) = k - 1) := by
    intro l; apply propext; omega
  simp_rw [e1]
  rw [sum_single, sum_single, sum_single]
  rw [dif_pos (by omega), dif_pos hk, dif_pos j.isLt]
  split_ifs <;> first | omega | ring1

lemma prod_eq (n : ℕ) : ∀ m, m + 1 ≤ n →
    ((List.range m).map (fun k => sigma n (k + 1))).prod = Pf n m := by
  intro m
  induction m with
  | zero =>
    intro _
    refine Matrix.ext fun i j => ?_
    simp only [List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply, Pf]
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    simp only [Fin.mk.injEq]
    split_ifs <;> first | omega | simp
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.map_append, List.prod_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    refine Matrix.ext fun i j => ?_
    rw [col_mul n (m + 1) (by omega) (by omega)]
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    simp only [Pf, Nat.add_sub_cancel, add_left_inj]
    split_ifs <;> (try subst_vars) <;> first | omega | ring1

lemma geom_row (n : ℕ) (hn : 1 ≤ n) (j : Fin n) :
    ∑ l : Fin n, X ^ (l : ℕ) * Pf n (n - 1) l j = X ^ (j : ℕ) := by
  have h : ∀ l : Fin n, X ^ (l : ℕ) * Pf n (n - 1) l j =
      (if (l : ℕ) = 0 then Pf n (n - 1) l j else 0) +
      (if (l : ℕ) = (j : ℕ) + 1 then X ^ ((j : ℕ) + 1) else 0) := by
    intro l
    rcases l with ⟨l, hl⟩
    rcases j with ⟨j, hj⟩
    simp only [Pf]
    split_ifs <;> (try subst_vars) <;> first | omega | ring1
  simp_rw [h, Finset.sum_add_distrib]
  rw [sum_single, sum_single]
  rcases j with ⟨j, hj⟩
  simp only [Pf]
  rw [dif_pos (by omega)]
  split_ifs <;> (try subst_vars) <;> first | omega | ring1

lemma pow_eq (n : ℕ) (hn : 1 ≤ n) : ∀ k, k ≤ n → ∀ i j : Fin n,
    (Pf n (n - 1) ^ k) i j = Q n k i j := by
  have hx : (X : ℤ[X]) ^ n = X ^ (n - 1) * X := by
    rw [← pow_succ]
    congr 1
    omega
  intro k
  induction k with
  | zero =>
    intro _ i j
    rw [pow_zero, Matrix.one_apply]
    simp only [Q, zero_le, if_true, add_zero]
    by_cases h : i = j
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro e
      exact h (Fin.ext e.symm)
  | succ k ih =>
    intro hk i j
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih (by omega)]
    rcases i with ⟨i, hi⟩
    by_cases c1 : k + 1 ≤ i
    · have h : ∀ l : Fin n, Q n k i l * Pf n (n - 1) l j =
          if (l : ℕ) = i - k then Pf n (n - 1) l j else 0 := by
        intro l
        simp only [Q, if_pos (show k ≤ i by omega)]
        split_ifs <;> first | omega | simp
      simp_rw [h]
      rw [sum_single, dif_pos (by omega)]
      simp only [Pf, Q, if_pos c1]
      split_ifs <;> first | omega | simp
    · by_cases c2 : k = i
      · subst c2
        have h : ∀ l : Fin n, Q n k k l * Pf n (n - 1) l j =
            if (l : ℕ) = 0 then Pf n (n - 1) l j else 0 := by
          intro l
          simp only [Q, le_refl, if_true]
          split_ifs <;> first | omega | simp
        simp_rw [h]
        rw [sum_single, dif_pos (by omega)]
        rcases j with ⟨j, hj⟩
        simp only [Pf, Q]
        split_ifs <;> (try subst_vars) <;> first | omega | ring1 | (linear_combination (-1 : ℤ[X]) * hx)
      · have h : ∀ l : Fin n, Q n k i l * Pf n (n - 1) l j =
            (if (l : ℕ) = i + n - k then X ^ n * Pf n (n - 1) l j else 0) +
            (1 - X) * (X ^ (l : ℕ) * Pf n (n - 1) l j) := by
          intro l
          simp only [Q, if_neg (show ¬ k ≤ i by omega)]
          split_ifs <;> first | omega | ring1
        simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [sum_single, dif_pos (by omega), geom_row n hn]
        rcases j with ⟨j, hj⟩
        simp only [Pf, Q]
        split_ifs <;> (try subst_vars) <;> first | omega | ring1

theorem solution_main : type_of% @OMA.S_arxiv_2403_03754.main := by
  intro n hn i j
  have hT : fullTwist n = Pf n (n - 1) ^ n := by
    unfold fullTwist
    rw [prod_eq n (n - 1) (by omega)]
  rw [hT, pow_eq n (by omega) n le_rfl]
  have hi := i.isLt
  simp only [Q, if_neg (show ¬ n ≤ (i : ℕ) by omega)]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      Fin.sum_univ_eq_sum_range (fun m => (X : ℤ[X]) ^ m) n]
    have g := mul_neg_geom_sum (X : ℤ[X]) n
    linear_combination g
  · rw [if_neg hij, if_neg]
    · ring
    · intro e
      exact hij (Fin.ext (by omega))

end OMA.P_arxiv_2403_03754

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03754.main :=
  OMA.P_arxiv_2403_03754.solution_main
