import OMAStatements.S_arxiv_2306_07911
import Mathlib

namespace OMA.P_arxiv_2306_07911

open Nat

theorem two_mul_factorial_eq (N : ℕ) : (2 * N)! = 2 ^ N * N ! * (2 * N - 1)‼ := by
  cases N with
  | zero => simp
  | succ M =>
    rw [show 2 * (M + 1) = (2 * M + 1) + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
      show 2 * M + 1 + 1 = 2 * (M + 1) by ring, Nat.doubleFactorial_two_mul,
      show 2 * (M + 1) - 1 = 2 * M + 1 by omega]

theorem key (N : ℕ) : (N + 1)! * catalan N = 2 ^ N * (2 * N - 1)‼ := by
  have h1 : (N + 1)! = (N + 1) * N ! := Nat.factorial_succ N
  have h2 := succ_mul_catalan_eq_centralBinom N
  have h3 : centralBinom N * N ! * N ! = (2 * N)! := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * N) (k := N) (by omega)
    rwa [show 2 * N - N = N by omega] at this
  have h4 := two_mul_factorial_eq N
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos N)
  calc (N + 1)! * catalan N * N ! = centralBinom N * N ! * N ! := by
        rw [h1, ← h2]; ring
    _ = (2 * N)! := h3
    _ = 2 ^ N * (2 * N - 1)‼ * N ! := by rw [h4]; ring

theorem prod_lemma (j : ℕ) : ∀ m : ℕ,
    (4 * j + 2 * m + 1)‼ * 2 ^ (2 * j + 1 + m) =
      (∏ i ∈ Finset.range m, 2 * (4 * j + 3 + 2 * i)) * (2 ^ (2 * j + 1) * (4 * j + 1)‼) := by
  intro m
  induction m with
  | zero => simp [mul_comm]
  | succ n ih =>
    rw [Finset.prod_range_succ, show 4 * j + 2 * (n + 1) + 1 = (4 * j + 2 * n + 1) + 2 by ring,
      Nat.doubleFactorial_add_two, show 2 * j + 1 + (n + 1) = (2 * j + 1 + n) + 1 by ring,
      pow_succ]
    calc (4 * j + 2 * n + 1 + 2) * (4 * j + 2 * n + 1)‼ * (2 ^ (2 * j + 1 + n) * 2)
        = (4 * j + 2 * n + 1)‼ * 2 ^ (2 * j + 1 + n) * (2 * (4 * j + 3 + 2 * n)) := by ring
      _ = _ := by rw [ih]; ring

theorem solution_main : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m h
  unfold OMA.S_arxiv_2306_07911.attachmentCount
  split_ifs with hk
  · subst hk
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [show 4 * 0 + 2 * (n + 1) - 3 = 2 * n - 1 by omega,
      show 2 * 0 + (n + 1) - 1 = n by omega, show n + 1 - 1 = n by omega]
    simp only [mul_zero, Nat.factorial_zero, Nat.zero_sub, catalan_zero, mul_one,
      Nat.div_one]
    linarith [key n]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hd : (2 * (j + 1))! * catalan (2 * (j + 1) - 1) = 2 ^ (2 * j + 1) * (4 * j + 1)‼ := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring,
        show 2 * j + 1 + 1 - 1 = 2 * j + 1 by omega, key (2 * j + 1),
        show 2 * (2 * j + 1) - 1 = 4 * j + 1 by omega]
    rw [hd, show 4 * (j + 1) + 2 * m - 3 = 4 * j + 2 * m + 1 by omega,
      show 2 * (j + 1) + m - 1 = 2 * j + 1 + m by omega]
    have hp : ∀ i, 4 * (j + 1) - 1 + 2 * i = 4 * j + 3 + 2 * i := fun i => by omega
    simp only [hp]
    symm
    apply Nat.div_eq_of_eq_mul_left
    · positivity
    · exact prod_lemma j m

end OMA.P_arxiv_2306_07911

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main :=
  OMA.P_arxiv_2306_07911.solution_main
