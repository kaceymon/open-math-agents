import OMAStatements.S_arxiv_2306_12308
import Mathlib

namespace OMA.P_arxiv_2306_12308

theorem solution_main : type_of% @OMA.S_arxiv_2306_12308.main := by
  intro M t hM ht hte
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ t = u ^ 2 :=
    ⟨Real.sqrt t, Real.sqrt_nonneg _, (Real.sq_sqrt ht).symm⟩
  rw [Real.sqrt_sq hu, Real.log_pow]
  push_cast
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hMu : 0 ≤ (M ^ 2 - 1) * (u - 1) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rcases eq_or_lt_of_le hu with h0 | hpos
  · subst h0
    simp
    nlinarith
  rcases le_or_gt u 4 with h4 | h4
  · have hL : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hpos
    have h1 : u ^ 2 * Real.log u ≤ u ^ 2 * (u - 1) :=
      mul_le_mul_of_nonneg_left hL (sq_nonneg u)
    have h2 : 0 ≤ (u - 1) ^ 2 * (4 - u) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  · have hq : Real.log (u / 4) ≤ u / 4 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hpos.ne' (by norm_num)] at hq
    have h44 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hl2 := Real.log_two_lt_d9
    have hL : Real.log u ≤ 2 / 5 + u / 4 := by linarith
    have hk : Real.log u * (2 * u - 1) ≤ u * (u - 1) := by
      have := mul_le_mul_of_nonneg_right hL (show (0 : ℝ) ≤ 2 * u - 1 by linarith)
      nlinarith
    have hlog : Real.log (u ^ 2) ≤ 8 * M ^ 2 :=
      (Real.log_le_iff_le_exp (by positivity)).2 hte
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have h3 : (2 * Real.log u + 1) * (u - 1) ^ 2 ≤ (8 * M ^ 2 + 1) * (u - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    nlinarith

end OMA.P_arxiv_2306_12308

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308.main :=
  OMA.P_arxiv_2306_12308.solution_main
