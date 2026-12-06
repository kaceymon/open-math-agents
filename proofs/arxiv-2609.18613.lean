import OMAStatements.S_arxiv_2609_18613
import Mathlib

namespace OMA.P_arxiv_2609_18613

open OMA.S_arxiv_2609_18613

lemma key_ineq (u v : ℝ) (hu : 20 ≤ u) (hv : 20 * u ≤ v) :
    u ^ 2 * v + v ^ 2 + u - u ^ 2 - v ≤ (1 / 10) * (u * v ^ 2) := by
  have h1 : u ^ 2 * v * 20 ≤ u * v * v := by
    have : 0 ≤ u * v := by nlinarith
    nlinarith
  have h2 : v ^ 2 * 20 ≤ u * v ^ 2 := by
    have : 0 ≤ v ^ 2 := sq_nonneg v
    nlinarith
  nlinarith

lemma det_eq (β₁ β₂ a N : ℝ) (ha : 0 < a) (hN : 0 < N) :
    (linearization β₁ β₂ a (N * a) (N * N * a)).det =
      β₁ * β₂ * (a ^ (β₁ - 1) * a ^ (β₂ - 1)) *
        (N ^ (β₁ - 1) * (N ^ (β₂ - 1)) ^ 2 - (N ^ (β₁ - 1)) ^ 2 * N ^ (β₂ - 1)
          - (N ^ (β₂ - 1)) ^ 2 + (N ^ (β₁ - 1)) ^ 2 + N ^ (β₂ - 1) - N ^ (β₁ - 1)) := by
  rw [Matrix.det_fin_three]
  simp only [linearization, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow (by positivity) ha.le,
    Real.mul_rpow hN.le hN.le, Real.mul_rpow (by positivity) ha.le,
    Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hN.le hN.le]
  ring

lemma diag_eq (β₁ β₂ a N : ℝ) (ha : 0 < a) (hN : 0 < N) :
    β₁ * β₂ * (N * a) ^ (β₁ - 1) * (N * N * a) ^ (β₂ - 1) =
      β₁ * β₂ * (a ^ (β₁ - 1) * a ^ (β₂ - 1)) * (N ^ (β₁ - 1) * (N ^ (β₂ - 1)) ^ 2) := by
  rw [Real.mul_rpow hN.le ha.le, Real.mul_rpow (by positivity) ha.le,
    Real.mul_rpow hN.le hN.le]
  ring

lemma pow_big (N e : ℝ) (he : 0 < e) (hN : (20 : ℝ) ^ (1 / e) ≤ N) : 20 ≤ N ^ e := by
  have h0 : (0 : ℝ) ≤ (20 : ℝ) ^ (1 / e) := by positivity
  have := Real.rpow_le_rpow h0 hN he.le
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel he.ne', Real.rpow_one] at this
  exact this

theorem solution_main : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro β₁ β₂ h1 h12
  refine ⟨max 1 (max ((20 : ℝ) ^ (1 / (β₁ - 1))) ((20 : ℝ) ^ (1 / (β₂ - β₁)))), le_max_left _ _, ?_⟩
  intro N hN a ha
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : 0 < N := by linarith
  have hA : (20 : ℝ) ^ (1 / (β₁ - 1)) ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hB : (20 : ℝ) ^ (1 / (β₂ - β₁)) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hu : 20 ≤ N ^ (β₁ - 1) := pow_big N _ (by linarith) hA
  have hw : 20 ≤ N ^ (β₂ - β₁) := pow_big N _ (by linarith) hB
  have hsplit : N ^ (β₂ - 1) = N ^ (β₂ - β₁) * N ^ (β₁ - 1) := by
    rw [← Real.rpow_add hNpos]
    ring_nf
  have hv : 20 * N ^ (β₁ - 1) ≤ N ^ (β₂ - 1) := by
    rw [hsplit]
    have : 0 ≤ N ^ (β₁ - 1) := by positivity
    nlinarith
  rw [det_eq β₁ β₂ a N ha hNpos, diag_eq β₁ β₂ a N ha hNpos]
  have hK := key_ineq _ _ hu hv
  have hc : 0 ≤ β₁ * β₂ * (a ^ (β₁ - 1) * a ^ (β₂ - 1)) := by
    have : 0 < β₁ := by linarith
    have : 0 < β₂ := by linarith
    positivity
  have : (9 / 10 : ℝ) * (N ^ (β₁ - 1) * (N ^ (β₂ - 1)) ^ 2) ≤
      N ^ (β₁ - 1) * (N ^ (β₂ - 1)) ^ 2 - (N ^ (β₁ - 1)) ^ 2 * N ^ (β₂ - 1)
          - (N ^ (β₂ - 1)) ^ 2 + (N ^ (β₁ - 1)) ^ 2 + N ^ (β₂ - 1) - N ^ (β₁ - 1) := by
    linarith
  have := mul_le_mul_of_nonneg_left this hc
  linarith

end OMA.P_arxiv_2609_18613

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main :=
  OMA.P_arxiv_2609_18613.solution_main
