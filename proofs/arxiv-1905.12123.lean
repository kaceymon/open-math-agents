import OMAStatements.S_arxiv_1905_12123
import Mathlib

namespace OMA.P_arxiv_1905_12123

open MeasureTheory
open scoped ENNReal
open OMA.S_arxiv_1905_12123

theorem nat_le_one_of_mul (n : ℕ) (h : n * (n - 1) = 0) : n ≤ 1 := by
  rcases Nat.mul_eq_zero.mp h with h | h <;> omega

theorem solution_main : type_of% @OMA.S_arxiv_1905_12123.main := by
  intro Ω _ μ _ a ha ha' m hm hpair
  rw [ae_all_iff]
  intro x
  have h := hpair x x
  have hdet : Matrix.det !![sineKernel a x x, sineKernel a x x;
      sineKernel a x x, sineKernel a x x] = 0 := by
    rw [Matrix.det_fin_two_of]; ring
  rw [hdet, mul_zero, ENNReal.ofReal_zero] at h
  have hmeas : Measurable fun ω => jointCount m x x ω := by
    unfold jointCount
    have hf : Measurable fun n : ℕ => ((n * (if x = x then n - 1 else n) : ℕ) : ℝ≥0∞) :=
      measurable_from_nat
    exact hf.comp (hm x)
  rw [lintegral_eq_zero_iff hmeas] at h
  filter_upwards [h] with ω hω
  have h2 : jointCount m x x ω = 0 := hω
  unfold jointCount at h2
  simp only [if_true] at h2
  have h3 : m ω x * (m ω x - 1) = 0 := by exact_mod_cast h2
  exact nat_le_one_of_mul _ h3

end OMA.P_arxiv_1905_12123

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123.main :=
  OMA.P_arxiv_1905_12123.solution_main
