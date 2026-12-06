import OMAStatements.S_arxiv_1808_05156
import Mathlib

namespace OMA.P_arxiv_1808_05156
open Matrix
open OMA.S_arxiv_1808_05156

lemma det_transition (p q : ℝ) : (transition p q).det = p * q := by
  rw [transition, Matrix.det_fin_two_of]
  ring

lemma det_basis (ψ ϕ : ℕ → ℝ) (hψ : ∀ t, ψ t ≠ 0) (hϕ : ∀ t, ϕ t ≠ 0) :
    ∀ t, (basis ψ ϕ t).det ≠ 0
  | 0 => by simp [basis]
  | t + 1 => by
    rw [basis, Matrix.det_mul, det_transition]
    exact mul_ne_zero (mul_ne_zero (hψ _) (hϕ _)) (det_basis ψ ϕ hψ hϕ t)

lemma key (n : ℕ) (ψ ϕ φ : ℕ → ℝ) (k : ℕ → Fin n) (d : ℕ → ℝ)
    (s : Fin n → ℝ) (hψ : ∀ t, ψ t ≠ 0) (hϕ : ∀ t, ϕ t ≠ 0) (j : Fin n) :
    ∀ t, basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t =
      ![mix (ψ t) (basic n ψ ϕ φ k d s j t).1 (basic n ψ ϕ φ k d s j t).2,
        (basic n ψ ϕ φ k d s j t).2]
  | 0 => by
    funext i
    fin_cases i <;> simp [basis, stored, basic, mix] <;> ring
  | t + 1 => by
    have hu : IsUnit (basis ψ ϕ (t + 1)).det :=
      isUnit_iff_ne_zero.mpr (det_basis ψ ϕ hψ hϕ (t + 1))
    have ih := key n ψ ϕ φ k d s hψ hϕ j t
    rw [stored, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mulVec]
    have h2 : basis ψ ϕ (t + 1) *ᵥ stored n ψ ϕ φ k d s j t =
        transition (ψ (t + 1)) (ϕ t) *ᵥ (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) := by
      rw [Matrix.mulVec_mulVec]
      rfl
    rw [h2, ih]
    funext i
    fin_cases i <;>
      simp [transition, basic, mix] <;> (try split_ifs) <;> ring

theorem solution_main : type_of% @OMA.S_arxiv_1808_05156.main := by
  intro n ψ ϕ φ k d s hψ hϕ t j
  have h := key n ψ ϕ φ k d s hψ hϕ j t
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  refine ⟨?_, h0, h1, ?_⟩
  · rw [h0, h1, mix]
    field_simp [hψ t]
    ring
  · rw [h0, h1]

end OMA.P_arxiv_1808_05156

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05156.main :=
  OMA.P_arxiv_1808_05156.solution_main
