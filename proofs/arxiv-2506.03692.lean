import OMAStatements.S_arxiv_2506_03692
import Mathlib

open Matrix

namespace OMA.P_arxiv_2506_03692

open Matrix

lemma quad_T {ι : Type} [Fintype ι] (M A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((M * A * Mᵀ) *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Mᵀ *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

lemma quad_T1 {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((M * Mᵀ) *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

lemma lin_T {ι : Type} [Fintype ι] [DecidableEq ι] (T : (Matrix ι ι ℝ)ˣ) (b x : ι → ℝ) :
    b ⬝ᵥ x = ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) := by
  have hb : b = (T : Matrix ι ι ℝ) *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b) := by
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  conv_lhs => rw [hb]
  rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]

lemma diag_symm {ι : Type} [Fintype ι] [DecidableEq ι] (a v w : ι → ℝ) :
    v ⬝ᵥ (diagonal a *ᵥ w) = w ⬝ᵥ (diagonal a *ᵥ v) := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem solution_main : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ hex d e y c b k
  subst hA₀ hA₁
  have key1 : ∀ x, x ⬝ᵥ (((T : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ)ᵀ) *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁
      = y x ⬝ᵥ y x - c := by
    intro x
    rw [quad_T1, lin_T T b₁ x]
    show _ = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) - (d ⬝ᵥ d - c₁)
    simp only [add_dotProduct, dotProduct_add]
    rw [dotProduct_comm d ((T : Matrix ι ι ℝ)ᵀ *ᵥ x)]
    ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x₁ x₂ h
    have h' : (T : Matrix ι ι ℝ)ᵀ *ᵥ x₁ = (T : Matrix ι ι ℝ)ᵀ *ᵥ x₂ := by
      have := h
      simp only [y] at this
      exact add_right_cancel this
    have hinv : (↑T⁻¹ : Matrix ι ι ℝ)ᵀ * (T : Matrix ι ι ℝ)ᵀ = 1 := by
      rw [← transpose_mul, Units.mul_inv, transpose_one]
    have := congrArg (fun v => (↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ v) h'
    simp only [mulVec_mulVec, hinv, one_mulVec] at this
    exact this
  · intro z
    refine ⟨(↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (z - d), ?_⟩
    have hinv : (T : Matrix ι ι ℝ)ᵀ * (↑T⁻¹ : Matrix ι ι ℝ)ᵀ = 1 := by
      rw [← transpose_mul, Units.inv_mul, transpose_one]
    show (T : Matrix ι ι ℝ)ᵀ *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (z - d)) + d = z
    rw [mulVec_mulVec, hinv, one_mulVec, sub_add_cancel]
  · obtain ⟨x, hx⟩ := hex
    rw [key1 x] at hx
    have : 0 ≤ y x ⬝ᵥ y x := by
      simp only [dotProduct]
      exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    linarith
  · intro x
    refine ⟨key1 x, ?_⟩
    rw [quad_T, lin_T T b₀ x]
    show _ = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d))
      - 2 * ((diagonal a *ᵥ d - e) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d))
      + (d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀)
    generalize (T : Matrix ι ι ℝ)ᵀ *ᵥ x = u
    have h1 := diag_symm a d u
    have h2 : (diagonal a *ᵥ d) ⬝ᵥ u = u ⬝ᵥ (diagonal a *ᵥ d) := dotProduct_comm _ _
    have h3 : (diagonal a *ᵥ d) ⬝ᵥ d = d ⬝ᵥ (diagonal a *ᵥ d) := dotProduct_comm _ _
    have h4 : e ⬝ᵥ u = u ⬝ᵥ e := dotProduct_comm _ _
    simp only [mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct]
    rw [h2, h3, h1]
    ring

end OMA.P_arxiv_2506_03692

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main :=
  OMA.P_arxiv_2506_03692.solution_main
