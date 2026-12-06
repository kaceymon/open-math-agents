import OMAStatements.S_arxiv_2005_09877
import Mathlib

namespace OMA.P_arxiv_2005_09877

open OMA.S_arxiv_2005_09877

theorem solution_main : type_of% @OMA.S_arxiv_2005_09877.main := by
  intro l₁ l₂ m₁ m₂ n₁ n₂ n₃ _ _ _ _ _ _ _ hsum
  unfold lrCoefficient
  have hset : hiveInterior l₁ l₂ m₁ m₂ n₁ n₂ =
      Set.Icc
        (max (m₁ - l₂) (max m₂ (max (n₁ - l₁)
          (max (m₁ - n₃) (max (n₂ - l₂) (m₁ + m₂ - n₂))))) + (l₁ + l₂))
        (min m₁ (min (n₁ - l₂) (m₁ + m₂ - n₃)) + (l₁ + l₂)) := by
    ext x
    simp only [hiveInterior, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · intro h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
      constructor
      · have : max (m₁ - l₂) (max m₂ (max (n₁ - l₁)
          (max (m₁ - n₃) (max (n₂ - l₂) (m₁ + m₂ - n₂))))) ≤ x - (l₁ + l₂) := by
          simp only [max_le_iff]
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        omega
      · have : x - (l₁ + l₂) ≤ min m₁ (min (n₁ - l₂) (m₁ + m₂ - n₃)) := by
          simp only [le_min_iff]
          refine ⟨by omega, by omega, by omega⟩
        omega
    · rintro ⟨h1, h2⟩
      have a : max (m₁ - l₂) (max m₂ (max (n₁ - l₁)
          (max (m₁ - n₃) (max (n₂ - l₂) (m₁ + m₂ - n₂))))) ≤ x - (l₁ + l₂) := by omega
      have b : x - (l₁ + l₂) ≤ min m₁ (min (n₁ - l₂) (m₁ + m₂ - n₃)) := by omega
      simp only [max_le_iff] at a
      simp only [le_min_iff] at b
      omega
  rw [hset, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc, Int.card_Icc]
  congr 1
  ring

end OMA.P_arxiv_2005_09877

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09877.main :=
  OMA.P_arxiv_2005_09877.solution_main
