import OMAStatements.S_arxiv_2607_17210
import Mathlib

namespace OMA.P_arxiv_2607_17210

open scoped InnerProductSpace

theorem solution_main : type_of% @OMA.S_arxiv_2607_17210.main := by
  intro V _ _ R α E X Y hX hY hXY
  have hYX : ⟪Y, X⟫_ℝ = 0 := by rw [real_inner_comm]; exact hXY
  have hEX : ⟪E, X⟫_ℝ = ⟪X, E⟫_ℝ := real_inner_comm X E
  simp only [OMA.S_arxiv_2607_17210.directionalCurvature, inner_add_left, inner_sub_left,
    inner_smul_left, RCLike.conj_to_real]
  rw [hX, hY, hYX, hEX]
  ring

end OMA.P_arxiv_2607_17210

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210.main :=
  OMA.P_arxiv_2607_17210.solution_main
