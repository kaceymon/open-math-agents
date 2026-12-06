import OMAStatements.S_arxiv_1902_09642
import Mathlib

namespace OMA.P_arxiv_1902_09642

open OMA.S_arxiv_1902_09642

theorem julia_closed (R : Sphere → Sphere) : IsClosed (julia R) := by
  unfold julia
  rw [isClosed_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨U, hU, hzU, hE⟩
  exact ⟨U, fun y hy => ⟨U, hU, hy, hE⟩, hU, hzU⟩

theorem smul_inv_smul' (m : Matrix.GeneralLinearGroup (Fin 2) ℂ) (x : Sphere) :
    m • (m⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel, one_smul]

theorem inv_smul_smul' (m : Matrix.GeneralLinearGroup (Fin 2) ℂ) (x : Sphere) :
    m⁻¹ • (m • x) = x := by
  rw [smul_smul, inv_mul_cancel, one_smul]

theorem symm_eq (R : Sphere → Sphere) :
    symmetries R = ⋂ x ∈ julia R, ({g : Rotation | g.val.1 x ∈ julia R} ∩
      {g : Rotation | g.val.2 x ∈ julia R}) := by
  ext ⟨g, hg⟩
  obtain ⟨m, rfl⟩ := hg
  simp only [symmetries, evaluation, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · intro h x hx
    refine ⟨?_, ?_⟩
    · rw [← h]; exact Set.mem_image_of_mem _ hx
    · rw [← h] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [inv_smul_smul']
      exact hy
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact (h y hy).1
    · intro x hx
      exact ⟨m.val⁻¹ • x, (h x hx).2, smul_inv_smul' _ _⟩

theorem solution_main : type_of% @OMA.S_arxiv_1902_09642.main := by
  intro R _
  rw [symm_eq]
  refine isClosed_biInter fun x _ => IsClosed.inter ?_ ?_
  · exact (julia_closed R).preimage
      ((continuous_apply x).comp (continuous_fst.comp continuous_subtype_val))
  · exact (julia_closed R).preimage
      ((continuous_apply x).comp (continuous_snd.comp continuous_subtype_val))

end OMA.P_arxiv_1902_09642

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_09642.main :=
  OMA.P_arxiv_1902_09642.solution_main
