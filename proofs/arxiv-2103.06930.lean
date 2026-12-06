import OMAStatements.S_arxiv_2103_06930
import Mathlib

open scoped TensorProduct

namespace OMA.P_arxiv_2103_06930

open OMA.S_arxiv_2103_06930

theorem classOf_pow {G : Type*} [Group G] (g : G) (n : ℕ) :
    classOf (g ^ n) = (n : ℚ) • classOf g := by
  unfold classOf
  rw [map_pow, ofMul_pow, TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]

theorem solution_main : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  apply le_antisymm
  · apply Submodule.span_mono
    exact Set.image_mono (fun x hx => hx.1)
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨n, hn, -, hU⟩ :=
      Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := U)) k
    have hmem : classOf (k ^ n) ∈ Submodule.span ℚ (classOf '' (↑(K ⊓ U) : Set G)) :=
      Submodule.subset_span ⟨k ^ n, ⟨K.pow_mem hk n, hU⟩, rfl⟩
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have h := Submodule.smul_mem _ ((n : ℚ)⁻¹) hmem
    rw [classOf_pow, smul_smul, inv_mul_cancel₀ hn', one_smul] at h
    exact h

end OMA.P_arxiv_2103_06930

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main :=
  OMA.P_arxiv_2103_06930.solution_main
