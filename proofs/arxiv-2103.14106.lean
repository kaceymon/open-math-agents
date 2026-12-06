import OMAStatements.S_arxiv_2103_14106
import Mathlib

namespace OMA.P_arxiv_2103_14106

theorem degree_set_eq (n d : ℕ) :
    {m : Fin n →₀ ℕ | m.degree = d} =
      ((Finset.univ : Finset (Fin n)).finsuppAntidiag d : Set (Fin n →₀ ℕ)) := by
  ext m
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

theorem hilbert_eq (K : Type) [Field K] (n d : ℕ) :
    OMA.S_arxiv_2103_14106.hilbert K n d = (n + d - 1).choose d := by
  unfold OMA.S_arxiv_2103_14106.hilbert
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported, degree_set_eq]
  change Module.finrank K (MvPolynomial.restrictSupport K
    (((Finset.univ : Finset (Fin n)).finsuppAntidiag d : Set (Fin n →₀ ℕ)))) = _
  rw [Module.finrank_eq_card_basis
    (MvPolynomial.basisRestrictSupport K
      (((Finset.univ : Finset (Fin n)).finsuppAntidiag d : Set (Fin n →₀ ℕ))))]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin]

theorem solution_main : type_of% @OMA.S_arxiv_2103_14106.main := by
  intro K _ n d hn _
  refine ⟨hilbert_eq K n d, ?_⟩
  rw [hilbert_eq]
  congr 1
  omega

end OMA.P_arxiv_2103_14106

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106.main :=
  OMA.P_arxiv_2103_14106.solution_main
