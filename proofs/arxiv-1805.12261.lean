import OMAStatements.S_arxiv_1805_12261
import Mathlib

namespace OMA.P_arxiv_1805_12261

open OMA.S_arxiv_1805_12261

theorem adj_mul {A : Type*} [Ring A] (E x y : A) :
    adjoint E (x * y) = adjoint E x * y + x * adjoint E y := by
  unfold adjoint; noncomm_ring

theorem adj_add {A : Type*} [Ring A] (E x y : A) :
    adjoint E (x + y) = adjoint E x + adjoint E y := by
  unfold adjoint; noncomm_ring

theorem adj_smul {A : Type*} [Ring A] (E x : A) (n : ℕ) :
    adjoint E (n • x) = n • adjoint E x := by
  unfold adjoint; rw [smul_sub, mul_smul_comm, smul_mul_assoc]

theorem adj_zero {A : Type*} [Ring A] (E : A) : adjoint E 0 = 0 := by
  unfold adjoint; simp

theorem adj_sum {ι A : Type*} [Ring A] (E : A) (s : Finset ι) (f : ι → A) :
    adjoint E (∑ i ∈ s, f i) = ∑ i ∈ s, adjoint E (f i) := by
  unfold adjoint; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

theorem adj2_sym {A : Type*} [Ring A] (E x y : A) :
    adjoint E (adjoint E (symmetricProduct x y)) =
      symmetricProduct (adjoint E (adjoint E x)) y
      + (symmetricProduct (adjoint E x) (adjoint E y) + symmetricProduct (adjoint E x) (adjoint E y))
      + symmetricProduct x (adjoint E (adjoint E y)) := by
  unfold symmetricProduct
  simp only [adj_add, adj_mul]
  abel

theorem solution_main : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ rootVector opposite h u v E h0 hv0 hv1 hu1 hv2 p q hpq
  rw [adj_sum, adj_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [adj2_sym]
  have hp : p ≤ 2 := by omega
  interval_cases p
  · have hq : q = 2 := by omega
    subst hq
    rw [hv0, adj_zero, hv2, h0]
    simp only [symmetricProduct, two_nsmul, zero_mul, mul_zero, zero_add, add_zero, mul_add, add_mul]
    abel
  · have hq : q = 1 := by omega
    subst hq
    rw [hv1, hv1, hu1, hu1]
    simp only [symmetricProduct, two_nsmul, zero_mul, mul_zero, zero_add, add_zero]
  · have hq : q = 0 := by omega
    subst hq
    rw [hv0, adj_zero, hv2, h0]
    simp only [symmetricProduct, two_nsmul, zero_mul, mul_zero, add_zero, mul_add, add_mul]
    abel

end OMA.P_arxiv_1805_12261

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main :=
  OMA.P_arxiv_1805_12261.solution_main
