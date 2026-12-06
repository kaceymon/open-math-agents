import OMAStatements.S_arxiv_1904_08346
import Mathlib

namespace OMA.P_arxiv_1904_08346

open OMA.S_arxiv_1904_08346

theorem rel_zero {n : ℕ} (i : Fin n) :
    generator i ^ 2 + 2 * generator i *
      ∑ j ∈ Finset.univ.filter (· < i), generator j = 0 := by
  have h : (MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
      ∑ j ∈ Finset.univ.filter (· < i), MvPolynomial.X j : MvPolynomial (Fin n) ℂ)
        ∈ relations n := Ideal.subset_span ⟨i, rfl⟩
  have h2 := (Ideal.Quotient.eq_zero_iff_mem).2 h
  rw [map_add, map_mul, map_mul, map_pow, map_sum, map_ofNat] at h2
  exact h2

theorem gen_mul_mem {n : ℕ} (i : Fin n) : ∀ s : Finset (Fin n),
    generator i * squarefree s ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
  intro s
  by_cases hi : i ∈ s
  · have hrel := rel_zero i
    have hs : squarefree s = generator i * squarefree (s.erase i) := by
      unfold squarefree
      rw [Finset.mul_prod_erase s _ hi]
    have key : generator i * squarefree s =
        -(∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s +
          ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s) := by
      rw [← Finset.sum_mul, hs]
      linear_combination (squarefree (s.erase i)) * hrel
    have hsum : ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s
        ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) :=
      Submodule.sum_mem _ fun j hj => ih j (Finset.mem_filter.1 hj).2 s
    rw [key]
    exact Submodule.neg_mem _ (Submodule.add_mem _ hsum hsum)
  · have : generator i * squarefree s = squarefree (insert i s) := by
      unfold squarefree
      rw [Finset.prod_insert hi]
    rw [this]
    exact Submodule.subset_span ⟨_, rfl⟩

theorem gen_mul_mem' {n : ℕ} (i : Fin n) (m : DotLine n)
    (hm : m ∈ Submodule.span ℂ (Set.range (squarefree (n := n)))) :
    generator i * m ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact gen_mul_mem i s
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

theorem span_eq_top (n : ℕ) :
    Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ := by
  rw [eq_top_iff]
  suffices hall : ∀ p : MvPolynomial (Fin n) ℂ, Ideal.Quotient.mk (relations n) p
      ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) by
    intro x _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hall p
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : (Ideal.Quotient.mk (relations n) (MvPolynomial.C a) : DotLine n)
        = a • squarefree (∅ : Finset (Fin n)) := by
      rw [squarefree, Finset.prod_empty, ← Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h1]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨_, rfl⟩)
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | mul_X p k hp =>
    rw [map_mul, mul_comm]
    exact gen_mul_mem' k _ hp

theorem solution_main : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  refine ⟨span_eq_top n, ?_⟩
  have h := finrank_range_le_card (R := ℂ) (squarefree (n := n))
  unfold Set.finrank at h
  rw [span_eq_top n, finrank_top] at h
  simpa [Fintype.card_finset, Fintype.card_fin] using h

end OMA.P_arxiv_1904_08346

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main :=
  OMA.P_arxiv_1904_08346.solution_main
