import OMAStatements.S_arxiv_2202_05706
import Mathlib

namespace OMA.P_arxiv_2202_05706

open OMA.S_arxiv_2202_05706

theorem no_self_descendant {V : Type} (parent : V → V) (root a : V)
    (hroot : parent root = root) (hreach : ∀ v, ∃ k, parent^[k] v = root)
    (ha : a ≠ root) : ¬ descendant parent a a := by
  rintro ⟨k, hk, hk'⟩
  obtain ⟨m, hm⟩ := hreach a
  have h1 : parent^[k * m] a = a := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hk' m
  have h2 : parent^[(k * m - m) + m] a = root := by
    rw [Function.iterate_add_apply, hm, Function.iterate_fixed hroot]
  have h3 : k * m - m + m = k * m := by
    have : m ≤ k * m := Nat.le_mul_of_pos_left m hk
    omega
  rw [h3, h1] at h2
  exact ha h2

theorem solution_main : type_of% @OMA.S_arxiv_2202_05706.main := by
  intro V _ T w lv _ _
  constructor
  · refine ⟨{ toEquiv := w, map_rel_iff' := ?_ }, fun v => rfl⟩
    intro a b
    simp only [inversionGraph, compatibility, Equiv.symm_apply_apply]
    have key : ∀ x y : ℕ,
        ((Fintype.card V : ℤ) - (y : ℤ) < (Fintype.card V : ℤ) - (x : ℤ) ↔ x < y) := by
      intro x y
      omega
    rw [key, key]
    tauto
  · intro root parent _ hroot _ hreach
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    rintro ⟨a, b⟩
    simp only
    constructor
    · rintro ⟨ha, _, hd, hA, hw⟩
      refine ⟨ha, hd, ?_, hA⟩
      rcases hw with hw | ⟨hw, _⟩
      · exact hw
      · exfalso
        have hba : b = a := w.injective hw
        subst hba
        exact no_self_descendant parent root b hroot hreach ha hd
    · rintro ⟨ha, hd, hw, hA⟩
      refine ⟨ha, ?_, hd, hA, Or.inl hw⟩
      rintro rfl
      obtain ⟨k, _, hk'⟩ := hd
      rw [Function.iterate_fixed hroot] at hk'
      exact ha hk'.symm

end OMA.P_arxiv_2202_05706

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_05706.main :=
  OMA.P_arxiv_2202_05706.solution_main
