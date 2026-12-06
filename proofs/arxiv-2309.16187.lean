import OMAStatements.S_arxiv_2309_16187
import Mathlib

namespace OMA.P_arxiv_2309_16187

open OMA.S_arxiv_2309_16187

lemma aug_surj (n : ℕ) (hn : 0 < n) : Function.Surjective (augmentation n) := by
  intro z
  refine ⟨Pi.single ⟨0, hn⟩ z, ?_⟩
  change (∑ i, Pi.single (⟨0, hn⟩ : Fin n) z i) = z
  simp

lemma finrank_ker (n : ℕ) (hn : 0 < n) : Module.finrank ℤ (augmentation n).ker = n - 1 := by
  have h := LinearMap.rank_eq_of_surjective (aug_surj n hn)
  rw [rank_fin_fun, Module.rank_self, ← Module.finrank_eq_rank] at h
  have h2 : n = 1 + Module.finrank ℤ (augmentation n).ker := by exact_mod_cast h
  omega

theorem solution_main : type_of% @OMA.S_arxiv_2309_16187.main := by
  intro n hn
  have hk := finrank_ker n hn
  have hd : Module.finrank ℤ (Module.Dual ℤ (augmentation n).ker) = n - 1 := by
    rw [← hk]
    exact (Module.Free.chooseBasis ℤ (augmentation n).ker).toDualEquiv.finrank_eq.symm
  refine ⟨FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simpa using hd), hd⟩

end OMA.P_arxiv_2309_16187

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16187.main :=
  OMA.P_arxiv_2309_16187.solution_main
