import OMAStatements.S_mse_2494916
import Mathlib

namespace OMA.P_mse_2494916

open Equiv

/-- Explicit commutator witnesses, one pair for each even permutation of five letters. -/
def witnesses : List (Perm (Fin 5) × Perm (Fin 5)) :=
  [((1 : Perm (Fin 5)), (1 : Perm (Fin 5))),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 1 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 1 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (1:Fin 5) 3 * swap (2:Fin 5) 3)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 2 * swap (1:Fin 5) 2)),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 2 * swap (1:Fin 5) 2)),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 3 * swap (1:Fin 5) 3 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 3 * swap (1:Fin 5) 3 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (1:Fin 5) 4 * swap (2:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 4 * swap (1:Fin 5) 4 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 4 * swap (1:Fin 5) 4 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (1:Fin 5) 2 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 3 * swap (1:Fin 5) 3)),
  ((swap (1:Fin 5) 2 * swap (2:Fin 5) 3), (swap (0:Fin 5) 2 * swap (1:Fin 5) 2)),
  ((swap (1:Fin 5) 2 * swap (2:Fin 5) 4), (swap (0:Fin 5) 2 * swap (1:Fin 5) 2)),
  ((swap (1:Fin 5) 2 * swap (3:Fin 5) 4), (swap (0:Fin 5) 1 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 3 * swap (1:Fin 5) 2 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 4 * swap (1:Fin 5) 2 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 4 * swap (1:Fin 5) 3 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 3 * swap (2:Fin 5) 3), (swap (0:Fin 5) 4 * swap (1:Fin 5) 4)),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 2 * swap (1:Fin 5) 3)),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 3 * swap (1:Fin 5) 4 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 4 * swap (2:Fin 5) 4), (swap (0:Fin 5) 3 * swap (1:Fin 5) 3)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 2 * swap (1:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (3:Fin 5) 4), (swap (0:Fin 5) 2 * swap (1:Fin 5) 2)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 2 * swap (1:Fin 5) 3)),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 2 * swap (1:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 3 * swap (2:Fin 5) 3)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 1 * swap (1:Fin 5) 2)),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 1 * swap (1:Fin 5) 2)),
  ((swap (1:Fin 5) 2 * swap (2:Fin 5) 3), (swap (0:Fin 5) 3 * swap (1:Fin 5) 3)),
  ((swap (1:Fin 5) 3 * swap (2:Fin 5) 3), (swap (0:Fin 5) 2 * swap (1:Fin 5) 2 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (2:Fin 5) 4), (swap (0:Fin 5) 2 * swap (1:Fin 5) 2 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (2:Fin 5) 4), (swap (0:Fin 5) 4 * swap (1:Fin 5) 4)),
  ((swap (1:Fin 5) 4 * swap (2:Fin 5) 4), (swap (0:Fin 5) 2 * swap (1:Fin 5) 2 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (2:Fin 5) 3), (swap (0:Fin 5) 2 * swap (1:Fin 5) 2 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 3 * swap (1:Fin 5) 4 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (2:Fin 5) 3), (swap (0:Fin 5) 4 * swap (1:Fin 5) 4 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 3 * swap (1:Fin 5) 2 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 1 * swap (1:Fin 5) 3 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 1 * swap (1:Fin 5) 3 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 4 * swap (2:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (2:Fin 5) 4), (swap (0:Fin 5) 1 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (2:Fin 5) 3), (swap (0:Fin 5) 1 * swap (2:Fin 5) 3)),
  ((swap (1:Fin 5) 2 * swap (3:Fin 5) 4), (swap (0:Fin 5) 1 * swap (2:Fin 5) 4)),
  ((swap (1:Fin 5) 4 * swap (2:Fin 5) 4), (swap (0:Fin 5) 4 * swap (1:Fin 5) 4 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (3:Fin 5) 4), (swap (0:Fin 5) 2 * swap (1:Fin 5) 2 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 4 * swap (1:Fin 5) 4)),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 4 * swap (1:Fin 5) 3 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (2:Fin 5) 4), (swap (0:Fin 5) 3 * swap (1:Fin 5) 3 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 4 * swap (1:Fin 5) 2 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 1 * swap (1:Fin 5) 4 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 4 * swap (3:Fin 5) 4), (swap (0:Fin 5) 1 * swap (1:Fin 5) 4 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (2:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 2 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (2:Fin 5) 3), (swap (0:Fin 5) 1 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (2:Fin 5) 4), (swap (0:Fin 5) 1 * swap (2:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (3:Fin 5) 4), (swap (0:Fin 5) 1 * swap (2:Fin 5) 3)),
  ((swap (1:Fin 5) 3 * swap (2:Fin 5) 3), (swap (0:Fin 5) 3 * swap (1:Fin 5) 3 * swap (2:Fin 5) 4 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 2 * swap (3:Fin 5) 4), (swap (0:Fin 5) 2 * swap (1:Fin 5) 2 * swap (2:Fin 5) 3 * swap (3:Fin 5) 4)),
  ((swap (1:Fin 5) 3 * swap (3:Fin 5) 4), (swap (0:Fin 5) 1 * swap (3:Fin 5) 4))]

theorem witnesses_cover : ∀ g : Perm (Fin 5), Perm.sign g = 1 →
    ∃ p ∈ witnesses, Perm.sign p.1 = 1 ∧ Perm.sign p.2 = 1 ∧
      p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = g := by
  decide +kernel

theorem solution_main : type_of% @OMA.S_mse_2494916.main := by
  intro g hg
  obtain ⟨p, -, h1, h2, h3⟩ := witnesses_cover g hg
  exact ⟨p.1, p.2, h1, h2, h3⟩

end OMA.P_mse_2494916

theorem OMA.solution : type_of% @OMA.S_mse_2494916.main :=
  OMA.P_mse_2494916.solution_main
