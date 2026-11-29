import OMAStatements.S_oeis_a126237
import Mathlib

/-!
Proof for A126237: the closed form `a` is defined by the stated case split, so the identity holds
by unfolding the definition.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a126237.main := by
  intro n _
  rfl
