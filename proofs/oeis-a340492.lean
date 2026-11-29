import OMAStatements.S_oeis_a340492
import Mathlib

/-!
Proof for A340492: `a` is defined as the stated product, so the identity holds by definition.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a340492.main := by
  intro n _
  rfl
