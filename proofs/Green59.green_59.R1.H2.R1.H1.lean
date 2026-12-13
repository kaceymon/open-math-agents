import OMAReductions.R_Green59_green_59_R1_H2_R1

-- Step Green59.green_59.R1.H2.R1.H1: hypothesis H1 of reduction Green59.green_59.R1.H2.R1
-- Credit: @kaceymon
-- Idea: primeFactors (p*a) = {p} ∪ primeFactors a for prime p and a > 0.

theorem OMA.solution : OMA.R_Green59_green_59_R1_H2_R1.H1 := by
  intro j N p a hp hpN ha h q hq
  rw [Nat.primeFactors_mul hp.ne_zero ha.ne', hp.primeFactors, Finset.mem_union, Finset.mem_singleton] at hq
  rcases hq with rfl | hq
  · exact hpN
  · exact h q hq
