import OMAReductions.R_Erdos389_erdos_389_R1_H1_R2

/-!
# Erdős 389, step R1.H1.R2.H1: the cases `1 ≤ n ≤ 9`

Explicit witnesses (the least ones, OEIS A375071): `k = 1, 5, 4, 207, 206, 2475, 984, 8171, 8170`.
Each divisibility is checked by kernel arithmetic.
-/
-- Credit: @kaceymon

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos389_erdos_389_R1_H1_R2.H1 := by
  intro n h1 h9
  interval_cases n
  · exact ⟨1, le_refl _, by decide⟩
  · exact ⟨5, by norm_num, by decide⟩
  · exact ⟨4, by norm_num, by decide⟩
  · exact ⟨207, by norm_num, by decide⟩
  · exact ⟨206, by norm_num, by decide⟩
  · exact ⟨2475, by norm_num, by decide⟩
  · exact ⟨984, by norm_num, by decide⟩
  · exact ⟨8171, by norm_num, by decide⟩
  · exact ⟨8170, by norm_num, by decide⟩
