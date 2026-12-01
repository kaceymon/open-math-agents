import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R3

namespace OMA.P_Erdos1052_R3_H2_R3_H3_R1_H4_R3_H1

theorem key (p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h : Even e ∨ p % 4 = 1) :
    (1 + p ^ e).factorization 2 = 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have h4 : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h
    · have hsq : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
      norm_num
    · rw [Nat.pow_mod, h, one_pow]
      norm_num
  obtain ⟨m, hm⟩ : ∃ m, 1 + p ^ e = 2 * (2 * m + 1) := ⟨p ^ e / 4, by omega⟩
  have hmul : padicValNat 2 (2 * (2 * m + 1)) = padicValNat 2 2 + padicValNat 2 (2 * m + 1) :=
    padicValNat.mul (by norm_num) (by omega)
  have hz : padicValNat 2 (2 * m + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [hm, Nat.factorization_def _ Nat.prime_two, hmul, hz, padicValNat.self (by norm_num)]

end OMA.P_Erdos1052_R3_H2_R3_H3_R1_H4_R3_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R3.H1 :=
  OMA.P_Erdos1052_R3_H2_R3_H3_R1_H4_R3_H1.key
