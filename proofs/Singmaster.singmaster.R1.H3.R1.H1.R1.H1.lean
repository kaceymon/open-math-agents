import OMAReductions.R_Singmaster_singmaster_R1_H3_R1_H1_R1

-- Step Singmaster.singmaster.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Singmaster.singmaster.R1.H3.R1.H1.R1
-- Credit: @kaceymon
-- Idea: p^(v_p C(n,k)) <= n (Nat.pow_factorization_choose_le), so its choose s is <= C(n,s) <= C(n,k) since s <= k <= n/2.

private theorem OMA.Singmaster_H1_mono_aux (n s : ℕ) : ∀ j, s ≤ j → j ≤ n / 2 → n.choose s ≤ n.choose j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ j hsj ih =>
    intro hj
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem OMA.solution : OMA.R_Singmaster_singmaster_R1_H3_R1_H1_R1.H1 := by
  intro n k s p hn hs hk
  calc (p ^ (n.choose k).factorization p).choose s ≤ n.choose s :=
        Nat.choose_le_choose s (Nat.pow_factorization_choose_le hn)
    _ ≤ n.choose k := OMA.Singmaster_H1_mono_aux n s k hs (by omega)
