import OMAStatements.S_arxiv_2304_13823
import Mathlib

namespace OMA.P_arxiv_2304_13823

open OMA.S_arxiv_2304_13823

theorem loop_row (n : ℕ) [NeZero (n + 1)] (hn : 1 ≤ n) (b : Fin (n + 1) → ℚ)
    (i c : Fin (n + 1)) :
    ∑ j, Aloop (n + 1) b i j * Mloop (n + 1) b j c =
      b i * Mloop (n + 1) b i c + Mloop (n + 1) b (i + 1) c := by
  have hne : i ≠ i + 1 := by
    intro h
    have h1 : (1 : Fin (n + 1)) = 0 := by
      have := congrArg (fun x => x - i) h
      simpa using this.symm
    rw [Fin.one_eq_zero_iff] at h1
    omega
  rw [Fintype.sum_eq_add i (i + 1) hne]
  · simp [Aloop, Ne.symm hne]
  · intro x hx
    simp [Aloop, hx.1, hx.2]

theorem loop_prod_all (n : ℕ) [NeZero (n + 1)] (b : Fin (n + 1) → ℚ) (c : Fin (n + 1)) :
    ∏ t, b t = (∏ t ∈ Finset.range n, b (c + 1 + Fin.ofNat (n + 1) t)) * b c := by
  have h1 : ∏ t ∈ Finset.range (n + 1), b (c + 1 + Fin.ofNat (n + 1) t) = ∏ t, b t := by
    rw [← Fin.prod_univ_eq_prod_range (fun t => b (c + 1 + Fin.ofNat (n + 1) t))]
    simp only [Fin.ofNat_val_eq_self]
    exact Fintype.prod_equiv (Equiv.addLeft (c + 1)) _ _ (fun _ => rfl)
  rw [← h1, Finset.prod_range_succ]
  congr 2
  have h2 : Fin.ofNat (n + 1) n = -1 := by
    apply Fin.ext
    rw [Fin.val_ofNat, Fin.coe_neg_one, Nat.mod_eq_of_lt (by omega)]
  rw [h2]
  abel

theorem loop_mul (n : ℕ) [NeZero (n + 1)] (hn : 1 ≤ n) (b : Fin (n + 1) → ℚ)
    (hD : ∏ t, b t + (-1) ^ (n + 1 - 1) ≠ 0) :
    Aloop (n + 1) b * Mloop (n + 1) b = 1 := by
  rw [Nat.add_sub_cancel] at hD
  ext i c
  rw [Matrix.mul_apply, loop_row n hn b i c, Matrix.one_apply]
  by_cases hic : i = c
  · subst hic
    rw [if_pos rfl]
    have e1 : i - i = 0 := sub_self i
    have e2 : i - 1 - i = -1 := by abel
    have e3 : i - (i + 1) = -1 := by abel
    have e4 : i + 1 - 1 - i = 0 := by abel
    unfold Mloop
    rw [e1, e2, e3, e4, Fin.coe_neg_one, Nat.add_sub_cancel]
    simp only [Fin.val_zero, pow_zero, one_mul, Finset.range_zero, Finset.prod_empty, mul_one]
    rw [loop_prod_all n b i] at hD ⊢
    rw [mul_comm] at hD
    field_simp
  · rw [if_neg hic]
    set a : Fin (n + 1) := i - c with ha_def
    have ha : a ≠ 0 := sub_ne_zero.mpr hic
    have hav : a.val ≠ 0 := fun h => ha (Fin.ext h)
    have hlt := a.isLt
    have hna : -a ≠ 0 := neg_ne_zero.mpr ha
    have e1 : ((i - 1 - c : Fin (n + 1)) : ℕ) = a.val - 1 := by
      rw [show i - 1 - c = a - 1 by rw [ha_def]; abel, Fin.coe_sub_one, if_neg ha]
    have e2 : ((c - i : Fin (n + 1)) : ℕ) = n + 1 - a.val := by
      rw [show c - i = -a by rw [ha_def]; abel, Fin.val_neg, if_neg ha]
    have e3 : ((c - (i + 1) : Fin (n + 1)) : ℕ) = n - a.val := by
      rw [show c - (i + 1) = -a - 1 by rw [ha_def]; abel, Fin.coe_sub_one, if_neg hna,
        Fin.val_neg, if_neg ha]
      omega
    have e4 : ((i + 1 - 1 - c : Fin (n + 1)) : ℕ) = a.val := by
      rw [show i + 1 - 1 - c = a by rw [ha_def]; abel]
    obtain ⟨m, hm⟩ : ∃ m, a.val = m + 1 := ⟨a.val - 1, by omega⟩
    have hci : c + 1 + Fin.ofNat (n + 1) m = i := by
      have : Fin.ofNat (n + 1) m = a - 1 := by
        apply Fin.ext
        rw [Fin.val_ofNat, Fin.coe_sub_one, if_neg ha, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [this, ha_def]
      abel
    unfold Mloop
    rw [e1, e2, e3, e4, hm, Nat.add_sub_cancel, Nat.add_sub_cancel, Finset.prod_range_succ, hci]
    have hs : n + 1 - (m + 1) = (n - (m + 1)) + 1 := by omega
    rw [hs, pow_succ]
    ring

theorem chain_row (k : ℕ) (b : Fin k → ℚ) (i c : Fin k) :
    ∑ j, Achain k b i j * Mchain k b j c =
      b i * Mchain k b i c +
        ∑ j : Fin k, (if (j : ℕ) = i + 1 then Mchain k b j c else 0) := by
  have key : ∀ j, Achain k b i j * Mchain k b j c =
      (if j = i then b i * Mchain k b i c else 0) +
        (if (j : ℕ) = i + 1 then Mchain k b j c else 0) := by
    intro j
    unfold Achain
    by_cases h1 : j = i
    · subst h1
      simp
    · simp only [h1, if_false, zero_add]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib]
  simp

theorem chain_mul (k : ℕ) (b : Fin k → ℚ) (hb : ∀ t, b t ≠ 0) :
    Achain k b * Mchain k b = 1 := by
  have hB : ∏ t, b t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => hb t)
  ext i c
  rw [Matrix.mul_apply, chain_row k b i c, Matrix.one_apply]
  rcases lt_trichotomy i.val c.val with h | h | h
  · have hk : i.val + 1 < k := by have := c.isLt; omega
    have hic : i ≠ c := fun e => by rw [e] at h; omega
    rw [if_neg hic]
    have hs : ∑ j : Fin k, (if (j : ℕ) = i + 1 then Mchain k b j c else 0) =
        Mchain k b ⟨i.val + 1, hk⟩ c := by
      rw [Finset.sum_eq_single ⟨i.val + 1, hk⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro hj2
        exact hj (Fin.ext hj2)
      · simp
    rw [hs]
    have hset : Finset.univ.filter (fun t : Fin k => t < ⟨i.val + 1, hk⟩ ∨ c < t) =
        insert i (Finset.univ.filter (fun t : Fin k => t < i ∨ c < t)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter (fun t : Fin k => t < i ∨ c < t) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    unfold Mchain
    have hle1 : i ≤ c := Fin.le_def.mpr (by omega)
    have hle2 : (⟨i.val + 1, hk⟩ : Fin k) ≤ c := Fin.le_def.mpr (by simp; omega)
    rw [if_pos hle1, if_pos hle2, hset, Finset.prod_insert hnot]
    have hp : (c : ℕ) - i = ((c : ℕ) - (i.val + 1)) + 1 := by omega
    simp only
    rw [hp, pow_succ]
    ring
  · have hic : i = c := Fin.ext h
    subst hic
    rw [if_pos rfl]
    have hs : ∑ j : Fin k, (if (j : ℕ) = i + 1 then Mchain k b j i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      split_ifs with hj
      · unfold Mchain
        rw [if_neg]
        rw [Fin.le_def]
        omega
      · rfl
    rw [hs, add_zero]
    unfold Mchain
    rw [if_pos le_rfl]
    have hset : Finset.univ.filter (fun t : Fin k => t < i ∨ i < t) = Finset.univ.erase i := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Fin.lt_def, ne_eq, Fin.ext_iff, and_true]
      omega
    rw [hset, Nat.sub_self, pow_zero, one_mul, ← mul_div_assoc,
      Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact div_self hB
  · have hic : i ≠ c := fun e => by rw [e] at h; omega
    rw [if_neg hic]
    have h1 : Mchain k b i c = 0 := by
      unfold Mchain
      rw [if_neg]
      rw [Fin.le_def]
      omega
    have hs : ∑ j : Fin k, (if (j : ℕ) = i + 1 then Mchain k b j c else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      split_ifs with hj
      · unfold Mchain
        rw [if_neg]
        rw [Fin.le_def]
        omega
      · rfl
    rw [h1, hs]
    ring

theorem solution_main : type_of% @OMA.S_arxiv_2304_13823.main := by
  intro k inst hk b
  refine ⟨fun hD => ?_, fun hb => Matrix.inv_eq_right_inv (chain_mul k b hb)⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact Matrix.inv_eq_right_inv (loop_mul n (by omega) b hD)

end OMA.P_arxiv_2304_13823

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13823.main :=
  OMA.P_arxiv_2304_13823.solution_main
