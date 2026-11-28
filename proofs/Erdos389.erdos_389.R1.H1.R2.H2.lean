import OMAReductions.R_Erdos389_erdos_389_R1_H1_R2

/-!
# Erdős 389, step R1.H1.R2.H2: divisibility forces the smooth block and the small-prime inequalities

For a prime `p ≤ B` the inequality is monotonicity of the valuation under divisibility.
For a prime `p > B` every factor is below `p²`, so each valuation counts the multiples of `p` in a
block of `k` consecutive integers. Writing `k = p Q + r`, if `p ∣ k + s` with `(n-1)/2 < s ≤ n-1`
then `s = p - r`, the left block contains `Q + 1` multiples and the right block only `Q`,
contradicting the divisibility.
-/
-- Credit: @kaceymon

namespace OMA.Helpers389

theorem count (a k p : ℕ) (ha : 1 ≤ a) :
    ((Finset.range k).filter (fun i => p ∣ a + i)).card = (a - 1 + k) / p - (a - 1) / p := by
  have h := Nat.card_multiples (a - 1 + k) p
  have h0 := Nat.card_multiples (a - 1) p
  rw [Finset.card_filter] at h h0
  rw [Finset.sum_range_add] at h
  rw [Finset.card_filter]
  have e : ∀ i, a - 1 + i + 1 = a + i := fun i => by omega
  simp only [e] at h
  omega

theorem val (p x N : ℕ) (hp : p.Prime) (hx : x ≠ 0) (hxN : x ≤ N) (hN : N < p * p) :
    x.factorization p = if p ∣ x then 1 else 0 := by
  split_ifs with h
  · have h1 : 1 ≤ x.factorization p := (hp.dvd_iff_one_le_factorization hx).mp h
    have h2 : x.factorization p < 2 := by
      by_contra h2
      push Not at h2
      have h3 : p ^ 2 ∣ x := (hp.pow_dvd_iff_le_factorization hx).mpr h2
      have h4 := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) h3
      rw [sq] at h4
      omega
    omega
  · exact Nat.factorization_eq_zero_of_not_dvd h

theorem prod (a k p N : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hN : a + k - 1 ≤ N)
    (hNp : N < p * p) :
    (∏ i ∈ Finset.range k, (a + i)).factorization p =
      ((Finset.range k).filter (fun i => p ∣ a + i)).card := by
  rw [Nat.factorization_prod (fun i _ => by omega), Finsupp.finsetSum_apply, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact val p (a + i) N hp (by omega) (by omega) hNp

end OMA.Helpers389

theorem OMA.solution : OMA.R_Erdos389_erdos_389_R1_H1_R2.H2 := by
  intro n k hn hk hdvd
  have hL : ∏ i ∈ Finset.range k, (n + i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
  have hR : ∏ i ∈ Finset.range k, (n + k + i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
  have hle := (Nat.factorization_le_iff_dvd hL hR).mpr hdvd
  refine ⟨?_, ?_⟩
  · intro s hs1 hs2 p hp hps
    by_contra hB
    push Not at hB
    have hpn : n - 1 < p := lt_of_le_of_lt (le_max_left _ _) hB
    have hpsq : Nat.sqrt (n + 2 * k - 1) < p := lt_of_le_of_lt (le_max_right _ _) hB
    have hpp : n + 2 * k - 1 < p * p := Nat.sqrt_lt.mp hpsq
    have h := hle p
    rw [OMA.Helpers389.prod n k p (n + 2 * k - 1) hp hn (by omega) hpp,
      OMA.Helpers389.prod (n + k) k p (n + 2 * k - 1) hp (by omega) (by omega) hpp,
      OMA.Helpers389.count n k p hn, OMA.Helpers389.count (n + k) k p (by omega)] at h
    have hp0 : 0 < p := hp.pos
    have h0 : (n - 1) / p = 0 := Nat.div_eq_of_lt hpn
    obtain ⟨Q, r, hr, hk'⟩ : ∃ Q r, r < p ∧ k = p * Q + r :=
      ⟨k / p, k % p, Nat.mod_lt _ hp0, (Nat.div_add_mod k p).symm⟩
    -- p ∣ k + s with 1 ≤ s < p forces r + s = p
    have hrs : r + s = p := by
      have hd : p ∣ r + s := by
        have : k + s = p * Q + (r + s) := by omega
        rw [this] at hps
        exact (Nat.dvd_add_right (Dvd.intro Q rfl)).mp hps
      obtain ⟨c, hc⟩ := hd
      have hc1 : c ≠ 0 := by rintro rfl; omega
      have hc2 : c < 2 := by
        by_contra hc2
        push Not at hc2
        have : p * 2 ≤ p * c := Nat.mul_le_mul_left p hc2
        omega
      have hc3 : c = 1 := by omega
      rw [hc3, mul_one] at hc
      exact hc
    have e1 : n - 1 + k = p * Q + (n - 1 + r) := by omega
    have e2 : n + k - 1 + k = p * (2 * Q) + (n - 1 + 2 * r) := by
      have : p * (2 * Q) = 2 * (p * Q) := by ring
      omega
    have e3 : n + k - 1 = p * Q + (n - 1 + r) := by omega
    rw [h0, e1, e2, e3, Nat.mul_add_div hp0, Nat.mul_add_div hp0] at h
    have hd1 : (n - 1 + r) / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hd2 : (n - 1 + 2 * r) / p < 2 := Nat.div_lt_of_lt_mul (by omega)
    rw [hd1] at h
    generalize (n - 1 + 2 * r) / p = D at hd2 h
    omega
  · intro p hp _
    rw [← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp]
    exact hle p

