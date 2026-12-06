import OMAStatements.S_arxiv_2011_03268
import Mathlib

namespace OMA.P_arxiv_2011_03268

open Finset

lemma geo_mul (Q a : ℕ) : ∀ b : ℕ,
    ∑ i ∈ range (a * b), Q ^ i = (∑ i ∈ range a, Q ^ i) * ∑ i ∈ range b, (Q ^ a) ^ i
  | 0 => by simp
  | b + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, geo_mul Q a b, Finset.sum_range_succ]
    rw [mul_add, ← pow_mul]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add, mul_comm]

lemma geo_mod (Q m n : ℕ) (h : Q ≡ 1 [MOD m]) : ∑ i ∈ range n, Q ^ i ≡ n [MOD m] := by
  have := Nat.ModEq.sum (s := range n) (f := fun i => Q ^ i) (g := fun _ => 1)
    (fun i _ => by simpa using h.pow i)
  simpa using this

lemma geo_pow (Q m : ℕ) (h : Q ≡ 1 [MOD m]) : ∀ b : ℕ, m ^ b ∣ ∑ i ∈ range (m ^ b), Q ^ i
  | 0 => by simp
  | b + 1 => by
    rw [pow_succ, geo_mul]
    refine mul_dvd_mul (geo_pow Q m h b) ?_
    have h1 : Q ^ m ^ b ≡ 1 [MOD m] := by simpa using h.pow (m ^ b)
    exact (Nat.modEq_zero_iff_dvd).1 ((geo_mod _ m m h1).trans (by simp [Nat.ModEq]))

lemma geo_dvd (Q m b c : ℕ) (h : Q ≡ 1 [MOD m]) (hc : m ^ b ∣ c) :
    m ^ b ∣ ∑ i ∈ range c, Q ^ i := by
  obtain ⟨e, rfl⟩ := hc
  rw [geo_mul]
  exact dvd_mul_of_dvd_left (geo_pow Q m h b) _

lemma geo_eq (Q : ℕ) : ∀ n : ℕ, (Q - 1) * (∑ i ∈ range n, Q ^ i) + 1 = Q ^ n ∨ Q = 0
  | 0 => by simp
  | n + 1 => by
    rcases Nat.eq_zero_or_pos Q with hQ | hQ
    · exact Or.inr hQ
    rcases geo_eq Q n with h | h
    · left
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      obtain ⟨r, rfl⟩ : ∃ r, Q = r + 1 := ⟨Q - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h ⊢
      nlinarith [h]
    · exact Or.inr h

lemma key (N q f : ℕ) (hcop : Nat.Coprime q N) (hf : ∀ l a : ℕ, l.Prime → l ^ a ∣ N →
    (l ∣ q - 1 → l ^ a ∣ f) ∧ Nat.totient (l ^ a) ∣ f) :
    N ∣ ∑ i ∈ range f, q ^ i := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro l a hl hla
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  obtain ⟨h1, h2⟩ := hf l a hl hla
  have hlN : l ∣ N := (dvd_pow_self l (by omega)).trans hla
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : N = 1 := by simpa [Nat.Coprime] using hcop
    subst this
    exact hl.one_lt.ne' (Nat.dvd_one.1 hlN)
  by_cases hd : l ∣ q - 1
  · have hm : q ≡ 1 [MOD l] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).2 hd).symm
    exact geo_dvd q l a f hm (h1 hd)
  · have hc : Nat.Coprime (l ^ a) (q - 1) :=
      Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hl).2 hd)
    have hql : Nat.Coprime q (l ^ a) := hcop.coprime_dvd_right hla
    obtain ⟨e, he⟩ := h2
    have hpow : q ^ f ≡ 1 [MOD l ^ a] := by
      rw [he, pow_mul]
      simpa using (Nat.ModEq.pow_totient hql).pow e
    have hge : 1 ≤ q ^ f := Nat.one_le_pow _ _ (by omega)
    have hdv : l ^ a ∣ q ^ f - 1 := (Nat.modEq_iff_dvd' hge).1 hpow.symm
    rcases geo_eq q f with hg | hg
    · have : q ^ f - 1 = (q - 1) * ∑ i ∈ range f, q ^ i := by omega
      rw [this] at hdv
      exact hc.dvd_of_dvd_mul_left hdv
    · exact absurd hg hq0

theorem solution_main : type_of% @OMA.S_arxiv_2011_03268.main := by
  intro N p q hp hpN hq1 hqN hqp d N' q' hd hN hq k _
  have hcop : Nat.Coprime q N := by
    unfold Nat.Coprime
    rw [Nat.ModEq.gcd_eq hqp]
    exact hpN
  have hS : ∑ i ∈ range (Nat.totient (N * d ^ (k + 1))), p ^ i ≡
      ∑ i ∈ range (Nat.totient (N * d ^ (k + 1))), q ^ i [MOD N] :=
    Nat.ModEq.sum fun i _ => (hqp.symm.pow i)
  refine (hS.dvd_iff (dvd_refl N)).2 (key N q _ hcop ?_)
  intro l a hl hla
  refine ⟨fun hlq => ?_, Nat.totient_dvd_of_dvd (dvd_mul_of_dvd_left hla _)⟩
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  have hlN : l ∣ N := (dvd_pow_self l (by omega)).trans hla
  have hld : l ∣ d := by rw [hd]; exact Nat.dvd_gcd hlN hlq
  have h3 : l ^ (a + 1) ∣ N * d ^ (k + 1) := by
    rw [pow_succ]
    exact mul_dvd_mul hla (dvd_pow hld (Nat.succ_ne_zero k))
  have h4 := Nat.totient_dvd_of_dvd h3
  rw [Nat.totient_prime_pow_succ hl] at h4
  exact (Dvd.intro _ rfl).trans h4

end OMA.P_arxiv_2011_03268

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_03268.main :=
  OMA.P_arxiv_2011_03268.solution_main
