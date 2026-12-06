import OMAStatements.S_arxiv_2101_01674
import Mathlib

namespace OMA.P_arxiv_2101_01674

open Complex

/-- Sum over the even or odd residues below 2k collapses to a sum over k terms. -/
lemma range_parity_sum (w : ℂ) (s : ℕ) (hs : s ≤ 1) (k : ℕ) :
    (∑ m ∈ Finset.range (2 * k), if m % 2 = s then w ^ m else 0) =
      ∑ t ∈ Finset.range k, w ^ (2 * t + s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    have h1 : (2 * k) % 2 = 0 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    rw [h1, h2]
    interval_cases s <;> simp

lemma geom_part_one (w : ℂ) (s p : ℕ) (hw : w ^ 2 = 1) :
    (∑ t ∈ Finset.range p, w ^ (2 * t + s)) = p * w ^ s := by
  have : ∀ t, w ^ (2 * t + s) = w ^ s := by
    intro t
    rw [pow_add, pow_mul, hw, one_pow, one_mul]
  simp [this]

lemma geom_part_zero (w : ℂ) (s p : ℕ) (hw : w ^ 2 ≠ 1) (h2p : w ^ (2 * p) = 1) :
    (∑ t ∈ Finset.range p, w ^ (2 * t + s)) = 0 := by
  have e : (∑ t ∈ Finset.range p, w ^ (2 * t + s)) =
      w ^ s * ∑ t ∈ Finset.range p, (w ^ 2) ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← pow_mul, ← pow_add]
    ring_nf
  have g := geom_sum_mul (w ^ 2) p
  rw [← pow_mul, h2p, sub_self] at g
  have hne : w ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hw
  have : (∑ t ∈ Finset.range p, (w ^ 2) ^ t) = 0 := by
    rcases mul_eq_zero.mp g with h | h
    · exact h
    · exact absurd h hne
  rw [e, this, mul_zero]

/-- The decomposition of the full parity sum over [0, 2p). -/
lemma split_full (p : ℕ) (hp : 2 ≤ p) (f : ℕ → ℂ) :
    (∑ m ∈ Finset.range (2 * p), f m) =
      f 0 + (∑ m ∈ Finset.Icc 1 (p - 1), f m) + f p +
        (∑ m ∈ Finset.Icc (p + 1) (2 * p - 1), f m) := by
  have e1 : Finset.Icc 1 (p - 1) = Finset.Ico 1 p := by
    ext x; simp; omega
  have e2 : Finset.Icc (p + 1) (2 * p - 1) = Finset.Ico (p + 1) (2 * p) := by
    ext x; simp; omega
  rw [e1, e2, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive f (show 0 ≤ 1 by omega) (show 1 ≤ 2 * p by omega),
    ← Finset.sum_Ico_consecutive f (show 1 ≤ p by omega) (show p ≤ 2 * p by omega),
    ← Finset.sum_Ico_consecutive f (show p ≤ p + 1 by omega) (show p + 1 ≤ 2 * p by omega),
    Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.sum_singleton,
    Finset.sum_singleton]
  ring

lemma inv_pow_eq (w : ℂ) (p m : ℕ) (h2p : w ^ (2 * p) = 1) (hm : m ≤ 2 * p) :
    w⁻¹ ^ m = w ^ (2 * p - m) := by
  have : w ^ (2 * p - m) * w ^ m = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hm, h2p]
  rw [inv_pow]
  exact (eq_inv_of_mul_eq_one_left this).symm

/-- Symmetrised parity sum. -/
lemma P_formula (p s : ℕ) (hp : 2 ≤ p) (hs : s ≤ 1) (w : ℂ) (h2p : w ^ (2 * p) = 1) :
    (∑ m ∈ (Finset.Icc 1 (p - 1)).filter (fun m => m % 2 = s), (w ^ m + w⁻¹ ^ m)) =
      (∑ t ∈ Finset.range p, w ^ (2 * t + s)) - (if s = 0 then 1 else 0) -
        (if p % 2 = s then w ^ p else 0) := by
  rw [Finset.sum_add_distrib]
  have hrefl : (∑ m ∈ (Finset.Icc 1 (p - 1)).filter (fun m => m % 2 = s), w⁻¹ ^ m) =
      ∑ m ∈ (Finset.Icc (p + 1) (2 * p - 1)).filter (fun m => m % 2 = s), w ^ m := by
    refine Finset.sum_nbij' (fun m => 2 * p - m) (fun m => 2 * p - m) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp [Finset.mem_filter] at ha ⊢
      omega
    · intro a ha
      simp [Finset.mem_filter] at ha ⊢
      omega
    · intro a ha
      simp [Finset.mem_filter] at ha
      omega
    · intro a ha
      simp [Finset.mem_filter] at ha
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      exact inv_pow_eq w p a h2p (by omega)
  rw [hrefl, ← range_parity_sum w s hs p, split_full p hp, Finset.sum_filter,
    Finset.sum_filter]
  have h0 : (if (0 : ℕ) % 2 = s then w ^ (0 : ℕ) else 0) = (if s = 0 then 1 else 0) := by
    by_cases h : s = 0
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]
  rw [h0]
  ring

/-- The basic root of unity. -/
noncomputable def zz (p r : ℕ) : ℂ := Complex.exp ((r : ℂ) * (Real.pi : ℂ) / p * Complex.I)

lemma exp_term (p r : ℕ) (c : ℂ) (m : ℕ) :
    Complex.exp (c * m * r * Real.pi / p * Complex.I) =
      Complex.exp (c * ((r : ℂ) * (Real.pi : ℂ) / p * Complex.I)) ^ m := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

lemma exp_nat (p r n : ℕ) :
    Complex.exp ((n : ℂ) * ((r : ℂ) * (Real.pi : ℂ) / p * Complex.I)) = zz p r ^ n := by
  rw [Complex.exp_nat_mul]
  rfl

lemma exp_negnat (p r n : ℕ) :
    Complex.exp (-(n : ℂ) * ((r : ℂ) * (Real.pi : ℂ) / p * Complex.I)) = (zz p r ^ n)⁻¹ := by
  rw [neg_mul, Complex.exp_neg, exp_nat]

lemma zz_pow_two_p (p r : ℕ) (hp : 2 ≤ p) (n : ℕ) : (zz p r ^ n) ^ (2 * p) = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [← pow_mul, zz, ← Complex.exp_nat_mul]
  have : ((n * (2 * p) : ℕ) : ℂ) * ((r : ℂ) * (Real.pi : ℂ) / p * Complex.I) =
      ((n * r : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [this, Complex.exp_nat_mul_two_pi_mul_I]

lemma zz_pow_p (p r : ℕ) (hp : 2 ≤ p) (hr : Odd r) : zz p r ^ p = -1 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [zz, ← Complex.exp_nat_mul]
  have : (p : ℂ) * ((r : ℂ) * (Real.pi : ℂ) / p * Complex.I) =
      (r : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    field_simp
  rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I, hr.neg_one_pow]

lemma zz_sq_ne (p r : ℕ) (hp : 2 ≤ p) (hcop : Nat.Coprime r p) (n : ℕ) (hn : ¬ p ∣ n) :
    (zz p r ^ n) ^ 2 ≠ 1 := by
  intro h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← pow_mul, zz, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hc : ((n * r : ℕ) : ℂ) = ((k * p : ℤ) : ℂ) := by
    have e : ((n * r : ℕ) : ℂ) =
        ((n * 2 : ℕ) : ℂ) * ((r : ℂ) * (Real.pi : ℂ) / p * Complex.I) * p /
          (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
    rw [e, hk]
    push_cast
    field_simp
  have hz : ((n * r : ℕ) : ℤ) = k * p := by exact_mod_cast hc
  have hd : (p : ℤ) ∣ ((n * r : ℕ) : ℤ) := ⟨k, by rw [hz]; ring⟩
  have hd' : p ∣ n * r := Int.natCast_dvd_natCast.mp hd
  exact hn (Nat.Coprime.dvd_of_dvd_mul_right hcop.symm hd')

lemma zz_sq_eq (p r : ℕ) (hp : 2 ≤ p) (hr : Odd r) (q : ℕ) :
    (zz p r ^ (p * q)) ^ 2 = 1 := by
  rw [pow_mul, zz_pow_p p r hp hr, ← pow_mul]
  exact Even.neg_one_pow ⟨q, by ring⟩

/-- Value of the symmetrised parity sum at z^n. -/
lemma P_value (p r s : ℕ) (hp : 2 ≤ p) (hs : s ≤ 1) (n : ℕ) :
    (∑ m ∈ (Finset.Icc 1 (p - 1)).filter (fun m => m % 2 = s),
      ((zz p r ^ n) ^ m + (zz p r ^ n)⁻¹ ^ m)) =
      (∑ t ∈ Finset.range p, (zz p r ^ n) ^ (2 * t + s)) - (if s = 0 then 1 else 0) -
        (if p % 2 = s then (zz p r ^ n) ^ p else 0) :=
  P_formula p s hp hs _ (zz_pow_two_p p r hp n)

/-- Closed form of the sum. -/
lemma Tsum_closed (p r j l s : ℕ) (hp : 2 ≤ p) (hr : Odd r) (hcop : Nat.Coprime r p)
    (hj1 : 1 ≤ j) (hj2 : j ≤ p - 1) (hl1 : 1 ≤ l) (hl2 : l ≤ p - 1) (hs : s ≤ 1) :
    OMA.S_arxiv_2101_01674.Tsum p r j l s =
      (if j + l = p then (-1 : ℂ) ^ s * p else 0) - (if j = l then (p : ℂ) else 0) := by
  set d := if l ≤ j then j - l else l - j with hd
  set X : ℂ := (r : ℂ) * (Real.pi : ℂ) / p * Complex.I with hX
  have hterm : ∀ m : ℕ,
      (Complex.exp (((j : ℂ) + l) * m * r * Real.pi / p * Complex.I) -
        Complex.exp (((j : ℂ) - l) * m * r * Real.pi / p * Complex.I) -
        Complex.exp ((-(j : ℂ) + l) * m * r * Real.pi / p * Complex.I) +
        Complex.exp ((-(j : ℂ) - l) * m * r * Real.pi / p * Complex.I)) =
      ((zz p r ^ (j + l)) ^ m + (zz p r ^ (j + l))⁻¹ ^ m) -
        ((zz p r ^ d) ^ m + (zz p r ^ d)⁻¹ ^ m) := by
    intro m
    rw [exp_term, exp_term, exp_term, exp_term]
    have a1 : Complex.exp (((j : ℂ) + l) * X) = zz p r ^ (j + l) := by
      rw [← exp_nat]; push_cast; rfl
    have a4 : Complex.exp ((-(j : ℂ) - l) * X) = (zz p r ^ (j + l))⁻¹ := by
      rw [← exp_negnat]; congr 1; push_cast; ring
    rw [← hX, a1, a4]
    by_cases hlj : l ≤ j
    · have hd' : d = j - l := by rw [hd, if_pos hlj]
      have a2 : Complex.exp (((j : ℂ) - l) * X) = zz p r ^ d := by
        rw [← exp_nat, hd', Nat.cast_sub hlj]
      have a3 : Complex.exp ((-(j : ℂ) + l) * X) = (zz p r ^ d)⁻¹ := by
        rw [← exp_negnat, hd', Nat.cast_sub hlj]; congr 1; ring
      rw [a2, a3, inv_pow]
      ring
    · have hlj' : j ≤ l := by omega
      have hd' : d = l - j := by rw [hd, if_neg hlj]
      have a2 : Complex.exp (((j : ℂ) - l) * X) = (zz p r ^ d)⁻¹ := by
        rw [← exp_negnat, hd', Nat.cast_sub hlj']; congr 1; ring
      have a3 : Complex.exp ((-(j : ℂ) + l) * X) = zz p r ^ d := by
        rw [← exp_nat, hd', Nat.cast_sub hlj']; congr 1; ring
      rw [a2, a3, inv_pow]
      ring
  unfold OMA.S_arxiv_2101_01674.Tsum
  rw [Finset.sum_congr rfl (fun m _ => hterm m), Finset.sum_sub_distrib, P_value p r s hp hs,
    P_value p r s hp hs]
  -- the w^p terms cancel
  have hpow : (zz p r ^ (j + l)) ^ p = (zz p r ^ d) ^ p := by
    rw [← pow_mul, ← pow_mul, mul_comm (j + l), mul_comm d, pow_mul, pow_mul,
      zz_pow_p p r hp hr]
    have : j + l = d + 2 * min j l := by
      rw [hd]; split_ifs <;> omega
    rw [this, pow_add, pow_mul]
    simp
  rw [hpow]
  have G1 : (∑ t ∈ Finset.range p, (zz p r ^ (j + l)) ^ (2 * t + s)) =
      if j + l = p then (-1 : ℂ) ^ s * p else 0 := by
    split_ifs with h
    · have hq : j + l = p * 1 := by omega
      rw [geom_part_one _ s p (by rw [hq]; exact zz_sq_eq p r hp hr 1), hq, mul_one,
        zz_pow_p p r hp hr]
      ring
    · apply geom_part_zero _ s p _ (zz_pow_two_p p r hp _)
      apply zz_sq_ne p r hp hcop
      rintro ⟨c, hc⟩
      rcases c with _ | _ | c
      · omega
      · omega
      · have : p * (c + 1 + 1) = p + p + p * c := by ring
        omega
  have G2 : (∑ t ∈ Finset.range p, (zz p r ^ d) ^ (2 * t + s)) =
      if j = l then (p : ℂ) else 0 := by
    split_ifs with h
    · have hd0 : d = 0 := by rw [hd]; split_ifs <;> omega
      rw [hd0]
      simp
    · apply geom_part_zero _ s p _ (zz_pow_two_p p r hp _)
      apply zz_sq_ne p r hp hcop
      rintro ⟨c, hc⟩
      have hdlt : d < p := by rw [hd]; split_ifs <;> omega
      have hdpos : 0 < d := by rw [hd]; split_ifs <;> omega
      rcases c with _ | c
      · omega
      · have : p * (c + 1) = p + p * c := by ring
        omega
  rw [G1, G2]
  ring

theorem solution_main : type_of% @OMA.S_arxiv_2101_01674.main := by
  intro p r j l s hp hr hcop hj1 hj2 hl1 hl2 hs
  rw [Tsum_closed p r j l s hp hr hcop hj1 hj2 hl1 hl2 hs]
  have hs' : s = 0 ∨ s = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ hjl _
    rw [if_neg hjl, sub_zero]
  · intro hpo hjl hev
    rw [if_neg hjl, sub_zero, if_neg]
    intro h
    rw [Nat.odd_iff] at hpo
    rw [Nat.even_iff] at hev
    omega
  · intro hpo hjl
    rw [if_pos hjl, if_neg]
    · ring
    intro h
    rw [Nat.odd_iff] at hpo
    omega
  · intro hpe hjl hod
    rw [if_neg hjl, sub_zero, if_neg]
    intro h
    rw [Nat.even_iff] at hpe
    rw [Nat.odd_iff] at hod
    omega
  · intro _ hjl _
    rw [if_neg hjl, sub_zero]
  · intro _ hjl hs0
    subst hs0
    rw [if_pos hjl]
    split_ifs <;> ring
  · intro _ hjl hs1
    subst hs1
    rw [if_pos hjl]
    split_ifs <;> ring

end OMA.P_arxiv_2101_01674

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01674.main :=
  OMA.P_arxiv_2101_01674.solution_main
