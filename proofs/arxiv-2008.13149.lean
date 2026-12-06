import OMAStatements.S_arxiv_2008_13149
import Mathlib

namespace OMA.P_arxiv_2008_13149

open Finset

lemma geom_mul (w z : ℂ) (N : ℕ) (hw : w ^ N = -1) :
    (∑ a ∈ range N, (w * z) ^ a) * (1 - w * z) = 1 + z ^ N := by
  rw [geom_sum_mul_neg, mul_pow, hw]; ring

lemma g_eq (w z : ℂ) (N : ℕ) (hw : w ^ N = -1) (hz : 1 + z ^ N ≠ 0) :
    (1 + z ^ N) / ((1 - w * z) * (1 - w⁻¹ * z)) =
      (∑ a ∈ range N, ∑ b ∈ range N, w ^ a * w⁻¹ ^ b * z ^ (a + b)) / (1 + z ^ N) := by
  have h1 := geom_mul w z N hw
  have h2 := geom_mul w⁻¹ z N (by rw [inv_pow, hw]; norm_num)
  set A := ∑ a ∈ range N, (w * z) ^ a with hA
  set B := ∑ a ∈ range N, (w⁻¹ * z) ^ a with hB
  have hx : 1 - w * z ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact hz h1.symm
  have hy : 1 - w⁻¹ * z ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; exact hz h2.symm
  have hAB : ∑ a ∈ range N, ∑ b ∈ range N, w ^ a * w⁻¹ ^ b * z ^ (a + b) = A * B := by
    rw [hA, hB, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hAB, div_eq_div_iff (mul_ne_zero hx hy) hz]
  linear_combination (-(B * (1 - w⁻¹ * z))) * h1 + (-(1 + z ^ N)) * h2

lemma key_sum (q : ℂ) (M : ℕ) (hprim : IsPrimitiveRoot (q ^ 2) (2 * M)) (hq0 : q ≠ 0)
    (a b : ℕ) (ha : a < 2 * M) (hb : b < 2 * M) :
    ∑ k ∈ range (2 * M), (q ^ (2 * k + 1)) ^ a * ((q ^ (2 * k + 1))⁻¹) ^ b =
      if a = b then ((2 * M : ℕ) : ℂ) else 0 := by
  set ρ := q ^ a * q⁻¹ ^ b with hρ
  have hterm : ∀ k : ℕ, (q ^ (2 * k + 1)) ^ a * ((q ^ (2 * k + 1))⁻¹) ^ b = ρ * (ρ ^ 2) ^ k := by
    intro k
    rw [hρ, inv_pow]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hρ2 : ρ ^ 2 = (q ^ 2) ^ a * ((q ^ 2) ^ b)⁻¹ := by
    rw [hρ]; ring
  split_ifs with hab
  · subst hab
    have : ρ = 1 := by rw [hρ, ← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    rw [this]; simp
  · have hne : ρ ^ 2 ≠ 1 := by
      intro h
      rw [hρ2] at h
      have hb0 : (q ^ 2) ^ b ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq0)
      have : (q ^ 2) ^ a = (q ^ 2) ^ b := by
        field_simp at h; exact h
      exact hab (hprim.pow_inj ha hb this)
    rw [geom_sum_eq hne]
    have : (ρ ^ 2) ^ (2 * M) = 1 := by
      have hζ : (q ^ 2) ^ (2 * M) = 1 := hprim.pow_eq_one
      have e : (ρ ^ 2) ^ (2 * M) = ((q ^ 2) ^ (2 * M)) ^ a * (((q ^ 2) ^ (2 * M)) ^ b)⁻¹ := by
        rw [hρ2]; ring
      rw [e, hζ]; simp
    rw [this]; simp

lemma full_sum (q : ℂ) (M : ℕ) (hM : 0 < M) (hprim : IsPrimitiveRoot (q ^ 2) (2 * M))
    (hneg : q ^ (2 * M) = -1) (z : ℂ) (hz : 1 + z ^ (2 * M) ≠ 0) :
    ∑ k ∈ range (2 * M), (1 + z ^ (2 * M)) /
        ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z)) =
      ((2 * M : ℕ) : ℂ) * ∑ j ∈ range M, z ^ (2 * j) := by
  have hq0 : q ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hneg; norm_num at hneg
  have hw : ∀ k : ℕ, (q ^ (2 * k + 1)) ^ (2 * M) = -1 := by
    intro k
    rw [← pow_mul, mul_comm, pow_mul, hneg, pow_succ, pow_mul]; norm_num
  rw [Finset.sum_congr rfl (fun k _ => g_eq _ z (2 * M) (hw k) hz), ← Finset.sum_div]
  have hinner : ∀ a ∈ range (2 * M),
      ∑ k ∈ range (2 * M), ∑ b ∈ range (2 * M),
        (q ^ (2 * k + 1)) ^ a * (q ^ (2 * k + 1))⁻¹ ^ b * z ^ (a + b) =
      ((2 * M : ℕ) : ℂ) * z ^ (a + a) := by
    intro a ha
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun b hb => by
      rw [key_sum q M hprim hq0 a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)])]
    simp [ite_mul, Finset.sum_ite_eq, ha]
  rw [Finset.sum_comm, Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hgeom : ∑ a ∈ range (2 * M), z ^ (a + a) =
      (1 + z ^ (2 * M)) * ∑ j ∈ range M, z ^ (2 * j) := by
    rw [two_mul M, Finset.sum_range_add, add_mul, one_mul, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro a _; ring_nf
    · apply Finset.sum_congr rfl; intro a _; ring_nf
  rw [hgeom, mul_div_assoc, mul_div_right_comm, div_self hz, one_mul]

lemma half_sum (q : ℂ) (M : ℕ) (hM : 0 < M) (hprim : IsPrimitiveRoot (q ^ 2) (2 * M))
    (hneg : q ^ (2 * M) = -1) (z : ℂ) (hz : z ^ (2 * M) ≠ -1) :
    (1 / (M : ℂ)) * ∑ k ∈ range M, (1 + z ^ (2 * M)) /
        ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z)) =
      ∑ j ∈ range M, z ^ (2 * j) := by
  have hz' : 1 + z ^ (2 * M) ≠ 0 := by
    intro h; apply hz; linear_combination h
  set G : ℕ → ℂ := fun k => (1 + z ^ (2 * M)) /
        ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z)) with hG
  have hsym : ∀ k < M, G (M + k) = G (M - 1 - k) := by
    intro k hk
    have hprod : q ^ (2 * (M + k) + 1) * q ^ (2 * (M - 1 - k) + 1) = 1 := by
      rw [← pow_add]
      have : 2 * (M + k) + 1 + (2 * (M - 1 - k) + 1) = 2 * M * 2 := by omega
      rw [this, pow_mul, hneg]; norm_num
    have hinv : q ^ (2 * (M + k) + 1) = (q ^ (2 * (M - 1 - k) + 1))⁻¹ :=
      eq_inv_of_mul_eq_one_left hprod
    simp only [hG]
    rw [hinv, inv_inv, mul_comm (1 - (q ^ (2 * (M - 1 - k) + 1))⁻¹ * z)]
  have hfull := full_sum q M hM hprim hneg z hz'
  have hsplit : ∑ k ∈ range (2 * M), G k = 2 * ∑ k ∈ range M, G k := by
    rw [two_mul M, Finset.sum_range_add]
    have : ∑ k ∈ range M, G (M + k) = ∑ k ∈ range M, G k := by
      rw [Finset.sum_congr rfl (fun k hk => hsym k (Finset.mem_range.mp hk))]
      exact Finset.sum_range_reflect G M
    rw [this]; ring
  have hfull' : ∑ k ∈ range (2 * M), G k = ((2 * M : ℕ) : ℂ) * ∑ j ∈ range M, z ^ (2 * j) :=
    hfull
  show (1 / (M : ℂ)) * ∑ k ∈ range M, G k = _
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h2 : ∑ k ∈ range M, G k = (M : ℂ) * ∑ j ∈ range M, z ^ (2 * j) := by
    have := hsplit.symm.trans hfull'
    push_cast at this
    linear_combination this / 2
  rw [h2]; field_simp

theorem solution_main : type_of% @OMA.S_arxiv_2008_13149.main := by
  intro n hn z hz
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hN : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hM : 0 < 2 ^ m := by positivity
  set q := Complex.exp (Real.pi * Complex.I / 2 ^ (m + 1)) with hq
  have hNc : ((2 ^ (m + 1) : ℕ) : ℂ) = (2 : ℂ) ^ (m + 1) := by push_cast; rfl
  have hq2 : q ^ 2 = Complex.exp (2 * Real.pi * Complex.I / ((2 * 2 ^ m : ℕ) : ℂ)) := by
    rw [hq, ← Complex.exp_nat_mul, ← hN, hNc]
    congr 1; push_cast; ring
  have hprim : IsPrimitiveRoot (q ^ 2) (2 * 2 ^ m) := by
    rw [hq2]; exact Complex.isPrimitiveRoot_exp _ (by positivity)
  have hneg : q ^ (2 * 2 ^ m) = -1 := by
    rw [hq, ← Complex.exp_nat_mul, ← hN, hNc]
    have h0 : (2 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [mul_div_cancel₀ _ h0, Complex.exp_pi_mul_I]
  rw [hN] at hz ⊢
  refine ⟨?_, ?_⟩
  · have := half_sum q (2 ^ m) hM hprim hneg z hz
    push_cast at this
    exact this
  · intro hz2
    have h1 : (1 : ℂ) - z ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz2)
    have e : ∑ j ∈ range (2 ^ m), z ^ (2 * j) = ∑ j ∈ range (2 ^ m), (z ^ 2) ^ j :=
      Finset.sum_congr rfl (fun j _ => pow_mul z 2 j)
    rw [e, div_eq_iff h1, geom_sum_mul_neg, ← pow_mul]

end OMA.P_arxiv_2008_13149

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13149.main :=
  OMA.P_arxiv_2008_13149.solution_main
