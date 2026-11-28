import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1
import Mathlib

/-!
Varnavides supersaturation in `ZMod p` by double counting affine windows
`j ↦ a + j * d` (`1 ≤ j ≤ M`, `d ≠ 0`). Each element of `A` lies in exactly `M * (p - 1)` windows,
so at least `(α / 2) * p * (p - 1)` windows meet `A` in more than `(α / 2) * M` points; each such
window contains a nontrivial k-AP of `A`, and a k-AP arises from at most `M ^ 2` windows.
-/

open Finset

namespace OMA

theorem shift_count (p : ℕ) [NeZero p] (A : Finset (ZMod p)) (c : ZMod p) :
    ∑ a : ZMod p, (if a + c ∈ A then 1 else 0 : ℕ) = A.card := by
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun a _ => a + c) (fun a ha => (mem_filter.1 ha).2)
    (fun a _ b _ h => add_right_cancel h) ?_
  intro b hb
  exact ⟨b - c, mem_filter.2 ⟨mem_univ _, by simpa using hb⟩, by simp⟩

theorem varnavides (k M p : ℕ) (hp : p.Prime) : have : NeZero p := ⟨hp.ne_zero⟩
    2 ≤ k → 2 ≤ M → M < p → ∀ (α : ℝ) (A : Finset (ZMod p)),
      0 < α → α * (p : ℝ) ≤ (A.card : ℝ) →
      (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M → (α / 2) * (M : ℝ) < (S.card : ℝ) →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (α / 2) * (p : ℝ) * ((p : ℝ) - 1) ≤ (M : ℝ) ^ 2 *
        ((Finset.univ.filter fun u : ZMod p × ZMod p =>
          u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card : ℝ) := by
  intro inst hk hM hMp α A hα hA hS
  have : Fact p.Prime := ⟨hp⟩
  classical
  set W : Finset (ZMod p × ZMod p) := univ ×ˢ (univ.erase 0) with hW
  have hWcard : W.card = p * (p - 1) := by
    simp [hW, Finset.card_product, Finset.card_erase_of_mem, ZMod.card]
  set S : ZMod p × ZMod p → Finset ℕ :=
    fun u => (Icc 1 M).filter (fun j => u.1 + (j : ZMod p) * u.2 ∈ A) with hSdef
  -- double counting
  have hsum : ∑ u ∈ W, (S u).card = M * ((p - 1) * A.card) := by
    have h1 : ∀ u, (S u).card = ∑ j ∈ Icc 1 M, (if u.1 + (j : ZMod p) * u.2 ∈ A then 1 else 0) := by
      intro u; simp only [hSdef]; rw [Finset.card_filter]
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ j : ℕ, ∑ u ∈ W, (if u.1 + (j : ZMod p) * u.2 ∈ A then 1 else 0) = (p - 1) * A.card := by
      intro j
      rw [hW, Finset.sum_product_right]
      have h3 : ∀ d : ZMod p, ∑ a ∈ (univ : Finset (ZMod p)),
          (if (a, d).1 + (j : ZMod p) * (a, d).2 ∈ A then 1 else 0) = A.card := fun d => by
        simpa using shift_count p A ((j : ZMod p) * d)
      rw [Finset.sum_congr rfl (fun d _ => h3 d)]
      simp [Finset.card_erase_of_mem, ZMod.card]
    rw [Finset.sum_congr rfl (fun j _ => h2 j)]
    simp
  set G := W.filter (fun u => (α / 2) * (M : ℝ) < ((S u).card : ℝ)) with hG
  have hSle : ∀ u, (S u).card ≤ M := by
    intro u
    calc (S u).card ≤ (Icc 1 M).card := card_le_card (filter_subset _ _)
      _ = M := by simp
  have hbound : (∑ u ∈ W, ((S u).card : ℝ)) ≤ (G.card : ℝ) * M + (W.card : ℝ) * ((α / 2) * M) := by
    rw [← Finset.sum_filter_add_sum_filter_not W (fun u => (α / 2) * (M : ℝ) < ((S u).card : ℝ))]
    have hA1 : ∑ u ∈ G, ((S u).card : ℝ) ≤ (G.card : ℝ) * M := by
      calc ∑ u ∈ G, ((S u).card : ℝ) ≤ ∑ u ∈ G, (M : ℝ) :=
            Finset.sum_le_sum (fun u _ => by exact_mod_cast hSle u)
        _ = (G.card : ℝ) * M := by simp
    have hA2 : ∑ u ∈ W.filter (fun u => ¬ (α / 2) * (M : ℝ) < ((S u).card : ℝ)), ((S u).card : ℝ)
        ≤ (W.card : ℝ) * ((α / 2) * M) := by
      calc _ ≤ ∑ u ∈ W.filter (fun u => ¬ (α / 2) * (M : ℝ) < ((S u).card : ℝ)), (α / 2) * (M : ℝ) :=
            Finset.sum_le_sum (fun u hu => le_of_not_gt (mem_filter.1 hu).2)
        _ = ((W.filter (fun u => ¬ (α / 2) * (M : ℝ) < ((S u).card : ℝ))).card : ℝ) * ((α / 2) * M) := by
            simp
        _ ≤ (W.card : ℝ) * ((α / 2) * M) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast card_le_card (filter_subset _ _)
    exact add_le_add hA1 hA2
  -- each good window yields a progression
  have hex : ∀ u ∈ G, ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S u := fun u hu =>
    hS _ (filter_subset _ _) (mem_filter.1 hu).2
  choose! a' d' hd' hmem using hex
  set P := (Finset.univ.filter fun u : ZMod p × ZMod p =>
          u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A) with hP
  let g : ZMod p × ZMod p → (ZMod p × ZMod p) × (ℕ × ℕ) := fun u =>
    ((u.1 + (a' u : ZMod p) * u.2, (d' u : ZMod p) * u.2), (a' u, d' u))
  have hmaps : ∀ u ∈ G, g u ∈ P ×ˢ (Icc 1 M ×ˢ Icc 1 M) := by
    intro u hu
    have huW : u ∈ W := (mem_filter.1 hu).1
    have hu2 : u.2 ≠ 0 := by
      have := (mem_product.1 huW).2
      simpa using this
    have m0 := hmem u hu 0 (by omega)
    have m1 := hmem u hu 1 (by omega)
    simp only [zero_mul, add_zero, one_mul, hSdef, mem_filter, mem_Icc] at m0 m1
    have hdpos := hd' u hu
    have hdne : (d' u : ZMod p) ≠ 0 := by
      intro h
      have hdvd := (ZMod.natCast_eq_zero_iff (d' u) p).mp h
      have := Nat.le_of_dvd hdpos hdvd
      omega
    refine mem_product.2 ⟨?_, mem_product.2 ⟨mem_Icc.2 ⟨m0.1.1, m0.1.2⟩, mem_Icc.2 ⟨hdpos, (show d' u ≤ M by omega)⟩⟩⟩
    refine mem_filter.2 ⟨mem_univ _, mul_ne_zero hdne hu2, ?_⟩
    intro i
    have mi := hmem u hu i.val i.isLt
    simp only [hSdef, mem_filter] at mi
    convert mi.2 using 1
    push_cast
    ring
  have hinj : Set.InjOn g G := by
    intro u hu v hv huv
    simp only [g, Prod.mk.injEq] at huv
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := huv
    have hdpos := hd' u hu
    have hdne : (d' u : ZMod p) ≠ 0 := by
      intro h
      have hdvd := (ZMod.natCast_eq_zero_iff (d' u) p).mp h
      have m1 := hmem u hu 1 (by omega)
      simp only [hSdef, mem_filter, mem_Icc] at m1
      have := Nat.le_of_dvd hdpos hdvd
      omega
    rw [← h4] at h2
    have e2 : u.2 = v.2 := mul_left_cancel₀ hdne h2
    rw [← h3, e2] at h1
    have e1 : u.1 = v.1 := add_right_cancel h1
    exact Prod.ext e1 e2
  have hGcard : G.card ≤ P.card * (M * M) := by
    have := Finset.card_le_card_of_injOn g hmaps hinj
    simpa [Finset.card_product] using this
  -- assemble
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le]; simp
  have hsumR : (∑ u ∈ W, ((S u).card : ℝ)) = (M : ℝ) * (((p : ℝ) - 1) * A.card) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hsum
    simp only [Nat.cast_sum, Nat.cast_mul] at this
    rw [this, hcast]
  have hWR : (W.card : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    rw [hWcard, Nat.cast_mul, hcast]
  rw [hsumR, hWR] at hbound
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hpm1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have key : (α / 2) * (p : ℝ) * ((p : ℝ) - 1) ≤ G.card := by
    have e1 : (M : ℝ) * (((p : ℝ) - 1) * (α * p)) ≤ (M : ℝ) * (((p : ℝ) - 1) * A.card) := by
      apply mul_le_mul_of_nonneg_left _ hMpos.le
      exact mul_le_mul_of_nonneg_left hA hpm1
    have e2 : (M : ℝ) * ((α / 2) * (p : ℝ) * ((p : ℝ) - 1)) ≤ (M : ℝ) * G.card := by
      nlinarith
    exact le_of_mul_le_mul_left e2 hMpos
  have hGR : (G.card : ℝ) ≤ (P.card : ℝ) * ((M : ℝ) * M) := by exact_mod_cast hGcard
  calc (α / 2) * (p : ℝ) * ((p : ℝ) - 1) ≤ G.card := key
    _ ≤ (P.card : ℝ) * ((M : ℝ) * M) := hGR
    _ = (M : ℝ) ^ 2 * (P.card : ℝ) := by ring

end OMA

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1.H2 := by
  intro k M p hp
  exact OMA.varnavides k M p hp
