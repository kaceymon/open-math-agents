import OMAReductions.R_oeis_a392363_R1_H4_R1

-- Step oeis-a392363.R1.H4.R1.H2: hypothesis H2 of reduction oeis-a392363.R1.H4.R1
-- Credit: @kaceymon
-- Idea: a connected host gains the cell directly above its topmost cell and stays connected;
-- induct on the size gap.

namespace OMA.A392363_R1_H4_R1_H2
open OMA.S_oeis_a392363
open scoped Classical

private theorem grow (S : Finset (ℤ × ℤ)) (hS : OMA.S_oeis_a392363.IsPoly S) : ∃ q ∉ S, OMA.S_oeis_a392363.IsPoly (insert q S) := by
  have hne : S.Nonempty := by
    obtain ⟨⟨x, hx⟩⟩ := hS.nonempty
    exact ⟨x, hx⟩
  obtain ⟨u, hu, hmax⟩ := S.exists_max_image Prod.snd hne
  refine ⟨(u.1, u.2 + 1), fun h => by have := hmax _ h; simp at this, ?_⟩
  have hadj : OMA.S_oeis_a392363.G.Adj u (u.1, u.2 + 1) := by
    simp only [OMA.S_oeis_a392363.G, SimpleGraph.fromRel_adj]
    refine ⟨fun h => by simpa using congrArg Prod.snd h, Or.inl (Or.inl ⟨by simp, by simp⟩)⟩
  have h := SimpleGraph.induce_union_connected hS.preconnected
    (SimpleGraph.induce_pair_connected_of_adj hadj).preconnected
    ⟨u, by simpa using hu, by simp⟩
  unfold OMA.S_oeis_a392363.IsPoly
  have hset : ((insert (u.1, u.2 + 1) S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      (S : Set (ℤ × ℤ)) ∪ {u, (u.1, u.2 + 1)} := by
    ext x; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | hx) <;> simp_all
    · rintro (hx | rfl | rfl) <;> simp_all
  rw [hset]; exact h

end OMA.A392363_R1_H4_R1_H2

open OMA.S_oeis_a392363 OMA.A392363_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a392363_R1_H4_R1.H2 := by
  intro S hS k hk
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
  induction n generalizing S with
  | zero => exact ⟨S, subset_rfl, hS, by omega⟩
  | succ n ih =>
    obtain ⟨q, hq, hq'⟩ := grow S hS
    obtain ⟨T, hT1, hT2, hT3⟩ := ih (insert q S) hq'
      (by rw [Finset.card_insert_of_notMem hq]; omega)
      (by rw [Finset.card_insert_of_notMem hq]; omega)
    exact ⟨T, (Finset.subset_insert _ _).trans hT1, hT2, hT3⟩
