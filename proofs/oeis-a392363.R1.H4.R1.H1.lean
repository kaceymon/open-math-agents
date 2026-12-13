import OMAReductions.R_oeis_a392363_R1_H4_R1

-- Step oeis-a392363.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a392363.R1.H4.R1
-- Credit: @kaceymon
-- Idea: translate (and reflect x when the parity of the root cell is odd) a chosen cell to the
-- origin; this is a lattice automorphism. Every other cell is joined by a path of length < k,
-- and each step moves each coordinate by at most 1, so the image lies in the radius-(k-1) box.

namespace OMA.A392363_R1_H4_R1_H1
open OMA.S_oeis_a392363
open scoped Classical

private theorem adj_iff (a b : ℤ × ℤ) : OMA.S_oeis_a392363.G.Adj a b ↔
    (a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ a.2 = b.2 + 1)) ∨
    (a.2 = b.2 ∧ ((Even (a.1 + a.2) ∧ b.1 = a.1 + 1) ∨ (Even (b.1 + b.2) ∧ a.1 = b.1 + 1))) := by
  simp only [OMA.S_oeis_a392363.G, SimpleGraph.fromRel_adj, ne_eq, Prod.ext_iff]
  constructor
  · rintro ⟨_, (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)⟩
    · exact Or.inl ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inl ⟨h2, h3⟩⟩
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inr ⟨h2, h3⟩⟩
  · intro h
    refine ⟨?_, ?_⟩
    · rcases h with h | h <;> omega
    · rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2, h3⟩)

private theorem adj_close {a b : ℤ × ℤ} (h : OMA.S_oeis_a392363.G.Adj a b) : |b.1 - a.1| ≤ 1 ∧ |b.2 - a.2| ≤ 1 := by
  rw [adj_iff] at h
  constructor <;> rw [abs_le] <;> constructor <;> omega

/-- The automorphism sending `p` to the origin. -/
private def rootEquiv (p : ℤ × ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun x := (s * (x.1 - p.1), x.2 - p.2)
  invFun y := (s * y.1 + p.1, y.2 + p.2)
  left_inv x := by rcases hs with rfl | rfl <;> ext <;> simp
  right_inv y := by rcases hs with rfl | rfl <;> ext <;> simp

private def rootIso (p : ℤ × ℤ) : OMA.S_oeis_a392363.G ≃g OMA.S_oeis_a392363.G :=
  if hp : Even (p.1 + p.2) then
    { toEquiv := rootEquiv p 1 (Or.inl rfl)
      map_rel_iff' := by
        intro a b
        simp only [rootEquiv, Equiv.coe_fn_mk, adj_iff, Int.even_iff] at *
        constructor <;> intro h <;> omega }
  else
    { toEquiv := rootEquiv p (-1) (Or.inr rfl)
      map_rel_iff' := by
        intro a b
        simp only [rootEquiv, Equiv.coe_fn_mk, adj_iff, Int.even_iff, Int.not_even_iff] at *
        constructor <;> intro h <;> omega }

private theorem rootIso_apply (p x : ℤ × ℤ) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    rootIso p x = (s * (x.1 - p.1), x.2 - p.2) := by
  unfold rootIso
  split_ifs
  · exact ⟨1, Or.inl rfl, rfl⟩
  · exact ⟨-1, Or.inr rfl, rfl⟩

private theorem walk_close {P : Set (ℤ × ℤ)} {u v : P} (w : (OMA.S_oeis_a392363.G.induce P).Walk u v) :
    |(v : ℤ × ℤ).1 - (u : ℤ × ℤ).1| ≤ w.length ∧ |(v : ℤ × ℤ).2 - (u : ℤ × ℤ).2| ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    have := adj_close (SimpleGraph.comap_adj.mp h)
    simp only [Function.Embedding.coe_subtype] at this
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    constructor
    · calc |(c : ℤ × ℤ).1 - (a : ℤ × ℤ).1|
          ≤ |(c : ℤ × ℤ).1 - (b : ℤ × ℤ).1| + |(b : ℤ × ℤ).1 - (a : ℤ × ℤ).1| := abs_sub_le _ _ _
        _ ≤ _ := by linarith [this.1, ih.1]
    · calc |(c : ℤ × ℤ).2 - (a : ℤ × ℤ).2|
          ≤ |(c : ℤ × ℤ).2 - (b : ℤ × ℤ).2| + |(b : ℤ × ℤ).2 - (a : ℤ × ℤ).2| := abs_sub_le _ _ _
        _ ≤ _ := by linarith [this.2, ih.2]

end OMA.A392363_R1_H4_R1_H1

open OMA.S_oeis_a392363 OMA.A392363_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a392363_R1_H4_R1.H1 := by
  intro P hP
  obtain ⟨⟨p, hp⟩⟩ := hP.nonempty
  refine ⟨rootIso p, ?_, ?_, ?_⟩
  · -- connectivity transfers along the iso
    let F : OMA.S_oeis_a392363.G.induce (P : Set (ℤ × ℤ)) →g
        OMA.S_oeis_a392363.G.induce ((P.map (rootIso p).toEquiv.toEmbedding : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
      { toFun := fun x => ⟨rootIso p x, by simp⟩
        map_rel' := fun h => by
          simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at h ⊢
          exact (rootIso p).map_rel_iff.mpr h }
    refine hP.map F ?_
    rintro ⟨y, hy⟩
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  · simp only [Finset.mem_map]
    refine ⟨p, hp, ?_⟩
    obtain ⟨s, -, hs⟩ := rootIso_apply p p
    simp [hs]
  · intro y hy
    simp only [Finset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hreach := hP.preconnected ⟨p, hp⟩ ⟨x, hx⟩
    obtain ⟨w⟩ := hreach
    have hlen : w.bypass.length < P.card := by
      have := (SimpleGraph.Walk.bypass_isPath w).length_lt
      simpa using this
    have hc := walk_close w.bypass
    obtain ⟨s, hs1, hs⟩ := rootIso_apply p x
    rw [Equiv.toEmbedding_apply, show (rootIso p).toEquiv x = rootIso p x from rfl, hs]
    simp only [Finset.mem_Icc, Prod.mk_le_mk]
    simp only at hc
    have hk : (w.bypass.length : ℤ) ≤ (P.card : ℤ) - 1 := by omega
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨h1, h2⟩ := abs_le.mp hc1
    obtain ⟨h3, h4⟩ := abs_le.mp hc2
    rcases hs1 with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
