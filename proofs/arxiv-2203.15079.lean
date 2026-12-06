import OMAStatements.S_arxiv_2203_15079
import Mathlib

namespace OMA.P_arxiv_2203_15079

open OMA.S_arxiv_2203_15079

def edgeSub {V : Type} [DecidableEq V] (G : SimpleGraph V) : AddSubgroup (V → ℤ) where
  carrier := {D | ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
      (edges.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum = D}
  zero_mem' := ⟨[], by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨l1, h1, s1⟩ ⟨l2, h2, s2⟩
    refine ⟨l1 ++ l2, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact h1 e h
      · exact h2 e h
    · simp [List.map_append, List.sum_append, s1, s2]
  neg_mem' := by
    rintro a ⟨l, h, s⟩
    refine ⟨l.map Prod.swap, ?_, ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact (h e' he').symm
    · rw [← s]
      clear s h
      induction l with
      | nil => simp
      | cons x t ih =>
        simp only [List.map_cons, List.sum_cons, neg_add_rev, Prod.fst_swap, Prod.snd_swap] at ih ⊢
        rw [ih]
        abel

theorem edge_mem {V : Type} [DecidableEq V] (G : SimpleGraph V) (a b : V)
    (h : G.Adj a b) : vertexDivisor a - vertexDivisor b ∈ edgeSub G :=
  ⟨[(a, b)], by simpa using h, by simp⟩

theorem walk_mem {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (a b : V), G.Walk a b → vertexDivisor a - vertexDivisor b ∈ edgeSub G := by
  intro a b p
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rename_i u v w
    have := (edgeSub G).add_mem (edge_mem G u v hadj) ih
    have e : vertexDivisor u - vertexDivisor v + (vertexDivisor v - vertexDivisor w)
        = vertexDivisor u - vertexDivisor w := by abel
    rwa [e] at this

theorem solution_main : type_of% @OMA.S_arxiv_2203_15079.main := by
  intro V _ _ G hG D hD
  obtain ⟨r⟩ := hG.nonempty
  have key : D = ∑ v, D v • (vertexDivisor v - vertexDivisor r) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vertexDivisor,
      Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs with hx
    · simp [hD]
    · simp
  have hm : D ∈ edgeSub G := by
    rw [key]
    refine (edgeSub G).sum_mem (fun v _ => ?_)
    exact (edgeSub G).zsmul_mem (walk_mem G v r (hG.preconnected v r).some) _
  exact hm

end OMA.P_arxiv_2203_15079

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main :=
  OMA.P_arxiv_2203_15079.solution_main
