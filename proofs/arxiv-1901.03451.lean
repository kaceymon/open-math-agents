import OMAStatements.S_arxiv_1901_03451
import Mathlib

namespace OMA.P_arxiv_1901_03451

open Finset

theorem solution_main : type_of% @OMA.S_arxiv_1901_03451.main := by
  intro edge h0 h1 h2 h3 h4
  have a1 := h2 1
  have a4 := h2 4
  have a5 := h2 5
  simp only [Fin.sum_univ_seven] at a1 a4 a5
  have e1 := h3 1 (by decide)
  have e4 := h3 4 (by decide)
  have e5 := h3 5 (by decide)
  have p01 := h1 0 1 (by decide)
  have p02 := h1 0 2 (by decide)
  have p03 := h1 0 3 (by decide)
  have p04 := h1 0 4 (by decide)
  have p05 := h1 0 5 (by decide)
  have p06 := h1 0 6 (by decide)
  have p12 := h1 1 2 (by decide)
  have p13 := h1 1 3 (by decide)
  have p14 := h1 1 4 (by decide)
  have p15 := h1 1 5 (by decide)
  have p16 := h1 1 6 (by decide)
  have p23 := h1 2 3 (by decide)
  have p24 := h1 2 4 (by decide)
  have p25 := h1 2 5 (by decide)
  have p26 := h1 2 6 (by decide)
  have p34 := h1 3 4 (by decide)
  have p35 := h1 3 5 (by decide)
  have p36 := h1 3 6 (by decide)
  have p45 := h1 4 5 (by decide)
  have p46 := h1 4 6 (by decide)
  have p56 := h1 5 6 (by decide)
  have d1 := h0 1
  have d4 := h0 4
  have d5 := h0 5
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true]
  omega

end OMA.P_arxiv_1901_03451

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451.main :=
  OMA.P_arxiv_1901_03451.solution_main
