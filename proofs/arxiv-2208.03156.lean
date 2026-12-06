import OMAStatements.S_arxiv_2208_03156
import Mathlib

namespace OMA.P_arxiv_2208_03156

open FirstOrder FirstOrder.Language
open OMA.S_arxiv_2208_03156
open Cardinal

/-- The strict order symbol, with its type stated in terms of the language. -/
def ltR : arithmetic.Relations 2 := ArithmeticRelation.lt

/-- The formula with one free variable x: for all y, x = y or x < y. -/
def chi : arithmetic.Formula (Fin 1) :=
  BoundedFormula.all
    ((Term.bdEqual (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))) ⊔
      Relations.boundedFormula₂ ltR
        (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)))

/-- The formula with free variables x, w: for all y, x < y implies y = w or w < y. -/
def psi : arithmetic.Formula (Fin 2) :=
  BoundedFormula.all
    ((Relations.boundedFormula₂ ltR
        (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))).imp
      ((Term.bdEqual (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1))) ⊔
        Relations.boundedFormula₂ ltR
          (Term.var (Sum.inl 1)) (Term.var (Sum.inr 0))))

theorem relMap_nat (v : Fin 2 → ℕ) :
    Structure.RelMap ltR v ↔ v 0 < v 1 := Iff.rfl

theorem snoc0 {M : Type} (a : M) : Fin.snoc (α := fun _ => M) (default : Fin 0 → M) a 0 = a := rfl

theorem chi_realize {M : Type} [arithmetic.Structure M] (v : Fin 1 → M) :
    chi.Realize v ↔ ∀ y : M, v 0 = y ∨
      Structure.RelMap ltR ![v 0, y] := by
  simp [chi, Formula.Realize, BoundedFormula.realize_rel₂, snoc0]

theorem psi_realize {M : Type} [arithmetic.Structure M] (v : Fin 2 → M) :
    psi.Realize v ↔ ∀ y : M,
      Structure.RelMap ltR ![v 0, y] →
      (y = v 1 ∨ Structure.RelMap ltR ![v 1, y]) := by
  simp [psi, Formula.Realize, BoundedFormula.realize_rel₂, snoc0]

theorem chi_nat : chi.Realize (fun _ : Fin 1 => (0 : ℕ)) := by
  rw [chi_realize]
  intro y
  rcases Nat.eq_zero_or_pos y with h | h
  · exact Or.inl h.symm
  · exact Or.inr h

theorem psi_nat (n : ℕ) : psi.Realize ![n, n + 1] := by
  rw [psi_realize]
  intro y hy
  have hy' : n < y := hy
  rcases Nat.lt_or_ge (n + 1) y with h | h
  · exact Or.inr h
  · exact Or.inl (by simp; omega)

theorem above_all {N : Type} [arithmetic.Structure N] (e : ℕ ↪ₑ[arithmetic] N)
    (z : N) (hz : z ∉ Set.range e) (n : ℕ) :
    Structure.RelMap (L := arithmetic) ArithmeticRelation.lt ![e n, z] := by
  induction n with
  | zero =>
    have h := (e.map_formula chi (fun _ : Fin 1 => (0 : ℕ))).2 chi_nat
    rw [chi_realize] at h
    rcases h z with h1 | h1
    · exact absurd ⟨0, h1⟩ hz
    · exact h1
  | succ n ih =>
    have h := (e.map_formula psi ![n, n + 1]).2 (psi_nat n)
    rw [psi_realize] at h
    have hv0 : (e ∘ ![n, n + 1]) 0 = e n := rfl
    have hv1 : (e ∘ ![n, n + 1]) 1 = e (n + 1) := rfl
    rw [hv0, hv1] at h
    rcases h z ih with h1 | h1
    · exact absurd ⟨n + 1, h1.symm⟩ hz
    · exact h1

theorem solution_main : type_of% @OMA.S_arxiv_2208_03156.main := by
  obtain ⟨N, ⟨e⟩, hN⟩ := exists_elementaryEmbedding_card_eq_of_ge arithmetic ℕ
    (max (aleph 1) arithmetic.card) (by simp) (by simp)
  refine ⟨N, inferInstance, e, ?_, fun z hz n => above_all e z hz n⟩
  intro hs
  have h1 : #N ≤ #ℕ := Cardinal.mk_le_of_surjective hs
  rw [hN, Cardinal.mk_nat] at h1
  have h2 : aleph 1 ≤ max (aleph 1) arithmetic.card := le_max_left _ _
  have h3 := lt_of_lt_of_le Cardinal.aleph0_lt_aleph_one h2
  exact absurd h1 (not_le.2 h3)

end OMA.P_arxiv_2208_03156

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_03156.main :=
  OMA.P_arxiv_2208_03156.solution_main
