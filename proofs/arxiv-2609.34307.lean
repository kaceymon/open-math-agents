import OMAStatements.S_arxiv_2609_34307
import Mathlib

namespace OMA.P_arxiv_2609_34307

open OMA.S_arxiv_2609_34307

theorem exists_step {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]
    (s : CompositionSeries (Submodule A V)) (P : Submodule A V → Prop)
    (h0 : P s.head) (hl : ¬ P s.last) :
    ∃ i : Fin s.length, P (s i.castSucc) ∧ ¬ P (s i.succ) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k (hk : k < s.length + 1), P (s ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro hk; exact h0
    | succ n ih =>
      intro hk
      exact hcon ⟨n, by omega⟩ (ih (by omega))
  exact hl (key s.length (by omega))

theorem solution_main : type_of% @OMA.S_arxiv_2609_34307.main := by
  intro G V _ _ _ _ _ H χ hfin hper
  obtain ⟨s, hs0, hsl⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfin
  obtain ⟨f, hf0, hfeq⟩ := hper
  refine ⟨s, hs0, hsl, ?_⟩
  obtain ⟨i, hi1, hi2⟩ := exists_step s (fun N => ∀ x ∈ N, f x = 0)
    (by
      rw [hs0]
      intro x hx
      rw [(Submodule.mem_bot _).1 hx]
      simp)
    (by
      rw [hsl]
      intro h
      apply hf0
      ext x
      exact h x Submodule.mem_top)
  refine ⟨i, ?_⟩
  push Not at hi2
  obtain ⟨v, hv, hfv⟩ := hi2
  set N := (s i.castSucc).comap (s i.succ).subtype with hN
  let φ : ↥(s i.succ) →ₗ[ℂ] ℂ := f.comp ((s i.succ).subtype.restrictScalars ℂ)
  have hφ : N.restrictScalars ℂ ≤ LinearMap.ker φ := by
    intro x hx
    exact hi1 _ hx
  let g := ((N.restrictScalars ℂ).liftQ φ hφ).comp
    (Submodule.Quotient.restrictScalarsEquiv ℂ N).symm.toLinearMap
  refine ⟨g, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h (Submodule.Quotient.mk ⟨v, hv⟩)
    exact hfv this
  · intro h x
    induction x using Submodule.Quotient.induction_on with
    | H y =>
      rw [← Submodule.Quotient.mk_smul]
      exact hfeq h y

end OMA.P_arxiv_2609_34307

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_34307.main :=
  OMA.P_arxiv_2609_34307.solution_main
