import OMAStatements.S_arxiv_2108_03049
import Mathlib

namespace OMA.P_arxiv_2108_03049

open Module

theorem sgn_mul (a : ℤ) :
    ((if 0 ≤ a then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) * a = ((a.natAbs : ℕ) : ℤ) := by
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

theorem solution_main : type_of% @OMA.S_arxiv_2108_03049.main := by
  intro F _ m G _ b
  obtain ⟨n, o, hno, bO, bN, a, hs⟩ := G.exists_smith_normal_form_of_le b ⊤ le_top
  let bO' : Basis (Fin o) ℤ F := bO.map (LinearEquiv.ofTop ⊤ rfl)
  have hom : o = m := by
    have h1 := Module.finrank_eq_card_basis bO'
    have h2 := Module.finrank_eq_card_basis b
    simpa using h1.symm.trans h2
  subst hom
  have ha : ∀ i, a i ≠ 0 := by
    intro i hi
    have := hs i
    rw [hi, zero_smul] at this
    exact bN.ne_zero i (Subtype.ext this)
  let u : Fin n → ℤˣ := fun i => if 0 ≤ a i then 1 else -1
  refine ⟨n, hno, bO', bN.unitsSMul u, fun i => (a i).natAbs, ?_, ?_⟩
  · intro i
    exact Int.natAbs_pos.mpr (ha i)
  · intro i
    rw [Basis.unitsSMul_apply]
    have h := hs i
    simp only [bO', Basis.map_apply, LinearEquiv.ofTop_apply]
    rw [Submodule.coe_smul_of_tower, h, Units.smul_def, smul_smul, sgn_mul]

end OMA.P_arxiv_2108_03049

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03049.main :=
  OMA.P_arxiv_2108_03049.solution_main
