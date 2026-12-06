import OMAStatements.S_arxiv_2111_13398
import Mathlib

namespace OMA.P_arxiv_2111_13398

open OMA.S_arxiv_2111_13398

theorem hom_two_zero : periodicHomologyIs 2 0 2 := by
  unfold periodicHomologyIs periodicHomology
  let φ : (AddMonoidHom.mulLeft (0:ℤ)).ker →+ ZMod 2 :=
    (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.mulLeft (0:ℤ)).ker.subtype
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨⟨(y.val : ℤ), by simp⟩, ?_⟩
    simp [φ]
  have hker : φ.ker = (AddMonoidHom.mulLeft (2:ℤ)).range.comap
      (AddMonoidHom.mulLeft (0:ℤ)).ker.subtype := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, AddMonoidHom.mem_range,
      AddMonoidHom.coe_mulLeft, φ, AddMonoidHom.coe_comp, Function.comp_apply,
      Int.coe_castAddHom, AddSubgroup.coe_subtype]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by push_cast at hk; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by push_cast; linarith⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩

theorem hom_zero_two : periodicHomologyIs 0 2 1 := by
  unfold periodicHomologyIs periodicHomology
  have hs : Subsingleton ((AddMonoidHom.mulLeft (2:ℤ)).ker ⧸
      (AddMonoidHom.mulLeft (0:ℤ)).range.comap (AddMonoidHom.mulLeft (2:ℤ)).ker.subtype) := by
    constructor
    have h0 : ∀ q : ((AddMonoidHom.mulLeft (2:ℤ)).ker ⧸
        (AddMonoidHom.mulLeft (0:ℤ)).range.comap (AddMonoidHom.mulLeft (2:ℤ)).ker.subtype),
        q = 0 := by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        have hx : x = 0 := by
          obtain ⟨v, hv⟩ := x
          rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft] at hv
          have : v = 0 := by omega
          subst this
          rfl
        rw [hx]
        rfl
    intro a b
    rw [h0 a, h0 b]
  let e : ((AddMonoidHom.mulLeft (2:ℤ)).ker ⧸
      (AddMonoidHom.mulLeft (0:ℤ)).range.comap (AddMonoidHom.mulLeft (2:ℤ)).ker.subtype)
      ≃+ ZMod 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _ }
  exact ⟨e⟩

theorem solution_main : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  rcases Int.even_or_odd n with h | h
  · have hn : ¬ Odd n := Int.not_odd_iff_even.mpr h
    have hs : conjugationSign n = 1 := by simp [conjugationSign, h]
    have h0 : Even (0 : ℤ) := ⟨0, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [tateRealPlaceIs, hs, h0, if_true, h]
      norm_num
      exact hom_two_zero
    · have hi : ¬ Even (-1 : ℤ) := by decide
      simp only [tateRealPlaceIs, hs, hi, if_false, h, if_true]
      norm_num
      exact hom_zero_two
  · have hn : ¬ Even n := Int.not_even_iff_odd.mpr h
    have hs : conjugationSign n = -1 := by simp [conjugationSign, hn]
    have h0 : Even (0 : ℤ) := ⟨0, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [tateRealPlaceIs, hs, h0, hn, if_false, if_true]
      norm_num
      exact hom_zero_two
    · have hi : ¬ Even (-1 : ℤ) := by decide
      simp only [tateRealPlaceIs, hs, hi, if_false, hn]
      norm_num
      exact hom_two_zero

end OMA.P_arxiv_2111_13398

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main :=
  OMA.P_arxiv_2111_13398.solution_main
