import OMAStatements.S_arxiv_2301_08681
import Mathlib

namespace OMA.P_arxiv_2301_08681

open CategoryTheory CategoryTheory.Limits

theorem solution_main : type_of% @OMA.S_arxiv_2301_08681.main := by
  intro Λ _ S hS h1 h3 h13 h31 hns
  have := hS.mono_f
  have := hS.epi_g
  refine ⟨?_, ?_⟩
  · intro hz
    exact h1.1 (Limits.IsZero.of_mono S.f hz)
  · intro f
    have hk : (S.f ≫ f) ≫ S.g = 0 := h13 _
    obtain ⟨f1, hf1'⟩ : ∃ f1, f1 ≫ S.f = S.f ≫ f := ⟨_, hS.exact.lift_f _ hk⟩
    have hd : S.f ≫ (f ≫ S.g) = 0 := by rw [← Category.assoc]; exact hk
    obtain ⟨f3, hf3'⟩ : ∃ f3, S.g ≫ f3 = f ≫ S.g := ⟨_, hS.exact.g_desc _ hd⟩
    rcases h1.2 f1 with e1 | e1 <;> rcases h3.2 f3 with e3 | e3
    · left
      have ha : S.f ≫ f = 0 := by rw [← hf1', e1, zero_comp]
      obtain ⟨h, hh⟩ : ∃ h, S.g ≫ h = f := ⟨_, hS.exact.g_desc _ ha⟩
      have hhb : h ≫ S.g = 0 := by
        rw [← cancel_epi S.g, ← Category.assoc, hh, ← hf3', e3, comp_zero]
      have h0 : hS.exact.lift h hhb = 0 := h31 _
      have hh0 : h = 0 := by rw [← hS.exact.lift_f h hhb, h0, zero_comp]
      rw [← hh, hh0, comp_zero]
    · exfalso
      apply hns
      have ha : S.f ≫ f = 0 := by rw [← hf1', e1, zero_comp]
      obtain ⟨h, hh⟩ : ∃ h, S.g ≫ h = f := ⟨_, hS.exact.g_desc _ ha⟩
      have hhb : h ≫ S.g = f3 := by
        rw [← cancel_epi S.g, ← Category.assoc, hh, hf3']
      refine ⟨inv f3 ≫ h, ?_⟩
      rw [Category.assoc, hhb, IsIso.inv_hom_id]
    · exfalso
      apply hns
      have hb : f ≫ S.g = 0 := by rw [← hf3', e3, comp_zero]
      obtain ⟨r, hr⟩ : ∃ r, r ≫ S.f = f := ⟨_, hS.exact.lift_f _ hb⟩
      have har : S.f ≫ r = f1 := by
        rw [← cancel_mono S.f, Category.assoc, hr, hf1']
      have hr' : S.f ≫ (r ≫ inv f1) = 𝟙 _ := by
        rw [← Category.assoc, har, IsIso.hom_inv_id]
      have hz : S.f ≫ (𝟙 S.X₂ - (r ≫ inv f1) ≫ S.f) = 0 := by
        rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hr',
          Category.id_comp, sub_self]
      refine ⟨hS.exact.desc _ hz, ?_⟩
      rw [← cancel_epi S.g, ← Category.assoc, hS.exact.g_desc _ hz, Preadditive.sub_comp,
        Category.id_comp, Category.assoc, Category.assoc, S.zero, comp_zero, comp_zero, sub_zero,
        Category.comp_id]
    · right
      exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃'
        (ShortComplex.Hom.mk f1 f f3 hf1' hf3'.symm) hS hS e1 e3

end OMA.P_arxiv_2301_08681

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08681.main :=
  OMA.P_arxiv_2301_08681.solution_main
