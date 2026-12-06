import OMAStatements.S_arxiv_2208_02726
import Mathlib

namespace OMA.P_arxiv_2208_02726

open OMA.S_arxiv_2208_02726

def Hit {p n : ℕ} (V : Finset (Fin n → ZMod p)) (a : Fin n → ZMod p) (S : Finset (Fin n)) :
    Prop :=
  ∀ b ∈ V, b ≠ a → ∃ i ∈ S, a i ≠ b i

theorem fits_iff {p n : ℕ} [Fact p.Prime] (V : Finset (Fin n → ZMod p))
    (a : Fin n → ZMod p) (ha : a ∈ V) (S : Finset (Fin n)) :
    Fits V (fun x => if x = a then 1 else 0) S ↔ Hit V a S := by
  constructor
  · rintro ⟨f, hf, hV⟩ b hb hba
    by_contra h
    push_neg at h
    have h1 := hf a b h
    rw [hV a ha, hV b hb] at h1
    simp [hba] at h1
  · intro h
    refine ⟨fun x => if ∀ i ∈ S, x i = a i then 1 else 0, ?_, ?_⟩
    · intro x y hxy
      have hiff : (∀ i ∈ S, x i = a i) ↔ (∀ i ∈ S, y i = a i) := by
        constructor <;> intro H i hi
        · rw [← hxy i hi]; exact H i hi
        · rw [hxy i hi]; exact H i hi
      simp only [hiff]
    · intro v hv
      by_cases hva : v = a
      · subst hva; simp
      · obtain ⟨i, hi, hne⟩ := h v hv hva
        have hn : ¬ ∀ j ∈ S, v j = a j := fun H => hne (H i hi).symm
        dsimp only
        rw [if_neg hn, if_neg hva]

theorem exists_min {n : ℕ} (P : Finset (Fin n) → Prop) (S0 : Finset (Fin n)) (h0 : P S0) :
    ∃ S ⊆ S0, P S ∧ ∀ S' ⊂ S, ¬ P S' := by
  classical
  obtain ⟨S, hS, hmin⟩ := (S0.powerset.filter P).exists_min_image Finset.card
    ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (subset_refl _), h0⟩⟩
  have hS' := Finset.mem_filter.mp hS
  refine ⟨S, Finset.mem_powerset.mp hS'.1, hS'.2, fun S' hsub hP => ?_⟩
  have hle := hmin S' (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hsub.subset.trans (Finset.mem_powerset.mp hS'.1)), hP⟩)
  exact absurd (Finset.card_lt_card hsub) (not_lt.mpr hle)

theorem solution_main : type_of% @OMA.S_arxiv_2208_02726.main := by
  intro p _ n V hcard hd
  obtain ⟨a, ha, hdiag⟩ := hd
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < V.card) a
  have hHu : Hit V a Finset.univ := fun c hc hca => by
    have h2 := hdiag c hc hca
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega :
      0 < (Finset.univ.filter (fun i => a i ≠ c i)).card)
    exact ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  obtain ⟨H1, -, hH1, hH1m⟩ := exists_min (Hit V a) Finset.univ hHu
  obtain ⟨h, hh, -⟩ := hH1 b hb hba
  have hHe : Hit V a (Finset.univ.erase h) := fun c hc hca => by
    have h2 := hdiag c hc hca
    obtain ⟨i, hi, hih⟩ := Finset.exists_mem_ne (by omega :
      1 < (Finset.univ.filter (fun i => a i ≠ c i)).card) h
    exact ⟨i, Finset.mem_erase.mpr ⟨hih, Finset.mem_univ _⟩, (Finset.mem_filter.mp hi).2⟩
  obtain ⟨H2, hH2s, hH2, hH2m⟩ := exists_min (Hit V a) _ hHe
  refine ⟨fun x => if x = a then 1 else 0, H1, H2, ?_, ?_, ?_⟩
  · intro heq
    have hmem := hH2s (heq ▸ hh)
    simp at hmem
  · exact ⟨(fits_iff V a ha H1).2 hH1,
      fun S' hS' hf => hH1m S' hS' ((fits_iff V a ha S').1 hf)⟩
  · exact ⟨(fits_iff V a ha H2).2 hH2,
      fun S' hS' hf => hH2m S' hS' ((fits_iff V a ha S').1 hf)⟩

end OMA.P_arxiv_2208_02726

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02726.main :=
  OMA.P_arxiv_2208_02726.solution_main
