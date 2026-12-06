import OMAStatements.S_arxiv_2103_09177
import Mathlib

namespace OMA.P_arxiv_2103_09177

open Set

theorem solution_main : type_of% @OMA.S_arxiv_2103_09177.main := by
  intro F ι _ classes risk empirical penalty erm chosen hbdd hmem hmin hsel best
  refine ⟨?_, ?_⟩
  · intro hdev
    refine le_csInf ⟨_, chosen, rfl⟩ ?_
    rintro _ ⟨r, rfl⟩
    have hne : (risk '' classes r).Nonempty := ⟨_, mem_image_of_mem _ (hmem r)⟩
    have hb : BddBelow (risk '' classes r) :=
      hbdd.mono (by rintro _ ⟨f, _, rfl⟩; exact ⟨f, rfl⟩)
    have key : risk (erm chosen) - 2 * penalty r ≤ sInf (risk '' classes r) := by
      apply le_csInf hne
      rintro _ ⟨f, hf, rfl⟩
      have h1 := hdev chosen (erm chosen) (hmem chosen)
      have h2 := hdev r f hf
      have h3 := hmin r f hf
      have h4 := hsel r
      rw [abs_le] at h1 h2
      linarith [h1.1, h1.2, h2.1, h2.2]
    show risk (erm chosen) - best ≤ sInf (risk '' classes r) - best + 2 * penalty r
    linarith
  · intro hmono hpen opt hopt hoptmin hdev
    refine le_csInf ⟨_, chosen, rfl⟩ ?_
    rintro _ ⟨r, rfl⟩
    have hinf : sInf (risk '' classes r) = risk (opt r) := by
      apply IsLeast.csInf_eq
      refine ⟨mem_image_of_mem _ (hopt r), ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      exact hoptmin r f hf
    show risk (erm chosen) - best ≤ sInf (risk '' classes r) - best + 3 * penalty r
    rw [hinf]
    have pr : 0 ≤ penalty r := by
      have := (hdev r (opt r) (hopt r)).1
      linarith
    have pc : 0 ≤ penalty chosen := by
      have := (hdev chosen (opt chosen) (hopt chosen)).1
      linarith
    have hs := hsel r
    rcases le_total chosen r with hcr | hrc
    · have hf : erm chosen ∈ classes r := hmono hcr (hmem chosen)
      have h1 := (hdev r (erm chosen) hf).1
      have h2 := hmin r (opt r) (hopt r)
      linarith
    · have ho : opt r ∈ classes chosen := hmono hrc (hopt r)
      have hp := hpen hrc
      have a1 := hdev chosen (erm chosen) (hmem chosen)
      have a2 := hdev chosen (opt r) ho
      have a3 := hmin chosen (opt chosen) (hopt chosen)
      have a4 := hoptmin chosen (erm chosen) (hmem chosen)
      have a5 := hmin r (opt r) (hopt r)
      linarith [a1.1, a1.2, a2.1, a2.2]

end OMA.P_arxiv_2103_09177

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177.main :=
  OMA.P_arxiv_2103_09177.solution_main
