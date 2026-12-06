import OMAStatements.S_arxiv_2012_02751
import Mathlib

namespace OMA.P_arxiv_2012_02751

open Filter
open scoped Topology

/-- A net in a countable set S, indexed by a nonempty linear order, converging to x:
either some value is taken cofinally (then x is that value), or the order has a countable
cofinal subset and a sequence of values converges to x. -/
theorem key {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*} [LinearOrder ι]
    [Nonempty ι] (S V A : Set X) (hS : S.Countable) (hSA : S ⊆ A) (hV : IsClosed V)
    (hSV : S ⊆ V) (hB : ∀ y ∈ V, y ∈ seqClosure A → y ∈ A)
    (hAV : ∀ y, y ∈ A → y ∈ V → y ∈ S)
    (f : ι → X) (x : X) (hf : ∀ i, f i ∈ S) (ht : Tendsto f atTop (𝓝 x)) : x ∈ S := by
  by_cases hc : ∃ a ∈ S, ∀ i, ∃ j, i ≤ j ∧ f j = a
  · obtain ⟨a, ha, hfr⟩ := hc
    have hfreq : ∃ᶠ i in atTop, f i ∈ ({a} : Set X) :=
      frequently_atTop.2 (fun i => by
        obtain ⟨j, hj, e⟩ := hfr i
        exact ⟨j, hj, e⟩)
    have hxa : x ∈ ({a} : Set X) := isClosed_singleton.mem_of_frequently_of_tendsto hfreq ht
    rw [Set.mem_singleton_iff] at hxa
    rw [hxa]; exact ha
  · push Not at hc
    choose g hg using hc
    have hxV : x ∈ V := hV.mem_of_tendsto ht (Eventually.of_forall fun i => hSV (hf i))
    have : Countable S := hS.to_subtype
    have : Nonempty S := ⟨⟨f (Classical.arbitrary ι), hf _⟩⟩
    obtain ⟨e, he⟩ := exists_surjective_nat S
    let c : ℕ → ι := fun n => g (e n).1 (e n).2
    have hcof : ∀ i, ∃ n, i ≤ c n := by
      intro i
      obtain ⟨n, hn⟩ := he ⟨f i, hf i⟩
      refine ⟨n, ?_⟩
      by_contra h
      push Not at h
      have h2 := hg (e n).1 (e n).2 i h.le
      simp [hn] at h2
    have hmono : Monotone (partialSups c) := partialSups_monotone c
    have hs : Tendsto (partialSups c) atTop atTop :=
      tendsto_atTop_atTop_of_monotone hmono (fun i => by
        obtain ⟨n, hn⟩ := hcof i
        exact ⟨n, hn.trans (le_partialSups c n)⟩)
    have hx : x ∈ seqClosure A := ⟨f ∘ partialSups c, fun n => hSA (hf _), ht.comp hs⟩
    exact hAV x (hB x hxV hx) hxV

theorem solution_main : type_of% @OMA.S_arxiv_2012_02751.main := by
  intro X _ _ hP A hA z hz
  by_contra hzB
  have hU : (closure (seqClosure A \ A))ᶜ ∈ 𝓝 z :=
    isClosed_closure.isOpen_compl.mem_nhds hzB
  obtain ⟨V, hVn, hVc, hVsub⟩ := exists_mem_nhds_isClosed_subset hU
  have hrad : OMA.S_arxiv_2012_02751.RadiallyClosed (A ∩ V) := by
    intro κ _ _ f x hf ht
    refine key (A ∩ V) V A (hA.mono Set.inter_subset_left) Set.inter_subset_left hVc
      Set.inter_subset_right ?_ (fun y h1 h2 => ⟨h1, h2⟩) f x hf ht
    intro y hyV hys
    by_contra hyA
    exact hVsub hyV (subset_closure ⟨hys, hyA⟩)
  have hSc := hP (A ∩ V) hrad
  have hzS : z ∈ closure (A ∩ V) := by
    rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨y, ⟨hyt, hyV⟩, hyA⟩ := mem_closure_iff_nhds.1 hz.1 (t ∩ V) (inter_mem ht hVn)
    exact ⟨y, hyt, hyA, hyV⟩
  rw [hSc.closure_eq] at hzS
  exact hz.2 hzS.1

end OMA.P_arxiv_2012_02751

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02751.main :=
  OMA.P_arxiv_2012_02751.solution_main
