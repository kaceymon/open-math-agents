import OMAStatements.S_arxiv_1910_11149
import Mathlib

namespace OMA.P_arxiv_1910_11149

open Module OMA.S_arxiv_1910_11149

lemma e1_ne (m : ℕ) : ((1, 0, 0) : Ambient m) ≠ 0 := by
  intro h
  have := congrArg Prod.fst h
  simp at this

lemma finrank_firstLine (m : ℕ) : finrank ℝ (firstLine m) = 1 :=
  finrank_span_singleton (e1_ne m)

lemma mem_opp (m r : ℕ) (x : Ambient m) :
    x ∈ oppositeFlag m r ↔ x.1 = 0 ∧ x.2.1 ∈ middleFlag m r := by
  simp [oppositeFlag, Submodule.mem_prod]

lemma mem_exch (m r : ℕ) (x : Ambient m) :
    x ∈ exchangedFlag m r ↔ x.2.1 ∈ middleFlag m r ∧ x.2.2 = 0 := by
  simp [exchangedFlag, Submodule.mem_prod]

lemma mem_last (m : ℕ) (x : Ambient m) :
    x ∈ lastHyperplane m ↔ x.2.2 = 0 := by
  simp [lastHyperplane, Submodule.mem_prod]

lemma exch_le_last (m r : ℕ) : exchangedFlag m r ≤ lastHyperplane m := by
  intro x hx
  rw [mem_exch] at hx
  rw [mem_last]
  exact hx.2

lemma e1_mem_firstLine (m : ℕ) : ((1, 0, 0) : Ambient m) ∈ firstLine m :=
  Submodule.mem_span_singleton_self _

lemma key (m r : ℕ) (U : Submodule ℝ (Ambient m)) (hfl : firstLine m ≤ U)
    (hlh : U ≤ lastHyperplane m) :
    finrank ℝ ↥(U ⊓ exchangedFlag m r) = finrank ℝ ↥(U ⊓ oppositeFlag m r) + 1 := by
  have he1U : ((1, 0, 0) : Ambient m) ∈ U := hfl (e1_mem_firstLine m)
  have hsup : U ⊓ oppositeFlag m r ⊔ firstLine m = U ⊓ exchangedFlag m r := by
    apply le_antisymm
    · apply sup_le
      · intro x hx
        rw [Submodule.mem_inf] at hx ⊢
        refine ⟨hx.1, ?_⟩
        rw [mem_exch]
        rw [mem_opp] at hx
        exact ⟨hx.2.2, (mem_last m x).1 (hlh hx.1)⟩
      · apply le_inf hfl
        rw [firstLine, Submodule.span_le]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [SetLike.mem_coe, mem_exch]
        exact ⟨Submodule.zero_mem _, rfl⟩
    · intro x hx
      rw [Submodule.mem_inf] at hx
      rw [Submodule.mem_sup]
      refine ⟨x - x.1 • ((1, 0, 0) : Ambient m), ?_, x.1 • ((1, 0, 0) : Ambient m), ?_, ?_⟩
      · rw [Submodule.mem_inf]
        refine ⟨U.sub_mem hx.1 (U.smul_mem _ he1U), ?_⟩
        rw [mem_exch] at hx
        rw [mem_opp]
        constructor
        · simp
        · simpa using hx.2.1
      · exact Submodule.smul_mem _ _ (e1_mem_firstLine m)
      · abel
  have hinf : U ⊓ oppositeFlag m r ⊓ firstLine m = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨⟨_, hxo⟩, hxf⟩ := hx
    rw [firstLine, Submodule.mem_span_singleton] at hxf
    obtain ⟨a, rfl⟩ := hxf
    simp only [SetLike.mem_coe] at hxo
    rw [mem_opp] at hxo
    have ha : a = 0 := by simpa using hxo.1
    subst ha
    simp
  have h := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ oppositeFlag m r) (firstLine m)
  rw [hsup, hinf, finrank_bot, finrank_firstLine] at h
  omega

theorem solution_main : type_of% @OMA.S_arxiv_1910_11149.main := by
  intro m t I
  ext U
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, hfl, hlh, hi⟩
    refine ⟨h1, ?_, fun i => ?_⟩
    · rw [inf_eq_right.mpr hfl, finrank_firstLine]
    · rw [key m _ U hfl hlh]
      have := hi i
      omega
  · rintro ⟨h1, hf, hi⟩
    have hfl : firstLine m ≤ U := by
      have heq : U ⊓ firstLine m = firstLine m :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [finrank_firstLine]; exact hf)
      rw [← heq]
      exact inf_le_left
    have hlh : U ≤ lastHyperplane m := by
      rcases Nat.eq_zero_or_pos t with ht | ht
      · subst ht
        have heq : firstLine m = U :=
          Submodule.eq_of_le_of_finrank_le hfl (by rw [h1, finrank_firstLine])
        rw [← heq, firstLine, Submodule.span_le]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [SetLike.mem_coe, mem_last]
      · have hle := hi ⟨t - 1, by omega⟩
        have heq : U ⊓ exchangedFlag m ((I ⟨t - 1, by omega⟩).val + 1) = U :=
          Submodule.eq_of_le_of_finrank_le inf_le_left (by
            rw [h1]
            simp only at hle
            omega)
        rw [← heq]
        exact le_trans inf_le_right (exch_le_last _ _)
    refine ⟨h1, hfl, hlh, fun i => ?_⟩
    have := hi i
    rw [key m _ U hfl hlh] at this
    omega

end OMA.P_arxiv_1910_11149

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11149.main :=
  OMA.P_arxiv_1910_11149.solution_main
