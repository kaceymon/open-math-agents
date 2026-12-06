import OMAStatements.S_arxiv_2604_07237
import Mathlib

namespace OMA.P_arxiv_2604_07237

open OMA.S_arxiv_2604_07237

lemma walk_dist {X : Type*} [MetricSpace X] {r : ℝ} {U : Set X} {u v : U}
    (p : (stepGraph r U).Walk u v) : dist u.val v.val ≤ p.length * r := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rename_i a b c
    have hh : a ≠ b ∧ dist a.val b.val ≤ r := h
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc dist a.val c.val ≤ dist a.val b.val + dist b.val c.val := dist_triangle _ _ _
      _ ≤ r + p.length * r := add_le_add hh.2 ih
      _ = (p.length + 1) * r := by ring

lemma path_len {X : Type*} [MetricSpace X] {r : ℝ} {U : Set X} {N : ℕ} {u v : U}
    (hN : ((stepGraph r U).connectedComponentMk u).supp.encard ≤ N)
    (p : (stepGraph r U).Walk u v) (hp : p.IsPath) : p.length ≤ N := by
  classical
  have hsub : ((p.support.toFinset : Finset U) : Set U) ⊆
      ((stepGraph r U).connectedComponentMk u).supp := by
    intro w hw
    simp only [Finset.mem_coe, List.mem_toFinset] at hw
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨(p.takeUntil w hw).reverse⟩
  have h1 := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at h1
  have hc : p.support.toFinset.card = p.support.length :=
    List.toFinset_card_of_nodup hp.support_nodup
  rw [SimpleGraph.Walk.length_support] at hc
  have h2 : (p.support.toFinset.card : ℕ∞) ≤ N := h1.trans hN
  have h3 : p.support.toFinset.card ≤ N := by exact_mod_cast h2
  omega

theorem solution_main : type_of% @OMA.S_arxiv_2604_07237.main := by
  intro X _ d _ hU r hr
  obtain ⟨U, N, hcov, hN⟩ := hU r hr
  classical
  refine ⟨fun i => {S | ∃ C : (stepGraph r (U i)).ConnectedComponent,
    S = Subtype.val '' C.supp}, N * r, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, _, ⟨(stepGraph r (U i)).connectedComponentMk ⟨x, hi⟩, rfl⟩, ⟨⟨x, hi⟩, rfl, rfl⟩⟩
  · rintro i S ⟨C, rfl⟩ x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha hb
    have hab : (stepGraph r (U i)).Reachable a b := by
      rw [← SimpleGraph.ConnectedComponent.eq, ha, hb]
    obtain ⟨p⟩ := hab
    have hlen : p.bypass.length ≤ N :=
      path_len (by rw [ha]; exact hN i C) p.bypass p.bypass_isPath
    calc dist a.val b.val ≤ p.bypass.length * r := walk_dist p.bypass
      _ ≤ N * r := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hr.le
  · rintro i S T ⟨C, rfl⟩ ⟨C', rfl⟩ hne
    have hCC : C ≠ C' := by
      rintro rfl
      exact hne rfl
    have far : ∀ a ∈ C.supp, ∀ b ∈ C'.supp, r < dist a.val b.val := by
      intro a ha b hb
      by_contra hle
      rw [not_lt] at hle
      apply hCC
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha hb
      rw [← ha, ← hb, SimpleGraph.ConnectedComponent.eq]
      by_cases hab : a = b
      · subst hab
        rfl
      · exact SimpleGraph.Adj.reachable (show (stepGraph r (U i)).Adj a b from ⟨hab, hle⟩)
    have fin : ∀ C'' : (stepGraph r (U i)).ConnectedComponent,
        (Subtype.val '' C''.supp).Finite := by
      intro C''
      have h1 : C''.supp.encard ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hN i C'')
      exact (Set.encard_ne_top_iff.mp h1).image _
    by_cases hP : ((Subtype.val '' C.supp) ×ˢ (Subtype.val '' C'.supp)).Nonempty
    · obtain ⟨p, hp, hmin⟩ := Set.exists_min_image _ (fun p : X × X => dist p.1 p.2)
        ((fin C).prod (fin C')) hP
      obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ := hp
      refine ⟨dist p.1 p.2, ?_, fun x hx y hy => hmin (x, y) ⟨hx, hy⟩⟩
      rw [← h1, ← h2]
      exact far a ha b hb
    · exact ⟨r + 1, by linarith, fun x hx y hy => absurd ⟨(x, y), hx, hy⟩ hP⟩

end OMA.P_arxiv_2604_07237

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main :=
  OMA.P_arxiv_2604_07237.solution_main
