import OMAStatements.S_arxiv_2201_06543
import Mathlib

namespace OMA.P_arxiv_2201_06543

open OMA.S_arxiv_2201_06543

theorem project_nil {A : Type} (S : Set A) : project S [] = [] := by
  unfold project; simp

theorem project_cons_mem {A : Type} (S : Set A) (a : A) (w : List A) (h : a ∈ S) :
    project S (a :: w) = a :: project S w := by
  unfold project; simp [h]

theorem project_cons_not_mem {A : Type} (S : Set A) (a : A) (w : List A) (h : a ∉ S) :
    project S (a :: w) = project S w := by
  unfold project; simp [h]

theorem project_append {A : Type} (S : Set A) (u v : List A) :
    project S (u ++ v) = project S u ++ project S v := by
  unfold project; simp [List.filter_append]

theorem mem_project {A : Type} (S : Set A) (x : A) (w : List A) :
    x ∈ project S w ↔ x ∈ w ∧ x ∈ S := by
  unfold project; simp

theorem swap_project {A : Type} (I : SimpleGraph A) {k : ℕ} (S : Fin k → Set A)
    (hS : ∀ a b, ¬ I.Adj a b ↔ ∃ i, a ∈ S i ∧ b ∈ S i) (u v : List A)
    (h : Swap I u v) (i : Fin k) : project (S i) u = project (S i) v := by
  cases h with
  | step pre a b post hab =>
    rw [project_append, project_append]
    congr 1
    have hn : ¬ (a ∈ S i ∧ b ∈ S i) := fun hh => (hS a b).2 ⟨i, hh⟩ hab
    by_cases ha : a ∈ S i <;> by_cases hb : b ∈ S i
    · exact absurd ⟨ha, hb⟩ hn
    · rw [project_cons_mem _ _ _ ha, project_cons_not_mem _ _ _ hb,
        project_cons_not_mem _ _ _ hb, project_cons_mem _ _ _ ha]
    · rw [project_cons_not_mem _ _ _ ha, project_cons_mem _ _ _ hb,
        project_cons_mem _ _ _ hb, project_cons_not_mem _ _ _ ha]
    · rw [project_cons_not_mem _ _ _ ha, project_cons_not_mem _ _ _ hb,
        project_cons_not_mem _ _ _ hb, project_cons_not_mem _ _ _ ha]

theorem eqv_project {A : Type} (I : SimpleGraph A) {k : ℕ} (S : Fin k → Set A)
    (hS : ∀ a b, ¬ I.Adj a b ↔ ∃ i, a ∈ S i ∧ b ∈ S i) (u v : List A)
    (h : Relation.EqvGen (Swap I) u v) (i : Fin k) : project (S i) u = project (S i) v := by
  induction h with
  | rel x y hxy => exact swap_project I S hS x y hxy i
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem eqv_cons {A : Type} (I : SimpleGraph A) (c : A) (u v : List A)
    (h : Relation.EqvGen (Swap I) u v) : Relation.EqvGen (Swap I) (c :: u) (c :: v) := by
  induction h with
  | rel x y hxy =>
    apply Relation.EqvGen.rel
    cases hxy with
    | step pre a b post hab =>
      have := Swap.step (c :: pre) a b post hab
      simpa using this
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem eqv_move {A : Type} (I : SimpleGraph A) (a : A) (q : List A) :
    ∀ p : List A, (∀ x ∈ p, I.Adj x a) →
      Relation.EqvGen (Swap I) (p ++ a :: q) (a :: (p ++ q)) := by
  intro p
  induction p with
  | nil => intro _; exact Relation.EqvGen.refl _
  | cons y p ih =>
    intro hp
    have h1 : Relation.EqvGen (Swap I) (y :: (p ++ a :: q)) (y :: a :: (p ++ q)) :=
      eqv_cons I y _ _ (ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)))
    have h2 : Relation.EqvGen (Swap I) (y :: a :: (p ++ q)) (a :: y :: (p ++ q)) := by
      apply Relation.EqvGen.rel
      have := Swap.step [] y a (p ++ q) (hp y List.mem_cons_self)
      simpa using this
    simpa using Relation.EqvGen.trans _ _ _ h1 h2

theorem first_occ {A : Type} (a : A) :
    ∀ v : List A, a ∈ v → ∃ p q, v = p ++ a :: q ∧ a ∉ p := by
  intro v
  induction v with
  | nil => intro h; simp at h
  | cons y v ih =>
    intro h
    by_cases hy : y = a
    · exact ⟨[], v, by simp [hy], by simp⟩
    · have hv : a ∈ v := by
        rcases List.mem_cons.1 h with h' | h'
        · exact absurd h'.symm hy
        · exact h'
      obtain ⟨p, q, hpq, hp⟩ := ih hv
      refine ⟨y :: p, q, by simp [hpq], ?_⟩
      intro hm
      rcases List.mem_cons.1 hm with h' | h'
      · exact hy h'.symm
      · exact hp h'

theorem backward {A : Type} (I : SimpleGraph A) {k : ℕ} (S : Fin k → Set A)
    (hS : ∀ a b, ¬ I.Adj a b ↔ ∃ i, a ∈ S i ∧ b ∈ S i) :
    ∀ u v : List A, (∀ i, project (S i) u = project (S i) v) →
      Relation.EqvGen (Swap I) u v := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => exact Relation.EqvGen.refl _
    | cons x v =>
      exfalso
      obtain ⟨i, hi, _⟩ := (hS x x).1 (I.irrefl (v := x))
      have := hv i
      rw [project_nil, project_cons_mem _ _ _ hi] at this
      simp at this
  | cons a u ih =>
    intro v hv
    obtain ⟨i0, hi0, _⟩ := (hS a a).1 (I.irrefl (v := a))
    have hav : a ∈ v := by
      have h0 := hv i0
      rw [project_cons_mem _ _ _ hi0] at h0
      have : a ∈ project (S i0) v := by rw [← h0]; exact List.mem_cons_self
      exact ((mem_project _ _ _).1 this).1
    obtain ⟨p, q, rfl, hap⟩ := first_occ a v hav
    have hadj : ∀ x ∈ p, I.Adj x a := by
      intro x hx
      by_contra hn
      obtain ⟨i, hxi, hai⟩ := (hS x a).1 hn
      have h1 := hv i
      rw [project_cons_mem _ _ _ hai, project_append, project_cons_mem _ _ _ hai] at h1
      have hxp : x ∈ project (S i) p := (mem_project _ _ _).2 ⟨hx, hxi⟩
      cases hpp : project (S i) p with
      | nil => rw [hpp] at hxp; simp at hxp
      | cons y r =>
        rw [hpp] at h1
        have hya : a = y := (List.cons.inj h1).1
        have hy : y ∈ project (S i) p := by rw [hpp]; exact List.mem_cons_self
        exact hap (hya ▸ ((mem_project _ _ _).1 hy).1)
    have hmove := eqv_move I a q p hadj
    have hu : ∀ i, project (S i) u = project (S i) (p ++ q) := by
      intro i
      have h1 := hv i
      rw [eqv_project I S hS _ _ hmove i] at h1
      by_cases hai : a ∈ S i
      · rw [project_cons_mem _ _ _ hai, project_cons_mem _ _ _ hai] at h1
        exact (List.cons.inj h1).2
      · rw [project_cons_not_mem _ _ _ hai, project_cons_not_mem _ _ _ hai] at h1
        exact h1
    exact Relation.EqvGen.trans _ _ _ (eqv_cons I a _ _ (ih _ hu))
      (Relation.EqvGen.symm _ _ hmove)

theorem solution_main : type_of% @OMA.S_arxiv_2201_06543.main := by
  intro A I k S hS u v
  exact ⟨fun h i => eqv_project I S hS u v h i, backward I S hS u v⟩

end OMA.P_arxiv_2201_06543

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06543.main :=
  OMA.P_arxiv_2201_06543.solution_main
