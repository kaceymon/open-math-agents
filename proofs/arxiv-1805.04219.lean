import OMAStatements.S_arxiv_1805_04219
import Mathlib

namespace OMA.P_arxiv_1805_04219

open OMA.S_arxiv_1805_04219

universe u

section
variable {L : Type*} [Lattice L] [BoundedOrder L] {X : Type u}

def toFam (d : Ultra L X) : EqFamily L X where
  rel a :=
    { r := fun x y => d.dist x y ≤ a
      iseqv :=
        { refl := fun x => by rw [(d.zero_iff x x).2 rfl]; exact bot_le
          symm := fun h => by rw [d.symm]; exact h
          trans := fun h1 h2 => le_trans (d.triangle _ _ _) (sup_le h1 h2) } }
  meet_rel a b := by
    ext x y
    rw [Setoid.inf_iff_and]
    exact le_inf_iff
  bot_rel := by
    ext x y
    show d.dist x y ≤ ⊥ ↔ x = y
    rw [le_bot_iff, d.zero_iff]
  top_rel := by
    ext x y
    show d.dist x y ≤ ⊤ ↔ True
    simp

theorem toFam_rel (d : Ultra L X) (a : L) (x y : X) :
    (toFam d).rel a x y ↔ d.dist x y ≤ a := Iff.rfl

theorem fam_mono (F : EqFamily L X) {a b : L} (h : a ≤ b) {x y : X}
    (hr : F.rel a x y) : F.rel b x y := by
  have : F.rel (a ⊓ b) x y := by rw [inf_eq_left.2 h]; exact hr
  rw [F.meet_rel, Setoid.inf_iff_and] at this
  exact this.2

variable [Finite L]

noncomputable def fdist (F : EqFamily L X) (x y : X) : L := by
  classical
  haveI := Fintype.ofFinite L
  exact (Finset.univ.filter (fun a => F.rel a x y)).inf id

theorem fdist_rel (F : EqFamily L X) (x y : X) : F.rel (fdist F x y) x y := by
  classical
  unfold fdist
  apply Finset.inf_induction (p := fun a => F.rel a x y)
  · rw [F.top_rel]; trivial
  · intro a ha b hb
    show F.rel (a ⊓ b) x y
    rw [F.meet_rel, Setoid.inf_iff_and]
    exact ⟨ha, hb⟩
  · intro b hb
    exact (Finset.mem_filter.1 hb).2

theorem fdist_le_iff (F : EqFamily L X) (a : L) (x y : X) :
    fdist F x y ≤ a ↔ F.rel a x y := by
  classical
  constructor
  · intro h
    exact fam_mono F h (fdist_rel F x y)
  · intro h
    letI : Fintype L := Fintype.ofFinite L
    unfold fdist
    exact Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

noncomputable def toUltra (F : EqFamily L X) : Ultra L X where
  dist := fdist F
  zero_iff x y := by
    rw [← le_bot_iff, fdist_le_iff, F.bot_rel]
    rfl
  symm x y := by
    apply le_antisymm
    · rw [fdist_le_iff]; exact Setoid.symm' _ (fdist_rel F y x)
    · rw [fdist_le_iff]; exact Setoid.symm' _ (fdist_rel F x y)
  triangle x y z := by
    rw [fdist_le_iff]
    exact Setoid.trans' _ (fam_mono F le_sup_left (fdist_rel F x y))
      (fam_mono F le_sup_right (fdist_rel F y z))

noncomputable def equivUF : Ultra L X ≃ EqFamily L X where
  toFun := toFam
  invFun := toUltra
  left_inv d := by
    have h : (toUltra (toFam d)).dist = d.dist := by
      funext x y
      apply le_antisymm
      · rw [show (toUltra (toFam d)).dist x y = fdist (toFam d) x y from rfl,
          fdist_le_iff]
        exact le_refl (d.dist x y)
      · have := fdist_rel (toFam d) x y
        exact this
    cases d
    simp only [toUltra] at h ⊢
    simp only [Ultra.mk.injEq]
    exact h
  right_inv F := by
    have h : (toFam (toUltra F)).rel = F.rel := by
      funext a
      ext x y
      exact fdist_le_iff F a x y
    cases F
    simp only [toFam] at h ⊢
    simp only [EqFamily.mk.injEq]
    exact h

end

theorem solution_main : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  refine ⟨fun X => equivUF, fun X d a x y => Iff.rfl, ?_⟩
  intro X Y d d' S f
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have := h x y
      rw [hxy, (d'.zero_iff _ _).2 rfl] at this
      exact Subtype.ext ((d.zero_iff _ _).1 this.symm)
    · intro a x y
      show d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a
      rw [h x y]
  · rintro ⟨-, h⟩ x y
    have h1 : ∀ a, d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a := fun a => h a x y
    exact le_antisymm ((h1 _).1 le_rfl) ((h1 _).2 le_rfl)

end OMA.P_arxiv_1805_04219

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main :=
  OMA.P_arxiv_1805_04219.solution_main
