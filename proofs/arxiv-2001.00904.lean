import OMAStatements.S_arxiv_2001_00904
import Mathlib

namespace OMA.P_arxiv_2001_00904

open Set Filter Topology

lemma right_ext (S : Set ℝ) (γ : ℝ → ℝ)
    (hS : S = {x ∈ Ico (0 : ℝ) 1 | 0 < γ x})
    (hγ : ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt γ (Ici x) x)
    (x : ℝ) (hx : x ∈ S) : ∃ u, x < u ∧ Ico x u ⊆ S := by
  subst hS
  obtain ⟨hxI, hpos⟩ := hx
  have h1 : ∀ᶠ y in 𝓝[≥] x, 0 < γ y := (hγ x hxI).eventually (lt_mem_nhds hpos)
  have h2 : ∀ᶠ y in 𝓝[≥] x, y < 1 := nhdsWithin_le_nhds (Iio_mem_nhds hxI.2)
  have h3 : ∀ᶠ y in 𝓝[≥] x, x ≤ y := self_mem_nhdsWithin
  have h4 : {y ∈ Ico (0 : ℝ) 1 | 0 < γ y} ∈ 𝓝[≥] x := by
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    exact ⟨⟨le_trans hxI.1 hy3, hy2⟩, hy1⟩
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp h4
  exact ⟨u, hu, hsub⟩

lemma comp_shape (S : Set ℝ) (hSI : S ⊆ Ico 0 1)
    (hext : ∀ x ∈ S, ∃ u, x < u ∧ Ico x u ⊆ S)
    (x : ℝ) (hx : x ∈ S) :
    ∃ a b : ℝ, a < b ∧ (connectedComponentIn S x = Ioo a b ∨
      connectedComponentIn S x = Ico a b) := by
  set C := connectedComponentIn S x with hCdef
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCS : C ⊆ S := connectedComponentIn_subset S x
  have hCI : C ⊆ Ico 0 1 := hCS.trans hSI
  have hbdd : BddAbove C := ⟨1, fun y hy => (hCI hy).2.le⟩
  -- the supremum is not attained
  have hnotsup : sSup C ∉ C := by
    intro hb
    obtain ⟨u, hu, hsub⟩ := hext _ (hCS hb)
    have hpre : IsPreconnected (C ∪ Ico (sSup C) u) :=
      IsPreconnected.union (sSup C) hb (left_mem_Ico.mpr hu)
        isPreconnected_connectedComponentIn isPreconnected_Ico
    have hsub2 : C ∪ Ico (sSup C) u ⊆ C :=
      hpre.subset_connectedComponentIn (Or.inl hxC) (union_subset hCS hsub)
    have hm : (sSup C + u) / 2 ∈ C := hsub2 (Or.inr ⟨by linarith, by linarith⟩)
    have := le_csSup hbdd hm
    linarith
  have hmem := (isPreconnected_connectedComponentIn (x := x) (F := S)).mem_intervals
  rw [← hCdef] at hmem
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h
  · have hx' := (Set.ext_iff.mp h x).mp hxC
    exact absurd ((Set.ext_iff.mp h _).mpr (right_mem_Icc.mpr (hx'.1.trans hx'.2))) hnotsup
  · have hx' := (Set.ext_iff.mp h x).mp hxC
    exact ⟨sInf C, sSup C, lt_of_le_of_lt hx'.1 hx'.2, Or.inr h⟩
  · have hx' := (Set.ext_iff.mp h x).mp hxC
    exact absurd ((Set.ext_iff.mp h _).mpr (right_mem_Ioc.mpr (lt_of_lt_of_le hx'.1 hx'.2)))
      hnotsup
  · have hx' := (Set.ext_iff.mp h x).mp hxC
    exact ⟨sInf C, sSup C, hx'.1.trans hx'.2, Or.inl h⟩
  · have hm : max (sInf C) 1 ∈ C :=
      (Set.ext_iff.mp h _).mpr (show sInf C ≤ max (sInf C) 1 from le_max_left _ _)
    exact absurd (hCI hm).2 (not_lt.mpr (le_max_right _ _))
  · have h5 := le_max_left (sInf C) 1
    have hm : max (sInf C) 1 + 1 ∈ C :=
      (Set.ext_iff.mp h _).mpr (show sInf C < max (sInf C) 1 + 1 by linarith)
    have := (hCI hm).2; have := le_max_right (sInf C) 1; linarith
  · have hm : min (sSup C) (-1) ∈ C :=
      (Set.ext_iff.mp h _).mpr (show min (sSup C) (-1) ≤ sSup C from min_le_left _ _)
    have := (hCI hm).1; have := min_le_right (sSup C) (-1); linarith
  · have h5 := min_le_left (sSup C) (-1)
    have hm : min (sSup C) (-1) - 1 ∈ C :=
      (Set.ext_iff.mp h _).mpr (show min (sSup C) (-1) - 1 < sSup C by linarith)
    have := (hCI hm).1; have := min_le_right (sSup C) (-1); linarith
  · have hm : (2 : ℝ) ∈ C := (Set.ext_iff.mp h _).mpr (mem_univ _)
    have := (hCI hm).2; linarith
  · exact ((Set.ext_iff.mp h x).mp hxC).elim

theorem solution_main : type_of% @OMA.S_arxiv_2001_00904.main := by
  intro γ hγ
  set S : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | 0 < γ x} with hS
  have hSI : S ⊆ Ico 0 1 := fun y hy => hy.1
  have hext : ∀ x ∈ S, ∃ u, x < u ∧ Ico x u ⊆ S := right_ext S γ hS hγ
  -- every component contains a rational
  have hrat : ∀ x ∈ S, ∃ q : ℚ, (q : ℝ) ∈ connectedComponentIn S x := by
    intro x hx
    obtain ⟨u, hu, hsub⟩ := hext x hx
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hu
    refine ⟨q, ?_⟩
    exact (isPreconnected_Ico.subset_connectedComponentIn (left_mem_Ico.mpr hu) hsub)
      ⟨hq1.le, hq2⟩
  classical
  let r : Set ℝ → ℝ := fun T =>
    if h : ∃ q : ℚ, (q : ℝ) ∈ T then ((Classical.choose h : ℚ) : ℝ) else 0
  have hr : ∀ x ∈ S, r (connectedComponentIn S x) ∈ connectedComponentIn S x := by
    intro x hx
    have h := hrat x hx
    simp only [r, dif_pos h]
    exact Classical.choose_spec h
  set A : Set ℝ := (fun x => r (connectedComponentIn S x)) '' S with hA
  have hAS : ∀ a ∈ A, a ∈ S := by
    rintro a ⟨x, hx, rfl⟩
    exact connectedComponentIn_subset S x (hr x hx)
  have hAC : ∀ a ∈ A, ∃ x ∈ S, a = r (connectedComponentIn S x) ∧
      connectedComponentIn S a = connectedComponentIn S x := by
    rintro a ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl, (connectedComponentIn_eq (hr x hx)).symm⟩
  have hAcount : A.Countable := by
    refine (Set.countable_range (fun q : ℚ => (q : ℝ))).mono ?_
    rintro a ⟨x, hx, rfl⟩
    have h := hrat x hx
    simp only [r, dif_pos h]
    exact ⟨_, rfl⟩
  refine ⟨A, hAcount.to_subtype, fun a => connectedComponentIn S (a : ℝ), ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_iff]
    rintro y ⟨hyi, hyj⟩
    apply hij
    obtain ⟨xi, hxi, hai, hCi⟩ := hAC i i.2
    obtain ⟨xj, hxj, haj, hCj⟩ := hAC j j.2
    have e1 := connectedComponentIn_eq hyi
    have e2 := connectedComponentIn_eq hyj
    have hC : connectedComponentIn S xi = connectedComponentIn S xj := by
      rw [← hCi, ← hCj, e1, e2]
    apply Subtype.ext
    rw [hai, haj, hC]
  · intro i
    exact comp_shape S hSI hext i (hAS i i.2)
  · ext y
    simp only [mem_iUnion]
    constructor
    · intro hy
      refine ⟨⟨r (connectedComponentIn S y), ⟨y, hy, rfl⟩⟩, ?_⟩
      show y ∈ connectedComponentIn S (r (connectedComponentIn S y))
      rw [← connectedComponentIn_eq (hr y hy)]
      exact mem_connectedComponentIn hy
    · rintro ⟨i, hi⟩
      exact connectedComponentIn_subset S _ hi

end OMA.P_arxiv_2001_00904

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_00904.main :=
  OMA.P_arxiv_2001_00904.solution_main
