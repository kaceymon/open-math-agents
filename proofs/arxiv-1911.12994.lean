import OMAStatements.S_arxiv_1911_12994
import Mathlib

namespace OMA.P_arxiv_1911_12994

open scoped NNReal ENNReal
open OMA.S_arxiv_1911_12994 Filter Topology Set

theorem le_firstZero {M : Type*} (J : M × ℝ≥0 → ℝ) (x : M) (c : ℝ≥0)
    (h : ∀ t, t ≤ c → J (x, t) ≠ 0) : (c : ℝ≥0∞) ≤ firstZero J x := by
  unfold firstZero
  apply le_sInf
  rintro _ ⟨t, ht, rfl⟩
  by_contra hlt
  exact h t (ENNReal.coe_lt_coe.1 (not_le.1 hlt)).le ht

theorem ne_of_lt_firstZero {M : Type*} (J : M × ℝ≥0 → ℝ) (x : M) (c : ℝ≥0)
    (h : (c : ℝ≥0∞) < firstZero J x) : ∀ t, t ≤ c → J (x, t) ≠ 0 := by
  intro t ht h0
  have h1 : firstZero J x ≤ (t : ℝ≥0∞) := sInf_le ⟨t, h0, rfl⟩
  have h2 : (t : ℝ≥0∞) ≤ c := ENNReal.coe_le_coe.2 ht
  exact absurd (h.trans_le (h1.trans h2)) (lt_irrefl _)

theorem pos_firstZero {M : Type*} [TopologicalSpace M] (J : M × ℝ≥0 → ℝ)
    (hJ : Continuous J) (h0 : ∀ x, J (x, 0) = 1) (x : M) : 0 < firstZero J x := by
  have hc : ContinuousAt (fun t : ℝ≥0 => J (x, t)) 0 :=
    (hJ.comp (Continuous.prodMk_right x)).continuousAt
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ≥0), J (x, t) ≠ 0 :=
    hc.eventually_ne (by simp [h0])
  obtain ⟨a, ha, hsub⟩ := (NNReal.nhds_zero_basis.eventually_iff).1 hne
  have hle := le_firstZero J x (a / 2) (fun t ht => hsub (lt_of_le_of_lt ht
    (NNReal.half_lt_self (ne_of_gt ha))))
  refine lt_of_lt_of_le ?_ hle
  exact ENNReal.coe_pos.2 (half_pos ha)

theorem lsc_firstZero {M : Type*} [TopologicalSpace M] (J : M × ℝ≥0 → ℝ)
    (hJ : Continuous J) : LowerSemicontinuous (firstZero J) := by
  intro x0 y hy
  obtain ⟨c, hyc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hy
  have hnz := ne_of_lt_firstZero J x0 c hc
  have hP : ∀ t ∈ Icc (0 : ℝ≥0) c, ∀ᶠ z : M × ℝ≥0 in 𝓝 (x0, t), J (z.1, z.2) ≠ 0 := by
    intro t ht
    exact hJ.continuousAt.eventually_ne (hnz t ht.2)
  have hev := (isCompact_Icc (a := (0 : ℝ≥0)) (b := c)).eventually_forall_of_forall_eventually
    (P := fun x t => J (x, t) ≠ 0) hP
  filter_upwards [hev] with x hx
  exact lt_of_lt_of_le hyc (le_firstZero J x c (fun t ht => hx t ⟨zero_le, ht⟩))

theorem solution_main : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hJ h0
  have hpos := pos_firstZero J hJ h0
  have hlsc := lsc_firstZero J hJ
  refine ⟨hpos, hlsc, ?_⟩
  intro K hK
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · exact ⟨1, one_pos, by simp [hKe]⟩
  · obtain ⟨a, haK, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hKn hK (hlsc.lowerSemicontinuousOn K)
    obtain ⟨e, he0, he⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hpos a)
    refine ⟨e, ENNReal.coe_pos.1 he0, ?_⟩
    intro x hx
    exact he.le.trans (isMinOn_iff.1 hmin x hx)

end OMA.P_arxiv_1911_12994

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main :=
  OMA.P_arxiv_1911_12994.solution_main
