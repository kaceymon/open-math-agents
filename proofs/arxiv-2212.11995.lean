import OMAStatements.S_arxiv_2212_11995
import Mathlib

namespace OMA.P_arxiv_2212_11995

open Filter Topology

theorem solution_main : type_of% @OMA.S_arxiv_2212_11995.main := by
  intro W _ _ _ d _hd P Q hP a
  constructor
  · intro ha
    refine ⟨fun n => (P n).val.starProjection a, fun n => Submodule.starProjection_apply_mem _ a, ?_⟩
    have h1 : Tendsto (fun n => (P n).val.starProjection a) atTop (𝓝 (Q.val.starProjection a)) :=
      ((ContinuousLinearMap.apply ℂ W a).continuous.tendsto _).comp hP
    rwa [Submodule.starProjection_eq_self_iff.mpr ha] at h1
  · rintro ⟨x, hx, hxa⟩
    have hc : Continuous (fun p : (W →L[ℂ] W) × W => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    have h2 : Tendsto (fun n => (P n).val.starProjection (x n)) atTop
        (𝓝 (Q.val.starProjection a)) :=
      (hc.tendsto (Q.val.starProjection, a)).comp (hP.prodMk_nhds hxa)
    have h3 : (fun n => (P n).val.starProjection (x n)) = x := by
      funext n
      exact Submodule.starProjection_eq_self_iff.mpr (hx n)
    rw [h3] at h2
    have h4 := tendsto_nhds_unique hxa h2
    rw [h4]
    exact Submodule.starProjection_apply_mem _ a

end OMA.P_arxiv_2212_11995

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995.main :=
  OMA.P_arxiv_2212_11995.solution_main
