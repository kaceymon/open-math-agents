import OMAStatements.S_arxiv_2602_17823
import Mathlib

namespace OMA.P_arxiv_2602_17823

open OMA.S_arxiv_2602_17823

theorem solution_main : type_of% @OMA.S_arxiv_2602_17823.main := by
  intro n K c h D _hK _hnorm _hc _hc0 hD hh hDc x κ r hκ hr
  have hcont : Continuous (fun q : ℝ => D (x + q • κ) κ - c κ) := by
    have h1 : Continuous (fun q : ℝ => x + q • κ) := by fun_prop
    have h2 : Continuous (fun q : ℝ => D (x + q • κ)) := hD.comp h1
    exact (h2.clm_apply continuous_const).sub continuous_const
  have hderiv : ∀ q ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun q : ℝ => h (x + q • κ) - q * c κ) (D (x + q • κ) κ - c κ) q := by
    intro q _
    have hl : HasDerivAt (fun q : ℝ => x + q • κ) κ q := by
      simpa using ((hasDerivAt_id q).smul_const κ).const_add x
    have hcomp := (hh (x + q • κ)).comp_hasDerivAt q hl
    have hm : HasDerivAt (fun q : ℝ => q * c κ) (c κ) q := by
      simpa using (hasDerivAt_id q).mul_const (c κ)
    exact hcomp.sub hm
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 r)
  refine ⟨?_, ?_⟩
  · rw [hint]
    simp only [zero_smul, add_zero, zero_mul, sub_zero]
    ring
  · have hle : (∫ q in (0 : ℝ)..r, (D (x + q • κ) κ - c κ)) ≤ ∫ q in (0 : ℝ)..r, (0 : ℝ) := by
      apply intervalIntegral.integral_mono_on hr (hcont.intervalIntegrable 0 r)
        intervalIntegrable_const
      intro q _
      have := hDc (x + q • κ) κ hκ
      linarith
    simpa using hle

end OMA.P_arxiv_2602_17823

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main :=
  OMA.P_arxiv_2602_17823.solution_main
