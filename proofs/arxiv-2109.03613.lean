import OMAStatements.S_arxiv_2109_03613
import Mathlib

namespace OMA.P_arxiv_2109_03613

open OMA.S_arxiv_2109_03613

theorem solution_main : type_of% @OMA.S_arxiv_2109_03613.main := by
  intro A _hA a b u z ha hb h1 h2
  have hA' := ha.hasFDerivAt
  have hB' := hb.hasFDerivAt
  have hφ := ((((hA'.add_const 1).mul (hA'.add_const 1)).const_mul A).add
    (((hB'.add_const 1).mul (hB'.add_const 1)).const_mul (1 / 2 : ℝ))).sub_const (3 / 2 : ℝ)
  have hδ := hφ.sub (hA'.const_mul (3 : ℝ))
  have hD : materialDeriv u (densityCorrection A a b) z =
      A * ((a z + 1) * materialDeriv u a z + (a z + 1) * materialDeriv u a z) +
      (1 / 2 : ℝ) * ((b z + 1) * materialDeriv u b z + (b z + 1) * materialDeriv u b z) -
      3 * materialDeriv u a z := by
    unfold materialDeriv
    have hδ' : HasFDerivAt (densityCorrection A a b)
        (A • ((a z + 1) • fderiv ℝ a z + (a z + 1) • fderiv ℝ a z) +
          (1 / 2 : ℝ) • ((b z + 1) • fderiv ℝ b z + (b z + 1) • fderiv ℝ b z) -
          (3 : ℝ) • fderiv ℝ a z) z := by
      refine hδ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp only [densityCorrection, effectivePressure, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
      ring
    rw [hδ'.fderiv]
    simp
    ring
  rw [hD]
  simp only [densityCorrection, effectivePressure]
  linear_combination (2 * A * (a z + 1) - 3) * h1 + (b z + 1) * h2

end OMA.P_arxiv_2109_03613

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_03613.main :=
  OMA.P_arxiv_2109_03613.solution_main
