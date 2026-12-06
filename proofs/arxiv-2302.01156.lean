import OMAStatements.S_arxiv_2302_01156
import Mathlib

namespace OMA.P_arxiv_2302_01156

open MeasureTheory
open OMA.S_arxiv_2302_01156

theorem solution_main : type_of% @OMA.S_arxiv_2302_01156.main := by
  intro Ω _ μ _ T a n _ hint horth x y
  have hfun : (fun ω => bandField T a n x ω * bandField T a n y ω) =
      fun ω => normalization a n ^ 2 *
        ∑ i ∈ Finset.Icc a n, ∑ j ∈ Finset.Icc a n, T i x ω * T j y ω := by
    funext ω
    simp only [bandField]
    rw [← Finset.sum_mul_sum]
    ring
  rw [hfun, integral_const_mul]
  congr 1
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j x y))]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [integral_finsetSum _ (fun j _ => hint i j x y)]
  simp only [horth]
  rw [Finset.sum_ite_eq' (Finset.Icc a n) i (fun _ => kernel i x y)]
  simp [hi]

end OMA.P_arxiv_2302_01156

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_01156.main :=
  OMA.P_arxiv_2302_01156.solution_main
