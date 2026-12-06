import OMAStatements.S_arxiv_2208_11795
import Mathlib

open MeasureTheory Set

namespace OMA.P_arxiv_2208_11795

open MeasureTheory Set

theorem half_subset {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (U V : Set X)
    (hU : interior (closure U) = U) (hV : interior (closure V) = V)
    (h : μ (U \ V) = 0) : U ⊆ V := by
  have hUo : IsOpen U := by rw [← hU]; exact isOpen_interior
  have hW : IsOpen (U \ closure V) := hUo.sdiff isClosed_closure
  have hW0 : μ (U \ closure V) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_right subset_closure) h
  have hWe : U \ closure V = ∅ := (hW.measure_eq_zero_iff μ).mp hW0
  have hsub : U ⊆ closure V := sdiff_eq_empty.mp hWe
  have h2 : interior U ⊆ interior (closure V) := interior_mono hsub
  rw [hUo.interior_eq, hV] at h2
  exact h2

theorem solution_main : type_of% @OMA.S_arxiv_2208_11795.main := by
  intro X _ _ μ _ U V hU hV h1 h2
  exact Subset.antisymm (half_subset μ U V hU hV h1) (half_subset μ V U hV hU h2)

end OMA.P_arxiv_2208_11795

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795.main :=
  OMA.P_arxiv_2208_11795.solution_main
