import OMAStatements.S_arxiv_2203_06713
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.P_arxiv_2203_06713

open MeasureTheory
open scoped ENNReal
open OMA.S_arxiv_2203_06713

theorem step_covby {S Ω : Type*} [PartialOrder S] [Countable S]
    [MeasurableSpace Ω] (μ : Measure Ω) (Y : ℕ → Ω → S) (T : S → S → ℝ≥0∞)
    (hcompat : ∀ u v, T u v ≠ 0 ↔ u ⋖ v)
    (hlaw : ∀ (n : ℕ) (xs : Fin (n + 1) → S) (y : S),
      μ (history Y xs ∩ {ω | Y (n + 1) ω = y}) =
        μ (history Y xs) * T (xs (Fin.last n)) y) (n : ℕ) :
    ∀ᵐ ω ∂μ, Y n ω ⋖ Y (n + 1) ω := by
  rw [ae_iff]
  have hsub : {ω | ¬ Y n ω ⋖ Y (n + 1) ω} ⊆ ⋃ xs : Fin (n + 1) → S, ⋃ y : S,
      {ω | ω ∈ history Y xs ∧ Y (n + 1) ω = y ∧ ¬ xs (Fin.last n) ⋖ y} := by
    intro ω hω
    simp only [Set.mem_iUnion]
    refine ⟨fun i => Y i ω, Y (n + 1) ω, fun i => rfl, rfl, ?_⟩
    simpa using hω
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun xs => measure_iUnion_null fun y => ?_
  by_cases h : xs (Fin.last n) ⋖ y
  · have : {ω | ω ∈ history Y xs ∧ Y (n + 1) ω = y ∧ ¬ xs (Fin.last n) ⋖ y} = ∅ := by
      ext ω; simp [h]
    rw [this, measure_empty]
  · have hT : T (xs (Fin.last n)) y = 0 := by
      by_contra hne; exact h ((hcompat _ _).1 hne)
    refine measure_mono_null (t := history Y xs ∩ {ω | Y (n + 1) ω = y}) ?_ ?_
    · intro ω hω; exact ⟨hω.1, hω.2.1⟩
    · rw [hlaw, hT, mul_zero]

theorem solution_main : type_of% @OMA.S_arxiv_2203_06713.main := by
  intro S Ω _ _ _ _ _ μ _ Y hY T hstochastic rank hrank hcover hcompat hlaw
  have hA : ∀ᵐ ω ∂μ, ∀ n, rank (Y n ω) = rank (Y 0 ω) + n := by
    have hall : ∀ᵐ ω ∂μ, ∀ n, Y n ω ⋖ Y (n + 1) ω :=
      ae_all_iff.2 (step_covby μ Y T hcompat hlaw)
    filter_upwards [hall] with ω hω n
    induction n with
    | zero => simp
    | succ k ih => rw [← hcover _ _ (hω k), ih]; omega
  refine ⟨hA, ?_⟩
  intro x hx n
  have hms : ∀ s : Set S, MeasurableSet s := fun s => s.to_countable.measurableSet
  refine ⟨μ.map (Y n), Measure.isProbabilityMeasure_map (hY n).aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply (hY n) (hms _)]
    rw [← prob_compl_eq_zero_iff ((hY n) (hms _))]
    refine measure_mono_null ?_ (ae_iff.1 (hA.and hx))
    intro ω hω h
    apply hω
    show rank (Y n ω) = rank x + n
    rw [h.1, h.2]
  · intro y hy
    rw [Measure.map_apply (hY n) (hms _)]
    apply measure_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [hA, hx] with ω hω h0
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨n, h⟩
    · rintro ⟨k, hk⟩
      have h1 := hω k
      rw [hk, h0, hy] at h1
      have : k = n := by omega
      subst this; exact hk

end OMA.P_arxiv_2203_06713

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_06713.main :=
  OMA.P_arxiv_2203_06713.solution_main
