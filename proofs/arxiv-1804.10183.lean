import OMAStatements.S_arxiv_1804_10183
import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace OMA.P_arxiv_1804_10183

open MeasureTheory ProbabilityTheory Set

lemma law_eq {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : ℕ → Ω → ℤ) (hm : ∀ i, Measurable (x i)) (hind : iIndepFun x μ)
    (hid : ∀ i, IdentDistrib (x i) (x 0) μ μ) {m : ℕ} (f : Fin m → ℕ)
    (hf : Function.Injective f) :
    μ.map (fun ω (i : Fin m) => x (f i) ω) = Measure.pi (fun _ : Fin m => μ.map (x 0)) := by
  have h := hind.precomp hf
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm (f i)).aemeasurable)] at h
  rw [h]
  congr 1
  funext i
  exact (hid (f i)).map_eq

lemma prob_eq {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : ℕ → Ω → ℤ) (hm : ∀ i, Measurable (x i)) (hind : iIndepFun x μ)
    (hid : ∀ i, IdentDistrib (x i) (x 0) μ μ) {m : ℕ} (f g : Fin m → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g) (S : Set (Fin m → ℤ)) :
    μ ((fun ω (i : Fin m) => x (f i) ω) ⁻¹' S) = μ ((fun ω (i : Fin m) => x (g i) ω) ⁻¹' S) := by
  have hS : MeasurableSet S := S.to_countable.measurableSet
  rw [← Measure.map_apply (measurable_pi_lambda _ (fun i => hm (f i))) hS,
    ← Measure.map_apply (measurable_pi_lambda _ (fun i => hm (g i))) hS,
    law_eq μ x hm hind hid f hf, law_eq μ x hm hind hid g hg]

lemma indep_blocks {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : ℕ → Ω → ℤ) (hm : ∀ i, Measurable (x i)) (hind : iIndepFun x μ)
    (j n : ℕ) (hjn : j ≤ n) :
    IndepFun (fun ω (i : Fin j) => x i.rev.val ω)
      (fun ω (i : Fin (n - j)) => x (j + i.val) ω) μ := by
  have h := hind.indepFun_finset (Finset.range j) (Finset.Ico j n)
    (by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_range, Finset.mem_Ico] at ha hb
      omega) hm
  have h2 := h.comp
    (φ := fun (a : (Finset.range j) → ℤ) (i : Fin j) =>
      a ⟨i.rev.val, by simp only [Finset.mem_range]; exact i.rev.isLt⟩)
    (ψ := fun (b : (Finset.Ico j n) → ℤ) (i : Fin (n - j)) =>
      b ⟨j + i.val, by simp only [Finset.mem_Ico]; omega⟩)
    (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
    (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
  exact h2

theorem solution_main : type_of% @OMA.S_arxiv_1804_10183.main := by
  intro Ω _ μ _ x hm hind hid j n hjn record survives firstLadderAfter lastLadder
  have hrec : μ record = μ survives :=
    prob_eq μ x hm hind hid (fun i : Fin j => i.rev.val) (fun i : Fin j => i.val)
      (fun a b h => Fin.rev_injective (Fin.ext h)) (fun a b h => Fin.ext h)
      {a | ∀ k : Fin j, 0 ≤ OMA.S_arxiv_1804_10183.prefixSum a k}
  have hB : μ {ω : Ω | ∀ k : Fin (n - j),
      OMA.S_arxiv_1804_10183.prefixSum (fun i : Fin (n - j) => x (j + i.val) ω) k < 0}
      = μ firstLadderAfter :=
    prob_eq μ x hm hind hid (fun i : Fin (n - j) => j + i.val) (fun i : Fin (n - j) => i.val)
      (fun a b h => Fin.ext (by simpa using h)) (fun a b h => Fin.ext h)
      {b | ∀ k : Fin (n - j), OMA.S_arxiv_1804_10183.prefixSum b k < 0}
  refine ⟨?_, by rw [hrec]⟩
  have hI := (indep_blocks μ x hm hind j n hjn).measure_inter_preimage_eq_mul
    {a | ∀ k : Fin j, 0 ≤ OMA.S_arxiv_1804_10183.prefixSum a k}
    {b | ∀ k : Fin (n - j), OMA.S_arxiv_1804_10183.prefixSum b k < 0}
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
  rw [← hB]
  exact hI

end OMA.P_arxiv_1804_10183

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_10183.main :=
  OMA.P_arxiv_1804_10183.solution_main
