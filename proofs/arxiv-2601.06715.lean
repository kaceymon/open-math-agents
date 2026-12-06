import OMAStatements.S_arxiv_2601_06715
import Mathlib

open MeasureTheory

namespace OMA.P_arxiv_2601_06715

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2601_06715

lemma normalizer_pos (d : ℕ) {t : ℝ} (ht : 0 < t) : 0 < gaussianNormalizer d t := by
  unfold gaussianNormalizer
  exact Real.rpow_pos_of_pos (by positivity) _

lemma kernel_nonneg (d : ℕ) {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianKernel d t z := by
  unfold gaussianKernel
  exact div_nonneg (Real.exp_pos _).le (normalizer_pos d ht).le

lemma kernel_le (d : ℕ) {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel d t z ≤ 1 / gaussianNormalizer d t := by
  unfold gaussianKernel
  apply div_le_div_of_nonneg_right _ (normalizer_pos d ht).le
  rw [Real.exp_le_one_iff]
  apply div_nonpos_of_nonpos_of_nonneg
  · have := sq_nonneg ‖z‖
    linarith
  · linarith

lemma kernel_cont (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) => gaussianKernel d t (y - x)) := by
  unfold gaussianKernel
  fun_prop

lemma kernel_memLp (d : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    MemLp (fun y : EuclideanSpace ℝ (Fin d) => gaussianKernel d t (y - x)) 2 μ := by
  refine MemLp.of_bound (kernel_cont d t x).aestronglyMeasurable (1 / gaussianNormalizer d t) ?_
  refine Filter.Eventually.of_forall (fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg d ht _)]
  exact kernel_le d ht _

lemma var_kernel_le (d : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    Var[(fun y : EuclideanSpace ℝ (Fin d) => gaussianKernel d t (y - x)); μ] ≤
      (∫ y, gaussianKernel d t (y - x) ∂μ) / gaussianNormalizer d t := by
  have hm := kernel_memLp d ht x μ
  refine (variance_le_expectation_sq hm.aestronglyMeasurable).trans ?_
  have hZ := normalizer_pos d ht
  rw [div_eq_mul_inv, ← integral_mul_const]
  apply integral_mono hm.integrable_sq (hm.integrable one_le_two |>.mul_const _)
  intro y
  have h0 := kernel_nonneg d ht (y - x)
  have h1 := kernel_le d ht (y - x)
  show gaussianKernel d t (y - x) ^ 2 ≤ gaussianKernel d t (y - x) * (gaussianNormalizer d t)⁻¹
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ h0
  rw [← one_div]
  exact h1

theorem solution_main : type_of% @OMA.S_arxiv_2601_06715.main := by
  intro d n hn t ht μ _ x p est
  set K : EuclideanSpace ℝ (Fin d) → ℝ := fun y => gaussianKernel d t (y - x) with hK
  have hm := kernel_memLp d ht x μ
  have hZ := normalizer_pos d ht
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcont : Continuous est := by
    show Continuous (fun sample : Fin n → EuclideanSpace ℝ (Fin d) =>
        (n : ℝ)⁻¹ * ∑ i, gaussianKernel d t (sample i - x))
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (kernel_cont d t x).comp (continuous_apply i))
  have hmean : (∫ s, est s ∂(Measure.pi fun _ : Fin n => μ)) = p := by
    show (∫ s, (n : ℝ)⁻¹ * ∑ i, K (s i) ∂(Measure.pi fun _ : Fin n => μ)) = p
    have hi : ∀ i : Fin n, (∫ s, K (s i) ∂(Measure.pi fun _ : Fin n => μ)) = p :=
      fun i => integral_comp_eval (μ := fun _ : Fin n => μ) hm.aestronglyMeasurable
    rw [integral_const_mul, integral_finsetSum]
    · simp only [hi]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · intro i _
      exact integrable_comp_eval (μ := fun _ : Fin n => μ) (hm.integrable one_le_two)
  have hvar : Var[est; Measure.pi fun _ : Fin n => μ] =
      ∫ s, (est s - p) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) := by
    rw [variance_eq_integral hcont.measurable.aemeasurable, hmean]
  rw [← hvar]
  have hest : est = fun s => (n : ℝ)⁻¹ * (∑ i, fun s : Fin n → EuclideanSpace ℝ (Fin d) => K (s i)) s := by
    funext s
    simp [est, K, Finset.sum_apply]
  rw [hest, variance_const_mul, variance_sum_pi (X := fun _ => K) (fun _ => hm)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv := var_kernel_le d ht x μ
  calc ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * Var[K; μ]) = (n : ℝ)⁻¹ * Var[K; μ] := by
        field_simp
    _ ≤ (n : ℝ)⁻¹ * (p / gaussianNormalizer d t) :=
        mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hnpos.le)
    _ = p / ((n : ℝ) * gaussianNormalizer d t) := by
        field_simp

end OMA.P_arxiv_2601_06715

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_06715.main :=
  OMA.P_arxiv_2601_06715.solution_main
