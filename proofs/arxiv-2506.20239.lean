import OMAStatements.S_arxiv_2506_20239
import Mathlib

namespace OMA.P_arxiv_2506_20239

open MeasureTheory Set
open scoped ENNReal
open OMA.S_arxiv_2506_20239

lemma score_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : MemLp f ∞ μ) (C : Set α) (hC : μ C < ∞) (h : ℝ) (hh : 0 < h) :
    ‖∫ x in C, f x ∂μ‖ / (μ.real C + h) ≤ (eLpNormEssSup f μ).toReal := by
  have hE : eLpNormEssSup f μ ≠ ∞ := by
    have := hf.2
    rw [eLpNorm_exponent_top] at this
    exact this.ne
  have hae : ∀ᵐ x ∂μ, x ∈ C → ‖f x‖ ≤ (eLpNormEssSup f μ).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx _
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hE hx
  have h1 := norm_setIntegral_le_of_norm_le_const_ae' hC hae
  have hc : 0 ≤ μ.real C := measureReal_nonneg
  have hM : 0 ≤ (eLpNormEssSup f μ).toReal := ENNReal.toReal_nonneg
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma scores_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (hf : MemLp f ∞ μ) (h : ℝ) (hh : 0 < h) :
    BddAbove (scores μ tests f h) := by
  refine ⟨(eLpNormEssSup f μ).toReal, ?_⟩
  rintro r (rfl | ⟨C, -, hC, rfl⟩)
  · exact ENNReal.toReal_nonneg
  · exact score_le μ f hf C hC h hh

lemma sSup_scores_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (hf : MemLp f ∞ μ) (h : ℝ) (hh : 0 < h) :
    0 ≤ sSup (scores μ tests f h) :=
  le_csSup (scores_bdd μ tests f hf h hh) (mem_insert _ _)

lemma sSup_scores_anti {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (hf : MemLp f ∞ μ) (h₁ h₂ : ℝ)
    (h1 : 0 < h₁) (h12 : h₁ ≤ h₂) :
    sSup (scores μ tests f h₂) ≤ sSup (scores μ tests f h₁) := by
  apply csSup_le (insert_nonempty _ _)
  rintro r (rfl | ⟨C, hCt, hC, rfl⟩)
  · exact sSup_scores_nonneg μ tests f hf h₁ h1
  · refine le_trans ?_ (le_csSup (scores_bdd μ tests f hf h₁ h1)
      (mem_insert_of_mem _ ⟨C, hCt, hC, rfl⟩))
    have hc : 0 ≤ μ.real C := measureReal_nonneg
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (by linarith)

lemma sSup_scores_ratio {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (hf : MemLp f ∞ μ) (h₁ h₂ : ℝ)
    (h1 : 0 < h₁) (h12 : h₁ ≤ h₂) :
    h₁ / h₂ * sSup (scores μ tests f h₁) ≤ sSup (scores μ tests f h₂) := by
  have h2 : 0 < h₂ := lt_of_lt_of_le h1 h12
  have key : sSup (scores μ tests f h₁) ≤ h₂ / h₁ * sSup (scores μ tests f h₂) := by
    apply csSup_le (insert_nonempty _ _)
    rintro r (rfl | ⟨C, hCt, hC, rfl⟩)
    · exact mul_nonneg (div_nonneg h2.le h1.le) (sSup_scores_nonneg μ tests f hf h₂ h2)
    · have hmem := le_csSup (scores_bdd μ tests f hf h₂ h2)
        (mem_insert_of_mem _ ⟨C, hCt, hC, rfl⟩)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hmem (div_nonneg h2.le h1.le))
      have hc : 0 ≤ μ.real C := measureReal_nonneg
      set a := ‖∫ x in C, f x ∂μ‖
      have ha : 0 ≤ a := norm_nonneg _
      rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [mul_nonneg ha (mul_nonneg hc (sub_nonneg.mpr h12))]
  have : h₁ / h₂ * (h₂ / h₁ * sSup (scores μ tests f h₂)) = sSup (scores μ tests f h₂) := by
    field_simp
  calc h₁ / h₂ * sSup (scores μ tests f h₁)
      ≤ h₁ / h₂ * (h₂ / h₁ * sSup (scores μ tests f h₂)) :=
        mul_le_mul_of_nonneg_left key (div_nonneg h1.le h2.le)
    _ = _ := this

lemma memLp_diff {α : Type*} [MeasurableSpace α] (μ : Measure α) (p q : ModelFunction μ) :
    MemLp (p.val - q.val) ∞ μ := p.2.2.sub q.2.2

lemma ratios_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h : ℝ) (hh : 0 < h) :
    ∀ r ∈ ratios μ tests m h, 0 ≤ r := by
  rintro r (rfl | ⟨p, -, q, -, hL, rfl⟩)
  · exact zero_le_one
  · exact div_nonneg (sSup_scores_nonneg μ tests _ (memLp_diff μ p q) h hh) hL.le

lemma ratios_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h : ℝ) (hh : 0 < h) :
    BddBelow (ratios μ tests m h) := ⟨0, ratios_nonneg μ tests m h hh⟩

lemma kappa_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h : ℝ) (hh : 0 < h) :
    0 ≤ kappa μ tests m h :=
  le_csInf (insert_nonempty _ _) (ratios_nonneg μ tests m h hh)

lemma kappa_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h : ℝ) (hh : 0 < h) :
    kappa μ tests m h ≤ 1 :=
  csInf_le (ratios_bdd μ tests m h hh) (mem_insert _ _)

lemma kappa_anti {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h₁ h₂ : ℝ)
    (h1 : 0 < h₁) (h12 : h₁ ≤ h₂) :
    kappa μ tests m h₂ ≤ kappa μ tests m h₁ := by
  have h2 : 0 < h₂ := lt_of_lt_of_le h1 h12
  apply le_csInf (insert_nonempty _ _)
  rintro r (rfl | ⟨p, hp, q, hq, hL, rfl⟩)
  · exact kappa_le_one μ tests m h₂ h2
  · refine le_trans (csInf_le (ratios_bdd μ tests m h₂ h2)
      (mem_insert_of_mem _ ⟨p, hp, q, hq, hL, rfl⟩)) ?_
    exact div_le_div_of_nonneg_right
      (sSup_scores_anti μ tests _ (memLp_diff μ p q) h₁ h₂ h1 h12) hL.le

lemma kappa_ratio {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h₁ h₂ : ℝ)
    (h1 : 0 < h₁) (h12 : h₁ ≤ h₂) :
    h₁ / h₂ * kappa μ tests m h₁ ≤ kappa μ tests m h₂ := by
  have h2 : 0 < h₂ := lt_of_lt_of_le h1 h12
  have ht0 : 0 ≤ h₁ / h₂ := div_nonneg h1.le h2.le
  have ht1 : h₁ / h₂ ≤ 1 := (div_le_one h2).mpr h12
  apply le_csInf (insert_nonempty _ _)
  rintro r (rfl | ⟨p, hp, q, hq, hL, rfl⟩)
  · have := kappa_le_one μ tests m h₁ h1
    have := kappa_nonneg μ tests m h₁ h1
    nlinarith
  · have hk : kappa μ tests m h₁ ≤ sSup (scores μ tests (p.val - q.val) h₁) /
        lpNorm (p.val - q.val) ∞ μ :=
      csInf_le (ratios_bdd μ tests m h₁ h1) (mem_insert_of_mem _ ⟨p, hp, q, hq, hL, rfl⟩)
    have hs := sSup_scores_ratio μ tests _ (memLp_diff μ p q) h₁ h₂ h1 h12
    calc h₁ / h₂ * kappa μ tests m h₁
        ≤ h₁ / h₂ * (sSup (scores μ tests (p.val - q.val) h₁) /
            lpNorm (p.val - q.val) ∞ μ) := mul_le_mul_of_nonneg_left hk ht0
      _ = (h₁ / h₂ * sSup (scores μ tests (p.val - q.val) h₁)) /
            lpNorm (p.val - q.val) ∞ μ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hs hL.le

lemma kappa_bound_ordered {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h₁ h₂ : ℝ)
    (h1 : 0 < h₁) (h12 : h₁ ≤ h₂) :
    |kappa μ tests m h₁ - kappa μ tests m h₂| ≤
      |1 - h₁ / h₂| * kappa μ tests m h₁ := by
  have h2 : 0 < h₂ := lt_of_lt_of_le h1 h12
  have ht1 : h₁ / h₂ ≤ 1 := (div_le_one h2).mpr h12
  have ha := kappa_anti μ tests m h₁ h₂ h1 h12
  have hr := kappa_ratio μ tests m h₁ h₂ h1 h12
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  nlinarith

lemma kappa_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h₁ h₂ : ℝ)
    (h1 : 0 < h₁) (h2 : 0 < h₂) :
    |kappa μ tests m h₁ - kappa μ tests m h₂| ≤
      |1 - min h₁ h₂ / max h₁ h₂| * kappa μ tests m (min h₁ h₂) := by
  rcases le_total h₁ h₂ with h12 | h21
  · rw [min_eq_left h12, max_eq_right h12]
    exact kappa_bound_ordered μ tests m h₁ h₂ h1 h12
  · rw [min_eq_right h21, max_eq_left h21, abs_sub_comm]
    exact kappa_bound_ordered μ tests m h₂ h₁ h2 h21

theorem solution_main : type_of% @OMA.S_arxiv_2506_20239.main := by
  intro α _ μ _ tests m _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha b _ hab
    exact kappa_anti μ tests m a b ha hab
  · intro h₀ h0 hk h hh
    rcases le_total h h₀ with hle | hle
    · exact lt_of_lt_of_le hk (kappa_anti μ tests m h h₀ hh hle)
    · have := kappa_ratio μ tests m h₀ h h0 hle
      have : 0 < h₀ / h * kappa μ tests m h₀ := mul_pos (div_pos h0 hh) hk
      linarith
  · rw [Metric.continuousOn_iff]
    intro b hb ε hε
    have hb' : 0 < b := hb
    refine ⟨ε * b, mul_pos hε hb', ?_⟩
    intro a ha hab
    have ha' : 0 < a := ha
    rw [Real.dist_eq] at hab ⊢
    have hbd := kappa_bound μ tests m a b ha' hb'
    have hk1 := kappa_le_one μ tests m (min a b) (lt_min ha' hb')
    have hk0 := kappa_nonneg μ tests m (min a b) (lt_min ha' hb')
    have hmax : b ≤ max a b := le_max_right a b
    have hmpos : 0 < max a b := lt_of_lt_of_le hb' hmax
    have hq : |1 - min a b / max a b| = |a - b| / max a b := by
      rw [show (1 : ℝ) - min a b / max a b = (max a b - min a b) / max a b by
        field_simp]
      rw [abs_div, abs_of_pos hmpos, max_sub_min_eq_abs, abs_abs, abs_sub_comm]
    have hq2 : |a - b| / max a b < ε := by
      rw [div_lt_iff₀ hmpos]
      nlinarith
    calc |kappa μ tests m a - kappa μ tests m b|
        ≤ |1 - min a b / max a b| * kappa μ tests m (min a b) := hbd
      _ ≤ |1 - min a b / max a b| * 1 :=
          mul_le_mul_of_nonneg_left hk1 (abs_nonneg _)
      _ < ε := by rw [mul_one, hq]; exact hq2
  · intro h₁ h1 h₂ h2
    exact kappa_bound μ tests m h₁ h₂ h1 h2

end OMA.P_arxiv_2506_20239

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20239.main :=
  OMA.P_arxiv_2506_20239.solution_main
