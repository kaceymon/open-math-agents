import OMAStatements.S_arxiv_2402_10657
import Mathlib

namespace OMA.P_arxiv_2402_10657

open MeasureTheory Set OMA.S_arxiv_2402_10657

lemma ii_of (f : ℝ → ℝ) (hInt : IntegrableOn (fun t => t ^ 2 * f t) (Ioi (0 : ℝ)))
    (r : ℝ) (hr : 0 < r) : IntervalIntegrable (fun t => t ^ 2 * f t) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
  exact hInt.mono_set Ioc_subset_Ioi_self

lemma enc_nonneg (f : ℝ → ℝ) (hf : ∀ r : ℝ, 0 ≤ r → 0 ≤ f r) (r : ℝ) (hr : 0 < r) :
    0 ≤ enclosedMass f r := by
  unfold enclosedMass
  have : 0 ≤ ∫ t in (0:ℝ)..r, t ^ 2 * f t :=
    intervalIntegral.integral_nonneg hr.le (fun u hu => mul_nonneg (sq_nonneg u) (hf u hu.1))
  positivity

lemma enc_le_total (f : ℝ → ℝ) (hf : ∀ r : ℝ, 0 ≤ r → 0 ≤ f r)
    (hInt : IntegrableOn (fun t => t ^ 2 * f t) (Ioi (0 : ℝ))) (r : ℝ) (hr : 0 < r) :
    enclosedMass f r ≤ totalMass f := by
  unfold enclosedMass totalMass
  have h : (∫ t in (0:ℝ)..r, t ^ 2 * f t) ≤ ∫ t in Ioi (0:ℝ), t ^ 2 * f t := by
    rw [intervalIntegral.integral_of_le hr.le]
    apply setIntegral_mono_set hInt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (sq_nonneg t) (hf t (le_of_lt ht))
    · exact Filter.Eventually.of_forall (fun t ht => Ioc_subset_Ioi_self ht)
  have hp : 0 < 4 * Real.pi := by positivity
  exact mul_le_mul_of_nonneg_left h hp.le

lemma enc_le_cap (f : ℝ → ℝ) (hInt : IntegrableOn (fun t => t ^ 2 * f t) (Ioi (0 : ℝ)))
    (s : ℝ) (hs : ∀ t : ℝ, 0 ≤ t → f t ≤ s) (r : ℝ) (hr : 0 < r) :
    enclosedMass f r ≤ 4 * Real.pi * s * r ^ 3 / 3 := by
  unfold enclosedMass
  have h : (∫ t in (0:ℝ)..r, t ^ 2 * f t) ≤ ∫ t in (0:ℝ)..r, s * t ^ 2 := by
    apply intervalIntegral.integral_mono_on hr.le (ii_of f hInt r hr)
    · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    · intro x hx
      have := hs x hx.1
      nlinarith [sq_nonneg x]
  have h2 : (∫ t in (0:ℝ)..r, s * t ^ 2) = s * (r ^ 3 / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [h2] at h
  have hp : 0 < 4 * Real.pi := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

lemma cube_le (a x : ℝ) (ha : 0 ≤ a) (h : a ^ 3 ≤ x) : a ≤ x ^ ((1:ℝ) / 3) := by
  have hx : 0 ≤ x := le_trans (pow_nonneg ha 3) h
  have e : a = (a ^ 3) ^ ((1:ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  rw [e]
  exact Real.rpow_le_rpow (pow_nonneg ha 3) h (by norm_num)

theorem solution_main : type_of% @OMA.S_arxiv_2402_10657.main := by
  intro f hf hInt hMass M sM
  have hMpos : 0 < M := hMass
  have hsM : sM = 3 / (32 * Real.pi * M ^ 2) := rfl
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsMpos : 0 < sM := by rw [hsM]; positivity
  have ratio : ∀ s : ℝ, s / sM = 32 * Real.pi * M ^ 2 * s / 3 := by
    intro s; rw [hsM]; field_simp
  have key : ∀ s : ℝ, (∀ t : ℝ, 0 ≤ t → f t ≤ s) → ∀ r : ℝ, 0 < r →
      2 * enclosedMass f r / r ≤ (s / sM) ^ ((1 : ℝ) / 3) := by
    intro s hs r hr
    apply cube_le _ _ (by have := enc_nonneg f hf r hr; positivity)
    have h1 := enc_le_total f hf hInt r hr
    have h2 := enc_le_cap f hInt s hs r hr
    have h0 := enc_nonneg f hf r hr
    rw [ratio]
    set m := enclosedMass f r
    have hM' : totalMass f = M := rfl
    rw [hM'] at h1
    have ea : 2 * m / r ≤ 2 * M / r := by gcongr
    have eb : 2 * m / r ≤ 8 * Real.pi * s * r ^ 2 / 3 := by
      rw [div_le_iff₀ hr]; nlinarith
    have hA : 0 ≤ 2 * m / r := by positivity
    have e1 : (2 * m / r) ^ 2 ≤ (2 * M / r) ^ 2 := pow_le_pow_left₀ hA ea 2
    calc (2 * m / r) ^ 3 = (2 * m / r) * (2 * m / r) ^ 2 := by ring
      _ ≤ (8 * Real.pi * s * r ^ 2 / 3) * (2 * M / r) ^ 2 :=
          mul_le_mul eb e1 (sq_nonneg _) (le_trans hA eb)
      _ = 32 * Real.pi * M ^ 2 * s / 3 := by field_simp; ring
  refine ⟨fun s hs _ r hr => key s hs r hr, fun s hs hlt r hr => ⟨key s hs r hr, ?_⟩, ?_⟩
  · have s0 : 0 ≤ s := le_trans (hf 0 le_rfl) (hs 0 le_rfl)
    apply Real.rpow_lt_one (div_nonneg s0 hsMpos.le) _ (by norm_num)
    rw [div_lt_one hsMpos]; exact hlt
  · intro hs r hr heq
    have h1 := enc_le_total f hf hInt r hr
    have h2 := enc_le_cap f hInt sM hs r hr
    have hM' : totalMass f = M := rfl
    rw [hM'] at h1
    have hm : enclosedMass f r = r / 2 := by
      field_simp at heq; linarith
    rw [hm] at h1 h2
    rw [hsM] at h2
    have h3 : 4 * Real.pi * (3 / (32 * Real.pi * M ^ 2)) * r ^ 3 / 3 = r ^ 3 / (8 * M ^ 2) := by
      field_simp; ring
    rw [h3, le_div_iff₀ (by positivity)] at h2
    have h4 : 4 * M ^ 2 ≤ r ^ 2 := by nlinarith
    nlinarith

end OMA.P_arxiv_2402_10657

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10657.main :=
  OMA.P_arxiv_2402_10657.solution_main
