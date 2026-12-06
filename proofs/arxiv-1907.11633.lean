import OMAStatements.S_arxiv_1907_11633
import Mathlib

namespace OMA.P_arxiv_1907_11633

open MeasureTheory Set

lemma ftc_part (a : ℝ) :
    ∫ y in (0 : ℝ)..a, 2 * y / (1 + y ^ 2) ^ 2 = 1 - 1 / (1 + a ^ 2) := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun y : ℝ => -(1 + y ^ 2)⁻¹) (2 * y / (1 + y ^ 2) ^ 2) y := by
    intro y _
    have hne : (1 + y ^ 2) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_pow 2 y).const_add 1)
    have h2 : HasDerivAt (fun y : ℝ => -(1 + y ^ 2)⁻¹)
        (-(-(2 * y) / (1 + y ^ 2) ^ 2)) y := (h1.inv hne).neg
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun y : ℝ => 2 * y / (1 + y ^ 2) ^ 2) volume 0 a := by
    apply Continuous.intervalIntegrable
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro y; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp
  ring

theorem solution_main : type_of% @OMA.S_arxiv_1907_11633.main := by
  intro ε x hε hx
  congr 1
  set a := |x| / ε with ha
  have ha0 : 0 < a := div_pos (abs_pos.mpr hx) hε
  have hset : {y : ℝ | |x| > ε * y} = Iio a := by
    ext y
    simp only [mem_ofPred_eq, mem_Iio, ha]
    rw [lt_div_iff₀ hε]
    constructor <;> intro h <;> linarith
  rw [hset, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hI : Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a := by
    ext y; simp [and_comm]
  rw [hI, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha0.le,
    intervalIntegral.integral_const_mul, ftc_part]
  have hsq : a ^ 2 = x ^ 2 / ε ^ 2 := by
    rw [ha, div_pow, sq_abs]
  rw [hsq]
  have hε2 : ε ^ 2 ≠ 0 := by positivity
  have hs : ε ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring
end OMA.P_arxiv_1907_11633

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633.main :=
  OMA.P_arxiv_1907_11633.solution_main
