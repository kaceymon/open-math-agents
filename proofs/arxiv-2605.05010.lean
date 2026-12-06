import OMAStatements.S_arxiv_2605_05010
import Mathlib

namespace OMA.P_arxiv_2605_05010

open OMA.S_arxiv_2605_05010

theorem part1 : firstIntegral (fun x y ↦ (x ^ 2 + y ^ 2) / (1 + 2 * x * y))
      (fun x y ↦ -y + x ^ 3 - x * y ^ 2) (fun x y ↦ x + x ^ 2 * y - y ^ 3)
      (fun x y ↦ 1 + 2 * x * y ≠ 0) := by
  intro x y t hd hx hy
  have h := ((hx.pow 2).add (hy.pow 2)).div
    ((hasDerivAt_const t (1:ℝ)).add ((hx.const_mul 2).mul hy)) hd
  refine h.congr_deriv ?_
  norm_num only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
  rw [div_eq_zero_iff]
  left
  ring

theorem part2 : firstIntegral (fun x y ↦ (x ^ 2 + y ^ 2) ^ 2 / (1 + 4 * x * y))
      (fun x y ↦ -y + x ^ 3 - 3 * x * y ^ 2) (fun x y ↦ x + 3 * x ^ 2 * y - y ^ 3)
      (fun x y ↦ 1 + 4 * x * y ≠ 0) := by
  intro x y t hd hx hy
  have h := (((hx.pow 2).add (hy.pow 2)).pow 2).div
    ((hasDerivAt_const t (1:ℝ)).add ((hx.const_mul 4).mul hy)) hd
  refine h.congr_deriv ?_
  norm_num only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
  rw [div_eq_zero_iff]
  left
  ring

theorem part3 : firstIntegral (fun x y ↦ (x ^ 2 + y ^ 2 - 4 * x ^ 4 + 4 * x ^ 6) / (-1 + 3 * x ^ 2) ^ 3)
      (fun x y ↦ -y + 3 * x ^ 2 * y) (fun x y ↦ x - 2 * x ^ 3 + 9 * x * y ^ 2)
      (fun x _ ↦ -1 + 3 * x ^ 2 ≠ 0) := by
  intro x y t hd hx hy
  have h := ((((hx.pow 2).add (hy.pow 2)).sub ((hx.pow 4).const_mul 4)).add
    ((hx.pow 6).const_mul 4)).div
    (((hasDerivAt_const t (-1:ℝ)).add ((hx.pow 2).const_mul 3)).pow 3) (pow_ne_zero 3 hd)
  refine h.congr_deriv ?_
  norm_num only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
  rw [div_eq_zero_iff]
  left
  ring

theorem part4 : firstIntegral (fun x y ↦ (x ^ 2 + y ^ 2 + 4 * x ^ 4 + 4 * x ^ 6) / (1 + 3 * x ^ 2) ^ 3)
      (fun x y ↦ -y - 3 * x ^ 2 * y) (fun x y ↦ x + 2 * x ^ 3 - 9 * x * y ^ 2)
      (fun _ _ ↦ True) := by
  intro x y t _ hx hy
  have hd : (1 + 3 * x t ^ 2 : ℝ) ≠ 0 := by positivity
  have h := ((((hx.pow 2).add (hy.pow 2)).add ((hx.pow 4).const_mul 4)).add
    ((hx.pow 6).const_mul 4)).div
    (((hasDerivAt_const t (1:ℝ)).add ((hx.pow 2).const_mul 3)).pow 3) (pow_ne_zero 3 hd)
  refine h.congr_deriv ?_
  norm_num only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
  rw [div_eq_zero_iff]
  left
  ring

theorem part5 : ∀ (A B C D ω : ℝ), 0 < D → 0 < ω →
      firstIntegral (fun x y ↦ 4 * (D * x + A * y) ^ 2 + 8 * D * (C * x - B * y) + y ^ 2 * ω ^ 2)
        (fun x y ↦ -A * x - (4 * A ^ 2 + ω ^ 2) / (4 * D) * y + B)
        (fun x y ↦ D * x + A * y + C) (fun _ _ ↦ True) := by
  intro A B C D ω hD _ x y t _ hx hy
  have hD0 : D ≠ 0 := hD.ne'
  have h := ((((hx.const_mul D).add (hy.const_mul A)).pow 2).const_mul 4).add
    (((hx.const_mul C).sub (hy.const_mul B)).const_mul (8 * D)) |>.add
    ((hy.pow 2).mul_const (ω ^ 2))
  refine h.congr_deriv ?_
  norm_num only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
  field_simp
  ring

theorem solution_main : type_of% @OMA.S_arxiv_2605_05010.main :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA.P_arxiv_2605_05010

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010.main :=
  OMA.P_arxiv_2605_05010.solution_main
