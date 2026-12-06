import OMAStatements.S_arxiv_2210_14023
import Mathlib

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace OMA.P_arxiv_2210_14023

open OMA.S_arxiv_2210_14023

theorem solution_main : type_of% @OMA.S_arxiv_2210_14023.main := by
  intro ι _ _ A B hA hB
  have hA0 : (0 : Matrix ι ι ℂ) ≤ A := hA.posSemidef.nonneg
  have hB0 : (0 : Matrix ι ι ℂ) ≤ B := hB.posSemidef.nonneg
  set P := CFC.sqrt A with hPdef
  set Q := CFC.sqrt B with hQdef
  have hPP : P * P = A := CFC.sqrt_mul_sqrt_self A hA0
  have hQQ : Q * Q = B := CFC.sqrt_mul_sqrt_self B hB0
  have hPs : Matrix.conjTranspose P = P := by
    rw [← Matrix.star_eq_conjTranspose]; exact (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
  have hQs : Matrix.conjTranspose Q = Q := by
    rw [← Matrix.star_eq_conjTranspose]; exact (CFC.sqrt_nonneg B).isSelfAdjoint.star_eq
  have hPu : IsUnit P := (CFC.isUnit_sqrt_iff_isStrictlyPositive).2 hA.isStrictlyPositive
  have hQu : IsUnit Q := (CFC.isUnit_sqrt_iff_isStrictlyPositive).2 hB.isStrictlyPositive
  have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hPu
  have hQd : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQu
  have hPi : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPd
  have hiP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPd
  have hQi : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQd
  have hiQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQd
  have hPis : Matrix.conjTranspose P⁻¹ = P⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hPs]
  have hQis : Matrix.conjTranspose Q⁻¹ = Q⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hQs]
  have hM0 : (0 : Matrix ι ι ℂ) ≤ P⁻¹ * B * P⁻¹ := by
    have := star_left_conjugate_nonneg hB0 (P⁻¹)
    rw [Matrix.star_eq_conjTranspose, hPis] at this
    exact this
  set C := CFC.sqrt (P⁻¹ * B * P⁻¹) with hCdef
  have hCC : C * C = P⁻¹ * B * P⁻¹ := CFC.sqrt_mul_sqrt_self _ hM0
  have hCs : Matrix.conjTranspose C = C := by
    rw [← Matrix.star_eq_conjTranspose]; exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  refine ⟨C * P * Q⁻¹, ?_, ?_⟩
  · have h1 : star (C * P * Q⁻¹) * (C * P * Q⁻¹) = 1 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hCs, hPs, hQis]
      calc Q⁻¹ * (P * C) * (C * P * Q⁻¹) = Q⁻¹ * (P * (C * C) * P) * Q⁻¹ := by
            simp only [mul_assoc]
        _ = Q⁻¹ * ((P * P⁻¹) * (Q * Q) * (P⁻¹ * P)) * Q⁻¹ := by
            rw [hCC, hQQ]; simp only [mul_assoc]
        _ = 1 := by
            rw [hPi, hiP, one_mul, mul_one]
            calc Q⁻¹ * (Q * Q) * Q⁻¹ = (Q⁻¹ * Q) * (Q * Q⁻¹) := by simp only [mul_assoc]
              _ = 1 := by rw [hiQ, hQi, one_mul]
    rw [Unitary.mem_iff]
    exact ⟨h1, mul_eq_one_comm.1 h1⟩
  · show P * C * P = P * (C * P * Q⁻¹) * Q
    calc P * C * P = P * C * P * (Q⁻¹ * Q) := by rw [hiQ, mul_one]
      _ = P * (C * P * Q⁻¹) * Q := by simp only [mul_assoc]

end OMA.P_arxiv_2210_14023

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14023.main :=
  OMA.P_arxiv_2210_14023.solution_main
