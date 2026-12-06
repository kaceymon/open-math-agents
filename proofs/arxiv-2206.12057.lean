import OMAStatements.S_arxiv_2206_12057
import Mathlib

namespace OMA.P_arxiv_2206_12057
open OMA.S_arxiv_2206_12057

theorem e_0_0 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 0 0 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 0 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte]
  linear_combination (-s*t^3*t⁻¹/2 - s*t^2/2 - s*t*t⁻¹/2 - s/2 + t^3*t⁻¹/2 + t^2/2 + t*t⁻¹/2 + 1/2) * hu + (0) * hs

theorem e_0_1 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 0 1 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 0 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_0_2 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 0 2 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 0 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_0_3 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 0 3 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 0 3 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_0_4 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 0 4 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 0 4 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_0_5 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 0 5 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 0 5 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_0_6 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 0 6 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 0 6 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_0_7 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 0 7 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 0 7 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_0_8 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 0 8 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 0 8 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_1_0 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 1 0 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 1 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_1_1 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 1 1 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 1 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte]
  linear_combination (-s*t^3*t⁻¹/2 - s*t^2/2 + t^3*t⁻¹/2 + t^2/2) * hu + (0) * hs

theorem e_1_2 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 1 2 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 1 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_1_3 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 1 3 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 1 3 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination (-s*t^2*t⁻¹/2 - s*t/2 + t^2*t⁻¹/2 + t/2) * hu + (0) * hs

theorem e_1_4 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 1 4 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 1 4 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_1_5 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 1 5 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 1 5 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_1_6 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 1 6 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 1 6 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_1_7 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 1 7 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 1 7 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_1_8 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 1 8 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 1 8 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_2_0 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 2 0 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 2 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_2_1 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 2 1 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 2 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_2_2 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 2 2 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 2 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte]
  linear_combination (-s^3*t^5*t⁻¹^5/8 - s^3*t^4*t⁻¹^4/8 + s^3*t^3*t⁻¹^5/4 - s^3*t^3*t⁻¹^3/8 + s^3*t^2*t⁻¹^4/4 - s^3*t^2*t⁻¹^2/8 - s^3*t*t⁻¹^5/8 + s^3*t*t⁻¹^3/4 - s^3*t*t⁻¹/8 - s^3*t⁻¹^4/8 + s^3*t⁻¹^2/4 - s^3/8 + 3*s^2*t^7*t⁻¹^5/4 + 3*s^2*t^6*t⁻¹^4/4 - 11*s^2*t^5*t⁻¹^5/8 + s^2*t^5*t⁻¹^3/2 - 11*s^2*t^4*t⁻¹^4/8 + s^2*t^4*t⁻¹^2/2 + s^2*t^3*t⁻¹^5/2 - 5*s^2*t^3*t⁻¹^3/8 + s^2*t^2*t⁻¹^4/2 - s^2*t^2*t⁻¹^2/8 + s^2*t*t⁻¹^5/8 - s^2*t*t⁻¹/8 + s^2*t⁻¹^4/8 - s^2*t⁻¹^2/4 - 3*s^2/8 - 3*s*t^9*t⁻¹^5/2 - 3*s*t^8*t⁻¹^4/2 + 5*s*t^7*t⁻¹^5/2 - s*t^7*t⁻¹^3/2 + 5*s*t^6*t⁻¹^4/2 - s*t^6*t⁻¹^2/2 - 3*s*t^5*t⁻¹^5/8 + s*t^5*t⁻¹/2 - 3*s*t^4*t⁻¹^4/8 - s*t^4*t⁻¹^2 + s*t^4/2 - 3*s*t^3*t⁻¹^5/4 + 5*s*t^3*t⁻¹^3/8 - s*t^3*t⁻¹ - 3*s*t^2*t⁻¹^4/4 + 5*s*t^2*t⁻¹^2/8 - s*t^2/2 + s*t*t⁻¹^5/8 + 3*s*t*t⁻¹^3/4 - 7*s*t*t⁻¹/8 + s*t⁻¹^4/8 + 5*s*t⁻¹^2/4 - 7*s/8 + t^11*t⁻¹^5 + t^10*t⁻¹^4 - 3*t^9*t⁻¹^5/2 - 3*t^8*t⁻¹^4/2 - t^7*t⁻¹^5/4 + t^7*t⁻¹^3/2 - t^6*t⁻¹^4/4 + t^6*t⁻¹^2/2 + 7*t^5*t⁻¹^5/8 - t^5*t⁻¹^3/2 + t^5*t⁻¹/2 + 7*t^4*t⁻¹^4/8 + t^4*t⁻¹^2/2 + t^4/2 - 15*t^3*t⁻¹^3/8 + 2*t^3*t⁻¹ - 19*t^2*t⁻¹^2/8 + 3*t^2/2 - t*t⁻¹^5/8 + t*t⁻¹^3 - 15*t*t⁻¹/8 - t⁻¹^4/8 + 3*t⁻¹^2/4 - 13/8) * hu + (-s*t⁻¹^4/8 + s*t⁻¹^2/4 - s/8 + t^2/4 + t⁻¹^4/8 - 3/8) * hs

theorem e_2_3 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 2 3 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 2 3 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_2_4 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 2 4 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 2 4 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination (s^2*t^4*t⁻¹^3/4 - s^2*t^3*t⁻¹^4/4 + s^2*t^3*t⁻¹^2/4 - s^2*t^2*t⁻¹^3/2 + s^2*t*t⁻¹^4/4 - s^2*t*t⁻¹^2/4 + s^2*t⁻¹^3/4 - s^2*t⁻¹/4 - s*t^6*t⁻¹^3 + s*t^5*t⁻¹^4 - s*t^5*t⁻¹^2 + 2*s*t^4*t⁻¹^3 - s*t^3*t⁻¹^4 + s*t^3*t⁻¹^2 - s*t^2*t⁻¹^3 - s*t/2 + s*t⁻¹/2 + t^8*t⁻¹^3 - t^7*t⁻¹^4 + t^7*t⁻¹^2 - 2*t^6*t⁻¹^3 + t^5*t⁻¹^4 - t^5*t⁻¹^2 + 3*t^4*t⁻¹^3/4 + t^3*t⁻¹^4/4 - t^3*t⁻¹^2/4 + t^2*t⁻¹^3/2 - t*t⁻¹^4/4 + t*t⁻¹^2/4 + t/2 - t⁻¹^3/4 - 5*t⁻¹/4) * hu + (t/4 + t⁻¹^3/4 - t⁻¹/2) * hs

theorem e_2_5 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 2 5 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 2 5 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_2_6 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 2 6 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 2 6 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination (s^2*t^3*t⁻¹^3/4 + s^2*t^2*t⁻¹^2/4 - s^2*t*t⁻¹^3/4 + s^2*t*t⁻¹/4 - s^2*t⁻¹^2/4 + s^2/4 - s*t^5*t⁻¹^3 - s*t^4*t⁻¹^2 + s*t^3*t⁻¹^3 - s*t^3*t⁻¹/2 + s*t^2*t⁻¹^2 - s*t^2/2 - s/2 + t^7*t⁻¹^3 + t^6*t⁻¹^2 - t^5*t⁻¹^3 - t^4*t⁻¹^2 - t^3*t⁻¹^3/4 + t^3*t⁻¹/2 - t^2*t⁻¹^2/4 + t^2/2 + t*t⁻¹^3/4 - t*t⁻¹/4 + t⁻¹^2/4 + 1/4) * hu + (1/4 - t⁻¹^2/4) * hs

theorem e_2_7 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 2 7 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 2 7 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_2_8 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 2 8 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 2 8 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_3_0 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 3 0 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 3 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_3_1 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 3 1 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 3 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination (-s*t^2*t⁻¹/2 - s*t/2 + t^2*t⁻¹/2 + t/2) * hu + (0) * hs

theorem e_3_2 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 3 2 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 3 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_3_3 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 3 3 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 3 3 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte]
  linear_combination (-s*t*t⁻¹/2 - s/2 + t*t⁻¹/2 + 1/2) * hu + (0) * hs

theorem e_3_4 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 3 4 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 3 4 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_3_5 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 3 5 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 3 5 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_3_6 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 3 6 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 3 6 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_3_7 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 3 7 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 3 7 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_3_8 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 3 8 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 3 8 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_4_0 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 4 0 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 4 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_4_1 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 4 1 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 4 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_4_2 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 4 2 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 4 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination (s^3*t^4*t⁻¹^3/8 + s^3*t^3*t⁻¹^2/8 - s^3*t^2*t⁻¹^3/8 - s^3*t*t⁻¹^2/8 - s^3*t⁻¹/8 - s^2*t^6*t⁻¹^3/2 - s^2*t^5*t⁻¹^2/2 + 5*s^2*t^4*t⁻¹^3/8 + s^2*t^3*t⁻¹^4/4 + 5*s^2*t^3*t⁻¹^2/8 + s^2*t^2*t⁻¹^3/8 - s^2*t*t⁻¹^4/4 - s^2*t*t⁻¹^2/8 - s^2*t/4 - s^2*t⁻¹^3/4 - s^2*t⁻¹/8 + s*t^8*t⁻¹^3/2 + s*t^7*t⁻¹^2/2 - s*t^6*t⁻¹^3 - s*t^5*t⁻¹^4 - s*t^5*t⁻¹^2 - 5*s*t^4*t⁻¹^3/8 + s*t^3*t⁻¹^4 + 3*s*t^3*t⁻¹^2/8 + 9*s*t^2*t⁻¹^3/8 + s*t*t⁻¹^2/8 - 7*s*t⁻¹/8 + t^8*t⁻¹^3/2 + t^7*t⁻¹^4 + t^7*t⁻¹^2/2 + t^6*t⁻¹^3/2 - t^5*t⁻¹^4 - t^5*t⁻¹^2/2 - 9*t^4*t⁻¹^3/8 - t^3*t⁻¹^4/4 - t^3*t⁻¹^2/8 - t^2*t⁻¹^3/8 + t*t⁻¹^4/4 + t*t⁻¹^2/8 + t/4 + t⁻¹^3/4 + t⁻¹/8) * hu + (s*t/8 - s*t⁻¹/8 + t/8 - t⁻¹^3/4 + t⁻¹/8) * hs

theorem e_4_3 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 4 3 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 4 3 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_4_4 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 4 4 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 4 4 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte]
  linear_combination (-s^2*t^3*t⁻¹/4 + s^2*t^2*t⁻¹^2/4 - s^2*t^2/4 + s^2*t*t⁻¹/4 - s^2/4 + s*t^5*t⁻¹/2 - s*t^4*t⁻¹^2/2 + s*t^4/2 - s*t^3*t⁻¹ - s*t^2/2 + s*t*t⁻¹^3/2 + s*t⁻¹^2/2 + s/2 + t^5*t⁻¹/2 + t^4*t⁻¹^2/2 + t^4/2 - t^3*t⁻¹^3 + t^3*t⁻¹/4 - 5*t^2*t⁻¹^2/4 - t^2/4 + t*t⁻¹^3/2 - t*t⁻¹/4 + t⁻¹^2/2 - 1/4) * hu + (-s*t⁻¹^2/8 + s/8 + t⁻¹^2/8 - 1/8) * hs

theorem e_4_5 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 4 5 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 4 5 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_4_6 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 4 6 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 4 6 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination (-s^2*t^2*t⁻¹/4 - s^2*t/4 + s*t^4*t⁻¹/2 + s*t^3/2 - s*t^2*t⁻¹/2 - s*t*t⁻¹^2/2 - s*t/2 - s*t⁻¹/2 + t^4*t⁻¹/2 + t^3*t⁻¹^2 + t^3/2 + 3*t^2*t⁻¹/4 - t*t⁻¹^2/2 - t/4 - t⁻¹/2) * hu + (0) * hs

theorem e_4_7 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 4 7 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 4 7 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_4_8 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 4 8 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 4 8 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_5_0 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 5 0 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 5 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_5_1 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 5 1 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 5 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_5_2 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 5 2 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 5 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_5_3 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 5 3 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 5 3 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_5_4 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 5 4 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 5 4 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_5_5 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 5 5 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 5 5 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte]
  linear_combination (-s^2*t*t⁻¹^5/4 - 3*s^2*t*t⁻¹^3/4 - s^2*t*t⁻¹/4 - s^2*t⁻¹^4/4 - 3*s^2*t⁻¹^2/4 - s^2/4 + s*t^3*t⁻¹^5 + s*t^3*t⁻¹^3 + s*t^2*t⁻¹^4 + s*t^2*t⁻¹^2 + s*t*t⁻¹^5/2 - s*t*t⁻¹/2 + s*t⁻¹^4/2 - s/2 - t^5*t⁻¹^5 - t^5*t⁻¹^3 - t^4*t⁻¹^4 - t^4*t⁻¹^2 - t^3*t⁻¹^5 - t^3*t⁻¹^3 - t^2*t⁻¹^4 - t^2*t⁻¹^2 - t*t⁻¹^5/4 - 5*t*t⁻¹^3/4 - t*t⁻¹/4 - t⁻¹^4/4 - 5*t⁻¹^2/4 - 1/4) * hu + (s*t⁻¹^4/8 - t⁻¹^4/8 - t⁻¹^2/4 - 1/4) * hs

theorem e_5_6 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 5 6 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 5 6 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_5_7 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 5 7 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 5 7 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination (s^2*t*t⁻¹^4/4 + s^2*t*t⁻¹^2/4 + s^2*t⁻¹^3/4 + s^2*t⁻¹/4 - s*t^3*t⁻¹^4/2 - s*t^3*t⁻¹^2/2 - s*t^2*t⁻¹^3/2 - s*t^2*t⁻¹/2 - t^3*t⁻¹^4/2 - t^3*t⁻¹^2/2 - t^2*t⁻¹^3/2 - t^2*t⁻¹/2 - t*t⁻¹^4/4 - t*t⁻¹^2/4 - t⁻¹^3/4 - t⁻¹/4) * hu + (-s*t⁻¹^3/8 - t⁻¹^3/8) * hs

theorem e_5_8 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 5 8 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 5 8 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_6_0 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 6 0 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 6 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_6_1 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 6 1 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 6 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_6_2 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 6 2 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 6 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination (s^2*t^3*t⁻¹^3/4 + s^2*t^2*t⁻¹^2/4 - s^2*t*t⁻¹^3/4 + s^2*t*t⁻¹/4 - s^2*t⁻¹^2/4 + s^2/4 - s*t^5*t⁻¹^3 - s*t^4*t⁻¹^2 + s*t^3*t⁻¹^3 - s*t^3*t⁻¹/2 + s*t^2*t⁻¹^2 - s*t^2/2 - s/2 + t^7*t⁻¹^3 + t^6*t⁻¹^2 - t^5*t⁻¹^3 - t^4*t⁻¹^2 - t^3*t⁻¹^3/4 + t^3*t⁻¹/2 - t^2*t⁻¹^2/4 + t^2/2 + t*t⁻¹^3/4 - t*t⁻¹/4 + t⁻¹^2/4 + 1/4) * hu + (1/4 - t⁻¹^2/4) * hs

theorem e_6_3 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 6 3 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 6 3 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_6_4 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 6 4 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 6 4 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination (-s*t^2*t⁻¹/2 + s*t*t⁻¹^2/2 - s*t/2 + s*t⁻¹/2 + t^4*t⁻¹ - t^3*t⁻¹^2 + t^3 - 3*t^2*t⁻¹/2 + t*t⁻¹^2/2 - t/2 + t⁻¹/2) * hu + (0) * hs

theorem e_6_5 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 6 5 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 6 5 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_6_6 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 6 6 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 6 6 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte]
  linear_combination (-s*t*t⁻¹/2 - s/2 + t^3*t⁻¹ + t^2 - t*t⁻¹/2 - 1/2) * hu + (0) * hs

theorem e_6_7 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 6 7 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 6 7 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_6_8 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 6 8 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 6 8 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_7_0 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 7 0 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 7 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_7_1 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 7 1 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 7 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_7_2 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 7 2 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 7 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_7_3 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 7 3 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 7 3 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_7_4 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 7 4 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 7 4 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_7_5 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 7 5 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 7 5 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination (s^2*t*t⁻¹^4/4 + s^2*t*t⁻¹^2/4 + s^2*t⁻¹^3/4 + s^2*t⁻¹/4 - s*t^3*t⁻¹^4/2 - s*t^3*t⁻¹^2/2 - s*t^2*t⁻¹^3/2 - s*t^2*t⁻¹/2 - t^3*t⁻¹^4/2 - t^3*t⁻¹^2/2 - t^2*t⁻¹^3/2 - t^2*t⁻¹/2 - t*t⁻¹^4/4 - t*t⁻¹^2/4 - t⁻¹^3/4 - t⁻¹/4) * hu + (-s*t⁻¹^3/8 - t⁻¹^3/8) * hs

theorem e_7_6 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 7 6 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 7 6 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_7_7 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 7 7 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 7 7 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte]
  linear_combination (-s^2*t*t⁻¹^3/4 - s^2*t*t⁻¹/4 - s^2*t⁻¹^2/4 - s^2/4 - s*t*t⁻¹^3/2 - s*t*t⁻¹/2 - s*t⁻¹^2/2 - s/2 - t*t⁻¹^3/4 - t*t⁻¹/4 - t⁻¹^2/4 - 1/4) * hu + (-1/4) * hs

theorem e_7_8 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 7 8 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 7 8 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_8_0 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 8 0 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 8 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_8_1 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 8 1 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 8 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_8_2 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 8 2 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 8 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_8_3 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 8 3 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 8 3 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_8_4 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 8 4 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 8 4 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_8_5 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 8 5 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 8 5 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_8_6 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 8 6 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 8 6 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_8_7 (t s : ℂ) (_hu : t * t⁻¹ = 1) (_hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 8 7 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 8 7 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte]
  linear_combination

theorem e_8_8 (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    (adoMatrix t s * adoMatrix t s * adoMatrix t s) 8 8 =
      (-((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s) 8 8 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, adoMatrix, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte]
  linear_combination (-s^2*t*t⁻¹^3/4 - s^2*t⁻¹^2/4 + s*t*t⁻¹^3/2 - s*t*t⁻¹/2 + s*t⁻¹^2/2 - s/2 - t*t⁻¹^3/4 + t*t⁻¹/2 - t⁻¹^2/4 + 1/2) * hu + (0) * hs

theorem key (t s : ℂ) (hu : t * t⁻¹ = 1) (hs : s ^ 2 = -3) :
    adoMatrix t s * adoMatrix t s * adoMatrix t s =
      -((-1 + s) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((-1 + s) / 2 / t ^ 2 - 1 + t ^ 2) • (adoMatrix t s * adoMatrix t s) +
      ((-1 + s) / 2 / t ^ 2 - (-1 + s) / 2 + t ^ 2) • adoMatrix t s := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact e_0_0 t s hu hs
  · exact e_0_1 t s hu hs
  · exact e_0_2 t s hu hs
  · exact e_0_3 t s hu hs
  · exact e_0_4 t s hu hs
  · exact e_0_5 t s hu hs
  · exact e_0_6 t s hu hs
  · exact e_0_7 t s hu hs
  · exact e_0_8 t s hu hs
  · exact e_1_0 t s hu hs
  · exact e_1_1 t s hu hs
  · exact e_1_2 t s hu hs
  · exact e_1_3 t s hu hs
  · exact e_1_4 t s hu hs
  · exact e_1_5 t s hu hs
  · exact e_1_6 t s hu hs
  · exact e_1_7 t s hu hs
  · exact e_1_8 t s hu hs
  · exact e_2_0 t s hu hs
  · exact e_2_1 t s hu hs
  · exact e_2_2 t s hu hs
  · exact e_2_3 t s hu hs
  · exact e_2_4 t s hu hs
  · exact e_2_5 t s hu hs
  · exact e_2_6 t s hu hs
  · exact e_2_7 t s hu hs
  · exact e_2_8 t s hu hs
  · exact e_3_0 t s hu hs
  · exact e_3_1 t s hu hs
  · exact e_3_2 t s hu hs
  · exact e_3_3 t s hu hs
  · exact e_3_4 t s hu hs
  · exact e_3_5 t s hu hs
  · exact e_3_6 t s hu hs
  · exact e_3_7 t s hu hs
  · exact e_3_8 t s hu hs
  · exact e_4_0 t s hu hs
  · exact e_4_1 t s hu hs
  · exact e_4_2 t s hu hs
  · exact e_4_3 t s hu hs
  · exact e_4_4 t s hu hs
  · exact e_4_5 t s hu hs
  · exact e_4_6 t s hu hs
  · exact e_4_7 t s hu hs
  · exact e_4_8 t s hu hs
  · exact e_5_0 t s hu hs
  · exact e_5_1 t s hu hs
  · exact e_5_2 t s hu hs
  · exact e_5_3 t s hu hs
  · exact e_5_4 t s hu hs
  · exact e_5_5 t s hu hs
  · exact e_5_6 t s hu hs
  · exact e_5_7 t s hu hs
  · exact e_5_8 t s hu hs
  · exact e_6_0 t s hu hs
  · exact e_6_1 t s hu hs
  · exact e_6_2 t s hu hs
  · exact e_6_3 t s hu hs
  · exact e_6_4 t s hu hs
  · exact e_6_5 t s hu hs
  · exact e_6_6 t s hu hs
  · exact e_6_7 t s hu hs
  · exact e_6_8 t s hu hs
  · exact e_7_0 t s hu hs
  · exact e_7_1 t s hu hs
  · exact e_7_2 t s hu hs
  · exact e_7_3 t s hu hs
  · exact e_7_4 t s hu hs
  · exact e_7_5 t s hu hs
  · exact e_7_6 t s hu hs
  · exact e_7_7 t s hu hs
  · exact e_7_8 t s hu hs
  · exact e_8_0 t s hu hs
  · exact e_8_1 t s hu hs
  · exact e_8_2 t s hu hs
  · exact e_8_3 t s hu hs
  · exact e_8_4 t s hu hs
  · exact e_8_5 t s hu hs
  · exact e_8_6 t s hu hs
  · exact e_8_7 t s hu hs
  · exact e_8_8 t s hu hs

theorem radical_sq : radical ^ 2 = -3 := by
  have h : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [radical, mul_pow, h, Complex.I_sq]
  ring

theorem root_sq : root ^ 2 = (-1 + radical) / 2 := by
  have h1 : root = 1 / 2 + radical / 2 := by
    rw [root, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three, radical]
    push_cast
    ring
  rw [h1]
  linear_combination (1 / 4 : ℂ) * radical_sq

theorem solution_main : type_of% @OMA.S_arxiv_2206_12057.main := by
  intro t ht
  have hu : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  have hk := key t radical hu radical_sq
  show adoMatrix t radical ^ 3 = _
  rw [root_sq, pow_succ, pow_two]
  rw [hk]

end OMA.P_arxiv_2206_12057

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_12057.main :=
  OMA.P_arxiv_2206_12057.solution_main
