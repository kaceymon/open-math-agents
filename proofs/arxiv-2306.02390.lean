import OMAStatements.S_arxiv_2306_02390
import Mathlib

namespace OMA.P_arxiv_2306_02390

open OMA.S_arxiv_2306_02390

def Y2 (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -1, 0, 0, -2;
     0, 0, 0, 0, 0, 0, 0, 0, -2;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1 / 2, 0, 1]

def K (F : Type) [Field F] (a : F) : Matrix (Fin 9) (Fin 9) F :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, a / 2, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 2 / a]

def L (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, -1 / 2, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -2, 1, 0, -2]

theorem x_sq_r0 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (xbar F a * xbar F a) 0 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 0 j := by
  intro j
  fin_cases j <;> simp [xbar, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem x_sq_r1 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (xbar F a * xbar F a) 1 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 1 j := by
  intro j
  fin_cases j <;> simp [xbar, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem x_sq_r2 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (xbar F a * xbar F a) 2 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 2 j := by
  intro j
  fin_cases j <;> simp [xbar, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem x_sq_r3 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (xbar F a * xbar F a) 3 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 3 j := by
  intro j
  fin_cases j <;> simp [xbar, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem x_sq_r4 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (xbar F a * xbar F a) 4 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 4 j := by
  intro j
  fin_cases j <;> simp [xbar, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem x_sq_r5 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (xbar F a * xbar F a) 5 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 5 j := by
  intro j
  fin_cases j <;> simp [xbar, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem x_sq_r6 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (xbar F a * xbar F a) 6 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 6 j := by
  intro j
  fin_cases j <;> simp [xbar, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem x_sq_r7 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (xbar F a * xbar F a) 7 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 7 j := by
  intro j
  fin_cases j <;> simp [xbar, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem x_sq_r8 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (xbar F a * xbar F a) 8 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 8 j := by
  intro j
  fin_cases j <;> simp [xbar, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem x_sq (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    xbar F a * xbar F a = (1 : Matrix (Fin 9) (Fin 9) F) := by
  ext i j
  fin_cases i
  exacts [x_sq_r0 F _h2 a _ha j, x_sq_r1 F _h2 a _ha j, x_sq_r2 F _h2 a _ha j, x_sq_r3 F _h2 a _ha j, x_sq_r4 F _h2 a _ha j, x_sq_r5 F _h2 a _ha j, x_sq_r6 F _h2 a _ha j, x_sq_r7 F _h2 a _ha j, x_sq_r8 F _h2 a _ha j]

theorem y_sq_r0 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * ybar F) 0 j = (Y2 F) 0 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_sq_r1 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * ybar F) 1 j = (Y2 F) 1 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_sq_r2 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * ybar F) 2 j = (Y2 F) 2 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_sq_r3 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * ybar F) 3 j = (Y2 F) 3 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_sq_r4 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * ybar F) 4 j = (Y2 F) 4 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_sq_r5 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * ybar F) 5 j = (Y2 F) 5 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem y_sq_r6 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * ybar F) 6 j = (Y2 F) 6 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem y_sq_r7 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * ybar F) 7 j = (Y2 F) 7 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_sq_r8 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * ybar F) 8 j = (Y2 F) 8 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem y_sq (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ybar F * ybar F = Y2 F := by
  ext i j
  fin_cases i
  exacts [y_sq_r0 F _h2 j, y_sq_r1 F _h2 j, y_sq_r2 F _h2 j, y_sq_r3 F _h2 j, y_sq_r4 F _h2 j, y_sq_r5 F _h2 j, y_sq_r6 F _h2 j, y_sq_r7 F _h2 j, y_sq_r8 F _h2 j]

theorem y_y2_r0 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * Y2 F) 0 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 0 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_y2_r1 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * Y2 F) 1 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 1 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_y2_r2 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * Y2 F) 2 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 2 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_y2_r3 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * Y2 F) 3 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 3 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_y2_r4 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * Y2 F) 4 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 4 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_y2_r5 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * Y2 F) 5 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 5 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_y2_r6 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * Y2 F) 6 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 6 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem y_y2_r7 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * Y2 F) 7 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 7 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem y_y2_r8 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (ybar F * Y2 F) 8 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 8 j := by
  intro j
  fin_cases j <;> simp [ybar, Y2, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem y_y2 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ybar F * Y2 F = (1 : Matrix (Fin 9) (Fin 9) F) := by
  ext i j
  fin_cases i
  exacts [y_y2_r0 F _h2 j, y_y2_r1 F _h2 j, y_y2_r2 F _h2 j, y_y2_r3 F _h2 j, y_y2_r4 F _h2 j, y_y2_r5 F _h2 j, y_y2_r6 F _h2 j, y_y2_r7 F _h2 j, y_y2_r8 F _h2 j]

theorem Jx_r0 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (J F * xbar F a) 0 j = (K F a) 0 j := by
  intro j
  fin_cases j <;> simp [J, xbar, K, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jx_r1 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (J F * xbar F a) 1 j = (K F a) 1 j := by
  intro j
  fin_cases j <;> simp [J, xbar, K, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jx_r2 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (J F * xbar F a) 2 j = (K F a) 2 j := by
  intro j
  fin_cases j <;> simp [J, xbar, K, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jx_r3 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (J F * xbar F a) 3 j = (K F a) 3 j := by
  intro j
  fin_cases j <;> simp [J, xbar, K, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jx_r4 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (J F * xbar F a) 4 j = (K F a) 4 j := by
  intro j
  fin_cases j <;> simp [J, xbar, K, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jx_r5 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (J F * xbar F a) 5 j = (K F a) 5 j := by
  intro j
  fin_cases j <;> simp [J, xbar, K, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jx_r6 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (J F * xbar F a) 6 j = (K F a) 6 j := by
  intro j
  fin_cases j <;> simp [J, xbar, K, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jx_r7 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (J F * xbar F a) 7 j = (K F a) 7 j := by
  intro j
  fin_cases j <;> simp [J, xbar, K, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jx_r8 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, (J F * xbar F a) 8 j = (K F a) 8 j := by
  intro j
  fin_cases j <;> simp [J, xbar, K, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jx (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    J F * xbar F a = K F a := by
  ext i j
  fin_cases i
  exacts [Jx_r0 F _h2 a _ha j, Jx_r1 F _h2 a _ha j, Jx_r2 F _h2 a _ha j, Jx_r3 F _h2 a _ha j, Jx_r4 F _h2 a _ha j, Jx_r5 F _h2 a _ha j, Jx_r6 F _h2 a _ha j, Jx_r7 F _h2 a _ha j, Jx_r8 F _h2 a _ha j]

theorem xK_r0 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, ((xbar F a).transpose * K F a) 0 j = (J F) 0 j := by
  intro j
  fin_cases j <;> simp [xbar, K, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem xK_r1 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, ((xbar F a).transpose * K F a) 1 j = (J F) 1 j := by
  intro j
  fin_cases j <;> simp [xbar, K, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem xK_r2 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, ((xbar F a).transpose * K F a) 2 j = (J F) 2 j := by
  intro j
  fin_cases j <;> simp [xbar, K, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem xK_r3 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, ((xbar F a).transpose * K F a) 3 j = (J F) 3 j := by
  intro j
  fin_cases j <;> simp [xbar, K, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem xK_r4 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, ((xbar F a).transpose * K F a) 4 j = (J F) 4 j := by
  intro j
  fin_cases j <;> simp [xbar, K, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem xK_r5 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, ((xbar F a).transpose * K F a) 5 j = (J F) 5 j := by
  intro j
  fin_cases j <;> simp [xbar, K, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem xK_r6 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, ((xbar F a).transpose * K F a) 6 j = (J F) 6 j := by
  intro j
  fin_cases j <;> simp [xbar, K, J, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem xK_r7 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, ((xbar F a).transpose * K F a) 7 j = (J F) 7 j := by
  intro j
  fin_cases j <;> simp [xbar, K, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem xK_r8 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    ∀ j : Fin 9, ((xbar F a).transpose * K F a) 8 j = (J F) 8 j := by
  intro j
  fin_cases j <;> simp [xbar, K, J, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem xK (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) (a : F) (_ha : a ≠ 0) :
    (xbar F a).transpose * K F a = J F := by
  ext i j
  fin_cases i
  exacts [xK_r0 F _h2 a _ha j, xK_r1 F _h2 a _ha j, xK_r2 F _h2 a _ha j, xK_r3 F _h2 a _ha j, xK_r4 F _h2 a _ha j, xK_r5 F _h2 a _ha j, xK_r6 F _h2 a _ha j, xK_r7 F _h2 a _ha j, xK_r8 F _h2 a _ha j]

theorem Jy_r0 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (J F * ybar F) 0 j = (L F) 0 j := by
  intro j
  fin_cases j <;> simp [J, ybar, L, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jy_r1 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (J F * ybar F) 1 j = (L F) 1 j := by
  intro j
  fin_cases j <;> simp [J, ybar, L, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jy_r2 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (J F * ybar F) 2 j = (L F) 2 j := by
  intro j
  fin_cases j <;> simp [J, ybar, L, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jy_r3 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (J F * ybar F) 3 j = (L F) 3 j := by
  intro j
  fin_cases j <;> simp [J, ybar, L, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jy_r4 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (J F * ybar F) 4 j = (L F) 4 j := by
  intro j
  fin_cases j <;> simp [J, ybar, L, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jy_r5 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (J F * ybar F) 5 j = (L F) 5 j := by
  intro j
  fin_cases j <;> simp [J, ybar, L, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jy_r6 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (J F * ybar F) 6 j = (L F) 6 j := by
  intro j
  fin_cases j <;> simp [J, ybar, L, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jy_r7 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (J F * ybar F) 7 j = (L F) 7 j := by
  intro j
  fin_cases j <;> simp [J, ybar, L, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jy_r8 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, (J F * ybar F) 8 j = (L F) 8 j := by
  intro j
  fin_cases j <;> simp [J, ybar, L, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Jy (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    J F * ybar F = L F := by
  ext i j
  fin_cases i
  exacts [Jy_r0 F _h2 j, Jy_r1 F _h2 j, Jy_r2 F _h2 j, Jy_r3 F _h2 j, Jy_r4 F _h2 j, Jy_r5 F _h2 j, Jy_r6 F _h2 j, Jy_r7 F _h2 j, Jy_r8 F _h2 j]

theorem yL_r0 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, ((ybar F).transpose * L F) 0 j = (J F) 0 j := by
  intro j
  fin_cases j <;> simp [ybar, L, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem yL_r1 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, ((ybar F).transpose * L F) 1 j = (J F) 1 j := by
  intro j
  fin_cases j <;> simp [ybar, L, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem yL_r2 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, ((ybar F).transpose * L F) 2 j = (J F) 2 j := by
  intro j
  fin_cases j <;> simp [ybar, L, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem yL_r3 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, ((ybar F).transpose * L F) 3 j = (J F) 3 j := by
  intro j
  fin_cases j <;> simp [ybar, L, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem yL_r4 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, ((ybar F).transpose * L F) 4 j = (J F) 4 j := by
  intro j
  fin_cases j <;> simp [ybar, L, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem yL_r5 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, ((ybar F).transpose * L F) 5 j = (J F) 5 j := by
  intro j
  fin_cases j <;> simp [ybar, L, J, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem yL_r6 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, ((ybar F).transpose * L F) 6 j = (J F) 6 j := by
  intro j
  fin_cases j <;> simp [ybar, L, J, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem yL_r7 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, ((ybar F).transpose * L F) 7 j = (J F) 7 j := by
  intro j
  fin_cases j <;> simp [ybar, L, J, Matrix.mul_apply, Fin.sum_univ_succ]

theorem yL_r8 (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    ∀ j : Fin 9, ((ybar F).transpose * L F) 8 j = (J F) 8 j := by
  intro j
  fin_cases j <;> simp [ybar, L, J, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem yL (F : Type) [Field F] (_h2 : (2 : F) ≠ 0) :
    (ybar F).transpose * L F = J F := by
  ext i j
  fin_cases i
  exacts [yL_r0 F _h2 j, yL_r1 F _h2 j, yL_r2 F _h2 j, yL_r3 F _h2 j, yL_r4 F _h2 j, yL_r5 F _h2 j, yL_r6 F _h2 j, yL_r7 F _h2 j, yL_r8 F _h2 j]

theorem JJ_r0 (F : Type) [Field F] :
    ∀ j : Fin 9, (J F * J F) 0 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 0 j := by
  intro j
  fin_cases j <;> simp [J, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem JJ_r1 (F : Type) [Field F] :
    ∀ j : Fin 9, (J F * J F) 1 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 1 j := by
  intro j
  fin_cases j <;> simp [J, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem JJ_r2 (F : Type) [Field F] :
    ∀ j : Fin 9, (J F * J F) 2 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 2 j := by
  intro j
  fin_cases j <;> simp [J, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem JJ_r3 (F : Type) [Field F] :
    ∀ j : Fin 9, (J F * J F) 3 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 3 j := by
  intro j
  fin_cases j <;> simp [J, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem JJ_r4 (F : Type) [Field F] :
    ∀ j : Fin 9, (J F * J F) 4 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 4 j := by
  intro j
  fin_cases j <;> simp [J, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem JJ_r5 (F : Type) [Field F] :
    ∀ j : Fin 9, (J F * J F) 5 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 5 j := by
  intro j
  fin_cases j <;> simp [J, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem JJ_r6 (F : Type) [Field F] :
    ∀ j : Fin 9, (J F * J F) 6 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 6 j := by
  intro j
  fin_cases j <;> simp [J, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem JJ_r7 (F : Type) [Field F] :
    ∀ j : Fin 9, (J F * J F) 7 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 7 j := by
  intro j
  fin_cases j <;> simp [J, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem JJ_r8 (F : Type) [Field F] :
    ∀ j : Fin 9, (J F * J F) 8 j = ((1 : Matrix (Fin 9) (Fin 9) F)) 8 j := by
  intro j
  fin_cases j <;> simp [J, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem JJ (F : Type) [Field F] :
    J F * J F = (1 : Matrix (Fin 9) (Fin 9) F) := by
  ext i j
  fin_cases i
  exacts [JJ_r0 F j, JJ_r1 F j, JJ_r2 F j, JJ_r3 F j, JJ_r4 F j, JJ_r5 F j, JJ_r6 F j, JJ_r7 F j, JJ_r8 F j]

theorem y_cube (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : ybar F ^ 3 = 1 := by
  rw [pow_three, y_sq F h2, y_y2 F h2]

theorem xJx (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a).transpose * J F * xbar F a = J F := by
  rw [Matrix.mul_assoc, Jx F h2 a ha, xK F h2 a ha]

theorem yJy (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    (ybar F).transpose * J F * ybar F = J F := by
  rw [Matrix.mul_assoc, Jy F h2, yL F h2]

theorem tr_xy (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  simp [Matrix.trace, xbar, ybar, Fin.sum_univ_succ]
  field_simp

theorem y_det (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : (ybar F).det = 1 := by
  have h3 : (ybar F).det ^ 3 = 1 := by
    rw [← Matrix.det_pow, y_cube F h2, Matrix.det_one]
  have hJ : (J F).det ≠ 0 := by
    intro h
    have := congrArg Matrix.det (JJ F)
    rw [Matrix.det_mul, h, Matrix.det_one] at this
    simp at this
  have h2' : (ybar F).det ^ 2 = 1 := by
    have h := congrArg Matrix.det (yJy F h2)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
    have h' : ((ybar F).det ^ 2 - 1) * (J F).det = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h | h
    · linear_combination h
    · exact absurd h hJ
  have e : (ybar F).det = (ybar F).det ^ 3 - (ybar F).det * ((ybar F).det ^ 2 - 1) := by ring
  rw [e, h3, h2']
  ring

theorem solution_main : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  exact ⟨by rw [pow_two]; exact x_sq F h2 a ha, y_cube F h2, y_det F h2, xJx F h2 a ha,
    yJy F h2, tr_xy F h2 a ha⟩

end OMA.P_arxiv_2306_02390

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main :=
  OMA.P_arxiv_2306_02390.solution_main
