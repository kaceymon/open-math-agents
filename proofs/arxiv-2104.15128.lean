import OMAStatements.S_arxiv_2104_15128
import Mathlib

namespace OMA.P_arxiv_2104_15128

open Polynomial OMA.S_arxiv_2104_15128

theorem solution_main : type_of% @OMA.S_arxiv_2104_15128.main := by
  intro A B ι _ _ _ _ _ b T N
  set p := normPolynomial b T N with hp
  have hsplit : p.eval (-4) = p.divX.eval (-4) * (-4) + p.coeff 0 := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add p]
    simp
  have hev : ∀ a : A, p.eval a = Algebra.norm A (a • N + T ^ 2) := by
    intro a
    rw [Algebra.norm_eq_matrix_det b, hp, normPolynomial, ← Polynomial.coe_evalRingHom,
      RingHom.map_det]
    congr 1
    ext i j
    simp [map_add, map_smul]
    ring
  have h0 : p.coeff 0 = Algebra.norm A T ^ 2 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hev, zero_smul, zero_add, map_pow]
  have h4 : p.eval (-4) = Algebra.norm A (T ^ 2 - 4 * N) := by
    rw [hev]
    congr 1
    rw [neg_smul, Algebra.smul_def, map_ofNat]
    ring
  rw [← h0, ← h4, hsplit]
  ring

end OMA.P_arxiv_2104_15128

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main :=
  OMA.P_arxiv_2104_15128.solution_main
