import OMAStatements.S_arxiv_1907_04714
import Mathlib

namespace OMA.P_arxiv_1907_04714

open ContinuousLinearMap

section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

lemma ab_apply (a : E →L[ℂ] F) (b : F →L[ℂ] E)
    (hab : a.comp b = ContinuousLinearMap.id ℂ F) (y : F) : a (b y) = y := by
  have := congrArg (fun f => f y) hab
  simpa using this

lemma norm_b (a : E →L[ℂ] F) (b : F →L[ℂ] E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hab : a.comp b = ContinuousLinearMap.id ℂ F) (y : F) : ‖b y‖ = ‖y‖ := by
  apply le_antisymm
  · calc ‖b y‖ ≤ ‖b‖ * ‖y‖ := b.le_opNorm y
      _ ≤ 1 * ‖y‖ := by gcongr
      _ = ‖y‖ := one_mul _
  · calc ‖y‖ = ‖a (b y)‖ := by rw [ab_apply a b hab]
      _ ≤ ‖a‖ * ‖b y‖ := a.le_opNorm _
      _ ≤ 1 * ‖b y‖ := by gcongr
      _ = ‖b y‖ := one_mul _

lemma orth (a : E →L[ℂ] F) (b : F →L[ℂ] E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hab : a.comp b = ContinuousLinearMap.id ℂ F) (y : F) (k : E) (hk : a k = 0) :
    inner ℂ (b y) k = 0 := by
  set w : ℂ := inner ℂ (b y) k with hw
  have key : ∀ c : ℂ, ‖b y‖ ≤ ‖b y + c • k‖ := by
    intro c
    calc ‖b y‖ = ‖y‖ := norm_b a b ha hb hab y
      _ = ‖a (b y + c • k)‖ := by simp [map_add, map_smul, hk, ab_apply a b hab]
      _ ≤ ‖a‖ * ‖b y + c • k‖ := a.le_opNorm _
      _ ≤ 1 * ‖b y + c • k‖ := by gcongr
      _ = ‖b y + c • k‖ := one_mul _
  set K : ℝ := ‖k‖ ^ 2 with hK
  set t : ℝ := 1 / (K + 1) with ht
  have hK0 : 0 ≤ K := by positivity
  have ht0 : 0 < t := by positivity
  have htK : t * K < 1 := by
    rw [ht, one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  set c : ℂ := -((t : ℂ) * (starRingEnd ℂ) w) with hc
  have h1 := key c
  have h2 : ‖b y‖ ^ 2 ≤ ‖b y + c • k‖ ^ 2 := by
    gcongr
  rw [norm_add_sq (𝕜 := ℂ)] at h2
  have hin : RCLike.re (inner ℂ (b y) (c • k)) = -(t * ‖w‖ ^ 2) := by
    rw [inner_smul_right, ← hw, hc]
    have e : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [e]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hnc : ‖c • k‖ ^ 2 = t ^ 2 * ‖w‖ ^ 2 * K := by
    rw [norm_smul, hc, norm_neg, norm_mul, Complex.norm_conj, hK]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    ring
  rw [hin, hnc] at h2
  have hW : ‖w‖ ^ 2 ≤ 0 := by
    have hW0 : 0 ≤ ‖w‖ ^ 2 := by positivity
    have h3 : 0 ≤ t * (t * K * ‖w‖ ^ 2 - 2 * ‖w‖ ^ 2) := by nlinarith
    have h4 : 0 ≤ t * K * ‖w‖ ^ 2 - 2 * ‖w‖ ^ 2 := by
      by_contra hneg
      rw [not_le] at hneg
      nlinarith
    nlinarith
  have : ‖w‖ = 0 := by
    have := sq_nonneg ‖w‖
    have h5 : ‖w‖ ^ 2 = 0 := le_antisymm hW this
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h5
  exact norm_eq_zero.mp this

theorem solution_aux (a : E →L[ℂ] F) (b : F →L[ℂ] E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hab : a.comp b = ContinuousLinearMap.id ℂ F) :
    (ContinuousLinearMap.adjoint b).comp b = ContinuousLinearMap.id ℂ F ∧
      a = ContinuousLinearMap.adjoint b := by
  have hiso : (ContinuousLinearMap.adjoint b).comp b = 1 :=
    (b.norm_map_iff_adjoint_comp_self).mp (norm_b a b ha hb hab)
  have hinner : ∀ u v : F, inner ℂ (b u) (b v) = inner ℂ u v := by
    intro u v
    rw [← adjoint_inner_left, ← comp_apply, hiso]
    rfl
  refine ⟨hiso, ?_⟩
  ext x
  refine ext_inner_right ℂ fun y => ?_
  rw [adjoint_inner_left]
  set k : E := x - b (a x) with hk
  have hak : a k = 0 := by
    rw [hk, map_sub, ab_apply a b hab, sub_self]
  have hx : x = b (a x) + k := by rw [hk]; abel
  have h0 : inner ℂ k (b y) = 0 :=
    inner_eq_zero_symm.mp (orth a b ha hb hab y k hak)
  calc inner ℂ (a x) y = inner ℂ (b (a x)) (b y) := (hinner _ _).symm
    _ = inner ℂ (b (a x)) (b y) + inner ℂ k (b y) := by rw [h0, add_zero]
    _ = inner ℂ x (b y) := by rw [← inner_add_left, ← hx]

end

theorem solution_main : type_of% @OMA.S_arxiv_1907_04714.main := by
  intro E F _ _ _ _ _ _ a b ha hb hab
  exact solution_aux a b ha hb hab

end OMA.P_arxiv_1907_04714

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04714.main :=
  OMA.P_arxiv_1907_04714.solution_main
