import OMAStatements.S_arxiv_2602_14019
import Mathlib

namespace OMA.P_arxiv_2602_14019

theorem solution_main : type_of% @OMA.S_arxiv_2602_14019.main := by
  intro μ A B C D f hμ0 hμ1 hA hB hC hD hf hfpos hineq T hT
  set G : ℝ := A + C * (1 + T) ^ D with hGdef
  have hG : 0 ≤ G := by positivity
  set H : ℝ → ℝ := fun s => f (max s 0) / (1 + max s 0) ^ (1 / 2 - μ) with hHdef
  have hHc : Continuous H := by
    have hF : Continuous (fun s => f (max s 0)) :=
      hf.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
    have hden : Continuous (fun s : ℝ => (1 + max s 0) ^ (1 / 2 - μ)) := by
      apply Continuous.rpow_const (continuous_const.add (continuous_id.max continuous_const))
      intro x; left; show 1 + max x 0 ≠ 0; have := le_max_right x 0; positivity
    exact hF.div hden (fun x => by
      have := le_max_right x 0
      exact (Real.rpow_pos_of_pos (by linarith) _).ne')
  set U : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, H s with hUdef
  have hUeq : ∀ t, 0 ≤ t → (∫ s in (0 : ℝ)..t, f s / (1 + s) ^ (1 / 2 - μ)) = U t := by
    intro t ht
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    simp only [hHdef, max_eq_left hs.1]
  have hUd : ∀ x, HasDerivAt U (H x) x := fun x => (hHc.integral_hasStrictDerivAt 0 x).hasDerivAt
  set p : ℝ := μ + 1 / 2 with hpdef
  have hp : 0 < p := by linarith
  set K : ℝ → ℝ := fun t => ((1 + t) ^ p - 1) / p with hKdef
  have hKd : ∀ x, 0 < x → HasDerivAt K ((1 + x) ^ (p - 1)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have h2 := (h1.rpow_const (p := p) (Or.inl (by linarith))).sub_const 1 |>.div_const p
    exact h2.congr_deriv (by field_simp)
  set φ : ℝ → ℝ := fun t => (G + B * U t) * Real.exp (-(B * K t)) with hφdef
  have hanti : AntitoneOn φ (Set.Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun x => B * H x * Real.exp (-(B * K x)) +
        (G + B * U x) * (Real.exp (-(B * K x)) * (-(B * (1 + x) ^ (p - 1)))))
    · have hKc : Continuous K := by
        apply Continuous.div_const
        apply Continuous.sub _ continuous_const
        exact Continuous.rpow_const (continuous_const.add continuous_id) (fun _ => Or.inr hp.le)
      have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (hUd x).continuousAt
      exact (((hUc.const_mul B).const_add G).mul (((hKc.const_mul B).neg).rexp)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      apply HasDerivAt.hasDerivWithinAt
      exact (((hUd x).const_mul B).const_add G).mul
        (((hKd x hx.1).const_mul B).neg.exp)
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := hx.1.le
      have hfx : f x ≤ G + B * U x := by
        have h := hineq x hx0
        rw [hUeq x hx0] at h
        have : C * (1 + x) ^ D ≤ C * (1 + T) ^ D := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact Real.rpow_le_rpow (by linarith) (by linarith [hx.2]) hD
        rw [hGdef]; linarith
      have hHx : H x = f x * (1 + x) ^ (p - 1) := by
        have : p - 1 = -(1 / 2 - μ) := by rw [hpdef]; ring
        simp only [hHdef, max_eq_left hx0]
        rw [this, Real.rpow_neg (by linarith), div_eq_mul_inv]
      have he : 0 < Real.exp (-(B * K x)) := Real.exp_pos _
      have hc : 0 < (1 + x) ^ (p - 1) := Real.rpow_pos_of_pos (by linarith) _
      show B * H x * Real.exp (-(B * K x)) +
        (G + B * U x) * (Real.exp (-(B * K x)) * (-(B * (1 + x) ^ (p - 1)))) ≤ 0
      rw [hHx]
      have : B * (f x * (1 + x) ^ (p - 1)) * Real.exp (-(B * K x)) +
          (G + B * U x) * (Real.exp (-(B * K x)) * (-(B * (1 + x) ^ (p - 1)))) =
          (B * (1 + x) ^ (p - 1) * Real.exp (-(B * K x))) * (f x - (G + B * U x)) := by ring
      rw [this]
      apply mul_nonpos_of_nonneg_of_nonpos
      · positivity
      · linarith
  have h0 : φ 0 = G := by simp [hφdef, hUdef, hKdef]
  have hφT : φ T ≤ G := by
    rw [← h0]; exact hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hfT : f T ≤ G + B * U T := by
    have h := hineq T hT
    rw [hUeq T hT] at h
    rw [hGdef]; linarith
  have hT2 : G + B * U T ≤ G * Real.exp (B * K T) := by
    have h := hφT
    simp only [hφdef] at h
    have he : 0 < Real.exp (-(B * K T)) := Real.exp_pos _
    have hee : Real.exp (-(B * K T)) * Real.exp (B * K T) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (B * K T)).le
    rw [mul_assoc, hee, mul_one] at h2
    exact h2
  have hKT : B * K T ≤ B / p * (1 + T) ^ p := by
    simp only [hKdef]
    rw [mul_div_assoc', div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hp.le
    nlinarith
  calc f T ≤ G * Real.exp (B * K T) := hfT.trans hT2
    _ ≤ G * Real.exp (B / p * (1 + T) ^ p) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKT) hG
    _ = _ := by rw [mul_comm]

end OMA.P_arxiv_2602_14019

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main :=
  OMA.P_arxiv_2602_14019.solution_main
