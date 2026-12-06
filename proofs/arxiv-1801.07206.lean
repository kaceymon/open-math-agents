import OMAStatements.S_arxiv_1801_07206
import Mathlib

namespace OMA.P_arxiv_1801_07206

open MeasureTheory

theorem solution_main : type_of% @OMA.S_arxiv_1801_07206.main := by
  intro L _ lam k w q D E α hcont hder hineq
  have part1 : ∀ t > 0, D t / 2 + α * E t ≤ 0 := by
    intro t ht
    have h := hineq t ht
    have hi := abs_real_inner_le_norm k (w t)
    have hsq : (inner ℝ k (w t)) ^ 2 ≤ ‖k‖ ^ 2 * ‖w t‖ ^ 2 := by
      have h0 : 0 ≤ ‖k‖ * ‖w t‖ := by positivity
      have := sq_le_sq' (abs_le.mp hi).1 (abs_le.mp hi).2
      nlinarith
    have hE : E t = ‖w t‖ ^ 2 := rfl
    have hα : α = lam - ‖k‖ ^ 2 / 2 := rfl
    rw [hα, hE]
    rw [hE] at h
    nlinarith [sq_nonneg (q t - inner ℝ k (w t))]
  refine ⟨part1, ?_⟩
  set g : ℝ → ℝ := fun t => E t * Real.exp (2 * α * t) with hg
  have hgder : ∀ t > 0, HasDerivAt g (D t * Real.exp (2 * α * t)
      + E t * (Real.exp (2 * α * t) * (2 * α))) t := by
    intro t ht
    have h1 := hder t ht
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (2 * α * s)) (Real.exp (2 * α * t) * (2 * α)) t := by
      have h3 : HasDerivAt (fun s : ℝ => 2 * α * s) (2 * α) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * α)
      exact h3.exp
    exact h1.mul h2
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact hcont.mul (Continuous.continuousOn (by fun_prop))
    · rw [interior_Ici]
      intro t ht
      exact (hgder t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hgder t ht).deriv]
      have hp := part1 t ht
      have he := Real.exp_pos (2 * α * t)
      nlinarith
  intro t ht
  have hle := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [hg] at hle
  have h0 : E 0 * Real.exp (2 * α * 0) = E 0 := by simp
  rw [h0] at hle
  have hexp : Real.exp (-2 * α * t) * Real.exp (2 * α * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have he := Real.exp_pos (-2 * α * t)
  calc E t = E t * Real.exp (2 * α * t) * Real.exp (-2 * α * t) := by
        rw [mul_assoc, mul_comm (Real.exp _), hexp, mul_one]
    _ ≤ E 0 * Real.exp (-2 * α * t) := mul_le_mul_of_nonneg_right hle he.le

end OMA.P_arxiv_1801_07206

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206.main :=
  OMA.P_arxiv_1801_07206.solution_main
