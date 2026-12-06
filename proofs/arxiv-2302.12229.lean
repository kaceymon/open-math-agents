import OMAStatements.S_arxiv_2302_12229
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.P_arxiv_2302_12229

open MeasureTheory ProbabilityTheory

theorem solution_main : type_of% @OMA.S_arxiv_2302_12229.main := by
  intro Ω _ μ _ Y hfinite
  set S : Set ℂ := {z | z.re ∈ interior (integrableExpSet Y μ)} with hS
  have hSopen : IsOpen S := isOpen_interior.preimage Complex.continuous_re
  have h0S : (0 : ℂ) ∈ S := by simpa [hS] using hfinite
  have hmgf0 : complexMGF Y μ 0 = 1 := by simp [complexMGF]
  have hcont : ContinuousAt (complexMGF Y μ) 0 :=
    (analyticAt_complexMGF (by simpa using hfinite)).continuousAt
  have hT : complexMGF Y μ ⁻¹' Complex.slitPlane ∈ nhds (0 : ℂ) :=
    hcont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by
      rw [hmgf0]; exact Complex.one_mem_slitPlane))
  have hU : S ∩ complexMGF Y μ ⁻¹' Complex.slitPlane ∈ nhds (0 : ℂ) :=
    Filter.inter_mem (hSopen.mem_nhds h0S) hT
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have han : AnalyticOnNhd ℂ (OMA.S_arxiv_2302_12229.complexCGF Y μ) (Metric.ball 0 ε) := by
    have h1 : AnalyticOnNhd ℂ (complexMGF Y μ) (Metric.ball 0 ε) :=
      fun z hz => analyticOnNhd_complexMGF z (hball hz).1
    exact h1.clog (fun z hz => (hball hz).2)
  refine ⟨ε, hε, han, ?_⟩
  intro z hz
  have hd : DifferentiableOn ℂ (OMA.S_arxiv_2302_12229.complexCGF Y μ) (Metric.ball 0 ε) :=
    han.differentiableOn
  have hsum := Complex.hasSum_taylorSeries_on_ball hd hz
  rw [← hasSum_nat_add_iff' 1] at hsum
  have hz0 : OMA.S_arxiv_2302_12229.complexCGF Y μ 0 = 0 := by
    simp [OMA.S_arxiv_2302_12229.complexCGF, hmgf0]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    sub_zero, pow_zero, iteratedDeriv_zero, hz0, one_smul] at hsum
  have e : ∀ n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • z ^ (n + 1) •
      iteratedDeriv (n + 1) (OMA.S_arxiv_2302_12229.complexCGF Y μ) 0 =
      iteratedDeriv (n + 1) (OMA.S_arxiv_2302_12229.complexCGF Y μ) 0 /
        ((n + 1).factorial : ℂ) * z ^ (n + 1) := by
    intro n
    simp only [smul_eq_mul]
    rw [div_eq_inv_mul]
    ring
  simp only [e] at hsum
  exact hsum

end OMA.P_arxiv_2302_12229

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_12229.main :=
  OMA.P_arxiv_2302_12229.solution_main
