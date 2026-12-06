import OMAStatements.S_arxiv_2111_02285
import Mathlib

namespace OMA.P_arxiv_2111_02285

open Filter Set OMA.S_arxiv_2111_02285
open scoped Topology

lemma ratio_bound {l R : ℝ} (hR : 0 < R) (hl : 2 * R ≤ l) {s : ℂ} (hs : ‖s‖ < R) :
    s + (l : ℂ) ≠ 0 ∧ ‖(l : ℂ) / (s + (l : ℂ))‖ ≤ 2 := by
  have hl0 : 0 < l := by linarith
  have h1 : ‖(l : ℂ)‖ - ‖-s‖ ≤ ‖(l : ℂ) - -s‖ := norm_sub_norm_le _ _
  rw [norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_of_nonneg hl0.le, add_comm] at h1
  have h2 : l / 2 ≤ ‖s + (l : ℂ)‖ := by linarith
  have h3 : 0 < ‖s + (l : ℂ)‖ := by linarith
  refine ⟨norm_pos_iff.1 h3, ?_⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl0.le, div_le_iff₀ h3]
  linarith

lemma ratio_bound_re {l : ℝ} (hl : 0 < l) {s : ℂ} (hs : 0 < s.re) :
    s + (l : ℂ) ≠ 0 ∧ ‖(l : ℂ) / (s + (l : ℂ))‖ ≤ 1 := by
  have h1 : (s + (l : ℂ)).re ≤ ‖s + (l : ℂ)‖ := Complex.re_le_norm _
  have h2 : (s + (l : ℂ)).re = s.re + l := by simp
  have h3 : 0 < ‖s + (l : ℂ)‖ := by linarith
  refine ⟨norm_pos_iff.1 h3, ?_⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le, div_le_iff₀ h3]
  linarith

lemma norm_term {I : Type*} (eigenvalue : ℕ → ℝ) (a : I → ℕ → ℝ) (k : I) (n : ℕ) (s : ℂ) :
    ‖spectralTerm eigenvalue a k n s‖ =
      ‖a k n‖ * ‖(eigenvalue n : ℂ) / (s + (eigenvalue n : ℂ))‖ := by
  rw [spectralTerm, norm_mul, Complex.norm_real]

lemma eventually_large (eigenvalue : ℕ → ℝ) (he : Tendsto eigenvalue atTop atTop) (R : ℝ) :
    ∃ N0 : ℕ, ∀ n, N0 ≤ n → 2 * R ≤ eigenvalue n :=
  eventually_atTop.1 (tendsto_atTop.1 he (2 * R))

lemma term_bound {I : Type*} (eigenvalue : ℕ → ℝ) (a : I → ℕ → ℝ) (k : I) {R : ℝ} (hR : 0 < R)
    {N0 : ℕ} (hN0 : ∀ n, N0 ≤ n → 2 * R ≤ eigenvalue n) {s : ℂ} (hs : ‖s‖ < R) (i : ℕ) :
    ‖spectralTerm eigenvalue a k (i + N0) s‖ ≤ 2 * ‖a k (i + N0)‖ := by
  rw [norm_term]
  have := (ratio_bound hR (hN0 (i + N0) (by omega)) hs).2
  nlinarith [norm_nonneg (a k (i + N0))]

lemma summable_at {I : Type*} (eigenvalue : ℕ → ℝ) (a : I → ℕ → ℝ) (k : I)
    (ha : Summable (fun n => ‖a k n‖)) {R : ℝ} (hR : 0 < R)
    {N0 : ℕ} (hN0 : ∀ n, N0 ≤ n → 2 * R ≤ eigenvalue n) {s : ℂ} (hs : ‖s‖ < R) :
    Summable (fun n => spectralTerm eigenvalue a k n s) := by
  rw [← summable_nat_add_iff N0]
  exact Summable.of_norm_bounded (((summable_nat_add_iff N0).2 ha).mul_left 2)
    (term_bound eigenvalue a k hR hN0 hs)

lemma term_diffAt {I : Type*} (eigenvalue : ℕ → ℝ) (a : I → ℕ → ℝ) (k : I) (n : ℕ) {s : ℂ}
    (hs : s + (eigenvalue n : ℂ) ≠ 0) :
    DifferentiableAt ℂ (fun s => spectralTerm eigenvalue a k n s) s := by
  unfold spectralTerm
  exact (differentiableAt_const _).mul
    ((differentiableAt_const _).div (differentiableAt_id.add (differentiableAt_const _)) hs)

lemma diffAt {I : Type*} (eigenvalue : ℕ → ℝ) (a : I → ℕ → ℝ) (k : I)
    (he : Tendsto eigenvalue atTop atTop) (ha : Summable (fun n => ‖a k n‖))
    {s0 : ℂ} (hs0 : s0 ∈ poleFree eigenvalue) :
    DifferentiableAt ℂ (fun s => ∑' n, spectralTerm eigenvalue a k n s) s0 := by
  set R : ℝ := ‖s0‖ + 1 with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨N0, hN0⟩ := eventually_large eigenvalue he R
  have hball : Metric.ball (0 : ℂ) R ∈ 𝓝 s0 :=
    Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith)
  have htail : DifferentiableOn ℂ
      (fun s => ∑' i, spectralTerm eigenvalue a k (i + N0) s) (Metric.ball (0 : ℂ) R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (((summable_nat_add_iff N0).2 ha).mul_left 2) ?_ Metric.isOpen_ball ?_
    · intro i w hw
      rw [mem_ball_zero_iff] at hw
      exact (term_diffAt eigenvalue a k (i + N0)
        (ratio_bound hR (hN0 (i + N0) (by omega)) hw).1).differentiableWithinAt
    · intro i w hw
      rw [mem_ball_zero_iff] at hw
      exact term_bound eigenvalue a k hR hN0 hw i
  have hfin : DifferentiableAt ℂ
      (fun s => ∑ n ∈ Finset.range N0, spectralTerm eigenvalue a k n s) s0 := by
    apply DifferentiableAt.fun_sum
    intro n _
    apply term_diffAt
    intro h
    apply hs0
    refine ⟨n, ?_⟩
    simp only
    linear_combination -h
  have heq : (fun s => ∑' n, spectralTerm eigenvalue a k n s) =ᶠ[𝓝 s0]
      (fun s => (∑ n ∈ Finset.range N0, spectralTerm eigenvalue a k n s) +
        ∑' i, spectralTerm eigenvalue a k (i + N0) s) := by
    filter_upwards [hball] with s hs
    rw [mem_ball_zero_iff] at hs
    exact ((summable_at eigenvalue a k ha hR hN0 hs).sum_add_tsum_nat_add N0).symm
  exact (hfin.add (htail.differentiableAt hball)).congr_of_eventuallyEq heq

theorem solution_main : type_of% @OMA.S_arxiv_2111_02285.main := by
  intro I _ eigenvalue a left right hpos he hlr ha hsum
  refine ⟨?_, ?_, ?_⟩
  · intro k R hR
    obtain ⟨N0, hN0⟩ := eventually_large eigenvalue he R
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht := tendsto_sum_nat_add (fun n => ‖a k n‖)
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
    filter_upwards [hev, eventually_ge_atTop N0] with N hN hNN s hs
    have hs' : ‖s‖ < R := by
      have := hs.1
      rwa [mem_ball_zero_iff] at this
    have hN1 : ∀ n, N ≤ n → 2 * R ≤ eigenvalue n := fun n hn => hN0 n (le_trans hNN hn)
    have hsm := summable_at eigenvalue a k (ha k) hR hN1 hs'
    rw [dist_eq_norm, ← hsm.sum_add_tsum_nat_add N, add_sub_cancel_left]
    have hg : Summable (fun i => 2 * ‖a k (i + N)‖) := ((summable_nat_add_iff N).2 (ha k)).mul_left 2
    calc ‖∑' i, spectralTerm eigenvalue a k (i + N) s‖
        ≤ ∑' i, 2 * ‖a k (i + N)‖ :=
          tsum_of_norm_bounded hg.hasSum (term_bound eigenvalue a k hR hN1 hs')
      _ = 2 * ∑' i, ‖a k (i + N)‖ := tsum_mul_left
      _ < ε := by linarith
  · intro k s hs
    exact (diffAt eigenvalue a k he (ha k) hs).differentiableWithinAt
  · have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hsub : {s : ℂ | 0 < s.re} ⊆ poleFree eigenvalue := by
      intro s hs hmem
      obtain ⟨n, hn⟩ := hmem
      have h1 : s.re = -eigenvalue n := by
        rw [← hn]
        simp
      have := hpos n
      have hs : 0 < s.re := hs
      linarith
    have hexp : ∀ (l : ℝ), 0 ≤ l → ∀ s : ℂ, 0 < s.re → ‖Complex.exp (-(l : ℂ) * s)‖ ≤ 1 := by
      intro l hl s hs
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have : (-(l : ℂ) * s).re = -(l * s.re) := by simp
      rw [this]
      have := mul_nonneg hl hs.le
      linarith
    apply DifferentiableOn.analyticOnNhd _ hU
    refine Complex.differentiableOn_tsum_of_summable_norm (hsum.mul_left 2) ?_ hU ?_
    · intro k s hs
      apply DifferentiableAt.differentiableWithinAt
      refine DifferentiableAt.mul ?_ (diffAt eigenvalue a k he (ha k) (hsub hs))
      fun_prop
    · intro k s hs
      have hs' : 0 < s.re := hs
      have hF : ‖∑' n, spectralTerm eigenvalue a k n s‖ ≤ ∑' n, ‖a k n‖ := by
        refine tsum_of_norm_bounded (ha k).hasSum ?_
        intro n
        rw [norm_term]
        have := (ratio_bound_re (hpos n) hs').2
        nlinarith [norm_nonneg (a k n)]
      have hE : ‖Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)‖ ≤ 2 := by
        have := norm_sub_le (Complex.exp (-(left k : ℂ) * s)) (Complex.exp (-(right k : ℂ) * s))
        linarith [hexp _ (hlr k).1 s hs', hexp _ (hlr k).2 s hs']
      rw [norm_mul]
      have h0 : 0 ≤ ‖∑' n, spectralTerm eigenvalue a k n s‖ := norm_nonneg _
      have h0' : 0 ≤ ‖Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)‖ :=
        norm_nonneg _
      nlinarith

end OMA.P_arxiv_2111_02285

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_02285.main :=
  OMA.P_arxiv_2111_02285.solution_main
