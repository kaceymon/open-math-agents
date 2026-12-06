import OMAStatements.S_arxiv_1803_10224
import Mathlib

open Filter Asymptotics
open scoped Topology

open Filter Asymptotics
open scoped Topology

namespace OMA.P_arxiv_1803_10224

lemma exists_sqrt (z : ℂ) : ∃ w : ℂ, w ^ 2 = z ∧ 0 ≤ w.re := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
  by_cases h : 0 ≤ w.re
  · exact ⟨w, hw, h⟩
  · refine ⟨-w, by rw [neg_sq]; exact hw, ?_⟩
    simp only [Complex.neg_re]
    linarith

noncomputable def csq (z : ℂ) : ℂ := Classical.choose (exists_sqrt z)

lemma csq_sq (z : ℂ) : csq z ^ 2 = z := (Classical.choose_spec (exists_sqrt z)).1

lemma csq_re (z : ℂ) : 0 ≤ (csq z).re := (Classical.choose_spec (exists_sqrt z)).2

lemma one_add_ne (w : ℂ) (h : 0 ≤ w.re) : 1 + w ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h1
  linarith

lemma norm_one_add_ge (w : ℂ) (h : 0 ≤ w.re) : 1 ≤ ‖1 + w‖ := by
  have h1 : (1 + w).re = 1 + w.re := by simp
  calc (1:ℝ) ≤ (1 + w).re := by rw [h1]; linarith
    _ ≤ |(1 + w).re| := le_abs_self _
    _ ≤ ‖1 + w‖ := Complex.abs_re_le_norm _

lemma sqrt_bound (e w : ℂ) (hw : w ^ 2 = 1 - e) (hre : 0 ≤ w.re) :
    ‖(1 - w) / 2 - e / 4‖ ≤ ‖e‖ ^ 2 / 4 := by
  have h1 := one_add_ne w hre
  have h2 := norm_one_add_ge w hre
  have key : (1 - w) / 2 - e / 4 = e ^ 2 / (4 * (1 + w) ^ 2) := by
    have he : e = 1 - w ^ 2 := by rw [hw]; ring
    subst he
    field_simp
    ring
  rw [key, norm_div, norm_mul, norm_pow, norm_pow]
  have h4 : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [h4]
  apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
  nlinarith

lemma pt_bound (d q a : ℂ) (M : ℝ) (hd : d ≠ 0) (hq : q ≠ 0) (ha : ‖a‖ ≤ M)
    (hqM : ‖q‖ * M ≤ 1 / 2) (j : ℂ) (hj : j = d * (q⁻¹ + a)) :
    j ≠ 0 ∧ ‖(1 - csq (1 - d / j)) / 2 - q / 4‖ ≤ (1 + M) * ‖q‖ ^ 2 := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg a) ha
  have hqa : ‖q * a‖ ≤ 1 / 2 := by
    rw [norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left ha (norm_nonneg q)]
  have h1 := norm_sub_le (1 + q * a) (q * a)
  rw [show (1 + q * a) - q * a = (1:ℂ) by ring, norm_one] at h1
  have hB : 1 / 2 ≤ ‖1 + q * a‖ := by linarith
  have hB0 : 1 + q * a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hB
    linarith
  have hj' : j = d * (1 + q * a) / q := by rw [hj]; field_simp
  have hj0 : j ≠ 0 := by rw [hj']; exact div_ne_zero (mul_ne_zero hd hB0) hq
  refine ⟨hj0, ?_⟩
  have hε : d / j = q / (1 + q * a) := by rw [hj']; field_simp
  have key := sqrt_bound (d / j) (csq (1 - d / j)) (csq_sq _) (csq_re _)
  have hqn : 0 ≤ ‖q‖ := norm_nonneg q
  have hεn : ‖d / j‖ ≤ 2 * ‖q‖ := by
    rw [hε, norm_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hdiff : d / j - q = -(q ^ 2 * a) / (1 + q * a) := by
    rw [hε]; field_simp; ring
  have hdn : ‖d / j - q‖ ≤ 2 * M * ‖q‖ ^ 2 := by
    rw [hdiff, norm_div, norm_neg, norm_mul, norm_pow, div_le_iff₀ (by linarith)]
    have hq2 : 0 ≤ ‖q‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ha hq2, mul_le_mul_of_nonneg_left hB (mul_nonneg hq2 hM0)]
  have hsplit : (1 - csq (1 - d / j)) / 2 - q / 4
      = ((1 - csq (1 - d / j)) / 2 - d / j / 4) + (d / j - q) / 4 := by ring
  rw [hsplit]
  have hn4 : ‖(d / j - q) / 4‖ = ‖d / j - q‖ / 4 := by
    rw [norm_div]; norm_num
  have hsq : ‖d / j‖ ^ 2 ≤ (2 * ‖q‖) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hεn 2
  calc ‖((1 - csq (1 - d / j)) / 2 - d / j / 4) + (d / j - q) / 4‖
      ≤ ‖(1 - csq (1 - d / j)) / 2 - d / j / 4‖ + ‖(d / j - q) / 4‖ := norm_add_le _ _
    _ ≤ ‖d / j‖ ^ 2 / 4 + ‖d / j - q‖ / 4 := by rw [hn4]; linarith
    _ ≤ (1 + M) * ‖q‖ ^ 2 := by nlinarith

lemma pt_alg (j d : ℂ) (hj0 : j ≠ 0) :
    (csq j * csq (1 - d / j)) ^ 2 = j - d ∧ csq j ^ 2 = j ∧
      (1 - csq (1 - d / j)) / 2 - 1 ≠ 0 ∧ csq j * csq (1 - d / j) + csq j ≠ 0 ∧
      (1 - csq (1 - d / j)) / 2 / ((1 - csq (1 - d / j)) / 2 - 1)
        = (csq j * csq (1 - d / j) - csq j) / (csq j * csq (1 - d / j) + csq j) := by
  have hs : csq j ^ 2 = j := csq_sq j
  have hw : csq (1 - d / j) ^ 2 = 1 - d / j := csq_sq _
  have h1w : 1 + csq (1 - d / j) ≠ 0 := one_add_ne _ (csq_re _)
  generalize csq j = s at hs ⊢
  generalize csq (1 - d / j) = w at hw h1w ⊢
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    apply hj0
    rw [← hs]
    ring
  have h3 : (1 - w) / 2 - 1 ≠ 0 := by
    intro h
    apply h1w
    linear_combination -2 * h
  have h4 : s * w + s ≠ 0 := by
    rw [show s * w + s = s * (1 + w) by ring]
    exact mul_ne_zero hs0 h1w
  refine ⟨?_, hs, h3, h4, ?_⟩
  · rw [mul_pow, hs, hw]
    field_simp
  · rw [div_eq_div_iff h3 h4]
    ring

lemma pt_unique (j d y r s : ℂ) (hj0 : j ≠ 0) (e1 : r ^ 2 = j - d) (e2 : s ^ 2 = j)
    (e3 : y - 1 ≠ 0) (e4 : r + s ≠ 0) (e5 : y / (y - 1) = (r - s) / (r + s))
    (hy : ‖y‖ < 1 / 2) : y = (1 - csq (1 - d / j)) / 2 := by
  rw [div_eq_div_iff e3 e4] at e5
  have hyr : 2 * y * s = s - r := by linear_combination e5
  have hw : csq (1 - d / j) ^ 2 = 1 - d / j := csq_sq _
  have hwre : 0 ≤ (csq (1 - d / j)).re := csq_re _
  generalize csq (1 - d / j) = w at hw hwre ⊢
  have hmul : (1 - 2 * y) ^ 2 * j = j - d := by
    linear_combination (-(1 - 2 * y) ^ 2) * e2 + e1 + (-((1 - 2 * y) * s + r)) * hyr
  have hsq : (1 - 2 * y) ^ 2 = w ^ 2 := by
    rw [hw]
    calc (1 - 2 * y) ^ 2 = (1 - 2 * y) ^ 2 * j / j := by field_simp
      _ = (j - d) / j := by rw [hmul]
      _ = 1 - d / j := by rw [sub_div, div_self hj0]
  have hprod : (1 - 2 * y - w) * (1 - 2 * y + w) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hprod with h | h
  · linear_combination (-1 / 2) * h
  · exfalso
    have h2 : 2 * y = 1 + w := by linear_combination -h
    have h3 := congrArg Complex.re h2
    simp at h3
    have h5 := Complex.abs_re_le_norm y
    have h6 := le_abs_self y.re
    linarith

theorem solution_main : type_of% @OMA.S_arxiv_1803_10224.main := by
  intro j A d hd hA hj
  set M : ℝ := ‖A 0‖ + 1 with hMdef
  have hM : 0 < M := by positivity
  have hAev : ∀ᶠ q in 𝓝 (0:ℂ), ‖A q‖ ≤ M := by
    have h := hA.norm.eventually (gt_mem_nhds (show ‖A 0‖ < M by linarith))
    exact h.mono fun q hq => hq.le
  have hqev : ∀ᶠ q in 𝓝 (0:ℂ), ‖q‖ * M ≤ 1 / 2 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show (0:ℝ) < 1 / (2 * M) by positivity)]
      with q hq
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hq
    linarith
  have hev : ∀ᶠ q in 𝓝[≠] (0:ℂ),
      q ≠ 0 ∧ ‖A q‖ ≤ M ∧ ‖q‖ * M ≤ 1 / 2 ∧ j q = d * (q⁻¹ + A q) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hAev,
      nhdsWithin_le_nhds hqev, hj] with q hq h1 h2 h3
    exact ⟨hq, h1, h2, h3⟩
  refine ⟨fun q => (1 - csq (1 - d / j q)) / 2,
    fun q => csq (j q) * csq (1 - d / j q), fun q => csq (j q), ?_, ?_, ?_⟩
  · apply IsBigO.of_bound (1 + M)
    filter_upwards [hev] with q hq
    obtain ⟨hq0, h1, h2, h3⟩ := hq
    have := (pt_bound d q (A q) M hd hq0 h1 h2 (j q) h3).2
    rw [norm_pow]
    exact this
  · filter_upwards [hev] with q hq
    obtain ⟨hq0, h1, h2, h3⟩ := hq
    exact pt_alg (j q) d (pt_bound d q (A q) M hd hq0 h1 h2 (j q) h3).1
  · intro y r' s' hy hev'
    have hy' : ∀ᶠ q in 𝓝[≠] (0:ℂ), ‖y q‖ < 1 / 2 := by
      filter_upwards [hy (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1 / 2))]
        with q hq
      simpa [mem_ball_zero_iff] using hq
    filter_upwards [hev, hev', hy'] with q hq he hyq
    obtain ⟨hq0, h1, h2, h3⟩ := hq
    obtain ⟨e1, e2, e3, e4, e5⟩ := he
    exact pt_unique (j q) d (y q) (r' q) (s' q)
      (pt_bound d q (A q) M hd hq0 h1 h2 (j q) h3).1 e1 e2 e3 e4 e5 hyq

end OMA.P_arxiv_1803_10224

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10224.main :=
  OMA.P_arxiv_1803_10224.solution_main
