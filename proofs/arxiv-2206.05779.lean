import OMAStatements.S_arxiv_2206_05779
import Mathlib

namespace OMA.P_arxiv_2206_05779

open OMA.S_arxiv_2206_05779

theorem approx_dyad (t : ℝ) (n : ℕ) :
    dist (dyadValue (⌊t * 2 ^ n⌋, n)) t < error n := by
  unfold dyadValue error
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Int.floor_le (t * 2 ^ n)
  have h2 := Int.lt_floor_add_one (t * 2 ^ n)
  have e : ((⌊t * 2 ^ n⌋ : ℤ) : ℝ) / 2 ^ n - t = (((⌊t * 2 ^ n⌋ : ℤ) : ℝ) - t * 2 ^ n) / 2 ^ n := by
    field_simp
  have e2 : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by
    rw [← mul_pow]; norm_num
  simp only []
  rw [Real.dist_eq, e, abs_div, abs_of_pos hp, div_lt_iff₀ hp, e2, abs_lt]
  constructor <;> linarith

theorem approx_point {k : ℕ} (y : Fin k → ℝ) (n : ℕ) :
    ∃ q : Fin k → Dyad, dist (value q) y < error n := by
  refine ⟨fun i => (⌊y i * 2 ^ n⌋, n), ?_⟩
  have he : (0 : ℝ) < error n := by unfold error; positivity
  rw [dist_pi_lt_iff he]
  intro i
  exact approx_dyad (y i) n

theorem oracle_exists {k : ℕ} (y : Fin k → ℝ) :
    ∃ O : ℕ → Fin k → Dyad, IsOracle y O := by
  choose g hg using approx_point y
  exact ⟨g, hg⟩

theorem solution_main : type_of% @OMA.S_arxiv_2206_05779.main := by
  intro k S f run hfinite hcorrect
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 : ℝ) / 2 < 1)
  obtain ⟨O, hO⟩ := oracle_exists x.val
  obtain ⟨q, hq, hqd⟩ := hcorrect x O hO n
  obtain ⟨N, hN⟩ := hfinite n O q hq
  have hev : ∀ᶠ y : S in nhds x, ∀ j ∈ Finset.range N,
      dist (value (O j)) y.val < error j := by
    rw [Filter.eventually_all_finset]
    intro j _
    have hc : ContinuousAt (fun y : S => dist (value (O j)) (y : Fin k → ℝ)) x :=
      (continuous_const.dist continuous_subtype_val).continuousAt
    exact hc.eventually_lt continuousAt_const (hO j)
  filter_upwards [hev] with y hy
  obtain ⟨P, hP⟩ := oracle_exists y.val
  let O' : ℕ → Fin k → Dyad := fun j => if j < N then O j else P j
  have hO' : IsOracle y.val O' := by
    intro j
    by_cases hj : j < N
    · simp only [O', if_pos hj]
      exact hy j (Finset.mem_range.mpr hj)
    · simp only [O', if_neg hj]
      exact hP j
  have hrun : run n O' = some q := hN O' (fun j hj => by simp [O', hj])
  obtain ⟨q', hq', hqd'⟩ := hcorrect y O' hO' n
  rw [hrun] at hq'
  cases hq'
  have he : error n < ε / 2 := hn
  calc dist (f y) (f x) ≤ dist (f y) (value q) + dist (value q) (f x) := dist_triangle _ _ _
    _ < error n + error n := by rw [dist_comm] at hqd'; exact add_lt_add hqd' hqd
    _ < ε := by linarith

end OMA.P_arxiv_2206_05779

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779.main :=
  OMA.P_arxiv_2206_05779.solution_main
