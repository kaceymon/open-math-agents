import OMAStatements.S_arxiv_2403_01531
import Mathlib

namespace OMA.P_arxiv_2403_01531

open OMA.S_arxiv_2403_01531

/-- Membership in a star sphere bounds the shifted horizontal coordinate. -/
lemma shift_bound (k : ℤ) (p : ℝ × ℝ × ℝ × ℝ) (hp : p ∈ starSphere k) :
    (p.1 + 2 * (k : ℝ)) ^ 2 + p.2.1 ^ 2 + p.2.2.2 ≤ 1 := by
  obtain ⟨ht, h⟩ := hp
  set u := (p.1 + 2 * (k : ℝ)) ^ 2 + p.2.1 ^ 2 + p.2.2.2 with hu
  have hu0 : 0 ≤ u := by positivity
  nlinarith [sq_nonneg (p.2.2.1 - 4 * (k : ℝ) * p.2.1)]

lemma abs_bound (k : ℤ) (p : ℝ × ℝ × ℝ × ℝ) (hp : p ∈ starSphere k) :
    -1 ≤ p.1 + 2 * (k : ℝ) ∧ p.1 + 2 * (k : ℝ) ≤ 1 := by
  have h := shift_bound k p hp
  have ht := hp.1
  have hsq : (p.1 + 2 * (k : ℝ)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2.1]
  constructor <;> nlinarith [sq_nonneg (p.1 + 2 * (k : ℝ) + 1),
    sq_nonneg (p.1 + 2 * (k : ℝ) - 1)]

theorem solution_main : type_of% @OMA.S_arxiv_2403_01531.main := by
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [Set.disjoint_left]
    intro p hp0 hpk
    have h0 := abs_bound 0 p hp0
    have h1 := abs_bound k p hpk
    simp only [Int.cast_zero, mul_zero, add_zero] at h0
    have hk' : (2 : ℝ) ≤ |(k : ℝ)| := by
      have : ((2 : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast hk
      simpa [Int.cast_abs] using this
    rcases le_abs'.mp hk' with h | h <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp0, hp1⟩
      have h0 := abs_bound 0 p hp0
      have h1 := abs_bound 1 p hp1
      simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_one, mul_one] at h0 h1
      have ha : p.1 = -1 := by linarith [h0.1, h1.2]
      have hb0 := shift_bound 0 p hp0
      simp only [Int.cast_zero, mul_zero, add_zero] at hb0
      rw [ha] at hb0
      have ht := hp0.1
      have hb : p.2.1 = 0 := by nlinarith [sq_nonneg p.2.1]
      have htt : p.2.2.2 = 0 := by nlinarith [sq_nonneg p.2.1]
      have hc := hp0.2
      simp only [Int.cast_zero, mul_zero, add_zero, zero_mul, sub_zero] at hc
      rw [ha, hb, htt] at hc
      have hc' : p.2.2.1 = 0 := by nlinarith [sq_nonneg p.2.2.1]
      obtain ⟨a, b, c, t⟩ := p
      simp only at ha hb htt hc'
      subst ha hb htt hc'
      rfl
    · rintro rfl
      refine ⟨⟨le_refl _, ?_⟩, ⟨le_refl _, ?_⟩⟩ <;> norm_num

end OMA.P_arxiv_2403_01531

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main :=
  OMA.P_arxiv_2403_01531.solution_main
