import OMAStatements.S_arxiv_1811_05300
import Mathlib

namespace OMA.P_arxiv_1811_05300

open OMA.S_arxiv_1811_05300

lemma freq_ge_one (n : ℕ) : 1 ≤ frequency n := by
  unfold frequency
  have h1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
  have h2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  nlinarith

lemma freq_ge_n (n : ℕ) : (n : ℝ) ≤ frequency n := by
  unfold frequency
  have h1 : (n : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * n + 1)
  have h2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

lemma freq_le (n : ℕ) : frequency n ≤ 4 * ((n : ℝ) + 1) := by
  unfold frequency
  have h1 : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [h1]
  have h2 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [Real.pi_pos]

lemma summable_bound (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * frequency n ^ 2) / 2 * frequency n) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-c) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have hA : Summable (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
  have hB : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hs : Summable (fun n : ℕ => 2 * ((n : ℝ) ^ 1 * r ^ n) + 2 * r ^ n) :=
    (hA.mul_left 2).add (hB.mul_left 2)
  refine hs.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · have := freq_ge_one n
    positivity
  · have hf1 := freq_ge_one n
    have hfn := freq_ge_n n
    have hfl := freq_le n
    have he : Real.exp (-c * frequency n ^ 2) ≤ r ^ n := by
      rw [hr, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have : (n : ℝ) ≤ frequency n ^ 2 := by nlinarith
      nlinarith
    have hep : 0 ≤ Real.exp (-c * frequency n ^ 2) := (Real.exp_pos _).le
    have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
    have : Real.exp (-c * frequency n ^ 2) / 2 * frequency n ≤ r ^ n / 2 * (4 * ((n : ℝ) + 1)) := by
      apply mul_le_mul (by linarith) hfl (by linarith) (by positivity)
    calc Real.exp (-c * frequency n ^ 2) / 2 * frequency n
        ≤ r ^ n / 2 * (4 * ((n : ℝ) + 1)) := this
      _ = 2 * ((n : ℝ) ^ 1 * r ^ n) + 2 * r ^ n := by ring

lemma summable_weight (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) :
    Summable (fun n : ℕ => heatWeight δ t n * frequency n) := by
  have := summable_bound (t * δ) (mul_pos ht hδ)
  simpa [heatWeight] using this

lemma weight_nonneg (δ t : ℝ) (n : ℕ) : 0 ≤ heatWeight δ t n := by
  unfold heatWeight; positivity

lemma summable_weight0 (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) :
    Summable (fun n : ℕ => heatWeight δ t n) := by
  refine (summable_weight δ t hδ ht).of_nonneg_of_le (fun n => weight_nonneg δ t n) (fun n => ?_)
  have := freq_ge_one n
  have := weight_nonneg δ t n
  nlinarith

lemma key (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    (trig trig' : ℝ → ℝ) (hd : ∀ u, HasDerivAt trig (trig' u) u)
    (hb : ∀ u, |trig' u| ≤ 1) (hb0 : ∀ u, |trig u| ≤ 1) (x : ℝ) :
    HasDerivAt (fun z => ∑' n, heatWeight δ t n * a n * trig (frequency n * z))
      (∑' n, heatWeight δ t n * a n * (trig' (frequency n * x) * frequency n)) x := by
  refine hasDerivAt_tsum (𝕜 := ℝ) (F := ℝ) (y₀ := (0 : ℝ))
    (g := fun n z => heatWeight δ t n * a n * trig (frequency n * z))
    (g' := fun n z => heatWeight δ t n * a n * (trig' (frequency n * z) * frequency n))
    (summable_weight δ t hδ ht) ?_ ?_ ?_ x
  · intro n y
    have h := (hd (frequency n * y)).comp y ((hasDerivAt_id y).const_mul (frequency n))
    simp only [mul_one] at h
    exact h.const_mul _
  · intro n y
    have hw := weight_nonneg δ t n
    have hf := freq_ge_one n
    show ‖heatWeight δ t n * a n * (trig' (frequency n * y) * frequency n)‖ ≤
      heatWeight δ t n * frequency n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ frequency n)]
    have h1 := ha n
    have h2 := hb (frequency n * y)
    have h3 : |a n| * |trig' (frequency n * y)| ≤ 1 := by
      have := abs_nonneg (a n)
      have := abs_nonneg (trig' (frequency n * y))
      nlinarith
    have h4 : 0 ≤ |a n| * |trig' (frequency n * y)| := by positivity
    calc heatWeight δ t n * |a n| * (|trig' (frequency n * y)| * frequency n)
        = heatWeight δ t n * frequency n * (|a n| * |trig' (frequency n * y)|) := by ring
      _ ≤ heatWeight δ t n * frequency n * 1 := by
          apply mul_le_mul_of_nonneg_left h3; nlinarith
      _ = heatWeight δ t n * frequency n := by ring
  · show Summable fun n => heatWeight δ t n * a n * trig (frequency n * 0)
    refine Summable.of_norm_bounded (summable_weight0 δ t hδ ht) (fun n => ?_)
    have hw := weight_nonneg δ t n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw]
    have h1 := ha n
    have h2 := hb0 (frequency n * 0)
    have h3 : |a n| * |trig (frequency n * 0)| ≤ 1 := by
      have := abs_nonneg (a n)
      have := abs_nonneg (trig (frequency n * 0))
      nlinarith
    calc heatWeight δ t n * |a n| * |trig (frequency n * 0)|
        = heatWeight δ t n * (|a n| * |trig (frequency n * 0)|) := by ring
      _ ≤ heatWeight δ t n * 1 := mul_le_mul_of_nonneg_left h3 hw
      _ = heatWeight δ t n := by ring

lemma sin_d (u : ℝ) : HasDerivAt Real.sin (Real.cos u) u := Real.hasDerivAt_sin u
lemma cos_d (u : ℝ) : HasDerivAt Real.cos (-Real.sin u) u := Real.hasDerivAt_cos u

lemma abs_neg_sin_le (u : ℝ) : |-Real.sin u| ≤ 1 := by
  rw [abs_neg]; exact Real.abs_sin_le_one u

theorem solution_main : type_of% @OMA.S_arxiv_1811_05300.main := by
  intro δ t x y hδ ht _ _
  -- kernel in first variable
  have e1 : ∀ (trig : ℝ → ℝ), (fun z => kernel trig δ t z y) =
      (fun z => ∑' n, heatWeight δ t n * trig (frequency n * y) * trig (frequency n * z)) := by
    intro trig; funext z; unfold kernel
    exact tsum_congr (fun n => by ring)
  have e2 : ∀ (trig : ℝ → ℝ), (fun z => kernel trig δ t x z) =
      (fun z => ∑' n, heatWeight δ t n * trig (frequency n * x) * trig (frequency n * z)) := by
    intro trig; funext z; rfl
  have Ss := key δ t hδ ht (fun n => Real.sin (frequency n * y)) (fun n => Real.abs_sin_le_one _)
    Real.sin Real.cos sin_d Real.abs_cos_le_one Real.abs_sin_le_one x
  have Cc := key δ t hδ ht (fun n => Real.cos (frequency n * x)) (fun n => Real.abs_cos_le_one _)
    Real.cos (fun u => -Real.sin u) cos_d abs_neg_sin_le Real.abs_cos_le_one y
  have Cs := key δ t hδ ht (fun n => Real.cos (frequency n * y)) (fun n => Real.abs_cos_le_one _)
    Real.cos (fun u => -Real.sin u) cos_d abs_neg_sin_le Real.abs_cos_le_one x
  have Sc := key δ t hδ ht (fun n => Real.sin (frequency n * x)) (fun n => Real.abs_sin_le_one _)
    Real.sin Real.cos sin_d Real.abs_cos_le_one Real.abs_sin_le_one y
  refine ⟨?_, ?_⟩
  · rw [e1, e2, Ss.deriv, Cc.deriv, ← tsum_neg]
    exact tsum_congr (fun n => by ring)
  · rw [e1, e2, Cs.deriv, Sc.deriv, ← tsum_neg]
    exact tsum_congr (fun n => by ring)

end OMA.P_arxiv_1811_05300

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05300.main :=
  OMA.P_arxiv_1811_05300.solution_main
