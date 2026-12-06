import OMAStatements.S_arxiv_2007_15160
import Mathlib

open Filter Asymptotics

namespace OMA.P_arxiv_2007_15160

open OMA.S_arxiv_2007_15160

lemma count_bound (a σ : ℝ) (ha : 0 < a) (hσ : 0 < σ) :
    |countFamily a σ - σ / a| ≤ 1 := by
  have hx : 0 < σ / a := div_pos hσ ha
  have hset : {n : ℕ | 0 < n ∧ (n : ℝ) * a < σ} = ↑(Finset.Ioo 0 ⌈σ / a⌉₊) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.coe_Ioo, Set.mem_Ioo]
    rw [Nat.lt_ceil, lt_div_iff₀ ha]
  have hc1 : 1 ≤ ⌈σ / a⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hcount : countFamily a σ = (⌈σ / a⌉₊ : ℝ) - 1 := by
    unfold countFamily
    rw [hset, Set.ncard_coe_finset, Nat.card_Ioo, Nat.sub_zero, Nat.cast_sub hc1]
    simp
  rw [hcount, abs_le]
  have h1 := Nat.le_ceil (σ / a)
  have h2 := Nat.ceil_lt_add_one hx.le
  constructor <;> linarith

lemma cornerSine_pos (q m : ℕ) (hq : 1 ≤ q) (hm : m < q / 2) : 0 < cornerSine q m := by
  unfold cornerSine
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h2m : 2 * m + 1 ≤ q := by omega
  have h2m' : (2 * (m : ℝ) + 1) ≤ q := by exact_mod_cast h2m
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have : (2 * (m : ℝ) + 1) * (Real.pi / (2 * (q : ℝ))) ≤ q * (Real.pi / (2 * q)) :=
      mul_le_mul_of_nonneg_right h2m' (by positivity)
    have h3 : (q : ℝ) * (Real.pi / (2 * q)) = Real.pi / 2 := by field_simp
    linarith [Real.pi_pos]

lemma rewrite_term (M σ s : ℝ) (hM : 0 < M) (hs : 0 < s) :
    M * σ / (Real.pi * s) = σ / (Real.pi * s / M) := by
  have := Real.pi_pos
  field_simp

lemma sum_bound (k q : ℕ) (hq : 1 ≤ q) (hk : k = q / 2) (M σ : ℝ) (hM : 0 < M) (hσ : 0 < σ) :
    |∑ m ∈ Finset.range k, countFamily (Real.pi * cornerSine q m / M) σ -
      ∑ m ∈ Finset.range k, M * σ / (Real.pi * cornerSine q m)| ≤ k := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ m ∈ Finset.range k, (countFamily (Real.pi * cornerSine q m / M) σ -
          M * σ / (Real.pi * cornerSine q m))|
      ≤ ∑ m ∈ Finset.range k, |countFamily (Real.pi * cornerSine q m / M) σ -
          M * σ / (Real.pi * cornerSine q m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range k, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.mem_range] at hm
        have hs := cornerSine_pos q m hq (hk ▸ hm)
        rw [rewrite_term M σ _ hM hs]
        exact count_bound _ σ (by have := Real.pi_pos; positivity) hσ
    _ = k := by simp

theorem solution_main : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r hq hr _ M hM
  apply Asymptotics.IsBigO.of_bound (1 + (q / 2 : ℕ) + (r / 2 : ℕ))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  have hA := sum_bound (q / 2) q hq rfl M σ hM hσ
  have hB := sum_bound (r / 2) r hr rfl M σ hM hσ
  have hpm : 0 < Real.pi / M := div_pos Real.pi_pos hM
  have hC := count_bound (Real.pi / M) σ hpm hσ
  have hrw : M * σ / Real.pi = σ / (Real.pi / M) := by
    have := Real.pi_pos
    field_simp
  set c : ℝ := (((q * r) % 2 : ℕ) : ℝ) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hcdef]
    have : (q * r) % 2 ≤ 1 := by omega
    exact_mod_cast this
  have hcC : |c * (countFamily (Real.pi / M) σ - σ / (Real.pi / M))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hc0]
    calc c * |countFamily (Real.pi / M) σ - σ / (Real.pi / M)| ≤ 1 * 1 :=
          mul_le_mul hc1 hC (abs_nonneg _) zero_le_one
      _ = 1 := by ring
  simp only [norm_one, mul_one, Real.norm_eq_abs]
  unfold edgeCount
  rw [hrw]
  rw [← hcdef]
  have key : c * countFamily (Real.pi / M) σ +
      ∑ m ∈ Finset.range (q / 2), countFamily (Real.pi * cornerSine q m / M) σ +
      ∑ m ∈ Finset.range (r / 2), countFamily (Real.pi * cornerSine r m / M) σ -
      (c * (σ / (Real.pi / M)) +
        ∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m) +
        ∑ m ∈ Finset.range (r / 2), M * σ / (Real.pi * cornerSine r m)) =
      c * (countFamily (Real.pi / M) σ - σ / (Real.pi / M)) +
      (∑ m ∈ Finset.range (q / 2), countFamily (Real.pi * cornerSine q m / M) σ -
        ∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m)) +
      (∑ m ∈ Finset.range (r / 2), countFamily (Real.pi * cornerSine r m / M) σ -
        ∑ m ∈ Finset.range (r / 2), M * σ / (Real.pi * cornerSine r m)) := by ring
  rw [key]
  calc _ ≤ |c * (countFamily (Real.pi / M) σ - σ / (Real.pi / M))| +
        |∑ m ∈ Finset.range (q / 2), countFamily (Real.pi * cornerSine q m / M) σ -
          ∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m)| +
        |∑ m ∈ Finset.range (r / 2), countFamily (Real.pi * cornerSine r m / M) σ -
          ∑ m ∈ Finset.range (r / 2), M * σ / (Real.pi * cornerSine r m)| := by
          apply (abs_add_le _ _).trans
          gcongr
          exact abs_add_le _ _
    _ ≤ _ := by linarith

end OMA.P_arxiv_2007_15160

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main :=
  OMA.P_arxiv_2007_15160.solution_main
