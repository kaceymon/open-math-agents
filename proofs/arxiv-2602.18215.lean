import OMAStatements.S_arxiv_2602_18215
import Mathlib

namespace OMA.P_arxiv_2602_18215

open Filter Topology

theorem q_hasDerivAt (f : ℝ → ℝ) (h1 : Differentiable ℝ f) (h2 : Differentiable ℝ (deriv f))
    (c d y : ℝ) :
    HasDerivAt (fun y => -2 * y * deriv f y + 2 * (f y - f 0) + c * y ^ 2 + 2 / 3 * d * y ^ 3)
      (-2 * y * (deriv (deriv f) y - c - d * y)) y := by
  have hf : HasDerivAt f (deriv f y) y := (h1 y).hasDerivAt
  have hf' : HasDerivAt (deriv f) (deriv (deriv f) y) y := (h2 y).hasDerivAt
  have hid : HasDerivAt (fun y : ℝ => y) 1 y := hasDerivAt_id y
  have A := ((((hid.const_mul (-2)).mul hf').add ((hf.sub_const (f 0)).const_mul 2)).add
    ((hid.pow 2).const_mul c)).add ((hid.pow 3).const_mul (2 / 3 * d))
  have B := A.congr_deriv (show _ = -2 * y * (deriv (deriv f) y - c - d * y) by
    simp only [Nat.cast_ofNat]
    ring)
  exact B

theorem q_bound (f : ℝ → ℝ) (h1 : Differentiable ℝ f) (h2 : Differentiable ℝ (deriv f))
    (c d e x : ℝ) (he : 0 ≤ e)
    (hg : ∀ y : ℝ, |y| ≤ |x| → |deriv (deriv f) y - c - d * y| ≤ e * |y|) :
    |-2 * x * deriv f x + 2 * (f x - f 0) + c * x ^ 2 + 2 / 3 * d * x ^ 3| ≤
      2 * e * |x| ^ 2 * |x| := by
  set Q : ℝ → ℝ := fun y => -2 * y * deriv f y + 2 * (f y - f 0) + c * y ^ 2 + 2 / 3 * d * y ^ 3
    with hQ
  have hQ0 : Q 0 = 0 := by simp [hQ]
  have hs : Convex ℝ (Set.Icc (-|x|) |x|) := convex_Icc _ _
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (f := Q) (C := 2 * e * |x| ^ 2)
    (fun y _ => (q_hasDerivAt f h1 h2 c d y).differentiableAt)
    (by
      intro y hy
      rw [(q_hasDerivAt f h1 h2 c d y).deriv, Real.norm_eq_abs]
      have hy' : |y| ≤ |x| := abs_le.mpr hy
      have hb := hg y hy'
      rw [abs_mul, abs_mul]
      calc |(-2 : ℝ)| * |y| * |deriv (deriv f) y - c - d * y| ≤ 2 * |y| * (e * |y|) := by
            rw [show |(-2:ℝ)| = 2 by norm_num]
            exact mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 2 * e * |y| ^ 2 := by ring
        _ ≤ 2 * e * |x| ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (abs_nonneg y) hy' 2)
    hs (x := 0) (y := x) (by simp) (by simp [neg_abs_le, le_abs_self])
  rw [hQ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at key
  exact key

theorem solution_main : type_of% @OMA.S_arxiv_2602_18215.main := by
  intro f h1 h2 h3
  set c := deriv (deriv f) 0 with hc
  set d := deriv (deriv (deriv f)) 0 with hd
  have hder : HasDerivAt (deriv (deriv f)) d 0 := (h3 0).hasDerivAt
  rw [hasDerivAt_iff_isLittleO] at hder
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have he : (0:ℝ) < ε / 4 := by positivity
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.mp (hder.def he)
  refine ⟨η, hη, ?_⟩
  intro x hx hxd
  have hx0 : x ≠ 0 := hx
  have hg : ∀ y : ℝ, |y| ≤ |x| → |deriv (deriv f) y - c - d * y| ≤ ε / 4 * |y| := by
    intro y hy
    have hyd : dist y 0 < η := by
      rw [Real.dist_eq, sub_zero]
      rw [Real.dist_eq, sub_zero] at hxd
      linarith
    have := hηb hyd
    simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs] at this
    rw [← hc] at this
    calc |deriv (deriv f) y - c - d * y| = |deriv (deriv f) y - c - y * d| := by ring_nf
      _ ≤ ε / 4 * |y| := this
  have hQ := q_bound f h1 h2 c d (ε / 4) x he.le hg
  have hgx := hg x le_rfl
  have hax : 0 < |x| := abs_pos.mpr hx0
  have hid : (deriv (deriv f) x - 2 * ((deriv f x - (f x - f 0) / x) / x)) / x - d / 3 =
      (deriv (deriv f) x - c - d * x) / x +
        (-2 * x * deriv f x + 2 * (f x - f 0) + c * x ^ 2 + 2 / 3 * d * x ^ 3) / x ^ 3 := by
    field_simp
    ring
  rw [Real.dist_eq, hid]
  calc |(deriv (deriv f) x - c - d * x) / x +
        (-2 * x * deriv f x + 2 * (f x - f 0) + c * x ^ 2 + 2 / 3 * d * x ^ 3) / x ^ 3|
      ≤ |(deriv (deriv f) x - c - d * x) / x| +
        |(-2 * x * deriv f x + 2 * (f x - f 0) + c * x ^ 2 + 2 / 3 * d * x ^ 3) / x ^ 3| :=
        abs_add_le _ _
    _ ≤ ε / 4 + 2 * (ε / 4) := by
        gcongr
        · rw [abs_div, div_le_iff₀ hax]
          exact hgx
        · rw [abs_div, abs_pow, div_le_iff₀ (by positivity)]
          calc _ ≤ 2 * (ε / 4) * |x| ^ 2 * |x| := hQ
            _ = 2 * (ε / 4) * |x| ^ 3 := by ring
    _ < ε := by linarith

end OMA.P_arxiv_2602_18215

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215.main :=
  OMA.P_arxiv_2602_18215.solution_main
