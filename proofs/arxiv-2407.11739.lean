import OMAStatements.S_arxiv_2407_11739
import Mathlib

namespace OMA.P_arxiv_2407_11739

open OMA.S_arxiv_2407_11739

lemma hasGradient_comp (d : ℕ) (g ψ : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (ψ t) t) (y : Vec d) :
    HasGradientAt (fun z : Vec d => g (z 0))
      (ψ (y 0) • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun z : Vec d => z 0)
      (EuclideanSpace.proj (0 : Fin (d + 1)) : Vec d →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (0 : Fin (d + 1)) : Vec d →L[ℝ] ℝ).hasFDerivAt
  have h2 := (hg (y 0)).comp_hasFDerivAt y h1
  have hclm : (InnerProductSpace.toDual ℝ (Vec d))
      (ψ (y 0) • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) =
      ψ (y 0) • (EuclideanSpace.proj (0 : Fin (d + 1)) : Vec d →L[ℝ] ℝ) := by
    ext v
    simp [EuclideanSpace.inner_single_left]
  rw [hclm]
  exact h2

lemma general (d n : ℕ) (h r : ℝ) (g ψ : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (ψ t) t)
    (hψ : ∀ a b, a ≤ b → ψ a ≤ ψ b ∧ ψ b - ψ a ≤ b - a) (hmin : ∀ t, g 0 ≤ g t)
    (hgap : r ≤ g ((fun t => t - h * ψ t)^[n] 1) - g 0) :
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      r ≤ f (iterate f h x n) - f minimizer := by
  set e : Vec d := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) with he
  set f : Vec d → ℝ := fun z => g (z 0) with hf
  have hgrad : ∀ y, HasGradientAt f (ψ (y 0) • e) y := fun y => hasGradient_comp d g ψ hg y
  have hgradeq : ∀ y, gradient f y = ψ (y 0) • e := fun y => (hgrad y).gradient
  have hiter : ∀ k, (iterate f h e k) 0 = (fun t => t - h * ψ t)^[k] 1 := by
    intro k
    induction k with
    | zero => simp [iterate, e]
    | succ k ih =>
      simp only [iterate, Function.iterate_succ_apply'] at ih ⊢
      rw [hgradeq, ← ih]
      simp [e]
  refine ⟨f, e, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    exact (hgrad y).differentiableAt
  · have hc : ConvexOn ℝ Set.univ g := by
      apply Monotone.convexOn_univ_of_deriv (fun t => (hg t).differentiableAt)
      have : deriv g = ψ := funext fun t => (hg t).deriv
      rw [this]
      intro a b hab
      exact (hψ a b hab).1
    have := hc.comp_linearMap
      ((EuclideanSpace.proj (0 : Fin (d + 1)) : Vec d →L[ℝ] ℝ) : Vec d →ₗ[ℝ] ℝ)
    rw [Set.preimage_univ] at this
    exact this
  · apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [hgradeq, hgradeq, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul]
    have hn : ‖e‖ = 1 := by simp [e]
    rw [hn, mul_one, Real.norm_eq_abs]
    have h1 : |ψ (y 0) - ψ (z 0)| ≤ |y 0 - z 0| := by
      rcases le_total (y 0) (z 0) with hyz | hyz
      · have := hψ _ _ hyz
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · have := hψ _ _ hyz
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
    have h2 : |y 0 - z 0| ≤ ‖y - z‖ := by
      have := PiLp.norm_apply_le (y - z) (0 : Fin (d + 1))
      simpa [Real.norm_eq_abs] using this
    simp only [NNReal.coe_one, one_mul]
    linarith
  · intro y
    simpa [f] using hmin (y 0)
  · simp [e]
  · show r ≤ g ((iterate f h e n) 0) - g ((0 : Vec d) 0)
    rw [hiter]
    simpa using hgap

noncomputable def sqpos (t : ℝ) : ℝ := (max t 0) ^ 2 / 2

lemma hasDerivAt_sqpos (s : ℝ) : HasDerivAt sqpos (max s 0) s := by
  have key : ∀ y ≠ (0 : ℝ), HasDerivAt sqpos (max y 0) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · have : sqpos =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hy] with t ht
        simp [sqpos, max_eq_right (le_of_lt (Set.mem_Iio.mp ht))]
      rw [max_eq_right hy.le]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq this
    · have : sqpos =ᶠ[nhds y] fun t => t ^ 2 / 2 := by
        filter_upwards [Ioi_mem_nhds hy] with t ht
        simp [sqpos, max_eq_left (le_of_lt (Set.mem_Ioi.mp ht))]
      rw [max_eq_left hy.le]
      have h := (hasDerivAt_pow 2 y).div_const 2
      exact (h.congr_of_eventuallyEq this).congr_deriv (by norm_num)
  by_cases hs : s = 0
  · subst hs
    have hc1 : Continuous sqpos := by
      unfold sqpos
      fun_prop
    have hc2 : Continuous fun y : ℝ => max y 0 := by fun_prop
    exact hasDerivAt_of_hasDerivAt_of_ne (g := fun y : ℝ => max y 0) key hc1.continuousAt hc2.continuousAt
  · exact key s hs

noncomputable def hub (δ t : ℝ) : ℝ := t ^ 2 / 2 - sqpos (t - δ) - sqpos (-t - δ)

noncomputable def hubd (δ t : ℝ) : ℝ := t - max (t - δ) 0 + max (-t - δ) 0

lemma hasDerivAt_hub (δ t : ℝ) : HasDerivAt (hub δ) (hubd δ t) t := by
  have h1 := (hasDerivAt_pow 2 t).div_const 2
  have h2 := (hasDerivAt_sqpos (t - δ)).comp t ((hasDerivAt_id t).sub_const δ)
  have h3 := (hasDerivAt_sqpos (-t - δ)).comp t ((hasDerivAt_id t).neg.sub_const δ)
  have := (h1.sub h2).sub h3
  refine this.congr_deriv ?_
  simp only [hubd]
  norm_num

lemma hubd_mono (δ : ℝ) (hδ : 0 ≤ δ) (a b : ℝ) (hab : a ≤ b) :
    hubd δ a ≤ hubd δ b ∧ hubd δ b - hubd δ a ≤ b - a := by
  simp only [hubd, max_def]
  split_ifs <;> constructor <;> linarith

lemma hub_min (δ : ℝ) (hδ : 0 ≤ δ) (t : ℝ) : hub δ 0 ≤ hub δ t := by
  simp only [hub, sqpos, max_def]
  split_ifs <;> nlinarith

lemma quad_iter (h : ℝ) (k : ℕ) : (fun t : ℝ => t - h * t)^[k] 1 = (1 - h) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ring

lemma hub_iter (n : ℕ) (h δ : ℝ) (hh : 0 < h) (hδ : δ * (2 * n * h + 1) = 1) (hδ0 : 0 < δ) :
    ∀ k : ℕ, k ≤ n → (fun t : ℝ => t - h * hubd δ t)^[k] 1 = 1 - k * h * δ := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hm : (k : ℝ) * (h * δ) + h * δ ≤ n * (h * δ) := by
      have := mul_le_mul_of_nonneg_right hkn (le_of_lt (mul_pos hh hδ0))
      linarith
    have hnn : (0 : ℝ) ≤ n * h * δ := by positivity
    have hge : δ ≤ 1 - k * h * δ := by nlinarith
    have hv : hubd δ (1 - k * h * δ) = δ := by
      simp only [hubd]
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    rw [hv]
    push_cast
    ring

theorem solution_main : type_of% @OMA.S_arxiv_2407_11739.main := by
  intro d n α h hα heq
  have hpos : (0 : ℝ) < 2 * (2 * (n : ℝ) * α + 1) := by positivity
  by_cases hA : α ≤ h
  · apply general d n h _ (fun t => t ^ 2 / 2) id
    · intro t
      exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
    · intro a b hab
      simp
      exact hab
    · intro t
      simp
      positivity
    · rw [← heq]
      show (1 - α) ^ (2 * n) / 2 ≤ ((fun t : ℝ => t - h * t)^[n] 1) ^ 2 / 2 - 0 ^ 2 / 2
      rw [quad_iter]
      have e1 : (1 - α) ^ (2 * n) = ((α - 1) ^ 2) ^ n := by
        rw [pow_mul]; ring
      have e2 : ((1 - h) ^ n) ^ 2 = ((h - 1) ^ 2) ^ n := by
        rw [← pow_mul, pow_mul']; ring
      rw [e1, e2]
      have : (α - 1) ^ 2 ≤ (h - 1) ^ 2 := by nlinarith
      have := pow_le_pow_left₀ (by positivity) this n
      linarith
  by_cases hB : h ≤ 0
  · apply general d n h _ (fun t => t ^ 2 / 2) id
    · intro t
      exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
    · intro a b hab
      simp
      exact hab
    · intro t
      simp
      positivity
    · show _ ≤ ((fun t : ℝ => t - h * t)^[n] 1) ^ 2 / 2 - 0 ^ 2 / 2
      rw [quad_iter]
      have e2 : ((1 - h) ^ n) ^ 2 = ((1 - h) ^ 2) ^ n := by
        rw [← pow_mul, pow_mul']
      rw [e2]
      have : 1 ≤ ((1 - h) ^ 2) ^ n := one_le_pow₀ (by nlinarith)
      have : 1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have : (0 : ℝ) ≤ 2 * n * α := by positivity
        linarith
      linarith
  push Not at hA hB
  set δ := 1 / (2 * (n : ℝ) * h + 1) with hδdef
  have hden : (0 : ℝ) < 2 * (n : ℝ) * h + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ : δ * (2 * n * h + 1) = 1 := by
    rw [hδdef]; field_simp
  apply general d n h _ (hub δ) (hubd δ) (hasDerivAt_hub δ) (hubd_mono δ hδ0.le)
    (hub_min δ hδ0.le)
  rw [hub_iter n h δ hB hδ hδ0 n le_rfl]
  have hnn : (0 : ℝ) ≤ n * h * δ := by positivity
  have hge : δ ≤ 1 - n * h * δ := by nlinarith
  have hv : hub δ (1 - n * h * δ) - hub δ 0 = δ / 2 := by
    simp only [hub, sqpos]
    rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    linear_combination (-δ / 2) * hδ
  rw [hv, hδdef]
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  have : (n : ℝ) * h ≤ n * α := by
    apply mul_le_mul_of_nonneg_left hA.le (by positivity)
  nlinarith

end OMA.P_arxiv_2407_11739

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_11739.main :=
  OMA.P_arxiv_2407_11739.solution_main
