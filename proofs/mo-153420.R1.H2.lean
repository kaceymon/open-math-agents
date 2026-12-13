import OMAReductions.R_mo_153420_R1

-- Step mo-153420.R1.H2: hypothesis H2 of reduction mo-153420.R1
-- Credit: @kaceymon
-- H2 := ∀ (A : ℝ → V →L[ℝ] V), Continuous A → ∀ u w : ℝ → V,     (∀ x, HasDerivAt u (A x (u x)) x) → (∀ x, HasDerivAt w (A x (w x)) x) →     u 0 = w 0 → u = w

open Set in
theorem OMA.solution : OMA.R_mo_153420_R1.H2 := by
  intro A hA u w hu hw h0
  funext t
  -- On a bounded interval around `0` and `t`, the operator norm of `A` is bounded.
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|t| - 1) (b := |t| + 1)).exists_bound_of_continuousOn
    hA.continuousOn
  have hlip : ∀ x ∈ Ioo (-|t| - 1) (|t| + 1),
      LipschitzOnWith (Real.toNNReal C) (fun y => A x y) univ := by
    intro x hx
    refine ((A x).lipschitz.weaken ?_).lipschitzOnWith
    have h := hC x (Ioo_subset_Icc_self hx)
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact le_max_of_le_left (by simpa using h)
  have h0mem : (0 : ℝ) ∈ Ioo (-|t| - 1) (|t| + 1) := by
    constructor <;> linarith [abs_nonneg t]
  have htmem : t ∈ Ioo (-|t| - 1) (|t| + 1) := by
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  exact ODE_solution_unique_of_mem_Ioo hlip h0mem
    (fun x _ => ⟨hu x, mem_univ _⟩) (fun x _ => ⟨hw x, mem_univ _⟩) h0 htmem
