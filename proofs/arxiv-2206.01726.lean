import OMAStatements.S_arxiv_2206_01726
import Mathlib

namespace OMA.P_arxiv_2206_01726

lemma gram_id {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    ‖x‖ ^ 2 * ‖y - (inner ℝ x y / ‖x‖ ^ 2) • x‖ ^ 2 =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y) ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    simp
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x y, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

lemma norm_ortho_le {k : ℕ} (x u : EuclideanSpace ℝ (Fin k)) (h : inner ℝ x u = 0) :
    ‖x‖ ≤ ‖x + u‖ := by
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x u h
  have h1 := norm_nonneg x
  have h2 := norm_nonneg (x + u)
  have h3 := sq_nonneg ‖u‖
  nlinarith

lemma key {k : ℕ} (F : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (v₁ v₂ : EuclideanSpace ℝ (Fin k)) :
    Metric.infDist v₁ (F : Set (EuclideanSpace ℝ (Fin k))) *
      Metric.infDist v₂ ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) ≤
    Metric.infDist v₁ ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) * ‖v₂‖ := by
  set p₁ := F.starProjection v₁ with hp₁
  set p₂ := F.starProjection v₂ with hp₂
  have hp₁F : p₁ ∈ F := Submodule.starProjection_apply_mem F v₁
  have hp₂F : p₂ ∈ F := Submodule.starProjection_apply_mem F v₂
  set a := v₁ - p₁ with ha
  set b := v₂ - p₂ with hb
  have haF : a ∈ Fᗮ := Submodule.sub_starProjection_mem_orthogonal v₁
  have hbF : b ∈ Fᗮ := Submodule.sub_starProjection_mem_orthogonal v₂
  set t := inner ℝ a b / ‖a‖ ^ 2 with ht
  set s := inner ℝ b a / ‖b‖ ^ 2 with hs
  set b' := b - t • a with hb'
  set a' := a - s • b with ha'
  -- upper bound for dist(v1, F)
  have hA : Metric.infDist v₁ (F : Set (EuclideanSpace ℝ (Fin k))) ≤ ‖a‖ := by
    have := Metric.infDist_le_dist_of_mem (x := v₁) (SetLike.mem_coe.mpr hp₁F)
    rwa [dist_eq_norm] at this
  -- upper bound for dist(v2, F1)
  have hB : Metric.infDist v₂ ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) ≤ ‖b'‖ := by
    have hw : p₂ + t • a ∈ (F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) := by
      have e : p₂ + t • a = (p₂ - t • p₁) + t • v₁ := by
        rw [ha, smul_sub]; abel
      rw [e]
      exact Submodule.add_mem_sup (Submodule.sub_mem _ hp₂F (Submodule.smul_mem _ _ hp₁F))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₁))
    have := Metric.infDist_le_dist_of_mem (x := v₂) (SetLike.mem_coe.mpr hw)
    rw [dist_eq_norm] at this
    have e2 : v₂ - (p₂ + t • a) = b' := by rw [hb', hb]; abel
    rwa [e2] at this
  -- a' is orthogonal to F2
  have ha'F : a' ∈ Fᗮ := Submodule.sub_mem _ haF (Submodule.smul_mem _ _ hbF)
  have hba' : inner ℝ b a' = 0 := by
    by_cases hb0 : b = 0
    · rw [hb0]; simp
    have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb0
    rw [ha', inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hs]
    field_simp
    ring
  have horth : ∀ u ∈ (F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))),
      inner ℝ a' u = 0 := by
    intro u hu
    obtain ⟨f, hf, z, hz, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have e : v₂ = p₂ + b := by rw [hb]; abel
    rw [inner_add_right, inner_smul_right, e, inner_add_right,
      Submodule.inner_left_of_mem_orthogonal hf ha'F,
      Submodule.inner_left_of_mem_orthogonal hp₂F ha'F, real_inner_comm, hba']
    simp
  -- lower bound for dist(v1, F2)
  have hC : ‖a'‖ ≤ Metric.infDist v₁ ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) := by
    rw [Metric.le_infDist ⟨0, Submodule.zero_mem _⟩]
    intro y hy
    have hy' : y ∈ (F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) := hy
    have hu : p₁ + s • b - y ∈ (F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) := by
      have e : p₁ + s • b - y = (p₁ - s • p₂) + s • v₂ - y := by
        rw [hb, smul_sub]; abel
      rw [e]
      refine Submodule.sub_mem _ (Submodule.add_mem_sup
        (Submodule.sub_mem _ hp₁F (Submodule.smul_mem _ _ hp₂F))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₂))) hy'
    have e2 : v₁ - y = a' + (p₁ + s • b - y) := by rw [ha', ha]; abel
    rw [dist_eq_norm, e2]
    exact norm_ortho_le _ _ (horth _ hu)
  -- norm of b at most norm of v2
  have hbv : ‖b‖ ≤ ‖v₂‖ := by
    have e : v₂ = b + p₂ := by rw [hb]; abel
    rw [e]
    exact norm_ortho_le _ _ (Submodule.inner_left_of_mem_orthogonal hp₂F hbF)
  -- Gram identity
  have g1 := gram_id a b
  have g2 := gram_id b a
  rw [← hs] at g2
  rw [← ht] at g1
  rw [← hb'] at g1
  rw [← ha'] at g2
  rw [real_inner_comm a b] at g2
  have hsq : (‖a‖ * ‖b'‖) ^ 2 = (‖a'‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, mul_pow, g1]; nlinarith [g2]
  have hX : ‖a‖ * ‖b'‖ ≤ ‖a'‖ * ‖b‖ := by
    have h1 : 0 ≤ ‖a‖ * ‖b'‖ := by positivity
    have h2 : 0 ≤ ‖a'‖ * ‖b‖ := by positivity
    nlinarith
  calc _ ≤ ‖a‖ * ‖b'‖ := mul_le_mul hA hB Metric.infDist_nonneg (norm_nonneg _)
    _ ≤ ‖a'‖ * ‖b‖ := hX
    _ ≤ ‖a'‖ * ‖v₂‖ := mul_le_mul_of_nonneg_left hbv (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)

lemma not_mem {k : ℕ} (F : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (v₁ v₂ : EuclideanSpace ℝ (Fin k))
    (h : Module.finrank ℝ ↥(F ⊔ Submodule.span ℝ {v₁, v₂}) = Module.finrank ℝ F + 2) :
    v₂ ∉ (F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) := by
  intro hv
  have hle : F ⊔ Submodule.span ℝ {v₁, v₂} ≤ F ⊔ ℝ ∙ v₁ := by
    refine sup_le le_sup_left ?_
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | hx
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact hv
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank F (ℝ ∙ v₁)
  have h3 : Module.finrank ℝ (ℝ ∙ v₁) ≤ 1 := by
    have := finrank_span_le_card (R := ℝ) ({v₁} : Set (EuclideanSpace ℝ (Fin k)))
    simpa using this
  omega

theorem solution_main : type_of% @OMA.S_arxiv_2206_01726.main := by
  intro k F v₁ v₂ h
  have hpos : 0 < Metric.infDist v₂ ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) := by
    have hc : IsClosed ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) := Submodule.closed_of_finiteDimensional _
    exact (hc.notMem_iff_infDist_pos ⟨0, Submodule.zero_mem _⟩).mp (not_mem F v₁ v₂ h)
  rw [le_div_iff₀ hpos]
  exact key F v₁ v₂

end OMA.P_arxiv_2206_01726

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01726.main :=
  OMA.P_arxiv_2206_01726.solution_main
