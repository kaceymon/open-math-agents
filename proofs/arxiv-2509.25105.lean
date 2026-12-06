import OMAStatements.S_arxiv_2509_25105
import Mathlib

namespace OMA.P_arxiv_2509_25105

open scoped ContDiff
open MeasureTheory
open OMA.S_arxiv_2509_25105

theorem cd_cont {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    Continuous (coordDeriv i g) := by
  have h := hg.continuous_fderiv (by simp)
  exact h.clm_apply continuous_const

theorem cd_mul {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) (x : Space) :
    coordDeriv i (fun y => f y * g y) x = f x * coordDeriv i g x + g x * coordDeriv i f x := by
  unfold coordDeriv
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp

theorem cd_sum {g : Fin 3 → Space → ℝ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (i : Fin 3) (x : Space) :
    coordDeriv i (fun y => ∑ j, g j y) x = ∑ j, coordDeriv i (g j) x := by
  unfold coordDeriv
  rw [fderiv_fun_sum (fun j _ => (hg j).differentiable (by simp) x)]
  simp

theorem periodic_mul {f g : Space → ℝ} (hf : UnitPeriodic f) (hg : UnitPeriodic g) :
    UnitPeriodic (fun y => f y * g y) := by
  intro i x
  simp only [hf i x, hg i x]

theorem periodic_sum {g : Fin 3 → Space → ℝ} (hg : ∀ j, UnitPeriodic (g j)) :
    UnitPeriodic (fun y => ∑ j, g j y) := by
  intro i x
  simp only [hg _ i x]

theorem div_integral_zero (F : Fin 3 → Space → ℝ) (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hP : ∀ i, UnitPeriodic (F i)) :
    ∫ x in Set.Icc (0 : Space) 1, ∑ i, coordDeriv i (F i) x = 0 := by
  have h := integral_divergence_of_hasFDerivAt_off_countable (n := 2) (E := ℝ)
    (0 : Space) 1 (by intro i; simp) (fun x i => F i x)
    (fun x => ContinuousLinearMap.pi (fun i => fderiv ℝ (F i) x)) ∅ Set.countable_empty
    (continuous_pi (fun i => (hF i).continuous)).continuousOn
    (fun x _ => hasFDerivAt_pi.2 (fun i => ((hF i).differentiable (by simp) x).hasFDerivAt))
    (by
      apply Continuous.integrableOn_Icc
      exact continuous_finsetSum _ (fun i _ => cd_cont (hF i) i))
  have h2 : (fun x : Space => ∑ i, (ContinuousLinearMap.pi
      (fun i => fderiv ℝ (F i) x)) (Pi.single i 1) i) =
      fun x => ∑ i, coordDeriv i (F i) x := by
    funext x; rfl
  rw [h2] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro i _
  rw [sub_eq_zero]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have e1 : (Fin.insertNth (α := fun _ => ℝ) i ((1 : Space) i) y : Space) =
      Function.update (Fin.insertNth (α := fun _ => ℝ) i ((0 : Space) i) y) i
        (Fin.insertNth (α := fun _ => ℝ) i ((0 : Space) i) y i + 1) := by
    rw [Fin.update_insertNth]
    simp
  show F i (Fin.insertNth (α := fun _ => ℝ) i ((1 : Space) i) y) =
    F i (Fin.insertNth (α := fun _ => ℝ) i ((0 : Space) i) y)
  rw [e1, hP i]

theorem solution_main : type_of% @OMA.S_arxiv_2509_25105.main := by
  intro u v w hu hv hw pu pv pw hdiv
  set φ : Space → ℝ := fun y => ∑ j, v j y * w j y with hφ
  have hφs : ContDiff ℝ ∞ φ :=
    ContDiff.sum (fun j _ => (hv j).mul (hw j))
  have hφp : UnitPeriodic φ := periodic_sum (fun j => periodic_mul (pv j) (pw j))
  have key := div_integral_zero (fun i y => u i y * φ y) (fun i => (hu i).mul hφs)
    (fun i => periodic_mul (pu i) hφp)
  have hpt : ∀ x, ∑ i, coordDeriv i (fun y => u i y * φ y) x =
      (∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x) +
      (∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x) := by
    intro x
    have hφd : ∀ i, coordDeriv i φ x =
        ∑ j, (v j x * coordDeriv i (w j) x + w j x * coordDeriv i (v j) x) := by
      intro i
      rw [hφ, cd_sum (fun j => (hv j).mul (hw j))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact cd_mul (hv j) (hw j) i x
    simp only [fun i => cd_mul (hu i) hφs i x, hφd]
    have hd := hdiv x
    rw [← Finset.sum_add_distrib]
    have : ∑ i, φ x * coordDeriv i (u i) x = 0 := by
      rw [← Finset.mul_sum, hd, mul_zero]
    rw [Finset.sum_add_distrib, this, add_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← mul_add, ← Finset.sum_add_distrib]
  have int1 : IntegrableOn (fun x => ∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x)
      (Set.Icc (0 : Space) 1) := by
    apply Continuous.integrableOn_Icc
    exact continuous_finsetSum _ (fun i _ => ((hu i).continuous.mul
      (continuous_finsetSum _ (fun j _ => (hv j).continuous.mul (cd_cont (hw j) i)))))
  have int2 : IntegrableOn (fun x => ∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x)
      (Set.Icc (0 : Space) 1) := by
    apply Continuous.integrableOn_Icc
    exact continuous_finsetSum _ (fun i _ => ((hu i).continuous.mul
      (continuous_finsetSum _ (fun j _ => (hw j).continuous.mul (cd_cont (hv j) i)))))
  simp only [hpt] at key
  rw [integral_add int1 int2] at key
  unfold convection
  linarith

end OMA.P_arxiv_2509_25105

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main :=
  OMA.P_arxiv_2509_25105.solution_main
