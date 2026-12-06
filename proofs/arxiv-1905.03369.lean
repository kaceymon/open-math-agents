import OMAStatements.S_arxiv_1905_03369
import Mathlib

namespace OMA.P_arxiv_1905_03369

open OMA.S_arxiv_1905_03369

def Sm (f : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => f p.1 p.2)

lemma hasDerivAt_x {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) :
    HasDerivAt (fun y => f y t)
      (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, t) ((1 : ℝ), (0 : ℝ))) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have h2 := ((hf.differentiable (by simp)) (x, t)).hasFDerivAt
  exact h2.comp_hasDerivAt x h1

lemma hasDerivAt_t {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) :
    HasDerivAt (fun s => f x s)
      (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, t) ((0 : ℝ), (1 : ℝ))) t := by
  have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have h2 := ((hf.differentiable (by simp)) (x, t)).hasFDerivAt
  exact h2.comp_hasDerivAt t h1

lemma dx_eq {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) :
    dx f x t = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, t) ((1 : ℝ), (0 : ℝ)) :=
  (hasDerivAt_x hf x t).deriv

lemma dt_eq {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) :
    dt f x t = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, t) ((0 : ℝ), (1 : ℝ)) :=
  (hasDerivAt_t hf x t).deriv

lemma Sm_dx {f : ℝ → ℝ → ℝ} (hf : Sm f) : Sm (dx f) := by
  have e : (fun p : ℝ × ℝ => dx f p.1 p.2) =
      fun p => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) p ((1 : ℝ), (0 : ℝ)) := by
    funext p
    rw [dx_eq hf]
  unfold Sm
  rw [e]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma Sm_dt {f : ℝ → ℝ → ℝ} (hf : Sm f) : Sm (dt f) := by
  have e : (fun p : ℝ × ℝ => dt f p.1 p.2) =
      fun p => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) p ((0 : ℝ), (1 : ℝ)) := by
    funext p
    rw [dt_eq hf]
  unfold Sm
  rw [e]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma hx {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) : HasDerivAt (fun y => f y t) (dx f x t) x := by
  rw [dx_eq hf]
  exact hasDerivAt_x hf x t

lemma ht {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) : HasDerivAt (fun s => f x s) (dt f x t) t := by
  rw [dt_eq hf]
  exact hasDerivAt_t hf x t

lemma mixed {f : ℝ → ℝ → ℝ} (hf : Sm f) (x t : ℝ) : dt (dx f) x t = dx (dt f) x t := by
  set F : ℝ × ℝ → ℝ := fun p => f p.1 p.2 with hF
  have hd : Differentiable ℝ (fderiv ℝ F) := (hf.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).differentiable (by simp)
  have A : HasDerivAt (fun s => dx f x s) (fderiv ℝ (fderiv ℝ F) (x, t) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))) t := by
    have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have h2 := ((hd (x, t)).hasFDerivAt).comp_hasDerivAt t h1
    have h3 := h2.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
    have e1 : (fun s => dx f x s) = fun s => ((fderiv ℝ F ∘ Prod.mk x) s) ((1 : ℝ), (0 : ℝ)) := by
      funext s
      exact dx_eq hf x s
    rw [e1]
    simpa using h3
  have B : HasDerivAt (fun y => dt f y t) (fderiv ℝ (fderiv ℝ F) (x, t) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) x := by
    have h1 : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have h2 := ((hd (x, t)).hasFDerivAt).comp_hasDerivAt x h1
    have h3 := h2.clm_apply (hasDerivAt_const x ((0 : ℝ), (1 : ℝ)))
    have e1 : (fun y => dt f y t) = fun y => ((fderiv ℝ F ∘ fun y => (y, t)) y) ((0 : ℝ), (1 : ℝ)) := by
      funext y
      exact dt_eq hf y t
    rw [e1]
    simpa using h3
  have S : IsSymmSndFDerivAt ℝ F (x, t) := hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  show deriv (fun s => dx f x s) t = deriv (fun y => dt f y t) x
  rw [A.deriv, B.deriv]
  exact S _ _

lemma dxxx_eq (f : ℝ → ℝ → ℝ) (x t : ℝ) : dxxx f x t = dx (dx (dx f)) x t := by
  unfold dxxx dx
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]

lemma key (q : ℝ → ℝ → ℝ) (hq : Sm q) (hE : IsMKdV q) (e : ℝ) (he : e * e = 1) :
    IsKdV (fun x t => q x t ^ 2 + e * dx q x t) := by
  have h1 := Sm_dx hq
  have h2 := Sm_dx h1
  have h3 := Sm_dx h2
  have hT := Sm_dt hq
  have ux : dx (fun x t => q x t ^ 2 + e * dx q x t) =
      fun x t => 2 * q x t * dx q x t + e * dx (dx q) x t := by
    funext x t
    apply HasDerivAt.deriv
    refine (((hx hq x t).pow 2).add ((hx h1 x t).const_mul e)).congr_deriv ?_
    ring
  have uxx : dx (dx (fun x t => q x t ^ 2 + e * dx q x t)) =
      fun x t => 2 * dx q x t ^ 2 + 2 * q x t * dx (dx q) x t + e * dx (dx (dx q)) x t := by
    rw [ux]
    funext x t
    apply HasDerivAt.deriv
    refine ((((hx hq x t).const_mul 2).mul (hx h1 x t))).add ((hx h2 x t).const_mul e) |>.congr_deriv ?_
    ring
  have uxxx : dx (dx (dx (fun x t => q x t ^ 2 + e * dx q x t))) =
      fun x t => 6 * dx q x t * dx (dx q) x t + 2 * q x t * dx (dx (dx q)) x t
        + e * dx (dx (dx (dx q))) x t := by
    rw [uxx]
    funext x t
    apply HasDerivAt.deriv
    refine (((((hx h1 x t).pow 2).const_mul 2).add (((hx hq x t).const_mul 2).mul (hx h2 x t))).add
      ((hx h3 x t).const_mul e)).congr_deriv ?_
    ring
  intro x t
  have ut : dt (fun x t => q x t ^ 2 + e * dx q x t) x t =
      2 * q x t * dt q x t + e * dx (dt q) x t := by
    rw [← mixed hq]
    apply HasDerivAt.deriv
    refine (((ht hq x t).pow 2).add ((ht h1 x t).const_mul e)).congr_deriv ?_
    ring
  have E0 := hE x t
  rw [dxxx_eq] at E0
  have Ex : dx (dt q) x t - 12 * q x t * dx q x t ^ 2 - 6 * q x t ^ 2 * dx (dx q) x t
      + dx (dx (dx (dx q))) x t = 0 := by
    have hz : (fun y => dt q y t - 6 * q y t ^ 2 * dx q y t + dx (dx (dx q)) y t) = fun _ => 0 := by
      funext y
      have := hE y t
      rw [dxxx_eq] at this
      exact this
    have hd := (((hx hT x t).sub (((hx hq x t).pow 2).const_mul 6 |>.mul (hx h1 x t))).add (hx h3 x t))
    have hd' : HasDerivAt (fun y => dt q y t - 6 * q y t ^ 2 * dx q y t + dx (dx (dx q)) y t)
        (dx (dt q) x t - 12 * q x t * dx q x t ^ 2 - 6 * q x t ^ 2 * dx (dx q) x t
          + dx (dx (dx (dx q))) x t) x := by
      refine hd.congr_deriv ?_
      norm_num [Pi.pow_apply]
      ring
    rw [hz] at hd'
    exact hd'.unique (hasDerivAt_const x 0)
  rw [dxxx_eq, uxxx, ut, ux]
  linear_combination (2 * q x t) * E0 + e * Ex + (-6 * dx q x t * dx (dx q) x t) * he

theorem solution_main : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q hq hE
  constructor
  · have h := key q hq hE (-1) (by norm_num)
    have e : (fun x t => q x t ^ 2 + -1 * dx q x t) = (fun x t => q x t ^ 2 - dx q x t) := by
      funext x t
      ring
    rw [e] at h
    exact h
  · have h := key q hq hE 1 (by norm_num)
    have e : (fun x t => q x t ^ 2 + 1 * dx q x t) = (fun x t => q x t ^ 2 + dx q x t) := by
      funext x t
      ring
    rw [e] at h
    exact h

end OMA.P_arxiv_1905_03369

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main :=
  OMA.P_arxiv_1905_03369.solution_main
