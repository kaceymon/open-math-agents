import OMAStatements.S_arxiv_2503_00991
import Mathlib

namespace OMA.P_arxiv_2503_00991

open OMA.S_arxiv_2503_00991

theorem part1 (α β : ℝ) (u vx vy : ℝ × ℝ) :
    advect (rotate α u) (rotate β vx) (rotate β vy) =
      (1 / 2 : ℝ) • rotate (α + β)
        (advect u vx vy - advect (perpendicular u) (perpendicular vx) (perpendicular vy)) +
      (1 / 2 : ℝ) • rotate (β - α)
        (advect u vx vy + advect (perpendicular u) (perpendicular vx) (perpendicular vy)) := by
  simp only [advect, rotate, perpendicular, Real.cos_add, Real.sin_add, Real.cos_sub,
    Real.sin_sub, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  constructor <;> ring

theorem part2 (α β : ℝ) (ux uy v : ℝ × ℝ) :
    divergence (rotate α ux) (rotate α uy) • rotate β v =
      (1 / 2 : ℝ) • rotate (α + β)
        (divergence ux uy • v - divergence (perpendicular ux) (perpendicular uy) • perpendicular v) +
      (1 / 2 : ℝ) • rotate (β - α)
        (divergence ux uy • v + divergence (perpendicular ux) (perpendicular uy) • perpendicular v) := by
  simp only [divergence, rotate, perpendicular, Real.cos_add, Real.sin_add, Real.cos_sub,
    Real.sin_sub, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  constructor <;> ring

theorem part3 (α z : ℝ) (d dp : ℝ → ℝ) (vz : ℝ × ℝ)
    (hd : IntervalIntegrable d MeasureTheory.volume 0 z)
    (hdp : IntervalIntegrable dp MeasureTheory.volume 0 z) :
    verticalVelocity (fun t => Real.cos α * d t - Real.sin α * dp t) z • vz =
      (1 / 2 : ℝ) • rotate (-α)
        (verticalVelocity d z • vz - verticalVelocity dp z • perpendicular vz) +
      (1 / 2 : ℝ) • rotate α
        (verticalVelocity d z • vz + verticalVelocity dp z • perpendicular vz) := by
  have h : verticalVelocity (fun t => Real.cos α * d t - Real.sin α * dp t) z =
      Real.cos α * verticalVelocity d z - Real.sin α * verticalVelocity dp z := by
    unfold verticalVelocity
    rw [intervalIntegral.integral_sub (hd.const_mul _) (hdp.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [h]
  simp only [rotate, perpendicular, Real.cos_neg, Real.sin_neg, Prod.ext_iff, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  constructor <;> ring

theorem solution_main : type_of% @OMA.S_arxiv_2503_00991.main :=
  ⟨part1, part2, fun α z d dp vz hd hdp => part3 α z d dp vz hd hdp⟩

end OMA.P_arxiv_2503_00991

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00991.main :=
  OMA.P_arxiv_2503_00991.solution_main
