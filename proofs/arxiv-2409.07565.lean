import OMAStatements.S_arxiv_2409_07565
import Mathlib

namespace OMA.P_arxiv_2409_07565

open Filter
open scoped Topology
open OMA.S_arxiv_2409_07565

theorem part1 {R : Type} [Ring R] [Algebra ℝ R] (tr : R →ₗ[ℝ] ℝ)
    (hc : ∀ U V, tr (U * V) = tr (V * U)) (g : ℝ) (A B : R) :
    doubleAction tr g A B =
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A + B)) +
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A - B)) := by
  have hr2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hr4 : ((Real.sqrt 2)⁻¹) ^ 4 = 1 / 4 := by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, hr2]; norm_num
  have e2 : (A + B) ^ 2 + (A - B) ^ 2 = (A ^ 2 + B ^ 2) + (A ^ 2 + B ^ 2) := by
    noncomm_ring
  have e4 : (A + B) ^ 4 + (A - B) ^ 4 =
      ((A ^ 4 + B ^ 4) + (A ^ 4 + B ^ 4)) +
      ((A * A * B * B + A * A * B * B) + (A * B * A * B + A * B * A * B) +
       (A * B * B * A + A * B * B * A) + (B * A * A * B + B * A * A * B) +
       (B * A * B * A + B * A * B * A) + (B * B * A * A + B * B * A * A)) := by
    noncomm_ring
  have t1 : tr (A * A * B * B) = tr (A ^ 2 * B ^ 2) := by
    simp only [sq, mul_assoc]
  have t2 : tr (A * B * B * A) = tr (A ^ 2 * B ^ 2) := by
    rw [hc, ← t1]; simp only [mul_assoc]
  have t3 : tr (B * A * A * B) = tr (A ^ 2 * B ^ 2) := by
    calc tr (B * A * A * B) = tr (B * (A * A * B)) := by simp only [mul_assoc]
      _ = tr (A * A * B * B) := hc _ _
      _ = _ := t1
  have t4 : tr (B * B * A * A) = tr (A ^ 2 * B ^ 2) := by
    calc tr (B * B * A * A) = tr ((B * B) * (A * A)) := by simp only [mul_assoc]
      _ = tr ((A * A) * (B * B)) := hc _ _
      _ = tr (A * A * B * B) := by simp only [mul_assoc]
      _ = _ := t1
  have t5 : tr (B * A * B * A) = tr (A * B * A * B) := by
    rw [hc]; simp only [mul_assoc]
  have s2 : tr ((A + B) ^ 2) + tr ((A - B) ^ 2) = 2 * tr (A ^ 2 + B ^ 2) := by
    rw [← map_add, e2, map_add]; ring
  have s4 : tr ((A + B) ^ 4) + tr ((A - B) ^ 4) =
      2 * tr (A ^ 4 + B ^ 4) + 8 * tr (A ^ 2 * B ^ 2) + 4 * tr (A * B * A * B) := by
    rw [← map_add, e4]
    simp only [map_add, t1, t2, t3, t4, t5]
    ring
  unfold singleAction doubleAction
  simp only [smul_pow, map_smul, smul_eq_mul, hr2, hr4]
  linear_combination (-1 / 4 : ℝ) * s2 - (g / 8) * s4

theorem part2 (g : ℝ) (hg : critical < g) (hg0 : g ≠ 0) :
    freeEnergyDerivative g = (secondMoment g - 1) / (2 * g) := by
  unfold freeEnergyDerivative secondMoment
  unfold critical at hg
  have hpos : 0 ≤ 1 + 24 * g := by linarith
  set s := Real.sqrt (1 + 24 * g) with hs
  have hs2 : s ^ 2 = 1 + 24 * g := Real.sq_sqrt hpos
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hgs : g = (s ^ 2 - 1) / 24 := by rw [hs2]; ring
  have hne : s ^ 2 - 1 ≠ 0 := by
    intro h; apply hg0; rw [hgs, h]; ring
  have h1 : 1 + s ≠ 0 := by positivity
  simp only []
  rw [hgs]
  field_simp
  ring

theorem key (k t : ℝ) (ht : 0 < t) (hk : k = Real.sqrt 24) :
    Real.sqrt (1 + 24 * (critical + t ^ 2)) = k * t := by
  unfold critical
  rw [show (1:ℝ) + 24 * (-1 / 24 + t ^ 2) = 24 * t ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq ht.le, hk]

theorem sqrt_tendsto : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  simpa using this

theorem eventually_sq (P : ℝ → Prop) (hP : ∀ t : ℝ, 0 < t → P (t ^ 2)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), P h := by
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : (0:ℝ) < h := hh
  have := hP (Real.sqrt h) (Real.sqrt_pos.mpr hh')
  rwa [Real.sq_sqrt hh'.le] at this

theorem part4 : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 0) := by
  set k := Real.sqrt 24 with hk
  have hk0 : 0 < k := by positivity
  let G : ℝ → ℝ := fun t => (12 * k ^ 2 * t + 4 * k ^ 3 * t ^ 2) / (1 + k * t) ^ 3
  have hG : Tendsto G (𝓝 0) (𝓝 (G 0)) := by
    apply Tendsto.div
    · exact (Continuous.tendsto (by fun_prop) 0)
    · exact (Continuous.tendsto (by fun_prop) 0)
    · simp
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0] at hG
  refine (hG.comp sqrt_tendsto).congr' ?_
  apply eventually_sq (fun h => (G ∘ Real.sqrt) h =
    (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h)
  intro t ht
  simp only [Function.comp, G, freeEnergyDerivative]
  rw [key k t ht hk, Real.sqrt_sq ht.le]
  have h1 : 1 + k * t ≠ 0 := by positivity
  field_simp
  ring

theorem part5 : Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4 - 288 * h) /
        (h * Real.sqrt h))
      (𝓝[>] 0) (𝓝 (-768 * Real.sqrt 24)) := by
  set k := Real.sqrt 24 with hk
  have hk0 : 0 < k := by positivity
  have hk2 : k ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  let G : ℝ → ℝ := fun t => k ^ 3 * (-32 - 36 * k * t - 12 * k ^ 2 * t ^ 2) / (1 + k * t) ^ 3
  have hG : Tendsto G (𝓝 0) (𝓝 (G 0)) := by
    apply Tendsto.div
    · exact (Continuous.tendsto (by fun_prop) 0)
    · exact (Continuous.tendsto (by fun_prop) 0)
    · simp
  have hG0 : G 0 = -768 * k := by
    simp only [G]
    have : k ^ 3 = 24 * k := by rw [pow_succ, hk2, mul_comm]
    rw [this]; ring
  rw [hG0] at hG
  refine (hG.comp sqrt_tendsto).congr' ?_
  apply eventually_sq (fun h => (G ∘ Real.sqrt) h =
    (freeEnergyDerivative (critical + h) + 4 - 288 * h) / (h * Real.sqrt h))
  intro t ht
  simp only [Function.comp, G, freeEnergyDerivative]
  rw [key k t ht hk, Real.sqrt_sq ht.le]
  have h1 : 1 + k * t ≠ 0 := by positivity
  rw [show (288:ℝ) = 12 * k ^ 2 by linarith [hk2]]
  field_simp
  ring

theorem part3 (c d : ℝ) (hT : Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) - c) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 d)) : c = -4 ∧ d = 0 := by
  have h4 := part4
  have hdiff := (hT.sub h4).mul sqrt_tendsto
  simp only [sub_zero, mul_zero] at hdiff
  have hconst : Tendsto (fun _ : ℝ => -4 - c) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : (0:ℝ) < Real.sqrt h := Real.sqrt_pos.mpr hh
    field_simp
    ring
  have hc : -4 - c = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  have hc' : c = -4 := by linarith
  refine ⟨hc', ?_⟩
  subst hc'
  have : (fun h : ℝ => (freeEnergyDerivative (critical + h) - -4) / Real.sqrt h) =
      (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h) := by
    funext h; ring
  rw [this] at hT
  exact tendsto_nhds_unique hT h4

theorem solution_main : type_of% @OMA.S_arxiv_2409_07565.main :=
  ⟨fun tr hc g A B => part1 tr hc g A B, part2, part3, part4, part5⟩

end OMA.P_arxiv_2409_07565

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_07565.main :=
  OMA.P_arxiv_2409_07565.solution_main
