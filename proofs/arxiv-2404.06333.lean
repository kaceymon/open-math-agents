import OMAStatements.S_arxiv_2404_06333
import Mathlib

namespace OMA.P_arxiv_2404_06333

theorem delta_cancel (Δ : LaurentSeries ℚ) (h : Δ ≠ 0) :
    Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = 1 := by
  rw [← zpow_one_add₀ h, ← zpow_add₀ h]
  norm_num

theorem solution_main : type_of% @OMA.S_arxiv_2404_06333.main := by
  intro Δ k a hΔ ι C
  have key : C (1 / 2) * Δ * C (k : ℚ) * Δ ^ (-16 : ℤ) *
      ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) * C 8 * Δ ^ (15 : ℤ) =
      ι (PowerSeries.C ((1 / 2) * (k : ℚ) * 8) *
        (PowerSeries.C (1 / 12) + PowerSeries.X * a)) *
        (Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ)) := by
    simp only [C, RingHom.comp_apply, map_mul]
    ring
  rw [key, delta_cancel Δ hΔ, mul_one]
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]
  rw [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_zero_C,
    PowerSeries.coeff_zero_X_mul]
  ring

end OMA.P_arxiv_2404_06333

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06333.main :=
  OMA.P_arxiv_2404_06333.solution_main
