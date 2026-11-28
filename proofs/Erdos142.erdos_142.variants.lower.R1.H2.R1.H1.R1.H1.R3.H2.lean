import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3
import Mathlib

/-!
Step H2 of reduction R3 of `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1` (PR 37761):
a 4-AP-free subset of `[1, N]` with density at least `exp (-J)` forces `log log N` to be bounded.

This is a consequence of qualitative Szemeredi for 4-term progressions (`OMA.Szemeredi4`):
take `delta = exp (-J)`; above the threshold `N0` the set would contain a 4-AP, and below it
`log log N < log log N0 + 1`.

Stage 1: the wrapper, with `OMA.Szemeredi4` as a hypothesis.
-/

namespace OMA

/-- Qualitative Szemeredi theorem for 4-term arithmetic progressions in `[1, N]`. This is also
verbatim the H2 of the competing reduction PR 37685. -/
def Szemeredi4 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ (N : ℕ) (S : Finset ℕ),
    N₀ ≤ N → S ⊆ Finset.Icc 1 N → δ * (N : ℝ) ≤ (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S

theorem h2_of_szemeredi4 (h : Szemeredi4) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3.H2 := by
  intro J
  obtain ⟨N₀, hN₀⟩ := h (Real.exp (-(J : ℝ))) (Real.exp_pos _)
  refine ⟨Real.log (Real.log ((max N₀ 2 : ℕ) : ℝ)) + 1, ?_⟩
  intro N S hN hS hfree hcard
  by_cases hbig : N₀ ≤ N
  · exact absurd (hN₀ N S hbig hS (by rw [mul_comm]; exact hcard)) hfree
  · have hlt : N < N₀ := Nat.lt_of_not_le hbig
    have hle : (N : ℝ) ≤ ((max N₀ 2 : ℕ) : ℝ) := by
      exact_mod_cast le_trans hlt.le (le_max_left _ _)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogN : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hll : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log ((max N₀ 2 : ℕ) : ℝ)) :=
      Real.log_le_log hlogN (Real.log_le_log hNpos hle)
    linarith

end OMA
