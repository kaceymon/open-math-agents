import OMAStatements.S_oeis_a319197
import Mathlib

/-!
Proof for A319197.

`F(3 * 2^(j+1))` is divisible by `2^(j+3)`: for `j = 0` it is `F(6) = 8`, and doubling the index
multiplies by `2 F(k+1) - F(k)`, which is even because `F(k)` is (`3 ∣ k`). Then
`F(3 * 2^(j+1)) ∣ F(3 * 2^(j+1) * m)`.
-/

namespace OMA.S_oeis_a319197

theorem key : ∀ j : ℕ, 2 ^ (j + 3) ∣ Nat.fib (2 ^ (j + 1) * 3)
  | 0 => by decide
  | j + 1 => by
    have h := key j
    rw [show 2 ^ (j + 1 + 1) * 3 = 2 * (2 ^ (j + 1) * 3) by ring, Nat.fib_two_mul]
    have he : 2 ∣ Nat.fib (2 ^ (j + 1) * 3) :=
      dvd_trans (dvd_pow_self 2 (by omega : j + 3 ≠ 0)) h
    have h2 : 2 ∣ 2 * Nat.fib (2 ^ (j + 1) * 3 + 1) - Nat.fib (2 ^ (j + 1) * 3) :=
      Nat.dvd_sub (dvd_mul_right 2 _) he
    rw [show j + 1 + 3 = (j + 3) + 1 by ring, pow_succ]
    exact mul_dvd_mul h h2

end OMA.S_oeis_a319197

open OMA.S_oeis_a319197 in
theorem OMA.solution : type_of% @OMA.S_oeis_a319197.main := by
  intro n m hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  rw [show j + 3 - 2 = j + 1 by omega]
  exact dvd_trans (key j) (Nat.fib_dvd _ _ (dvd_mul_right _ m))
