import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2
import Mathlib

/-!
# Gowers' structural inverse step for Erdős 138, split into four stages

Target: hypothesis H3 of reduction `Erdos138.erdos_138.variants.upper.R1.H2.R2` (PR 35860).
Many Fourier-biased order-(k-3) derivatives of the balanced function `f = 1_A - δ 1_[1,N]`
must yield a partition of `[1, N]` into progressions with absolute discrepancy `4ηN`.

The four hypotheses follow the k = 4 argument of Gowers (GAFA 8, 1998), run in one
derivative direction `j`, with the higher-degree integration of Gowers (GAFA 11, 2001, §18)
isolated in the third step:

1. Energy. Choosing a biased frequency `ξ t` for each biased `t`, the graph of `ξ` has many
   additive quadruples inside the slices `s ↦ Function.update t j s`.
2. Additive combinatorics. Balog-Szemerédi-Gowers on each slice, then a Freiman or
   Bogolyubov-Ruzsa argument in `ZMod P` (Sanders' quasi-polynomial bounds suffice), make the
   frequency affine `α + i u` on a long progression `s + i r` of the slice, still biased on a
   positive proportion of it.
3. Integration. Combining the slices (Gowers §18 for k ≥ 5) gives correlation of the
   interval function `g` with polynomial phases of degree at most `k - 2` on the cells of a
   partition of `[1, N]` into long progressions.
4. Weyl and Dirichlet. Chopping each cell into subprogressions on which the phase is nearly
   constant converts the correlation into absolute discrepancy, with few enough cells.

The thresholds `θ₁ = 2^-(2^(2^(k+4)))`, `θ₂ = 2^-(2^(2^(k+7)))`, `θ₃ = 2^-(2^(2·2^(k+7)))` sit on
the same scale as `η = 2^-(2^(3·2^(k+7)))`, so each stage may lose a polynomial factor of
degree up to `2^(2^(k+7))`. The proof of `main` is pure composition.
-/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1

/-- Energy: biased frequencies have many additive quadruples within slices of one direction. -/
def H1 : Prop :=
  ∀ (k N P : ℕ) [NeZero P], 4 ≤ k → 2 ^ (2 ^ (2 ^ (2 ^ (k+8)))) ≤ N →
    P.Prime → 2*N < P → P ≤ 4*N → ∀ A : Finset ℕ, A ⊆ Icc 1 N → N ≤ 2*A.card →
    let δ : ℝ := (A.card : ℝ) / N
    let f (x : ZMod P) : ℝ := (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 N then 1 else 0)
    let D (t : Fin (k-3) → ZMod P) (x : ZMod P) :=
      ∏ w : Fin (k-3) → Bool, f (x + ∑ j, if w j then t j else 0)
    let τ : ℝ := (1 / (256 * (k : ℝ)^2 * (2 : ℝ)^k)) ^ (2 ^ (k-1))
    let η : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7))))⁻¹
    let θ₁ : ℝ := ((2 : ℝ) ^ (2 ^ (2 ^ (k+4))))⁻¹
    2 < (N : ℝ)^η →
    τ/2 * (Fintype.card (Fin (k-3) → ZMod P) : ℝ) ≤
      ((univ.filter (fun t : Fin (k-3) → ZMod P => ∃ ξ : ZMod P,
          τ/2 ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) ξ / (P : ℂ)‖^2)).card : ℝ) →
    ∃ (j : Fin (k-3)) (T : Finset (Fin (k-3) → ZMod P)) (ξ : (Fin (k-3) → ZMod P) → ZMod P),
      (∀ t ∈ T, θ₁ ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) (ξ t) / (P : ℂ)‖^2) ∧
      θ₁ * (P : ℝ)^k ≤ ((univ.filter (fun q : (Fin (k-3) → ZMod P) × ZMod P × ZMod P × ZMod P =>
        Function.update q.1 j q.2.1 ∈ T ∧ Function.update q.1 j q.2.2.1 ∈ T ∧
        Function.update q.1 j q.2.2.2 ∈ T ∧
        Function.update q.1 j (q.2.1 + q.2.2.1 - q.2.2.2) ∈ T ∧
        ξ (Function.update q.1 j q.2.1) + ξ (Function.update q.1 j q.2.2.1) =
          ξ (Function.update q.1 j q.2.2.2) +
            ξ (Function.update q.1 j (q.2.1 + q.2.2.1 - q.2.2.2)))).card : ℝ)

/-- Balog-Szemerédi-Gowers and Bogolyubov-Ruzsa: affine frequencies on long progressions. -/
def H2 : Prop :=
  ∀ (k N P : ℕ) [NeZero P], 4 ≤ k → 2 ^ (2 ^ (2 ^ (2 ^ (k+8)))) ≤ N →
    P.Prime → 2*N < P → P ≤ 4*N → ∀ A : Finset ℕ, A ⊆ Icc 1 N → N ≤ 2*A.card →
    let δ : ℝ := (A.card : ℝ) / N
    let f (x : ZMod P) : ℝ := (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 N then 1 else 0)
    let D (t : Fin (k-3) → ZMod P) (x : ZMod P) :=
      ∏ w : Fin (k-3) → Bool, f (x + ∑ j, if w j then t j else 0)
    let η : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7))))⁻¹
    let θ₁ : ℝ := ((2 : ℝ) ^ (2 ^ (2 ^ (k+4))))⁻¹
    let θ₂ : ℝ := ((2 : ℝ) ^ (2 ^ (2 ^ (k+7))))⁻¹
    2 < (N : ℝ)^η →
    (∃ (j : Fin (k-3)) (T : Finset (Fin (k-3) → ZMod P)) (ξ : (Fin (k-3) → ZMod P) → ZMod P),
      (∀ t ∈ T, θ₁ ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) (ξ t) / (P : ℂ)‖^2) ∧
      θ₁ * (P : ℝ)^k ≤ ((univ.filter (fun q : (Fin (k-3) → ZMod P) × ZMod P × ZMod P × ZMod P =>
        Function.update q.1 j q.2.1 ∈ T ∧ Function.update q.1 j q.2.2.1 ∈ T ∧
        Function.update q.1 j q.2.2.2 ∈ T ∧
        Function.update q.1 j (q.2.1 + q.2.2.1 - q.2.2.2) ∈ T ∧
        ξ (Function.update q.1 j q.2.1) + ξ (Function.update q.1 j q.2.2.1) =
          ξ (Function.update q.1 j q.2.2.2) +
            ξ (Function.update q.1 j (q.2.1 + q.2.2.1 - q.2.2.2)))).card : ℝ)) →
    ∃ j : Fin (k-3), θ₂ * (P : ℝ)^(k-3) ≤ ((univ.filter (fun t : Fin (k-3) → ZMod P =>
      ∃ (s r α u : ZMod P) (L : ℕ), r ≠ 0 ∧ (P : ℝ)^θ₂ ≤ L ∧
        θ₂ * L ≤ (((range L).filter (fun i => θ₂ ≤
          ‖ZMod.dft (fun x => (D (Function.update t j (s + (i : ZMod P) * r)) x : ℂ))
            (α + (i : ZMod P) * u) / (P : ℂ)‖^2)).card : ℝ))).card : ℝ)

/-- Integration: polynomial-phase correlation on a partition into long progressions. -/
def H3 : Prop :=
  ∀ (k N P : ℕ) [NeZero P], 4 ≤ k → 2 ^ (2 ^ (2 ^ (2 ^ (k+8)))) ≤ N →
    P.Prime → 2*N < P → P ≤ 4*N → ∀ A : Finset ℕ, A ⊆ Icc 1 N → N ≤ 2*A.card →
    let δ : ℝ := (A.card : ℝ) / N
    let f (x : ZMod P) : ℝ := (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 N then 1 else 0)
    let D (t : Fin (k-3) → ZMod P) (x : ZMod P) :=
      ∏ w : Fin (k-3) → Bool, f (x + ∑ j, if w j then t j else 0)
    let η : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7))))⁻¹
    let g (x : ℕ) : ℝ := (if x ∈ A then 1 else 0) - δ * (if x ∈ Icc 1 N then 1 else 0)
    let θ₂ : ℝ := ((2 : ℝ) ^ (2 ^ (2 ^ (k+7))))⁻¹
    let θ₃ : ℝ := ((2 : ℝ) ^ (2 ^ (2 * 2 ^ (k+7))))⁻¹
    2 < (N : ℝ)^η →
    (∃ j : Fin (k-3), θ₂ * (P : ℝ)^(k-3) ≤ ((univ.filter (fun t : Fin (k-3) → ZMod P =>
      ∃ (s r α u : ZMod P) (L : ℕ), r ≠ 0 ∧ (P : ℝ)^θ₂ ≤ L ∧
        θ₂ * L ≤ (((range L).filter (fun i => θ₂ ≤
          ‖ZMod.dft (fun x => (D (Function.update t j (s + (i : ZMod P) * r)) x : ℂ))
            (α + (i : ZMod P) * u) / (P : ℂ)‖^2)).card : ℝ))).card : ℝ)) →
    ∃ (m : ℕ) (a d L : Fin m → ℕ) (c : Fin m → Fin (k-1) → ℝ),
      let Q (t : Fin m) := (range (L t)).image (fun j => a t + j*d t)
      (∀ t, 0 < d t) ∧ (Set.univ : Set (Fin m)).PairwiseDisjoint Q ∧
      univ.biUnion Q = Icc 1 N ∧ (∀ t, (N : ℝ)^θ₃ ≤ L t) ∧
      θ₃ * N ≤ ∑ t, ‖∑ i ∈ range (L t), (g (a t + i * d t) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ e : Fin (k-1), c t e * (i : ℝ) ^ (e : ℕ) : ℝ) : ℂ))‖

/-- Weyl and Dirichlet: nearly constant phases give absolute discrepancy with few cells. -/
def H4 : Prop :=
  ∀ (k N P : ℕ) [NeZero P], 4 ≤ k → 2 ^ (2 ^ (2 ^ (2 ^ (k+8)))) ≤ N →
    P.Prime → 2*N < P → P ≤ 4*N → ∀ A : Finset ℕ, A ⊆ Icc 1 N → N ≤ 2*A.card →
    let δ : ℝ := (A.card : ℝ) / N
    let η : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7))))⁻¹
    let g (x : ℕ) : ℝ := (if x ∈ A then 1 else 0) - δ * (if x ∈ Icc 1 N then 1 else 0)
    let θ₃ : ℝ := ((2 : ℝ) ^ (2 ^ (2 * 2 ^ (k+7))))⁻¹
    2 < (N : ℝ)^η →
    (∃ (m : ℕ) (a d L : Fin m → ℕ) (c : Fin m → Fin (k-1) → ℝ),
      let Q (t : Fin m) := (range (L t)).image (fun j => a t + j*d t)
      (∀ t, 0 < d t) ∧ (Set.univ : Set (Fin m)).PairwiseDisjoint Q ∧
      univ.biUnion Q = Icc 1 N ∧ (∀ t, (N : ℝ)^θ₃ ≤ L t) ∧
      θ₃ * N ≤ ∑ t, ‖∑ i ∈ range (L t), (g (a t + i * d t) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ e : Fin (k-1), c t e * (i : ℝ) ^ (e : ℕ) : ℝ) : ℂ))‖) →
    ∃ (m : ℕ) (a d L : Fin m → ℕ),
      let Q (t : Fin m) := (range (L t)).image (fun j => a t + j*d t)
      (∀ t, 0 < d t) ∧ (Set.univ : Set (Fin m)).PairwiseDisjoint Q ∧
      univ.biUnion Q = Icc 1 N ∧
      (m : ℝ) * ((N : ℝ)^η + 1) ≤ η*N ∧
      4*η*N ≤ ∑ t, |((A ∩ Q t).card : ℝ) - δ*(L t : ℝ)|

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4 k N P _ hk hN hp hPN hPN' A hA hdense _ _ _ _ _ hη hbias
  exact h4 k N P hk hN hp hPN hPN' A hA hdense hη
    (h3 k N P hk hN hp hPN hPN' A hA hdense hη
      (h2 k N P hk hN hp hPN hPN' A hA hdense hη
        (h1 k N P hk hN hp hPN hPN' A hA hdense hη hbias)))

end OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1
