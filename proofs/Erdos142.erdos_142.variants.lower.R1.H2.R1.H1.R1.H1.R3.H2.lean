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

/- Stage 2: tetrahedron removal implies `Szemeredi4` (Solymosi)

`TetraRemoval` is the removal lemma for the tetrahedron `K4^(3)` in 4-partite 3-uniform
hypergraphs, all four parts a copy of one finite type `α` with `n` elements: a hypergraph with
fewer than `δ n^4` tetrahedra can lose at most `ε n^3` edges and become tetrahedron-free.
Vertices of a tetrahedron are `(w, x, y, z)`; face `k` omits the `k`-th vertex.

For `A` in `ZMod n` put the face `k` edges where `L_k ∈ A`, with
`L_1 = -x - 2y - 3z`, `L_2 = w - y - 2z`, `L_3 = 2w + x - z`, `L_4 = 3w + 2x + y`.
Then `L_k = a + (k - 1) d` with `d = w + x + y + z`, so a tetrahedron is a 4-AP of `A`.
If `A` has no 4-AP with `d ≠ 0` there are at most `n^3` tetrahedra, while the `|A| n^2`
tetrahedra with `d = 0` are edge-disjoint; removal then forces `|A| ≤ ε n`.
-/

open Finset

/-- Tetrahedron removal lemma for 4-partite 3-uniform hypergraphs. -/
def TetraRemoval : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] (E₁ E₂ E₃ E₄ : Finset (α × α × α)),
      (((Finset.univ : Finset (α × α × α × α)).filter fun v =>
          (v.2.1, v.2.2.1, v.2.2.2) ∈ E₁ ∧ (v.1, v.2.2.1, v.2.2.2) ∈ E₂ ∧
          (v.1, v.2.1, v.2.2.2) ∈ E₃ ∧ (v.1, v.2.1, v.2.2.1) ∈ E₄).card : ℝ) <
        δ * (Fintype.card α : ℝ) ^ 4 →
      ∃ F₁ F₂ F₃ F₄ : Finset (α × α × α), F₁ ⊆ E₁ ∧ F₂ ⊆ E₂ ∧ F₃ ⊆ E₃ ∧ F₄ ⊆ E₄ ∧
        ((F₁.card + F₂.card + F₃.card + F₄.card : ℕ) : ℝ) ≤ ε * (Fintype.card α : ℝ) ^ 3 ∧
        ∀ w x y z : α, (x, y, z) ∈ E₁ \ F₁ → (w, y, z) ∈ E₂ \ F₂ →
          (w, x, z) ∈ E₃ \ F₃ → (w, x, y) ∈ E₄ \ F₄ → False

theorem natCast_inj_of_lt {n a b : ℕ} (h : (a : ZMod n) = (b : ZMod n)) (ha : a < n)
    (hb : b < n) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem card_filter_le_of_injective {β : Type} [DecidableEq β] (P F : Finset β) (f : β → β)
    (hf : Function.Injective f) : (P.filter fun p => f p ∈ F).card ≤ F.card :=
  card_le_card_of_injOn f (fun _ hp => mem_coe.2 (mem_filter.1 (mem_coe.1 hp)).2)
    (fun _ _ _ _ h => hf h)

/-- Removal implies: a subset of `ZMod n` without a 4-AP of nonzero difference is small. -/
theorem zmod_bound (hR : TetraRemoval) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → ∀ A : Finset (ZMod n),
      (∀ a d : ZMod n, a ∈ A → a + d ∈ A → a + 2 * d ∈ A → a + 3 * d ∈ A → d = 0) →
      (A.card : ℝ) ≤ ε * n := by
  obtain ⟨δ, hδ, hrem⟩ := hR ε hε
  refine ⟨⌈1 / δ⌉₊ + 1, ?_⟩
  intro n hn hn0 A hA
  have : NeZero n := ⟨by omega⟩
  have hcard : Fintype.card (ZMod n) = n := ZMod.card n
  obtain ⟨E₁, hE₁⟩ : ∃ E : Finset (ZMod n × ZMod n × ZMod n),
      E = univ.filter fun t => -t.1 - 2 * t.2.1 - 3 * t.2.2 ∈ A := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E : Finset (ZMod n × ZMod n × ZMod n),
      E = univ.filter fun t => t.1 - t.2.1 - 2 * t.2.2 ∈ A := ⟨_, rfl⟩
  obtain ⟨E₃, hE₃⟩ : ∃ E : Finset (ZMod n × ZMod n × ZMod n),
      E = univ.filter fun t => 2 * t.1 + t.2.1 - t.2.2 ∈ A := ⟨_, rfl⟩
  obtain ⟨E₄, hE₄⟩ : ∃ E : Finset (ZMod n × ZMod n × ZMod n),
      E = univ.filter fun t => 3 * t.1 + 2 * t.2.1 + t.2.2 ∈ A := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (ZMod n × ZMod n × ZMod n × ZMod n),
      T = (univ : Finset (ZMod n × ZMod n × ZMod n × ZMod n)).filter fun v =>
          (v.2.1, v.2.2.1, v.2.2.2) ∈ E₁ ∧ (v.1, v.2.2.1, v.2.2.2) ∈ E₂ ∧
          (v.1, v.2.1, v.2.2.2) ∈ E₃ ∧ (v.1, v.2.1, v.2.2.1) ∈ E₄ := ⟨_, rfl⟩
  -- every tetrahedron has `d = 0`
  have htriv : ∀ v ∈ T, v.2.2.2 = -(v.1 + v.2.1 + v.2.2.1) := by
    intro v hv
    rw [hT] at hv
    obtain ⟨h1, h2, h3, h4⟩ := (mem_filter.1 hv).2
    rw [hE₁] at h1
    rw [hE₂] at h2
    rw [hE₃] at h3
    rw [hE₄] at h4
    have m1 := (mem_filter.1 h1).2
    have m2 := (mem_filter.1 h2).2
    have m3 := (mem_filter.1 h3).2
    have m4 := (mem_filter.1 h4).2
    dsimp only at m1 m2 m3 m4
    have hd := hA (-v.2.1 - 2 * v.2.2.1 - 3 * v.2.2.2) (v.1 + v.2.1 + v.2.2.1 + v.2.2.2) m1
      (by convert m2 using 1; ring) (by convert m3 using 1; ring) (by convert m4 using 1; ring)
    linear_combination hd
  have hTcard : (T.card : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h := card_le_card_of_injOn (s := T) (t := (univ : Finset (ZMod n × ZMod n × ZMod n)))
      (fun v => (v.1, v.2.1, v.2.2.1)) (fun v _ => mem_coe.2 (mem_univ _)) (by
        intro v hv v' hv' h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        have e := htriv v (mem_coe.1 hv)
        have e' := htriv v' (mem_coe.1 hv')
        refine Prod.ext h1 (Prod.ext h2 (Prod.ext h3 ?_))
        rw [e, e', h1, h2, h3])
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, hcard] at h
    have h3 : T.card ≤ n ^ 3 := by rw [pow_three]; exact h
    exact_mod_cast h3
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hδn : 1 < δ * n := by
    have h1 := Nat.le_ceil (1 / δ)
    have h2 : ((⌈1 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    have h3 : 1 / δ < n := by linarith
    rw [div_lt_iff₀ hδ] at h3
    linarith
  have hsmall : (T.card : ℝ) < δ * (Fintype.card (ZMod n) : ℝ) ^ 4 := by
    rw [hcard]
    have h3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    have : (n : ℝ) ^ 3 < δ * (n : ℝ) ^ 4 := by nlinarith
    linarith
  rw [hT] at hsmall
  obtain ⟨F₁, F₂, F₃, F₄, -, -, -, -, hFcard, hkill⟩ := hrem (ZMod n) E₁ E₂ E₃ E₄ hsmall
  -- the edge-disjoint trivial tetrahedra `(w, x, y, -(w + x + y))`
  obtain ⟨P, hP⟩ : ∃ P : Finset (ZMod n × ZMod n × ZMod n),
      P = univ.filter fun p => 3 * p.1 + 2 * p.2.1 + p.2.2 ∈ A := ⟨_, rfl⟩
  have hPcard : (A.card : ℝ) * (n : ℝ) ^ 2 ≤ P.card := by
    have h := card_le_card_of_injOn
      (s := (univ : Finset (ZMod n)) ×ˢ ((univ : Finset (ZMod n)) ×ˢ A)) (t := P)
      (fun q => (q.1, q.2.1, q.2.2 - 3 * q.1 - 2 * q.2.1)) (by
        intro q hq
        have hq' : q ∈ (univ : Finset (ZMod n)) ×ˢ ((univ : Finset (ZMod n)) ×ˢ A) :=
          mem_coe.1 hq
        have hq2 : q.2.2 ∈ A := (mem_product.1 (mem_product.1 hq').2).2
        refine mem_coe.2 ?_
        rw [hP]
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        dsimp only
        convert hq2 using 1
        ring) (by
        intro q _ q' _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        refine Prod.ext h1 (Prod.ext h2 ?_)
        rw [h1, h2] at h3
        linear_combination h3)
    rw [card_product, card_product, card_univ, hcard] at h
    have h' : A.card * n ^ 2 ≤ P.card := by
      calc A.card * n ^ 2 = n * (n * A.card) := by ring
        _ ≤ P.card := h
    exact_mod_cast h'
  have hface : ∀ p ∈ P, (p.2.1, p.2.2, -(p.1 + p.2.1 + p.2.2)) ∈ E₁ ∧
      (p.1, p.2.2, -(p.1 + p.2.1 + p.2.2)) ∈ E₂ ∧ (p.1, p.2.1, -(p.1 + p.2.1 + p.2.2)) ∈ E₃ ∧
      (p.1, p.2.1, p.2.2) ∈ E₄ := by
    intro p hp
    rw [hP] at hp
    have h := (mem_filter.1 hp).2
    rw [hE₁, hE₂, hE₃, hE₄]
    refine ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2 ⟨mem_univ _, ?_⟩,
      mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩ <;>
    · dsimp only
      first
        | exact h
        | (convert h using 1; ring)
  obtain ⟨P₁, hP₁⟩ : ∃ Q : Finset (ZMod n × ZMod n × ZMod n),
      Q = P.filter fun p => (p.2.1, p.2.2, -(p.1 + p.2.1 + p.2.2)) ∈ F₁ := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ Q : Finset (ZMod n × ZMod n × ZMod n),
      Q = P.filter fun p => (p.1, p.2.2, -(p.1 + p.2.1 + p.2.2)) ∈ F₂ := ⟨_, rfl⟩
  obtain ⟨P₃, hP₃⟩ : ∃ Q : Finset (ZMod n × ZMod n × ZMod n),
      Q = P.filter fun p => (p.1, p.2.1, -(p.1 + p.2.1 + p.2.2)) ∈ F₃ := ⟨_, rfl⟩
  obtain ⟨P₄, hP₄⟩ : ∃ Q : Finset (ZMod n × ZMod n × ZMod n),
      Q = P.filter fun p => (p.1, p.2.1, p.2.2) ∈ F₄ := ⟨_, rfl⟩
  have hcov : P ⊆ P₁ ∪ P₂ ∪ P₃ ∪ P₄ := by
    intro p hp
    obtain ⟨e1, e2, e3, e4⟩ := hface p hp
    rw [hP₁, hP₂, hP₃, hP₄, mem_union, mem_union, mem_union, mem_filter, mem_filter,
      mem_filter, mem_filter]
    by_cases h1 : (p.2.1, p.2.2, -(p.1 + p.2.1 + p.2.2)) ∈ F₁
    · exact Or.inl (Or.inl (Or.inl ⟨hp, h1⟩))
    by_cases h2 : (p.1, p.2.2, -(p.1 + p.2.1 + p.2.2)) ∈ F₂
    · exact Or.inl (Or.inl (Or.inr ⟨hp, h2⟩))
    by_cases h3 : (p.1, p.2.1, -(p.1 + p.2.1 + p.2.2)) ∈ F₃
    · exact Or.inl (Or.inr ⟨hp, h3⟩)
    by_cases h4 : (p.1, p.2.1, p.2.2) ∈ F₄
    · exact Or.inr ⟨hp, h4⟩
    exact (hkill p.1 p.2.1 p.2.2 (-(p.1 + p.2.1 + p.2.2)) (mem_sdiff.2 ⟨e1, h1⟩)
      (mem_sdiff.2 ⟨e2, h2⟩) (mem_sdiff.2 ⟨e3, h3⟩) (mem_sdiff.2 ⟨e4, h4⟩)).elim
  have k1 : P₁.card ≤ F₁.card := by
    rw [hP₁]
    refine card_filter_le_of_injective P F₁
      (fun p => (p.2.1, p.2.2, -(p.1 + p.2.1 + p.2.2))) ?_
    intro p q h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Prod.ext (by linear_combination -h3 - h1 - h2) (Prod.ext h1 h2)
  have k2 : P₂.card ≤ F₂.card := by
    rw [hP₂]
    refine card_filter_le_of_injective P F₂
      (fun p => (p.1, p.2.2, -(p.1 + p.2.1 + p.2.2))) ?_
    intro p q h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Prod.ext h1 (Prod.ext (by linear_combination -h3 - h1 - h2) h2)
  have k3 : P₃.card ≤ F₃.card := by
    rw [hP₃]
    refine card_filter_le_of_injective P F₃
      (fun p => (p.1, p.2.1, -(p.1 + p.2.1 + p.2.2))) ?_
    intro p q h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Prod.ext h1 (Prod.ext h2 (by linear_combination -h3 - h1 - h2))
  have k4 : P₄.card ≤ F₄.card := by
    rw [hP₄]
    exact card_filter_le_of_injective P F₄ (fun p => (p.1, p.2.1, p.2.2)) (fun p q h => h)
  have hsum : P.card ≤ F₁.card + F₂.card + F₃.card + F₄.card := by
    have c := card_le_card hcov
    have u1 := card_union_le (P₁ ∪ P₂ ∪ P₃) P₄
    have u2 := card_union_le (P₁ ∪ P₂) P₃
    have u3 := card_union_le P₁ P₂
    omega
  have hsumR : (P.card : ℝ) ≤ ((F₁.card + F₂.card + F₃.card + F₄.card : ℕ) : ℝ) := by
    exact_mod_cast hsum
  rw [hcard] at hFcard
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hfin : (A.card : ℝ) * (n : ℝ) ^ 2 ≤ (ε * n) * (n : ℝ) ^ 2 := by
    have : ε * (n : ℝ) ^ 3 = (ε * n) * (n : ℝ) ^ 2 := by ring
    linarith
  exact le_of_mul_le_mul_right hfin hn2

/-- Transfer from `ZMod (2N + 1)` to `[1, N]`: no wraparound since `2N < 2N + 1`. -/
theorem szemeredi4_of_removal (hR : TetraRemoval) : Szemeredi4 := by
  intro δ hδ
  obtain ⟨n₀, hn₀⟩ := zmod_bound hR (δ / 4) (by positivity)
  refine ⟨n₀ + 1, ?_⟩
  intro N S hN hS hcardS
  by_contra hfree
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * N + 1 := ⟨_, rfl⟩
  have hlt : ∀ s ∈ S, s ≤ N ∧ 1 ≤ s := fun s hs => by
    have := mem_Icc.1 (hS hs)
    omega
  have hcast : ∀ a b : ℕ, a ≤ 2 * N → b ≤ 2 * N → (a : ZMod n) = (b : ZMod n) → a = b :=
    fun a b ha hb h => natCast_inj_of_lt h (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A : Finset (ZMod n), A = S.image fun s : ℕ => (s : ZMod n) := ⟨_, rfl⟩
  have hAcard : A.card = S.card := by
    rw [hA]
    refine card_image_of_injOn ?_
    intro a ha b hb h
    have ba := hlt a (mem_coe.1 ha)
    have bb := hlt b (mem_coe.1 hb)
    exact hcast a b (by omega) (by omega) h
  have hAfree : ∀ a d : ZMod n, a ∈ A → a + d ∈ A → a + 2 * d ∈ A → a + 3 * d ∈ A → d = 0 := by
    intro a d h0 h1 h2 h3
    simp only [hA, mem_image] at h0 h1 h2 h3
    obtain ⟨s0, hs0, e0⟩ := h0
    obtain ⟨s1, hs1, e1⟩ := h1
    obtain ⟨s2, hs2, e2⟩ := h2
    obtain ⟨s3, hs3, e3⟩ := h3
    have b0 := hlt s0 hs0
    have b1 := hlt s1 hs1
    have b2 := hlt s2 hs2
    have b3 := hlt s3 hs3
    have q1 : s0 + s2 = 2 * s1 :=
      hcast _ _ (by omega) (by omega) (by push_cast; rw [e0, e1, e2]; ring)
    have q2 : s1 + s3 = 2 * s2 :=
      hcast _ _ (by omega) (by omega) (by push_cast; rw [e1, e2, e3]; ring)
    have hd : d = (s1 : ZMod n) - (s0 : ZMod n) := by rw [e0, e1]; ring
    rcases lt_trichotomy s0 s1 with h | h | h
    · exfalso
      apply hfree
      refine ⟨s0, s1 - s0, by omega, ?_⟩
      intro i hi
      interval_cases i
      · rw [show s0 + 0 * (s1 - s0) = s0 by omega]; exact hs0
      · rw [show s0 + 1 * (s1 - s0) = s1 by omega]; exact hs1
      · rw [show s0 + 2 * (s1 - s0) = s2 by omega]; exact hs2
      · rw [show s0 + 3 * (s1 - s0) = s3 by omega]; exact hs3
    · rw [hd, h, sub_self]
    · exfalso
      apply hfree
      refine ⟨s3, s0 - s1, by omega, ?_⟩
      intro i hi
      interval_cases i
      · rw [show s3 + 0 * (s0 - s1) = s3 by omega]; exact hs3
      · rw [show s3 + 1 * (s0 - s1) = s2 by omega]; exact hs2
      · rw [show s3 + 2 * (s0 - s1) = s1 by omega]; exact hs1
      · rw [show s3 + 3 * (s0 - s1) = s0 by omega]; exact hs0
  have hb := hn₀ n (by omega) (by omega) A hAfree
  rw [hAcard] at hb
  have hnR : (n : ℝ) = 2 * N + 1 := by rw [hn]; push_cast; ring
  rw [hnR] at hb
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  nlinarith [mul_le_mul_of_nonneg_left hN1 hδ.le]

theorem h2_of_removal (hR : TetraRemoval) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R3.H2 :=
  h2_of_szemeredi4 (szemeredi4_of_removal hR)

end OMA
