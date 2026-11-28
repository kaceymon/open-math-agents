import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3
import Mathlib

/-!
Extracting a progression-free subset (step H2 of reduction R3 of
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1`).

* `OMA.caro_wei`: Caro-Wei, proved by greedy removal of a vertex of minimum degree together with
  its neighbourhood: every graph on `A` has an independent set of size at least
  `sum over v of 1 / (deg v + 1)`.
* `OMA.turan_bound`: with Cauchy-Schwarz (`sq_sum_div_le_sum_sq_div`) this gives
  `|A| ^ 2 <= |B| * (|A| + sum of degrees)`.
* `OMA.extract`: for odd `p`, join `x` and `x + d` whenever `(x, d)` is a nonconstant progression in `A`
  with `2 * d.val < p`. Reversal `(a, d) -> (a + (k - 1) d, -d)` maps these short-step
  progressions injectively to long-step ones, so the degree sum is at most the number of
  nonconstant progressions. Every nonconstant progression in an independent set would contain
  such an edge (itself or its reversal). The `|A|` constant progressions make up the rest of
  the count. `p = 2` is handled directly.
-/

open Finset

namespace OMA

theorem caro_wei {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x) :
    ∀ A : Finset V, ∃ B ⊆ A, (∀ x ∈ B, ∀ y ∈ B, ¬ adj x y) ∧
      ∑ v ∈ A, (1 : ℝ) / (((A.filter (adj v)).card : ℝ) + 1) ≤ B.card := by
  intro A
  induction h : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA
    exact ⟨∅, empty_subset _, by simp, by simp⟩
  obtain ⟨v, hvA, hvmin⟩ := Finset.exists_min_image A (fun v => (A.filter (adj v)).card) hA
  set Nv := insert v (A.filter (adj v)) with hNv
  have hNvA : Nv ⊆ A := insert_subset hvA (filter_subset _ _)
  set A' := A \ Nv with hA'
  have hvNv : v ∈ Nv := mem_insert_self _ _
  have hlt : A'.card < n := by
    rw [← h]
    exact card_lt_card ⟨sdiff_subset, fun hsub => by
      have := hsub hvA
      simp only [hA', mem_sdiff] at this
      exact this.2 hvNv⟩
  obtain ⟨B', hB'A', hB'ind, hB'sum⟩ := ih _ hlt A' rfl
  have hvB' : v ∉ B' := fun hv => by
    have := hB'A' hv
    simp only [hA', mem_sdiff] at this
    exact this.2 hvNv
  refine ⟨insert v B', insert_subset hvA (hB'A'.trans sdiff_subset), ?_, ?_⟩
  · intro x hx y hy
    have key : ∀ y ∈ B', ¬ adj v y := by
      intro y hy hadj
      have := hB'A' hy
      simp only [hA', mem_sdiff] at this
      exact this.2 (mem_insert_of_mem (mem_filter.2 ⟨this.1, hadj⟩))
    rcases mem_insert.1 hx with hxv | hx' <;> rcases mem_insert.1 hy with hyv | hy'
    · rw [hxv, hyv]; exact hirr _
    · rw [hxv]; exact key y hy'
    · rw [hyv]; exact fun hadj => key x hx' (hsymm _ _ hadj)
    · exact hB'ind x hx' y hy'
  · rw [card_insert_of_notMem hvB', ← sum_sdiff hNvA]
    push_cast
    have h1 : ∑ u ∈ A', (1 : ℝ) / (((A.filter (adj u)).card : ℝ) + 1)
        ≤ ∑ u ∈ A', (1 : ℝ) / (((A'.filter (adj u)).card : ℝ) + 1) := by
      apply sum_le_sum
      intro u _
      apply one_div_le_one_div_of_le (by positivity)
      have : (A'.filter (adj u)).card ≤ (A.filter (adj u)).card :=
        card_le_card (filter_subset_filter _ sdiff_subset)
      exact_mod_cast Nat.add_le_add_right this 1
    have h2 : ∑ u ∈ Nv, (1 : ℝ) / (((A.filter (adj u)).card : ℝ) + 1) ≤ 1 := by
      calc ∑ u ∈ Nv, (1 : ℝ) / (((A.filter (adj u)).card : ℝ) + 1)
          ≤ ∑ u ∈ Nv, (1 : ℝ) / (((A.filter (adj v)).card : ℝ) + 1) := by
            apply sum_le_sum
            intro u hu
            apply one_div_le_one_div_of_le (by positivity)
            have := hvmin u (hNvA hu)
            exact_mod_cast Nat.add_le_add_right this 1
        _ = (Nv.card : ℝ) / (((A.filter (adj v)).card : ℝ) + 1) := by
            rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            have := card_insert_le v (A.filter (adj v))
            exact_mod_cast this
    linarith

theorem turan_bound {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x) (A : Finset V) :
    ∃ B ⊆ A, (∀ x ∈ B, ∀ y ∈ B, ¬ adj x y) ∧
      (A.card : ℝ) ^ 2 ≤ B.card * ((A.card : ℝ) + ∑ v ∈ A, ((A.filter (adj v)).card : ℝ)) := by
  obtain ⟨B, hBA, hind, hsum⟩ := caro_wei adj hsymm hirr A
  refine ⟨B, hBA, hind, ?_⟩
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA; simp
  have hg : ∀ v ∈ A, (0 : ℝ) < ((A.filter (adj v)).card : ℝ) + 1 := fun v _ => by positivity
  have titu := sq_sum_div_le_sum_sq_div A (fun _ => (1 : ℝ)) hg
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one] at titu
  have hpos : (0 : ℝ) < ∑ v ∈ A, (((A.filter (adj v)).card : ℝ) + 1) :=
    sum_pos hg hA
  rw [div_le_iff₀ hpos] at titu
  have hsplit : ∑ v ∈ A, (((A.filter (adj v)).card : ℝ) + 1)
      = (A.card : ℝ) + ∑ v ∈ A, ((A.filter (adj v)).card : ℝ) := by
    rw [sum_add_distrib]; simp; ring
  rw [hsplit] at titu hpos
  calc (A.card : ℝ) ^ 2 ≤ (∑ v ∈ A, (1 : ℝ) / (((A.filter (adj v)).card : ℝ) + 1)) *
        ((A.card : ℝ) + ∑ v ∈ A, ((A.filter (adj v)).card : ℝ)) := titu
    _ ≤ B.card * ((A.card : ℝ) + ∑ v ∈ A, ((A.filter (adj v)).card : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum hpos.le

end OMA

theorem OMA.zmod2_cases (x a : ZMod 2) : x = a ∨ x = a + 1 := by revert x a; decide

theorem OMA.zmod2_ne (d : ZMod 2) (h : d ≠ 0) : d = 1 := by revert d h; decide

theorem OMA.extract : ∀ (p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
  ∀ k : ℕ, 2 ≤ k → ∀ A : Finset (ZMod p), ∃ B ⊆ A,
    (∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ B) → d = 0) ∧
    A.card ^ 2 ≤ B.card * (univ.filter fun u : ZMod p × ZMod p =>
      ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card := by
  intro p hp
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  intro k hk A
  classical
  set P := (univ.filter fun u : ZMod p × ZMod p =>
      ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A) with hP
  set P' := P.filter (fun u => u.2 ≠ 0) with hP'
  -- the trivial progressions
  have hP0 : (P.filter (fun u => ¬ u.2 ≠ 0)).card = A.card := by
    refine (card_bij (fun u _ => u.1) ?_ ?_ ?_)
    · intro u hu
      simp only [hP, mem_filter, mem_univ, true_and, not_not] at hu
      have := hu.1 ⟨0, by omega⟩
      simpa using this
    · intro u hu w hw huw
      simp only [hP, mem_filter, mem_univ, true_and, not_not] at hu hw
      exact Prod.ext huw (hu.2.trans hw.2.symm)
    · intro a ha
      refine ⟨(a, 0), ?_, rfl⟩
      simp [hP, ha]
  have hcount : P.card = A.card + P'.card := by
    rw [← card_filter_add_card_filter_not (fun u : ZMod p × ZMod p => u.2 ≠ 0), hP0]
    ring
  have hk1 : (⟨1, by omega⟩ : Fin k).val = 1 := rfl
  -- membership of a progression in A from membership in B ⊆ A
  rcases hp.eq_two_or_odd' with h2 | hodd
  · -- p = 2
    subst h2
    by_cases hAu : A = univ
    · refine ⟨{0}, by simp [hAu], ?_, ?_⟩
      · intro a d had
        have h0 := had ⟨0, by omega⟩
        have h1 := had ⟨1, by omega⟩
        simp only [mem_singleton, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h0 h1
        rw [h0, zero_add] at h1
        exact h1
      · have : P = univ := by
          rw [hP]; ext u; simp [hAu]
        rw [this, hAu]
        simp
    · refine ⟨A, subset_refl _, ?_, ?_⟩
      · intro a d had
        by_contra hd
        have hd1 : d = 1 := by
          exact OMA.zmod2_ne d hd
        apply hAu
        ext x
        simp only [mem_univ, iff_true]
        have h0 := had ⟨0, by omega⟩
        have h1 := had ⟨1, by omega⟩
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, hd1] at h0 h1
        have : x = a ∨ x = a + 1 := OMA.zmod2_cases x a
        rcases this with rfl | rfl
        · exact h0
        · exact h1
      · rw [hcount, sq]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · -- p odd
    set Ps := P'.filter (fun u => 2 * u.2.val < p) with hPs
    set Pl := P'.filter (fun u => ¬ 2 * u.2.val < p) with hPl
    have hsplit : Ps.card + Pl.card = P'.card := card_filter_add_card_filter_not _
    let rev : ZMod p × ZMod p → ZMod p × ZMod p := fun u => (u.1 + ((k - 1 : ℕ) : ZMod p) * u.2, -u.2)
    have hrevAP : ∀ u ∈ P', rev u ∈ P' := by
      intro u hu
      simp only [hP', hP, mem_filter, mem_univ, true_and] at hu ⊢
      refine ⟨fun i => ?_, neg_ne_zero.2 hu.2⟩
      have hi : i.val ≤ k - 1 := by omega
      have := hu.1 ⟨k - 1 - i.val, by omega⟩
      convert this using 1
      simp only [rev]
      rw [Nat.cast_sub hi]
      ring
    have hnegval : ∀ d : ZMod p, d ≠ 0 → (-d).val = p - d.val := by
      intro d hd; rw [ZMod.neg_val, if_neg hd]
    have hdval : ∀ d : ZMod p, d.val < p := fun d => ZMod.val_lt d
    have hSL : Ps.card ≤ Pl.card := by
      refine card_le_card_of_injOn rev ?_ ?_
      · intro u hu
        have hu' := (mem_filter.1 hu)
        have hrev := hrevAP u hu'.1
        refine mem_filter.2 ⟨hrev, ?_⟩
        have hd : u.2 ≠ 0 := (mem_filter.1 hu'.1).2
        show ¬ 2 * (-u.2).val < p
        rw [hnegval _ hd]
        have := hu'.2
        omega
      · intro u _ w _ huw
        simp only [rev, Prod.mk.injEq, neg_inj] at huw
        obtain ⟨h1, h2⟩ := huw
        rw [h2] at h1
        exact Prod.ext (add_right_cancel h1) h2
    let adj : ZMod p → ZMod p → Prop := fun x y =>
      x ≠ y ∧ ((x, y - x) ∈ Ps ∨ (y, x - y) ∈ Ps)
    have hsymm : ∀ x y, adj x y → adj y x := fun x y h => ⟨h.1.symm, h.2.symm⟩
    have hirr : ∀ x, ¬ adj x x := fun x h => h.1 rfl
    obtain ⟨B, hBA, hind, hbound⟩ := OMA.turan_bound adj hsymm hirr A
    -- degree sum
    have hdeg : ∑ v ∈ A, ((A.filter (adj v)).card : ℝ) ≤ P'.card := by
      have e1 : ∑ v ∈ A, (A.filter (adj v)).card
          ≤ ∑ v ∈ A, ((A.filter (fun y => (v, y - v) ∈ Ps)).card
              + (A.filter (fun y => (y, v - y) ∈ Ps)).card) := by
        apply sum_le_sum
        intro v _
        calc (A.filter (adj v)).card ≤ (A.filter (fun y => (v, y - v) ∈ Ps) ∪
              A.filter (fun y => (y, v - y) ∈ Ps)).card := by
              apply card_le_card
              intro y hy
              simp only [mem_filter, mem_union] at hy ⊢
              rcases hy.2.2 with h | h
              · exact Or.inl ⟨hy.1, h⟩
              · exact Or.inr ⟨hy.1, h⟩
          _ ≤ _ := card_union_le _ _
      have e2 : ∑ v ∈ A, (A.filter (fun y => (v, y - v) ∈ Ps)).card ≤ Ps.card := by
        rw [← card_sigma]
        refine card_le_card_of_injOn (fun q => (q.1, q.2 - q.1)) ?_ ?_
        · intro q hq
          simp only [mem_coe, mem_sigma, mem_filter] at hq
          exact hq.2.2
        · intro q _ q' _ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          cases q; cases q'
          simp only at h1 h2
          subst h1
          simp only [sub_left_inj] at h2
          subst h2; rfl
      have e3 : ∑ v ∈ A, (A.filter (fun y => (y, v - y) ∈ Ps)).card ≤ Ps.card := by
        rw [← card_sigma]
        refine card_le_card_of_injOn (fun q => (q.2, q.1 - q.2)) ?_ ?_
        · intro q hq
          simp only [mem_coe, mem_sigma, mem_filter] at hq
          exact hq.2.2
        · intro q _ q' _ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          cases q; cases q'
          simp only at h1 h2
          subst h1
          simp only [sub_left_inj] at h2
          subst h2; rfl
      rw [sum_add_distrib] at e1
      have : ∑ v ∈ A, (A.filter (adj v)).card ≤ P'.card := by omega
      exact_mod_cast this
    refine ⟨B, hBA, ?_, ?_⟩
    · intro a d had
      by_contra hd
      have hAP : (a, d) ∈ P' := by
        simp only [hP', hP, mem_filter, mem_univ, true_and]
        exact ⟨fun i => hBA (had i), hd⟩
      by_cases hsm : 2 * d.val < p
      · have hx := had ⟨0, by omega⟩
        have hy := had ⟨1, by omega⟩
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hx hy
        apply hind a hx (a + d) hy
        refine ⟨fun h => hd (by simpa using h.symm), Or.inl ?_⟩
        simp only [add_sub_cancel_left]
        exact mem_filter.2 ⟨hAP, hsm⟩
      · have hr := hrevAP _ hAP
        have hx := had ⟨k - 1, by omega⟩
        have hy := had ⟨k - 2, by omega⟩
        simp only at hx hy
        apply hind _ hx _ hy
        refine ⟨?_, Or.inl ?_⟩
        · intro h
          have h' : ((k - 1 : ℕ) : ZMod p) * d = ((k - 2 : ℕ) : ZMod p) * d := add_left_cancel h
          have hk' : ((k - 1 : ℕ) : ZMod p) = ((k - 2 : ℕ) : ZMod p) + 1 := by
            rw [show k - 1 = (k - 2) + 1 by omega]; push_cast; ring
          rw [hk'] at h'
          apply hd
          linear_combination h'
        · have hk' : ((k - 2 : ℕ) : ZMod p) = ((k - 1 : ℕ) : ZMod p) - 1 := by
            rw [show k - 1 = (k - 2) + 1 by omega]; push_cast; ring
          have heq : (a + ((k - 1 : ℕ) : ZMod p) * d, a + ((k - 2 : ℕ) : ZMod p) * d -
              (a + ((k - 1 : ℕ) : ZMod p) * d)) = rev (a, d) := by
            simp only [rev, hk']; ring_nf
          rw [heq]
          refine mem_filter.2 ⟨hr, ?_⟩
          show 2 * (-d).val < p
          rw [hnegval _ hd]
          have := hdval d
          have hpodd : p % 2 = 1 := Nat.odd_iff.mp hodd
          omega
    · have hreal : ((A.card ^ 2 : ℕ) : ℝ) ≤ ((B.card * P.card : ℕ) : ℝ) := by
        push_cast
        rw [hcount]
        push_cast
        calc (A.card : ℝ) ^ 2 ≤ B.card * ((A.card : ℝ) + ∑ v ∈ A, ((A.filter (adj v)).card : ℝ)) :=
              hbound
          _ ≤ B.card * ((A.card : ℝ) + P'.card) := by gcongr
      exact_mod_cast hreal

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3.H2 :=
  OMA.extract
