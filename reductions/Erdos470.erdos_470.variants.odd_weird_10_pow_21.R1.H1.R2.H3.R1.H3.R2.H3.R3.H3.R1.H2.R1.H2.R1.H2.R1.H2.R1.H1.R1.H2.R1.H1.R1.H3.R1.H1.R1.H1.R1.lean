import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1

/-! Case split on the exponent of the prime 13 (slot 3, at least 1 in Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1).
H1: the exponent of 13 is exactly 1.
H2: the exponent of 13 is exactly 2.
H3: the exponent of 13 is at least 3.
Each keeps the premises of the step; together they cover every case of its conclusion. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (41, 1, false)] 49 3 (10 ^ 21)) →
  closes [(3, 1, true), (5, 2, false), (13, 1, true), (23, 1, false), (41, 1, false)] 43 3 (10 ^ 21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (41, 1, false)] 49 3 (10 ^ 21)) →
  closes [(3, 1, true), (5, 2, false), (13, 2, true), (23, 1, false), (41, 1, false)] 43 3 (10 ^ 21)

def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (41, 1, false)] 49 3 (10 ^ 21)) →
  closes [(3, 1, true), (5, 2, false), (13, 3, false), (23, 1, false), (41, 1, false)] 43 3 (10 ^ 21)

/-- A slot with exponent at least `e` either has exponent exactly `e` or at least `e + 1`. -/
theorem fa_split (p e : ℕ) (post : List (ℕ × ℕ × Bool)) :
    ∀ (pre : List (ℕ × ℕ × Bool)) (xs : List (ℕ × ℕ)),
    List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (pre ++ (p, e, false) :: post) xs →
    List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (pre ++ (p, e, true) :: post) xs ∨
      List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (pre ++ (p, e + 1, false) :: post) xs := by
  intro pre
  induction pre with
  | nil =>
    intro xs h
    simp only [List.nil_append] at h ⊢
    cases h with
    | cons hx ht =>
      obtain ⟨h1, h2, h3, -⟩ := hx
      rcases Nat.eq_or_lt_of_le h3 with h | h
      · exact Or.inl (List.Forall₂.cons ⟨h1, h2, h3, fun _ => h⟩ ht)
      · exact Or.inr (List.Forall₂.cons ⟨h1, h2, h, fun h' => absurd h' Bool.false_ne_true⟩ ht)
  | cons a pre ih =>
    intro xs h
    simp only [List.cons_append] at h ⊢
    cases h with
    | cons hx ht =>
      rcases ih _ ht with h | h
      · exact Or.inl (List.Forall₂.cons hx h)
      · exact Or.inr (List.Forall₂.cons hx h)

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 hP xs ys ⟨hF, hys, hl⟩
  rcases fa_split 13 1 [(23, 1, false), (41, 1, false)] [(3, 1, true), (5, 2, false)] xs hF with h0_a | h0_b
  · exact h1 hP xs ys ⟨h0_a, hys, hl⟩
  · rcases fa_split 13 2 [(23, 1, false), (41, 1, false)] [(3, 1, true), (5, 2, false)] xs h0_b with h1_a | h1_b
    · exact h2 hP xs ys ⟨h1_a, hys, hl⟩
    · exact h3 hP xs ys ⟨h1_b, hys, hl⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
