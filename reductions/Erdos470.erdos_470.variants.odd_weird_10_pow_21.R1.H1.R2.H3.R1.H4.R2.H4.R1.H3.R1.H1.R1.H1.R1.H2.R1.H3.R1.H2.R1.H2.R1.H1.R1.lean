import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1

/-! Case split on the exponent of the prime 3 (slot 1, at least 3 in Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1).
H1: the exponent of 3 is exactly 3.
H2: the exponent of 3 is exactly 4.
H3: the exponent of 3 is exactly 5.
H4: the exponent of 3 is at least 6.
Each keeps the premises of the step; together they cover every case of its conclusion. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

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
  (closes [(3, 3, false), (11, 1, false), (13, 1, false), (29, 1, false)] 39 5 (10 ^ 21) ∧
    closes [(3, 3, false), (11, 1, false), (13, 1, false), (29, 1, false), (37, 1, false)] 43 4 (10 ^ 21)) →
  closes [(3, 3, true), (11, 1, false), (13, 1, false), (29, 1, false)] 33 5 (10 ^ 21)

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
  (closes [(3, 3, false), (11, 1, false), (13, 1, false), (29, 1, false)] 39 5 (10 ^ 21) ∧
    closes [(3, 3, false), (11, 1, false), (13, 1, false), (29, 1, false), (37, 1, false)] 43 4 (10 ^ 21)) →
  closes [(3, 4, true), (11, 1, false), (13, 1, false), (29, 1, false)] 33 5 (10 ^ 21)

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
  (closes [(3, 3, false), (11, 1, false), (13, 1, false), (29, 1, false)] 39 5 (10 ^ 21) ∧
    closes [(3, 3, false), (11, 1, false), (13, 1, false), (29, 1, false), (37, 1, false)] 43 4 (10 ^ 21)) →
  closes [(3, 5, true), (11, 1, false), (13, 1, false), (29, 1, false)] 33 5 (10 ^ 21)

def H4 : Prop :=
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
  (closes [(3, 3, false), (11, 1, false), (13, 1, false), (29, 1, false)] 39 5 (10 ^ 21) ∧
    closes [(3, 3, false), (11, 1, false), (13, 1, false), (29, 1, false), (37, 1, false)] 43 4 (10 ^ 21)) →
  closes [(3, 6, false), (11, 1, false), (13, 1, false), (29, 1, false)] 33 5 (10 ^ 21)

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 hP xs ys ⟨hF, hys, hl⟩
  rcases fa_split 3 3 [(11, 1, false), (13, 1, false), (29, 1, false)] [] xs hF with h0_a | h0_b
  · exact h1 hP xs ys ⟨h0_a, hys, hl⟩
  · rcases fa_split 3 4 [(11, 1, false), (13, 1, false), (29, 1, false)] [] xs h0_b with h1_a | h1_b
    · exact h2 hP xs ys ⟨h1_a, hys, hl⟩
    · rcases fa_split 3 5 [(11, 1, false), (13, 1, false), (29, 1, false)] [] xs h1_b with h2_a | h2_b
      · exact h3 hP xs ys ⟨h2_a, hys, hl⟩
      · exact h4 hP xs ys ⟨h2_b, hys, hl⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
