import OMAStatements.S_arxiv_2406_10201
import Mathlib

namespace OMA.P_arxiv_2406_10201

open OMA.S_arxiv_2406_10201

section Alg

variable {A : Type*} [Ring A] [CharP A 2] (d : A →+ A)

theorem dsq_zero (hcomm : ∀ a b, a * b = b * a + d a * d b) (x : A) :
    d x * d x = 0 := by
  have h := hcomm x x
  have h2 : x * x + d x * d x = x * x + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem central_of (hcomm : ∀ a b, a * b = b * a + d a * d b) {x : A} (hx : d x = 0)
    (y : A) : x * y = y * x := by
  rw [hcomm x y, hx, zero_mul, add_zero]

theorem sq_add_of (hcomm : ∀ a b, a * b = b * a + d a * d b) {x : A} (hx : d x = 0)
    (y : A) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have hc := central_of d hcomm hx y
  have h2 : (x + y) ^ 2 = x ^ 2 + y ^ 2 + (x * y + y * x) := by
    simp only [sq, add_mul, mul_add]; abel
  rw [h2, hc, CharTwo.add_self_eq_zero, add_zero]

theorem sq_sum_of (hcomm : ∀ a b, a * b = b * a + d a * d b) {ι : Type*} (s : Finset ι)
    (f : ι → A) (hf : ∀ k, d (f k) = 0) : (∑ k ∈ s, f k) ^ 2 = ∑ k ∈ s, f k ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sq_add_of d hcomm (hf a), ih]

theorem key (hprod : ∀ a b, d (a * b) = d a * b + a * d b)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → A) (c e : κ → A) (ha : ∀ k, d (a k) = 0) (hb : ∀ k, d (b k) = 0) :
    (∑ k, a k * b k + (∑ k, c k * d (e k) + ∑ k, d (c k) * e k)) ^ 2
      = ∑ k, a k ^ 2 * b k ^ 2 := by
  have hw : ∑ k, c k * d (e k) + ∑ k, d (c k) * e k = d (∑ k, c k * e k) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hprod, add_comm]
  have hab : ∀ k, d (a k * b k) = 0 := fun k => by rw [hprod, ha, hb, zero_mul, mul_zero, add_zero]
  have hu : d (∑ k, a k * b k) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun k _ => hab k
  rw [hw, sq_add_of d hcomm hu, sq (d _), dsq_zero d hcomm, add_zero, sq_sum_of d hcomm _ _ hab]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := central_of d hcomm (ha k) (b k)
  simp only [sq]
  rw [mul_assoc, ← mul_assoc (b k), ← hc, mul_assoc, mul_assoc]

theorem d_sq (hprod : ∀ a b, d (a * b) = d a * b + a * d b) (hdd : ∀ a, d (d a) = 0)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) (x : A) : d (x ^ 2) = 0 := by
  rw [sq, hprod, hcomm x (d x), hdd, mul_zero, add_zero, CharTwo.add_self_eq_zero]

end Alg

theorem block_entries {A : Type*} [Ring A] (d : A →+ A) {m n : ℕ}
    (M : Matrix (Indices m n) (Indices m n) A) (h : blockForm d M) :
    (∀ i k, M (Sum.inl i) (Sum.inr (Sum.inr k)) = d (M (Sum.inl i) (Sum.inr (Sum.inl k)))) ∧
    (∀ k j, M (Sum.inr (Sum.inl k)) (Sum.inl j) = d (M (Sum.inr (Sum.inr k)) (Sum.inl j))) ∧
    (∀ i j, d (M (Sum.inl i) (Sum.inl j)) = 0) := by
  obtain ⟨F, C, B, D, E, hF, rfl⟩ := h
  refine ⟨fun i k => ?_, fun k j => ?_, fun i j => ?_⟩
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks]
  · simpa [Matrix.fromBlocks] using hF i j

theorem mul_entry_sq {A : Type*} [Ring A] [CharP A 2] (d : A →+ A)
    (hprod : ∀ a b, d (a * b) = d a * b + a * d b)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) {m n : ℕ}
    (M N : Matrix (Indices m n) (Indices m n) A) (hM : blockForm d M) (hN : blockForm d N)
    (i j : Fin m) :
    ((M * N) (Sum.inl i) (Sum.inl j)) ^ 2
      = ∑ k, M (Sum.inl i) (Sum.inl k) ^ 2 * N (Sum.inl k) (Sum.inl j) ^ 2 := by
  obtain ⟨hM1, -, hM3⟩ := block_entries d M hM
  obtain ⟨-, hN2, hN3⟩ := block_entries d N hN
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hM1, hN2]
  have := key d hprod hcomm (fun k => M (Sum.inl i) (Sum.inl k)) (fun k => N (Sum.inl k) (Sum.inl j))
    (fun k => M (Sum.inl i) (Sum.inr (Sum.inl k))) (fun k => N (Sum.inr (Sum.inr k)) (Sum.inl j))
    (fun k => hM3 i k) (fun k => hN3 k j)
  exact this

theorem solution_main : type_of% @OMA.S_arxiv_2406_10201.main := by
  intro A _ _ d h1 hprod hdd hcomm m n G hG
  let S := fixedRing d h1 hprod
  have hB : ∀ g : G, blockForm d g.val.val := fun g => (hG g.val).1 g.2
  let φ : G →* Matrix (Fin m) (Fin m) S :=
    { toFun := fun g => Matrix.of fun i j =>
        (⟨(g.val.val (Sum.inl i) (Sum.inl j)) ^ 2, d_sq d hprod hdd hcomm _⟩ : S)
      map_one' := by
        ext i j
        simp only [Matrix.of_apply, OneMemClass.coe_one, Units.val_one]
        rw [Matrix.one_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      map_mul' := by
        intro g h
        ext i j
        rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
        simp only [Matrix.of_apply, Subring.coe_mul]
        exact mul_entry_sq d hprod hcomm _ _ (hB g) (hB h) i j }
  refine ⟨φ.toHomUnits, fun g i j => ?_⟩
  rfl

end OMA.P_arxiv_2406_10201

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201.main :=
  OMA.P_arxiv_2406_10201.solution_main
