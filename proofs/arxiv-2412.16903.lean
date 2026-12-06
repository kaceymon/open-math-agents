import OMAStatements.S_arxiv_2412_16903
import Mathlib

namespace OMA.P_arxiv_2412_16903

open OMA.S_arxiv_2412_16903

theorem x_zero : x 0 = 0 := by simp [x]

theorem x_coe (p : ℕ+) : x (p : ℕ) = Finsupp.single p 1 := by
  simp [x, p.pos]

theorem x_apply (n : ℕ) (p : ℕ+) : x n p = if n = (p : ℕ) then 1 else 0 := by
  unfold x
  split_ifs with h1 h2 h2
  · subst h2; simp
  · rw [Finsupp.single_apply, if_neg]
    intro h; apply h2; rw [← h, PNat.toPNat'_coe h1]
  · have := p.pos; omega
  · simp

theorem mul_zero_left (S : Set ℕ) (v : ℕ+ →₀ ℤ) : mul S 0 v = 0 := by simp [mul]

theorem mul_zero_right (S : Set ℕ) (u : ℕ+ →₀ ℤ) : mul S u 0 = 0 := by simp [mul]

theorem mul_add_left (S : Set ℕ) (u1 u2 v : ℕ+ →₀ ℤ) :
    mul S (u1 + u2) v = mul S u1 v + mul S u2 v := by
  unfold mul
  apply Finsupp.sum_add_index'
  · intro s; simp
  · intro s a1 a2
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intro t _
    rw [add_mul, add_smul]

theorem mul_add_right (S : Set ℕ) (u v1 v2 : ℕ+ →₀ ℤ) :
    mul S u (v1 + v2) = mul S u v1 + mul S u v2 := by
  unfold mul
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro s _
  apply Finsupp.sum_add_index'
  · intro t; simp
  · intro t b1 b2
    rw [mul_add, add_smul]

theorem mul_smul_left (S : Set ℕ) (k : ℤ) (u v : ℕ+ →₀ ℤ) :
    mul S (k • u) v = k • mul S u v := by
  let F : (ℕ+ →₀ ℤ) →+ (ℕ+ →₀ ℤ) :=
    AddMonoidHom.mk' (fun u => mul S u v) (fun a b => mul_add_left S a b v)
  exact map_zsmul F k u

theorem mul_smul_right (S : Set ℕ) (k : ℤ) (u v : ℕ+ →₀ ℤ) :
    mul S u (k • v) = k • mul S u v := by
  let F : (ℕ+ →₀ ℤ) →+ (ℕ+ →₀ ℤ) :=
    AddMonoidHom.mk' (fun v => mul S u v) (fun a b => mul_add_right S u a b)
  exact map_zsmul F k v

theorem mul_nsmul_left (S : Set ℕ) (k : ℕ) (u v : ℕ+ →₀ ℤ) :
    mul S (k • u) v = k • mul S u v := by
  let F : (ℕ+ →₀ ℤ) →+ (ℕ+ →₀ ℤ) :=
    AddMonoidHom.mk' (fun u => mul S u v) (fun a b => mul_add_left S a b v)
  exact map_nsmul F k u

theorem mul_single (S : Set ℕ) (s t : ℕ+) (a b : ℤ) :
    mul S (Finsupp.single s a) (Finsupp.single t b) = (a * b) • bp S s t := by
  unfold mul
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

theorem mul_e (S : Set ℕ) (s t : ℕ+) :
    mul S (Finsupp.single s 1) (Finsupp.single t 1) = bp S s t := by
  rw [mul_single, one_mul, one_smul]

open Classical in
theorem mul_xx (S : Set ℕ) (s t : ℕ) : mul S (x s) (x t) =
    if s = t ∧ s ≠ 0 ∧ s ∈ S then x (s - 1) + x (s + 1) else 2 • x (min s t) := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; simp [x_zero, mul_zero_left]
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    rw [x_zero, mul_zero_right, if_neg (by omega), min_eq_right (Nat.zero_le _), x_zero, smul_zero]
  obtain ⟨s', rfl⟩ : ∃ s' : ℕ+, (s' : ℕ) = s := ⟨s.toPNat', PNat.toPNat'_coe hs⟩
  obtain ⟨t', rfl⟩ : ∃ t' : ℕ+, (t' : ℕ) = t := ⟨t.toPNat', PNat.toPNat'_coe ht⟩
  rw [x_coe, x_coe, mul_e]
  unfold bp
  by_cases h : (s' : ℕ) = t'
  · rw [if_pos h]
    by_cases hm : (s' : ℕ) ∈ S
    · rw [if_pos hm, if_pos ⟨h, s'.ne_zero, hm⟩]
    · rw [if_neg hm, if_neg (fun h' => hm h'.2.2), ← h, min_self]
  · rw [if_neg h, if_neg (fun h' => h h'.1)]

open Classical in
noncomputable def Q (S : Set ℕ) (a b c : ℕ) : ℕ+ →₀ ℤ :=
  if ((a = b ∧ a ≤ c) ∨ (b = c ∧ b ≤ a) ∨ (a = c ∧ a ≤ b)) ∧ min a (min b c) ≠ 0 ∧
      min a (min b c) ∈ S then
    (if a = b ∧ b = c then 2 • x (min a (min b c) - 1) + 2 • x (min a (min b c))
     else 2 • x (min a (min b c) - 1) + 2 • x (min a (min b c) + 1))
  else 4 • x (min a (min b c))

theorem Q_rot (S : Set ℕ) (a b c : ℕ) : Q S a b c = Q S b c a := by
  unfold Q
  have hm : min b (min c a) = min a (min b c) := by omega
  rw [hm]
  have h1 : ((a = b ∧ a ≤ c) ∨ (b = c ∧ b ≤ a) ∨ (a = c ∧ a ≤ b)) ↔
      ((b = c ∧ b ≤ a) ∨ (c = a ∧ c ≤ b) ∨ (b = a ∧ b ≤ c)) := by
    constructor <;> intro h <;> omega
  have h2 : (a = b ∧ b = c) ↔ (b = c ∧ c = a) := by
    constructor <;> intro h <;> omega
  classical
  exact if_congr (and_congr h1 Iff.rfl) (if_congr h2 rfl rfl) rfl

theorem T_eq (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S) (a b c : ℕ) :
    mul S (mul S (x a) (x b)) (x c) = Q S a b c := by
  rw [mul_xx S a b]
  by_cases hab : a = b
  · subst b
    by_cases hA : a ≠ 0 ∧ a ∈ S
    · have hm1 : a - 1 ∉ S := by
        intro h
        exact hS (a - 1) h (by rw [show a - 1 + 1 = a by omega]; exact hA.2)
      have hp1 : a + 1 ∉ S := hS a hA.2
      rw [if_pos ⟨rfl, hA.1, hA.2⟩, mul_add_left, mul_xx, mul_xx,
        if_neg (fun h => hm1 h.2.2), if_neg (fun h => hp1 h.2.2)]
      unfold Q
      rcases lt_trichotomy c a with h | h | h
      · rw [if_neg (fun h' => by rcases h' with ⟨h1, h2, h3⟩; omega)]
        ext p
        simp only [Finsupp.add_apply, Finsupp.smul_apply, x_apply, smul_eq_mul, nsmul_eq_mul]
        split_ifs <;> omega
      · subst c
        rw [if_pos ⟨by omega, by omega, by rw [show min a (min a a) = a by omega]; exact hA.2⟩,
          if_pos ⟨rfl, rfl⟩]
        ext p
        simp only [Finsupp.add_apply, Finsupp.smul_apply, x_apply, smul_eq_mul, nsmul_eq_mul]
        split_ifs <;> omega
      · rw [if_pos ⟨by omega, by omega, by rw [show min a (min a c) = a by omega]; exact hA.2⟩,
          if_neg (by omega)]
        ext p
        simp only [Finsupp.add_apply, Finsupp.smul_apply, x_apply, smul_eq_mul, nsmul_eq_mul]
        split_ifs <;> omega
    · rw [if_neg (fun h => hA ⟨h.2.1, h.2.2⟩), min_self, mul_nsmul_left, mul_xx]
      unfold Q
      rw [if_neg (fun h => hA ⟨h.2.1, h.2.2⟩)]
      rw [if_neg (fun h' => by
        rcases h' with ⟨h1, h2, h3⟩
        have hm : min a (min a c) = a := by omega
        rw [hm] at h2 h3
        exact hA ⟨h2, h3⟩)]
      ext p
      simp only [Finsupp.add_apply, Finsupp.smul_apply, x_apply, smul_eq_mul, nsmul_eq_mul]
      split_ifs <;> omega
  · rw [if_neg (fun h => hab h.1), mul_nsmul_left, mul_xx]
    unfold Q
    by_cases hmc : min a b = c
    · by_cases hc : c ≠ 0 ∧ c ∈ S
      · rw [if_pos ⟨hmc, by rw [hmc]; exact hc.1, by rw [hmc]; exact hc.2⟩]
        rw [if_pos ⟨by omega, by omega, by rw [show min a (min b c) = c by omega]; exact hc.2⟩,
          if_neg (by omega)]
        ext p
        simp only [Finsupp.add_apply, Finsupp.smul_apply, x_apply, smul_eq_mul, nsmul_eq_mul]
        split_ifs <;> omega
      · rw [if_neg (fun h => hc ⟨by rw [← hmc]; exact h.2.1, by rw [← hmc]; exact h.2.2⟩)]
        rw [if_neg (fun h' => by
          rcases h' with ⟨h1, h2, h3⟩
          rw [show min a (min b c) = c by omega] at h2 h3
          exact hc ⟨h2, h3⟩)]
        ext p
        simp only [Finsupp.add_apply, Finsupp.smul_apply, x_apply, smul_eq_mul, nsmul_eq_mul]
        split_ifs <;> omega
    · rw [if_neg (fun h => hmc h.1)]
      rw [if_neg (fun h' => by rcases h' with ⟨h1, h2, h3⟩; omega)]
      ext p
      simp only [Finsupp.add_apply, Finsupp.smul_apply, x_apply, smul_eq_mul, nsmul_eq_mul]
      split_ifs <;> omega

theorem bp_comm (S : Set ℕ) (s t : ℕ+) : bp S s t = bp S t s := by
  by_cases h : (s : ℕ) = t
  · obtain rfl : s = t := PNat.eq h
    rfl
  · unfold bp
    rw [if_neg h, if_neg (Ne.symm h), min_comm]

theorem mul_comm' (S : Set ℕ) (u v : ℕ+ →₀ ℤ) : mul S u v = mul S v u := by
  unfold mul
  rw [Finsupp.sum_comm]
  apply Finsupp.sum_congr
  intro t _
  apply Finsupp.sum_congr
  intro s _
  rw [mul_comm, bp_comm]

theorem assoc_x (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S) (a b c : ℕ) :
    mul S (mul S (x a) (x b)) (x c) = mul S (x a) (mul S (x b) (x c)) := by
  rw [mul_comm' S (x a) (mul S (x b) (x c)), T_eq S hS, T_eq S hS, Q_rot]

theorem assoc_single (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S) (a b c : ℕ+) (r s t : ℤ) :
    mul S (mul S (Finsupp.single a r) (Finsupp.single b s)) (Finsupp.single c t) =
      mul S (Finsupp.single a r) (mul S (Finsupp.single b s) (Finsupp.single c t)) := by
  rw [← Finsupp.smul_single_one a r, ← Finsupp.smul_single_one b s,
    ← Finsupp.smul_single_one c t]
  simp only [mul_smul_left, mul_smul_right, smul_smul, ← x_coe]
  rw [assoc_x S hS]
  congr 1
  ring

theorem assoc_all (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S) (u v w : ℕ+ →₀ ℤ) :
    mul S (mul S u v) w = mul S u (mul S v w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [mul_zero_left]
  | add u1 u2 h1 h2 => simp only [mul_add_left, h1, h2]
  | single a r =>
    induction v using Finsupp.induction_linear with
    | zero => simp [mul_zero_left, mul_zero_right]
    | add v1 v2 h1 h2 => simp only [mul_add_left, mul_add_right, h1, h2]
    | single b s =>
      induction w using Finsupp.induction_linear with
      | zero => simp [mul_zero_right]
      | add w1 w2 h1 h2 => simp only [mul_add_right, h1, h2]
      | single c t => exact assoc_single S hS a b c r s t

theorem f_add (u v : ℕ+ →₀ ℤ) : f (u + v) = f u + f v := by
  unfold f
  apply Finsupp.sum_add_index'
  · intro s; simp
  · intro s a1 a2; rw [add_mul]

theorem f_smul (k : ℤ) (u : ℕ+ →₀ ℤ) : f (k • u) = k * f u := by
  let F : (ℕ+ →₀ ℤ) →+ ℤ := AddMonoidHom.mk' f f_add
  exact map_zsmul F k u

theorem f_nsmul (k : ℕ) (u : ℕ+ →₀ ℤ) : f (k • u) = k * f u := by
  let F : (ℕ+ →₀ ℤ) →+ ℤ := AddMonoidHom.mk' f f_add
  rw [show f (k • u) = F (k • u) from rfl, map_nsmul F k u, nsmul_eq_mul]
  rfl

theorem f_x (n : ℕ) : f (x n) = n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [x_zero, f]
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ+, (p : ℕ) = n := ⟨n.toPNat', PNat.toPNat'_coe hn⟩
    rw [x_coe]
    unfold f
    rw [Finsupp.sum_single_index]
    · simp
    · simp

theorem solution_main : type_of% @OMA.S_arxiv_2412_16903.main := by
  intro S hS
  refine ⟨assoc_all S hS, mul_comm' S, ?_, ?_, ?_⟩
  · intro s t r
    rw [mul_e]
    unfold bp
    split_ifs <;>
      simp only [Finsupp.add_apply, Finsupp.smul_apply, x_apply, smul_eq_mul, nsmul_eq_mul] <;>
      split_ifs <;> omega
  · rw [mul_e]
    unfold bp
    rw [if_neg (by norm_num)]
    rw [show min ((1 : ℕ+) : ℕ) ((2 : ℕ+) : ℕ) = ((1 : ℕ+) : ℕ) from rfl, x_coe]
  · intro s t
    rw [mul_e]
    have hs := s.pos
    have ht := t.pos
    unfold bp
    split_ifs with h hm
    · rw [f_add, f_x, f_x]
      push_cast
      omega
    · rw [f_nsmul, f_x]
      omega
    · rw [f_nsmul, f_x]
      push_cast
      omega

end OMA.P_arxiv_2412_16903

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16903.main :=
  OMA.P_arxiv_2412_16903.solution_main
