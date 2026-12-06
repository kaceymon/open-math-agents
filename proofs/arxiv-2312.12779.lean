import OMAStatements.S_arxiv_2312_12779
import Mathlib

namespace OMA.P_arxiv_2312_12779

open OMA.S_arxiv_2312_12779

theorem upper (N : ℕ) : (incidences N).card ≤ N ^ 4 := by
  have h : (incidences N).card ≤ (grid N ×ˢ Finset.Ico (0:ℤ) N).card := by
    apply Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1))
    · intro p hp
      simp only [Finset.mem_coe, incidences, grid, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Ico] at hp ⊢
      exact ⟨⟨hp.1.1.1, hp.1.1.2⟩, hp.1.2.1⟩
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, incidences, Finset.mem_filter] at hp hq
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨h1, h2⟩ := hpq
      have e1 := hp.2
      have e2 := hq.2
      rw [h1, h2] at e1
      ext <;> simp_all <;> linarith
  have hc : (grid N ×ˢ Finset.Ico (0:ℤ) N).card = N ^ 4 := by
    simp [grid, Finset.card_product]
    rw [← Nat.cast_pow, Int.toNat_natCast]
    ring
  omega

theorem lower (N m K : ℕ) (hm : m ≤ N)
    (h : ∀ a b : ℤ, 0 ≤ a → a < m → 0 ≤ b → b < m → (b - a) ^ 2 + K ≤ (N:ℤ) ^ 2) :
    m * m * K ≤ (incidences N).card := by
  have hc : (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range K).card ≤ (incidences N).card := by
    apply Finset.card_le_card_of_injOn
      (fun x : ℕ × ℕ × ℕ => (((x.1:ℤ), (x.2.2:ℤ)), ((x.2.1:ℤ), (x.2.2:ℤ) + ((x.2.1:ℤ) - x.1) ^ 2)))
    · intro x hx
      obtain ⟨a, b, c⟩ := x
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx
      obtain ⟨ha, hb, hcK⟩ := hx
      have := h a b (by positivity) (by exact_mod_cast ha) (by positivity) (by exact_mod_cast hb)
      have hsq : (0:ℤ) ≤ ((b:ℤ) - a) ^ 2 := sq_nonneg _
      have hcK' : (c:ℤ) < K := by exact_mod_cast hcK
      simp only [Finset.mem_coe, incidences, grid, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Ico]
      push_cast
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      all_goals first | positivity | omega
    · intro x hx y hy hxy
      obtain ⟨a, b, c⟩ := x
      obtain ⟨a', b', c'⟩ := y
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨⟨h1, h2⟩, h3, _⟩ := hxy
      simp only [Nat.cast_inj] at h1 h2 h3
      subst h1 h2 h3
      rfl
  simpa [Finset.card_product, mul_assoc] using hc

theorem solution_main : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  refine ⟨?_, upper N⟩
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' N
  · subst hk
    have := lower (2 * k) k (3 * k ^ 2) (by omega) (by
      intro a b ha1 ha2 hb1 hb2
      push_cast
      nlinarith)
    nlinarith
  · subst hk
    have := lower (2 * k + 1) (k + 1) (3 * k ^ 2 + 4 * k + 1) (by omega) (by
      intro a b ha1 ha2 hb1 hb2
      push_cast at ha2 hb2 ⊢
      nlinarith)
    have h2 : (2 * k + 1) ^ 4 ≤ 8 * ((k + 1) * (k + 1) * (3 * k ^ 2 + 4 * k + 1)) := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; norm_num
      · nlinarith
    omega

end OMA.P_arxiv_2312_12779

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main :=
  OMA.P_arxiv_2312_12779.solution_main
