import OMAStatements.S_arxiv_2111_05162
import Mathlib

namespace OMA.P_arxiv_2111_05162

open MvPolynomial

def collapse {ι : Type} [DecidableEq ι] (i j : ι) : ι → ι := fun k => if k = j then i else k

lemma collapse_self {ι : Type} [DecidableEq ι] (i j : ι) (hij : i ≠ j) : collapse i j i = i := by
  simp [collapse, hij]

lemma mapDomain_collapse {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) (hij : i ≠ j)
    (u : ι →₀ ℕ) : (u.mapDomain (collapse i j)) i = u i + u j := by
  have h := Finsupp.mapDomain_apply_eq_sum (collapse i j) u (a := i)
  rw [collapse_self i j hij] at h
  rw [h, Finset.sum_filter]
  rw [Finset.sum_subset (Finset.subset_univ u.support) (by
    intro x _ hx
    simp only [Finsupp.mem_support_iff, not_not] at hx
    simp [hx])]
  rw [Fintype.sum_eq_add i j hij]
  · simp [collapse, hij]
  · intro x hx
    obtain ⟨hxi, hxj⟩ := hx
    simp [collapse, hxi, hxj]

lemma cross (ι R : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R]
    (a b : MvPolynomial ι R) (ha : a ≠ 0) (hb : b ≠ 0) (i j : ι) (hij : i ≠ j)
    (hai : degreeOf i a = 1) (haj : degreeOf j a = 0) (hbi : degreeOf i b = 0)
    (hbj : degreeOf j b = 1)
    (hab : ∀ d ∈ (a * b).support, d i + d j ≤ 1) : False := by
  have e1 : rename (collapse i j) a = a := by
    have := hom_congr_vars (f₁ := (rename (collapse i j) : MvPolynomial ι R →ₐ[R] _).toRingHom)
      (f₂ := RingHom.id _) (p₁ := a) (p₂ := a) ?_ ?_ rfl
    · simpa using this
    · ext; simp
    · intro k hk _
      rw [mem_vars_iff_degreeOf_ne_zero] at hk
      have : k ≠ j := by rintro rfl; exact hk haj
      simp [collapse, this]
  have e2 : rename (collapse i j) b = rename (Equiv.swap i j) b := by
    have := hom_congr_vars (f₁ := (rename (collapse i j) : MvPolynomial ι R →ₐ[R] _).toRingHom)
      (f₂ := (rename (Equiv.swap i j) : MvPolynomial ι R →ₐ[R] _).toRingHom)
      (p₁ := b) (p₂ := b) ?_ ?_ rfl
    · simpa using this
    · ext; simp
    · intro k hk _
      rw [mem_vars_iff_degreeOf_ne_zero] at hk
      have hki : k ≠ i := by rintro rfl; exact hk hbi
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      congr 1
      by_cases hkj : k = j
      · subst hkj; simp [collapse]
      · simp [collapse, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have d2 : degreeOf i (rename (Equiv.swap i j) b) = 1 := by
    have := degreeOf_rename_of_injective (p := b) (Equiv.swap i j).injective j
    rw [Equiv.swap_apply_right] at this
    rw [this, hbj]
  have hra : rename (collapse i j) a ≠ 0 := by rw [e1]; exact ha
  have hrb : rename (collapse i j) b ≠ 0 := by
    rw [e2]
    exact (map_ne_zero_iff _ (rename_injective _ (Equiv.swap i j).injective)).mpr hb
  have htop : degreeOf i (rename (collapse i j) (a * b)) = 2 := by
    rw [map_mul, degreeOf_mul_eq hra hrb, e1, e2, hai, d2]
  have hle : degreeOf i (rename (collapse i j) (a * b)) ≤ 1 := by
    rw [degreeOf_le_iff]
    intro m hm
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.mp hm)
    rw [mapDomain_collapse i j hij u]
    exact hab u (mem_support_iff.mpr hu)
  omega

theorem solution_main : type_of% @OMA.S_arxiv_2111_05162.main := by
  intro ι R _ _ _ f hmult hocc hconn hspan
  classical
  have hne : Nonempty ι := hconn.nonempty
  have hf0 : f ≠ 0 := by
    obtain ⟨i⟩ := hne
    obtain ⟨d, hd, _⟩ := hocc i
    intro h
    simp [h] at hd
  have hdeg : ∀ k, degreeOf k f = 1 := by
    intro k
    apply le_antisymm
    · rw [degreeOf_le_iff]
      intro m hm
      exact hmult m hm k
    · obtain ⟨d, hd, hdk⟩ := hocc k
      exact le_trans (by omega) (monomial_le_degreeOf k hd)
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    obtain ⟨i⟩ := hne
    have hu' : (u : MvPolynomial ι R) * ↑u⁻¹ = 1 := u.mul_inv
    have h1 : (u : MvPolynomial ι R) ≠ 0 := u.ne_zero
    have h2 : (↑u⁻¹ : MvPolynomial ι R) ≠ 0 := u⁻¹.ne_zero
    have := congrArg (degreeOf i) hu'
    rw [degreeOf_mul_eq h1 h2, degreeOf_one, hu, hdeg i] at this
    omega
  · intro a b hab
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hf0 hab
    have hb : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hf0 hab
    have hsum : ∀ k, degreeOf k a + degreeOf k b = 1 := by
      intro k
      rw [← degreeOf_mul_eq ha hb, ← hab, hdeg k]
    have key : (∀ k, degreeOf k a = 0) ∨ (∀ k, degreeOf k b = 0) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hcon
      have hwalk := (hconn.preconnected p q).some
      have hqS : q ∉ {k | degreeOf k a ≠ 0} := by
        simp only [Set.mem_ofPred_eq, not_not]
        have := hsum q
        omega
      obtain ⟨dt, _, h1, h2⟩ := hwalk.exists_boundary_dart {k | degreeOf k a ≠ 0} hp hqS
      simp only [Set.mem_ofPred_eq, not_not] at h1 h2
      obtain ⟨hneq, hall⟩ := dt.adj
      have s1 := hsum dt.fst
      have s2 := hsum dt.snd
      apply cross ι R a b ha hb dt.fst dt.snd hneq (by omega) h2 (by omega) (by omega)
      intro d hd
      rw [← hab] at hd
      have m1 := hmult d hd dt.fst
      have m2 := hmult d hd dt.snd
      rcases hall d hd with h | h <;> omega
    have const : ∀ c : MvPolynomial ι R, (∀ k, degreeOf k c = 0) →
        ∀ e, f = c * e → IsUnit c := by
      intro c hc e hce
      have htd : c.totalDegree = 0 := by
        rw [totalDegree_eq_zero_iff]
        intro m hm x
        have := monomial_le_degreeOf x hm
        rw [hc x] at this
        omega
      rw [totalDegree_eq_zero_iff_eq_C] at htd
      obtain ⟨c0, rfl⟩ : ∃ c0, c = C c0 := ⟨_, htd⟩
      suffices IsUnit c0 from this.map C
      rw [← Ideal.span_singleton_eq_top, eq_top_iff, ← hspan, Ideal.span_le]
      rintro _ ⟨d, rfl⟩
      rw [hce]
      simp only [coeff_C_mul, SetLike.mem_coe]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    rcases key with h | h
    · exact Or.inl (const a h b hab)
    · exact Or.inr (const b h a (by rw [hab, mul_comm]))

end OMA.P_arxiv_2111_05162

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05162.main :=
  OMA.P_arxiv_2111_05162.solution_main
