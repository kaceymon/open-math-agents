import OMAStatements.S_arxiv_2307_00416
import Mathlib

namespace OMA.P_arxiv_2307_00416

open OMA.S_arxiv_2307_00416

theorem thickness_le_iff {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (n : ℕ) : thickness I ≤ n ↔ I.radical ^ n ≤ I := by
  classical
  have key : thickness I =
      Nat.find (I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing) := by
    unfold thickness
    congr
  rw [key]
  constructor
  · intro h
    exact le_trans (Ideal.pow_le_pow_right h)
      (Nat.find_spec (I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing))
  · intro h
    exact Nat.find_min' _ h

theorem local_pow_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (P : Ideal R) [P.IsPrime] (n : ℕ) :
    (I.map (algebraMap R (Localization.AtPrime P))).radical ^ n =
      (I.radical ^ n).map (algebraMap R (Localization.AtPrime P)) := by
  rw [Ideal.map_pow, IsLocalization.map_radical P.primeCompl]

theorem localThickness_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (P : {P : Ideal R // P.IsMaximal}) :
    localThickness I P ≤ thickness I := by
  have : P.val.IsPrime := P.property.isPrime
  unfold localThickness
  rw [thickness_le_iff, local_pow_le]
  exact Ideal.map_mono ((thickness_le_iff I _).1 le_rfl)

theorem solution_main : type_of% @OMA.S_arxiv_2307_00416.main := by
  intro R _ _ I
  apply le_antisymm
  · rw [thickness_le_iff]
    apply Ideal.le_of_localization_maximal
    intro P hP
    have hle : localThickness I ⟨P, hP⟩ ≤
        ⨆ Q : {Q : Ideal R // Q.IsMaximal}, localThickness I Q :=
      le_ciSup (f := fun Q => localThickness I Q)
        ⟨thickness I, by rintro _ ⟨Q, rfl⟩; exact localThickness_le I Q⟩ ⟨P, hP⟩
    have h2 := (thickness_le_iff _ _).1 hle
    rw [local_pow_le] at h2
    exact h2
  · exact ciSup_le' (fun P => localThickness_le I P)

end OMA.P_arxiv_2307_00416

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00416.main :=
  OMA.P_arxiv_2307_00416.solution_main
