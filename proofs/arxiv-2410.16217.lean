import OMAStatements.S_arxiv_2410_16217
import Mathlib

namespace OMA.P_arxiv_2410_16217

open OMA.S_arxiv_2410_16217

theorem foldr_apply_eig {n : ℕ} (x : Module.End ℂ (Space n)) (eig : Fin n → ℂ)
    (v : Module.Basis (Fin n) ℂ (Space n)) (hx : ∀ j, x (v j) = eig j • v j)
    (j : Fin n) (L : List (Fin n)) :
    (L.foldr (fun i M => (x - eig i • LinearMap.id).comp M) LinearMap.id) (v j) =
      (L.map (fun i => eig j - eig i)).prod • v j := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.foldr_cons, LinearMap.comp_apply, ih, List.map_cons, List.prod_cons,
      map_smul, LinearMap.sub_apply, hx, LinearMap.smul_apply, LinearMap.id_apply,
      ← sub_smul, smul_smul, mul_comm]

theorem flag_apply {n : ℕ} (x : Module.End ℂ (Space n)) (eig : Fin n → ℂ)
    (v : Module.Basis (Fin n) ℂ (Space n)) (hx : ∀ j, x (v j) = eig j • v j)
    (s j : Fin n) :
    flagEndomorphism x eig s (v j) =
      (((List.finRange n).filter (fun i => i < s)).map (fun i => eig j - eig i)).prod • v j :=
  foldr_apply_eig x eig v hx j _

theorem coeff_ne_zero {n : ℕ} (eig : Fin n → ℂ) (hinj : Function.Injective eig) (s : Fin n) :
    (((List.finRange n).filter (fun i => i < s)).map (fun i => eig s - eig i)).prod ≠ 0 := by
  intro h
  rw [List.prod_eq_zero_iff, List.mem_map] at h
  obtain ⟨i, hi, he⟩ := h
  rw [List.mem_filter] at hi
  have hlt : i < s := by simpa using hi.2
  have : eig s = eig i := sub_eq_zero.mp he
  exact absurd (hinj this) (ne_of_gt hlt)

theorem coeff_eq_zero {n : ℕ} (eig : Fin n → ℂ) (s j : Fin n) (hj : j < s) :
    (((List.finRange n).filter (fun i => i < s)).map (fun i => eig j - eig i)).prod = 0 := by
  rw [List.prod_eq_zero_iff, List.mem_map]
  exact ⟨j, by simp [List.mem_filter, hj], sub_self _⟩

theorem solution_main : type_of% @OMA.S_arxiv_2410_16217.main := by
  intro n x eig v hinj hx S T
  constructor
  · intro h s hs t ht
    have hz : v s ∈ eigenflag v s := Submodule.subset_span ⟨s, le_refl s, rfl⟩
    have := h s hs t ht (v s) hz
    rw [flag_apply x eig v hx, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left (coeff_ne_zero eig hinj s)
  · intro h s hs t ht z hz
    have hle : eigenflag v s ≤
        LinearMap.ker ((LinearMap.proj t : Space n →ₗ[ℂ] ℂ).comp (flagEndomorphism x eig s)) := by
      unfold eigenflag
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [flag_apply x eig v hx, Pi.smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le (show j ≤ s from hj) with hlt | heq
      · rw [coeff_eq_zero eig s j hlt, zero_mul]
      · subst heq
        rw [h j hs t ht, mul_zero]
    have := hle hz
    simpa using this

end OMA.P_arxiv_2410_16217

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16217.main :=
  OMA.P_arxiv_2410_16217.solution_main
