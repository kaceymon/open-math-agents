import OMAStatements.S_arxiv_2109_04938
import Mathlib

namespace OMA.P_arxiv_2109_04938

open OMA.S_arxiv_2109_04938

theorem sigma_zeta (n : ℕ) (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] :
    residueAut n K (-1) (IsCyclotomicExtension.zeta n.succ ℚ K) =
      (IsCyclotomicExtension.zeta n.succ ℚ K)⁻¹ := by
  have hζ := IsCyclotomicExtension.zeta_spec n.succ ℚ K
  have h1 : (IsCyclotomicExtension.autEquivPow K
      (Polynomial.cyclotomic.irreducible_rat (Nat.succ_pos n))) (residueAut n K (-1)) = -1 := by
    unfold residueAut
    exact MulEquiv.apply_symm_apply _ _
  have h2 : hζ.autToPow ℚ (residueAut n K (-1)) = -1 := h1
  rw [← hζ.autToPow_spec ℚ (residueAut n K (-1)), h2]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, hζ.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  simp

theorem key (n : ℕ) (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] (e : K →ₐ[ℚ] ℂ) (x : K) :
    e (residueAut n K (-1) x) = (starRingEnd ℂ) (e x) := by
  have hζ := IsCyclotomicExtension.zeta_spec n.succ ℚ K
  have hext : e.comp (residueAut n K (-1)).toAlgHom =
      ((starRingEnd ℂ).toRatAlgHom).comp e := by
    apply AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    show e (residueAut n K (-1) (IsCyclotomicExtension.zeta n.succ ℚ K)) =
      (starRingEnd ℂ) (e (IsCyclotomicExtension.zeta n.succ ℚ K))
    rw [sigma_zeta, map_inv₀]
    have hp : (e (IsCyclotomicExtension.zeta n.succ ℚ K)) ^ n.succ = 1 := by
      rw [← map_pow, hζ.pow_eq_one, map_one]
    have hn : ‖e (IsCyclotomicExtension.zeta n.succ ℚ K)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one hp (Nat.succ_ne_zero n)
    rw [Complex.inv_eq_conj hn]
  have := congrArg (fun f => f x) hext
  simpa using this

theorem solution_main : type_of% @OMA.S_arxiv_2109_04938.main := by
  intro n K G V _ _ _ _ _ _ _ _ ρ e χ hχ
  constructor
  · constructor
    · intro h g
      apply e.toRingHom.injective
      change e _ = e _
      rw [key, hχ, Complex.conj_eq_iff_im]
      exact h g
    · intro h g
      have hg : residueAut n K (-1) (χ g) = χ g := h g
      have := congrArg e hg
      rw [key, hχ, Complex.conj_eq_iff_im] at this
      exact this
  · constructor
    · intro h u hu g
      have hm : (-u : (ZMod n.succ)ˣ) = -1 * u := by simp
      rw [hm, map_mul, AlgEquiv.mul_apply, hu g, h g]
    · intro h
      apply h 1
      intro g
      simp
end OMA.P_arxiv_2109_04938

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main :=
  OMA.P_arxiv_2109_04938.solution_main
