import OMAStatements.S_arxiv_2501_06045
import Mathlib

namespace OMA.P_arxiv_2501_06045

open TensorProduct Coalgebra

theorem left_fwd {k H C : Type*} [CommRing k] [AddCommGroup H] [Module k H] [Coalgebra k H]
    [AddCommGroup C] [Module k C] (f : H →ₗ[k] C) (u : C) (x : H)
    (h : f.rTensor H (comul (R := k) x) = u ⊗ₜ[k] x) : f x = counit (R := k) x • u := by
  have e0 : (f.rTensor k).comp ((counit (R := k) : H →ₗ[k] k).lTensor H) =
      ((counit (R := k) : H →ₗ[k] k).lTensor C).comp (f.rTensor H) := by
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  have e := LinearMap.congr_fun e0 (comul (R := k) x)
  simp only [LinearMap.comp_apply] at e
  rw [h, lTensor_counit_comul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] at e
  have := congrArg (TensorProduct.rid k C) e
  simpa using this

theorem right_fwd {k H C : Type*} [CommRing k] [AddCommGroup H] [Module k H] [Coalgebra k H]
    [AddCommGroup C] [Module k C] (f : H →ₗ[k] C) (u : C) (x : H)
    (h : f.lTensor H (comul (R := k) x) = x ⊗ₜ[k] u) : f x = counit (R := k) x • u := by
  have e0 : (f.lTensor k).comp ((counit (R := k) : H →ₗ[k] k).rTensor H) =
      ((counit (R := k) : H →ₗ[k] k).rTensor C).comp (f.lTensor H) := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  have e := LinearMap.congr_fun e0 (comul (R := k) x)
  simp only [LinearMap.comp_apply] at e
  rw [h, rTensor_counit_comul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] at e
  have := congrArg (TensorProduct.lid k C) e
  simpa using this

theorem left_bwd {k H C : Type*} [CommRing k] [AddCommGroup H] [Module k H] [Coalgebra k H]
    [AddCommGroup C] [Module k C] (f : H →ₗ[k] C) (u : C) (A : Submodule k H)
    (hA : ∀ x ∈ A, comul (R := k) x ∈ LinearMap.range (A.subtype.rTensor H))
    (hf : ∀ x ∈ A, f x = counit (R := k) x • u) (x : H) (hx : x ∈ A) :
    f.rTensor H (comul (R := k) x) = u ⊗ₜ[k] x := by
  obtain ⟨y, hy⟩ := hA x hx
  have key : f.comp A.subtype =
      (LinearMap.toSpanSingleton k C u).comp ((counit (R := k) : H →ₗ[k] k).comp A.subtype) := by
    ext a
    simp [hf a a.2]
  rw [← hy, ← LinearMap.rTensor_comp_apply, key, LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply,
    hy, rTensor_counit_comul, LinearMap.rTensor_tmul]
  simp

theorem right_bwd {k H C : Type*} [CommRing k] [AddCommGroup H] [Module k H] [Coalgebra k H]
    [AddCommGroup C] [Module k C] (f : H →ₗ[k] C) (u : C) (A : Submodule k H)
    (hA : ∀ x ∈ A, comul (R := k) x ∈ LinearMap.range (A.subtype.lTensor H))
    (hf : ∀ x ∈ A, f x = counit (R := k) x • u) (x : H) (hx : x ∈ A) :
    f.lTensor H (comul (R := k) x) = x ⊗ₜ[k] u := by
  obtain ⟨y, hy⟩ := hA x hx
  have key : f.comp A.subtype =
      (LinearMap.toSpanSingleton k C u).comp ((counit (R := k) : H →ₗ[k] k).comp A.subtype) := by
    ext a
    simp [hf a a.2]
  rw [← hy, ← LinearMap.lTensor_comp_apply, key, LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply,
    hy, lTensor_counit_comul, LinearMap.lTensor_tmul]
  simp

theorem ker_iff {k H C : Type*} [Field k] [Ring H] [Bialgebra k H]
    [AddCommGroup C] [Module k C] (f : H →ₗ[k] C) (A : Submodule k H) (h1 : (1 : H) ∈ A) :
    (∀ x ∈ A, f x = counit (R := k) x • f 1) ↔
      A ⊓ LinearMap.ker (counit (R := k) : H →ₗ[k] k) ≤ LinearMap.ker f := by
  constructor
  · intro h x hx
    obtain ⟨hxA, hxe⟩ := Submodule.mem_inf.mp hx
    rw [LinearMap.mem_ker] at hxe ⊢
    rw [h x hxA, hxe, zero_smul]
  · intro h x hx
    have hm : x - counit (R := k) x • (1 : H) ∈ A ⊓ LinearMap.ker (counit (R := k) : H →ₗ[k] k) := by
      refine Submodule.mem_inf.mpr ⟨A.sub_mem hx (A.smul_mem _ h1), ?_⟩
      rw [LinearMap.mem_ker, map_sub, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one,
        sub_self]
    have := h hm
    rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at this
    exact this

theorem solution_main : type_of% @OMA.S_arxiv_2501_06045.main := by
  intro k H C _ _ _ _ _ _ _ π _ A B hA hB
  have l1 : (∀ x ∈ A, π.toLinearMap.rTensor H (comul (R := k) x) = π 1 ⊗ₜ[k] x) ↔
      (∀ x ∈ A, π x = counit (R := k) x • π 1) :=
    ⟨fun h x hx => left_fwd π.toLinearMap (π 1) x (h x hx),
      fun h x hx => left_bwd π.toLinearMap (π 1) A hA h x hx⟩
  have r1 : (∀ x ∈ B, π.toLinearMap.lTensor H (comul (R := k) x) = x ⊗ₜ[k] π 1) ↔
      (∀ x ∈ B, π x = counit (R := k) x • π 1) :=
    ⟨fun h x hx => right_fwd π.toLinearMap (π 1) x (h x hx),
      fun h x hx => right_bwd π.toLinearMap (π 1) B hB h x hx⟩
  refine ⟨l1, r1, fun h1 => l1.trans (ker_iff π.toLinearMap A h1),
    fun h1 => r1.trans (ker_iff π.toLinearMap B h1)⟩

end OMA.P_arxiv_2501_06045

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045.main :=
  OMA.P_arxiv_2501_06045.solution_main
