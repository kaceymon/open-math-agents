import OMAStatements.S_arxiv_1910_03037
import Mathlib

namespace OMA.P_arxiv_1910_03037

theorem sqrt_exists {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (f : PowerSeries k) (c : k)
    (hc : c ≠ 0) (h : PowerSeries.constantCoeff f = c ^ 2) : ∃ a : PowerSeries k, a ^ 2 = f := by
  have h1 : (Polynomial.X ^ 2 - Polynomial.C f).eval (PowerSeries.C c) ∈
      Ideal.span {(PowerSeries.X : PowerSeries k)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [h]
  have hu : IsUnit ((Polynomial.X ^ 2 - Polynomial.C f).derivative.eval (PowerSeries.C c)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      sub_zero, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    simp
    exact ⟨h2, hc⟩
  obtain ⟨a, ha, -⟩ := HenselianRing.is_henselian (I := Ideal.span {(PowerSeries.X : PowerSeries k)})
    (Polynomial.X ^ 2 - Polynomial.C f) (Polynomial.monic_X_pow_sub_C f two_ne_zero)
    (PowerSeries.C c) h1 (hu.map _)
  refine ⟨a, ?_⟩
  have := ha.eq_zero
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at this
  exact sub_eq_zero.mp this

theorem card_ker {k : Type*} [Field k] [Finite k] (hk : ringChar k ≠ 2) :
    Nat.card (powMonoidHom 2 : kˣ →* kˣ).ker = 2 := by
  have hset : ((powMonoidHom 2 : kˣ →* kˣ).ker : Set kˣ) = {1, -1} := by
    ext u
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      Units.val_neg]
    exact sq_eq_one_iff
  have hne : (1 : kˣ) ≠ -1 := by
    intro h
    apply hk
    rw [← neg_one_eq_one_iff]
    have := congrArg Units.val h
    simp at this
    exact this.symm
  rw [← SetLike.coe_sort_coe, hset, Nat.card_coe_set_eq, Set.ncard_pair hne]

theorem solution_main : type_of% @OMA.S_arxiv_1910_03037.main := by
  intro k _ _ hk squares seriesSquares reduction
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  have hsurj : Function.Surjective reduction := by
    intro w
    refine ⟨Units.map (PowerSeries.C (R := k)).toMonoidHom w, ?_⟩
    ext
    simp [reduction]
  have heq : seriesSquares = squares.comap reduction := by
    ext u
    simp only [seriesSquares, squares, Subgroup.mem_comap, MonoidHom.mem_range,
      powMonoidHom_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨reduction v, by simp⟩
    · rintro ⟨w, hw⟩
      have hc : PowerSeries.constantCoeff (u : PowerSeries k) = (w : k) ^ 2 := by
        have := congrArg Units.val hw
        simp [reduction] at this
        exact this.symm
      obtain ⟨a, ha⟩ := sqrt_exists h2 (u : PowerSeries k) w w.ne_zero hc
      have hau : IsUnit a := by
        have : IsUnit (a ^ 2) := by rw [ha]; exact u.isUnit
        exact (isUnit_pow_iff two_ne_zero).mp this
      refine ⟨hau.unit, ?_⟩
      ext
      simp [ha]
  refine ⟨heq, ?_⟩
  rw [heq, Subgroup.index_comap_of_surjective _ hsurj]
  simp only [squares]
  rw [Subgroup.index_range, card_ker hk]

end OMA.P_arxiv_1910_03037

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03037.main :=
  OMA.P_arxiv_1910_03037.solution_main
