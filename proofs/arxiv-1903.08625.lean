import OMAStatements.S_arxiv_1903_08625
import Mathlib

namespace OMA.P_arxiv_1903_08625

open OMA.S_arxiv_1903_08625

theorem refl_qs (x : ℝ) : QuasiSolovay x x := by
  refine ⟨2, 1, fun q => Part.some q, by norm_num, by norm_num, Computable.id.partrec, ?_⟩
  intro q hq
  refine ⟨q, Part.mem_some q, hq, ?_⟩
  have : 0 < x - value q := by linarith
  push_cast
  nlinarith

theorem trans_qs (x y z : ℝ) (h1 : QuasiSolovay x y) (h2 : QuasiSolovay y z) :
    QuasiSolovay x z := by
  obtain ⟨d1, k1, f1, hd1, hk1, hf1, H1⟩ := h1
  obtain ⟨d2, k2, f2, hd2, hk2, hf2, H2⟩ := h2
  refine ⟨d1 ^ k2 * d2, k1 * k2, fun q => (f2 q).bind f1, by positivity,
    Nat.mul_pos hk1 hk2, hf2.bind (hf1.comp Computable.snd), ?_⟩
  intro q hq
  obtain ⟨r, hr, hry, hr2⟩ := H2 q hq
  obtain ⟨s, hs, hsx, hs1⟩ := H1 r hry
  refine ⟨s, Part.mem_bind_iff.mpr ⟨r, hr, hs⟩, hsx, ?_⟩
  have hxs : 0 < x - value s := by linarith
  have hpos : (0 : ℝ) ≤ (x - value s) ^ k1 := by positivity
  have hk2' : k2 ≠ 0 := Nat.pos_iff_ne_zero.mp hk2
  have step1 : ((x - value s) ^ k1) ^ k2 < ((d1 : ℝ) * (y - value r)) ^ k2 :=
    pow_lt_pow_left₀ hs1 hpos hk2'
  have hd1r : (0 : ℝ) < (d1 : ℝ) ^ k2 := by positivity
  have step2 : ((d1 : ℝ) * (y - value r)) ^ k2 < (d1 : ℝ) ^ k2 * ((d2 : ℝ) * (z - value q)) := by
    rw [mul_pow]
    exact mul_lt_mul_of_pos_left hr2 hd1r
  rw [pow_mul]
  push_cast
  calc ((x - value s) ^ k1) ^ k2 < ((d1 : ℝ) * (y - value r)) ^ k2 := step1
    _ < (d1 : ℝ) ^ k2 * ((d2 : ℝ) * (z - value q)) := step2
    _ = (d1 : ℝ) ^ k2 * (d2 : ℝ) * (z - value q) := by ring

theorem solution_main : type_of% @OMA.S_arxiv_1903_08625.main :=
  ⟨fun x => refl_qs x.1, fun x y z h1 h2 => trans_qs x.1 y.1 z.1 h1 h2⟩

end OMA.P_arxiv_1903_08625

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08625.main :=
  OMA.P_arxiv_1903_08625.solution_main
