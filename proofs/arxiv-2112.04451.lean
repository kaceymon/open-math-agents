import OMAStatements.S_arxiv_2112_04451
import Mathlib

namespace OMA.P_arxiv_2112_04451

open OMA.S_arxiv_2112_04451

theorem sum_eq (d : List Bool → ℝ) (hd : IsMartingale d) :
    ∀ (l : ℕ) (σ : List Bool),
      ∑ τ : Fin l → Bool, d (σ ++ List.ofFn τ) = 2 ^ l * d σ := by
  intro l
  induction l with
  | zero => intro σ; simp
  | succ n ih =>
    intro σ
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have h1 : ∀ b : Bool, ∑ y : Fin n → Bool,
        d (σ ++ List.ofFn ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) (b, y)))
        = 2 ^ n * d (σ ++ [b]) := by
      intro b
      rw [← ih (σ ++ [b])]
      refine Finset.sum_congr rfl ?_
      intro y _
      simp [Fin.consEquiv, List.ofFn_succ]
    rw [h1, h1, pow_succ, mul_assoc, hd.2 σ]
    ring

theorem solution_main : type_of% @OMA.S_arxiv_2112_04451.main := by
  intro δ k d σ hδ hk hd hpos
  set l := len δ k with hl
  set G := Finset.univ.filter fun τ : Fin l → Bool => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ
  set B := Finset.univ.filter fun τ : Fin l → Bool => ¬ d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ
  have hcard : (G.card : ℝ) + B.card = 2 ^ l := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin l → Bool)))
      (fun τ : Fin l → Bool => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hsum := sum_eq d hd l σ
  have hB : (B.card : ℝ) * ((δ : ℝ) * d σ) ≤ 2 ^ l * d σ := by
    rw [← hsum]
    calc (B.card : ℝ) * ((δ : ℝ) * d σ) = ∑ τ ∈ B, (δ : ℝ) * d σ := by simp
      _ ≤ ∑ τ ∈ B, d (σ ++ List.ofFn τ) := by
          refine Finset.sum_le_sum ?_
          intro τ hτ
          simp only [B, Finset.mem_filter] at hτ
          exact not_lt.mp hτ.2
      _ ≤ ∑ τ, d (σ ++ List.ofFn τ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => hd.1 _)
  have hδr : (1 : ℝ) < δ := by exact_mod_cast hδ
  have hB2 : (B.card : ℝ) * δ ≤ 2 ^ l := by
    have := hB
    rw [← mul_assoc] at this
    exact le_of_mul_le_mul_right this hpos
  -- l * (1 - 1/δ) ≥ k + 1
  have hq : (0 : ℚ) < 1 - 1 / δ := by
    have : 1 / δ < 1 := by rw [div_lt_one (by linarith)]; exact hδ
    linarith
  have hlq : ((k : ℚ) + 1) / (1 - 1 / δ) ≤ l := Nat.le_ceil _
  have hlq2 : (k : ℚ) + 1 ≤ l * (1 - 1 / δ) := by
    rwa [div_le_iff₀ hq] at hlq
  have hlr : (k : ℝ) + 1 ≤ l * (1 - 1 / (δ : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).mpr hlq2
    push_cast at this
    exact this
  have hpow : (l : ℝ) ≤ 2 ^ l := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  have hδpos : (0 : ℝ) < δ := by linarith
  have hBle : (B.card : ℝ) ≤ 2 ^ l / δ := by
    rw [le_div_iff₀ hδpos]; exact hB2
  have hG : (2 : ℝ) ^ l * (1 - 1 / δ) ≤ G.card := by
    have : (2 : ℝ) ^ l * (1 - 1 / δ) = 2 ^ l - 2 ^ l / δ := by ring
    rw [this]; linarith
  have hq' : (0 : ℝ) ≤ 1 - 1 / (δ : ℝ) := by
    have : 1 / (δ : ℝ) < 1 := by rw [div_lt_one hδpos]; exact hδr
    linarith
  have : (k : ℝ) ≤ G.card := by
    have := mul_le_mul_of_nonneg_right hpow hq'
    linarith
  exact_mod_cast this

end OMA.P_arxiv_2112_04451

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main :=
  OMA.P_arxiv_2112_04451.solution_main
