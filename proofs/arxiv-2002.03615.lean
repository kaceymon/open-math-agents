import OMAStatements.S_arxiv_2002_03615
import Mathlib

namespace OMA.P_arxiv_2002_03615

open Dynamics

lemma iter_symm {X : Type*} [MetricSpace X] (f : X ≃ₜ X) :
    ∀ (a : ℕ) (x : X), (⇑f)^[a] ((⇑f.symm)^[a] x) = x := by
  intro a
  induction a with
  | zero => intro x; rfl
  | succ a ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
    exact f.apply_symm_apply x

lemma exists_n (b C : ℝ) (hb : b < 1) :
    ∃ n : ℕ, 0 < n ∧ C * (n : ℝ) ^ b < n := by
  have h1 : (0 : ℝ) < 1 - b := by linarith
  have ht : Filter.Tendsto (fun n : ℕ => ((n : ℝ)) ^ (1 - b)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h1).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_gt_atTop C)
  refine ⟨N + 1, Nat.succ_pos _, ?_⟩
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have h2 := hN (N + 1) (by omega)
  have h3 : ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) ^ (1 - b) * ((N + 1 : ℕ) : ℝ) ^ b := by
    rw [← Real.rpow_add hpos]
    simp
  have h4 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ b := Real.rpow_pos_of_pos hpos b
  calc C * ((N + 1 : ℕ) : ℝ) ^ b < ((N + 1 : ℕ) : ℝ) ^ (1 - b) * ((N + 1 : ℕ) : ℝ) ^ b :=
        mul_lt_mul_of_pos_right h2 h4
    _ = _ := h3.symm

lemma close_step {X : Type*} [MetricSpace X] (f : X ≃ₜ X) (ε : ℝ) (n : ℕ) (x c : X)
    (t t' : ℕ) (htt : t < t') (ht' : t' < n)
    (h1 : ∀ k < n, dist ((⇑f)^[k] ((⇑f.symm)^[t] x)) ((⇑f)^[k] c) < ε / 2)
    (h2 : ∀ k < n, dist ((⇑f)^[k] ((⇑f.symm)^[t'] x)) ((⇑f)^[k] c) < ε / 2) :
    ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ dist x ((⇑f)^[j] x) ≤ ε := by
  refine ⟨t' - t, by omega, by omega, ?_⟩
  have a1 := h1 t' ht'
  have a2 := h2 t' ht'
  rw [iter_symm] at a2
  have e : (⇑f)^[t'] ((⇑f.symm)^[t] x) = (⇑f)^[t' - t] x := by
    have : t' = (t' - t) + t := by omega
    rw [this, Function.iterate_add_apply, iter_symm]
    congr 1
    omega
  rw [e] at a1
  have := dist_triangle x ((⇑f)^[t'] c) ((⇑f)^[t' - t] x)
  rw [dist_comm ((⇑f)^[t'] c)] at this
  linarith

theorem solution_main : type_of% @OMA.S_arxiv_2002_03615.main := by
  intro X _ _ f hf ε hε
  obtain ⟨b, _, hb, hcov⟩ := hf
  obtain ⟨C, hC, hS⟩ := hcov (ε / 2) (by linarith)
  obtain ⟨n, hn, hCn⟩ := exists_n b C hb
  obtain ⟨S, hScov, hScard⟩ := hS n hn
  refine ⟨n, hn, fun x => ?_⟩
  have hc : ∀ z : X, ∃ y ∈ S, ∀ k < n, dist ((⇑f)^[k] z) ((⇑f)^[k] y) < ε / 2 := by
    intro z
    obtain ⟨y, hy, hzy⟩ := hScov (Set.mem_univ z)
    refine ⟨y, hy, ?_⟩
    have := (mem_dynEntourage).1 hzy
    intro k hk
    exact this k hk
  choose g hgS hg using hc
  have hcard : S.card < (Finset.range n).card := by
    rw [Finset.card_range]
    have : (S.card : ℝ) < n := lt_of_le_of_lt hScard hCn
    exact_mod_cast this
  obtain ⟨t, ht, t', ht', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun t => g ((⇑f.symm)^[t] x)) (fun t _ => hgS _)
  simp only [Finset.mem_range] at ht ht'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · apply close_step f ε n x (g ((⇑f.symm)^[t] x)) t t' h ht'
    · exact hg _
    · rw [heq]; exact hg _
  · apply close_step f ε n x (g ((⇑f.symm)^[t] x)) t' t h ht
    · rw [heq]; exact hg _
    · exact hg _

end OMA.P_arxiv_2002_03615

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03615.main :=
  OMA.P_arxiv_2002_03615.solution_main
