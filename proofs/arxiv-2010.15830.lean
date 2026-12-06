import OMAStatements.S_arxiv_2010_15830
import Mathlib

namespace OMA.P_arxiv_2010_15830

open MeasureTheory
open scoped ENNReal
open OMA.S_arxiv_2010_15830

lemma measSet_atSite {d : ℕ} (n : ℕ) (y : Site d) :
    MeasurableSet (atSite (d := d) n y) := by
  show MeasurableSet ((fun p : Path d => p n) ⁻¹' {y})
  exact (measurable_pi_apply n) (measurableSet_singleton y)

lemma measSet_notIn {d : ℕ} (k : ℕ) (B : Finset (Site d)) :
    MeasurableSet {p : Path d | p k ∉ B} := by
  show MeasurableSet ((fun p : Path d => p k) ⁻¹' (↑B : Set (Site d))ᶜ)
  exact (measurable_pi_apply k) B.measurableSet.compl

lemma measSet_escape {d : ℕ} (B : Finset (Site d)) :
    MeasurableSet (escape B) := by
  have : escape B = ⋂ n : ℕ, {p : Path d | p (n + 1) ∉ B} := by
    ext p; simp [escape]
  rw [this]
  exact MeasurableSet.iInter (fun n => measSet_notIn (n + 1) B)

/-- the event: at time n the walk is at y and never visits B afterwards -/
def lastAt {d : ℕ} (B : Finset (Site d)) (n : ℕ) (y : Site d) : Set (Path d) :=
  {p | p n = y ∧ (fun j => p (n + j)) ∈ escape B}

lemma lastAt_eq {d : ℕ} (B : Finset (Site d)) (n : ℕ) (y : Site d) :
    lastAt B n y = atSite n y ∩ ⋂ m : ℕ, {p : Path d | p (n + (m + 1)) ∉ B} := by
  ext p; simp [lastAt, atSite, escape]

lemma measSet_lastAt {d : ℕ} (B : Finset (Site d)) (n : ℕ) (y : Site d) :
    MeasurableSet (lastAt B n y) := by
  rw [lastAt_eq]
  exact (measSet_atSite n y).inter
    (MeasurableSet.iInter (fun m => measSet_notIn (n + (m + 1)) B))

def lastN {d : ℕ} (B : Finset (Site d)) (n : ℕ) : Set (Path d) :=
  ⋃ y ∈ B, lastAt B n y

lemma measSet_lastN {d : ℕ} (B : Finset (Site d)) (n : ℕ) :
    MeasurableSet (lastN B n) :=
  Finset.measurableSet_biUnion B (fun y _ => measSet_lastAt B n y)

lemma mem_lastN {d : ℕ} (B : Finset (Site d)) (n : ℕ) (p : Path d) :
    p ∈ lastN B n ↔ p n ∈ B ∧ ∀ m : ℕ, p (n + (m + 1)) ∉ B := by
  simp only [lastN, Set.mem_iUnion, lastAt, Set.mem_ofPred_eq, escape, exists_prop]
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    exact ⟨h1 ▸ hy, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p n, h1, rfl, h2⟩

lemma lastN_disj {d : ℕ} (B : Finset (Site d)) :
    Pairwise (fun a b => Disjoint (lastN B a) (lastN B b)) := by
  have key : ∀ a b : ℕ, a < b → Disjoint (lastN B a) (lastN B b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro p ha hb
    rw [mem_lastN] at ha hb
    have := ha.2 (b - a - 1)
    have e : a + (b - a - 1 + 1) = b := by omega
    rw [e] at this
    exact this hb.1
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h
  · exact (key b a h).symm

lemma measure_lastN {d : ℕ} (X : Walk d) (x : Site d) (B : Finset (Site d)) (n : ℕ) :
    X.law x (lastN B n) = ∑ y ∈ B, X.law x (atSite n y) * X.law y (escape B) := by
  rw [lastN, measure_biUnion_finset]
  · apply Finset.sum_congr rfl
    intro y _
    exact X.markov x y n (escape B) (measSet_escape B)
  · intro y1 _ y2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p h1 h2
    exact hne (h1.1.symm.trans h2.1)
  · intro y _
    exact measSet_lastAt B n y

lemma union_lastN_sub {d : ℕ} (B : Finset (Site d)) :
    (⋃ n, lastN B n) ⊆ hit B := by
  intro p hp
  rw [Set.mem_iUnion] at hp
  obtain ⟨n, hn⟩ := hp
  rw [mem_lastN] at hn
  exact ⟨n, hn.1⟩

lemma hit_ae_sub {d : ℕ} (X : Walk d) (x : Site d) (B : Finset (Site d)) :
    hit B ≤ᵐ[X.law x] (⋃ n, lastN B n) := by
  filter_upwards [X.transient x B] with p hp
  intro hs
  obtain ⟨N, hN⟩ := hp
  obtain ⟨m, hm⟩ := hs
  have hmN : m ≤ N := by
    by_contra h
    exact hN m (by omega) hm
  show p ∈ ⋃ n, lastN B n
  rw [Set.mem_iUnion]
  refine ⟨Nat.findGreatest (fun k => p k ∈ B) N, ?_⟩
  rw [mem_lastN]
  refine ⟨Nat.findGreatest_spec (P := fun k => p k ∈ B) hmN hm, ?_⟩
  intro j hj
  by_cases hle : Nat.findGreatest (fun k => p k ∈ B) N + (j + 1) ≤ N
  · exact Nat.findGreatest_is_greatest (P := fun k => p k ∈ B) (by omega) hle hj
  · exact hN _ (by omega) hj

lemma key_identity {d : ℕ} (X : Walk d) (x : Site d) (B : Finset (Site d)) :
    ∑ y ∈ B, green X x y * X.law y (escape B) = X.law x (hit B) := by
  have h1 : X.law x (⋃ n, lastN B n) = X.law x (hit B) :=
    le_antisymm (measure_mono (union_lastN_sub B)) (measure_mono_ae (hit_ae_sub X x B))
  rw [← h1, measure_iUnion (lastN_disj B) (measSet_lastN B)]
  simp only [measure_lastN]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro y _
  rw [green, ENNReal.tsum_mul_right]

lemma cross_form1 {d : ℕ} (X : Walk d) (A B : Finset (Site d)) :
    crossTerm X A B = (2 * (d : ℝ≥0∞)) * ∑ x ∈ A, X.law x (escape A) * X.law x (hit B) := by
  rw [crossTerm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← key_identity X x B, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma cross_form2 {d : ℕ} (X : Walk d) (hsym : ∀ x y, green X x y = green X y x)
    (A B : Finset (Site d)) :
    crossTerm X A B = (2 * (d : ℝ≥0∞)) * ∑ y ∈ B, X.law y (escape B) * X.law y (hit A) := by
  rw [crossTerm, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [← key_identity X y A, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hsym x y]
  ring

lemma hit_mono {d : ℕ} {B B' : Finset (Site d)} (h : B ⊆ B') : hit B ⊆ hit B' := by
  rintro p ⟨n, hn⟩
  exact ⟨n, h hn⟩

lemma cross_ne_top {d : ℕ} (X : Walk d) (hfin : ∀ x y, green X x y ≠ ⊤)
    (A B : Finset (Site d)) : crossTerm X A B ≠ ⊤ := by
  have : ∀ x, IsProbabilityMeasure (X.law x) := X.probability
  rw [crossTerm]
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d)) ?_
  refine ENNReal.sum_ne_top.2 (fun x _ => ENNReal.sum_ne_top.2 (fun y _ => ?_))
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (hfin x y))
    (measure_ne_top _ _)

theorem solution_main : type_of% @OMA.S_arxiv_2010_15830.main := by
  intro d X hsym hfin A A' B B' hA hB
  apply ENNReal.toReal_mono (cross_ne_top X hfin A' B')
  calc crossTerm X A B ≤ crossTerm X A B' := by
        rw [cross_form1, cross_form1]
        gcongr with x _
        exact hit_mono hB
    _ ≤ crossTerm X A' B' := by
        rw [cross_form2 X hsym, cross_form2 X hsym]
        gcongr with y _
        exact hit_mono hA

end OMA.P_arxiv_2010_15830

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_15830.main :=
  OMA.P_arxiv_2010_15830.solution_main
