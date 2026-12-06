import OMAStatements.S_arxiv_1809_03717
import Mathlib

namespace OMA.P_arxiv_1809_03717

open Set Function

def orb {α : Type*} [TopologicalSpace α] (T : α → α) (x : α) : Set α :=
  closure (range fun n : ℕ => T^[n] x)

lemma mem_orb_self {α : Type*} [TopologicalSpace α] (T : α → α) (x : α) : x ∈ orb T x :=
  subset_closure ⟨0, rfl⟩

lemma orb_subset {α : Type*} [TopologicalSpace α] {T : α → α} {K : Set α}
    (hK : IsClosed K) (hT : MapsTo T K K) {x : α} (hx : x ∈ K) : orb T x ⊆ K :=
  closure_minimal (by rintro _ ⟨n, rfl⟩; exact hT.iterate n hx) hK

lemma orb_closed {α : Type*} [TopologicalSpace α] (T : α → α) (x : α) :
    IsClosed (orb T x) :=
  isClosed_closure

lemma orb_mapsTo {α : Type*} [TopologicalSpace α] {T : α → α} (hT : Continuous T) (x : α) :
    MapsTo T (orb T x) (orb T x) := by
  apply MapsTo.closure _ hT
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, Function.iterate_succ_apply' T n x⟩

lemma apply_mem_orb {α : Type*} [TopologicalSpace α] (T : α → α) (x : α) : T x ∈ orb T x :=
  subset_closure ⟨1, rfl⟩

theorem abstract_main {α β : Type*} [TopologicalSpace α] [CompactSpace α] [T2Space α]
    [TopologicalSpace β] [T2Space β] (T : α → α) (S : β → β) (hT : Continuous T)
    (φ : α → β) (hφ : Continuous φ) (hsurj : Surjective φ) (hsemi : Semiconj φ T S)
    (y : β) (hy : OMA.S_arxiv_1809_03717.UniformlyRecurrent S y) :
    ∃ x, φ x = y ∧ OMA.S_arxiv_1809_03717.UniformlyRecurrent T x ∧
      (Countable α → ∃ n : ℕ, 0 < n ∧ T^[n] x = x) := by
  classical
  have hyo : ∀ z ∈ orb S y, orb S z = orb S y := hy
  let F : Set α := φ ⁻¹' orb S y
  have hFc : IsClosed F := (orb_closed S y).preimage hφ
  have hFT : MapsTo T F F := by
    intro a ha
    show φ (T a) ∈ orb S y
    rw [hsemi a]
    have h1 : orb S (φ a) = orb S y := hyo (φ a) ha
    rw [← h1]
    exact apply_mem_orb S (φ a)
  let P : Set (Set α) := {K | K ⊆ F ∧ K.Nonempty ∧ IsClosed K ∧ MapsTo T K K}
  obtain ⟨a0, ha0⟩ := hsurj y
  have hF : F ∈ P := by
    refine ⟨subset_rfl, ⟨a0, ?_⟩, hFc, hFT⟩
    show φ a0 ∈ orb S y
    rw [ha0]
    exact mem_orb_self S y
  obtain ⟨M, -, hM⟩ := zorn_superset_nonempty P (fun c hcP hc hcne => by
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => sInter_subset_of_mem hs⟩
    · obtain ⟨s, hs⟩ := hcne
      exact (sInter_subset_of_mem hs).trans (hcP hs).1
    · have : Nonempty c := hcne.to_subtype
      refine IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed ?_
        (fun U hU => (hcP hU).2.1) (fun U hU => (hcP hU).2.2.1.isCompact)
        (fun U hU => (hcP hU).2.2.1)
      intro a ha b hb
      by_cases hab : a = b
      · subst hab
        exact ⟨a, ha, subset_rfl, subset_rfl⟩
      · rcases hc ha hb hab with h | h
        · exact ⟨a, ha, subset_rfl, h⟩
        · exact ⟨b, hb, h, subset_rfl⟩
    · exact isClosed_sInter fun U hU => (hcP hU).2.2.1
    · intro a ha
      rw [mem_sInter] at ha ⊢
      exact fun U hU => (hcP hU).2.2.2 (ha U hU)) F hF
  have hMP : M ∈ P := hM.1
  have hMorb : ∀ m ∈ M, orb T m = M := by
    intro m hm
    have hsub : orb T m ⊆ M := orb_subset hMP.2.2.1 hMP.2.2.2 hm
    exact Subset.antisymm hsub
      (hM.2 ⟨hsub.trans hMP.1, ⟨m, mem_orb_self T m⟩, orb_closed T m, orb_mapsTo hT m⟩ hsub)
  obtain ⟨m, hm⟩ := hMP.2.1
  have hMc : IsClosed (φ '' M) := (hMP.2.2.1.isCompact.image hφ).isClosed
  have hMS : MapsTo S (φ '' M) (φ '' M) := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨T a, hMP.2.2.2 ha, hsemi a⟩
  have hyM : y ∈ φ '' M := by
    have h1 : φ m ∈ orb S y := hMP.1 hm
    have h2 : orb S (φ m) = orb S y := hyo (φ m) h1
    have h3 : orb S (φ m) ⊆ φ '' M := orb_subset hMc hMS ⟨m, hm, rfl⟩
    rw [h2] at h3
    exact h3 (mem_orb_self S y)
  obtain ⟨x, hxM, hxy⟩ := hyM
  refine ⟨x, hxy, ?_, ?_⟩
  · show ∀ z ∈ orb T x, orb T z = orb T x
    intro z hz
    have hz' : z ∈ M := by
      rw [← hMorb x hxM]
      exact hz
    rw [hMorb z hz', hMorb x hxM]
  · intro hcount
    have : CompactSpace M := isCompact_iff_compactSpace.mp hMP.2.2.1.isCompact
    have : Nonempty M := hMP.2.1.to_subtype
    obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed
      (f := fun p : M => ({p} : Set M)) (fun p => isClosed_singleton) (by ext p; simp)
    obtain ⟨q, hq⟩ := hi
    rw [mem_interior] at hq
    obtain ⟨t, hts, hto, hqt⟩ := hq
    have hqi : q = i := hts hqt
    subst hqi
    obtain ⟨u, huo, hut⟩ := isOpen_induced_iff.mp hto
    set m0 : α := (q : α) with hm0
    have hm0M : m0 ∈ M := q.2
    have hTm0 : T m0 ∈ M := hMP.2.2.2 hm0M
    have hm0o : m0 ∈ orb T (T m0) := by
      rw [hMorb (T m0) hTm0]
      exact hm0M
    have hm0u : m0 ∈ u := by
      have : q ∈ Subtype.val ⁻¹' u := by rw [hut]; exact hqt
      exact this
    obtain ⟨w, hwu, j, hj⟩ := mem_closure_iff.mp hm0o u huo hm0u
    have hwM : w ∈ M := by
      rw [← hj]
      exact hMP.2.2.2.iterate j hTm0
    have hw : (⟨w, hwM⟩ : M) ∈ t := by
      rw [← hut]
      exact hwu
    have hwq : (⟨w, hwM⟩ : M) = q := hts hw
    have hwm0 : w = m0 := congrArg Subtype.val hwq
    have hper : IsPeriodicPt T (j + 1) m0 := by
      show T^[j + 1] m0 = m0
      rw [Function.iterate_succ_apply]
      have hj' : T^[j] (T m0) = w := hj
      rw [hj', hwm0]
    refine ⟨j + 1, Nat.succ_pos j, ?_⟩
    have hfin : ((fun k => T^[k] m0) '' Iio (j + 1)).Finite := (finite_Iio (j + 1)).image _
    have hsub : orb T m0 ⊆ (fun k => T^[k] m0) '' Iio (j + 1) := by
      apply closure_minimal _ hfin.isClosed
      rintro _ ⟨n, rfl⟩
      exact ⟨n % (j + 1), Nat.mod_lt _ (Nat.succ_pos j), hper.iterate_mod_apply n⟩
    have hxo : x ∈ orb T m0 := by
      rw [hMorb m0 hm0M]
      exact hxM
    obtain ⟨k, -, hk⟩ := hsub hxo
    rw [← hk]
    exact (hper.apply_iterate k).eq

theorem solution_main : type_of% @OMA.S_arxiv_1809_03717.main := by
  intro d A B _ _ _ _ _ _ X Y hXc hYc hX hY φ hφ hsurj hsemi v y hy
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXc.isCompact
  have hT : Continuous (OMA.S_arxiv_1809_03717.shiftOn X hX v) := by
    apply Continuous.subtype_mk
    show Continuous fun (x : X) (p : Fin d → ℤ) => (x : (Fin d → ℤ) → A) (p + v)
    exact continuous_pi fun p => (continuous_apply (p + v)).comp continuous_subtype_val
  obtain ⟨x, hx1, hx2, hx3⟩ := abstract_main _ _ hT φ hφ hsurj (hsemi v) y hy
  exact ⟨x, hx1, hx2, fun hc => hx3 hc.to_subtype⟩

end OMA.P_arxiv_1809_03717

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03717.main :=
  OMA.P_arxiv_1809_03717.solution_main
