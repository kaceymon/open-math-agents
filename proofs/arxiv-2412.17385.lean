import OMAStatements.S_arxiv_2412_17385
import Mathlib

namespace OMA.P_arxiv_2412_17385

/-- The distance from a point outside K to K is never attained. -/
theorem infDist_lt_dist (L : Type) [NormedField L] (K : Subfield L) (y : L)
    (hK : ∀ w : L, w ≠ 0 → ∃ k : K, ‖w - (k : L)‖ < ‖w‖) (hy : y ∉ K)
    (k : L) (hk : k ∈ K) : Metric.infDist y (K : Set L) < dist y k := by
  have hle : Metric.infDist y (K : Set L) ≤ dist y k := Metric.infDist_le_dist_of_mem hk
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have hw : y - k ≠ 0 := by
      intro h0
      apply hy
      have : y = k := sub_eq_zero.mp h0
      rw [this]; exact hk
    obtain ⟨k', hk'⟩ := hK (y - k) hw
    have hmem : k + (k' : L) ∈ (K : Set L) := K.add_mem hk k'.2
    have h1 := Metric.infDist_le_dist_of_mem (x := y) hmem
    rw [dist_eq_norm] at h1 h
    have : y - (k + (k' : L)) = y - k - k' := by ring
    rw [this] at h1
    linarith

theorem dist_eq_of_close (L : Type) [NormedField L] [IsUltrametricDist L] (y z k : L) (r : ℝ)
    (hyz : dist y z ≤ r) (hk : r < dist y k) : dist z k = dist y k := by
  have h1 : dist z k ≤ max (dist z y) (dist y k) := dist_triangle_max z y k
  have h2 : dist y k ≤ max (dist y z) (dist z k) := dist_triangle_max y z k
  rw [dist_comm z y] at h1
  have h3 : max (dist y z) (dist y k) = dist y k := max_eq_right (by linarith)
  rw [h3] at h1
  rcases le_total (dist y z) (dist z k) with h | h
  · rw [max_eq_right h] at h2; linarith
  · rw [max_eq_left h] at h2; linarith

theorem solution_main : type_of% @OMA.S_arxiv_2412_17385.main := by
  intro L _ _ K _ x y a b hK hx hy hdist
  set dy := Metric.infDist y (K : Set L) with hdy
  set dx := Metric.infDist x (K : Set L) with hdx
  set z : L := (a : L) * x + b with hz
  have hne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  have hclosed : IsClosed (K : Set L) := by
    have : IsComplete (K : Set L) := completeSpace_coe_iff_isComplete.mp inferInstance
    exact this.isClosed
  have hdxpos : 0 < dx := (hclosed.notMem_iff_infDist_pos hne).mp hx
  have key : ∀ k : L, k ∈ K → dist z k = dist y k := fun k hk =>
    dist_eq_of_close L y z k dy hdist (infDist_lt_dist L K y hK hy k hk)
  have ha : (a : L) ≠ 0 := by
    intro h0
    have hb := key b b.2
    have hzb : z = b := by rw [hz, h0]; ring
    rw [hzb, dist_self] at hb
    have := infDist_lt_dist L K y hK hy b b.2
    have := Metric.infDist_nonneg (x := y) (s := (K : Set L))
    linarith
  have hapos : 0 < ‖(a : L)‖ := norm_pos_iff.mpr ha
  have hA : ‖(a : L)‖ * dx ≤ dy := by
    rw [Metric.le_infDist hne]
    intro k hk
    rw [← key k hk]
    have hmem : ((k : L) - b) / a ∈ (K : Set L) :=
      K.div_mem (K.sub_mem hk b.2) a.2
    have h1 := Metric.infDist_le_dist_of_mem (x := x) hmem
    have h2 : dist z k = ‖(a : L)‖ * dist x (((k : L) - b) / a) := by
      rw [dist_eq_norm, dist_eq_norm, ← norm_mul]
      congr 1
      rw [hz]; field_simp; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have hB : dy ≤ ‖(a : L)‖ * dx := by
    rw [← div_le_iff₀' hapos]
    rw [Metric.le_infDist hne]
    intro k hk
    rw [div_le_iff₀' hapos]
    have hmem : (a : L) * k + b ∈ (K : Set L) :=
      K.add_mem (K.mul_mem a.2 hk) b.2
    have h1 := Metric.infDist_le_dist_of_mem (x := y) hmem
    rw [← key _ hmem] at h1
    have h2 : dist z ((a : L) * k + b) = ‖(a : L)‖ * dist x k := by
      rw [dist_eq_norm, dist_eq_norm, ← norm_mul]
      congr 1
      rw [hz]; ring
    linarith
  rw [eq_div_iff hdxpos.ne']
  linarith

end OMA.P_arxiv_2412_17385

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main :=
  OMA.P_arxiv_2412_17385.solution_main
