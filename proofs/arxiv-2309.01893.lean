import OMAStatements.S_arxiv_2309_01893
import Mathlib

namespace OMA.P_arxiv_2309_01893

open Set

/-- Extension of a function on an interval to the whole line, linear with slope one outside. -/
noncomputable def clampExt (g : ℝ → ℝ) (a b : ℝ) (t : ℝ) : ℝ :=
  g (max a (min t b)) + (t - max a (min t b))

lemma clamp_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : max a (min t b) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

lemma clampExt_eq {g : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Icc a b) : clampExt g a b t = g t := by
  have : max a (min t b) = t := by
    rw [min_eq_left ht.2, max_eq_right ht.1]
  simp [clampExt, this]

lemma clampExt_cont {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    Continuous (clampExt g a b) := by
  have hc : Continuous (fun t : ℝ => max a (min t b)) :=
    continuous_const.max (continuous_id.min continuous_const)
  have h1 : Continuous (fun t : ℝ => g (max a (min t b))) :=
    hg.comp_continuous hc (fun t => clamp_mem hab t)
  exact h1.add (continuous_id.sub hc)

lemma clampExt_mono {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : StrictMonoOn g (Icc a b)) :
    StrictMono (clampExt g a b) := by
  intro s t hst
  have hle : max a (min s b) ≤ max a (min t b) :=
    max_le_max le_rfl (min_le_min_right _ hst.le)
  have hlip : max a (min t b) - max a (min s b) ≤ t - s := by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  unfold clampExt
  rcases hle.eq_or_lt with h | h
  · rw [h]; linarith
  · have := hg (clamp_mem hab s) (clamp_mem hab t) h
    linarith

lemma clampExt_surj {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    Function.Surjective (clampExt g a b) := by
  intro v
  set M : ℝ := |v| + |g a| + |g b| with hM
  have hM0 : 0 ≤ M := by positivity
  have e1 : clampExt g a b (a - M) = g a - M := by
    have : max a (min (a - M) b) = a := by
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    simp only [clampExt, this]; ring
  have e2 : clampExt g a b (b + M) = g b + M := by
    have : max a (min (b + M) b) = b := by
      rw [min_eq_right (by linarith), max_eq_right hab]
    simp only [clampExt, this]; ring
  have hv : v ∈ Icc (clampExt g a b (a - M)) (clampExt g a b (b + M)) := by
    rw [e1, e2]
    constructor
    · have := le_abs_self v; have := neg_abs_le v; have := le_abs_self (g a)
      have := neg_abs_le (g a); have := abs_nonneg (g b); linarith
    · have := le_abs_self v; have := neg_abs_le v; have := le_abs_self (g b)
      have := neg_abs_le (g b); have := abs_nonneg (g a); linarith
  obtain ⟨c, -, hc⟩ :=
    intermediate_value_Icc (by linarith) (clampExt_cont hab hg).continuousOn hv
  exact ⟨c, hc⟩

lemma ivt_zero {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hφ : Continuous φ) (h : φ a * φ b < 0) :
    ∃ c ∈ Ioo a b, φ c = 0 := by
  have ha : φ a ≠ 0 := by intro h0; rw [h0, zero_mul] at h; exact lt_irrefl _ h
  have hb : φ b ≠ 0 := by intro h0; rw [h0, mul_zero] at h; exact lt_irrefl _ h
  have hc : ∃ c ∈ Icc a b, φ c = 0 := by
    rcases lt_or_gt_of_ne ha with h1 | h1
    · have h2 : 0 < φ b := by
        by_contra h2; have h3 := not_lt.mp h2; nlinarith
      exact intermediate_value_Icc hab hφ.continuousOn ⟨h1.le, h2.le⟩
    · have h2 : φ b < 0 := by
        by_contra h2; have h3 := not_lt.mp h2; nlinarith
      exact intermediate_value_Icc' hab hφ.continuousOn ⟨h2.le, h1.le⟩
  obtain ⟨c, hcI, hc0⟩ := hc
  refine ⟨c, ⟨lt_of_le_of_ne hcI.1 ?_, lt_of_le_of_ne hcI.2 ?_⟩, hc0⟩
  · rintro rfl; exact ha hc0
  · rintro rfl; exact hb hc0

lemma mono_case (f : ℝ × ℝ → ℝ) (g₁ g₂ : ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hf : Continuous f)
    (hg₁ : ContinuousOn g₁ (Icc y₁ y₂)) (hg₂ : ContinuousOn g₂ (Icc x₁ x₂))
    (m₁ : StrictMonoOn g₁ (Icc y₁ y₂)) (m₂ : StrictMonoOn g₂ (Icc x₁ x₂))
    (e₁ : g₁ y₁ = g₂ x₁) (e₂ : g₁ y₂ = g₂ x₂) (hp : f (x₁, y₁) * f (x₂, y₂) < 0) :
    ∃ x ∈ Ioo x₁ x₂, ∃ y ∈ Ioo y₁ y₂, f (x, y) = 0 ∧ g₂ x - g₁ y = 0 := by
  have G1m := clampExt_mono hy m₁
  have G1c := clampExt_cont hy hg₁
  have G2m := clampExt_mono hx m₂
  have G2s := clampExt_surj hx hg₂
  set e := StrictMono.orderIsoOfSurjective (clampExt g₂ x₁ x₂) G2m G2s with he
  set h : ℝ → ℝ := fun y => e.symm (clampExt g₁ y₁ y₂ y) with hh
  have hcont : Continuous h := e.symm.continuous.comp G1c
  have hmono : StrictMono h := e.symm.strictMono.comp G1m
  have key : ∀ y, clampExt g₂ x₁ x₂ (h y) = clampExt g₁ y₁ y₂ y := by
    intro y
    exact e.apply_symm_apply (clampExt g₁ y₁ y₂ y)
  have hy1 : h y₁ = x₁ := by
    apply G2m.injective
    rw [key, clampExt_eq ⟨le_rfl, hy⟩, clampExt_eq ⟨le_rfl, hx⟩, e₁]
  have hy2 : h y₂ = x₂ := by
    apply G2m.injective
    rw [key, clampExt_eq ⟨hy, le_rfl⟩, clampExt_eq ⟨hx, le_rfl⟩, e₂]
  have hφ : Continuous (fun y => f (h y, y)) := hf.comp (hcont.prodMk continuous_id)
  have hp' : (fun y => f (h y, y)) y₁ * (fun y => f (h y, y)) y₂ < 0 := by
    simp only [hy1, hy2]; exact hp
  obtain ⟨c, hc, hc0⟩ := ivt_zero hy hφ hp'
  have hx1 : x₁ < h c := hy1 ▸ hmono hc.1
  have hx2 : h c < x₂ := hy2 ▸ hmono hc.2
  refine ⟨h c, ⟨hx1, hx2⟩, c, hc, hc0, ?_⟩
  have k := key c
  rw [clampExt_eq ⟨hx1.le, hx2.le⟩, clampExt_eq ⟨hc.1.le, hc.2.le⟩] at k
  rw [k, sub_self]

lemma mixed_case (f : ℝ × ℝ → ℝ) (g₁ g₂ : ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (m₁ : StrictMonoOn g₁ (Icc y₁ y₂)) (m₂ : StrictAntiOn g₂ (Icc x₁ x₂))
    (e₁ : g₁ y₁ = g₂ x₁) (e₂ : g₁ y₂ = g₂ x₂) (hp : f (x₁, y₁) * f (x₂, y₂) < 0) : False := by
  rcases hy.eq_or_lt with rfl | hy'
  · rcases hx.eq_or_lt with rfl | hx'
    · nlinarith [mul_self_nonneg (f (x₁, y₁))]
    · have := m₂ ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx'
      rw [← e₁, ← e₂] at this
      exact lt_irrefl _ this
  · have h1 := m₁ ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy'
    have h2 := m₂.antitoneOn ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    rw [e₁, e₂] at h1
    linarith

theorem solution_main : type_of% @OMA.S_arxiv_2309_01893.main := by
  intro f g₁ g₂ x₁ x₂ y₁ y₂ hx hy hf hg₁ hg₂ o₁ o₂ e₁ e₂ hp
  rcases o₁ with m₁ | a₁ <;> rcases o₂ with m₂ | a₂
  · exact mono_case f g₁ g₂ x₁ x₂ y₁ y₂ hx hy hf hg₁ hg₂ m₁ m₂ e₁ e₂ hp
  · exact (mixed_case f g₁ g₂ x₁ x₂ y₁ y₂ hx hy m₁ a₂ e₁ e₂ hp).elim
  · exact (mixed_case f (fun t => -g₁ t) (fun t => -g₂ t) x₁ x₂ y₁ y₂ hx hy
      (fun a ha b hb hab => neg_lt_neg (a₁ ha hb hab))
      (fun a ha b hb hab => neg_lt_neg (m₂ ha hb hab))
      (by simp [e₁]) (by simp [e₂]) hp).elim
  · obtain ⟨x, hxI, y, hyI, h0, hd⟩ :=
      mono_case f (fun t => -g₁ t) (fun t => -g₂ t) x₁ x₂ y₁ y₂ hx hy hf hg₁.neg hg₂.neg
        (fun a ha b hb hab => neg_lt_neg (a₁ ha hb hab))
        (fun a ha b hb hab => neg_lt_neg (a₂ ha hb hab))
        (by simp [e₁]) (by simp [e₂]) hp
    exact ⟨x, hxI, y, hyI, h0, by linarith⟩

end OMA.P_arxiv_2309_01893

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01893.main :=
  OMA.P_arxiv_2309_01893.solution_main
