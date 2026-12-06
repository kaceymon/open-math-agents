import OMAStatements.S_arxiv_2302_10249
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.P_arxiv_2302_10249

open MeasureTheory
open scoped ENNReal
open OMA.S_arxiv_2302_10249

lemma moment_of_ac {α : Type} [MeasurableSpace α] {μ ν : Measure α} (q : ℝ) (h : μ ≪ ν) :
    renyiMoment q μ ν = ∫⁻ x, μ.rnDeriv ν x ^ q ∂ν := by
  unfold renyiMoment
  rw [if_pos h]

lemma moment_of_not_ac {α : Type} [MeasurableSpace α] {μ ν : Measure α} (q : ℝ)
    (h : ¬ μ ≪ ν) : renyiMoment q μ ν = ⊤ := by
  unfold renyiMoment
  rw [if_neg h]

lemma moment_ne_zero {α : Type} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsFiniteMeasure ν] {q : ℝ} (hq : 0 < q) :
    renyiMoment q μ ν ≠ 0 := by
  by_cases h : μ ≪ ν
  · rw [moment_of_ac q h]
    intro h0
    have hm : Measurable (fun x => μ.rnDeriv ν x ^ q) :=
      (Measure.measurable_rnDeriv μ ν).pow_const q
    rw [lintegral_eq_zero_iff hm] at h0
    have h1 : μ.rnDeriv ν =ᵐ[ν] 0 := by
      filter_upwards [h0] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      rcases (ENNReal.rpow_eq_zero_iff.mp hx) with ⟨h2, _⟩ | ⟨_, h3⟩
      · exact h2
      · linarith
    have h2 : μ = 0 := by
      rw [← Measure.withDensity_rnDeriv_eq μ ν h, withDensity_congr_ae h1, withDensity_zero]
    have h3 := measure_univ (μ := μ)
    rw [h2] at h3
    simp at h3
  · rw [moment_of_not_ac q h]
    exact ENNReal.top_ne_zero

lemma renyi_top {α : Type} [MeasurableSpace α] {μ ν : Measure α} {q : ℝ} (hq : 1 < q)
    (h : renyiMoment q μ ν = ⊤) : renyi q μ ν = ⊤ := by
  unfold renyi
  rw [h, ENNReal.log_top]
  exact EReal.coe_mul_top_of_pos (inv_pos.mpr (by linarith))

lemma renyi_real {α : Type} [MeasurableSpace α] {μ ν : Measure α} {q : ℝ}
    (h0 : renyiMoment q μ ν ≠ 0) (ht : renyiMoment q μ ν ≠ ⊤) :
    renyi q μ ν = (((q - 1)⁻¹ * Real.log (renyiMoment q μ ν).toReal : ℝ) : EReal) := by
  unfold renyi
  rw [ENNReal.log_pos_real h0 ht, EReal.coe_mul]

lemma key {α : Type} [MeasurableSpace α] (μ ν π : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure π]
    (hμν : μ ≪ ν) (hνπ : ν ≪ π) (q l : ℝ) (hq : 1 < q) (hl0 : 0 < l) (hl1 : l < 1) :
    ∫⁻ x, μ.rnDeriv π x ^ q ∂π ≤
      (∫⁻ x, μ.rnDeriv ν x ^ (q / l) ∂ν) ^ l *
        (∫⁻ x, ν.rnDeriv π x ^ ((q - l) / (1 - l)) ∂π) ^ (1 - l) := by
  have ha : Measurable (μ.rnDeriv ν) := Measure.measurable_rnDeriv _ _
  have hb : Measurable (ν.rnDeriv π) := Measure.measurable_rnDeriv _ _
  have hl' : (1 : ℝ) - l ≠ 0 := (by linarith : (0 : ℝ) < 1 - l).ne'
  have e1 : ∫⁻ x, μ.rnDeriv π x ^ q ∂π =
      ∫⁻ x, ν.rnDeriv π x * (μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1)) ∂π := by
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := π) hμν] with x hx
    rw [← hx, Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ q)]
    have : ν.rnDeriv π x ^ q = ν.rnDeriv π x ^ (q - 1) * ν.rnDeriv π x := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
    rw [this]
    ring
  have e2 : ∫⁻ x, ν.rnDeriv π x * (μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1)) ∂π =
      ∫⁻ x, μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1) ∂ν :=
    lintegral_rnDeriv_mul hνπ ((ha.pow_const q).mul (hb.pow_const (q - 1))).aemeasurable
  have hc : (1 / l).HolderConjugate (1 / (1 - l)) :=
    Real.holderConjugate_one_div hl0 (by linarith) (by ring)
  have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hc (ha.pow_const q).aemeasurable
    (hb.pow_const (q - 1)).aemeasurable
  have e3 : ∀ x, (μ.rnDeriv ν x ^ q) ^ (1 / l) = μ.rnDeriv ν x ^ (q / l) := by
    intro x
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  have e4 : ∀ x, (ν.rnDeriv π x ^ (q - 1)) ^ (1 / (1 - l)) =
      ν.rnDeriv π x ^ ((q - 1) / (1 - l)) := by
    intro x
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  have e5 : ∫⁻ x, ν.rnDeriv π x ^ ((q - 1) / (1 - l)) ∂ν =
      ∫⁻ x, ν.rnDeriv π x ^ ((q - l) / (1 - l)) ∂π := by
    rw [← lintegral_rnDeriv_mul hνπ (hb.pow_const _).aemeasurable]
    apply lintegral_congr
    intro x
    have hs : (q - l) / (1 - l) = 1 + (q - 1) / (1 - l) := by
      field_simp
      ring
    rw [hs, ENNReal.rpow_add_of_nonneg _ _ zero_le_one
      (div_nonneg (by linarith) (by linarith)), ENNReal.rpow_one]
  simp only [Pi.mul_apply, e3, e4, one_div_one_div] at h3
  rw [e1, e2, ← e5]
  exact h3

theorem solution_main : type_of% @OMA.S_arxiv_2302_10249.main := by
  intro α _ μ ν π _ _ _ q l hq hl0 hl1
  have hp1 : 1 < q / l := by rw [lt_div_iff₀ hl0]; linarith
  have hp2 : 1 < (q - l) / (1 - l) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hc : 0 < (q - l) / (q - 1) := div_pos (by linarith) (by linarith)
  have hA0 : renyiMoment (q / l) μ ν ≠ 0 := moment_ne_zero μ ν (by linarith)
  have hB0 : renyiMoment ((q - l) / (1 - l)) ν π ≠ 0 := moment_ne_zero ν π (by linarith)
  have hR2 : renyi ((q - l) / (1 - l)) ν π ≠ ⊥ := by
    by_cases hBt : renyiMoment ((q - l) / (1 - l)) ν π = ⊤
    · rw [renyi_top hp2 hBt]
      exact bot_lt_top.ne'
    · rw [renyi_real hB0 hBt]
      exact EReal.coe_ne_bot _
  by_cases hAt : renyiMoment (q / l) μ ν = ⊤
  · rw [renyi_top hp1 hAt, EReal.coe_mul_top_of_pos hc, EReal.top_add_of_ne_bot hR2]
    exact le_top
  by_cases hBt : renyiMoment ((q - l) / (1 - l)) ν π = ⊤
  · rw [renyi_top hp2 hBt, renyi_real hA0 hAt, ← EReal.coe_mul,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  have hμν : μ ≪ ν := by
    by_contra h
    exact hAt (moment_of_not_ac _ h)
  have hνπ : ν ≪ π := by
    by_contra h
    exact hBt (moment_of_not_ac _ h)
  have hμπ : μ ≪ π := hμν.trans hνπ
  have hM0 : renyiMoment q μ π ≠ 0 := moment_ne_zero μ π (by linarith)
  have hle : renyiMoment q μ π ≤
      renyiMoment (q / l) μ ν ^ l * renyiMoment ((q - l) / (1 - l)) ν π ^ (1 - l) := by
    rw [moment_of_ac q hμπ, moment_of_ac _ hμν, moment_of_ac _ hνπ]
    exact key μ ν π hμν hνπ q l hq hl0 hl1
  have hRt : renyiMoment (q / l) μ ν ^ l * renyiMoment ((q - l) / (1 - l)) ν π ^ (1 - l) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hl0.le hAt)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hBt)
  have hMt : renyiMoment q μ π ≠ ⊤ := ne_top_of_le_ne_top hRt hle
  have hle' : (renyiMoment q μ π).toReal ≤
      (renyiMoment (q / l) μ ν).toReal ^ l *
        (renyiMoment ((q - l) / (1 - l)) ν π).toReal ^ (1 - l) := by
    have h := ENNReal.toReal_mono hRt hle
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h
  have hm : 0 < (renyiMoment q μ π).toReal := ENNReal.toReal_pos hM0 hMt
  have ha : 0 < (renyiMoment (q / l) μ ν).toReal := ENNReal.toReal_pos hA0 hAt
  have hb : 0 < (renyiMoment ((q - l) / (1 - l)) ν π).toReal := ENNReal.toReal_pos hB0 hBt
  have hlog : Real.log (renyiMoment q μ π).toReal ≤
      l * Real.log (renyiMoment (q / l) μ ν).toReal +
        (1 - l) * Real.log (renyiMoment ((q - l) / (1 - l)) ν π).toReal := by
    calc Real.log (renyiMoment q μ π).toReal
        ≤ Real.log ((renyiMoment (q / l) μ ν).toReal ^ l *
            (renyiMoment ((q - l) / (1 - l)) ν π).toReal ^ (1 - l)) :=
          Real.log_le_log hm hle'
      _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow ha, Real.log_rpow hb]
  rw [renyi_real hM0 hMt, renyi_real hA0 hAt, renyi_real hB0 hBt, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hq1 : (q - 1) ≠ 0 := (by linarith : (0 : ℝ) < q - 1).ne'
  have hql : (q - l) ≠ 0 := (by linarith : (0 : ℝ) < q - l).ne'
  have hl' : (1 : ℝ) - l ≠ 0 := (by linarith : (0 : ℝ) < 1 - l).ne'
  have c1 : (q - l) / (q - 1) * (q / l - 1)⁻¹ = l * (q - 1)⁻¹ := by
    field_simp
  have c2 : ((q - l) / (1 - l) - 1)⁻¹ = (1 - l) * (q - 1)⁻¹ := by
    have : (q - l) / (1 - l) - 1 = (q - 1) / (1 - l) := by
      field_simp
      ring
    rw [this, inv_div, div_eq_mul_inv]
  calc (q - 1)⁻¹ * Real.log (renyiMoment q μ π).toReal
      ≤ (q - 1)⁻¹ * (l * Real.log (renyiMoment (q / l) μ ν).toReal +
        (1 - l) * Real.log (renyiMoment ((q - l) / (1 - l)) ν π).toReal) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (by linarith))
    _ = _ := by
        rw [← mul_assoc, c1, c2]
        ring

end OMA.P_arxiv_2302_10249

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10249.main :=
  OMA.P_arxiv_2302_10249.solution_main
