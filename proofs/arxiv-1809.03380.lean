import OMAStatements.S_arxiv_1809_03380
import Mathlib

namespace OMA.P_arxiv_1809_03380

open MeasureTheory Matrix

theorem integral_mulVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) (f : Ω → Fin b → ℝ) (hf : Integrable f P) :
    (∫ ω, M *ᵥ f ω ∂P) = M *ᵥ ∫ ω, f ω ∂P := by
  have := ContinuousLinearMap.integral_comp_comm
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)) hf
  simpa using this

theorem integrable_mulVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) (f : Ω → Fin b → ℝ) (hf : Integrable f P) :
    Integrable (fun ω => M *ᵥ f ω) P := by
  have := ContinuousLinearMap.integrable_comp
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)) hf
  simpa using this

theorem solution_main : type_of% @OMA.S_arxiv_1809_03380.main := by
  intro Ω _ P _ n m r s A B D K x₀ W μ₀ V hx hw hμ hW Y U X
  have hY : Integrable Y P :=
    (integrable_mulVec P A _ (hx.sub (integrable_const μ₀))).add (integrable_mulVec P D W hw)
  have hxs : Integrable (fun ω => x₀ ω - μ₀) P := hx.sub (integrable_const μ₀)
  have hYint : (∫ ω, Y ω ∂P) = 0 := by
    show (∫ ω, (A *ᵥ (x₀ ω - μ₀) + D *ᵥ W ω) ∂P) = 0
    rw [integral_add (integrable_mulVec P A _ hxs)
      (integrable_mulVec P D W hw), integral_mulVec P A _ hxs,
      integral_mulVec P D W hw, integral_sub hx (integrable_const μ₀), hμ, hW]
    simp
  have hXeq : ∀ ω, X ω = (A *ᵥ μ₀ + B *ᵥ V) + (1 + B * K) *ᵥ Y ω := by
    intro ω
    show A *ᵥ x₀ ω + B *ᵥ (V + K *ᵥ (A *ᵥ (x₀ ω - μ₀) + D *ᵥ W ω)) + D *ᵥ W ω =
      (A *ᵥ μ₀ + B *ᵥ V) + (1 + B * K) *ᵥ (A *ᵥ (x₀ ω - μ₀) + D *ᵥ W ω)
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub]
    abel
  have hXint : (∫ ω, X ω ∂P) = A *ᵥ μ₀ + B *ᵥ V := by
    rw [show X = fun ω => (A *ᵥ μ₀ + B *ᵥ V) + (1 + B * K) *ᵥ Y ω from funext hXeq,
      integral_add (integrable_const _) (integrable_mulVec P _ Y hY),
      integral_mulVec P _ Y hY, hYint]
    simp
  refine ⟨hXint, fun ω => ?_⟩
  rw [hXint, hXeq ω]
  abel

end OMA.P_arxiv_1809_03380

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03380.main :=
  OMA.P_arxiv_1809_03380.solution_main
