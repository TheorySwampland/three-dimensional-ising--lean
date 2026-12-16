module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogLift
public import UniqueCFT.Analysis.Rigidity.Velocity.LogCoordinate
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith

/-! Retain the size of the energy derivative when selecting
logarithmic velocities. This makes the leading coefficient of the
energy independent of the number of observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Filter
open scoped Topology RealInnerProductSpace Classical

variable {X E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] {F : E → ℝ}

theorem observe_energy (A : ι → X →L[ℝ] E)
    (ht : CompleteTangent X (ι ⊕ (ι × Fin (Module.finrank ℝ E))))
    (hF : AnalyticAt ℝ F 0) (hn : ∀ y, 0 ≤ F y) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ x in 𝓝 (0:X), ∃ V : X,
      (∀ i, (-Real.log (F (A i x)) - C) * F (A i x) ≤ fderiv ℝ F (A i x) (A i V)) ∧
      ∀ i, ‖A i V - (-Real.log ‖A i x‖) • A i x‖ ≤ C * ‖A i x‖ := by
  let b := stdOrthonormalBasis ℝ E
  let L (i : ι) (j : Fin (Module.finrank ℝ E)) := (innerSL ℝ (b j)).comp (A i)
  let f : ι ⊕ (ι × Fin (Module.finrank ℝ E)) → X → ℝ :=
    Sum.elim (fun i => F ∘ A i) (fun ij => ⇑(L ij.1 ij.2))
  have ha : ∀ i, AnalyticAt ℝ (f i) 0 := by
    rintro (i|⟨i,j⟩)
    · exact hF.comp_of_eq ((A i).analyticAt _) (map_zero _)
    exact (L i j).analyticAt _
  obtain ⟨C,hC,hv⟩ := ht f ha
  have hh : ∀ᶠ x in 𝓝 (0:X), ∀ i, AnalyticAt ℝ F (A i x) :=
    eventually_all.mpr fun i =>
      ((A i).continuous.tendsto' 0 0 (map_zero _)).eventually hF.eventually_analyticAt
  let K : ℝ := Fintype.card (Fin (Module.finrank ℝ E)) * (C+1)
  refine ⟨max C K,hC.trans (le_max_left _ _),?_⟩
  filter_upwards [hv,hh] with x hx he
  obtain ⟨v,h⟩ := hx
  refine ⟨-v,fun i => ?_,fun i => ?_⟩
  · have hy : |fderiv ℝ (F ∘ A i) x v - F (A i x) * Real.log (F (A i x))| ≤
        C * |F (A i x)| := h (.inl i)
    rw [((he i).differentiableAt.hasFDerivAt.comp x (A i).hasFDerivAt).fderiv] at hy
    rw [map_neg,map_neg]
    rw [ContinuousLinearMap.comp_apply, abs_of_nonneg (hn _)] at hy
    linarith only [(abs_le.mp hy).2,mul_le_mul_of_nonneg_right (le_max_left C K) (hn (A i x))]
  rw [map_neg,neg_smul,neg_sub_neg, norm_sub_rev]
  refine (coordinate b (A i x) (A i v) (zero_le_one.trans hC) (fun j => ?_)).trans
    (mul_le_mul_of_nonneg_right (le_max_right C K) (norm_nonneg _))
  have hy : |fderiv ℝ (L i j) x v - L i j x * Real.log (L i j x)| ≤
      C * |L i j x| := h (.inr (i,j))
  rw [(L i j).hasFDerivAt.fderiv] at hy
  exact hy

end UniqueCFT.Rigidity.Velocity.LogBound
end
