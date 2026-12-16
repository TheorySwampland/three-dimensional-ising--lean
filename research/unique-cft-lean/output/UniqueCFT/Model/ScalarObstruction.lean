module

public import UniqueCFT.Model.AnalyticLimit

/-!
# A spectral obstruction to failure of the full limit

An obstruction would occur on a genuine magnetic tangent at
the equality table. The dimension of its reduced drift is at
least four and at most the multiplicity of the even cubic scalar
level at energy three. The failed speed estimate must already
occur for the squared norm of an analytic vector-valued germ.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Selection Rigidity Report Report.Spatial Metric
open _root_.UniqueCFT.Radial (scalarLevel)
open scoped Classical

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

def DriftObstruction (d : ℕ) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
    ∀ C > (0:ℝ), ∀ r > (0:ℝ),
      ¬Chain.MildSpeed (closedBall 0 r) (fun x => ‖g x‖^2) C

private theorem control_of_no_obstruction
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : E → E} {q : E} (M : Germ T q) (ht : AnalyticAt ℝ T q)
    {B : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ} (hb : Relative B M.drift)
    (h : ¬DriftObstruction (Module.finrank ℝ M.Base)) : M.Control := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  let Y := EuclideanSpace ℝ (Fin (Module.finrank ℝ M.Base))
  let e : Y ≃L[ℝ] M.Base := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let g : Y → Y := fun x => e.symm (M.drift (e x))
  have hg : AnalyticAt ℝ g 0 :=
    (e.symm.toContinuousLinearMap.analyticAt _).comp
      ((show AnalyticAt ℝ M.drift (e 0) by rw [map_zero]; exact M.analytic_drift ht).comp
        (e.toContinuousLinearMap.analyticAt _))
  have hz : g 0 = 0 := by simp [g,M.drift_zero]
  refine M.mild_control hb ?_ ht
  intro A h₀ _ _ _
  refine ⟨0,h₀,?_⟩
  simp only [zero_add]
  refine ⟨e,?_⟩
  by_contra hn
  exact h ⟨g,hg,hz,fun C hC r hr hs => hn ⟨C,hC,r,hr,hs⟩⟩

theorem scalar_obstruction {ν : CriticalState} (h : ¬HasUniqueCFTLimit ν) :
    ∃ (p : NormalizationTest) (mesh : ℕ → ℝ) (μ : FieldLaw) (Δ : ℝ)
      (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
      (d : ℕ), 4 ≤ d ∧ d ≤ Module.finrank ℝ (scalarLevel hμ hcf) ∧ DriftObstruction d := by
  by_contra hn
  apply h
  obtain ⟨p,r,hr,hp,hD⟩ := Cube.action.exists_test
  obtain ⟨s,hf,Q,_,he⟩ := plane_endpoint ν p
  apply s.hereditary_cft Q hf _ he
  have hs := hf.stable (ν := ν) equalitySet_subset_clusterSet
  apply Report.Radial.cube_hereditary hD hr hp hs equalitySet_subset_clusterSet
  intro P n w a D V C x _ L hu
  obtain ⟨mesh,hμ,hcf,R,hL,hR,_,hi,_,B,_,hB⟩ := L.actual_relative hu
  have : FiniteDimensional ℝ L.germ.Base := L.germ.split.finite
  rcases le_or_gt (Module.finrank ℝ L.germ.Base) 3 with hd|hd
  · exact L.germ.contraction_control hB (.rank_three hd) L.analytic
  apply control_of_no_obstruction L.germ L.analytic hB
  intro ho
  have hm := LinearMap.finrank_le_finrank_of_injective
    (f := (L.center hμ hcf hL hR).toLinearMap) hi
  exact hn ⟨p,mesh,_,_,hμ,hcf,_,hd,hm,ho⟩

theorem scalar_multiplicity_of_failure {ν : CriticalState} (h : ¬HasUniqueCFTLimit ν) :
    ∃ (p : NormalizationTest) (mesh : ℕ → ℝ) (μ : FieldLaw) (Δ : ℝ)
      (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ),
      4 ≤ Module.finrank ℝ (scalarLevel hμ hcf) := by
  obtain ⟨p,m,μ,Δ,hμ,hcf,_,hd,hm,_⟩ := scalar_obstruction h
  exact ⟨p,m,μ,Δ,hμ,hcf,hd.trans hm⟩

end UniqueCFT
end
