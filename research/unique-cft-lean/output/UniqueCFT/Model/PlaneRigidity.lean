module

public import UniqueCFT.Model.AngularEndpoint
public import UniqueCFT.Model.Report.Spatial.Hereditary
public import UniqueCFT.Model.Report.Spatial.ArcPairing
public import UniqueCFT.Lattice.Report.Spatial.CubeAction

/-! On the physical equality set, use the same invariant test in
the magnetic orbit and in the local chart. The mesh, covariance
and support bound needed for the marked balance come from the
stationary recording of each chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Selection Rigidity Report Report.Spatial
open Report.Radial (Step CubeChart Chart Weight)
open scoped Classical

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem unique_cft_of_arc_balance (ν : CriticalState)
    (hb : ∀ {p : NormalizationTest} {P : Protocol ν p} {n : ℕ} {w : Weight}
      {a : P.menu.A} {D : Step P n w a} {V : Set LawProfile}
      {C : Chart P n w a D.slot (D.policy V) V} {x : LawProfile} (L : CubeChart D C x),
      L.state.PosteriorUnique → ∀ [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
      [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
      {mesh : ℕ → ℝ} {R : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
      (hcf : IsConformalField L.state.μ L.state.Δ) (hL : Lift.Local L.state.K R)
      (hr : R < 1/2), 0 < R → L.ArcBalance hμ hcf hL hr)
    (hc : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {T : E → E} {x : E} (M : Germ T x), AnalyticAt ℝ T x →
        ∀ B, Relative B M.drift → M.Control) :
    HasUniqueCFTLimit ν := by
  obtain ⟨p,r,hr,hp,hD⟩ := Cube.action.exists_test
  obtain ⟨s,hf,Q,_,he⟩ := plane_endpoint ν p
  apply s.hereditary_cft Q hf _ he
  have hs := hf.stable (ν := ν) equalitySet_subset_clusterSet
  apply Report.Radial.cube_hereditary hD hr hp hs equalitySet_subset_clusterSet
  intro P n w a D V C x _ L hu
  obtain ⟨mesh,hμ,hcf,R,hL,hR,hpos,_,_⟩ := L.exists_center
  let _ : TopologicalSpace P.menu.A := ⊥
  let _ : DiscreteTopology P.menu.A := ⟨rfl⟩
  let _ : MeasurableSpace P.menu.A := ⊤
  let _ : MeasurableSingletonClass P.menu.A := ⟨fun _ => trivial⟩
  obtain ⟨B,_,hB⟩ := L.relative_of_balance hμ hcf hL hR hu (hb L hu hμ hcf hL hR hpos)
  exact hc L.germ L.analytic B hB

end UniqueCFT
end
