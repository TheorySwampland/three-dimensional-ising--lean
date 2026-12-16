module

public import UniqueCFT.Model.Report.Spatial.CubeChart
public import UniqueCFT.Model.Report.Spatial.Trajectory
public import UniqueCFT.Model.Report.Spatial.Posterior
public import UniqueCFT.Model.Report.PolymerActual
public import UniqueCFT.Model.Report.JetSpectrum

/-! Choosing the real analytic chart and physical kernel together
for all stable tangents in one neighborhood. The realization is
entirely in the invariant cubic sector, including finite trajectories. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open QFTModel.Ising3D Filter Spatial Selection
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

variable {ν : CriticalState} {p : NormalizationTest}
    {U : Set LawProfile} {x : LawProfile} {r : ℝ}

theorem cube_neighborhood (hD : ∀ j, (Cube.action.motion j).rigid.pull p.test = p.test)
    (hs : StableOn (magneticOrbit ν p) U) (hc : U ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ U) (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ (P : Protocol ν p) (i : P.menu.I) (V : Set LawProfile) (w : Weight),
      IsOpen V ∧ x ∈ V ∧ w.value^8*(3/4)<1 ∧ ∀ᶠ n : ℕ in atTop, Odd n → ∀ a : P.menu.A,
        ∃ (D : Step P n w a) (C : Chart P n w a D.slot (D.policy V) V),
          D.slot = i ∧ (∀ Q : MenuAction Cube.action P.menu, ∀ j, C.point j ∈ sector Q w a) ∧
            ∀ y ∈ U ∩ V, ∃ L : CubeChart D C y, L.state.PosteriorUnique := by
  obtain ⟨P,_,⟨G⟩,i,V,ho,hv,h⟩ := Cube.action.calibrated_trajectory hD hs hc hx hr hp
  obtain ⟨t,ht,N,hN⟩ := Polymer.jet_charts P
  obtain ⟨w,hw,hw'⟩ := Weight.small ht
  refine ⟨P,i,V,w,ho,hv,hw',?_⟩
  filter_upwards [h w hw',eventually_ge_atTop N,Projection.eventual_buffer P,
    Step.evenDerivative_layers w hw',Physical.eventual_posterior P w] with n hn hge hb hl hu he a
  obtain ⟨D,C,hi,hp',hcal,hC⟩ := hn he a
  refine ⟨D,C,hi,hp',fun y hy => ?_⟩
  obtain ⟨R,hR⟩ := hC y hy
  obtain ⟨M⟩ := hN n hge he w hw hw' a D (C.asBlock R.active) R.code R.mem
  obtain ⟨L,_⟩ := CubeChart.exists_of_chart R hR G M (hb _) (hl D (C.asBlock R.active) R.mem)
  exact ⟨L,hu he L.state hcal⟩

theorem cube_chart (hD : ∀ j, (Cube.action.motion j).rigid.pull p.test = p.test)
    (hs : StableOn (magneticOrbit ν p) U) (hc : U ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ U) (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ (P : Protocol ν p) (n : ℕ) (w : Weight) (a : P.menu.A) (D : Step P n w a)
      (V : Set LawProfile) (C : Chart P n w a D.slot (D.policy V) V),
      IsOpen V ∧ x ∈ V ∧ (∀ Q : MenuAction Cube.action P.menu, ∀ j, C.point j ∈ sector Q w a) ∧
        ∀ y ∈ U ∩ V, ∃ L : CubeChart D C y, L.state.PosteriorUnique := by
  obtain ⟨P,i,V,w,ho,hv,_,h⟩ := cube_neighborhood hD hs hc hx hr hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨a⟩ := ((P.menu.rule i).sensor.read 0).nonempty
  obtain ⟨D,C,_,hp',hC⟩ := hN (2*N+1) (by omega) ⟨N,rfl⟩ a
  exact ⟨P,_,w,a,D,V,C,ho,hv,hp',hC⟩

end UniqueCFT.Report.Radial
end
