module

public import UniqueCFT.Model.Report.Spatial.Trajectory
public import UniqueCFT.Model.Report.Spatial.Posterior

/-! The selected calibrated chart has a cube-symmetric trajectory
and a unique stationary posterior on every finite infinitesimal
extension of each realized fixed state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open QFTModel.Ising3D Filter Selection _root_.UniqueCFT.Report.Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {J : Type} [Group J] [Fintype J]
    {G : Set LawProfile} {x : LawProfile} {r : ℝ}

theorem Action.stationary_trajectory (D₀ : Action J)
    (hD : ∀ j, (D₀.motion j).rigid.pull p.test = p.test)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ G) (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ P : Protocol ν p, Nonempty (Restart.Marker P) ∧ Nonempty (MenuAction D₀ P.menu) ∧
      ∃ (i : P.menu.I) (V : Set LawProfile), IsOpen V ∧ x ∈ V ∧
      ∀ w : Weight, w.value^8*(3/4)<1 → ∀ᶠ n : ℕ in atTop, Odd n → ∀ (a : P.menu.A),
        ∃ (D : Step P n w a) (C : Chart P n w a D.slot (D.policy V) V),
          D.slot = i ∧ (∀ Q : MenuAction Cube.action P.menu, ∀ j, C.point j ∈ sector Q w a) ∧
            ∀ y ∈ G ∩ V, ∃ R : Physical D C y, R.Spectral ∧ R.PosteriorUnique := by
  obtain ⟨P,hM,hA,i,V,ho,hx',h⟩ := D₀.calibrated_trajectory hD hs hc hx hr hp
  refine ⟨P,hM,hA,i,V,ho,hx',fun w hw => ?_⟩
  filter_upwards [h w hw,Physical.eventual_posterior P w] with n hn hU ho' a
  obtain ⟨D,C,hi,hp',hG,hC⟩ := hn ho' a
  refine ⟨D,C,hi,hp',fun y hy => ?_⟩
  obtain ⟨R,hR⟩ := hC y hy
  exact ⟨R,hR,hU ho' R hG⟩

end UniqueCFT.Report.Spatial
end
