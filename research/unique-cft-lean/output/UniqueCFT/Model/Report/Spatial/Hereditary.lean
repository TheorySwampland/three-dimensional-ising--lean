module

public import UniqueCFT.Model.Report.Spatial.Energy
public import UniqueCFT.Model.Report.Spatial.Neighborhood
public import UniqueCFT.Selection.Hereditary

/-! Endpoint rigidity for the magnetic orbit from control of the
reduced cubic germ at a stable tangent. All chart, symmetry and
posterior data are produced by the actual trajectory. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter Set Metric Spatial QFTModel.Ising3D Selection Rigidity
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

private theorem point_endpoint {X : Type*} [MetricSpace X] {Y : ℝ → X} {S : Set X}
    {x : X} (h : ¬∃ᶠ y in 𝓝 x, y ∈ S ∧ y ≠ x) :
    ∃ U ∈ 𝓝 x, EndpointRigid Y S U := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (not_frequently.mp h)
  refine ⟨closedBall x r,closedBall_mem_nhds _ hr,?_⟩
  intro a b y z hy hz _ ht h₁ h₂
  have hm : y ∈ closedBall x r := isClosed_closedBall.mem_of_tendsto h₁
    (ht.mono fun _ h => h.2 _ (left_mem_Icc.mpr h.1))
  have hn : z ∈ closedBall x r := isClosed_closedBall.mem_of_tendsto h₂
    (ht.mono fun _ h => h.2 _ (right_mem_Icc.mpr h.1))
  exact (not_ne_iff.mp fun he => hs hm ⟨hy,he⟩).trans
    (not_ne_iff.mp fun he => hs hn ⟨hz,he⟩).symm


variable {ν : CriticalState} {p : NormalizationTest} {U : Set LawProfile} {r : ℝ}

theorem cube_hereditary (hD : ∀ j, (Cube.action.motion j).rigid.pull p.test = p.test)
    (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) U) (hc : U ⊆ clusterSet (magneticOrbit ν p))
    (h : ∀ {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
      {V : Set LawProfile} {C : Chart P n w a D.slot (D.policy V) V}
      {x : LawProfile}, x ∈ U → ∀ L : CubeChart D C x, L.state.PosteriorUnique →
        L.germ.Control) :
    HereditaryRigidity (magneticOrbit ν p) U := by
  intro A hA hne
  by_cases ht : ∀ z ∈ A, ∃ᶠ y in 𝓝 z, y ∈ A ∧ y ≠ z
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨P,n,w,a,D,V,C,ho,hv,hp',hL⟩ := cube_chart hD hs hc (hA hx) hr hp
    obtain ⟨L,hu⟩ := hL x ⟨hA hx,hv⟩
    have hC : ∀ y ∈ U ∩ V, Nonempty (Physical D C y) := by
      intro y hy
      obtain ⟨T,_⟩ := hL y hy
      exact ⟨T.state⟩
    exact L.subset_endpoint hr hp hs hc hA ht hx ho hv hC (hp' _) (h (hA hx) L hu)
  obtain ⟨x,hn⟩ := not_forall.mp ht
  obtain ⟨hx,hn⟩ := not_forall.mp hn
  exact ⟨x,hx,point_endpoint hn⟩

theorem cube_hereditary_rank_three (hD : ∀ j, (Cube.action.motion j).rigid.pull p.test = p.test)
    (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) U) (hc : U ⊆ clusterSet (magneticOrbit ν p))
    (h : ∀ {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
      {V : Set LawProfile} {C : Chart P n w a D.slot (D.policy V) V}
      {x : LawProfile}, x ∈ U → ∀ L : CubeChart D C x, L.state.PosteriorUnique →
        (∃ B, Relative B L.germ.drift) ∧ Module.finrank ℝ L.germ.Base ≤ 3) :
    HereditaryRigidity (magneticOrbit ν p) U := by
  apply cube_hereditary hD hr hp hs hc
  intro P n w a D V C x hx L hu
  obtain ⟨⟨B,hB⟩,hd⟩ := h hx L hu
  have : FiniteDimensional ℝ L.germ.Base := L.germ.split.finite
  exact L.germ.contraction_control hB (.rank_three hd) L.analytic

end UniqueCFT.Report.Radial
end
