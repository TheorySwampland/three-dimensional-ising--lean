module

public import UniqueCFT.Model.Report.Forget
public import UniqueCFT.Model.Report.BudgetQ
public import UniqueCFT.Selection.ChartEnergy

/-! A local energy for the actual compact map gives endpoint rigidity
of the magnetic limits. The field neighborhood, the change of origin
in the table and the readout constants are obtained independently of
the energy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Chart

open Filter Set QFTModel.Ising3D Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n : ℕ}
    {w : Weight} {a : P.menu.A} {i : P.menu.I} {g : Gain P}
    {x : LawProfile} {G V : Set LawProfile} {r : ℝ} (C : Chart P n w a i g V)

theorem rooted_distance (S : Finset Site) (j k : ℕ) :
    dist ((C.orbit.state j).rooted S a) ((C.orbit.state k).rooted S a) ≤
      w.cost * dist (C.point j) (C.point k) :=
  (dist_pi_le_iff (mul_nonneg w.cost_pos.le dist_nonneg)).mpr fun _ =>
    Allowed.q_dist _ w a _ _

theorem neighborhood (hv : V ∈ 𝓝 x)
    {q : Space P.menu.A} (hf : C.fiber x = {q})
    (he : EnergyAt C.block.domain C.block.step q) :
    ∃ W ∈ 𝓝 x, C.orbit.RootBudget C.ratio W a := by
  obtain ⟨W,hW,d,E,hE,hb⟩ := he.confined (P.states_compact w a) C.point_mem
    C.shift hv hf C.iterate
  exact ⟨W,hW,fun S => ⟨_,E,hE,hb.post w.cost_pos.le (fun _ _ => C.rooted_distance S _ _)⟩⟩

theorem endpoint (hv : V ∈ 𝓝 x) (hr : r < 1/2)
    (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    {q : Space P.menu.A} (hf : C.fiber x = {q})
    (he : EnergyAt C.block.domain C.block.step q) :
    ∃ W ∈ 𝓝 x, EndpointRigid (magneticOrbit ν p) G W := by
  obtain ⟨W,hW,hb⟩ := C.neighborhood hv hf he
  exact ⟨W,hW,hb.endpoint hr hp hs hc⟩

/-- The exponent and the norm on the chart can depend on the
selected tangent. -/
theorem local_rigidity (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (h : ∀ x ∈ G, ∃ (P : Protocol ν p) (n : ℕ) (w : Weight) (a : P.menu.A)
      (i : P.menu.I) (g : Gain P) (V : Set LawProfile) (C : Chart P n w a i g V),
        V ∈ 𝓝 x ∧ C.Restarts x ∧
          ∀ q ∈ C.block.domain, C.fiber x = {q} → C.block.step q = q →
            EnergyAt C.block.domain C.block.step q) :
    LocalRigidity (magneticOrbit ν p) G := by
  intro x hx
  obtain ⟨P,n,w,a,i,g,V,C,hv,hm,he⟩ := h x hx
  obtain ⟨q,hq,hf,hq'⟩ := C.fixed_state hs hx hv (hc hx) hm
  exact C.endpoint hv hr hp hs hc hf (he q hq hf hq')

end UniqueCFT.Report.Radial.Chart
end
