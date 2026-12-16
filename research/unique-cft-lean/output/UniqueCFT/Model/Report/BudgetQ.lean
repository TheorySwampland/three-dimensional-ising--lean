module

public import UniqueCFT.Model.Report.BudgetEndpoint
public import UniqueCFT.Lattice.Report.Speed.Root

/-! Conditional coordinates are recovered from the log ratios of
letters evaluated on finitely altered constant tables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Selection
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {r : ℝ} {G V : Set LawProfile}

namespace Orbit

def RootBudget (O : Orbit P s n) (hn : 1 < n) (V : Set LawProfile) (a : P.menu.A) : Prop :=
  ∀ S : Finset Site, ∃ (d : PowerControl) (E : ℕ → ℕ → ℝ),
    BoundedEnergy (O.grid hn) (magneticOrbit ν p) V E ∧
    HasPowerBudget (O.grid hn) (magneticOrbit ν p) V d E
      (fun i k => (O.state (i+k)).rooted S a)

variable {O : Orbit P s n} {hn : 1 < n} {a : P.menu.A}

theorem RootBudget.entries (h : O.RootBudget hn V a) : O.EntryBudget hn V (fun _ => a) := by
  intro S
  obtain ⟨d,E,hE,hb⟩ := h S
  exact ⟨_,E,hE,hb.post (by norm_num : (0:ℝ) ≤ 2)
    (fun _ _ => Allowed.entry_lipschitz _ _ S a)⟩

theorem RootBudget.endpoint (h : O.RootBudget hn V a)
    (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hg : G ⊆ clusterSet (magneticOrbit ν p)) :
    EndpointRigid (magneticOrbit ν p) G V :=
  h.entries.endpoint hr hp hs hg

end Orbit
end UniqueCFT.Report
end
