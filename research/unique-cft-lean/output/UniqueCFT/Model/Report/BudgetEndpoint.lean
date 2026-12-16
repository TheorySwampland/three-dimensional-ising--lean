module

public import UniqueCFT.Model.Report.BudgetEntry
public import UniqueCFT.Model.Report.Separate
public import UniqueCFT.Selection.ChartTrimEndpoint

/-! The energy estimate may be tested on finite perturbations of a
single exterior configuration. Both the table and its energy are
chosen after fixing the precision of the separating observable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Orbit

open Filter QFTModel.Ising3D Selection
open Instrument (entry)
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {r : ℝ} {G V : Set LawProfile}

def EntryBudget (O : Orbit P s n) (hn : 1 < n) (V : Set LawProfile)
    (a : Site → P.menu.A) : Prop :=
  ∀ S : Finset Site, ∃ (d : PowerControl) (E : ℕ → ℕ → ℝ),
    BoundedEnergy (O.grid hn) (magneticOrbit ν p) V E ∧
    HasPowerBudget (O.grid hn) (magneticOrbit ν p) V d E
      (fun i k => entry (O.state (i+k)).conditional S a)

variable {O : Orbit P s n} {hn : 1 < n} {a : Site → P.menu.A}

theorem EntryBudget.endpoint (h : O.EntryBudget hn V a)
    (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hg : G ⊆ clusterSet (magneticOrbit ν p)) :
    EndpointRigid (magneticOrbit ν p) G V := by
  apply endpoint_rigid_of_bounded_readouts (A := ℕ) (Z := ℝ) hs
  intro x hx y hy hne
  obtain ⟨f,F,ε,hf,hF,he,hsep⟩ := separating_cosine hs hg hp hx.1 hy.1 hne
  obtain ⟨m,hu,ha⟩ := ((O.readout hn hr hp (by norm_num : (1:ℝ)/4 < 1/2) hf hF
    (half_pos he)).and (O.entry_approximation hr hp)).exists
  obtain ⟨S,z,hz,K,hK,hl⟩ := ha f _ (half_pos he) a
  obtain ⟨d,E,hE,hb⟩ := h S
  refine ⟨O.grid hn,fun i k => z (i+k),F,ε,d.stretch K hK,E,
    hF.1.continuousAt,hF.1.continuousAt,hsep,?_,hb.post hK (fun _ _ => hl _ _),hE⟩
  have hc := (hu V).close (z' := fun i k => z (i+k)) (fun i k => hz (i+k))
  rwa [add_halves] at hc

theorem local_rigidity_of_entries (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hg : G ⊆ clusterSet (magneticOrbit ν p))
    (h : ∀ x ∈ G, ∃ V ∈ 𝓝 x, ∃ (P : Protocol ν p) (s n : ℕ) (O : Orbit P s n) (hn : 1 < n)
      (a : Site → P.menu.A), O.EntryBudget hn V a) :
    LocalRigidity (magneticOrbit ν p) G := by
  intro x hx
  obtain ⟨V,hV,_,_,_,_,_,_,hb⟩ := h x hx
  exact ⟨V,hV,hb.endpoint hr hp hs hg⟩

end UniqueCFT.Report.Orbit
end
