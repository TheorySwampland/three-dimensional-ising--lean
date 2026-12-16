module

public import UniqueCFT.Model.Report.Separate
public import UniqueCFT.Model.Report.Budget

/-! Endpoint rigidity from a power estimate for finite letter
probabilities. The energy may depend on the size of the finite table.
Only the readout of the actual orbit must separate the two endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Orbit

open Filter QFTModel.Ising3D Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n : ℕ}
    {r : ℝ} {G V : Set LawProfile}

/-- One energy for the finitely many probabilities in each table.
The constants need not be uniform over the sizes of the tables. -/
def AtomBudget (O : Orbit P s n) (hn : 1 < n) (G V : Set LawProfile) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ (d : PowerControl) (E : ℕ → ℕ → ℝ),
    FiniteMemory (O.grid hn) (magneticOrbit ν p) G V E ∧
    ∀ x, HasPowerBudget (O.grid hn) (magneticOrbit ν p) V d E
      (fun i k => (O.law m (i+k)).mass x)

def SignalBudget (O : Orbit P s n) (hn : 1 < n) (G V : Set LawProfile) : Prop :=
  ∀ f : RealTest, tsupport ⇑f ⊆ Metric.closedBall 0 (1/4) →
    ∀ᶠ m : ℕ in atTop, ∃ (d : PowerControl) (E : ℕ → ℕ → ℝ),
      FiniteMemory (O.grid hn) (magneticOrbit ν p) G V E ∧
      HasPowerBudget (O.grid hn) (magneticOrbit ν p) V d E (fun i k => O.signal m f (i+k))

variable {O : Orbit P s n} {hn : 1 < n}

theorem AtomBudget.signal (h : O.AtomBudget hn G V)
    (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    O.SignalBudget hn G V := by
  intro f _
  filter_upwards [h,O.signal_budget (Y := magneticOrbit ν p) (V := V) hn hr hp]
    with m hm hb
  obtain ⟨d,E,he,hd⟩ := hm
  obtain ⟨c,hc⟩ := hb f d E hd
  exact ⟨c,E,he,hc⟩

theorem SignalBudget.endpoint (h : O.SignalBudget hn G V)
    (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hg : G ⊆ clusterSet (magneticOrbit ν p)) :
    EndpointRigid (magneticOrbit ν p) G V := by
  apply endpoint_rigid_of_readouts (A := ℕ) (Z := ℝ) hs
  intro x hx y hy hne
  obtain ⟨f,F,ε,hf,hF,he,hsep⟩ := separating_cosine hs hg hp hx.1 hy.1 hne
  obtain ⟨m,⟨d,E,hm,hb⟩,hu⟩ :=
    ((h f hf).and (O.readout hn hr hp (by norm_num : (1:ℝ)/4 < 1/2) hf hF he)).exists
  exact ⟨O.grid hn,fun i k => O.signal m f (i+k),F,ε,d,E,
    hF.1.continuousAt,hF.1.continuousAt,hsep,hu V,hb,hm⟩

theorem AtomBudget.endpoint (h : O.AtomBudget hn G V)
    (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hg : G ⊆ clusterSet (magneticOrbit ν p)) :
    EndpointRigid (magneticOrbit ν p) G V :=
  (h.signal hr hp).endpoint hr hp hs hg

/-- The orbit, admissible menu and block ratio may vary with the
chosen local neighborhood. -/
theorem local_rigidity_of_budget (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hg : G ⊆ clusterSet (magneticOrbit ν p))
    (h : ∀ x ∈ G, ∃ V ∈ 𝓝 x, ∃ (P : Protocol ν p) (s n : ℕ) (O : Orbit P s n) (hn : 1 < n),
      O.AtomBudget hn G V) :
    LocalRigidity (magneticOrbit ν p) G := by
  intro x hx
  obtain ⟨V,hV,_,_,_,_,_,hb⟩ := h x hx
  exact ⟨V,hV,hb.endpoint hr hp hs hg⟩

end UniqueCFT.Report.Orbit
end
