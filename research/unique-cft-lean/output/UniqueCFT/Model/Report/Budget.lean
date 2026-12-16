module

public import UniqueCFT.Model.Report.Grid
public import UniqueCFT.Model.Report.BudgetLaw
public import UniqueCFT.Selection.ChartBudget

/-! Energy budgets for the actual normalized letter readout. The
lower bound on its normalizing second moment holds for all sufficiently
large fixed tables, at every step of every admissible orbit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Orbit

open Filter QFTModel.Ising3D Selection
open Response.Block (U Table)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n m : ℕ} (O : Orbit P s n) {r : ℝ}

theorem signal_lipschitz (f : RealTest) {c : ℝ} (hc : 0 < c)
    (hb : ∀ k, c ≤ (O.state k).second m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i j,
      dist (O.signal m f i) (O.signal m f j) ≤ K * dist (O.law m i).mass (O.law m j).mass := by
  obtain ⟨K,hK,h⟩ := Law.normalizedCos_lipschitz
    (fun x => (U m p.test P.menu.mark x)^2) (U m f P.menu.mark) hc
  exact ⟨K,hK,fun i j => h (O.law m i) (O.law m j) (hb i) (hb j)⟩

theorem signal_lipschitz_eventually (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∀ᶠ m : ℕ in atTop, ∀ f : RealTest, ∃ K : ℝ, 0 ≤ K ∧ ∀ i j,
      dist (O.signal m f i) (O.signal m f j) ≤ K * dist (O.law m i).mass (O.law m j).mass := by
  obtain ⟨c,_,hc,_,h⟩ := P.second_bounds hr hf
  filter_upwards [h,eventually_gt_atTop 0] with m hm hm' f
  exact O.signal_lipschitz f (by positivity : 0 < c/(m:ℝ)^2)
    (fun k => (hm _ (O.state k)).1)

variable {X : Type*} {Y : ℝ → X} {V : Set X}
    {E : ℕ → ℕ → ℝ} {d : PowerControl}

/-- All entries use one energy, but the witnesses for the speed
and the small error may depend on the atom. -/
theorem law_budget (hn : 1 < n)
    (h : ∀ x : Table m P.menu.A, HasPowerBudget (O.grid hn) Y V d E
      (fun i k => (O.law m (i+k)).mass x)) :
    HasPowerBudget (O.grid hn) Y V d E (fun i k => (O.law m (i+k)).mass) := by
  have : Nonempty (Table m P.menu.A) := (O.law m 0).nonempty
  exact HasPowerBudget.pi h

theorem signal_budget_of_bound (hn : 1 < n) (f : RealTest)
    {c : ℝ} (hc : 0 < c) (hb : ∀ k, c ≤ (O.state k).second m)
    (h : ∀ x : Table m P.menu.A, HasPowerBudget (O.grid hn) Y V d E
      (fun i k => (O.law m (i+k)).mass x)) :
    ∃ d' : PowerControl, HasPowerBudget (O.grid hn) Y V d' E
      (fun i k => O.signal m f (i+k)) := by
  obtain ⟨K,hK,hL⟩ := O.signal_lipschitz f hc hb
  exact ⟨_, (O.law_budget hn h).post hK (fun _ _ => hL _ _)⟩

theorem signal_budget (hn : 1 < n) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∀ᶠ m : ℕ in atTop, ∀ (f : RealTest) (d : PowerControl) (E : ℕ → ℕ → ℝ),
      (∀ x : Table m P.menu.A, HasPowerBudget (O.grid hn) Y V d E
        (fun i k => (O.law m (i+k)).mass x)) →
      ∃ d' : PowerControl, HasPowerBudget (O.grid hn) Y V d' E
        (fun i k => O.signal m f (i+k)) := by
  filter_upwards [O.signal_lipschitz_eventually hr hf] with m hm f d E h
  obtain ⟨K,hK,hL⟩ := hm f
  exact ⟨_, (O.law_budget hn h).post hK (fun _ _ => hL _ _)⟩

end UniqueCFT.Report.Orbit
end
