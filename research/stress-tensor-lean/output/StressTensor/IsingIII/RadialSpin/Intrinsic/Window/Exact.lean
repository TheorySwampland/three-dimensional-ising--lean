module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Window.Point
public import StressTensor.IsingIII.QuarterTurn.Core.Main

/-! The graph characterization by exterior probes makes the physical
domain invariant under inward contractions. In particular no separate
domain condition is needed for any rescaled window. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace ComplexConjugate
open QuarterTurn (toSphere)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

variable {r : ℝ}

/-- The entire contracted curve lies in the graph, starting from
a single vector in the physical domain. -/
theorem contract_graph (x : (toSphere h p ha).domain) (hr : 0 < r) (hr' : r ≤ 1) :
    (contract h x.val r, cubic (Probe.scale h p) (toSphere h p ha x) r) ∈
      (toSphere h p ha).graph :=
  (QuarterTurn.toSphere_graph_iff h p ha).mpr fun _ _ hY =>
    cubic_exterior h p ha (QuarterTurn.toSphere_apply h p ha x) hY hr hr'

theorem contract_mem (x : (toSphere h p ha).domain) (hr : 0 < r) (hr' : r ≤ 1) :
    contract h x.val r ∈ (toSphere h p ha).domain := by
  obtain ⟨y, he, _⟩ := (toSphere h p ha).mem_graph_iff.mp (contract_graph h p ha x hr hr')
  change y.val = contract h x.val r at he
  exact he ▸ y.property

theorem contract_apply (x : (toSphere h p ha).domain) (hr : 0 < r) (hr' : r ≤ 1) :
    toSphere h p ha ⟨contract h x.val r, contract_mem h p ha x hr hr'⟩ =
      cubic (Probe.scale h p) (toSphere h p ha x) r :=
  contraction_eq h p ha (QuarterTurn.toSphere_apply h p ha x) hr hr'
    (QuarterTurn.toSphere_apply h p ha ⟨_, contract_mem h p ha x hr hr'⟩)

/-- The closed operator evaluates the whole contracted path, and
the path has a strong limit at the energy-three projection. -/
theorem contract_strong (x : (toSphere h p ha).domain) {b : GNS.space R}
    (hb : Tendsto (fun r => (timeHeat R).T 1 (contract h x.val r)) (𝓝[>] 0) (𝓝 b)) :
    ∃ u : ℝ → Sphere (Probe.law η p),
      (∀ r : ℝ, 0 < r → r ≤ 1 → (contract h x.val r, u r) ∈ (toSphere h p ha).graph) ∧
      Tendsto u (𝓝[>] 0) (𝓝 (point h p ha x)) :=
  ⟨cubic (Probe.scale h p) (toSphere h p ha x), fun _ => contract_graph h p ha x,
    point_limit h p ha x hb⟩

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
