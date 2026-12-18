module

public import StressTensor.Local.Remote.Joint
public import StressTensor.Local.Remote.Main
public import StressTensor.Local.Schedule

/-! A finite family of strongly convergent physical magnetic legs gives
one admissible exterior test for the weak score limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {m L : ℕ} {s : ℕ → ℕ}

theorem polynomial_test {q : ∀ n, Fin m → Schedule.Space s L n}
    (hq : ∀ i, ∃ v : Grid.Physical,
      Tendsto (fun n => Grid.siteLift (s n) L (q n i)) atTop (𝓝 v)) :
    Schedule.Test s L (fun n => Ward.polynomial (q n) Finset.univ) := by
  obtain ⟨hc,hh,ht⟩ := polynomial_family (fun n => Grid.siteLift (s n) L) q hq
  exact ⟨hc,hh,ht⟩

theorem sensor_test {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ δ : ℝ} {R : ℕ → ℝ} {x : ℕ → Site} {M : ℕ}
    {y : Point 2} {f : Fin m → RealTest}
    (h : IsMagneticCFTLimit ν z μ W Δ)
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y)) (hML : M < L)
    (hf : ∀ i, tsupport (f i : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) :
    Schedule.Test s L (fun n => Ward.polynomial
      (fun i => sensor ν z (f i) (R n) (x n) (s n) L) Finset.univ) :=
  polynomial_test (q := fun n i => sensor ν z (f i) (R n) (x n) (s n) L) fun i =>
    tendsto_sensor h hR hs hratio hδ hx hML (hf i)

end StressTensor.Local.Remote
end
