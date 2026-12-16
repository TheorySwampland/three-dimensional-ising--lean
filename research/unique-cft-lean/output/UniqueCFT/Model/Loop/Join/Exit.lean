module

public import UniqueCFT.Model.Loop.Join.Limit
public import UniqueCFT.Selection.Loop.Join.Exit

/-! The negative return to the outer base circle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Filter MeasureTheory Real Entropy Entropy.Sweep Entropy.Sweep.Inner.Saturation
open GNS.Spectrum Selection Selection.Loop.Join Entropy.Sweep.Splice
open Entropy.Repair.Join UniqueCFT.Geometry.FourArc
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {P : AngularProfile}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}

theorem exit_of_splice (h : FixedArmLimit hμ hR P.α t) (ha : 0 < P.α)
    (d : LoopData P (planeEntropy ν) (log 2)) (hl : Q.localRadii)
    (hu : SpliceControl hμ hR P.α) {c : ℝ} (hc : 1 ≤ c)
    (b : RepairAperture P) (hb : b.angle =ᶠ[atTop] (fun i => c * P.scale i)) :
    VanishingMajorant iteratedTail (Q.law t) (Q.exitPrice d b t) := by
  rw [exit_eq]
  exact h.join_of_splice ha hl exit_aligned hc hb hu

end UniqueCFT.FixedArmLimit
end
