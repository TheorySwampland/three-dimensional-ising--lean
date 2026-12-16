module

public import UniqueCFT.Model.Loop.Join.Limit
public import UniqueCFT.Selection.Loop.Join.Opposite

/-! Simultaneous control of the six signed internal contacts. -/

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

theorem opposite_of_splice (h : FixedArmLimit hμ hR P.α t) (ha : 0 < P.α)
    (d : LoopData P (planeEntropy ν) (log 2)) (hl : Q.localRadii)
    (hu : SpliceControl hμ hR P.α) {c : ℝ} (hc : 1 ≤ c)
    (b : RepairAperture P) (hb : b.angle =ᶠ[atTop] (fun i => c * P.scale i)) :
    VanishingMajorant iteratedTail (Q.law t) (Q.oppositePrice d b t) := by
  have hp (j : Link) (hj : Aligned j) :
      VanishingMajorant iteratedTail (Q.law t) (price j Q (planeEntropy ν) b t) :=
    h.join_of_splice ha hl hj hc hb hu
  rw [opposite_eq]
  exact (((hp _ cap₁_aligned).add (hp _ inner₁_aligned)).add
    ((hp _ cap₂_aligned).add (hp _ inner₂_aligned))).add
      ((hp _ cap₃_aligned).add (hp _ inner₃_aligned))

end UniqueCFT.FixedArmLimit
end
