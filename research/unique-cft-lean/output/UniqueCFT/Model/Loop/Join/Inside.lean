module

public import UniqueCFT.Model.Loop.Join.Half
public import UniqueCFT.Entropy.Repair.Join.Matched

/-! The actual interior of the four-arc repair. All eight directed
halves use a fixed finite number of translated contact windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Filter MeasureTheory Real Entropy Entropy.Sweep GNS.Spectrum Selection
open Selection.Loop Selection.Loop.Join Selection.FiniteArm
open Entropy.Repair.Join Entropy.Repair.Join.Half
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {P : AngularProfile}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {A q c C m : ℝ} {T k : ℕ → ℕ}

theorem inside_of_splice (h : FixedArmLimit hμ hR P.α t) (hα : 0 < P.α)
    (d : LoopData P (planeEntropy ν) (log 2)) (hl : Q.localRadii) (hs : Q.innerSupport)
    (ha : AngularProbe.ArmBudget ν P C) (hr : RetainedLimit ν P C t)
    (he : Q.Endpoint T (fun i => pairWork ν (P.scale i)) k t)
    (hw : WorkControl P T A q c (fun i => pairWork ν (P.scale i)))
    (hu : SpliceControl hμ hR P.α) (hm : 1 ≤ m)
    (b : RepairAperture P) (hb : b.angle =ᶠ[atTop] (fun i => m * P.scale i)) :
    VanishingMajorant iteratedTail (Q.law t) (Q.insidePrice d b t) := by
  have hp := h.half_of_splice hα d hl hs ha hr he hw hu hm b hb
  rw [inside_eq]
  exact ((((hp _ arc₀_size arc₀_matched).add (hp _ back₀_size back₀_matched)).add
    ((hp _ arc₁_size arc₁_matched).add (hp _ back₁_size back₁_matched))).add
    ((hp _ arc₂_size arc₂_matched).add (hp _ back₂_size back₂_matched))).add
      ((hp _ arc₃_size arc₃_matched).add (hp _ back₃_size back₃_matched))

end UniqueCFT.FixedArmLimit
end
