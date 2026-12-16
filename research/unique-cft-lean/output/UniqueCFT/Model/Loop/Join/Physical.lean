module

public import UniqueCFT.Model.Loop.Join.Endpoint
public import UniqueCFT.Model.Loop.Splice.Estimate

/-! Uniform control of the signed contact exchanges at the common
fixed tangent. The two multipliers are determined by the original
lower contact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set MeasureTheory Real Entropy Entropy.Sweep
open Selection Selection.Loop Selection.FiniteArm GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : AngularProfile}
    {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {T : ℕ → ℕ} {A q c C : ℝ}
    {μ : FieldLaw} {a t : ℕ → ℝ} {R : WightmanFamily 2}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {α : ℝ}

theorem FixedArmLimit.splice_control (h : FixedArmLimit hμ hR α t) (hα : 0 < α) :
    FixedArmLimit.SpliceControl hμ hR α :=
  fun _ he => h.splice_estimate hα he

theorem FixedArmLimit.splice_majorant (h : FixedArmLimit hμ hR P.α t) (hα : 0 < P.α)
    (d : LoopData P (planeEntropy ν) (log 2)) (hl : Q.localRadii) :
    VanishingMajorant iteratedTail (Q.law t) (Q.upperPrice (planeEntropy ν) t) :=
  h.upper_of_splice hα d hl (h.splice_control hα)

theorem EndpointTransfer.of_lower (d : LoopData P (planeEntropy ν) (log 2)) (hQ : Q.Tight)
    (ha : AngularProbe.ArmBudget ν P C)
    (hw : WorkControl P T A q c (fun i => pairWork ν (P.scale i)))
    (hlow : ∀ {μ : FieldLaw} {a t : ℕ → ℝ} {R : WightmanFamily 2}
      {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R},
      FixedArmLimit hμ hR P.α t → EndpointTransfer.Lower Q d t) :
    EndpointTransfer ν p Q d T C :=
  EndpointTransfer.of_windows d hQ ha hw (fun h => h.splice_control P.kernel) hlow

end UniqueCFT
end
