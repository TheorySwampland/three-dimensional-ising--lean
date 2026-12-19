module

public import StressTensor.IsingIII.PlanePair.Basic
public import StressTensor.IsingIII.PlanePair.Heat.Main

/-! A dense orbit in the projected Hilbert space. Its operators commute
with the projection and with every bounded cut of each of two magnetic
readings. No bound on the norms of the approximating operators is assumed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Product

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Entropy.Planar
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

def CommutantDense (P : GNS.space R →L[ℂ] GNS.space R) (u v : Plane.trials) : Prop :=
  ∀ x, P x = x → x ∈ closure {y | ∃ C : GNS.space R →L[ℂ] GNS.space R,
    Commute P C ∧ (∀ n, Commute C (PlanePair.cut M hμ u n)) ∧
      (∀ n, Commute C (PlanePair.cut M hμ v n)) ∧ C (GNS.vacuum R) = y}

/-- The actual product of the two plane readings. -/
def multiplier (u v : Plane.trials) (ω : TemperedField) : ℝ :=
  Plane.Profile.standard.limit hμ u ω * Plane.Profile.standard.limit hμ v ω

/-- Multiplication on its natural domain, transported to the original
Hilbert space by the identification for this very model. -/
def Rel (u v : Plane.trials) (x y : GNS.space R) : Prop :=
  (M.identification hμ y).val =ᵐ[(Probe.law μ p).toMeasure] fun ω =>
    multiplier hμ u v ω • (M.identification hμ x).val ω

end StressTensor.IsingIII.Generation.Product
end
