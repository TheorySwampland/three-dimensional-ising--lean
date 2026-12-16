module

public import UniqueCFT.Conformal.Radial.MarkWardMotion
public import UniqueCFT.Conformal.Radial.ProductInversion

/-! The separated scalar primary kernel obeys the Ward equation at
every configuration, including those with a mark at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Rigidity.Ward
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ) (hcf : IsConformalField μ Δ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {x : Rigidity.Profile.Config ι}

theorem product_ward
    {K : Rigidity.Ward.Kernel ι (scalarLevel hμ hcf) ℝ}
    (he : ∀ x ∈ (Rigidity.Profile.separation ι).region, ∀ u, K x u = primaryValue hμ hcf x u)
    (hd : ∀ x ∈ (Rigidity.Profile.separation ι).region, ∀ u,
      DifferentiableAt ℝ (fun y => K y u) x) :
    Rigidity.Ward.WardLaw 0 K :=
  product_ward_of_reflection hμ hcf (fun x u hx hn => primaryValue_invert hμ hcf x u hx hn) he hd

end UniqueCFT.Radial.Mark
end
