module

public import UniqueCFT.Conformal.Domain.PlaneLocal
public import UniqueCFT.Conformal.Domain.PlaneMatrix

/-! Reduction to the initial record on the actual probability space,
its heat transfer, the local bounded multipliers and scalar boundary
values. No magnetic operator, domain or commutator is supplied. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set Entropy.Planar GNS.Spectrum
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open scoped InnerProductSpace Topology ComplexConjugate

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [Fact (m ≤ m₀)] [IsFiniteMeasure μ]
    {R : WightmanFamily 2}
    {J : GNS.space R ≃ₗᵢ[ℂ] Space m μ} {Y : ℝ → GNS.space R → Lp ℂ 2 μ}
    {N : ℝ → LocalAlgebra (GNS.vacuum R)} {F : Reading m μ}

/-- Positive heat matrix elements, evaluated directly in the joint law
of the initial and receiving planes. -/
def Boundary (J : GNS.space R ≃ₗᵢ[ℂ] Space m μ) (F : Reading m μ)
    (Y : ℝ → GNS.space R → Lp ℂ 2 μ) : Prop :=
  ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) → ∀ u v : List RealTest,
    Tendsto (fun n => ∫ s : ℝ, ∫ ω,
      conj ((J ((GNS.timeGroup R time).U (-s) (GNS.vector R u))).val ω) *
        (F.value f s ω : ℂ) * Y (HeatField.scale n) ((GNS.timeGroup R time).U (-s)
          (GNS.vector R v)) ω ∂μ) atTop (𝓝 (GNS.moment R.W (u.reverse ++ (f :: v))))

/-- Only the bounded truncations are assumed to lie in the local algebra. -/
def Localization (J : GNS.space R ≃ₗᵢ[ℂ] Space m μ) (F : Reading m μ)
    (N : ℝ → LocalAlgebra (GNS.vacuum R)) : Prop :=
  ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
    ∀ᶠ r in atTop, F.TranslatedIn J (GNS.timeGroup R time) f (N r).algebra

theorem Estimate.magneticInput (P : Estimate F Y) (T : Transfer (timeHeat R) J Y)
    (hl : Localization J F N) (hb : Boundary J F Y) :
    MagneticInput (timeHeat R) (realize R (integrated R (F.field J))) N := by
  apply (P.spatial T).magneticInput
  · intro f hf
    exact (hl f hf).mono fun _ h => P.localSlices T hf h
  · intro f hf u v
    exact (hb f hf u v).congr fun n =>
      (P.integrated_matrix T hf (HeatField.scale_mem n) (GNS.vector R u) (GNS.vector R v)).symm

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
