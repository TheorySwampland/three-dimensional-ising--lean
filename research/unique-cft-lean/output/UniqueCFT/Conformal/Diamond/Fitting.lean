module

public import UniqueCFT.Conformal.Diamond.JointProfile
public import UniqueCFT.Conformal.Domain.FitEdge

/-! Localization and spacelike separation of a single translated small
region suffice for every real edge box in the nine-center argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    {hR : IsWightmanReconstruction μ R} {hs : IsScaleCovariant μ Δ}
    {S : Domain.Heat (GNS.timeGroup R time)}
    {F : RealTest → GNS.space R → GNS.space R}
    {N : ℝ → Domain.LocalAlgebra (GNS.vacuum R)}
    {d : CommonDomain hR hs (fun s => (N s).action)}

/-- A bounded region fits on both sides of a sufficiently large
centered diamond after possibly different translations. -/
def FitsAtLarge (N : ℝ → Domain.LocalAlgebra (GNS.vacuum R)) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ c in atTop, Domain.Fits (N r).algebra (N c).algebra ∧
    Domain.Fits (N r).algebra (N c).algebra.commutant

theorem FitsAtLarge.profile (hf : FitsAtLarge N) (ha : AlgebraScale hR hs N)
    (hm : MagneticInput S F N) {r : ℝ} (hr : 0 < r) (h : HeatedCore d r) :
    ∃ p : Profile, d.Approximates p := by
  obtain ⟨p, hp⟩ := hm.local_profile ha hr
  obtain ⟨c, ⟨hc, hc'⟩, hL⟩ :=
    ((hf r hr).and (eventually_gt_atTop (|d.L| + 1))).exists
  have h₀ : 0 < c := by linarith [abs_nonneg d.L]
  have hl : d.L < 2*c := by linarith [le_abs_self d.L]
  refine ⟨p, h.approximates hp h₀ hl (fun A hA i => ?_)⟩
  have h₁ : Domain.Fits (N r).algebra (sampleAlgebra (N c) i).algebra :=
    hc.translate (-(Reading.sample i))
  have h₂ : Domain.Fits (N r).algebra (sampleAlgebra (N c) i).algebra.commutant := by
    change Domain.Fits _ (Geometry.Wedge.conjugate
      (GNS.translationUnitary R (-(Reading.sample i))) (N c).algebra).commutant
    rw [Geometry.Wedge.conjugate_commutant]
    exact hc'.translate _
  exact Domain.Fits.realBoxes (V := sampleAlgebra (N c) i) h₁ h₂ hA

end UniqueCFT.Diamond
end
