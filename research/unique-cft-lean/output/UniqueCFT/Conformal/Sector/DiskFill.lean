module

public import UniqueCFT.Conformal.Sector.Fill
public import UniqueCFT.Conformal.Modular.Sector.Four

/-! A disk law at almost all radii controls finite angular seams.
The only moment inputs are the two constant cuts bounding the band. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector.DiskLaw

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Wedge Geometry.Sector GNS.Spectrum UniqueCFT.Entropy.Sector Filter
open UniqueCFT.Modular.Inclusion
open scoped Topology

theorem positiveCorners {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G : Ground H} (law : DiskLaw G) (K : Kinematics G)
    {d : ℝ} (hd : 0 < d) : PositiveCorners G d := by
  intro ε hε A B C D h r hr
  exact four K law hε hd h hr

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {c d : ℝ} {ξ : GNS.space R}

theorem fill (law : DiskLaw (completedGround hμ hR)) (hc : 0 < c)
    (hl : Admits (completedGround hμ hR) ξ (fun _ => c))
    (hu : Admits (completedGround hμ hR) ξ (fun _ => d))
    {F : ℕ → Profile} {ε : ℕ → ℝ} (Z : Finset ℝ) (hcd : c ≤ d)
    (hB : ∀ n, Level.Band c d (F n)) (he : Tendsto ε atTop (𝓝 0))
    (hF : ∀ n y, (∀ z ∈ Z, ε n ≤ |y-z|) → F n y = d) :
    Tendsto (fun n => reading (completedGround hμ hR) ξ (F n)) atTop
      (𝓝 (reading (completedGround hμ hR) ξ (fun _ => d))) :=
  fill_reading hμ hR hc (law.positiveCorners (completedKinematics hμ hR) (hc.trans_le hcd))
    hl hu Z hcd hB he hF

end UniqueCFT.Modular.Sector.DiskLaw
end
