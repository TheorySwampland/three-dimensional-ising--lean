module

public import UniqueCFT.Conformal.Sector.Transfer.Clip
public import UniqueCFT.Conformal.Modular.Sector.Four
public import UniqueCFT.Conformal.Cap.Angular
public import UniqueCFT.Conformal.Diamond.ConeComparison

/-! Angular identification at an actual probe of the completed net.
The scalar valuation used in the proof only needs to agree with the
physical reading on the tilted and vertical families of diamonds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open Geometry.Sector Geometry.Sector.Transfer Geometry.Wedge Geometry.Cone
open UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Sector
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum Filter Set MeasureTheory
open scoped Topology

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {hμ : IsSubsequentialScalingLimit ν q a μ}
    {hR : IsWightmanReconstruction μ R} {x : GNS.space R}
    {t b : ℝ} {L : ℝ → ℝ}

theorem angularComparison (h : AllCorners (completedGround hμ hR))
    (hr : Removes (completedGround hμ hR))
    (hv : ProfileValue Level.bounded (reading (completedGround hμ hR) x))
    (ht : 0 < t) (hq : Admits (completedGround hμ hR) x (vertical t))
    (ha : ∀ c : ℝ, 0 < c → Admits (completedGround hμ hR) x (const c))
    (hc : ∀ θ, Admits (completedGround hμ hR) x (tilted 0 t θ))
    (hl : ∀ u, t ≤ u → reading (completedGround hμ hR) x (vertical u) = L u)
    (hs : CapSide t b (fun ε θ => reading (completedGround hμ hR) x (tilted ε t θ))) :
    AngularComparison L t b (fun ε θ => reading (completedGround hμ hR) x (tilted ε t θ)) := by
  refine ⟨hs,?_,fun _ he => tilted_measurable ht hq hc he,
    fun _ he => profile_pair ht he hv (clipped_disk h hr hv hq ha) hl⟩
  filter_upwards with θ
  intro ε hε δ hδ he
  exact (admits_tilted ht hq hc (Ioc_subset_Icc_self hε) θ).anti
    (admits_tilted ht hq hc (Ioc_subset_Icc_self hδ) θ) (tilted_mono ht θ he)

theorem allCorners {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} (K : Kinematics G) (d : DiskLaw G) : AllCorners G := by
  intro c t z hc ht A B C D k r hr
  exact four K d hc ht k hr

end UniqueCFT.Entropy.Sector
end
