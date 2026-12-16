module

public import UniqueCFT.Geometry.Sector.Level.Fill
public import UniqueCFT.Conformal.Sector.Outward
public import UniqueCFT.Conformal.Spectrum.CompletedKinematics

/-!
# Finite angular seams of the completed physical net

Two endpoint logarithmic moments suffice to fill arbitrary finitely
many shrinking openings. The argument uses separated outward changes
and uniform continuity under angular translations.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Wedge Geometry.Sector GNS.Spectrum UniqueCFT.Entropy.Sector Filter
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {c d : ℝ} {ξ : GNS.space R}

variable (hshift : ∀ {η : ℝ}, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      ∀ F : Profile, const c ≤ F → F ≤ const d →
        |reading (completedGround hμ hR) ξ (fun y => F (y-t)) - reading (completedGround hμ hR) ξ F| < η)

include hshift in
theorem outward_cost (hc : 0 < c) (hd : PositiveCorners (completedGround hμ hR) d)
    (hl : Admits (completedGround hμ hR) ξ (fun _ => c))
    (hu : Admits (completedGround hμ hR) ξ (fun _ => d)) :
    Level.OutwardCost (reading (completedGround hμ hR) ξ) c d where
  mono := by
    intro A B hA hB h
    have ha := hl.between hu (f := A) (fun y => (hA.bounds y).1) (fun y => (hA.bounds y).2)
    have hb := hl.between hu (f := B) (fun y => (hB.bounds y).1) (fun y => (hB.bounds y).2)
    exact ha.anti hb h
  add h := outward_add hμ hR hc h hd hl hu
  shift := by
    intro η hη
    obtain ⟨δ,hδ,ht⟩ := hshift hη
    exact ⟨δ,hδ,fun t h F hF => ht t h F (fun y => (hF.bounds y).1) (fun y => (hF.bounds y).2)⟩

include hshift in
theorem fill_reading (hc : 0 < c) (hd : PositiveCorners (completedGround hμ hR) d)
    (hl : Admits (completedGround hμ hR) ξ (fun _ => c))
    (hu : Admits (completedGround hμ hR) ξ (fun _ => d))
    {F : ℕ → Profile} {ε : ℕ → ℝ} (Z : Finset ℝ) (hcd : c ≤ d)
    (hB : ∀ n, Level.Band c d (F n)) (he : Tendsto ε atTop (𝓝 0))
    (hF : ∀ n y, (∀ z ∈ Z, ε n ≤ |y-z|) → F n y = d) :
    Tendsto (fun n => reading (completedGround hμ hR) ξ (F n)) atTop
      (𝓝 (reading (completedGround hμ hR) ξ (fun _ => d))) :=
  Level.fill (outward_cost hμ hR hshift hc hd hl hu) Z hcd hB he hF

end UniqueCFT.Modular.Sector
end
