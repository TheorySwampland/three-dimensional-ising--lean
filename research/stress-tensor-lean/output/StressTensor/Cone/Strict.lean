module

public import StressTensor.Cone.Pairs
public import StressTensor.Color.Realization

/-! The implication from the same-orbit vanishing theorem to simplicity.
The separated kernel is always the one computed by the two given sphere
states. No choice of magnetic kernel is made in the cone argument. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open UniqueCFT.Radial UniqueCFT.Transfer StressTensor.Shear StressTensor.Orbit
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Separation

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {u : Space μ} {r : Realization ν p b μ} {seed : Seed}

theorem strict_of_separation (hL : Loading r seed) (hP : Products μ seed)
    (hl : Exclusion hμ hcf.1) (hu : Mode hcf.1 Δ u)
    (hb : Color.Reads (Element.point hμ hcf.1 u))
    (hsep : ∀ x y, Lowest hμ hcf x → Lowest hμ hcf y →
      pairs (Element.matrix hμ hcf.1 x y u) (region 1) →
      separated (Element.matrix hμ hcf.1 x y u)) :
    Strict (Lowest hμ hcf) (sectionAtThree hμ hcf (chamberCone hμ r Δ)) := by
  intro x hx y hy hd ho
  exact Color.zero_of_matrix hx.2 hy hu hb (hsep x y hx.2 hy
    (pairs_at_contact hL hP hl zero_le_one hx hy hd ho hu hb))

theorem simple_of_separation (hL : Loading r seed) (hP : Products μ seed)
    (hl : Exclusion hμ hcf.1) (hu : Mode hcf.1 Δ u)
    (hb : Color.Reads (Element.point hμ hcf.1 u))
    (hsep : ∀ x y, Lowest hμ hcf x → Lowest hμ hcf y →
      pairs (Element.matrix hμ hcf.1 x y u) (region 1) →
      separated (Element.matrix hμ hcf.1 x y u)) :
    Simple hμ hcf.1 :=
  simple_of_strict hl (strict_of_separation hL hP hl hu hb hsep)

end StressTensor.Cone
end
