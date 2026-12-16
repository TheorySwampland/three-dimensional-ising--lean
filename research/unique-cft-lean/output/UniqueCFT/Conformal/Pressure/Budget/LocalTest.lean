module

public import UniqueCFT.Conformal.Pressure.Budget.Remote
public import UniqueCFT.Conformal.Pressure.Budget.LocalPrice

/-! The local comparison may retain extra pieces of a fixed test.
Their only geometric requirements are clearance of the marked opening
and containment in the wedge after a small height increase. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra Pulse Set
open UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {a L ρ s x : ℝ} {i : Rails a L}

def LocalTest (G : Ground H) (a : ℝ) : Prop :=
  ∀ {L ρ s x : ℝ} {i : Rails a L} (p : Platform i 128 ρ s x) (U : Set Point),
    IsOpen U → CompactTests G.net U → p.F '' U ⊆ Short.outside (W ρ) →
    (∀ f, Direction f → HasCompactSupport f →
      (∀ y, f y ≠ 0 → |y-x| ≤ Short.width 128 * ρ) →
      (∀ y, f y ≤ s/(2*128)) → U ⊆ region (p.roof + f)) →
    LocalRoom G (G.net.alg U) i.g x

end UniqueCFT.Entropy.Pressure.Budget
end
