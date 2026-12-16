module

public import UniqueCFT.Field.GNS.Wightman
public import QFTModel.Ising3D.Definition

/-! Real test words whose successive supports are strictly ordered
in a common spacelike wedge. All degrees, including zero, are allowed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D

def rightWedge (x : Point 2) : Prop := |x 0| < x 1

structure WedgeWord (n : ℕ) where
  f : Fin n → RealTest
  compact : ∀ i, HasCompactSupport (⇑(f i))
  first : ∀ i, ∀ x ∈ tsupport (⇑(f i)), rightWedge x
  separated : ∀ i j, i < j → ∀ x ∈ tsupport (⇑(f i)), ∀ y ∈ tsupport (⇑(f j)), rightWedge (y - x)

def WedgeWord.vector {n : ℕ} (R : WightmanFamily 2) (u : WedgeWord n) : space R :=
  GNS.vector R (List.ofFn u.f)

end UniqueCFT.GNS
end
