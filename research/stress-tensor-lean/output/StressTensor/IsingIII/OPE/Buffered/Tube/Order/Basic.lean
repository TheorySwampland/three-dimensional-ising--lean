module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Boundary
public import StressTensor.IsingIII.RealTime.Candidate.Boundary
public import UniqueCFT.Conformal.Tube.Ordered

/-! Keep the original labels and coordinates together when changing
the order of the word in a forward tube. Permutations map each ordered
slot to the corresponding original slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction

variable {Label : Type*}

/-- Ties are allowed in a compatible order at the reference configuration. -/
def Compatible (X : Config 2 n) (π : Equiv.Perm (Fin n)) : Prop :=
  Monotone fun i => X (π i) 0

/-- The absolute forward tube in the order specified by the permutation. -/
def chamber (π : Equiv.Perm (Fin n)) : Set (ComplexConfig 2 n) :=
  {Z | Z ∘ π ∈ forwardTube 2 n}

/-- The scalar analytic branch reads both the labels and the coordinates
in the indicated order. -/
def branchValue (W : JointDistribution 2 Label) (l : Fin n → Label)
    (π : Equiv.Perm (Fin n)) (Z : ComplexConfig 2 n) : ℂ :=
  point (W n (l ∘ π)) (Z ∘ π)

theorem reorder_differentiable (π : Equiv.Perm (Fin n)) :
    Differentiable ℂ (fun Z : ComplexConfig 2 n => Z ∘ π) :=
  differentiable_pi.mpr fun i => differentiable_apply (π i)

theorem chamber_open (π : Equiv.Perm (Fin n)) : IsOpen (chamber π) :=
  (UniqueCFT.Tube.isOpen_tube n).preimage (reorder_differentiable π).continuous

theorem chamber_convex (π : Equiv.Perm (Fin n)) : Convex ℝ (chamber π) := by
  intro z hz w hw a b ha hb hab
  exact RealTime.Candidate.convex_tube n (x := z ∘ π) (y := w ∘ π) hz hw ha hb hab

theorem branchValue_holomorphic (W : JointDistribution 2 Label) (l : Fin n → Label)
    (π : Equiv.Perm (Fin n)) : DifferentiableOn ℂ (branchValue W l π) (chamber π) :=
  (point_differentiableOn (W n (l ∘ π))).comp
    (reorder_differentiable π).differentiableOn (fun _ h => h)

theorem chamber_wick {X : Config 2 n} {π : Equiv.Perm (Fin n)}
    (hp : ∀ i, 0 < X i 0) (hm : StrictMono fun i => X (π i) 0) :
    wickRotate X ∈ chamber π :=
  IsingI.wickRotate_mem_forwardTube (x := X ∘ π) fun i => ⟨hp (π i),fun _ h => hm h⟩

#check @Compatible
#print axioms Compatible
#check @chamber
#print axioms chamber
#check @branchValue
#print axioms branchValue
#check @chamber_convex
#print axioms chamber_convex
#check @branchValue_holomorphic
#print axioms branchValue_holomorphic
#check @chamber_wick
#print axioms chamber_wick

end StressTensor.IsingIII.OPE.Buffered.Tube
end
