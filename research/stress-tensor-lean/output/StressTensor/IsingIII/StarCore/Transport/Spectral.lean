module

public import StressTensor.IsingIII.StarCore.HalfTurn
public import StressTensor.IsingIII.StarCore.Transport.Graph
public import StressTensor.IsingIII.StarCore.Complement.Graph

/-! Both imaginary rapidities on any region carried onto the physical
right wedge, with a fixed magnetic vacuum. The graph statements are
independent of any choice of a wedge chart. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ComplexConjugate InnerProductSpace
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (StandardAt)
open UniqueCFT.Modular.Bisognano (right)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable {O : Set (Point 2)} {x y : GNS.space R} {U : Motion (GNS.space R)}

/-- A unitary identifying the original local algebra with the original
right-wedge algebra on the same vacuum space. -/
structure WedgeChart (R : WightmanFamily 2) (O : Set (Point 2))
    (U : Motion (GNS.space R)) : Prop where
  vacuum : U (GNS.vacuum R) = GNS.vacuum R
  algebra : conjugate U (Edge.localAlg R O) = right R

namespace WedgeChart

variable (hu : WedgeChart R O U) (h : IsMagneticCFTLimit ν z μ R Δ)

include hu h

theorem standard : StandardAt (Edge.localAlg R O) (GNS.vacuum R) := by
  apply (Modular.Inclusion.standard_conjugate _ hu.vacuum).mp
  rw [hu.algebra]
  exact QuarterTurn.standard_right h

/-- The one-parameter group on the region uses real physical rapidity. -/
theorem motion (t : ℝ) (v : GNS.space R) :
    U (Modular.motion (Modular.standard (hu.standard h).1 (hu.standard h).2) t v) =
      boostUnitary R 0 t (U v) := by
  have hs := hu.standard h
  have ht := QuarterTurn.standard_right h
  have he := Modular.unitary_covariant hs.1 hs.2 hu.algebra hu.vacuum ht.1 ht.2 t
  rw [← QuarterTurn.motion_eq h ht]
  change U _ = (Modular.unitary (Modular.standard ht.1 ht.2) t) (U v)
  rw [he]
  change U _ = U (Modular.motion _ t (U.symm (U v)))
  rw [U.symm_apply_apply]

/-- The domain and the value are transported together. -/
theorem tomita_iff :
    Modular.Graph (Modular.standard (hu.standard h).1 (hu.standard h).2) x y ↔
      QuarterTurn.Graph R Real.pi (U x) (reflectionMap R (U y)) :=
  (graph_conjugate (hu.standard h) (QuarterTurn.standard_right h) hu.vacuum hu.algebra).trans
    (wedge_tomita_iff h (QuarterTurn.standard_right h))

theorem adjoint_iff :
    Modular.Graph (Modular.standard (hu.standard h).1 (hu.standard h).2).symplComp x y ↔
      QuarterTurn.Graph R (-Real.pi) (U x) (reflectionMap R (U y)) :=
  (adjoint_graph_conjugate (hu.standard h) (QuarterTurn.standard_right h)
    hu.vacuum hu.algebra).trans (wedge_adjoint_iff h (QuarterTurn.standard_right h))

/-- The half-turn graph in the given chart has the original magnetic core. -/
theorem pair_iff (ho : HasPairCore R O) :
    (x,y) ∈ (pairSpan R O).topologicalClosure ↔
      QuarterTurn.Graph R Real.pi (U x) (reflectionMap R (U y)) :=
  (ho.graph_iff (hu.standard h)).trans (hu.tomita_iff h)

/-- An arbitrary common-domain word with slots affiliated to the
commutant gives a point on the negative-angle graph. -/
theorem commutant_pair {Label : Type*} {J : JointField 2 (GNS.space R) Label}
    {w : List (JointField.Letter 2 Label)} (hΩ : J.vacuum.val = GNS.vacuum R)
    (ha : ∀ a ∈ w, LocalSlot J (Edge.localAlg R O).commutant a) :
    QuarterTurn.Graph R (-Real.pi) (U (J.vector w)) (reflectionMap R (U (J.vector (J.starWord w)))) :=
  (hu.adjoint_iff h).mp (commutant_joint_graph (hu.standard h) hΩ ha)

end WedgeChart

end StressTensor.IsingIII.StarCore
end
