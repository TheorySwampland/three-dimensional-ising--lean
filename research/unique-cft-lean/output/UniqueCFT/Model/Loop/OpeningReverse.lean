module

public import UniqueCFT.Model.Loop.ExactUnion
public import UniqueCFT.Model.Loop.Group
public import UniqueCFT.Entropy.Curve.FarPair
public import UniqueCFT.Entropy.Pulse.Cap

/-! Reverse a pure conditioning window while keeping the two wings.
The bounded wing is the test throughout the commutant calculation.
The other wing and the conditioning region may be unbounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse Entropy.PulseWord.Algebra
open Narrow Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {X H C : Set ℂ}


private theorem closed_test (oc : IsOpen C) (dx : Disjoint X C)
    (fc : CurveCover (frontier C)) (he : Exact (planeNet (completedGround hμ hR).net) X) : ClosedOver ((planeNet (completedGround hμ hR).net) X) ((planeNet (completedGround hμ hR).net) C) := by
  have hm := completed_local hμ hR
  exact closedOver_of_rejoin (hm.locality dx)
    (hm.locality (show Disjoint (closure (X ∪ C))ᶜ C from
      disjoint_left.mpr fun _ hz hx => hz (subset_closure (.inr hx))))
    (rejoin_outside hμ hR oc dx fc he)

private theorem exterior_cap (ox : IsOpen X) (oc : IsOpen C)
    (he : Exact (planeNet (completedGround hμ hR).net) (X ∪ C)) : cap ((planeNet (completedGround hμ hR).net) X) ((planeNet (completedGround hμ hR).net) C) = (planeNet (completedGround hμ hR).net) (closure (X ∪ C))ᶜ := by
  rw [cap,← union_plane hμ hR ox oc,← he.eq (completed_local hμ hR),
    VonNeumannAlgebra.commutant_commutant]

theorem charge_reverse (ox : IsOpen X) (oh : IsOpen H) (oc : IsOpen C)
    (bc : Bornology.IsBounded C)
    (dxh : Disjoint X H) (dxc : Disjoint X C) (dhc : Disjoint H C)
    (fh : CurveCover (frontier H)) (fc : CurveCover (frontier C))
    (hu : ExactUnions (planeNet (completedGround hμ hR).net) X H C) :
    charge (vacuum R) (planeNet (completedGround hμ hR).net) X H C = charge (vacuum R) (planeNet (completedGround hμ hR).net) (closure (X ∪ H ∪ C))ᶜ H C := by
  have hm := completed_local hμ hR
  have hq : Disjoint (X ∪ H) C := disjoint_union_left.mpr ⟨dxc,dhc⟩
  have hd : Disjoint (X ∪ C) H := disjoint_union_left.mpr ⟨dxh,dhc.symm⟩
  have hx : (planeNet (completedGround hμ hR).net) X ≤ (planeNet (completedGround hμ hR).net) (X ∪ H) := hm.isotone subset_union_left
  have he : chargeAt (vacuum R) (cap ((planeNet (completedGround hμ hR).net) (X ∪ H)) ((planeNet (completedGround hμ hR).net) C)) (cap ((planeNet (completedGround hμ hR).net) X) ((planeNet (completedGround hμ hR).net) C)) ((planeNet (completedGround hμ hR).net) C) =
      chargeAt (vacuum R) ((planeNet (completedGround hμ hR).net) X) ((planeNet (completedGround hμ hR).net) (X ∪ H)) ((planeNet (completedGround hμ hR).net) C) :=
    Gain.Dual.eq (vacuum_information R).dual hx (hm.locality hq)
      (bounded_test (completedGround hμ hR) hm oc bc)
      (closed_test hμ hR oc dxc fc hu.base) (closed_test hμ hR oc hq fc hu.left)
  have ht := rejoin_outside hμ hR oh hd fh hu.right
  rw [union_right_comm] at ht
  rw [charge,charge,← union_plane hμ hR ox oh,← he,exterior_cap hμ hR (ox.union oh) oc hu.full,
    ht,cap,← union_plane hμ hR ox oc]

theorem charge_deep (ox : IsOpen X) (oh : IsOpen H) (oc : IsOpen C)
    (bc : Bornology.IsBounded C)
    (dxh : Disjoint X H) (dxc : Disjoint X C) (dhc : Disjoint H C)
    (fh : CurveCover (frontier H)) (fc : CurveCover (frontier C))
    (hu : ExactUnions (planeNet (completedGround hμ hR).net) X H C) :
    chargeAt (vacuum R) ((planeNet (completedGround hμ hR).net) (closure (X ∪ C ∪ H))ᶜ) ((planeNet (completedGround hμ hR).net) (closure (X ∪ H))ᶜ) ((planeNet (completedGround hμ hR).net) H) =
      charge (vacuum R) (planeNet (completedGround hμ hR).net) X H C := by
  have hm := completed_local hμ hR
  have ho := Isolated.planeNet_openLimit (completedGround hμ hR).net
  have hd : Disjoint (closure (X ∪ H ∪ C))ᶜ H :=
    disjoint_left.mpr fun _ hx hy => hx (subset_closure (.inl (.inr hy)))
  have he : Disjoint (closure (X ∪ H ∪ C))ᶜ C :=
    disjoint_left.mpr fun _ hx hy => hx (subset_closure (.inr hy))
  have hv : Disjoint (X ∪ H) C := disjoint_union_left.mpr ⟨dxc,dhc⟩
  have ht : join ((planeNet (completedGround hμ hR).net) (closure (X ∪ H ∪ C))ᶜ) ((planeNet (completedGround hμ hR).net) C) = (planeNet (completedGround hμ hR).net) (closure (X ∪ H))ᶜ := by
    rw [rejoin_outside hμ hR oc hv fc hu.left,← hu.left.eq hm,
      VonNeumannAlgebra.commutant_commutant]
  rw [charge_reverse hμ hR ox oh oc bc dxh dxc dhc fh fc hu,charge,
    (exterior_approximable hm ho isClosed_closure.isOpen_compl).symmetry
      (vacuum_information R).unit (exterior_approximable hm ho oh) (hm.matrix _ oc bc)
      (hm.locality hd) (hm.locality he) (hm.locality dhc),ht,union_right_comm X C H]

end UniqueCFT.GNS
end
