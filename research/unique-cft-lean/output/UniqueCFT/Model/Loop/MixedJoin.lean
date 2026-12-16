module

public import UniqueCFT.Model.Loop.Diagonal
public import UniqueCFT.Model.Ray
public import UniqueCFT.Entropy.Pulse.Removal
public import UniqueCFT.Conformal.Collar.Reserve

/-! Moving the open patch between two mixed partitions with identical
classical region. The moving region is the actual intersection of the
old exterior and the new interior. Both equalities follow from the
existing rectifiable seams, with no regularity of an auxiliary slit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)
    {U W V U' V' B P D E : Set ℂ}

theorem mixed_le_mixed (hu : B ⊆ U) (hw : P ⊆ W) :
    mixed hμ hR B P ≤ mixed hμ hR U W :=
  join_mono ((completed_local hμ hR).isotone hu)
    (represent_mono _ (Planar.diagonal_mono μ hw))

theorem mixed_add_open (ha : IsOpen U') (hb : IsOpen U) (he : IsOpen E)
    (hu : U ⊆ U') (hi : E ⊆ U') (hc : Narrow.CurveCover (U' \ (U ∪ E))) (W : Set ℂ) :
    mixed hμ hR U' W = join (mixed hμ hR U W) (planeNet (completedGround hμ hR).net E) := by
  rw [mixed,mixed,curve_join hμ hR ha hb he hu hi hc,join_assoc,
    join_comm _ (diagonal hμ hR W),← join_assoc]

theorem mixed_gain (h : PlanePartition U W V) (h' : PlanePartition U' W V') (hu : U ⊆ U') :
    mixed hμ hR U' W = join (mixed hμ hR U W)
      (planeNet (completedGround hμ hR).net (V ∩ U')) := by
  apply mixed_add_open hμ hR h'.left h.left (h.right.inter h'.left) hu inter_subset_right
  refine h.seam.mono ?_
  rintro z ⟨hz,hn⟩ ((hu|hw)|hv)
  · exact hn (.inl hu)
  · exact disjoint_left.mp h'.left_center hz hw
  exact hn (.inr ⟨hv,hz⟩)

theorem mixed_loss (h : PlanePartition U W V) (h' : PlanePartition U' W V') (hv : V' ⊆ V) :
    mixed hμ hR V W = join (mixed hμ hR V' W)
      (planeNet (completedGround hμ hR).net (V ∩ U')) := by
  rw [inter_comm V U']
  exact mixed_gain hμ hR h'.swap h.swap hv

theorem mixed_removable (h : PlanePartition B P D)
    (hd : mixed hμ hR B P = (mixed hμ hR D P).commutant)
    (hb : B.Nonempty) (ho : IsOpen E) (hn : E.Nonempty) (hi : E ⊆ D)
    (hc : Narrow.CurveCover (frontier E)) :
    Removable (vacuum R) (mixed hμ hR B P) (planeNet (completedGround hμ hR).net E) := by
  let M := planeNet (completedGround hμ hR).net
  have h₁ : Cyclic (M B) (vacuum R) := Notch.plane_cyclic (completedGround hμ hR) _ h.left hb
  have h₂ : Cyclic (M E) (vacuum R) := Notch.plane_cyclic (completedGround hμ hR) _ ho hn
  have ha : Apart (M (D \ closure E)) (M E) :=
    (completed_local hμ hR).locality
      (disjoint_left.mpr fun _ hz he => hz.2 (subset_closure he))
  have hp : Apart (diagonal hμ hR P) (M E) :=
    (mixed_local hμ hR h).mono (le_join_right _ _)
      (((completed_local hμ hR).isotone hi).trans (le_join_left _ _))
  refine Or.inr ⟨h₁.mono (le_join_left _ _),h₂,mixed hμ hR (D \ closure E) P,
    ha.join_left hp,?_⟩
  rw [hd,VonNeumannAlgebra.commutant_commutant,mixed,mixed,split_curve hμ hR h.right ho hi hc,
    join_assoc (planeNet (completedGround hμ hR).net E),
    join_comm (planeNet (completedGround hμ hR).net E)]

end UniqueCFT.GNS
end
