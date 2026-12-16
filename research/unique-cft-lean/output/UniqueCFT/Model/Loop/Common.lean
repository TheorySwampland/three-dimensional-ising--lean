module

public import UniqueCFT.Model.Loop.CommonUpper
public import UniqueCFT.Model.Loop.ClassicalLower
public import UniqueCFT.Lattice.Curve.CommonLimit

/-! A common measured record may abut both endpoints. Split it away
from the endpoints, transfer the two separated pairs of records, and
then send the cost of the discarded strip to zero. A measured second
endpoint needs no duality assumption of its own. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Narrow Real Set

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {A P Y : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem classical_transfer (hw : Curve.Windows P A Y) (hp : CurveCover (frontier P))
    (ha : CurveCover (frontier A)) (hy : CurveCover (frontier Y))
    (hd : Disjoint (closure A) (closure Y))
    (heA : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A P) :
    Curve.Converges (fun n => Curve.readReading (Pinned.regionProfile (planeLaw ν))
      (exp (t n)) P A Y) (chargeAt (GNS.vacuum R) (GNS.diagonal hμ hR P)
        (join (GNS.diagonal hμ hR P) (GNS.diagonal hμ hR Y))
        (planeNet (completedGround hμ hR).net A)) := by
  have hm := GNS.completed_local hμ hR
  have hm' : Monotone (GNS.diagonal hμ hR) :=
    fun _ _ hi => Planar.represent_mono _ (Planar.diagonal_mono μ hi)
  have hp' := (hm.locality hw.base_left).mono (GNS.diagonal_le hμ hR hw.base hp) le_rfl
  have hy' := (hm.locality hw.gap.symm).mono (GNS.diagonal_le hμ hR hw.right hy) le_rfl
  refine Curve.transfer_of_separated ν (tendsto_exp_atTop.comp h.late) (GNS.vacuum_information R).unit
    hm' hw hp ha hy hd
    (f := fun Q n => Curve.readReading (Pinned.regionProfile (planeLaw ν)) (exp (t n)) Q A Y)
    (hp'.join_left hy') (h.classical_lower hw hp hy) (fun _ _ _ he => he.classical) ?_ ?_
  · intro Q ho hc hi
    exact h.read_subset_lower hw.base hw.base_bound hp ho (hw.base_bound.subset hi) hc
      hw.left hw.left_bound hi hw.base_left
  intro L W ol ow cl cw il iw hs hg _
  exact h.classical_upper hw ha hy ol ow cl cw il iw hs
    (h.mixedExact_shrink hw ol ha hp cl il hg heA)

theorem common_transfer (hw : Curve.Windows P A Y) (hp : CurveCover (frontier P))
    (ha : CurveCover (frontier A)) (hy : CurveCover (frontier Y))
    (hd : Disjoint (closure A) (closure Y))
    (heA : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A P)
    (heY : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) Y P) :
    Curve.CommonTransfer (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) P A Y := by
  have hm := GNS.completed_local hμ hR
  have hm' : Monotone (GNS.diagonal hμ hR) :=
    fun _ _ hi => Planar.represent_mono _ (Planar.diagonal_mono μ hi)
  have hp' := (hm.locality hw.base_left).mono (GNS.diagonal_le hμ hR hw.base hp) le_rfl
  have hy' := hm.locality hw.gap.symm
  have hq := h.record_lower hw hp (h.upper_record hw.base hw.base_bound hp)
  rw [GNS.mixed,join_comm] at hq
  refine Curve.common_of_separated ν (tendsto_exp_atTop.comp h.late) (GNS.vacuum_information R).unit
    hm' hw hp ha hy hd (hp'.join_left hy')
    (hp'.join_left (hy'.mono (GNS.diagonal_le hμ hR hw.right hy) le_rfl)) hq
    (h.classical_lower hw hp hy) ?_ ?_
  · intro Q ho hc hi
    exact h.read_subset_lower hw.base hw.base_bound hp ho (hw.base_bound.subset hi) hc
      hw.left hw.left_bound hi hw.base_left
  intro L W ol ow cl cw il iw hs hg hg'
  exact h.common_upper hw ha hy ol ow cl cw il iw hs
    (h.mixedExact_shrink hw ol ha hp cl il hg heA)
    (h.mixedExact_shrink hw.symm ow hy hp cw iw hg' heY)

end UniqueCFT.FixedArmLimit
end
