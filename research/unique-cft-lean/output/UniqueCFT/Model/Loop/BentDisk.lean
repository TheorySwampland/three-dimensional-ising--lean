module

public import UniqueCFT.Model.Loop.Group
public import UniqueCFT.Model.Loop.MixedMotion
public import UniqueCFT.Model.Loop.Frame
public import UniqueCFT.Lattice.Curve.Split
public import UniqueCFT.Lattice.Roll.BentDisk

/-! Turning and exchanging the two physical wings transports all
four duality identities and the exact conditional information limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Geometry.Wedge Geometry.Roll Geometry.Collar.Band Entropy Entropy.Sweep Entropy.Pulse
open Entropy.PulseWord.Algebra GNS.Spectrum Narrow Set Metric Real
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α η ρ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {U V B : Set ℂ}

theorem Entropy.Sweep.Curve.ExactUnions.swap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} (h : Curve.ExactUnions M B U V) :
    Curve.ExactUnions M B V U := by
  refine ⟨h.base,h.right,h.left,?_⟩
  rw [union_assoc,union_comm V U,← union_assoc]
  exact h.full

namespace FixedArmLimit

variable (h : FixedArmLimit hμ hR α t)
include h

theorem turn_exact (ho : IsOpen U) (he : Curve.Exact (planeNet (completedGround hμ hR).net) U) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (turn U) := by
  obtain ⟨_,hs⟩ := h.scale
  obtain ⟨u,_,hm⟩ := GNS.mixed_similarity hμ hR hs (-1) 0 (zero_lt_one : (0:ℝ) < 1)
  have ht : (fun z => rotation (-1) ((1:ℝ) • z) - 0) = fun z : ℂ => -z := by
    funext z
    simp [rotation_apply]
  rw [ht] at hm
  let f : ℂ ≃ₜ ℂ := ⟨⟨fun z => -z,fun z => -z,neg_neg,neg_neg⟩,
    continuous_id.neg,continuous_id.neg⟩
  have hc : (fun z : ℂ => -z) ⁻¹' closure U = closure (turn U) := f.preimage_closure U
  rw [Curve.Exact,← hc,← preimage_compl,turn,(hm _).1 isClosed_closure.isOpen_compl,
    (hm _).1 ho,conjugate_commutant]
  exact conjugate_mono u he

theorem turn_corners (hw : Curve.Windows (ball 0 1) U V)
    (he : Curve.ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 1) U V) :
    Curve.ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 1) (turn U) (turn V) := by
  have ht (A B : Set ℂ) : turn (A ∪ B) = turn A ∪ turn B := preimage_union
  refine ⟨he.base,?_,?_,?_⟩
  · simpa only [ht,turn_disk] using h.turn_exact (hw.base.union hw.left) he.left
  · simpa only [ht,turn_disk] using h.turn_exact (hw.base.union hw.right) he.right
  simpa only [ht,turn_disk] using h.turn_exact ((hw.base.union hw.left).union hw.right) he.full

theorem bent_transfer (p : Twin η ρ U V) (hη : η ≠ 0)
    (hu : IsOpen U) (hv : IsOpen V) (cu : CurveCover (frontier U)) (cv : CurveCover (frontier V))
    (he : Curve.ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 1) U V)
    (ht : ∀ {s u : ℝ} {A B : Set ℂ}, Sector s u → 0 < ρ → AcrossDisk 1 s u ρ A B →
      Curve.Windows (ball 0 1) A B → CurveCover (frontier A) → CurveCover (frontier B) →
      Curve.ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 1) A B →
      Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net) (ball 0 1) A B) :
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ball 0 1) U V := by
  have hw := p.windows hu hv
  have hΩ := (GNS.vacuum_information R).unit
  rcases lt_or_gt_of_ne hη with hs|hs
  · obtain ⟨hg,ha⟩ := p.across_swap hs
    exact (ht hg p.pos ha hw.symm cv cu he.swap).symm hΩ (GNS.completed_local hμ hR) hw.symm
  obtain ⟨hg,ha⟩ := p.across_turn hs
  have hw' := turn_windows hw
  have hh := ht hg p.pos ha hw' (turn_cover cu) (turn_cover cv) (h.turn_corners hw he)
  have hh' := hh.frame (planeEntropy_translation ν) (fun _ => exp_pos _) hΩ
    (GNS.completed_rigid hμ hR) hw' (-1) 0
  rw [turn_frame] at hh'
  change Curve.Transfers _ _ _ _ (turn (ball 0 1)) (turn (turn U)) (turn (turn V)) at hh'
  rwa [turn_disk,turn_twice,turn_twice] at hh'

end FixedArmLimit
end UniqueCFT
end
