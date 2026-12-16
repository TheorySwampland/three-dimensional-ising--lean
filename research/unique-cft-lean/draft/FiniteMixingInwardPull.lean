module

public import UniqueCFT.Model.Loop.Splice.Inward.Channel
import Mathlib.Tactic.Linarith

/-! Pull the punctured comparison back from the normal frame.
All four containing regions may have different outer boundaries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Set Metric Curve Pulse GNS.Spectrum Geometry.Wedge
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {q : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α c : ℝ} {hμ : IsSubsequentialScalingLimit ν q a μ}
    {hR : IsWightmanReconstruction μ R} (p : Track)

def normalFrame : ℂ ≃ₜ ℂ :=
  (Homeomorph.subRight (pole p.r)).trans (rotation p.axis).toHomeomorph

theorem normal_hole : p.normalFrame ⁻¹' slot p.r p.ρ = p.hole := by
  ext z
  change (dist (p.place z) 0 ≤ p.r-p.ρ ∧ ¬ dist (p.place z) (Complex.mk 0 (p.r-p.ρ)) < p.ρ) ↔
    (dist z (pole p.r) ≤ p.r-p.ρ ∧ ¬ dist (p.localFrame z) 0 < p.ρ)
  rw [dist_zero_right,p.place_norm,dist_zero_right,p.frame_eq,dist_eq_norm (p.place z)]

theorem normal_covariant (h : FixedArmLimit hμ hR α t) :
    ∃ u : Motion (GNS.space R), ∀ D : Set ℂ, IsOpen D →
      planeNet (completedGround hμ hR).net (p.normalFrame ⁻¹' D) =
        conjugate u (planeNet (completedGround hμ hR).net D) := by
  obtain ⟨_,hs⟩ := h.scale
  obtain ⟨u,_,hu⟩ := GNS.mixed_similarity hμ hR hs p.axis (rotation p.axis (pole p.r))
    (show (0:ℝ) < 1 from zero_lt_one)
  refine ⟨u,fun D hd => ?_⟩
  have he : (fun z => rotation p.axis ((1:ℝ) • z) - rotation p.axis (pole p.r)) =
      ⇑p.normalFrame := by
    funext z
    change _ = rotation p.axis (z-pole p.r)
    rw [one_smul,map_sub]
  rw [← he]
  exact (hu _).1 hd

theorem prepared (h : FixedArmLimit hμ hR α t) (hc : 0 < c)
    (hp : Prepared (planeNet (completedGround hμ hR).net) p.r c p.ρ) :
    Exact (planeNet (completedGround hμ hR).net) (interior p.hole) ∧
    ∀ D, IsOpen D → Bornology.IsBounded D → disk p.r ⊆ D →
      Exact (planeNet (completedGround hμ hR).net) D →
      Exact (planeNet (completedGround hμ hR).net) (D \ closure (interior p.hole)) := by
  obtain ⟨u,hu⟩ := p.normal_covariant h
  rw [← p.normal_hole]
  constructor
  · rw [← p.normalFrame.preimage_interior]
    exact (GNS.frame_exact_iff hu isOpen_interior).mpr hp.1
  intro D ho hb hi hd
  refine hp.2.frame (show Isometry p.normalFrame from p.place_isometry) hu ho hb (Subset.trans ?_ hi) hd
  intro z hz
  have hh : dist (p.place z) 0 < p.r-c/8 := hz
  rw [dist_zero_right,p.place_norm] at hh
  exact hh.trans (by linarith only [hc])

theorem opened (h : FixedArmLimit hμ hR α t) (hc : 0 < c)
    (hp : Prepared (planeNet (completedGround hμ hR).net) p.r c p.ρ)
    (he : ExactUnions (planeNet (completedGround hμ hR).net)
      p.center (p.addition false) (p.addition true)) :
    ExactUnions (planeNet (completedGround hμ hR).net)
      (p.center \ closure (interior p.hole)) (p.addition false) (p.addition true) := by
  obtain ⟨_,hd⟩ := p.prepared h hc hp
  have hw : Windows p.center (p.addition false) (p.addition true) := placed p.rad _ _ _ _
  have hi : disk p.r ⊆ p.center := subset_union_left
  have hx : closure (interior p.hole) ⊆ p.center :=
    (closure_minimal (interior_subset.trans sdiff_subset) isClosed_closedBall).trans
      ((closedBall_subset_ball (sub_lt_self _ p.size)).trans hi)
  have hj {E A : Set ℂ} (ha : Disjoint p.center E) :
      A \ closure (interior p.hole) ∪ E = (A ∪ E) \ closure (interior p.hole) := by
    apply Subset.antisymm
    · exact union_subset (sdiff_subset_sdiff_left subset_union_left)
        (fun _ hz => ⟨.inr hz,fun hh => disjoint_left.mp ha (hx hh) hz⟩)
    rintro z ⟨hz,hn⟩
    exact hz.elim (fun h => .inl ⟨h,hn⟩) Or.inr
  refine ⟨hd _ hw.base hw.base_bound hi he.base,?_,?_,?_⟩
  · rw [hj hw.base_left]
    exact hd _ (hw.base.union hw.left) (hw.base_bound.union hw.left_bound)
      (hi.trans subset_union_left) he.left
  · rw [hj hw.base_right]
    exact hd _ (hw.base.union hw.right) (hw.base_bound.union hw.right_bound)
      (hi.trans subset_union_left) he.right
  rw [hj hw.base_left,hj hw.base_right]
  exact hd _ ((hw.base.union hw.left).union hw.right) ((hw.base_bound.union hw.left_bound).union
    hw.right_bound) (hi.trans (subset_union_left.trans subset_union_left)) he.full

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
