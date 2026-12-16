module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Fill
public import UniqueCFT.Model.Loop.Fill
public import UniqueCFT.Model.Loop.Contract

/-! Disk exactness for the two inward conditioning windows that do
not include the long wing. The only omissions in their strictly
contracting fillings are a circle and part of the apron frontier. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set Metric Entropy Entropy.Sweep Entropy.Pulse Entropy.Sweep.Anchor
open Entropy.Sweep.Splice Entropy.Sweep.Splice.Inward GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Entropy.Sweep.Splice.Inward.Track
variable (p : Track)

theorem center_body : p.center ⊆ p.body :=
  union_subset subset_union_left (inter_subset_right.trans subset_union_right)

theorem body_seam : Narrow.CurveCover (p.body \ p.center) := by
  apply (Narrow.CurveCover.sphere (pole p.r) p.r).mono
  rintro z ⟨hz,hh⟩
  exact Classical.byContradiction fun hn => hh (p.apron_center (hz.resolve_left fun h => hh (.inl h)) hn)

theorem right_filled : p.center ∪ p.addition false ⊆ p.filled :=
  union_subset_union p.center_body (fun _ hz => p.stream_cap hz.1)

theorem filled_seam : Narrow.CurveCover (p.filled \ (p.center ∪ p.addition false)) := by
  apply ((Narrow.CurveCover.sphere (pole p.r) p.r).union (apron_cover p.s p.d)).mono
  rintro z ⟨hz,hh⟩
  have ha : z ∉ p.center := fun h => hh (.inl h)
  have hb : z ∉ right p.r p.b p.s p.d := fun h => hh (.inr h)
  refine or_iff_not_imp_left.mpr fun he => ?_
  have he' : dist z (pole p.r) ≠ p.r := mt mem_sphere.mpr he
  have hd : p.r < dist z (pole p.r) :=
    lt_of_le_of_ne (le_of_not_gt fun h => ha (.inl h)) he'.symm
  have hi : z ∉ apron p.s p.d := fun h => ha (p.apron_center h he)
  have hc : z ∈ p.cap :=
    hz.resolve_left fun h => hi (h.resolve_left fun hx => ha (.inl hx))
  exact ⟨Classical.byContradiction fun hn => hb ⟨p.cap_stream hc hd,hn⟩,fun h => hi (interior_subset h)⟩

end Entropy.Sweep.Splice.Inward.Track

variable {ν : CriticalState} {q : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν q a μ}
    {hR : IsWightmanReconstruction μ R}

theorem FixedArmLimit.inward_center (h : FixedArmLimit hμ hR α t) (p : Track) :
    Curve.Exact (planeNet (completedGround hμ hR).net) p.center ∧
    Curve.Exact (planeNet (completedGround hμ hR).net) (p.center ∪ p.addition false) := by
  have hw := placed p.rad p.b p.s p.d p.L
  exact ⟨GNS.exact_fill hμ hR hw.base p.body_open p.center_body
      (h.exact_inset p.body_open p.body_bound ⟨_,p.body_point⟩ p.body_inset) p.body_seam,
    GNS.exact_fill hμ hR (hw.base.union hw.left) (p.body_open.union p.cap_open)
      p.right_filled (h.exact_inset (p.body_open.union p.cap_open)
        (p.body_bound.union (isBounded_ball.subset p.cap_bound)) ⟨_,.inl p.body_point⟩
        p.filled_inset) p.filled_seam⟩

end UniqueCFT
end
