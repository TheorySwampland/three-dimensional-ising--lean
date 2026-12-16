module

public import UniqueCFT.Model.Loop.PoleBridge
public import UniqueCFT.Model.Loop.AxialPatch
import Mathlib.Tactic.Linarith

/-! A local contact decomposition after inversion gives the original
mixed patch directly. The hypotheses on the two quantum sides are
local inward cones, in opposite directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Geometry.Kelvin Entropy Entropy.Sweep Entropy.Pulse Entropy.Planar GNS.Spectrum
open Entropy.Sweep.Inner.Saturation Entropy.PulseWord.Algebra Narrow Set Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α w : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {U W V G E : Set ℂ} {q e c : ℂ} {l r d κ s : ℝ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem pole_patch (hp : PlanePartition U W V) (ho : IsOpen G)
    (hb : Bornology.IsBounded G) (hc : CurveCover (frontier G))
    (hq : (U ∩ G).Nonempty) (he : IsOpen E) (hi : E ⊆ V ∩ G)
    (hx : (GNS.mixed hμ hR (V ∪ (closure G)ᶜ) (W ∩ G)).commutant =
      GNS.mixed hμ hR (U ∩ G) (W ∩ G))
    (hz : c ∉ closure G)
    (ht : Curve.Bridge (AtRadius ν t (GNS.unitContact hμ hR)) w
      (punctured c (W ∩ G)) (punctured c (U ∩ G)) (punctured c E)
      (punctured c (closure G)ᶜ)) :
    GNS.LocalPatch hμ hR U W E := by
  have hsub : (U ∩ G) ∪ (W ∩ G) ∪ E ⊆ G :=
    union_subset (union_subset inter_subset_right inter_subset_right) (hi.trans inter_subset_right)
  have hw : Curve.Windows (U ∩ G) (W ∩ G) E :=
    ⟨hp.left.inter ho,hp.center.inter ho,he,hb.subset inter_subset_right,hb.subset inter_subset_right,
      hb.subset (hi.trans inter_subset_right),hp.left_center.mono inter_subset_left inter_subset_left,
      hp.left_right.mono inter_subset_left (hi.trans inter_subset_left),
      hp.center_right.mono inter_subset_left (hi.trans inter_subset_left)⟩
  exact GNS.localPatch_of_clip hμ hR hp ho hb hc hq hi hx
    (h.bridge_pole (hp.clip ho hc) hw (fun hh => hz (closure_mono hsub hh))
      isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun _ hz' hm => hz' (subset_closure (hsub hm))) hx ht)

theorem axial_patch (hp : PlanePartition U W V)
    (hu : InwardCone U q l κ e) (hv : InwardCone V q l κ (-e))
    (hq : q ∈ closure U) (hr : 0 < r) (hl : r ≤ l)
    (hd : 0 < d) (hd' : d ≤ r) (hk : d < κ * (r/2)) (hs : 2*r < s)
    (ho : IsOpen E) (hi : E ⊆ V ∩ ball q d)
    (ht : let G := axialTube q e r d
          let c := q - s • e
          Curve.Bridge (AtRadius ν t (GNS.unitContact hμ hR)) w
            (punctured c (W ∩ G)) (punctured c (U ∩ G)) (punctured c E)
            (punctured c (closure G)ᶜ)) :
    GNS.LocalPatch hμ hR U W E := by
  obtain ⟨_,hscale⟩ := h.scale
  have hz : q - s • e ∉ closure (axialTube q e r d) := by
    intro hh
    have hn := mem_closedBall.mp (closure_ball_subset_closedBall
      (closure_mono (axialTube.subset hu.unit) hh))
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,hu.unit,mul_one,
      Real.norm_eq_abs,abs_of_pos (by linarith : 0 < s)] at hn
    linarith
  exact h.pole_patch hp axialTube.open_set (axialTube.bounded q hu.unit r d)
    (axialTube.cover q hu.unit hr.le d) (GNS.axial_nonempty e hq hr.le hd) ho
    (hi.trans (inter_subset_inter Subset.rfl (axialTube.contains hr.le)))
    (GNS.mixed_axial hμ hR hscale hp hu hv hq hr hl hd hd' hk) hz ht

end UniqueCFT.FixedArmLimit
end
