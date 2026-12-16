module

public import UniqueCFT.Lattice.Curve.CrossingSet
public import UniqueCFT.Lattice.Curve.CrossingSign
public import UniqueCFT.Lattice.Curve.StraightSeparator

/-! The actual separator after inversion, with all boundedness and
disjointness statements used by the finite contact decomposition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.RelativeData

open Set Metric Geometry.Kelvin Narrow

variable {U W V : Set ℂ} {q e : ℂ} {l κ b K ρ : ℝ}
    (h : RelativeData U W V q e l κ b K ρ) (g : CrossingScale l κ b K ρ)

include h

theorem separator :
    Nonempty (Curve.Separator (g.inside q e W) (g.inside q e U)
      (g.probeSet q e V) (g.outside q e)) := by
  let X := g.crossings U V q e
  let : Finite X := (g.finite h).to_subtype
  let pts (p : X) := g.cut q e p.val
  have hi : Function.Injective pts := (g.cut_injective q e).comp Subtype.val_injective
  obtain ⟨Γ,hΓ,hh⟩ := g.crossing_set h
  refine separator_of_frontier (g.reading_continuous q h.into.unit)
    (fun _ hz => g.reading_positive h.into.unit hz) (fun _ hz => g.reading_negative h.into.unit hz)
    hΓ hi (fun i => g.crossing_clear h i.property) (fun i => g.crossing_sign h i.property) ?_
  intro z hz he
  rcases hh z hz he with ht|⟨p,hp,he'⟩
  · exact .inl ht
  exact .inr ⟨⟨p,hp⟩,he'⟩

theorem windows :
    Windows (g.inside q e U) (g.inside q e W) (g.probeSet q e V) ∧
    Disjoint (g.outside q e) (g.inside q e U ∪ g.inside q e W ∪ g.probeSet q e V) := by
  let G := g.region q e
  have hb : Bornology.IsBounded G := axialTube.bounded q h.into.unit g.r g.d
  have ho : IsOpen G := axialTube.open_set
  have hw : Windows (U ∩ G) (W ∩ G) (V ∩ ball q ρ) :=
    ⟨h.partition.left.inter ho,h.partition.center.inter ho,h.partition.right.inter isOpen_ball,
      hb.subset inter_subset_right,hb.subset inter_subset_right,isBounded_ball.subset inter_subset_right,
      h.partition.left_center.mono inter_subset_left inter_subset_left,
      h.partition.left_right.mono inter_subset_left inter_subset_left,
      h.partition.center_right.mono inter_subset_left inter_subset_left⟩
  have hs : U ∩ G ∪ W ∩ G ∪ V ∩ ball q ρ ⊆ G :=
    union_subset (union_subset inter_subset_right inter_subset_right)
      (inter_subset_right.trans ((ball_subset_ball g.height).trans
        (axialTube.contains g.radius.le)))
  have hd : Disjoint (closure G)ᶜ (U ∩ G ∪ W ∩ G ∪ V ∩ ball q ρ) :=
    disjoint_left.mpr fun _ hz he => hz (subset_closure (hs he))
  have ht := punctured_disjoint (g.center q e) hd
  rw [punctured_union,punctured_union] at ht
  exact ⟨punctured_windows hw (fun hx => g.point_bound q h.into.unit (closure_mono hs hx)),ht⟩

end UniqueCFT.Entropy.Sweep.Curve.RelativeData
end
