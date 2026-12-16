module

public import UniqueCFT.Entropy.Pulse.ArmLateral
public import UniqueCFT.Entropy.Pulse.TubeFrame
import Mathlib.Tactic.Linarith

/-! The boundary of each exterior arm uses both rims on its own side
of the disk. The left arm reads the path backwards, including its two
lateral arcs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p r : Path} {b : Shape}
    {i : Rails (2*R) (duration h (l++p++r))}

def armBorder (R h τ k : ℝ) (side : Bool) (w : Path) : Set Point :=
  rim R side '' Icc (-R) R ∪
    sweepPoint R h τ k side w (duration h w) '' Icc (-R) R ∪
    ⋃ j : Bool, (fun t => sweepPoint R h τ k side w t (orient j R)) '' Icc 0 (duration h w)

private theorem left_edge_time (s : Speed R h τ k) (l p r : Path) (j : Bool)
    {t : ℝ} (ht : t ∈ Icc 0 (duration h l.reverse)) :
    transport h τ k l (sweepPoint R h τ k false l.reverse t (orient j R)) =
      sweepPoint R h τ k true (l++p++r) (duration h l - t) (orient j R) := by
  have hu : orient j R ∈ ({-R,R} : Set ℝ) := by cases j <;> simp
  have ha : duration h l - t ≤ duration h l := sub_le_self _ ht.1
  rw [List.append_assoc, s.sweep_prefix _ _ _ ha]
  exact reverse_edge_point l hu t

private theorem right_edge_time (s : Speed R h τ k) (l p r : Path) (j : Bool)
    {t : ℝ} (ht : 0 ≤ t) :
    transport h τ k (l++p) (sweepPoint R h τ k true r t (orient j R)) =
      sweepPoint R h τ k true (l++p++r) (duration h (l++p) + t) (orient j R) :=
  (s.sweep_suffix _ _ _ ht _).symm

theorem Placed.left_border_eq (ha : Placed s l p r b i) (hb : Outward s p b) :
    (leftArmPiece h τ k l i).border = transport h τ k l '' armBorder R h τ k false l.reverse := by
  rw [RailPiece.border,armBorder,image_union,image_union,image_iUnion]
  refine congrArg₂ (· ∪ ·) ?_ (iUnion_congr fun j => ?_)
  · rw [union_comm (transport h τ k l '' _),image_image,image_image]
    refine congrArg₂ (· ∪ ·) (congrArg (· '' Icc (-R) R) (funext fun u => ?_)) rfl
    change rim R false u =
      pathFrame h τ k true l (sweepPoint R h τ k false l.reverse (duration h l.reverse) u)
    rw [s.sweep_finish,pathFrame_left,Homeomorph.apply_symm_apply]
  rw [ha.left_arm_side hb, image_image]
  ext z
  constructor
  · rintro ⟨a,ha,rfl⟩
    have ht : duration h l - a ∈ Icc 0 (duration h l.reverse) := by
      rw [duration_reverse]
      exact ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
    exact ⟨_,ht,(left_edge_time s l p r j ht).trans (by rw [sub_sub_cancel])⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨duration h l-t,?_,(left_edge_time s l p r j ht).symm⟩
    rw [duration_reverse] at ht
    exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

theorem Placed.right_border_eq (ha : Placed s l p r b i) (hb : Outward s p b)
    (hw : Path.Straight (l++p++r)) :
    (rightArmPiece h τ k (l++p) i).border =
      transport h τ k (l++p) '' armBorder R h τ k true r := by
  rw [RailPiece.border,armBorder,image_union,image_union,image_iUnion]
  refine congrArg₂ (· ∪ ·) ?_ (iUnion_congr fun j => ?_)
  · rw [image_image,image_image]
    refine congrArg₂ (· ∪ ·) rfl (congrArg (· '' Icc (-R) R) (funext fun u => ?_))
    change cap R true (duration h (l++p++r)) 0 0 u =
      transport h τ k (l++p) (sweepPoint R h τ k true r (duration h r) u)
    rw [s.sweep_finish,pathFrame_right,← transport_append,← pathFrame_right,
      ← s.sweep_finish]
    obtain ⟨ht,hu⟩ := s.ends hw (a := duration h (l++p++r)) (fun h => (lt_irrefl _) h.2)
    rw [sweepPoint,ht,hu]
  rw [ha.right_arm_side hb hw,image_image]
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [duration_append h (l++p) r] at ht
    have he : 0 ≤ t-duration h (l++p) := sub_nonneg.mpr ht.1
    exact ⟨_,⟨he,by linarith only [ht.2]⟩,
      (right_edge_time s l p r j he).trans (by rw [add_sub_cancel])⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨duration h (l++p) + a,?_,(right_edge_time s l p r j ha.1).symm⟩
    rw [duration_append h (l++p) r]
    exact ⟨le_add_of_nonneg_right ha.1,add_le_add_right ha.2 _⟩

end UniqueCFT.Entropy.Pulse.Variation
end
