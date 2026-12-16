module

public import UniqueCFT.Lattice.Loop.ContactReverseBoundary
public import UniqueCFT.Lattice.Loop.ContactReverseEnd
public import UniqueCFT.Entropy.Curve.Inset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! A disk together with either rectangular arm is contractible
about the center once its circular seam is filled. A point of the
closed arm on the diameter contracts into the disk itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse

open Set Metric Curve Filter Narrow
open scoped Topology

variable {m L ρ r t : ℝ} {o i b : Bool} {z c : ℂ}

def center (m L ρ r : ℝ) (o b : Bool) :=
  (rotation (rayFrame m (face o b))).symm (Complex.mk 0 (level L ρ b-r))

def rectangle (m L ρ r : ℝ) (o b i : Bool) :=
  {z | 0 < orient i (side m z) ∧ orient i (side m z) < 3*r ∧
    |(localFrame m L ρ r o b z).im| < r}

def filled (m L ρ r : ℝ) (o b i : Bool) :=
  base m L ρ r o b ∪ rectangle m L ρ r o b i

theorem base_eq (m L ρ r : ℝ) (o b : Bool) :
    base m L ρ r o b = ball (center m L ρ r o b) r := frame_disk _ _ _

theorem mem_piece : z ∈ piece m L ρ r o b i ↔
    z ∈ rectangle m L ρ r o b i ∧ r < ‖localFrame m L ρ r o b z‖ := by
  rw [piece,rectangle,mem_ofPred_eq,mem_ofPred_eq,localFrame,
    (outerFrame_coord _ _ _ _ _).2,level_eq]
  exact and_assoc.symm.trans (by simp only [and_assoc])

theorem rectangle_open (m L ρ r : ℝ) (o b i : Bool) :
    IsOpen (rectangle m L ρ r o b i) := by
  have hx := ((lines_side m).sign i).cont
  have hy := (Complex.continuous_im.comp (frame_cont m L ρ r o b)).abs
  exact (isOpen_lt continuous_const hx).inter
    ((isOpen_lt hx continuous_const).inter (isOpen_lt hy continuous_const))

theorem piece_open (m L ρ r : ℝ) (o b i : Bool) : IsOpen (piece m L ρ r o b i) := by
  have he : piece m L ρ r o b i =
      rectangle m L ρ r o b i ∩ {z | r < ‖localFrame m L ρ r o b z‖} :=
    Set.ext fun _ => mem_piece
  rw [he]
  exact (rectangle_open _ _ _ _ _ _ _).inter
    (isOpen_lt continuous_const (frame_cont _ _ _ _ _ _).norm)

theorem filled_open (m L ρ r : ℝ) (o b i : Bool) : IsOpen (filled m L ρ r o b i) :=
  (base_open _ _ _ _ _ _).union (rectangle_open _ _ _ _ _ _ _)

theorem to_filled :
    base m L ρ r o b ∪ piece m L ρ r o b i ⊆ filled m L ρ r o b i :=
  union_subset_union Subset.rfl (fun _ hz => (mem_piece.mp hz).1)

theorem filled_diff (hz : z ∈ filled m L ρ r o b i)
    (ha : z ∉ base m L ρ r o b ∪ piece m L ρ r o b i) : z ∈ rim m L ρ r o := by
  have hr := hz.resolve_left (fun h => ha (Or.inl h))
  refine mem_rim (b := b) (le_antisymm ?_ ?_)
  · exact le_of_not_gt fun h => ha (Or.inr (mem_piece.mpr ⟨hr,h⟩))
  exact le_of_not_gt fun h => ha (Or.inl (mem_base.mpr h))

theorem filled_bounded (m L ρ r : ℝ) (o b i : Bool) :
    Bornology.IsBounded (filled m L ρ r o b i) := by
  rw [filled,base_eq]
  refine isBounded_ball.union ?_
  have hi : Isometry (localFrame m L ρ r o b) := frame_isometry _ _
  apply (hi.antilipschitzWith.isBounded_preimage (isBounded_ball (x := (0:ℂ)) (r := 4*r))).subset
  intro z hz
  rw [mem_preimage,mem_ball,dist_zero_right]
  have hx : |(localFrame m L ρ r o b z).re| < 3*r := by
    rw [localFrame,(outerFrame_coord _ _ _ _ _).1,abs_orient,coord_abs hz.1]
    exact hz.2.1
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    ((add_lt_add hx hz.2.2).trans_eq (by ring))

theorem frame_center (m L ρ r : ℝ) (o b : Bool) :
    localFrame m L ρ r o b (center m L ρ r o b) = 0 := by
  simp only [center,localFrame,outerFrame,frame,LinearIsometryEquiv.apply_symm_apply,sub_self]

theorem scale_frame (m L ρ r t : ℝ) (o b : Bool) (z : ℂ) :
    localFrame m L ρ r o b (t • z - (t-1) • center m L ρ r o b) =
      t • localFrame m L ρ r o b z := by
  rw [localFrame,outerFrame,frame,frame,map_sub,map_smul,map_smul,
    center,LinearIsometryEquiv.apply_symm_apply,sub_smul,one_smul,smul_sub]
  abel

theorem scale_side (m L ρ r t : ℝ) (o b i : Bool) (z : ℂ) :
    orient i (side m (t • z - (t-1) • center m L ρ r o b)) =
      t * orient i (side m z) := by
  have he := congrArg Complex.re (scale_frame m L ρ r t o b z)
  rw [Complex.smul_re,smul_eq_mul,localFrame,(outerFrame_coord _ _ _ _ _).1,
    (outerFrame_coord _ _ _ _ _).1] at he
  cases hh : face o b <;> rw [hh] at he <;> cases i <;>
    simp only [orient,ite_true,Bool.false_eq_true,ite_false] at he ⊢ <;> linarith only [he]

theorem rectangle_closure (hz : z ∈ closure (rectangle m L ρ r o b i)) :
    0 ≤ orient i (side m z) ∧ orient i (side m z) ≤ 3*r ∧
      |(localFrame m L ρ r o b z).im| ≤ r := by
  have hx := ((lines_side m).sign i).cont
  have hy := (Complex.continuous_im.comp (frame_cont m L ρ r o b)).abs
  exact closure_minimal (s := rectangle m L ρ r o b i)
    (t := {z | 0 ≤ orient i (side m z) ∧ orient i (side m z) ≤ 3*r ∧
      |(localFrame m L ρ r o b z).im| ≤ r})
    (fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩)
    ((isClosed_le continuous_const hx).inter ((isClosed_le hx continuous_const).inter
      (isClosed_le hy continuous_const))) hz

theorem rectangle_scale (hr : 0 < r) (hp : 0 < t) (ht : t < 1)
    (hz : z ∈ closure (rectangle m L ρ r o b i)) :
    t • z - (t-1) • center m L ρ r o b ∈ filled m L ρ r o b i := by
  obtain ⟨hx,hu,hv⟩ := rectangle_closure hz
  have hi : |(localFrame m L ρ r o b (t • z - (t-1) • center m L ρ r o b)).im| < r := by
    rw [scale_frame,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hv hp.le).trans_lt (mul_lt_of_lt_one_left hr ht)
  rcases hx.eq_or_lt with hh|hh
  · left
    rw [mem_base]
    have he : side m z = 0 := by
      rw [← abs_eq_zero,← abs_orient i,← hh,abs_zero]
    have hs : (localFrame m L ρ r o b (t • z - (t-1) • center m L ρ r o b)).re = 0 := by
      rw [scale_frame,Complex.smul_re,localFrame,(outerFrame_coord _ _ _ _ _).1,he]
      cases face o b <;> simp [orient]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rwa [hs,abs_zero,zero_add]
  right
  refine ⟨?_,?_,hi⟩
  · rw [scale_side]
    exact mul_pos hp hh
  rw [scale_side]
  exact (mul_le_mul_of_nonneg_left hu hp.le).trans_lt
    (mul_lt_of_lt_one_left (by positivity) ht)

theorem filled_inset (m L ρ : ℝ) (o b i : Bool) (hr : 0 < r) :
    Inset (filled m L ρ r o b i) (center m L ρ r o b) := by
  have hb : Inset (base m L ρ r o b) (center m L ρ r o b) := by rw [base_eq]; exact Inset.disk hr
  filter_upwards [hb,show ∀ᶠ s : ℝ in 𝓝[<] 1, s < 1 from self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with t ht hs hp z hz
  rw [filled,closure_union] at hz
  exact hz.elim (fun h => Or.inl (ht z h)) (rectangle_scale hr hp hs)

theorem inset_union {A B : Set ℂ} (ha : Inset A c) (hb : Inset B c) : Inset (A ∪ B) c := by
  filter_upwards [ha,hb] with s h₁ h₂ z hz
  rw [closure_union] at hz
  exact hz.imp (h₁ z) (h₂ z)

end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse
end
