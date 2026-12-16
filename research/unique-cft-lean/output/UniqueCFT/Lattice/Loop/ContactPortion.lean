module

public import UniqueCFT.Lattice.Curve.Flex
public import UniqueCFT.Lattice.Curve.State
public import UniqueCFT.Lattice.Curve.RegionGroup
import Mathlib.Tactic.Linarith

/-!
Weak and strict inequalities for the portions of a transverse cut.
They refer to the original coordinate, before the change of the two
levels. Only the weak inequalities are required at closed source sets.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

open Set

variable {s : State} {p : LineCut} {a b x a' b' x' : ℝ} {i : Bool} {z : ℂ} {j : Portion}

def Portion.broad (j : Portion) (a b x : ℝ) : Prop :=
  0 ≤ x ∧ match j with
  | .empty => False
  | .near => x ≤ a
  | .far => b ≤ x
  | .rest => x ≤ a ∨ b ≤ x
  | .wing | .joined => True

def Portion.strict (j : Portion) (a b x : ℝ) : Prop :=
  0 < x ∧ match j with
  | .empty => False
  | .near => x < a
  | .far => b < x
  | .rest => x < a ∨ b < x
  | .wing | .joined => True

theorem Portion.broad.strict (h : j.broad a b x) (hx : 0 < x')
    (hl : x ≤ a → x' < a') (hu : b ≤ x → b' < x') : j.strict a' b' x' := by
  obtain ⟨_,h⟩ := h
  refine ⟨hx,?_⟩
  cases j
  · exact h
  · exact hl h
  · exact hu h
  · exact Or.imp hl hu h
  · exact trivial
  exact trivial

theorem Portion.closed (j : Portion) (p : LineCut) (i : Bool) (a b : ℝ) :
    IsClosed {z | j.broad a b (p.coord i z)} := by
  have he := p.continuous_coord i
  have hp : IsClosed {z | 0 ≤ p.coord i z} := isClosed_le continuous_const he
  have hl : IsClosed {z | p.coord i z ≤ a} := isClosed_le he continuous_const
  have hu : IsClosed {z | b ≤ p.coord i z} := isClosed_le continuous_const he
  cases j
  · simp [broad]
  · exact hp.inter hl
  · exact hp.inter hu
  · exact hp.inter (hl.union hu)
  · simpa [broad] using hp
  simpa [broad] using hp

theorem Portion.opened (j : Portion) (p : LineCut) (i : Bool) (a b : ℝ) :
    IsOpen {z | j.strict a b (p.coord i z)} := by
  have he := p.continuous_coord i
  have hp : IsOpen {z | 0 < p.coord i z} := isOpen_lt continuous_const he
  have hl : IsOpen {z | p.coord i z < a} := isOpen_lt he continuous_const
  have hu : IsOpen {z | b < p.coord i z} := isOpen_lt continuous_const he
  cases j
  · simp [strict]
  · exact hp.inter hl
  · exact hp.inter hu
  · exact hp.inter (hl.union hu)
  · simpa [strict] using hp
  simpa [strict] using hp

namespace Bend

variable (h : p.Bend a b)

theorem inner_wing (i : Bool) : (p.flex h).gate.inner.wing i = interior (p.wing i) :=
  congrArg interior (flex_wing h i)

theorem inner_keep (i : Bool) : (p.flex h).gate.inner.keep i =
    interior {z ∈ p.wing i | p.coord i z ≤ b} :=
  congrArg interior (flex_keep h i)

theorem inner_cut (i : Bool) : (p.flex h).gate.inner.cut i =
    interior {z ∈ p.wing i | a ≤ p.coord i z ∧ p.coord i z ≤ b} :=
  congrArg interior (flex_cut h i)

theorem keep_wing (hz : z ∈ (p.flex h).gate.inner.keep i) :
    z ∈ interior (p.wing i) := by
  rw [h.inner_keep] at hz
  exact interior_mono (show {w ∈ p.wing i | p.coord i w ≤ b} ⊆ p.wing i from
    fun _ he => he.1) hz

theorem cut_wing (hz : z ∈ (p.flex h).gate.inner.cut i) :
    z ∈ interior (p.wing i) := by
  rw [h.inner_cut] at hz
  exact interior_mono (show {w ∈ p.wing i | a ≤ p.coord i w ∧ p.coord i w ≤ b} ⊆ p.wing i from
    fun _ he => he.1) hz

theorem before_keep (hz : z ∈ interior (p.wing i)) (ht : p.coord i z < b) :
    z ∈ (p.flex h).gate.inner.keep i := by
  rw [h.inner_keep]
  exact interior_maximal (show interior (p.wing i) ∩ {w | p.coord i w < b} ⊆
    {w ∈ p.wing i | p.coord i w ≤ b} from fun _ hw => ⟨interior_subset hw.1,hw.2.le⟩)
      (isOpen_interior.inter (isOpen_lt (p.continuous_coord i) continuous_const)) ⟨hz,ht⟩

theorem after_cut (hz : z ∈ (p.flex h).gate.inner.keep i) (ht : a < p.coord i z) :
    z ∈ (p.flex h).gate.inner.cut i := by
  rw [h.inner_keep] at hz
  rw [h.inner_cut]
  have he : interior {w ∈ p.wing i | p.coord i w ≤ b} ∩ {w | a < p.coord i w} ⊆
      {w ∈ p.wing i | a ≤ p.coord i w ∧ p.coord i w ≤ b} :=
    fun _ hw => ⟨(interior_subset hw.1).1,hw.2.le,(interior_subset hw.1).2⟩
  exact interior_maximal he
    (isOpen_interior.inter (isOpen_lt continuous_const (p.continuous_coord i))) ⟨hz,ht⟩

theorem closed_keep (hz : z ∈ closure ((p.flex h).gate.inner.keep i)) : p.coord i z ≤ b := by
  rw [h.inner_keep] at hz
  have hi : interior {w ∈ p.wing i | p.coord i w ≤ b} ⊆ {w | p.coord i w ≤ b} :=
    fun _ he => (interior_subset he).2
  exact closure_minimal hi (isClosed_le (p.continuous_coord i) (continuous_const (y := b))) hz

theorem closed_cut (hz : z ∈ closure ((p.flex h).gate.inner.cut i)) :
    a ≤ p.coord i z ∧ p.coord i z ≤ b := by
  rw [h.inner_cut] at hz
  have hk : IsClosed {w | a ≤ p.coord i w ∧ p.coord i w ≤ b} :=
    (isClosed_le continuous_const (p.continuous_coord i)).inter
      (isClosed_le (p.continuous_coord i) continuous_const)
  have hi : interior {w ∈ p.wing i | a ≤ p.coord i w ∧ p.coord i w ≤ b} ⊆
      {w | a ≤ p.coord i w ∧ p.coord i w ≤ b} := fun _ he => (interior_subset he).2
  exact closure_minimal hi hk hz

theorem broad (hz : z ∈ j.area (p.flex h).gate.inner i) :
    z ∈ interior (p.wing i) ∧ j.broad a b (p.coord i z) := by
  have hx (hw : z ∈ interior (p.wing i)) := (interior_subset hw).2.2.le
  cases j
  · exact hz.elim
  · have hw := h.keep_wing hz.1
    exact ⟨hw,hx hw,le_of_not_gt fun ht => hz.2 (subset_closure (h.after_cut hz.1 ht))⟩
  · have hw := (h.inner_wing i) ▸ hz.1
    exact ⟨hw,hx hw,le_of_not_gt fun ht => hz.2 (subset_closure (h.before_keep hw ht))⟩
  · have hw := (h.inner_wing i) ▸ hz.1
    refine ⟨hw,hx hw,or_iff_not_imp_left.mpr fun hn => le_of_not_gt fun ht => ?_⟩
    exact hz.2 (subset_closure (h.after_cut (h.before_keep hw ht) (lt_of_not_ge hn)))
  · have hw : z ∈ interior (p.wing i) := (h.inner_wing i) ▸ hz
    exact ⟨hw,hx hw,trivial⟩
  have hw : z ∈ interior (p.wing i) :=
    hz.elim (fun he => (h.inner_wing i) ▸ he.1) (h.cut_wing)
  exact ⟨hw,hx hw,trivial⟩

theorem area_upper (hz : z ∈ closure (j.area (p.flex h).gate.inner i)) :
    z ∈ closure p.support ∧ j.broad a b (p.coord i z) := by
  constructor
  · exact closure_mono (fun _ he => (interior_subset (h.broad he).1).1) hz
  exact closure_minimal (fun _ he => (h.broad he).2) (j.closed p i a b) hz

theorem area_lower (hz : z ∈ interior (p.wing i)) (hx : j.strict a b (p.coord i z)) :
    z ∈ closure (j.area (p.flex h).gate.inner i) := by
  have hw : z ∈ (p.flex h).gate.inner.wing i := by rwa [h.inner_wing]
  have hab : a < b := by linarith only [h.gap,p.pos]
  cases j
  · exact False.elim hx.2
  · exact subset_closure ⟨h.before_keep hz (lt_trans hx.2 hab),fun he =>
      (show p.coord i z < a from hx.2).not_ge (h.closed_cut he).1⟩
  · exact subset_closure ⟨hw,fun he => (show b < p.coord i z from hx.2).not_ge (h.closed_keep he)⟩
  · refine subset_closure ⟨hw,fun he => ?_⟩
    exact hx.2.elim (fun hl => hl.not_ge (h.closed_cut he).1)
      (fun hu => hu.not_ge (h.closed_cut he).2)
  · exact subset_closure hw
  by_cases hh : z ∈ closure ((p.flex h).gate.inner.cut i)
  · exact closure_mono subset_union_right hh
  exact subset_closure (Or.inl ⟨hw,hh⟩)

end Bend

theorem State.closure_cases (h : p.Bend a b) (hz : z ∈ closure (s.area (p.flex h).gate.inner)) :
    (s.joint = true ∧ z ∈ closure p.joint) ∨
      ∃ i, z ∈ closure p.support ∧ (s.part i).broad a b (p.coord i z) := by
  rw [State.area,closure_union,closure_union] at hz
  rcases hz with (hj|hl)|hr
  · split at hj
    · next he => exact Or.inl ⟨he,closure_mono (p.flex h).gate.inner_joint_subset hj⟩
    simp at hj
  · exact Or.inr ⟨false,h.area_upper hl⟩
  exact Or.inr ⟨true,h.area_upper hr⟩

end UniqueCFT.Entropy.Sweep.Curve.LineCut
end
