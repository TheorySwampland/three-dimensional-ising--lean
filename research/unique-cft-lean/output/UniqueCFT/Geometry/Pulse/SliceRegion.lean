module

public import UniqueCFT.Geometry.Pulse.RailSlice
public import UniqueCFT.Geometry.Pulse.RailChannel
public import UniqueCFT.Geometry.Pulse.Open
import Mathlib.Tactic.Linarith

/-!
# The pieces of a common graph

For compact changes of a constant profile, strict separation at every
point of the seam is an open condition. On each unbounded ray one
needs only the closest horizontal coordinate. This gives membership
on either side of each null plane, and hence inside the channel.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {a L c : ℝ} {p : Point} {g : ℝ → ℝ}

private theorem left_comparison (x y : ℝ) (hy : y ≤ 0) :
    (x - min 0 x)^2 ≤ (x-y)^2 := by
  rcases le_total x 0 with h | h
  · rw [min_eq_right h, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [min_eq_left h, sub_zero]
  exact pow_le_pow_left₀ h (by linarith only [hy]) _

private theorem right_comparison (x y : ℝ) (hy : L ≤ y) :
    (x - max L x)^2 ≤ (x-y)^2 := by
  rcases le_total L x with h | h
  · rw [max_eq_right h, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [max_eq_left h, sub_sq_comm x L, sub_sq_comm x y]
  exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith only [hy]) _

theorem mem_region_of_spacelike (hg : Continuous g) (hout : ∀ x, x ∉ Ioo 0 L → g x = c)
    (hq : 0 < p.1) (hs : ∀ x, spacelike p (0,x,g x)) : p ∈ region g := by
  let left (y : Point) : Point := (0,min 0 y.2.1,c)
  let right (y : Point) : Point := (0,max L y.2.1,c)
  have ho : IsOpen {y : Point | 0 < y.1 ∧ (∀ x ∈ Icc (0 : ℝ) L, spacelike y (0,x,g x)) ∧
      spacelike y (left y) ∧ spacelike y (right y)} := by
    simp only [ofPred_and]
    refine IsOpen.inter (isOpen_lt continuous_const continuous_fst)
      (IsOpen.inter (isOpen_spacelike_family isCompact_Icc ?_) (IsOpen.inter ?_ ?_))
    · fun_prop
    · unfold spacelike left
      exact isOpen_lt continuous_const (by fun_prop)
    · unfold spacelike right
      exact isOpen_lt continuous_const (by fun_prop)
  have hL : spacelike p (left p) := by
    have h := hs (min 0 p.2.1)
    rw [hout _ (fun hy => (not_lt.mpr (min_le_left _ _)) hy.1)] at h
    exact h
  have hR : spacelike p (right p) := by
    have h := hs (max L p.2.1)
    rw [hout _ (fun hy => (not_lt.mpr (le_max_left _ _)) hy.2)] at h
    exact h
  refine interior_maximal ?_ ho ⟨hq,fun x _ => hs x,hL,hR⟩
  rintro y ⟨hy,hc,hl,hr⟩
  refine ⟨hy, fun x => ?_⟩
  change g x ≤ y.2.2 + (y.2.1 - x)^2 / y.1
  rw [← sub_le_iff_le_add', le_div_iff₀ hy]
  by_cases hx : x ∈ Ioo 0 L
  · have h := hc x (Ioo_subset_Icc_self hx)
    simp only [spacelike,sub_zero] at h
    linarith only [h]
  rw [hout x hx]
  simp only [spacelike, left, right, sub_zero] at hl hr
  rcases not_and_or.mp hx with he | he
  · linarith only [hl, left_comparison y.2.1 x (le_of_not_gt he)]
  · linarith only [hr, right_comparison y.2.1 x (le_of_not_gt he)]

theorem mem_opposite_of_spacelike (hg : Continuous g) (hout : ∀ x, x ∉ Ioo 0 L → g x = c)
    (hq : p.1 < 0) (hs : ∀ x, spacelike p (0,x,g x)) : p ∈ opposite g := by
  change reflect p ∈ region (-g)
  refine mem_region_of_spacelike hg.neg
    (c := -c) (L := L) (fun x hx => congrArg Neg.neg (hout x hx)) (neg_pos.mpr hq) ?_
  intro x
  simpa only [reflect,neg_zero,Pi.neg_apply] using (reflect_spacelike p (0,x,g x)).mpr (hs x)

namespace Rails

variable {s : Rails a L} {f : Slice} (h : s.seams ⊆ f.graph) (hp : p ∈ f.graph)
include h hp

theorem graph_above (hq : 0 < p.1) : p ∈ region s.g :=
  mem_region_of_spacelike s.g_cont s.g_out hq fun x =>
    f.separate hp (h (Or.inl ⟨x,rfl⟩)) fun he => hq.ne' (congrArg Prod.fst he)

theorem graph_upper (hq : p.1 < 0) : p ∈ s.upper :=
  mem_opposite_of_spacelike s.g_cont s.g_out hq fun x =>
    f.separate hp (h (Or.inl ⟨x,rfl⟩)) fun he => hq.ne (congrArg Prod.fst he)

theorem graph_lower (hq : a < p.1) : p ∈ s.lower := by
  change shiftRail a p ∈ region s.k
  refine mem_region_of_spacelike s.k_cont s.k_out (sub_pos.mpr hq) fun x => ?_
  have he := f.separate hp (h (Or.inr ⟨x,rfl⟩)) fun he => hq.ne' (congrArg Prod.fst he)
  simpa only [shiftRail, sub_self] using (shiftRail_spacelike a _ _).mpr he

theorem graph_below (hq : p.1 < a) : p ∈ s.lowerInterior := by
  change shiftRail a p ∈ opposite s.k
  refine mem_opposite_of_spacelike s.k_cont s.k_out (sub_neg.mpr hq) fun x => ?_
  have he := f.separate hp (h (Or.inr ⟨x,rfl⟩)) fun he => hq.ne (congrArg Prod.fst he)
  simpa only [shiftRail, sub_self] using (shiftRail_spacelike a _ _).mpr he

theorem graph_channel (hq : p.1 ∈ Ioo 0 a) : p ∈ s.channel :=
  ⟨graph_above h hp hq.1, graph_below h hp hq.2⟩

theorem graph_at_upper (hq : p.1 = 0) : p = (0,p.2.1,s.g p.2.1) := by
  by_contra he
  have hh := f.separate hp (h (Or.inl ⟨p.2.1,rfl⟩)) he
  simp [spacelike,hq] at hh

theorem graph_at_lower (hq : p.1 = a) : p = (a,p.2.1,s.k p.2.1) := by
  by_contra he
  have hh := f.separate hp (h (Or.inr ⟨p.2.1,rfl⟩)) he
  simp [spacelike,hq] at hh

omit h hp in
theorem spacelike_upper {q : Point} (hq : q ∈ region s.g) (x : ℝ) :
    spacelike q (0,x,s.g x) := by
  have he : s.g x < q.2.2 + (q.2.1 - x)^2 / q.1 := lt_cover hq x
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (pos_of_mem hq)] at he
  simp only [spacelike]
  linarith only [he]

omit h hp in
theorem spacelike_lower {q : Point} (hq : q ∈ s.lowerInterior) (x : ℝ) :
    spacelike q (a,x,s.k x) := by
  have hf : reflect (shiftRail a q) ∈ region (-s.k) := hq
  have hu : 0 < -(q.1-a) := pos_of_mem hf
  have he : -s.k x < -q.2.2 + (q.2.1-x)^2 / -(q.1-a) := lt_cover hf x
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hu] at he
  simp only [spacelike]
  linarith only [he]

theorem below_of_causal {q : Point} (hq : q ∈ s.lowerInterior)
    (hn : ¬spacelike q p) : p.1 < a := by
  rcases lt_trichotomy p.1 a with hs | hs | hs
  · exact hs
  · exact (hn (by simpa only [← graph_at_lower h hp hs] using
      spacelike_lower hq p.2.1)).elim
  · exact (hn ((shiftRail_spacelike a _ _).mp (space_symm (spacelike_opposite
      (show shiftRail a p ∈ region s.k from graph_lower h hp hs) hq)))).elim

theorem above_of_causal {q : Point} (hq : q ∈ region s.g)
    (hn : ¬spacelike q p) : 0 < p.1 := by
  rcases lt_trichotomy p.1 0 with hs | hs | hs
  · exact (hn (spacelike_opposite hq (graph_upper h hp hs))).elim
  · exact (hn (by simpa only [← graph_at_upper h hp hs] using
      spacelike_upper (s := s) hq p.2.1)).elim
  · exact hs

end Rails
end UniqueCFT.Geometry.Pulse
end
