module

public import UniqueCFT.Entropy.Inner.Far.BridgeBase
public import UniqueCFT.Entropy.Inner.Far.Bottom
public import UniqueCFT.Entropy.Inner.Far.BridgeSlot
public import UniqueCFT.Entropy.Inner.Far.BridgeDisk
import Mathlib.Tactic.Linarith

/-! Cut the finite column about its two anchors. The central wing is
bounded. The exterior wing may include the entire complement of the
column. Removing a slot leaves two bridges at each anchor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set Metric Real

variable (g : Column)

def outside (r : ℝ) := (g.U r ∪ g.B r ∪ (g.D r ∪ g.V r))ᶜ

def middle : Set ℂ :=
  {z | -z.re ∈ Ioo (-g.L) g.L' ∧ |z.im| ≤ 2*g.N}

def side (a : Bool) := if a then g.middle else g.middleᶜ

def wing (r : ℝ) (a : Bool) :=
  {z ∈ g.side a | z ∉ g.D r ∪ g.V r ∧ z ∉ g.J r ∧ ∀ i, z ∉ g.slot r i}

def close (r : ℝ) (i j : Bool) (z : ℂ) : Prop :=
  g.u i z ≤ 5*g.rad j/4 ∧ |g.v r i j z| ≤ 3*g.rad j/2

def keep (r : ℝ) (a : Bool) :=
  {z ∈ g.wing r a | ∃ i j, g.close r i j z}

def stripBand (r : ℝ) (a i j : Bool) :=
  {z ∈ g.wing r a | g.close r i j z ∧ 9*g.rad j/8 ≤ g.u i z}

def band (r : ℝ) (a i : Bool) :=
  {z | ∃ j, z ∈ g.stripBand r a i j}

def guard (r : ℝ) (a : Bool) :=
  {z | z ∉ g.wing r a ∧ ∃ i j, ∃ w ∈ g.stripBand r a i j, dist z w < g.rad j/1000000}

/-- Only the four physical tips are used for all the separation tests. -/
def tips (r : ℝ) : Finset ℂ := by
  classical
  exact {g.tip r false false, g.tip r false true, g.tip r true false, g.tip r true true}

variable {g} {r : ℝ} {a i j : Bool} {z w : ℂ}

theorem tip_mem (g : Column) (r : ℝ) (i j : Bool) : g.tip r i j ∈ g.tips r := by
  classical
  cases i <;> cases j <;> simp [tips]

theorem tips_card (g : Column) (r : ℝ) : (g.tips r).card ≤ 4 := by
  classical
  unfold tips
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem side_disjoint (g : Column) (a : Bool) : Disjoint (g.side a) (g.side (!a)) := by
  cases a
  · exact disjoint_compl_left
  · exact disjoint_compl_right

theorem wing_disjoint (g : Column) (r : ℝ) (a : Bool) :
    Disjoint (g.wing r a) (g.wing r (!a)) :=
  (g.side_disjoint a).mono (fun _ hz => hz.1) (fun _ hz => hz.1)

theorem wing_joint (g : Column) (r : ℝ) (a : Bool) : Disjoint (g.wing r a) (g.J r) :=
  disjoint_left.mpr fun _ hz => hz.2.2.1

theorem band_keep (g : Column) (r : ℝ) (a i : Bool) : g.band r a i ⊆ g.keep r a := by
  rintro z ⟨j,hz⟩
  exact ⟨hz.1,i,j,hz.2.1⟩

theorem re_dist (z w : ℂ) : |z.re - w.re| ≤ dist z w := by
  rw [dist_eq_norm, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

theorem im_dist (z w : ℂ) : |z.im - w.im| ≤ dist z w := by
  rw [dist_eq_norm, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

theorem wing_beyond (hz : z ∈ g.wing r a \ g.keep r a)
    (hij : g.close r i j z) : False :=
  hz.2 ⟨hz.1,i,j,hij⟩

theorem retained_inner (hz : z ∈ g.keep r a \ (g.band r a true ∪ g.band r a false)) :
    ∃ i j, g.u i z < 9*g.rad j/8 ∧ |g.v r i j z| ≤ 3*g.rad j/2 := by
  obtain ⟨i,j,hh⟩ := hz.1.2
  refine ⟨i,j,lt_of_not_ge (fun he => hz.2 ?_),hh.2⟩
  have ht : z ∈ g.band r a i := ⟨j,hz.1.1,hh,he⟩
  cases i
  · exact Or.inr ht
  · exact Or.inl ht

namespace Valid
variable (h : g.Valid)
include h

theorem middle_box (hr : r ∈ Icc g.N (2*g.N)) (hz : z ∈ g.middle) : z ∈ g.box r := by
  obtain ⟨⟨ha,hb⟩,hc⟩ := hz
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [ha,h.length_pos]
  · linarith only [hb,h.end_pos]
  · rw [H]
    linarith only [hl,h.order_end,h.far_end,h.scale]
  rw [H]
  linarith only [hu,h.order_end,h.far_end,h.scale,hr.2]

theorem inner_level (hr : r ∈ Icc g.N (2*g.N)) (hz : z ∉ g.D r ∪ g.V r)
    (hb : z ∈ g.box r) : |z.im| ≤ g.N := by
  have ha : z ∈ g.top r g.ρ := Classical.byContradiction fun hu => hz (Or.inl ⟨hb,hu⟩)
  have ht : -r/3 + g.φ (-z.re) < z.im := lt_of_not_ge fun hu => hz (Or.inr ⟨hb,hu⟩)
  have hu := (h.shifted_iff.mp (h.top_cover hr ha)) 0 ⟨le_rfl,h.half_range.1.le⟩
  simp only [rayLine,cos_zero,div_one,sub_self,mul_zero,tan_zero,zero_add] at hu
  exact abs_le.mpr ⟨by linarith only [ht,(h.range (-z.re)).1,hr.2,h.scale],
    by linarith only [hu,h.depth_le,h.scale]⟩

theorem U_apart (hr : g.N ≤ r) : Disjoint (g.U r) (g.D r ∪ g.V r) :=
  disjoint_left.mpr fun _ hu hw => hw.elim (fun hd => hd.2 hu.1.1.2)
    (fun hv => disjoint_left.mp (h.P_V_disjoint hr) (h.contains r (Or.inr hu)) hv)

theorem B_apart (r : ℝ) : Disjoint (g.B r) (g.D r ∪ g.V r) :=
  disjoint_left.mpr fun _ hb hw => hw.elim
    (fun hd => hd.2 (h.top_mono r h.depth_pos.le hb.1.2)) (fun hv => hb.2 hv.2)

theorem cut_active (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve) :
    g.U r ⊆ g.wing r true := by
  intro z hz
  have hd := disjoint_left.mp (h.U_apart hr.1) hz
  have hb : z ∉ g.B r := fun h => hz.1.2 h.1.2
  exact ⟨⟨hz.2,(h.inner_level hr hd hz.1.1.1).trans (by linarith only [h.scale])⟩,hd,
    fun h' => hb (h.joint_B hr hφ h'),fun i h' => hb (h.slot_B hr hφ i h')⟩

theorem cut_exterior (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve) :
    g.outside r ⊆ g.wing r false := by
  intro z hz
  have hb : z ∉ g.B r := fun h' => hz (Or.inl (Or.inr h'))
  have hd : z ∉ g.D r ∪ g.V r := fun h' => hz (Or.inr h')
  refine ⟨?_,hd,fun h' => hb (h.joint_B hr hφ h'),fun i h' => hb (h.slot_B hr hφ i h')⟩
  change z ∉ g.middle
  intro hm
  have hbox := h.middle_box hr hm
  have ht : z ∈ g.top r g.ρ := Classical.byContradiction fun hu => hd (Or.inl ⟨hbox,hu⟩)
  have hv : z ∉ g.bottom r := fun hv => hd (Or.inr ⟨hbox,hv⟩)
  have hu : z ∉ g.top r 0 := fun hu => hb ⟨⟨hbox,hu⟩,hv⟩
  exact hz (Or.inl (Or.inl ⟨⟨⟨hbox,ht⟩,hu⟩,hm.1⟩))

theorem cut_cover (r : ℝ) : g.B r \ g.Hole r ⊆ g.wing r true ∪ g.wing r false ∪ g.J r := by
  intro z hz
  by_cases hj : z ∈ g.J r
  · exact Or.inr hj
  have hs (i : Bool) : z ∉ g.slot r i := by
    intro hi
    apply hz.2
    refine ⟨?_,hj⟩
    cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hd := disjoint_left.mp (h.B_apart r) hz.1
  by_cases hm : z ∈ g.middle
  · exact Or.inl (Or.inl ⟨hm,hd,hj,hs⟩)
  exact Or.inl (Or.inr ⟨hm,hd,hj,hs⟩)

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
