module

public import UniqueCFT.Entropy.Splice.Reading

/-! Local coordinates at an inward contact. The original support
disk lies below the tangent. The lower gap up to a second circle is
put into the condition before the two wings are tested. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward

open Anchor Metric Set

def disk (r : ℝ) := ball (pole r) r
def rim (r : ℝ) := sphere (pole r) r
def apron (s d : ℝ) := ball (0:ℂ) d \ closedBall (-pole s) s
def trail (r b L : ℝ) := (fun z => z-pole r) ⁻¹' backward r b L

def ground (r b s d L : ℝ) :=
  disk r ∪ ((stream r b ∪ trail r b L) ∩ apron s d)

def right (r b s d : ℝ) := stream r b \ closure (apron s d)
def left (r b s d L : ℝ) := trail r b L \ closure (apron s d)

structure Place (r b s d : ℝ) (A B V : Set ℂ) : Prop where
  radius : 0 < r
  positive : 0 < b
  small : b ≤ 1/16
  upper : 0 < s
  depth : 0 < d
  base : disk r ⊆ B
  fill : (stream r b ∪ wake r b) ∩ apron s d ⊆ B
  active : A ⊆ stream r b ∪ rim r
  other : V ⊆ wake r b ∪ rim r
  cover : B ⊆ stream r b ∪ wake r b ∪ disk r ∪ rim r
  disjoint : Disjoint A B
  opposite : Disjoint V B

variable {r b s d L : ℝ} {A B V : Set ℂ} {z : ℂ}

theorem rim_window (r : ℝ) : Window (rim r) :=
  ⟨isClosed_sphere.measurableSet,isBounded_sphere⟩

theorem apron_open (s d : ℝ) : IsOpen (apron s d) := isOpen_ball.sdiff isClosed_closedBall

theorem trail_wake : trail r b L ⊆ wake r b := by
  intro z hz
  have ht : z-pole r ∈ backward r b L := hz
  exact ⟨ht.1,ht.2.1,by simpa only [Complex.sub_re,pole,sub_zero] using ht.2.2.1⟩

theorem trail_mem (hh : z ∈ wake r b) (hn : ‖z-pole r‖ < L) :
    z ∈ trail r b L := by
  refine ⟨hh.1,hh.2.1,?_,hn⟩
  simpa only [Complex.sub_re,pole,sub_zero] using hh.2.2

theorem original (hr : 0 < r) (b L : ℝ) :
    Curve.Windows (disk r) (stream r b) (trail r b L) := by
  have hw := (windows hr b L).symm.frame 1 (pole r)
  have he : Curve.frame 1 (pole r) = (fun z => z-pole r) := by
    funext z
    simp [Curve.frame]
  have hi : (fun z => z-pole r) ⁻¹' ball 0 r = ball (pole r) r := by
    ext z
    simp only [mem_preimage,mem_ball,dist_eq_norm,sub_zero]
  rw [he,hi] at hw
  exact hw

theorem placed (hr : 0 < r) (b s d L : ℝ) :
    Curve.Windows (ground r b s d L) (right r b s d) (left r b s d L) := by
  have hw := original hr b L
  have hd : Disjoint (apron s d) (closure (apron s d))ᶜ :=
    disjoint_left.mpr fun _ h₁ h₂ => h₂ (subset_closure h₁)
  exact ⟨hw.base.union ((hw.left.union hw.right).inter (apron_open _ _)),
    hw.left.sdiff isClosed_closure,hw.right.sdiff isClosed_closure,
    hw.base_bound.union ((hw.left_bound.union hw.right_bound).subset inter_subset_left),
    hw.left_bound.subset sdiff_subset,hw.right_bound.subset sdiff_subset,
    disjoint_union_left.mpr ⟨hw.base_left.mono_right sdiff_subset,
      hd.mono inter_subset_right (fun _ hz => hz.2)⟩,
    disjoint_union_left.mpr ⟨hw.base_right.mono_right sdiff_subset,
      hd.mono inter_subset_right (fun _ hz => hz.2)⟩,
    hw.gap.mono sdiff_subset sdiff_subset⟩

theorem Place.ground_le (h : Place r b s d A B V) (L : ℝ) :
    ground r b s d L ⊆ B :=
  union_subset h.base ((inter_subset_inter (union_subset_union Subset.rfl trail_wake)
    Subset.rfl).trans h.fill)

end UniqueCFT.Entropy.Sweep.Splice.Inward
end
