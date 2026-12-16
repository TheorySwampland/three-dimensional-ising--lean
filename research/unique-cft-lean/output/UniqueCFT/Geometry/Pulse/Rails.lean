module

public import UniqueCFT.Geometry.Pulse.Develop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two cuts on parallel null planes, separated by a positive margin.
The order is chosen so both exterior regions grow simultaneously.
The rails may be compared through a common smaller pair, without
requiring arbitrary combinations to satisfy the separation inequality.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge Metric

variable {a L : ℝ} {p q : Point}


/-- Compact changes of the flat profiles at heights zero and `a`. -/
structure Rails (a L : ℝ) where
  g : ℝ → ℝ
  k : ℝ → ℝ
  pos : 0 < a
  length : 0 ≤ L
  g_cont : Continuous g
  k_cont : Continuous k
  g_out : ∀ x, x ∉ Ioo 0 L → g x = 0
  k_out : ∀ x, x ∉ Ioo 0 L → k x = a
  gap : ∃ δ : ℝ, 0 < δ ∧ ∀ x y, δ ≤ k y - g x + (x - y) ^ 2 / a

/-- Return the second null cut to the coordinate origin. -/
def shiftRail (a : ℝ) (p : Point) : Point := (p.1 - a, p.2.1, p.2.2)

@[fun_prop] theorem continuous_shiftRail (a : ℝ) : Continuous (shiftRail a) := by
  unfold shiftRail
  fun_prop

theorem shiftRail_spacelike (a : ℝ) (p q : Point) :
    spacelike (shiftRail a p) (shiftRail a q) ↔ spacelike p q := by
  simp [spacelike, shiftRail]

theorem space_symm (h : spacelike p q) : spacelike q p := by
  rw [spacelike_dist, abs_sub_comm, dist_comm]
  exact (spacelike_dist _ _).mp h

namespace Rails

instance : Preorder (Rails a L) where
  le f g := f.g ≤ g.g ∧ g.k ≤ f.k
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

def flat (ha : 0 < a) (hL : 0 ≤ L) : Rails a L where
  g := 0
  k := fun _ => a
  pos := ha
  length := hL
  g_cont := continuous_zero
  k_cont := continuous_const
  g_out _ _ := rfl
  k_out _ _ := rfl
  gap := ⟨a, ha, fun x y => by
    simp only [Pi.zero_apply, sub_zero]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) ha.le)⟩

variable (s t : Rails a L)

def smaller : Rails a L where
  g x := min (s.g x) (t.g x)
  k x := max (s.k x) (t.k x)
  pos := s.pos
  length := s.length
  g_cont := s.g_cont.min t.g_cont
  k_cont := s.k_cont.max t.k_cont
  g_out x hx := by rw [s.g_out x hx, t.g_out x hx, min_self]
  k_out x hx := by rw [s.k_out x hx, t.k_out x hx, max_self]
  gap := by
    obtain ⟨δ, hd, he⟩ := s.gap
    exact ⟨δ, hd, fun x y => (he x y).trans
      (add_le_add_left (sub_le_sub (le_max_left _ _) (min_le_left _ _)) _)⟩

theorem smaller_left : s.smaller t ≤ s :=
  ⟨fun _ => min_le_left _ _, fun _ => le_max_left _ _⟩

theorem smaller_right : s.smaller t ≤ t :=
  ⟨fun _ => min_le_right _ _, fun _ => le_max_right _ _⟩

theorem common : ∃ u : Rails a L, u ≤ s ∧ u ≤ t :=
  ⟨s.smaller t, s.smaller_left t, s.smaller_right t⟩

def upper : Set Point := opposite s.g

def lower : Set Point := shiftRail a ⁻¹' region s.k

def channel : Set Point := region s.g ∩ shiftRail a ⁻¹' opposite s.k

theorem open_upper : IsOpen s.upper := isOpen_opposite _

theorem open_lower : IsOpen s.lower :=
  (isOpen_region _).preimage (continuous_shiftRail _)

theorem open_channel : IsOpen s.channel :=
  (isOpen_region _).inter ((isOpen_opposite _).preimage (continuous_shiftRail _))

variable {s t}

theorem upper_mono (h : s ≤ t) : s.upper ⊆ t.upper :=
  fun _ hp => region_anti (neg_le_neg h.1) hp

theorem lower_mono (h : s ≤ t) : s.lower ⊆ t.lower :=
  fun _ hp => region_anti h.2 hp

theorem channel_anti (h : s ≤ t) : t.channel ⊆ s.channel :=
  fun _ hp => ⟨region_anti h.1 hp.1, region_anti (neg_le_neg h.2) hp.2⟩

theorem upper_channel (hp : p ∈ s.upper) (hq : q ∈ s.channel) : spacelike p q :=
  space_symm (spacelike_opposite hq.1 hp)

theorem lower_channel (hp : p ∈ s.lower) (hq : q ∈ s.channel) : spacelike p q :=
  (shiftRail_spacelike a _ _).mp (spacelike_opposite hp hq.2)

/-- The entire lower wedge lies in the inward upper wedge. The margin
persists as a vertical displacement, with no ordering of the two raw
heights at different horizontal coordinates. -/
theorem lower_inside_margin (s : Rails a L) {δ : ℝ}
    (h : ∀ x y, δ ≤ s.k y - s.g x + (x - y) ^ 2 / a) :
    s.lower ⊆ region (fun x => s.g x + δ) := by
  refine interior_maximal ?_ s.open_lower
  intro p hp
  change shiftRail a p ∈ region s.k at hp
  have hq : 0 < p.1 - a := pos_of_mem hp
  refine ⟨s.pos.trans (sub_pos.mp hq), ?_⟩
  intro x
  let y := (a * p.2.1 + (p.1 - a) * x) / ((p.1 - a) + a)
  have he : (p.2.1 - y) ^ 2 / (p.1 - a) + (x - y) ^ 2 / a =
      (p.2.1 - x) ^ 2 / p.1 := by
    simpa only [y, sub_add_cancel] using crossing hq s.pos p.2.1 x
  have hm : s.k y ≤ p.2.2 + (p.2.1 - y) ^ 2 / (p.1 - a) := le_cover hp y
  change s.g x + δ ≤ p.2.2 + (p.2.1 - x) ^ 2 / p.1
  linarith only [hm, h x y, he]

theorem lower_inside (s : Rails a L) : s.lower ⊆ region s.g := by
  obtain ⟨δ, hδ, h⟩ := s.gap
  exact (s.lower_inside_margin h).trans (region_anti fun _ => le_add_of_nonneg_right hδ.le)

theorem apart (hp : p ∈ s.upper) (hq : q ∈ s.lower) : spacelike p q :=
  space_symm (spacelike_opposite (s.lower_inside hq) hp)

end Rails

end UniqueCFT.Geometry.Pulse
end
