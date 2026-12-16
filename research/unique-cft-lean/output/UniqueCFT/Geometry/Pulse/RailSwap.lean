module

public import UniqueCFT.Geometry.Pulse.Capped
public import UniqueCFT.Geometry.Pulse.LayerRail
public import UniqueCFT.Geometry.Wedge.Offset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exchanging the two rails by an affine reflection of both light
coordinates. The operation preserves the horizontal tails, including
their entire causal developments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {a L β : ℝ} {p q : Point}

def switchRails (a : ℝ) (p : Point) : Point := (a - p.1,p.2.1,a - p.2.2)

theorem switch_eq (a : ℝ) (p : Point) : switchRails a p = reflect p + (a,0,a) := by
  simp [switchRails,reflect,sub_eq_neg_add]

theorem switch_twice (a : ℝ) (p : Point) : switchRails a (switchRails a p) = p := by
  simp [switchRails]

@[fun_prop] theorem switch_continuous (a : ℝ) : Continuous (switchRails a) := by
  unfold switchRails
  fun_prop

theorem switch_open (a : ℝ) {U : Set Point} (hu : IsOpen U) : IsOpen (switchRails a '' U) := by
  have he : switchRails a '' U = switchRails a ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [mem_preimage,switch_twice]
    · exact fun hp => ⟨_,hp,switch_twice _ _⟩
  rw [he]
  exact hu.preimage (switch_continuous a)

theorem switch_spacelike (a : ℝ) (p q : Point) :
    spacelike (switchRails a p) (switchRails a q) ↔ spacelike p q := by
  simp only [spacelike,switchRails,sub_sub_sub_cancel_left]
  constructor <;> intro h <;> linarith only [h]

theorem switch_tails (hp : p ∈ tails a L) : switchRails a p ∈ tails a L := by
  intro z hz
  let w : ℂ := ⟨z.re,a-z.im⟩
  have he : plane w = switchRails a (plane z) := rfl
  have hw : w ∈ shadow p := by
    rw [mem_shadow,he,← switch_spacelike a,switch_twice]
    exact mem_shadow.mp hz
  obtain ⟨h₁,h₂,h₃⟩ := hp hw
  have hc : capWidth a w.im = capWidth a z.im := by
    simp only [capWidth,w,sub_sub_cancel,mul_comm (a-z.im)]
  rw [hc] at h₃
  change a - z.im < a at h₂
  exact ⟨by linarith only [h₂],sub_pos.mp h₁,h₃⟩

private theorem region_move {p q : Point} {f g : Profile} (c : ℝ)
    (he : q = (p.1,p.2.1,p.2.2+c)) (hg : ∀ x, g x = c + f x)
    (hp : p ∈ region f) : q ∈ region g := by
  have h : g = Wedge.const c + f := funext hg
  rw [h,← vertical_image]
  exact ⟨p,hp,by rw [he]; simp [nullMove]⟩

namespace Rails

variable (i : Rails a L)

def swap : Rails a L where
  g := Layer.lower i
  k x := a - i.g x
  pos := i.pos
  length := i.length
  g_cont := continuous_const.sub i.k_cont
  k_cont := continuous_const.sub i.g_cont
  g_out x hx := by rw [Layer.lower,i.k_out x hx,sub_self]
  k_out x hx := by rw [i.g_out x hx,sub_zero]
  gap := by
    obtain ⟨δ,hd,hg⟩ := i.gap
    refine ⟨δ,hd,fun x y => ?_⟩
    rw [Layer.lower,sub_sub_sub_cancel_left,sub_sq_comm]
    exact hg y x

theorem swap_g : i.swap.g = Layer.lower i := rfl

theorem swap_k : i.swap.k = fun x => a - i.g x := rfl

theorem swap_swap : i.swap.swap = i := by
  apply Layer.eq_of_profiles
  · funext x; simp [swap,Layer.lower]
  · funext x; simp [swap,Layer.lower]

variable {i} {j : Rails a L}

theorem swap_mono (h : i ≤ j) : i.swap ≤ j.swap :=
  ⟨fun x => sub_le_sub_left (h.2 x) a,fun x => sub_le_sub_left (h.1 x) a⟩

theorem Guarded.swap (h : i.Guarded) : i.swap.Guarded := by
  obtain ⟨c,hc⟩ := h.lower
  obtain ⟨d,hd⟩ := h.upper
  obtain ⟨ε,he,hn⟩ := h.near
  refine ⟨⟨c,fun x y => ?_⟩,⟨d,fun x y => ?_⟩,ε,he,fun x hx => ?_⟩
  · rw [swap_g,Layer.lower,Layer.lower,sub_sub_sub_cancel_left,abs_sub_comm]
    exact hc x y
  · rw [swap_k,sub_sub_sub_cancel_left,abs_sub_comm]
    exact hd x y
  · simp [Rails.swap,Layer.lower,(hn x hx).1,(hn x hx).2]

private theorem lower_of_upper (hp : p ∈ i.swap.upper) : switchRails a p ∈ i.lower := by
  change reflect p ∈ region (-i.swap.g) at hp
  change shiftRail a (switchRails a p) ∈ region i.k
  apply region_move a _ _ hp
  · simp [shiftRail,switchRails,reflect,sub_eq_neg_add]
  · intro x
    simp [swap,Layer.lower]

private theorem upper_of_lower (hp : p ∈ i.lower) : switchRails a p ∈ i.swap.upper := by
  change shiftRail a p ∈ region i.k at hp
  change reflect (switchRails a p) ∈ region (-i.swap.g)
  apply region_move (-a) _ _ hp
  · simp [shiftRail,switchRails,reflect,sub_eq_add_neg]
  · intro x
    simp [swap,Layer.lower,sub_eq_neg_add]

theorem switch_upper (i : Rails a L) : switchRails a '' i.swap.upper = i.lower :=
  Set.Subset.antisymm (image_subset_iff.mpr fun _ hp => lower_of_upper hp)
    fun _ hp => ⟨_,upper_of_lower hp,switch_twice _ _⟩

theorem switch_lower (i : Rails a L) : switchRails a '' i.swap.lower = i.upper := by
  rw [← switch_upper i.swap, ← image_comp]
  simp [switch_twice,swap_swap]

private theorem channel_of_switch (hp : p ∈ i.swap.channel) :
    switchRails a p ∈ i.channel := by
  have hu : p ∈ region i.swap.g := hp.1
  have hl : reflect (shiftRail a p) ∈ region (-i.swap.k) := hp.2
  refine ⟨region_move a ?_ ?_ hl,?_⟩
  · simp [switchRails,shiftRail,reflect,sub_eq_neg_add]
  · intro x
    simp [swap]
  · change reflect (shiftRail a (switchRails a p)) ∈ region (-i.k)
    refine region_move (-a) ?_ ?_ hu
    · simp [switchRails,shiftRail,reflect,sub_eq_add_neg,add_comm]
    · intro x
      simp [swap,Layer.lower]
      ring

private theorem capped_image (i : Rails a L) : switchRails a '' i.swap.capped ⊆ i.capped := by
  apply i.subset_capped (switch_open a i.swap.open_capped)
  · rintro _ ⟨p,hp,rfl⟩
    exact channel_of_switch hp.1
  · rintro _ ⟨p,hp,rfl⟩ q hq
    have he := (switch_spacelike a _ _).mpr (capped_tails hp (switch_tails hq))
    rwa [switch_twice] at he

theorem switch_capped (i : Rails a L) : switchRails a '' i.swap.capped = i.capped := by
  refine Set.Subset.antisymm i.capped_image fun p hp => ⟨_,?_,switch_twice a p⟩
  apply i.swap.capped_image
  rw [swap_swap]
  exact mem_image_of_mem _ hp

end Rails

theorem Layer.Margin.swap {i : Rails a L} (h : Layer.Margin i β) : Layer.Margin i.swap β := by
  intro x y
  rw [Rails.swap_k,Rails.swap_g,Layer.lower,sub_sub_sub_cancel_left,sub_sq_comm]
  exact h y x

end UniqueCFT.Geometry.Pulse
end
