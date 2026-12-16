module

public import UniqueCFT.Entropy.Isolated.Window
public import UniqueCFT.Entropy.Contact.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translating the window to the centre of the straight sweep

The tube, the two open arms and the endpoint disks use the actual
coordinates of the planar contact bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Pulse Sweep Set Metric
variable {L m d e R x y u : ℝ} {z : ℂ}

theorem chord_shift (R u : ℝ) : chord R (u-R) = capWidth (2*R) u := by
  unfold chord capWidth
  congr 1
  ring

theorem preimage_tube (R x L : ℝ) :
    (fun z => z - (R:ℂ) * Complex.I) ⁻¹' tube R x (x+L) = atX x (capWindow (2*R) L) := by
  ext z
  simp only [mem_preimage,mem_tube,atX_cap,Complex.sub_im,Complex.sub_re,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re,neg_zero,sub_zero,
    chord_shift,abs_lt]
  constructor
  · rintro ⟨⟨a,b⟩,c,h⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,h⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem preimage_disk (R x : ℝ) :
    (fun z => z - (R:ℂ) * Complex.I) ⁻¹' diskAt R x = atX x (capWindow (2*R) 0) := by
  simpa only [add_zero,tube_singleton,diskAt] using preimage_tube R x 0

def centered (R L m d e : ℝ) :=
  (fun z : ℂ => z + (R:ℂ) * Complex.I) ⁻¹' slice L m d e

theorem centered_mem :
    z ∈ atX x (centered R L m d e) ↔ z + (R:ℂ) * Complex.I ∈ atX x (slice L m d e) := by
  change z - x + (R:ℂ) * Complex.I ∈ slice L m d e ↔
    z + (R:ℂ) * Complex.I - x ∈ slice L m d e
  rw [sub_add_eq_add_sub]

theorem centered_open (R L m d e : ℝ) : IsOpen (centered R L m d e) := by
  apply IsOpen.preimage (continuous_id.add continuous_const)
  simp only [slice, ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;>
    exact isOpen_lt (by fun_prop) (by fun_prop)

theorem tube_mem :
    z ∈ tube R x (x+L) ↔ z + (R:ℂ) * Complex.I ∈ atX x (capWindow (2*R) L) := by
  rw [← preimage_tube,mem_preimage,add_sub_cancel_right]

theorem centered_tube (hm : 0 < m) (hd : m ≤ d) (he : e < R) :
    atX x (centered R L m d e) ⊆ tube R x (x+L) :=
  fun _ hz => tube_mem.mpr (atX_slice_inside hm hd he (centered_mem.mp hz))

theorem centered_left (hm : 0 < m) (hd : m ≤ d) (hR : 0 < R)
    (h : 2*R*e < m^2) (hxy : x + L ≤ y) :
    Disjoint (atX x (centered R L m d e)) (tube R y (y+u)) := by
  rw [disjoint_left]
  intro z hz hw
  exact disjoint_left.mp (slice_left_disjoint hm hd hR h hxy)
    (centered_mem.mp hz) (tube_mem.mp hw)

theorem centered_right (hm : 0 < m) (hR : 0 < R)
    (h : 2*R*e < m^2) (hxy : y + u ≤ x) :
    Disjoint (atX x (centered R L m d e)) (tube R y (y+u)) := by
  rw [disjoint_left]
  intro z hz hw
  exact disjoint_left.mp (slice_right_disjoint hm hR h hxy)
    (centered_mem.mp hz) (tube_mem.mp hw)

theorem centered_disk (hm : 0 < m) (hd : m ≤ d) (hR : 0 < R)
    (h : 2*R*e < m^2) (hxy : x + L ≤ y ∨ y ≤ x) :
    Disjoint (atX x (centered R L m d e)) (diskAt R y) := by
  rw [diskAt,← tube_singleton]
  rcases hxy with hl|hr
  · simpa only [add_zero] using centered_left (u := 0) hm hd hR h hl
  · simpa only [add_zero] using centered_right (u := 0) (d := d) (L := L) hm hR h
      (show y + 0 ≤ x by simpa only [add_zero] using hr)

private theorem outside_closedBall {A : Set ℂ} (ha : IsOpen A)
    (hr : 0 < R) (had : Disjoint A (diskAt R y)) :
    A ⊆ (closedBall (y:ℂ) R)ᶜ := by
  rw [← closure_ball (y:ℂ) hr.ne']
  intro z hz hc
  obtain ⟨w,hw,h'⟩ := mem_closure_iff.mp hc A ha hz
  exact disjoint_left.mp had hw h'

theorem centered_leftArm (hm : 0 < m) (hd : m ≤ d) (he : e < R) (hR : 0 < R)
    (h : 2*R*e < m^2) :
    atX x (centered R L m d e) ⊆ leftAt R (x+L) L := by
  rw [leftAt,add_sub_cancel_right]
  exact subset_inter (centered_tube hm hd he)
    (outside_closedBall (atX_open _ (centered_open _ _ _ _ _)) hR
      (centered_disk hm hd hR h (.inl le_rfl)))

theorem centered_rightArm (hm : 0 < m) (hd : m ≤ d) (he : e < R) (hR : 0 < R)
    (h : 2*R*e < m^2) :
    atX x (centered R L m d e) ⊆ rightAt R x L :=
  subset_inter (centered_tube hm hd he)
    (outside_closedBall (atX_open _ (centered_open _ _ _ _ _)) hR
      (centered_disk hm hd hR h (.inr le_rfl)))

end UniqueCFT.Entropy.Isolated
end
