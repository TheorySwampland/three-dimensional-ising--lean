module

public import UniqueCFT.Geometry.RayCut.Region
public import UniqueCFT.Geometry.Pulse.Rails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Enclosing a growing domain by a small translate of a larger tube.
The error bounds concern the two infinite comparison profiles alone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Wedge Pulse Set

/-- Two infinite cuts with no condition at their transverse ends. -/
def channel (a : ℝ) (g k : ℝ → ℝ) : Set Point :=
  region g ∩ shiftRail a ⁻¹' opposite k

/-- The change of origin accounting for both errors in the envelopes. -/
def correction (d e : ℝ) : Point := (-d, 0, 2 * e)

variable {a d e L : ℝ} {p : Point} {g k : ℝ → ℝ}

theorem rails_channel (r : Rails a L) : r.channel = channel a r.g r.k := rfl

theorem channel_bounds (hp : p ∈ channel a g k) : 0 < p.1 ∧ 0 < a - p.1 := by
  have ht := pos_of_mem (p := reflect (shiftRail a p)) hp.2
  exact ⟨pos_of_mem hp.1, by simpa [reflect, shiftRail] using ht⟩

private theorem parabola_difference {q u : ℝ} (hq : 0 < q) (hu : 0 < u - q) (x : ℝ) :
    let y := u * x / (u - q)
    y ^ 2 / u = x ^ 2 / (u - q) + (x - y) ^ 2 / q := by
  have h := hq.trans (sub_pos.mp hu)
  dsimp only
  field_simp
  ring

theorem channel_lower (hp : p ∈ channel a g k) (hd : 0 < d)
    (hg : ∀ y, y ^ 2 / (a + d) - e ≤ g y) :
    p.2.1 ^ 2 / (a - p.1 + d) - e < p.2.2 := by
  obtain ⟨hq, hs⟩ := channel_bounds hp
  let y := (a + d) * p.2.1 / (a + d - p.1)
  have ht := (hg y).trans_lt (lt_cover hp.1 y)
  unfold cover at ht
  have he : y ^ 2 / (a + d) = p.2.1 ^ 2 / (a + d - p.1) + (p.2.1 - y) ^ 2 / p.1 :=
    parabola_difference hq (by linarith) _
  rw [he] at ht
  rw [show a - p.1 + d = a + d - p.1 by ring]
  linarith only [ht]

theorem channel_upper (hp : p ∈ channel a g k) (hd : 0 < d)
    (hk : ∀ y, k y ≤ a + y ^ 2 / d + e) :
    p.2.2 < a + p.2.1 ^ 2 / (a - p.1 + d) + e := by
  have hs := (channel_bounds hp).2
  let y := d * p.2.1 / (a - p.1 + d)
  have ht := lt_cover (p := reflect (shiftRail a p)) hp.2 y
  change -k y < -p.2.2 + (p.2.1 - y) ^ 2 / -(p.1 - a) at ht
  rw [neg_sub] at ht
  have he : y ^ 2 / d + (p.2.1 - y) ^ 2 / (a - p.1) = p.2.1 ^ 2 / (a - p.1 + d) := by
    unfold y
    field_simp
    ring
  linarith only [ht, he, hk y]

/-- The containment holds uniformly over the entire channel,
including points arbitrarily far along the transverse axis. -/
theorem channel_subset (hd : 0 < d) (he : 0 ≤ e)
    (hg : ∀ y, y ^ 2 / (a + d) - e ≤ g y)
    (hk : ∀ y, k y ≤ a + y ^ 2 / d + e) :
    (fun p => p + correction d e) '' channel a g k ⊆ tube a (a + d + 4 * e) (a + d + 4 * e) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨hq, hs⟩ := channel_bounds hp
  have h₁ := channel_lower hp hd hg
  have h₂ := channel_upper hp hd hk
  have ht : depth a (p + correction d e) = a - p.1 + d := by
    simp [depth, correction]
    ring
  simp only [tube, mem_ofPred_eq, height, ht]
  simp only [correction, Prod.snd_add, Prod.fst_add, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end UniqueCFT.Geometry.RayCut
end
