module

public import UniqueCFT.Geometry.Sector.TiltForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Tilted inverse radii and their limiting cap

The cutoff is a sum of two squared linear forms in the half angle.
Its first form is the rotated null coordinate. The second contributes
an error proportional to the cutoff, uniformly on compact sets.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Filter Set
open Cone (tilted vertical)
open scoped Topology

/-- In spacetime coordinates this is time minus the spatial projection
along the unit vector of angle θ. -/
def projection (θ : ℝ) (p : Point) : ℝ :=
  (depth 0 p + p.2.2)/2 + Real.cos θ * (depth 0 p-p.2.2)/2 - Real.sin θ * p.2.1

def cap (t θ : ℝ) : Set Point :=
  {p | 0 < depth 0 p ∧ 0 < height 0 p ∧ projection θ p < t}

theorem projection_ofSpaceTime (θ t z x : ℝ) :
    projection θ (ofSpaceTime t z x) = t - Real.cos θ * z - Real.sin θ * x := by
  unfold projection depth ofSpaceTime
  dsimp only
  ring

private theorem cos_half (θ : ℝ) : Real.cos θ = 2 * Real.cos (θ/2)^2 - 1 :=
  (congrArg Real.cos (mul_div_cancel₀ θ two_ne_zero).symm).trans (Real.cos_two_mul _)

private theorem sin_half (θ : ℝ) : Real.sin θ = 2 * Real.sin (θ/2) * Real.cos (θ/2) :=
  (congrArg Real.sin (mul_div_cancel₀ θ two_ne_zero).symm).trans (Real.sin_two_mul _)

theorem projection_light (θ : ℝ) (p : Point) :
    projection θ p = light (Real.cos (θ/2)) (Real.sin (θ/2)) p := by
  rw [projection,cos_half θ,sin_half θ,light,Real.sin_sq]
  ring

theorem tilted_split (ε t θ y : ℝ) :
    tilted ε t θ y = ((Real.cos (θ/2)-Real.sin (θ/2)*y)^2 +
      ε * (Real.sin (θ/2)+Real.cos (θ/2)*y)^2) / t := by
  rw [tilted,cos_half θ,sin_half θ,sub_sq,add_sq,mul_pow,mul_pow,Real.sin_sq]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

variable {ε t θ : ℝ} {p : Point}

theorem tilted_mono (ht : 0 < t) (θ : ℝ) : Monotone (fun ε => tilted ε t θ) := by
  intro ε ε' h y
  change tilted ε t θ y ≤ tilted ε' t θ y
  rw [tilted_split,tilted_split]
  exact div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sq_nonneg _))) ht.le

theorem tilted_one (t θ : ℝ) : tilted 1 t θ = vertical t := by
  funext y
  simp only [tilted,vertical,sub_self,zero_mul,zero_div,sub_zero,add_zero]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem tilted_mem (ht : 0 < t) (he : 0 ≤ ε)
    (hd : 0 < depth 0 p) (hh : 0 < height 0 p)
    (hs : projection θ p + ε * light (Real.sin (θ/2)) (-Real.cos (θ/2)) p < t) :
    p ∈ cone (tilted ε t θ) := by
  let G (q : Point) :=
    projection θ q + ε * light (Real.sin (θ/2)) (-Real.cos (θ/2)) q
  have hg : Continuous G := by unfold G projection light depth; fun_prop
  have h₁ : Continuous (depth 0) := by unfold depth; fun_prop
  rw [cone,mem_interior_iff_mem_nhds]
  filter_upwards [(h₁.continuousAt (x := p)).preimage_mem_nhds (Ioi_mem_nhds hd),
    (height_continuous hd).preimage_mem_nhds (Ioi_mem_nhds hh),
    (hg.continuousAt (x := p)).preimage_mem_nhds (Iio_mem_nhds hs)] with q hq hq' hv
  change 0 < depth 0 q at hq
  change 0 < height 0 q at hq'
  change G q < t at hv
  refine ⟨hq,hq',fun y => ?_⟩
  rw [tilted_split,div_le_iff₀ ht,mul_comm (price q y)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv.le (price_pos hq hq' y).le)
  unfold G
  rw [add_mul,mul_assoc,projection_light]
  refine add_le_add (light_bound hq hq' _ _ y) (mul_le_mul_of_nonneg_left ?_ he)
  simpa only [neg_mul,sub_neg_eq_add] using
    light_bound hq hq' (Real.sin (θ/2)) (-Real.cos (θ/2)) y

private theorem cap_le (ht : 0 < t) (hp : p ∈ cone (tilted 0 t θ)) :
    projection θ p ≤ t := by
  rw [projection_light]
  apply light_le ht (cone_depth hp) (cone_height hp)
  intro y
  simpa only [tilted_split,zero_mul,add_zero] using cone_le hp y

theorem tilted_zero (ht : 0 < t) (θ : ℝ) : cone (tilted 0 t θ) = cap t θ := by
  ext p
  constructor
  · intro hp
    refine ⟨cone_depth hp,cone_height hp,?_⟩
    let F (d : ℝ) : Point := (p.1-d,p.2.1,p.2.2+d)
    have hc : Continuous F := by unfold F; fun_prop
    have h0 : F 0 ∈ cone (tilted 0 t θ) := by simpa [F] using hp
    have he := hc.continuousAt.eventually ((isOpen_cone _).eventually_mem h0)
    obtain ⟨d,hd,hd'⟩ :=
      (eventually_mem_nhdsWithin.and (he.filter_mono nhdsWithin_le_nhds) :
        ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ F d ∈ cone (tilted 0 t θ)).exists
    have hi := cap_le ht hd'
    rw [show projection θ (F d) = projection θ p + d by
      simp only [projection,depth,F]; ring] at hi
    exact (lt_add_of_pos_right _ hd).trans_le hi
  · rintro ⟨hd,hh,hs⟩
    exact tilted_mem ht le_rfl hd hh (by simpa only [zero_mul,add_zero] using hs)

end UniqueCFT.Geometry.Sector
end
