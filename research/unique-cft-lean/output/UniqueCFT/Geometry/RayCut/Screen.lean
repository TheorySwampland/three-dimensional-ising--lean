module

public import UniqueCFT.Geometry.RayCut.Step
import Mathlib.Tactic.Linarith

/-! The two infinite side curves constrain the whole open swept domain.
No division by a vanishing lower-rail slope enters the error bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Pulse Wedge Set

variable {R h τ k d e : ℝ} {A : Set Point}

/-- A domain whose points see both infinitely continued rim trajectories
at spacelike separation. -/
def Screened (R h τ k : ℝ) (A : Set Point) : Prop :=
  IsOpen A ∧ ∀ p ∈ A, 0 < p.1 ∧ p.1 < 2 * R ∧ ∀ t : ℝ,
    spacelike p (railFrame R (cap R true t (bend h τ k t) (drift h τ k t) R)) ∧
    spacelike p (railFrame R (cap R true t (bend h τ k t) (drift h τ k t) (-R)))

theorem Screened.channel_subset (hs : Screened R h τ k A)
    (hR : 0 < R) (hd : 0 < d) (hh : 0 < h) (ht : 0 < τ) (ht' : τ < 1 / 4)
    (hspeed : R * |k| < 1) (hk : mean τ k = (R + d)⁻¹) :
    A ⊆ channel (2 * R)
      (fun y => y ^ 2 / (2 * R + d) - |k| * h ^ 2)
      (fun y => 2 * R + y ^ 2 / d + |k| * h ^ 2) := by
  refine subset_inter (interior_maximal ?_ hs.1) ?_
  · intro p hp
    obtain ⟨hq, _, hv⟩ := hs.2 p hp
    refine ⟨hq, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := tip_surjective (k := k) hh ht ht' R (by rwa [abs_of_pos hR]) y
    refine (step_envelopes hR hd hh ht ht' hk x).1.trans ?_
    rw [cover, ← sub_le_iff_le_add', le_div_iff₀ hq]
    have h₁ := (hv x).1
    rw [railFrame_upper] at h₁
    simp only [spacelike, sub_zero] at h₁
    linarith only [h₁]
  · let F : Point ≃ₜ Point :=
      { toFun := reflect ∘ shiftRail (2 * R)
        invFun := shiftRail (-(2 * R)) ∘ reflect
        left_inv := by intro x; simp [shiftRail, reflect]
        right_inv := by intro x; simp [shiftRail, reflect]
        continuous_toFun := continuous_reflect.comp (continuous_shiftRail _)
        continuous_invFun := (continuous_shiftRail _).comp continuous_reflect }
    let l (y : ℝ) := 2 * R + y ^ 2 / d + |k| * h ^ 2
    change A ⊆ F ⁻¹' interior (raw (-l))
    rw [F.preimage_interior]
    refine interior_maximal ?_ hs.1
    intro p hp
    obtain ⟨_, hq, hv⟩ := hs.2 p hp
    have hp' : 0 < -(p.1 - 2 * R) := neg_pos.mpr (sub_neg.mpr hq)
    refine ⟨hp', fun y => ?_⟩
    obtain ⟨x, hx⟩ := tip_surjective (k := k) hh ht ht' (-R) (by rwa [abs_neg, abs_of_pos hR]) y
    simp only [neg_mul, ← sub_eq_add_neg] at hx
    subst y
    change -l _ ≤ -p.2.2 + (p.2.1 - _) ^ 2 / -(p.1 - 2 * R)
    refine (neg_le_neg (step_envelopes hR hd hh ht ht' hk x).2).trans ?_
    rw [← sub_le_iff_le_add', le_div_iff₀ hp']
    have h₂ := (hv x).2
    rw [railFrame_lower] at h₂
    simp only [spacelike] at h₂
    linarith only [h₂]

end UniqueCFT.Geometry.RayCut
end
