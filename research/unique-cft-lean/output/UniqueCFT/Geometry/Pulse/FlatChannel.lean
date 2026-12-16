module

public import UniqueCFT.Geometry.Pulse.Capped
public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Tactic.Linarith

/-! For a flat pair, all pieces are developments of ordinary windows
at time zero. The open spacelike complement of a development is the
development of the exterior of the closed plane window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

theorem develop_inter (U V : Set ℂ) :
    develop (U ∩ V) = develop U ∩ develop V :=
  Set.ext fun _ => subset_inter_iff

/-- Causal complements are open. Equality on a null boundary is
excluded by translating both points along the time-zero plane. -/
theorem develop_exterior (U : Set ℂ) :
    develop (closure U)ᶜ = interior {p | ∀ q ∈ develop U, spacelike p q} := by
  refine Set.Subset.antisymm
    (interior_maximal ?_ (isOpen_develop isClosed_closure.isOpen_compl)) ?_
  · intro p hp q hq
    exact spacelike_develop (disjoint_compl_left.mono_right subset_closure) hp hq
  · intro p hp z hz hu
    let f (y : ℂ) : Point :=
      (p.1 + (y.im-z.im),p.2.1 + (y.re-z.re),p.2.2 + (y.im-z.im))
    have hf : Continuous f := by unfold f; fun_prop
    have hm : z ∈ f ⁻¹' interior {p | ∀ q ∈ develop U, spacelike p q} := by
      simpa [f] using hp
    obtain ⟨y,hy,he⟩ := mem_closure_iff.mp hu _ (isOpen_interior.preimage hf) hm
    have hs : ∀ q ∈ develop U, spacelike (f y) q := interior_subset hy
    have ht := hs (plane y) (show y ∈ plane ⁻¹' develop U by rwa [plane_develop])
    apply mem_shadow.mp hz
    simp only [spacelike, f, plane] at ht
    unfold spacelike plane
    dsimp only
    linarith only [ht]

def below (a : ℝ) : Set ℂ := {z | z.im < a}
def above (a : ℝ) : Set ℂ := {z | a < z.im}
def band (a : ℝ) := above 0 ∩ below a

theorem develop_below_plane (a : ℝ) :
    develop (below a) = {p | p.1 < a ∧ p.2.2 < a} := by
  ext p
  refine ⟨fun hp => ⟨hp (otherFoot_mem p),hp (foot_mem p)⟩,?_⟩
  intro hp z hz
  exact lt_of_not_ge fun h => mem_shadow.mp hz
    (add_pos_of_pos_of_nonneg
      (mul_pos_of_neg_of_neg (sub_neg.mpr (hp.1.trans_le h)) (sub_neg.mpr (hp.2.trans_le h)))
      (sq_nonneg _))

theorem develop_above_plane (a : ℝ) :
    develop (above a) = {p | a < p.1 ∧ a < p.2.2} := by
  ext p
  refine ⟨fun hp => ⟨hp (otherFoot_mem p),hp (foot_mem p)⟩,?_⟩
  intro hp z hz
  exact lt_of_not_ge fun h => mem_shadow.mp hz
    (add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (h.trans_lt hp.1)) (sub_pos.mpr (h.trans_lt hp.2))) (sq_nonneg _))

namespace Rails

variable {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)

theorem flat_upper_plane : (flat ha hL).upper = develop (below 0) := by
  change reflect ⁻¹' region (-(0 : ℝ → ℝ)) = _
  rw [neg_zero]
  change reflect ⁻¹' region (Wedge.const 0) = _
  rw [region_const,develop_below_plane]
  ext p
  simp [reflect]

theorem flat_lower_plane : (flat ha hL).lower = develop (above a) := by
  change shiftRail a ⁻¹' region (Wedge.const a) = _
  rw [region_const,develop_above_plane]
  ext p
  simp [shiftRail]

theorem flat_channel : (flat ha hL).channel = develop (band a) := by
  change region (Wedge.const 0) ∩ shiftRail a ⁻¹' (reflect ⁻¹' region (Wedge.const (-a))) = _
  rw [region_const, region_const, band, develop_inter, develop_above_plane, develop_below_plane]
  ext p
  simp [shiftRail, reflect]

theorem flat_capped :
    (flat ha hL).capped = develop (band a ∩ (closure (tailWindow a L))ᶜ) := by
  rw [capped, flat_channel, develop_inter, develop_exterior]
  rfl

end Rails
end UniqueCFT.Geometry.Pulse
end
