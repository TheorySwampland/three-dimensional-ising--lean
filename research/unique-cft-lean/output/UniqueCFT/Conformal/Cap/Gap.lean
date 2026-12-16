module

public import UniqueCFT.Conformal.Cap.GapSlope
import Mathlib.Tactic.Positivity

/-! The scalar charge is nonnegative and independent of both the height
and the vertical offset. The forward and reflected cuts give the same
charge whenever the two readings in question are finite. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Geometry.Wedge Filter Set
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N : VonNeumannAlgebra H} {G : Ground H} (K : Kinematics G)
    {f : Profile} {a t r : ℝ}

def capCharge (K : Kinematics G) (ξ : H) : ℝ :=
  max 0 (limUnder (𝓝[>] (0:ℝ)) (coneSlope K ξ))

theorem capCharge_nonneg (ξ : H) : 0 ≤ capCharge K ξ := le_max_left _ _

theorem flat_le_cap_profile (b : ℝ) (ht : 0 < t) :
    const b ≤ const b + quad t⁻¹ := by
  apply le_add_of_nonneg_right
  intro y
  change 0 ≤ quad t⁻¹ y
  rw [quad_apply]
  positivity

theorem cap_charge_eq (b : ℝ) (ht : 0 < t)
    (hw : Regular G.vacuum ξ (G.net.cut (const b)))
    (hc : Regular G.vacuum ξ (G.net.cut (const b + quad t⁻¹))) :
    t * (value G.vacuum ξ (G.net.cut (const b)) -
      value G.vacuum ξ (G.net.cut (const b + quad t⁻¹))) = capCharge K ξ := by
  have hi := hc.mono hw (G.net.cut_anti (flat_le_cap_profile b ht))
  rw [capCharge,(gap_slope K b ht hw hc).limUnder_eq,
    max_eq_right (mul_nonneg ht.le (sub_nonneg.mpr hi))]

theorem reflected_cap_charge_eq (b : ℝ) (ht : 0 < t)
    (hw : Regular G.vacuum ξ (reflectedCut G (const b)))
    (hc : Regular G.vacuum ξ (reflectedCut G (const b + quad t⁻¹))) :
    t * (value G.vacuum ξ (reflectedCut G (const b)) -
      value G.vacuum ξ (reflectedCut G (const b + quad t⁻¹))) = capCharge K ξ := by
  have hi := hc.mono hw (G.net.mono (Set.preimage_mono (region_anti (flat_le_cap_profile b ht))))
  rw [capCharge,(reflected_gap_slope K b ht hw hc).limUnder_eq,
    max_eq_right (mul_nonneg ht.le (sub_nonneg.mpr hi))]

include K in
theorem cap_gap (ξ : H) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ b t : ℝ, 0 < t →
      (Regular G.vacuum ξ (G.net.cut (const b)) →
        Regular G.vacuum ξ (G.net.cut (const b + quad t⁻¹)) →
        t * (value G.vacuum ξ (G.net.cut (const b)) -
          value G.vacuum ξ (G.net.cut (const b + quad t⁻¹))) = q) ∧
      (Regular G.vacuum ξ (reflectedCut G (const b)) →
        Regular G.vacuum ξ (reflectedCut G (const b + quad t⁻¹)) →
        t * (value G.vacuum ξ (reflectedCut G (const b)) -
          value G.vacuum ξ (reflectedCut G (const b + quad t⁻¹))) = q) :=
  ⟨capCharge K ξ,capCharge_nonneg K ξ,
    fun b _ ht => ⟨cap_charge_eq K b ht,reflected_cap_charge_eq K b ht⟩⟩

end UniqueCFT.Entropy.Sector
end
