module

public import UniqueCFT.Geometry.Sector.Transfer.InvertCorners
public import UniqueCFT.Geometry.Sector.FrameTail
import Mathlib.Tactic.Linarith

/-! The first transfer between two disks. All four transformed
sectors agree with their full cones because the quadratic parts of
the two disks agree, including after the bounded perturbation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Transfer.Panel

open Wedge
variable (p : Panel)

theorem inverse_lower_tail {r : ℝ} (hr : 0 ≤ r) :
    p.inverseT*r^2 + (-2*p.t*p.m)*r + 0 ≤ (p.inversePair - p.inverseChange) r := by
  have hm := mul_nonneg (mul_nonneg p.ht.le p.hm.le) hr
  have ht := p.inverseChange_le r
  rw [Pi.sub_apply, le_sub_iff_add_le, inversePair, Pi.inf_apply]
  apply le_min
  · rw [inverseQ]
    rcases p.hs with h|h <;> rw [h] <;> linarith only [hm,ht]
  · rw [inverseR, inverseQ]
    rcases p.hs with h|h <;> rw [h] <;> linarith only [hm,ht]

theorem inverse_sector {F : Profile} (h : p.inversePair - p.inverseChange ≤ F) :
    sector F p.inverseT⁻¹ = cone F :=
  sector_eq_cone_of_tail p.inverseT_pos
    ⟨-2*p.t*p.m, 0, 0, fun r hr => (p.inverse_lower_tail hr).trans (h r)⟩

theorem swap :
    ∃ (a b w : ℝ) (A B C D : Profile),
      0 < a ∧ 0 < b ∧
      FrameChange p.pivot (p.pair - p.change) A ∧
      FrameChange p.pivot (p.Q - p.change) B ∧
      FrameChange p.pivot p.pair C ∧ FrameChange p.pivot p.Q D ∧
      EitherCorners a b w A B C D ∧
      sector A b⁻¹ = cone A ∧ sector B b⁻¹ = cone B ∧
      sector C b⁻¹ = cone C ∧ sector D b⁻¹ = cone D := by
  have hq : p.inversePair ≤ p.inverseQ := inf_le_left
  have hp : p.inversePair - p.inverseChange ≤ p.inversePair :=
    fun r => sub_le_self _ (p.inverseChange_nonneg r)
  exact ⟨_, _, _, _, _, _, _, p.inverseC_pos, p.inverseT_pos,
    p.inversePair_frame.sub p.inverseChange_frame, p.inverseQ_frame.sub p.inverseChange_frame,
    p.inversePair_frame, p.inverseQ_frame, p.inverse_corners,
    p.inverse_sector le_rfl, p.inverse_sector (sub_le_sub hq le_rfl),
    p.inverse_sector hp, p.inverse_sector (hp.trans hq)⟩

end UniqueCFT.Geometry.Sector.Transfer.Panel
end
