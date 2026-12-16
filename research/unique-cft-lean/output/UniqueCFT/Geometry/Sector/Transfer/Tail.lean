module

public import UniqueCFT.Geometry.Sector.Transfer.Both
public import UniqueCFT.Geometry.Sector.FrameTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The original two disks have a common quadratic leading term.
Every change supported away from the tails preserves that term.
At the intermediate cuts we keep the height restriction and compare
the resulting sets to the same two reference cones. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Transfer.Panel

open Wedge Filter Set
open scoped Topology

variable (p : Panel) {F : Profile}

private theorem tail (z : ℝ) :
    Tendsto (fun y : ℝ => parabola p.t z p.c y / y^2) atTop (𝓝 p.t) := by
  refine (quadratic_tail p.t (-2*p.t*z) (p.c+p.t*z^2)).congr fun y => ?_
  unfold parabola
  ring

private theorem pair_tail :
    Tendsto (fun y : ℝ => p.pair y / y^2) atTop (𝓝 p.t) := by
  have h := (p.tail p.z).min (p.tail p.center)
  rw [min_self] at h
  exact h.congr fun y => min_div_div_right (sq_nonneg y) _ _

private theorem change_zero : ∀ᶠ y in atTop, p.change y = 0 := by
  filter_upwards [eventually_ge_atTop (p.z+p.m)] with y hy
  rcases p.hs with h|h
  · exact p.change_right (by rw [u,h,one_mul]; linarith only [hy])
  · exact p.change_left (by rw [u,h,neg_one_mul]; linarith only [hy,p.hm])

theorem sector_Q : sector p.Q p.t⁻¹ = cone p.Q :=
  sector_eq_cone_of_limit p.ht (p.tail p.z)

theorem sector_pair : sector p.pair p.t⁻¹ = cone p.pair :=
  sector_eq_cone_of_limit p.ht p.pair_tail

theorem sector_Q_change : sector (p.Q - p.change) p.t⁻¹ = cone (p.Q - p.change) := by
  apply sector_eq_cone_of_growth (f := p.Q) p.ht (p.tail p.z)
  filter_upwards [p.change_zero] with y hy
  rw [Pi.sub_apply,hy,sub_zero]

theorem sector_pair_change :
    sector (p.pair - p.change) p.t⁻¹ = cone (p.pair - p.change) := by
  apply sector_eq_cone_of_growth (f := p.pair) p.ht p.pair_tail
  filter_upwards [p.change_zero] with y hy
  rw [Pi.sub_apply,hy,sub_zero]

theorem sector_both : sector p.both p.t⁻¹ = cone p.both := by
  apply sector_eq_cone_of_growth (f := p.Q) p.ht (p.tail p.z)
  filter_upwards [p.change_zero,p.other.change_zero] with y ha hb
  rw [both,Pi.inf_apply,Pi.sub_apply,Pi.sub_apply,ha,hb,sub_zero,inf_idem]

theorem band_of_le (hl : const p.c ≤ F) (hu : F ≤ p.Q) :
    cone p.Q ⊆ sector F p.t⁻¹ ∧ sector F p.t⁻¹ ⊆ cone (const p.c) :=
  ⟨p.sector_Q.symm.subset.trans (sector_anti hu _),inter_subset_left.trans (cone_anti hl)⟩

theorem band_half :
    cone p.Q ⊆ sector p.half p.t⁻¹ ∧ sector p.half p.t⁻¹ ⊆ cone (const p.c) :=
  p.band_of_le (p.lower p.tent_le_half) (p.half_le_pair.trans p.pair_le_Q)

theorem band_half_change :
    cone p.Q ⊆ sector (p.half - p.change) p.t⁻¹ ∧
      sector (p.half - p.change) p.t⁻¹ ⊆ cone (const p.c) :=
  p.band_of_le (p.lower_change p.tent_le_half)
    ((p.change_le _).trans (p.half_le_pair.trans p.pair_le_Q))

theorem band_tent :
    cone p.Q ⊆ sector p.tent p.t⁻¹ ∧ sector p.tent p.t⁻¹ ⊆ cone (const p.c) :=
  p.band_of_le (p.lower le_rfl) (p.tent_le_pair.trans p.pair_le_Q)

theorem band_tent_change :
    cone p.Q ⊆ sector (p.tent - p.change) p.t⁻¹ ∧
      sector (p.tent - p.change) p.t⁻¹ ⊆ cone (const p.c) :=
  p.band_of_le (p.lower_change le_rfl) ((p.change_le _).trans (p.tent_le_pair.trans p.pair_le_Q))

end UniqueCFT.Geometry.Sector.Transfer.Panel
end
