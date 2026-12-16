module

public import UniqueCFT.Lattice.Collar.Fill
public import UniqueCFT.Lattice.Collar.Levels
public import UniqueCFT.Lattice.Curve.OuterReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The full three-window union recovers the disk off a rectifiable
seam. All admissible terminal radii fit at once on sufficiently thin
annuli, uniformly in the common physical scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Metric Filter Entropy.Sweep
open scoped Topology

variable {s r t η u : ℝ}

theorem Valid.guard_seam (h : Valid s r t η) :
    Curve.OffSeam (Band.openWing s r t η false ∪ Band.openWing s r t η true ∪
      base s r t η) (ball 0 r) := by
  rw [union_comm _ (base s r t η),← union_assoc]
  refine ⟨_,h.both_seam,fun z hz => ⟨?_,fun hh => by_contra fun hn => hz ⟨hh,hn⟩⟩⟩
  rintro ((ha|ha)|ha)
  · exact h.base_ball ha
  · exact ha.1
  exact ha.1

theorem Sector.guard_radius (g : Sector t u) (hη : 0 < η) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ s > 0, ∃ a > 0, 2*a < (1+x)*s ∧ (1+x)*s-a/8 ≤ s ∧
      ∀ ρ ∈ levels a, 64*ρ ≤ u*((1+x)*s) ∧ 64*ρ ≤ η*((1+x)*s) := by
  have hu := g.vertical
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/32 by norm_num),
    Ioo_mem_nhdsGT (show 0 < u/1024 by positivity),
    Ioo_mem_nhdsGT (show 0 < η/1024 by positivity)] with x hx h₁ h₂ s hs
  have hp := hx.1
  refine ⟨8*x*s,by positivity,?_,by linarith,?_⟩
  · linarith only [mul_lt_mul_of_pos_right hx.2 hs,hs]
  intro ρ hρ
  have hh : s ≤ (1+x)*s := by linarith only [mul_pos hp hs]
  exact ⟨le_trans (by linarith only [hρ.2,mul_lt_mul_of_pos_right h₁.2 hs,mul_pos hp hs])
    (mul_le_mul_of_nonneg_left hh hu.le),
    le_trans (by linarith only [hρ.2,mul_lt_mul_of_pos_right h₂.2 hs,mul_pos hp hs])
      (mul_le_mul_of_nonneg_left hh hη.le)⟩

end UniqueCFT.Geometry.Collar.Band
end
