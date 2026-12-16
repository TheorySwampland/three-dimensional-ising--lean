module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Rise
public import UniqueCFT.Lattice.Loop.Splice.Inward.ChamberShrink
public import UniqueCFT.Lattice.Curve.OuterReading
import Mathlib.Tactic.Linarith

/-! Growth of the central chamber. The projected shell has a circular
seam, which does not change its closure. Both circular margins become
strict after the change of parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Rise

open Set

variable {p : Track} {x y k : ℝ} {z : ℂ} (h : Rise p x y k)
include h

theorem chamber_grow (hz : z ∈ closure h.start.core) :
    lift p.r p.b k z ∈ h.finish.chamber := by
  obtain ⟨hx,hy,hl,hu⟩ := h.start.chamber_closed (closure_mono h.start.core_chamber hz)
  change |z.re| ≤ x/2 at hx
  change |z.im| ≤ 4*x at hy
  have hp := (zero_lt_one.trans h.step).le
  refine ⟨?_,?_,h.floor hl,h.upper_disk hu⟩
  · change |(lift p.r p.b k z).re| < y/2
    rw [lift_re,abs_lt]
    constructor <;> linarith only [h.wide,h.margin,
      mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hp,mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hp]
  change |(lift p.r p.b k z).im| < 4*y
  rw [lift_im,abs_lt]
  constructor <;> linarith only [h.wide,h.margin,
    mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hp,mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hp]

theorem core_grow (hz : z ∈ closure h.start.core)
    (_hd : lift p.r p.b k z ∈ interior
      (closure (h.finish.center ∪ h.finish.addition false ∪ h.finish.addition true))) :
    lift p.r p.b k z ∈ interior (closure h.finish.core) :=
  interior_maximal (subset_closure.trans
    (h.finish.chamber_seam.symm.closure_le h.finish.chamber_open))
      h.finish.chamber_open (h.chamber_grow hz)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Rise
end
