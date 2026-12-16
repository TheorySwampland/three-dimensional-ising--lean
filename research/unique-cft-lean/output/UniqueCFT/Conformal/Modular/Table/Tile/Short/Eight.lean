module

public import UniqueCFT.Conformal.Modular.Table.Tile.Fixed
public import UniqueCFT.Entropy.Pulse.Extension.Padding
public import UniqueCFT.Entropy.FiniteArm.Physical
import Mathlib.Tactic.Linarith

/-! Each of the three short period cuts can be enlarged to two
balanced eight-step paths. The central disk and the cut stay fixed
during the two outward extensions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Pulse Geometry.Wedge Entropy.Pulse Entropy.PulseWord Entropy.PulseWord.Algebra
open Entropy.Sweep
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k g e : ℝ} {s : Speed R h τ k}

theorem entries_eight (N : Net H) (Ω : H) (R τ k : ℝ) (hh : 0 < h) :
    entries N Ω R h τ k (Path.flats 2) (Path.flats 2) =
      netContact Ω (planeNet N) R (8*h) (8*h) := by
  have h₈ : 0 < 8*h := by positivity
  rw [entries,full,pathArm_flats,pathArm_flats,netContact_eq _ _ _ h₈ h₈,cutContact_zero,
    show 4 * ((2:ℕ):ℝ) * h = 8*h by norm_num]
  rfl

theorem short_of_eight {d : Path → Path → ℝ} {I : Path → ℝ} {F : ℝ → ℝ}
    (hb : ∀ (l p q r : Path), Path.endpoint (l++p) = Path.horizontal 8 →
      Path.endpoint (q++r) = Path.horizontal 8 → d p q ≤ Path.shortCost F (8*h) + 3*e)
    (hc : |I (Path.pulses period)| ≤ e) : Path.Short d I F (8*h) (3*e) := by
  let x := Stroke.pulse true
  let y := Stroke.pulse false
  refine ⟨hb [x,y,y,x,x,y,y] [x] [y,y,x] [x,x,x,y,y] ?_ ?_,
    hb [y,x,x,y,y,x,x] [y] [y,x] [x,y,y,x,x,y] ?_ ?_,
    hb [y,x,x,y,y,x,x] [y] [x] [y,y,x,x,y,y,x] ?_ ?_,?_⟩
  all_goals first | (unfold x y; decide) | linarith only [hc,abs_nonneg (I (Path.pulses period))]

namespace Tested

variable [TopologicalSpace.SeparableSpace H] {r : RailSchedule N Ω R} {v : Vacuum Ω}

theorem pad (ht : Tested r v s) (l p q w : Path) :
    entries N Ω R h τ k p q ≤ entries N Ω R h τ k (l++p) (q++w) := by
  obtain ⟨_,c⟩ := ht.seam
  exact ENNReal.toReal_mono (ht.finite _ _)
    ((c.cuts.realizes v).pad_le (v.chain.cut_chain v.symmetric) l p q w)

end Tested
end UniqueCFT.Modular.Table.Tile
end
