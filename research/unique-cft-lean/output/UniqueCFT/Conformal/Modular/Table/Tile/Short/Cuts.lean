module

public import UniqueCFT.Conformal.Modular.Table.Tile.Short.Eight
public import UniqueCFT.Entropy.Pulse.Extension.Replacement
import Mathlib.Tactic.Linarith

/-! Control of all three physical cuts by the signed caps of bounded
straight-ended words. The exact replacement formula is used only after
extending both arms to eight steps. No infinite straight arm is used
in the comparison of the two geometries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile.Tested

open Geometry.Pulse Geometry.Wedge Entropy.Pulse Entropy.PulseWord Entropy.PulseWord.Algebra
open Entropy.Sweep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H}
    {R h τ k g e : ℝ} {s : Speed R h τ k} {r : RailSchedule N Ω R} {v : Vacuum Ω}
    (ht : Tested r v s) (hd : ArmLaw (netContact Ω (planeNet N) R) g)
    (he : ∀ w : Path, Path.Straight w → (Path.endpoint w).length ≤ 16 →
      |(r.scale v s).signed w| ≤ e)

include ht hd he

theorem straight_eight {p q : Path}
    (hp : Path.endpoint p = Path.horizontal 8) (hq : Path.endpoint q = Path.horizontal 8) :
    entries N Ω R h τ k p q ≤ netContact Ω (planeNet N) R (8*h) (8*h) + 3*e := by
  obtain ⟨_,d⟩ := ht.fixed hd
  have ep : Path.endpoint (Path.flats 2) = Path.endpoint p := by
    rw [Path.endpoint_flats,hp]
  have eq : Path.endpoint (Path.flats 2) = Path.endpoint q := by
    rw [Path.endpoint_flats,hq]
  have hpq : Path.endpoint (p++q) = Path.horizontal 16 := by
    rw [Path.endpoint_append,hp,hq,Path.join_horizontal]
  have h₁ := he p ⟨_,hp⟩ (by rw [hp]; decide)
  have h₂ := he q ⟨_,hq⟩ (by rw [hq]; decide)
  have h₃ := he (p++q) ⟨_,hpq⟩ (by rw [hpq]; decide)
  rw [Path.Local.straight_charge d.replace d.merge d.flat.cap ep eq,entries_eight _ _ _ _ _ s.step]
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).2]

theorem short_of_words :
    Path.Short (entries N Ω R h τ k) (r.scale v s).signed (flatCost N Ω R) (8*h) (3*e) := by
  have hh : 0 ≤ 8*h := mul_nonneg (by norm_num) s.step.le
  have heq : netContact Ω (planeNet N) R (8*h) (8*h) =
      Path.shortCost (flatCost N Ω R) (8*h) := by
    rw [hd.defect hh hh,Path.shortCost,flatCost,two_mul,two_mul]
  refine short_of_eight (fun l p q w hp hq => ?_)
    (he _ Path.straight_period (by rw [Path.endpoint_period]; decide))
  rw [← heq]
  exact (ht.pad l p q w).trans (ht.straight_eight hd he hp hq)

end UniqueCFT.Modular.Table.Tile.Tested
end
