module

public import UniqueCFT.Entropy.FiniteArm.Extension
public import UniqueCFT.Conformal.Modular.Table.Tile.Short.Eight
public import UniqueCFT.Conformal.Modular.Table.Tile.Short.Result
import UniqueCFT.Conformal.Strict.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative measurement tables for a positive step. The finite-arm
bound controls every flat cut at that step and permits all of the marked
replacements before any limit in the step length is taken. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge Entropy Entropy.FiniteArm
open Entropy.Pulse Entropy.PulseWord Entropy.PulseWord.Algebra Entropy.Sweep Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H}
    {R h τ k b e z : ℝ} {s : Speed R h τ k} {r : RailSchedule N Ω R} {v : Vacuum Ω}
    {u : Frames N Ω h τ k} {c : DiskSeam u R} {V : RailMotion N Ω R}
    {G : ℝ → ℝ}

theorem tested_of_finite (a : FiniteContact N Ω R) (d : Stages c V s r v)
    (g : Gluing N R h τ k) (t : TubeDuality N s) (q : Short.Budget r v G)
    {n : ℕ} (hm : fraction n = 1-R*|k|) : Tested r v s := by
  have hr : (spatialGain Ω).Represents Ω := spatialRepresents v.unit
  exact tested_of_synchronized (a.synchronized d hr g t) g t
    (a.extension d hr g t (q.coarse s hm)) (q.linear s hm)

namespace Tested

variable (ht : Tested r v s) (hd : Law (netContact Ω (planeNet N) R))
    (he : ∀ w : Path, Path.Straight w → (Path.endpoint w).length ≤ 16 →
      |(r.scale v s).signed w| ≤ e)

include ht hd

theorem fixed_finite :
    ∃ a, Path.Fixed (entries N Ω R h τ k) (r.scale v s).signed (flatCost N Ω R) h a := by
  obtain ⟨_,c⟩ := ht.seam
  obtain ⟨a,d,hq⟩ := ht.costs
  rw [← hq]
  exact ⟨a, fixed_table (d.table s.step (c.cuts.realizes v)) v hd s.step⟩

include he

theorem straight_finite {p q : Path}
    (hp : Path.endpoint p = Path.horizontal 8) (hq : Path.endpoint q = Path.horizontal 8) :
    entries N Ω R h τ k p q ≤ netContact Ω (planeNet N) R (8*h) (8*h) + 3*e := by
  obtain ⟨_,d⟩ := ht.fixed_finite hd
  have ep : Path.endpoint (Path.flats 2) = Path.endpoint p := by rw [Path.endpoint_flats,hp]
  have eq : Path.endpoint (Path.flats 2) = Path.endpoint q := by rw [Path.endpoint_flats,hq]
  have hpq : Path.endpoint (p++q) = Path.horizontal 16 := by
    rw [Path.endpoint_append,hp,hq,Path.join_horizontal]
  have h₁ := he p ⟨_,hp⟩ (by rw [hp]; decide)
  have h₂ := he q ⟨_,hq⟩ (by rw [hq]; decide)
  have h₃ := he (p++q) ⟨_,hpq⟩ (by rw [hpq]; decide)
  rw [Path.Local.straight_charge d.replace d.merge d.flat.cap ep eq, entries_eight _ _ _ _ _ s.step]
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).2]

theorem short_finite :
    Path.Short (entries N Ω R h τ k) (r.scale v s).signed (flatCost N Ω R) (8*h) (3*e) := by
  have hh : 0 ≤ 8*h := mul_nonneg (by norm_num) s.step.le
  have hq : netContact Ω (planeNet N) R (8*h) (8*h) =
      Path.shortCost (flatCost N Ω R) (8*h) := by
    rw [hd.defect hh hh,Path.shortCost,flatCost,two_mul,two_mul]
  refine short_of_eight (fun l p q w hp hq' => ?_)
    (he _ Path.straight_period (by rw [Path.endpoint_period]; decide))
  rw [← hq]
  exact (ht.pad l p q w).trans (ht.straight_finite hd he hp hq')

theorem finite_table (hb : limsup (Path.capRate (r.scale v s).signed h) atTop ≤ b) :
    ∃ T : Path.Table Ω (netContact Ω (planeNet N) R) h b,
      Path.Short T.loss T.signed (flatCost N Ω R) (8*h) (3*e) := by
  obtain ⟨_,d,hq⟩ := ht.costs
  obtain ⟨_,c⟩ := ht.seam
  rw [← hq] at hb
  let u : Costs N Ω R h τ k b :=
    ⟨d.signed,d.openings,d.extend,d.coarse,d.flat_zero,hb⟩
  refine ⟨u.table s.step (c.cuts.realizes v),?_⟩
  change Path.Short (entries N Ω R h τ k) d.signed _ _ _
  rw [hq]
  exact ht.short_finite hd he

end Tested

end UniqueCFT.Modular.Table.Tile
end
