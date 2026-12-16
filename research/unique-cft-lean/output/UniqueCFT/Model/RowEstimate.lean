module

public import UniqueCFT.Model.Rows
public import UniqueCFT.Conformal.Modular.Table.Tile.Short.Cuts
public import UniqueCFT.Conformal.Modular.Table.Tile.Short.Result
public import UniqueCFT.Entropy.Pulse.Extension
public import UniqueCFT.Entropy.Pulse.Short.Period
import UniqueCFT.Conformal.Strict.Result

/-! Use the same signed costs for finite replacement, the long
unmarked cap, and every marked cap. At each fixed velocity the
three short cuts are controlled uniformly by straight words of
endpoint length at most sixteen. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse Sweep PulseWord PulseWord.Algebra
open UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Table Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H}
    {R g h τ k z : ℝ} {φ : ℝ → ℝ}

theorem Stages.tested {s : Speed R h τ k} {u : Frames N Ω h τ k}
    {c : DiskSeam u R} {V : RailMotion N Ω R} {r : RailSchedule N Ω R}
    {v : Vacuum Ω} (d : Stages c V s r v)
    (b : Short.Budget r v φ) (hg : Gluing N R h τ k) (hd : TubeDuality N s)
    (hf : ContactBound Ω (planeNet N) R g) {n : ℕ}
    (he : Geometry.Pulse.Short.fraction n = 1 - R * |k|) : Tile.Tested r v s := by
  have hr : (spatialGain Ω).Represents Ω := spatialRepresents v.unit
  have hx := d.extension hr hg hd hf (b.coarse s he)
  exact Tile.tested_of_synchronized (d.synchronized hr hg hd hx) hg hd hx (b.linear s he)

namespace SharedRows

variable {G : Ground H} {r : RailSchedule G.net G.vacuum R} {v : Vacuum G.vacuum}

/-- One dyadic speed and one sequence of shrinking pulse sizes.
The cap price depends on the speed index only. -/
theorem scale (hR : 0 < R)
    (a : ArmLaw (netContact G.vacuum (planeNet G.net) R) g)
    (b : Short.Budget r v φ) (l : Short.Line r v z)
    {n : ℕ} (hn : 0 < n)
    (ht : ∀ j, Tile.Tested r v (speed hR hn j)) :
    Nonempty (RowScale r v (shoulder n) (velocity R n) (-z + Short.error R φ n)) := by
  obtain ⟨e, he, hw⟩ := b.short_words hR (shoulder_pos n) (shoulder_lt hn) (subluminal hR hn) 16
  have hk := velocity_pos hR hn
  refine ⟨⟨hk, step, fun j => 3 * e (step j), 8, by norm_num, step_small, ?_, ?_⟩⟩
  · simpa only [Function.comp_def, mul_zero, mul_div_assoc] using
      (he.comp step_small).const_mul 3
  · filter_upwards [step_small.eventually hw] with j hj
    let s := speed hR hn j
    exact ⟨s, ht j, b.guard l s (margin hR hn) hk (mean_margin hR n),
      b.modified l s (margin hR hn) hk (mean_margin hR n),
      (ht j).short_of_words a (hj s)⟩

theorem of_budget (hR : 0 < R) (V : RailMotion G.net G.vacuum R)
    (a : ArmLaw (netContact G.vacuum (planeNet G.net) R) g)
    (b : Short.Budget r v φ) (l : Short.Line r v z)
    (ht : ∀ n : ℕ, ∀ hn : 0 < n, ∀ j, Tile.Tested r v (speed hR hn j)) :
    SharedRows G v R z :=
  ⟨hR, r, ⟨V⟩, Short.error R φ, b.error_tendsto, fun n hn => scale hR a b l hn (ht n hn)⟩

end SharedRows
end UniqueCFT.Entropy.Pulse
end
