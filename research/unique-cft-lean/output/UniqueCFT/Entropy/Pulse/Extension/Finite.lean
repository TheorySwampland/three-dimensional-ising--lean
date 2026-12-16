module

public import UniqueCFT.Entropy.Pulse.Extension.Segment

/-! Propagate finiteness across a replacement of a marked subpath.
Using two identical completions in the change-path property is enough.
No finiteness of a distant cut is assumed here. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H} {R h τ k : ℝ}
    {u : Frames N Ω h τ k} {c : DiskSeam u R} {V : RailMotion N Ω R}
    {s : Speed R h τ k} {d : RailSchedule N Ω R} {v : Vacuum Ω}
    {ι : Type} [Preorder ι] {l p q r : Path}

namespace Deformation

variable (x : Deformation c V s l p q r ι)
    (hr : (spatialGain Ω).Represents Ω)
    (hg : Gluing N R h τ k) (hd : TubeDuality N s)
    (hw : Path.Straight (l++p++r))

include hr hg hd hw

theorem first_finite :
    (x.placement d v).loss x.first ≠ ⊤ ↔ full N Ω R h τ k l p ≠ ⊤ ∧
      full N Ω R h τ k (l++p) r ≠ ⊤ :=
  c.placement_finite V v hr hg (x.rejoins d v) rfl
    (d.outer_eq v s hw (hd hw) _ rfl x.initial_upper x.initial_lower)

theorem last_finite (he : Path.endpoint p = Path.endpoint q) :
    (x.placement d v).loss x.last ≠ ⊤ ↔ full N Ω R h τ k l q ≠ ⊤ ∧
      full N Ω R h τ k (l++q) r ≠ ⊤ := by
  have eq := Path.endpoint_wrap he l r
  have hw' : Path.Straight (l++q++r) := by
    obtain ⟨n,hn⟩ := hw
    exact ⟨n,eq.symm.trans hn⟩
  have hl : duration h (l++q++r) = duration h (l++p++r) := by rw [duration, ← eq]; rfl
  exact c.placement_finite V v hr hg (x.rejoins d v) (c.station_eq V he l r)
    (d.outer_eq v s hw' (hd hw') _ hl x.final_upper x.final_lower)

end Deformation

namespace Stages

variable (hpair : Stages c V s d v)
    (hr : (spatialGain Ω).Represents Ω)
    (hg : Gluing N R h τ k) (hd : TubeDuality N s)

include hpair hr hg hd

theorem change_finite (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r))
    (hl : full N Ω R h τ k l p ≠ ⊤) (ht : full N Ω R h τ k (l++p) r ≠ ⊤) :
    full N Ω R h τ k l q ≠ ⊤ ∧ full N Ω R h τ k (l++q) r ≠ ⊤ := by
  obtain ⟨A,B,_,_,x,y,hxy⟩ := hpair he l r l r hw hw
  have hi : finiteLoss (x.placement d v) (y.placement d v) (x.first,y.first) :=
    ⟨(x.first_finite hr hg hd hw).mpr ⟨hl,ht⟩,(y.first_finite hr hg hd hw).mpr ⟨hl,ht⟩⟩
  exact (x.last_finite hr hg hd hw he).mp (((hxy.finite v).mp hi).1)

theorem pair_finite {l' r' : Path} (h₁ : Path.endpoint l = Path.endpoint l')
    (h₂ : Path.endpoint r = Path.endpoint r') (hl : Path.Straight l) (hr' : Path.Straight r)
    (hf : full N Ω R h τ k l r ≠ ⊤) : full N Ω R h τ k l' r' ≠ ⊤ := by
  have hu : (spatialGain Ω).cut.Realizes (full N Ω R h τ k) := c.cuts.realizes v
  have ht : full N Ω R h τ k l' r ≠ ⊤ := by
    have hm : Path.Straight ([]++l++r) := hl.append hr'
    exact (hpair.change_finite hr hg hd h₁ hm (by rw [hu.nil_left]; exact ENNReal.zero_ne_top) hf).2
  have hl' : Path.Straight l' := by
    obtain ⟨n,hn⟩ := hl
    exact ⟨n,h₁.symm.trans hn⟩
  have hm : Path.Straight (l'++r++[]) := by simpa only [List.append_nil] using hl'.append hr'
  exact (hpair.change_finite hr hg hd h₂ hm ht (by rw [hu.nil_right]; exact ENNReal.zero_ne_top)).1

end Stages
end UniqueCFT.Entropy.Pulse
end
