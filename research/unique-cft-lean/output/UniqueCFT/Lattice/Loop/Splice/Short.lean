module

public import UniqueCFT.Entropy.Loop.Splice.Scale
public import UniqueCFT.Entropy.Loop.Splice.Guard
public import UniqueCFT.Entropy.Loop.Splice.Slice
public import UniqueCFT.Lattice.Loop.Anchor.Radius
public import UniqueCFT.Lattice.Loop.Splice.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A short-wing reading of order o(b) suffices. The cost of the
swept region is exactly in lattice units before the angular limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open MeasureTheory Real Set Filter Metric Anchor QFTModel.Ising3D
open scoped Topology

variable {ν : CriticalState} {t : ℕ → ℝ} {β s ε : ℝ}

def Estimate (ν : CriticalState) (t : ℕ → ℝ) (ε b : ℝ) :=
  ∀ (g : Bend) (r : ℝ), Guard g r b → ∀ᶠ n in atTop,
    exchange (planeEntropy ν) (magnify (exp (t n)) g.active)
      (magnify (exp (t n)) (g.filled r)) (magnify (exp (t n)) (g.flip (g.filled r))) < ε*b

def Short (ν : CriticalState) (t : ℕ → ℝ) :=
  ∀ ε, 0 < ε → ∀ᶠ b in 𝓝[>] (0:ℝ), Estimate ν t ε b

def small (ν : CriticalState) (t : ℕ → ℝ) (ε b r : ℝ) :=
  ∃ᶠ L in atTop, ∀ᶠ n in atTop,
    Curve.reading (planeEntropy ν) (exp (t n)) (ball 0 r) (backward r b L) (forward r b) < ε*b

theorem small.estimate (ht : Tendsto t atTop atTop) (he : 0 < ε)
    (h : ∀ r, 0 < r → small ν t ε β r) : Estimate ν t (3*ε) β := by
  intro g r hw
  have hn : Tendsto (fun n => exp (t n)) atTop atTop := tendsto_exp_atTop.comp ht
  rw [mul_assoc]
  exact hw.bound ν hn (fun _ => exp_pos _) (mul_pos he hw.size) (h r hw.reserve.pos)

theorem Estimate.slice
    (hβ : β ∈ Ioc 0 threshold) (hs : s ∈ Icc (1/2:ℝ) 6)
    (hk : Estimate ν t ε (1024*β)) :
    ∀ᶠ n in atTop, Splice.slice (planeEntropy ν) (exp (t n)) β s ≤ 393216*ε := by
  obtain ⟨g,hg,ha,hw⟩ := exists_guard (by linarith only [hs.1] : 0 < s) hβ
  filter_upwards [hk g _ hw] with n h
  rw [g.stretch_active (exp_pos (t n)),g.stretch_filled (exp_pos (t n)),
    g.stretch_far (exp_pos (t n))] at h
  have hu := slice_le (ha.stretch (exp_pos (t n))) (hw.reserve.stretch (exp_pos (t n)))
    (planeStripEntropy ν) (planeEntropy_horizontalFlip ν) (planeExteriorDecay ν) (exp_pos (t n))
    (show (g.stretch (exp_pos (t n))).T = exp (t n) * s by rw [← hg]; rfl) hs
  refine hu.trans ((mul_le_mul_of_nonneg_left h.le
    (div_nonneg (by norm_num) hβ.1.le)).trans_eq ?_)
  have hp := hβ.1
  field_simp
  ring

end UniqueCFT.Entropy.Sweep.Splice
end
