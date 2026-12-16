module

public import UniqueCFT.Entropy.Pulse.Extension.Replacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The full charge of adjoining a single pulse grows at most linearly
in the number of earlier strokes. Complete each arm separately, then
use the two marked replacements to express the resulting charge in
terms of a straight cut and three signed caps. The finiteness required
for replacement has already been obtained from the straight cuts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Path

theorem Local.balanced_bound {d : Path → Path → ℝ} {I : Path → ℝ}
    (hl : Local (net d I)) (hm : MergeLaw d) (hz : ∀ m, I (flats m) = 0)
    {B C : ℝ} (hb : 0 ≤ B)
    (hflat : ∀ m n : ℕ, d (flats m) (flats n) ≤ B * (m : ℝ))
    (hc : ∀ w : Path, Straight w → |I w| ≤ C * (1 + w.length : ℝ)) (p q : Path) :
    d (balancedPath p) (balancedPath q) ≤
      4 * B * (p.length : ℝ) + C * (3 + 8 * (p.length : ℝ) + 8 * (q.length : ℝ)) := by
  rw [Local.straight_charge hl hm hz (balanced_flat p) (balanced_flat q)]
  have hd := (hflat (endpoint p).length (endpoint q).length).trans
    (mul_le_mul_of_nonneg_left
      (show ((endpoint p).length : ℝ) ≤ 4 * (p.length : ℝ) from
        by exact_mod_cast endpoint_length_bound p) hb)
  have hs := balanced_straight p
  have ht := balanced_straight q
  have h₀ := (abs_le.mp (hc _ (hs.append ht))).2
  have h₁ := (abs_le.mp (hc _ hs)).1
  have h₂ := (abs_le.mp (hc _ ht)).1
  simp only [List.length_append,balanced_length,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h₀ h₁ h₂
  linarith only [hd,h₀,h₁,h₂]

end UniqueCFT.Entropy.PulseWord.Path

namespace UniqueCFT.Entropy.Pulse.Stages

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Sweep
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H} {R h τ k g : ℝ}
    {u : Frames N Ω h τ k} {c : DiskSeam u R} {V : RailMotion N Ω R}
    {s : Speed R h τ k} {d : RailSchedule N Ω R} {v : Vacuum Ω}
    (hpair : Stages c V s d v)
    (hr : (spatialGain Ω).Represents Ω) (hg : Gluing N R h τ k)
    (hd : TubeDuality N s) (hf : ContactBound Ω (planeNet N) R g)

include hpair hr hg hd hf

/-- Linear control of a cut between two arbitrary paths, including
paths containing flat strokes. -/
theorem full_le {C : ℝ}
    (hc : ∀ w : Path, Path.Straight w → |(d.scale v s).signed w| ≤ C * (1 + w.length : ℝ))
    (p q : Path) : full N Ω R h τ k p q ≤
      ENNReal.ofReal (4 * (4 * h * |g|) * (p.length : ℝ) +
        C * (3 + 8 * (p.length : ℝ) + 8 * (q.length : ℝ))) := by
  have hu : (spatialGain Ω).cut.Realizes (full N Ω R h τ k) := c.cuts.realizes v
  have he := hpair.full_finite hr hg hd hf
  let D := fun p q => (full N Ω R h τ k p q).toReal
  have hm : MergeLaw D := v.chain.mergeLaw v.symmetric hu he
  have hl : Path.Local (Path.net D (d.scale v s).signed) :=
    hpair.local_of_contact hr hg hd hf
  have hh := s.step
  have hflat (m n : ℕ) : D (Path.flats m) (Path.flats n) ≤ (4*h*|g|)*(m : ℝ) := by
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (full_flat_bound hh hf hu m n)).trans_eq
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  refine (Path.balanced_le hu (v.chain.cut_chain v.symmetric) p q).trans ?_
  have hbound := Path.Local.balanced_bound hl hm (d.scale v s).flat_zero
    (by positivity : 0 ≤ 4*h*|g|) hflat hc p q
  exact (ENNReal.ofReal_toReal (he _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal hbound)

theorem extension
    (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Path, Path.Straight w →
      |(d.scale v s).signed w| ≤ C * (1 + w.length : ℝ)) :
    Extension N Ω R h τ k := by
  obtain ⟨C,hC,hc⟩ := hc
  have hh := s.step
  refine ⟨4 * (4 * h * |g|) + 11*C,by positivity,fun p i => ?_⟩
  refine (hpair.full_le hr hg hd hf hc p [i]).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [List.length_singleton,Nat.cast_one]
  linarith only [mul_nonneg hC (Nat.cast_nonneg (α := ℝ) p.length),
    mul_nonneg hh.le (abs_nonneg g)]

end UniqueCFT.Entropy.Pulse.Stages
end
