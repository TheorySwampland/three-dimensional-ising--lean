module

public import UniqueCFT.Entropy.Pulse.RailRemote

/-!
The actual common planar truncation of the lower rails satisfies all
compact-test, separation and cyclicity conditions. The remaining
premises are the geometric rejoining identity and four quantitative
finiteness estimates.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Metric Set

open PulseWord.Algebra TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (N : Net H)
    (hl : Local N.alg)
    (hm : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → Approximable (N.alg U))

open Filter

variable {Ω : H} (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    {a L : ℝ}

include hl hm hc in
theorem railWindows (a L : ℝ)
    (rejoin : ∀ {i j : Rails a L}, i ≤ j → ∃ T, Apart T (N.alg j.upper) ∧
      join T (N.alg j.upper) = (N.alg i.lower).commutant)
    (once : ∀ {i j : Rails a L}, i ≤ j → ∃ n, chargeAt Ω (N.alg j.lower).commutant
      (N.alg i.lower).commutant (N.alg (remote a n)) ≠ ⊤)
    (window : ∀ {i j : Rails a L}, i ≤ j → ∀ᶠ n in atTop, ∃ R : VonNeumannAlgebra H,
      R ≤ N.alg j.upper ∧ FiniteInfo Ω R (truncateRail (N.alg i.lower) (N.alg (remote a n))) ∧
      chargeAt Ω R (N.alg j.upper) (N.alg i.lower) ≠ ⊤)
    (upper_finite : ∀ {i j : Rails a L}, i ≤ j →
      chargeAt Ω (N.alg i.upper) (N.alg j.upper) (join (N.alg i.lower) (N.alg (tails a L))) ≠ ⊤)
    (lower_finite : ∀ {i j : Rails a L}, i ≤ j →
      chargeAt Ω (N.alg i.lower) (N.alg j.lower) (join (N.alg j.upper) (N.alg (tails a L))) ≠ ⊤) :
    RailWindows Ω (railData N hl hm a L) (fun n => N.alg (remote a n)) where
  antitone := antitone_remote N a
  tests := remote_tests N hl hm a
  inside := remote_inside N
  clears i := remote_clears N hl a i.open_lower
  reserve i := remote_reserve N hl hc a i.open_lower i.lower_reserve.nonempty
  exterior := lower_exterior N hl hc
  upper := upper_test N hl hm hc
  rejoin := rejoin
  once := once
  window := window
  upper_finite := upper_finite
  lower_finite := lower_finite


end UniqueCFT.Entropy.Pulse
end
