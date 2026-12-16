module

public import UniqueCFT.Entropy.Pulse.RailRemote
public import UniqueCFT.Geometry.Pulse.RailGuard

/-!
The family of two-sided Lipschitz changes with stationary shoulders,
restricted to its legal indices before taking any signed increments.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Metric Set

open PulseWord.Algebra TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {a L : ℝ}

open Filter

/-- Only the two exterior wedges and the two kinds of planar tail
need compactly supported tests. No approximation is requested for
arbitrary spacetime regions. -/
structure RailTests (N : Net H) (a L : ℝ) : Prop where
  upper : ∀ i : Rails.GuardedPair a L, Nonempty (CompactTests N i.val.upper)
  lower : ∀ i : Rails.GuardedPair a L, Nonempty (CompactTests N i.val.lower)
  cap : Nonempty (CompactTests N (tails a L))
  distant : ∀ n, Nonempty (CompactTests N (remote a n))

namespace RailTests

theorem of_bounded [SeparableSpace H]
    (hm : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → Approximable (N.alg U)) :
    RailTests N a L where
  upper i := (locallyApproximable_of_bounded N hm).tests i.val.open_upper
  lower i := (locallyApproximable_of_bounded N hm).tests i.val.open_lower
  cap := (locallyApproximable_of_bounded N hm).tests (open_tails _ _)
  distant n := (locallyApproximable_of_bounded N hm).tests (open_remote _ n)

variable (h : RailTests N a L) (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)

theorem approx {U : Set Point} (ht : Nonempty (CompactTests N U)) :
    Approximable (N.alg U) :=
  ⟨ht.some.seq, ht.some.matrices⟩

def data (h : RailTests N a L) (hl : Local N.alg) : RailData H (Rails.GuardedPair a L) where
  upper i := N.alg i.val.upper
  lower i := N.alg i.val.lower
  cap := N.alg (tails a L)
  upper_mono _ _ h := N.mono (Rails.upper_mono h)
  lower_mono _ _ h := N.mono (Rails.lower_mono h)
  common := Rails.guarded_common
  apart i := hl _ _ i.val.open_lower i.val.open_upper
    (fun _ hp _ hq => space_symm (Rails.apart hq hp))
  upper_cap i := hl _ _ (open_tails _ _) i.val.open_upper
    (fun _ hp _ hq => space_symm (Rails.upper_tails hq hp))
  lower_cap i := hl _ _ (open_tails _ _) i.val.open_lower
    (fun _ hp _ hq => space_symm (Rails.lower_tails hq hp))
  upper_test i := approx (h.upper i)
  lower_test i := approx (h.lower i)
  cap_test := approx h.cap

include h hl hc in
theorem upper_test (i : Rails.GuardedPair a L) : (spatialGain Ω).test (N.alg i.val.upper) :=
  (h.upper i).some.test hl hc i.val.open_upper
    (upper_exterior N hl hc i.val) i.val.upper_reserve.spare

include h hl hc in
theorem lower_test (i : Rails.GuardedPair a L) : (spatialGain Ω).test (N.alg i.val.lower) :=
  (h.lower i).some.test hl hc i.val.open_lower
    (lower_exterior N hl hc i.val) i.val.lower_reserve.spare

include h hl hc in
theorem tails_test (i : Rails.GuardedPair a L) : (spatialGain Ω).test (N.alg (tails a L)) :=
  h.cap.some.test hl hc (open_tails _ _)
    ((hc i.val.upper i.val.open_upper i.val.upper_reserve.nonempty).mono
      (hl _ _ (open_tails _ _) i.val.open_upper
        (fun _ hp _ hq => space_symm (Rails.upper_tails hq hp))))
    (tails_reserve i.val.pos L).spare

include h hl in
theorem remote_tests (n : ℕ) :
    Nonempty (TailTests (N.alg (remote a n)) (fun i => N.alg (remote a i))) := by
  obtain ⟨t⟩ := h.distant n
  refine ⟨⟨t.seq, t.matrices, fun i => ?_⟩⟩
  obtain ⟨K,hK,_,hs⟩ := t.support i
  exact (compact_apart_remote N hl a hK).mono fun _ he => hs.trans he

include h hl hc in
theorem windows
    (rejoin : ∀ {i j : Rails.GuardedPair a L}, i ≤ j → ∃ T, Apart T (N.alg j.val.upper) ∧
      join T (N.alg j.val.upper) = (N.alg i.val.lower).commutant)
    (once : ∀ {i j : Rails.GuardedPair a L}, i ≤ j → ∃ n, chargeAt Ω (N.alg j.val.lower).commutant
      (N.alg i.val.lower).commutant (N.alg (remote a n)) ≠ ⊤)
    (window : ∀ {i j : Rails.GuardedPair a L}, i ≤ j → ∀ᶠ n in atTop, ∃ R : VonNeumannAlgebra H,
      R ≤ N.alg j.val.upper ∧ FiniteInfo Ω R (truncateRail (N.alg i.val.lower) (N.alg (remote a n))) ∧
      chargeAt Ω R (N.alg j.val.upper) (N.alg i.val.lower) ≠ ⊤)
    (upper_finite : ∀ {i j : Rails.GuardedPair a L}, i ≤ j →
      chargeAt Ω (N.alg i.val.upper) (N.alg j.val.upper) (join (N.alg i.val.lower) (N.alg (tails a L))) ≠ ⊤)
    (lower_finite : ∀ {i j : Rails.GuardedPair a L}, i ≤ j →
      chargeAt Ω (N.alg i.val.lower) (N.alg j.val.lower) (join (N.alg j.val.upper) (N.alg (tails a L))) ≠ ⊤) :
    RailWindows Ω (h.data hl) (fun n => N.alg (remote a n)) where
  antitone := antitone_remote N a
  tests := h.remote_tests hl
  inside i := remote_inside N i.val
  clears i := remote_clears N hl a i.val.open_lower
  reserve i := remote_reserve N hl hc a i.val.open_lower i.val.lower_reserve.nonempty
  exterior i := lower_exterior N hl hc i.val
  upper := h.upper_test hl hc
  rejoin := rejoin
  once := once
  window := window
  upper_finite := upper_finite
  lower_finite := lower_finite


end RailTests
end UniqueCFT.Entropy.Pulse
end
