module

public import UniqueCFT.Geometry.Pulse.RailReserve
public import UniqueCFT.Entropy.Pulse.RailNet
public import UniqueCFT.Entropy.Pulse.Construction

/-!
Compact tests of the distant planar tails and of the two exterior
wedges. No compact-support hypothesis on the operators themselves is
needed. Each factor lies in the algebra of one compact spacetime set.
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


include hl hc in
omit [SeparableSpace H] in
theorem upper_exterior (s : Rails a L) : Cyclic (N.alg s.upper).commutant Ω :=
  (hc s.lower s.open_lower s.lower_reserve.nonempty).mono
    (hl _ _ s.open_upper s.open_lower (fun _ hp _ hq => Rails.apart hp hq))

include hl hc in
omit [SeparableSpace H] in
theorem lower_exterior (s : Rails a L) : Cyclic (N.alg s.lower).commutant Ω :=
  (hc s.upper s.open_upper s.upper_reserve.nonempty).mono
    (hl _ _ s.open_lower s.open_upper (fun _ hp _ hq => space_symm (Rails.apart hq hp)))

include hl hm hc in
theorem upper_test (s : Rails a L) : (spatialGain Ω).test (N.alg s.upper) :=
  (locallyApproximable_of_bounded N hm).test hl hc s.open_upper
    (upper_exterior N hl hc s) s.upper_reserve.spare

include hl hm hc in
theorem lower_test (s : Rails a L) : (spatialGain Ω).test (N.alg s.lower) :=
  (locallyApproximable_of_bounded N hm).test hl hc s.open_lower
    (lower_exterior N hl hc s) s.lower_reserve.spare

include hl hm hc in
theorem tails_test (s : Rails a L) : (spatialGain Ω).test (N.alg (tails a L)) :=
  (locallyApproximable_of_bounded N hm).test hl hc (open_tails _ _)
    ((hc s.upper s.open_upper s.upper_reserve.nonempty).mono
      (hl _ _ (open_tails _ _) s.open_upper (fun _ hp _ hq => space_symm (Rails.upper_tails hq hp))))
    (tails_reserve s.pos L).spare

omit [SeparableSpace H] in
theorem antitone_remote (a : ℝ) : Antitone (fun n => N.alg (remote a n)) :=
  fun _ _ h => N.mono (remote_anti a h)

omit [SeparableSpace H] in
theorem remote_inside (s : Rails a L) : ∀ᶠ n in atTop, N.alg (remote a n) ≤ N.alg s.lower :=
  s.eventually_remote_inside.mono fun _ he => N.mono he

include hl in
omit [SeparableSpace H] in
theorem compact_apart_remote (a : ℝ) {K : Set Point} (hK : IsCompact K) :
    ∀ᶠ n in atTop, Apart (N.alg K) (N.alg (remote a n)) := by
  obtain ⟨R, _, he⟩ := hK.isBounded.exists_pos_norm_lt
  have hi : K ⊆ ball (0 : Point) R := fun p hp => by
    rw [mem_ball, dist_zero_right]
    exact he p hp
  filter_upwards [eventually_remote a (isCompact_closedBall (0 : Point) R)] with n hn
  exact (N.mono hi).trans (hl _ _ (open_remote _ _) isOpen_ball
    (fun _ hp _ hq => space_symm (hn _ (ball_subset_closedBall hq) _ hp)))

include hl hm in
theorem remote_tests (a : ℝ) (n : ℕ) :
    Nonempty (TailTests (N.alg (remote a n)) (fun i => N.alg (remote a i))) := by
  obtain ⟨t⟩ := (locallyApproximable_of_bounded N hm).tests (open_remote a n)
  refine ⟨⟨t.seq, t.matrices, fun i => ?_⟩⟩
  obtain ⟨K,hK,_,hs⟩ := t.support i
  exact (compact_apart_remote N hl a hK).mono fun _ he => hs.trans he

include hl in
omit [SeparableSpace H] in
theorem eventually_truncated (a : ℝ) {V K : Set Point} (hK : IsCompact K) (hi : K ⊆ V) :
    ∀ᶠ n in atTop, N.alg K ≤ truncateRail (N.alg V) (N.alg (remote a n)) :=
  (compact_apart_remote N hl a hK).mono fun _ he => le_meet.mpr ⟨N.mono hi, he⟩

include hl in
omit [SeparableSpace H] in
theorem remote_clears (a : ℝ) {V : Set Point} (ho : IsOpen V) :
    Clears (N.alg V) (fun n => N.alg (remote a n)) := by
  apply N.generate _ _ ho
  intro p hp
  obtain ⟨K,hK,hpK,hKV⟩ := exists_compact_subset ho hp
  exact ⟨interior K, isOpen_interior, hpK, (N.mono interior_subset).trans
    (limitHull.eventual (eventually_truncated N hl a hK hKV))⟩

include hl hc in
omit [SeparableSpace H] in
theorem remote_reserve (a : ℝ) {V : Set Point} (ho : IsOpen V) (hne : V.Nonempty) :
    ∀ᶠ n in atTop, Cyclic (truncateRail (N.alg V) (N.alg (remote a n))) Ω := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨K,hK,hpK,hKV⟩ := exists_compact_subset ho hp
  exact (eventually_truncated N hl a hK hKV).mono fun _ he =>
    (hc _ isOpen_interior ⟨p,hpK⟩).mono ((N.mono interior_subset).trans he)


end UniqueCFT.Entropy.Pulse
end
