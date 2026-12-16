module

public import UniqueCFT.Entropy.Pulse.CappedNet

/-! Local opening data in the spacetime net. The plane patch consists
of an opening and its core. The rest of the old tube already fits in
the new tube. The data include only a charge on this plane patch; the
global capped charge and closure are consequences of transport. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Capped

open Geometry Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {S : Wedge.System H} {Ω : H} {R a L : ℝ} {i j : Rails a L}

structure Notch (N : Net H) (Ω : H) (i j : Rails a L) (side : Bool) where
  core : Set Point
  hole : Set Point
  rest : Set Point
  core_open : IsOpen core
  core_nonempty : core.Nonempty
  hole_open : IsOpen hole
  hole_nonempty : hole.Nonempty
  rest_open : IsOpen rest
  core_le : core ⊆ rest
  hole_le : hole ⊆ i.capped
  inside : rest ⊆ j.capped
  separate : ∀ p ∈ hole, ∀ q ∈ rest, spacelike p q
  split : N.alg i.capped ≤ N.alg (rest ∪ hole)
  rejoin : ∃ T, Apart T (N.alg hole) ∧ join T (N.alg hole) = (N.alg core).commutant
  test : (spatialGain Ω).test (N.alg hole)
  cover : moving N j side ≤ join (moving N i side) (N.alg hole)
  finite : chargeAt Ω (moving N i side) (Algebra.cap (N.alg core) (N.alg hole)) (N.alg hole) ≠ ⊤

variable {side : Bool}

theorem Notch.decompose (d : Notch N Ω i j side) (hij : i ≤ j) :
    join (N.alg d.rest) (N.alg d.hole) = N.alg i.capped := by
  rw [← alg_union N d.rest_open d.hole_open]
  exact le_antisymm (N.mono (union_subset (d.inside.trans (Rails.capped_anti hij)) d.hole_le)) d.split

theorem Notch.closed (d : Notch N Ω i j side) (hl : Local N.alg) :
    ClosedOver (N.alg d.core) (N.alg d.hole) := by
  obtain ⟨T,ht,he⟩ := d.rejoin
  exact closedOver_of_rejoin
    ((show Apart (N.alg d.rest) (N.alg d.hole) from
      hl _ _ d.hole_open d.rest_open d.separate).mono (N.mono d.core_le) le_rfl) ht he

def Unchanged (i j : Rails a L) (side : Bool) : Prop :=
  if side then i.k = j.k else i.g = j.g

theorem Unchanged.eq (h : Unchanged i j side) (N : Net H) :
    fixed N i side = fixed N j side := by
  cases side
  · change i.g = j.g at h
    simp [fixed, moving, Rails.upper, h]
  · change i.k = j.k at h
    simp [fixed, moving, Rails.lower, h]

variable {s t : Rails (2*R) L}

theorem retreat_charge (d : RailSchedule N Ω R)
    (hs : s.Guarded) (ht : t.Guarded) (h : t ≤ s) (he : Unchanged s t side) :
    chargeAt Ω (moving N t side) (moving N s side) (fixed N s side) ≠ ⊤ := by
  cases side
  · exact (d.windows L).lower_finite (i := ⟨t,ht⟩) (j := ⟨s,hs⟩) h
  · rw [he.eq N]
    exact (d.windows L).upper_finite (i := ⟨t,ht⟩) (j := ⟨s,hs⟩) h

variable [TopologicalSpace.SeparableSpace H] (d : RailSchedule S.net Ω R) (D : CutData S)
    (h : CapSeams S.net (2*R) L) (v : Vacuum Ω) (hr : (spatialGain Ω).Represents Ω)

include d D h v hr

theorem retreat (hs : s.Guarded) (ht : t.Guarded) (hij : t ≤ s) (ho : Unchanged s t side)
    (hx : (S.net.alg s.capped).commutant = exterior S.net s) :
    (S.net.alg t.capped).commutant = exterior S.net t := by
  rw [split _ _ side] at hx ⊢
  rw [← ho.eq S.net]
  have hi := apart d.local_net t side
  have hj := rejoin D h ht side
  rw [← ho.eq S.net] at hi hj
  exact expand_of_retreat v hr hx (S.net.mono (Rails.capped_anti hij)) (moving_mono _ side hij)
    (d.cyclic _ s.open_capped hs.capped_nonempty) (cyclic d s side) (test d v hs side)
    hi (rail_apart d.local_net s side) hj (retreat_charge d hs ht hij ho)

theorem lift (hs : s.Guarded) (ht : t.Guarded) (hij : s ≤ t) (ho : Unchanged s t side)
    (n : Notch S.net Ω s t side)
    (hx : (S.net.alg s.capped).commutant = exterior S.net s) :
    (S.net.alg t.capped).commutant = exterior S.net t := by
  rw [split _ _ side] at hx ⊢
  rw [← ho.eq S.net]
  have hi := apart d.local_net t side
  have hj := rejoin D h ht side
  rw [← ho.eq S.net] at hi hj
  let z : Terrace Ω (S.net.alg s.capped) (S.net.alg t.capped) (moving S.net s side)
      (moving S.net t side) (fixed S.net s side) :=
    ⟨S.net.alg n.core,S.net.alg n.hole,S.net.alg n.rest,n.test,test d v hs side,
      d.cyclic _ n.core_open n.core_nonempty,d.cyclic _ n.hole_open n.hole_nonempty,
      cyclic d s side,S.net.mono n.core_le,n.decompose hij,
      d.local_net _ _ n.hole_open n.rest_open n.separate,n.closed d.local_net,
      S.net.mono n.inside,hi,rail_apart d.local_net s side,moving_mono _ side hij,
      n.cover,hj,n.finite⟩
  exact z.lift v hr hx

end UniqueCFT.Entropy.Pulse.Capped
end
