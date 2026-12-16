module

public import UniqueCFT.Conformal.Strict.Result
public import UniqueCFT.Entropy.Pulse.AffineMatch
public import UniqueCFT.Entropy.Pulse.Cap

/-! Two relative-commutant transports at a fixed opening. Start with
a geometric window K and its algebraic hull Q. Rejoining the opening
inside K need not give any a priori duality statement for K. The
finite cost first transports the opening to the full half-plane and
then transports the exterior to the hull. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {U B K E W X : VonNeumannAlgebra H}

structure FixedOpening (Ω : H) (U B K E : VonNeumannAlgebra H) : Prop where
  apart : Apart U B
  small : K ≤ cap U B
  base : join K B = U.commutant
  inside : E ≤ K
  split : join (cap K.commutant E) E = K
  spare : Cyclic (cap K.commutant E) Ω
  opening : Cyclic E Ω
  outer : Cyclic B Ω
  opening_test : (spatialGain Ω).test E
  outer_test : (spatialGain Ω).test B
  finite : chargeAt Ω U K.commutant E ≠ ⊤

namespace FixedOpening

variable (d : FixedOpening Ω U B K E)

include d

theorem stays : E ≤ cap U B := d.inside.trans d.small

theorem separated : Apart E B := (cap_apart U B).mono d.stays le_rfl

theorem baseline : Apart U E :=
  (anti (d.inside.trans ((le_join_left K B).trans_eq d.base))).trans'
    (by rw [VonNeumannAlgebra.commutant_commutant])

theorem room : cap K.commutant E ≤ cap (join U E) B := by
  have hh : (cap U B).commutant = join U B := VonNeumannAlgebra.commutant_commutant _
  have he := cap_anti (anti d.small) E
  rwa [hh,cap,cap,join_assoc,join_comm B E,← join_assoc] at he

theorem core_cyclic : Cyclic (cap (join U E) B) Ω := d.spare.mono d.room

theorem opening_finite (v : Vacuum Ω) : chargeAt Ω U (join U E) B ≠ ⊤ := by
  have he : join U B ≤ K.commutant := Apart.symm d.small
  have h := v.symmetric d.opening_test d.outer_test d.baseline.symm d.separated d.apart
  rw [show chargeAt Ω U (join U E) B = chargeAt Ω U (join U B) E from h]
  have hK : Apart K.commutant E := anti d.inside
  exact ne_top_of_le_ne_top d.finite
    (chargeAt_le_of_interval v.unit le_rfl he d.baseline hK)

theorem core_finite (v : Vacuum Ω) :
    chargeAt Ω (cap (join U E) B) (cap U B) B ≠ ⊤ :=
  ne_top_of_le_ne_top (d.opening_finite v)
    (v.dual (le_join_left _ _) (d.apart.join_left d.separated) d.outer_test)

variable [TopologicalSpace.SeparableSpace H]

theorem expand_window (v : Vacuum Ω) :
    join (cap K.commutant E) B = cap U E := by
  have h : join (join (cap K.commutant E) B) E = U.commutant := by
    rw [join_assoc,join_comm B E,← join_assoc,d.split,d.base]
  exact spatial_expand v.unit (le_join_left _ _)
    ((cap_apart _ _).join_left d.separated.symm) d.spare d.opening d.opening_test
    (anti d.inside) rfl (by rw [d.split,VonNeumannAlgebra.commutant_commutant]) h d.finite

theorem expand_core (v : Vacuum Ω) :
    join (cap (join U E) B) B = cap U E := by
  refine le_antisymm (join_le.mpr ⟨anti (le_join_left _ _),?_⟩)
    ((d.expand_window v).symm.le.trans (join_mono d.room le_rfl))
  exact (d.apart.join_left d.separated).symm

theorem expand_exterior (v : Vacuum Ω) :
    join (cap (join U E) B) E = cap U B := by
  have he : join (join (cap (join U E) B) E) B = U.commutant := by
    refine le_antisymm (join_le.mpr ⟨join_le.mpr ⟨?_,d.baseline.symm⟩,d.apart.symm⟩) ?_
    · exact anti ((le_join_left U E).trans (le_join_left _ _))
    rw [join_assoc,join_comm E B,← join_assoc,d.expand_core v,← d.expand_window v,
      join_assoc,join_comm B E,← join_assoc,d.split,d.base]
  exact spatial_expand v.unit (le_join_left _ _)
    ((cap_apart _ _).join_left d.separated) d.core_cyclic d.outer d.outer_test
    (d.apart.join_left d.separated) rfl (d.expand_core v) he (d.opening_finite v)

theorem relative (v : Vacuum Ω) (hu : U ≤ W) (hx : X ≤ B)
    (he : join (cap U B) X = W.commutant) :
    join (cap (join U E) B) X = cap W E := by
  have h : join (join (cap (join U E) B) X) E = W.commutant := by
    rw [join_assoc,join_comm X E,← join_assoc,d.expand_exterior v,he]
  have hm : W ≤ join U B := by
    have hw : Apart W (cap U B) := Apart.symm ((le_join_left _ _).trans_eq he)
    rwa [Apart,cap,VonNeumannAlgebra.commutant_commutant] at hw
  have hK : Apart K.commutant E := anti d.inside
  have ht : Apart (join U B) E := d.baseline.join_left d.separated.symm
  have hc : cap (join U E) B = cap (join U B) E := by
    rw [cap,cap,join_assoc,join_comm E B,← join_assoc]
  have hf : chargeAt Ω W (join U B) E ≠ ⊤ :=
    ne_top_of_le_ne_top d.finite
      (chargeAt_le_of_interval v.unit hu (Apart.symm d.small) (ht.mono hm le_rfl) hK)
  have hc' : Apart (cap (join U E) B) E := by rw [hc]; exact cap_apart _ _
  exact spatial_expand v.unit (le_join_left _ _)
    (hc'.join_left (d.separated.symm.mono hx le_rfl))
    d.core_cyclic d.opening d.opening_test ht hc (d.expand_exterior v) h hf

end FixedOpening
end UniqueCFT.Entropy.PulseWord.Algebra
end
