module

public import UniqueCFT.Entropy.Pulse.Platform
public import UniqueCFT.Entropy.Pulse.Cap
public import UniqueCFT.Entropy.WordTransport

/-! Lifting a flat part of one rail by first removing a larger opening.
The stationary test can include both caps. Only the finite charge of
the local opening against the original exterior is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B U V X : VonNeumannAlgebra H}

/-- The old tube is `A`, the new tube is `B`, the moving exterior
changes from `U` to `V`, and `X` is the stationary exterior.
A small plane patch in the old tube is split into `core` and `hole`. -/
structure Terrace (Ω : H) (A B U V X : VonNeumannAlgebra H) where
  core : VonNeumannAlgebra H
  hole : VonNeumannAlgebra H
  rest : VonNeumannAlgebra H
  test_hole : (spatialGain Ω).test hole
  test_fixed : (spatialGain Ω).test X
  cyclic_core : Cyclic core Ω
  cyclic_hole : Cyclic hole Ω
  cyclic_fixed : Cyclic X Ω
  core_le : core ≤ rest
  split : join rest hole = A
  separate : Apart rest hole
  closed : ClosedOver core hole
  inside : rest ≤ B
  fixed : Apart B X
  old : Apart U X
  grow : U ≤ V
  cover : V ≤ join U hole
  rejoin : join B X = V.commutant
  finite : chargeAt Ω U (cap core hole) hole ≠ ⊤

namespace Terrace

variable (d : Terrace Ω A B U V X)

theorem core_le_tube : d.core ≤ A :=
  d.core_le.trans ((le_join_left _ _).trans_eq d.split)

theorem hole_le_tube : d.hole ≤ A := (le_join_right _ _).trans_eq d.split

theorem exterior_le_box : A.commutant ≤ cap d.core d.hole := by
  exact anti ((join_mono d.core_le le_rfl).trans_eq d.split)

/-- Removing the larger patch computes the relative commutant exactly. -/
theorem remove (v : Vacuum Ω) (hr : (spatialGain Ω).Represents Ω)
    (he : A.commutant = join U X) :
    d.rest = cap (join U d.hole) X := by
  have hu := (le_join_left U X).trans_eq he.symm
  have ha : cap d.rest d.hole = A.commutant := by rw [cap,d.split]
  have hf : chargeAt Ω (cap d.rest d.hole) (cap d.core d.hole) d.hole ≠ ⊤ :=
    ne_top_of_le_ne_top d.finite (chargeAt_le_of_interval v.unit (hu.trans_eq ha.symm)
      le_rfl (cap_apart _ _) (cap_apart _ _))
  have hc := v.chain.transport v.dual hr d.core_le d.separate d.cyclic_core
    d.cyclic_hole d.test_hole d.closed hf
  rw [← hc.cap_cap_eq, ha, he, cap, cap, join_assoc, join_comm X d.hole, join_assoc]

/-- The estimate for filling the opening is paid by the same local
charge as its removal, without an estimate on the larger tube. -/
theorem fill_bound (v : Vacuum Ω) (he : A.commutant = join U X)
    (hd : d.rest = cap (join U d.hole) X) :
    chargeAt Ω d.rest B X ≤ chargeAt Ω U (cap d.core d.hole) d.hole := by
  have ha : Apart (join U X) d.hole := by
    rw [← he]
    exact anti d.hole_le_tube
  have hu := ha.mono (le_join_left _ _) le_rfl
  have hx := ha.mono (le_join_right _ _) le_rfl
  have hb : B ≤ cap V X := by
    have hv : Apart B V := (le_join_left _ _).trans_eq d.rejoin
    exact hv.join_right d.fixed
  have ht := d.old.join_left hx.symm
  have hs : chargeAt Ω U (join U d.hole) X = chargeAt Ω U (join U X) d.hole :=
    v.symmetric d.test_hole d.test_fixed hu.symm hx.symm d.old
  calc
    _ ≤ chargeAt Ω (cap (join U d.hole) X) (cap V X) X :=
      chargeAt_le_of_interval v.unit hd.symm.le hb (d.fixed.mono d.inside le_rfl) (cap_apart _ _)
    _ ≤ chargeAt Ω V (join U d.hole) X := v.dual d.cover ht d.test_fixed
    _ ≤ chargeAt Ω U (join U d.hole) X :=
      chargeAt_le_of_interval v.unit d.grow le_rfl (ht.mono d.cover le_rfl) ht
    _ = chargeAt Ω U (join U X) d.hole := hs
    _ ≤ _ := chargeAt_le_of_interval v.unit le_rfl (he.symm.le.trans d.exterior_le_box)
      hu (cap_apart _ _)

include d in
theorem lift (v : Vacuum Ω) (hr : (spatialGain Ω).Represents Ω)
    (he : A.commutant = join U X) :
    B.commutant = join V X := by
  have hd := d.remove v hr he
  have hc : ClosedOver d.rest X := by
    have hu : Apart (join U X) d.hole := by
      rw [← he]
      exact anti d.hole_le_tube
    have hh := d.old.join_left (hu.symm.mono le_rfl (le_join_right _ _))
    rw [hd]
    exact closed_cap hh
  have hf := ne_top_of_le_ne_top d.finite (d.fill_bound v he hd)
  have hf' := ne_top_of_le_ne_top hf (v.dual d.inside d.fixed d.test_fixed)
  have ht := v.chain.transport v.dual hr d.inside d.fixed (d.cyclic_core.mono d.core_le)
    d.cyclic_fixed d.test_fixed hc hf'
  rw [Gain.recover ht d.rejoin, cap, VonNeumannAlgebra.commutant_commutant]

end Terrace
/-- Retreating an exterior rail expands the tube. In this direction the
ordinary rail charge suffices without a geometric opening. -/
theorem expand_of_retreat (v : Vacuum Ω) (hr : (spatialGain Ω).Represents Ω)
    (he : A.commutant = join U X) (ha : A ≤ B) (hu : V ≤ U)
    (hA : Cyclic A Ω) (hX : Cyclic X Ω) (ht : (spatialGain Ω).test X)
    (hx : Apart B X) (ho : Apart U X) (hj : join B X = V.commutant)
    (hf : chargeAt Ω V U X ≠ ⊤) : B.commutant = join V X := by
  have h₀ : A = cap U X := by
    rw [cap, ← he, VonNeumannAlgebra.commutant_commutant]
  have hb : B ≤ cap V X := (show Apart B V from (le_join_left _ _).trans_eq hj).join_right hx
  have h₁ : chargeAt Ω A B X ≤ chargeAt Ω (cap U X) (cap V X) X :=
    chargeAt_le_of_interval v.unit h₀.symm.le hb (hx.mono ha le_rfl) (cap_apart _ _)
  have h₂ := ne_top_of_le_ne_top hf (h₁.trans (v.dual hu ho ht))
  have hc : ClosedOver A X := h₀.symm ▸ closed_cap ho
  have hd := v.chain.transport v.dual hr ha hx hA hX ht hc
    (ne_top_of_le_ne_top h₂ (v.dual ha hx ht))
  rw [Gain.recover hd hj, cap, VonNeumannAlgebra.commutant_commutant]

end UniqueCFT.Entropy.PulseWord.Algebra
end
