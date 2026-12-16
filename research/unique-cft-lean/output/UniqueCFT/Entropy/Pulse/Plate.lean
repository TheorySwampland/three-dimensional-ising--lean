module

public import UniqueCFT.Entropy.Pulse.RampChain
public import UniqueCFT.Entropy.Pulse.Cap

/-!
# Reading an opening from local joins

The segment is split into a marked box and its fixed remainder.
Relative closure is needed only for each box against this remainder.
The two exterior identities and spatial tests then follow from the
segment identities and cyclicity of the smaller box.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {w : Wedge (spatialGain Ω)} {P Q : VonNeumannAlgebra H}

def Wedge.background (w : Wedge (spatialGain Ω)) := join w.B (join w.L w.R)

theorem Wedge.initial_exterior (w : Wedge (spatialGain Ω)) :
    w.A₀.commutant = join w.U₀ w.background := by
  rw [w.segment₀, cap, VonNeumannAlgebra.commutant_commutant, join_assoc]
  rfl

theorem Wedge.final_exterior (w : Wedge (spatialGain Ω)) :
    w.A₁.commutant = join w.U₁ w.background := by
  rw [w.segment₁, cap, VonNeumannAlgebra.commutant_commutant, join_assoc]
  rfl

/-- The marked rectangle is measured before and after the change
on the same local slice. -/
structure Plate (w : Wedge (spatialGain Ω)) (P Q : VonNeumannAlgebra H) where
  rest : VonNeumannAlgebra H
  split_old : join Q rest = w.A₀
  split_new : join P rest = w.A₁
  separate : Apart Q rest
  closed_old : ClosedOver Q rest
  closed_new : ClosedOver P rest
  rejoin_old : join w.A₀ w.background = w.U₀.commutant
  rejoin_new : join w.A₁ w.background = w.U₁.commutant
  test : (spatialGain Ω).test rest
  cyclic : Cyclic P Ω

namespace Plate

variable (p : Plate w P Q)

include p in
theorem inside : P ≤ w.A₁ := (le_join_left _ _).trans_eq p.split_new

theorem outside : p.rest ≤ w.A₁ := (le_join_right _ _).trans_eq p.split_new

theorem first : join w.U₀ (join w.background p.rest) = Q.commutant := by
  have he := p.closed_old.rejoin
  rw [cap,p.split_old,w.initial_exterior,join_assoc] at he
  exact he

theorem last : join w.U₁ (join w.background p.rest) = P.commutant := by
  have he := p.closed_new.rejoin
  rw [cap,p.split_new,w.final_exterior,join_assoc] at he
  exact he

theorem old : join Q (join w.background p.rest) = w.U₀.commutant := by
  rw [join_comm w.background, ← join_assoc,p.split_old,p.rejoin_old]

theorem new : join P (join w.background p.rest) = w.U₁.commutant := by
  rw [join_comm w.background, ← join_assoc,p.split_new,p.rejoin_new]

include p in
theorem subset : P ≤ Q := by
  have hu := anti (join_mono w.grow (le_refl (join w.background p.rest)))
  rwa [p.first,p.last,VonNeumannAlgebra.commutant_commutant,
    VonNeumannAlgebra.commutant_commutant] at hu

theorem moving : Apart w.U₁ p.rest :=
  Apart.mono ((le_join_left _ _).trans_eq w.final_exterior.symm : Apart w.U₁ w.A₁)
    le_rfl p.outside

theorem fixed : Apart w.background w.A₁ :=
  (le_join_right _ _).trans_eq w.final_exterior.symm

variable [TopologicalSpace.SeparableSpace H]

def opening (p : Plate w P Q) (v : Vacuum Ω) : Opening w where
  rest := p.rest
  outside := p.moving
  separate := (fixed (w := w)).mono le_rfl p.outside
  test := p.test
  test_all := spatial_test_join v.unit w.test_fixed w.test_arms w.fixed_arms
    (p.cyclic.mono ((fixed (w := w)).symm.mono p.inside le_rfl))

theorem rectangle (p : Plate w P Q) (v : Vacuum Ω) : (p.opening v).Rectangle P Q := by
  have hx := (fixed (w := w)).symm.mono p.inside le_rfl
  have hy := p.separate.mono p.subset le_rfl
  exact ⟨spatial_test_join v.unit (p.opening v).test_all p.test
    ((fixed (w := w)).mono le_rfl p.outside) (p.cyclic.mono (hx.join_right hy)),
    p.first,p.last,p.old,p.new⟩

end Plate
end UniqueCFT.Entropy.PulseWord.Algebra
end
