module

public import UniqueCFT.Entropy.Contact.Motion
public import UniqueCFT.Entropy.WordPlatform
public import UniqueCFT.Entropy.WordVacuum

/-!
# Transporting a rectangular opening to its local frame

The remainder travels with the segment by the same vacuum-preserving
unitary. The full rectangular charge can also be read with the two
interior algebras as the varying inclusion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {w w' : Wedge (spatialGain Ω)} {o : Opening w} {o' : Opening w'}

theorem chargeAt_fixed (u : Motion H) (hΩ : ‖Ω‖ = 1) (he : u Ω = Ω)
    (P Q X : VonNeumannAlgebra H) :
    chargeAt Ω (conjugate u P) (conjugate u Q) (conjugate u X) = chargeAt Ω P Q X := by
  simpa only [he] using chargeAt_conjugate u hΩ P Q X

def Opening.Transport.of_motion (u : Motion H) (hΩ : ‖Ω‖ = 1) (he : u Ω = Ω)
    (h₀ : conjugate u w.A₀ = w'.A₀) (h₁ : conjugate u w.A₁ = w'.A₁)
    (hd : conjugate u o.rest = o'.rest) : o.Transport o' where
  map := conjugate u
  initial := by rw [← conjugate_commutant, h₀]
  final := by rw [← conjugate_commutant, h₁]
  remainder := hd
  preserve := chargeAt_fixed u hΩ he

namespace Opening

def side (o : Opening w) := join (join w.B (join w.L w.R)) o.rest

/-- The two local regions before and after the change are given by
four exact joins with the exterior. -/
structure Rectangle (o : Opening w) (P Q : VonNeumannAlgebra H) : Prop where
  test : (spatialGain Ω).test o.side
  before : join w.U₀ o.side = Q.commutant
  after : join w.U₁ o.side = P.commutant
  rejoin_before : join Q o.side = w.U₀.commutant
  rejoin_after : join P o.side = w.U₁.commutant

namespace Rectangle

variable {P Q : VonNeumannAlgebra H}

theorem before_eq (h : o.Rectangle P Q) : cap w.U₀ o.side = Q := by
  rw [cap, h.before, VonNeumannAlgebra.commutant_commutant]

theorem after_eq (h : o.Rectangle P Q) : cap w.U₁ o.side = P := by
  rw [cap, h.after, VonNeumannAlgebra.commutant_commutant]

theorem subset (h : o.Rectangle P Q) : P ≤ Q :=
  h.after_eq.symm.le.trans ((cap_anti w.grow _).trans_eq h.before_eq)

theorem apart (h : o.Rectangle P Q) : Apart Q o.side := by
  rw [← h.before_eq]
  exact cap_apart _ _

theorem charge (h : o.Rectangle P Q) (v : Vacuum Ω) :
    o.rectangle = chargeAt Ω P Q o.side := by
  have ha := (w.opposite.join_right w.wedge_arms).join_right o.outside
  have hi : chargeAt Ω (cap w.U₁ o.side) (cap w.U₀ o.side) o.side ≤ o.rectangle :=
    v.dual w.grow ha h.test
  have hj : chargeAt Ω (cap Q o.side) (cap P o.side) o.side ≤ chargeAt Ω P Q o.side :=
    v.dual h.subset h.apart h.test
  rw [h.before_eq, h.after_eq] at hi
  simp only [cap, h.rejoin_before, h.rejoin_after, VonNeumannAlgebra.commutant_commutant] at hj
  exact le_antisymm hj hi

end Rectangle
end Opening
end UniqueCFT.Entropy.PulseWord.Algebra
end
