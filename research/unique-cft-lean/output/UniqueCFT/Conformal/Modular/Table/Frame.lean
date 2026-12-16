module

public import UniqueCFT.Conformal.Modular.Table.Exhaustion
public import UniqueCFT.Conformal.Modular.Limit.Base
public import UniqueCFT.Geometry.Wedge.Ray
import UniqueCFT.Analysis.Modular.Complement

/-! Standardness of the four corners and the sign of modular time.
A single ordinary wedge realization identifies all cut motions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Wedge Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X M : VonNeumannAlgebra H}

/-- The direction of time for finite density conjugations. -/
def actionFlow (h : Cyclic M Ω) (hc : Cyclic M.commutant Ω) : Flow (Motion H) where
  atTime t := unitary (standard h hc) (-t)
  add s t := by rw [neg_add, unitary_add]

/-- On the commutant the time sign reverses once more, recovering the
geometric boost at parameter exp t. -/
theorem action_commutant {D : Geometry.Wedge.Modular H} (h : Realized D M)
    (hc : Cyclic M.commutant D.vacuum) (hd : Cyclic M.commutant.commutant D.vacuum)
    (t : ℝ) : actionFlow hc hd t = D.boost M (Real.exp t) := by
  rw [h.boost _ (Real.exp_pos t), Real.log_exp]
  change unitary (standard hc hd) (-t) = _
  rw [standard_commutant h.cyclic hc hd]
  ext x
  exact (motion_complement (standard h.cyclic hc) (-t) x).trans (by rw [neg_neg]; rfl)

theorem realized_cut {S : System H} (h : Realized S.modular (S.net.cut 0))
    {g : Profile} (hc : Continuous g) (hg : Subquadratic g) :
    Realized S.modular (S.net.cut g) := by
  have hq : Allowed (quad 1) := Allowed.parabolic one_pos 0 0
  have hh := hg.lift hc one_pos
  apply h.transport _ (S.cut_unbounded hg hc one_pos).symm
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, (S.path hh).fix,
    ← Flow.neg, (S.path hq).fix]

/-- Operator data at a single choice of geometric cuts. -/
structure Frame (Ω : H) (P Q X : VonNeumannAlgebra H) where
  nested : P ≤ Q
  apart : Apart Q X
  reserve : Interior Ω P
  upper : Approximable Q
  probe : Approximable X
  exterior : Cyclic (join Q X).commutant Ω

namespace Frame

variable (F : Frame Ω P Q X)
include F

theorem cyclic : Cyclic P Ω := by
  obtain ⟨_, h, _, hc⟩ := F.reserve.reserve 0
  exact hc.mono h

theorem upper_cyclic : Cyclic Q Ω :=
  Entropy.PulseWord.Algebra.Cyclic.mono F.cyclic F.nested

theorem upper_cocyclic : Cyclic Q.commutant Ω :=
  Entropy.PulseWord.Algebra.Cyclic.mono F.exterior (anti (le_join_left _ _))

theorem right_cyclic : Cyclic (join P X) Ω :=
  Entropy.PulseWord.Algebra.Cyclic.mono F.cyclic (le_join_left _ _)

theorem right_cocyclic : Cyclic (join P X).commutant Ω :=
  Entropy.PulseWord.Algebra.Cyclic.mono F.exterior (anti (join_mono F.nested le_rfl))

theorem full_cyclic : Cyclic (join Q X) Ω :=
  Entropy.PulseWord.Algebra.Cyclic.mono F.upper_cyclic (le_join_left _ _)

def small := actionFlow F.cyclic F.reserve.exterior

def large := actionFlow F.upper_cyclic F.upper_cocyclic

def unmodified := actionFlow F.right_cyclic F.right_cocyclic

def modified := actionFlow F.full_cyclic F.exterior

theorem matrices [TopologicalSpace.SeparableSpace H] (v : Vacuum Ω) :
    Nonempty (Exhaustion Ω P Q X) :=
  exists_exhaustion v F.nested F.apart F.reserve F.upper F.probe F.upper_cocyclic

end Frame
end UniqueCFT.Modular.Table
end
