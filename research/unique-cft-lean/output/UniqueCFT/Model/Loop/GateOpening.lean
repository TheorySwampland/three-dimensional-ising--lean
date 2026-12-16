module

public import UniqueCFT.Model.Loop.Regular
public import UniqueCFT.Model.Loop.RecordCover
public import UniqueCFT.Lattice.Curve.State

/-! Unmeasured conditions for a family of line cuts. They depend on
the opening and its groups, but are independent of the choice of
classical covering regions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

open Set Narrow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D : Set ℂ → VonNeumannAlgebra H} {p : LineCut} {C : Bool → Set ℂ}

structure GateOpening (M : Set ℂ → VonNeumannAlgebra H) (p : LineCut) : Prop where
  group : ∀ k < p.gate.inner.count, ExactUnions M (p.gate.inner.base k)
    (p.gate.inner.piece false k) (p.gate.inner.piece true k)
  earlier : ∀ k < p.gate.inner.count, 0 < k → ExactUnions M (collect p.gate.inner.base k)
    (collect (p.gate.inner.piece false) k) (collect (p.gate.inner.piece true) k)
  opening : Gate.OpeningDual M p.gate.inner (interior p.B) (interior p.U) (interior p.V)

theorem GateOpening.cover (he : GateOpening M p) (C : Bool → Set ℂ) :
    Gate.OpeningDual M (p.gateWith C).inner (interior p.B) (interior p.U) (interior p.V) :=
  ⟨he.opening.wing,he.opening.left,he.opening.right,he.opening.hole,
    he.opening.opened,he.opening.full⟩

theorem GateOpening.bounded (he : GateOpening M p) (hv : p.Valid) (hr : p.gate.Regions)
    (hp : p.Protect C) : (p.gateWith C).inner.Bounded :=
  ⟨(hv.regionsWith hp hr).inner,Gate.open_inner _,he.opening.wing⟩

theorem Valid.regularWith (hv : p.Valid) (hs : CurveCover p.gate.seam)
    (hr : p.gate.Regions) (hp : p.Protect C)
    {allowed : ℝ → Prop} (ha : Gate.Admitted M D (p.gateWith C) p.B p.U p.V)
    (ht : ∀ k < p.gate.count, RegularBridge allowed (Gate.Admitted M D)
      (p.gate.base k) (p.gate.piece false k) (p.gate.piece true k)) :
    RegularBridge allowed (Gate.Admitted M D) p.B p.U p.V :=
  .split (p.gateWith C) (hv.cutsWith hp) (hv.opensWith C) hs (hv.regionsWith hp hr) ha ht

end UniqueCFT.Entropy.Sweep.Curve.LineCut
end
