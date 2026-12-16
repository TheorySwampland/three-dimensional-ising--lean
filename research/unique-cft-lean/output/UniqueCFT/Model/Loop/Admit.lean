module

public import UniqueCFT.Model.Loop.Group
public import UniqueCFT.Entropy.Curve.MixedExact
public import UniqueCFT.Lattice.Curve.Regular

/-! Duality conditions for a finite geometric cut. The windows below
are open interiors of the given geometric regions. The recorded
sets stay classical throughout. The order of adding the two distant
parts is left then right, and the order of removing the two records is
right then left. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Gate

open Set Metric Filter Narrow

variable (g : Gate)

def near (i : Bool) := g.keep i \ closure (g.cut i)
def far (i : Bool) := g.wing i \ closure (g.keep i)
def rest (i : Bool) := g.wing i \ closure (g.cut i)
def mark (i : Bool) := g.cut i ∪ g.guard i
def marks := g.mark false ∪ g.mark true
def guards := g.guard false ∪ g.guard true
def priorCut (i : Bool) := if i then g.guards ∪ g.cut false else g.guards
def priorGuard (i : Bool) := if i then g.guard false else ∅
def farOther (i : Bool) := if i then g.rest false else g.near true
def cutOther (i : Bool) := if i then g.rest false else g.wing true
def openedBase (B : Set ℂ) := B \ closure g.hole

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M D : Set ℂ → VonNeumannAlgebra H)

/-- Local four-corner conditions and the cuts isolating each near part. -/
structure GroupDual (g : Gate) : Prop where
  group : ∀ k < g.count, ExactUnions M (g.base k) (g.piece false k) (g.piece true k)
  earlier : ∀ k < g.count, 0 < k → ExactUnions M (collect g.base k)
    (collect (g.piece false) k) (collect (g.piece true) k)
  joint : Exact M g.joint
  first : MixedExact M D g.joint (g.mark false)
  first_near : MixedExact M D (g.joint ∪ g.near false) (g.mark false)
  both : MixedExact M D g.joint g.marks

/-- Two positive-distance comparisons when adjoining a distant part. -/
structure FarDual (g : Gate) (i : Bool) : Prop where
  outside : MixedExact M D (g.far i) g.marks
  inside : MixedExact M D (g.joint ∪ g.near i) g.marks
  full : MixedExact M D (g.joint ∪ g.near i ∪ g.farOther i) g.marks

/-- A read of the exterior at an increasing sequence of finite radii. -/
def ExteriorDual (P X T : Set ℂ) : Prop :=
  ∀ᶠ n : ℕ in atTop, MixedExact M D (ball 0 (n:ℝ) \ closure (P ∪ T ∪ X)) P

/-- Conditions for returning the complete through-cut to a wing.
The two middle rows are the four relative commutants used in duality. -/
structure CutDual (g : Gate) (i : Bool) : Prop where
  base : MixedExact M D g.joint (g.priorCut i)
  opposite : MixedExact M D (g.joint ∪ g.cutOther i) (g.priorCut i)
  before : MixedExact M D (g.joint ∪ g.rest i) (g.priorCut i ∪ g.cut i)
  after : MixedExact M D (g.joint ∪ g.rest i ∪ g.cut i) (g.priorCut i)
  before_both : MixedExact M D (g.joint ∪ g.rest i ∪ g.cutOther i) (g.priorCut i ∪ g.cut i)
  after_both : MixedExact M D (g.joint ∪ g.rest i ∪ g.cut i ∪ g.cutOther i) (g.priorCut i)

/-- A guard is read outside the two quantum wings. -/
structure GuardDual (g : Gate) (i : Bool) : Prop where
  base : MixedExact M D g.joint (g.priorGuard i)
  wing : MixedExact M D (g.joint ∪ g.wing i) (g.priorGuard i)
  opposite : MixedExact M D (g.joint ∪ g.wing (!i)) (g.priorGuard i)

/-- Conditions for moving the original side pieces back to the base.
The deep channel may itself be an exterior. -/
structure OpeningDual (g : Gate) (B U V : Set ℂ) : Prop where
  wing : ∀ i, Bornology.IsBounded (g.wing i)
  left : CurveCover (g.wing false \ (g.openedBase B ∪ U))
  right : CurveCover (g.wing true \ (g.openedBase B ∪ V))
  hole : Exact M g.hole
  opened : ExactUnions M (g.openedBase B) U V
  full : ExactUnions M B U V

structure Conditions (g : Gate) (B U V : Set ℂ) : Prop where
  groups : GroupDual M D g
  far : ∀ i, FarDual M D g i
  cut : ∀ i, CutDual M D g i
  guard : ∀ i, GuardDual M D g i
  opening : OpeningDual M g B U V

def Admitted (g : Gate) (B U V : Set ℂ) : Prop :=
  Conditions M D g.inner (interior B) (interior U) (interior V)

end UniqueCFT.Entropy.Sweep.Curve.Gate
end
