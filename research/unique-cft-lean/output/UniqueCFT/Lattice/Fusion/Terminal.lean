module

public import IsingI.Harnack.Graph

/-!
# Four-terminal contraction

The first bit distinguishes the inner and outer blocks. The second bit
is the prescribed spin. The edge labels and strengths are unchanged,
including edges that become loops. Old contracted vertices stay isolated.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent
open IsingI.Harnack

abbrev Terminal := Bool × Bool

variable {V E : Type} [DecidableEq V]

def terminalMap (U W : Finset V) (u : ↥U → Bool) (w : ↥W → Bool) (x : V) : V ⊕ Terminal :=
  if hx : x ∈ U then .inr (true, u ⟨x, hx⟩)
  else if hy : x ∈ W then .inr (false, w ⟨x, hy⟩)
  else .inl x

def wire (g : Graph V E) (U W : Finset V) (u : ↥U → Bool) (w : ↥W → Bool) :
    Graph (V ⊕ Terminal) E where
  left e := terminalMap U W u w (g.left e)
  right e := terminalMap U W u w (g.right e)
  coupling := g.coupling
  nonneg := g.nonneg

variable (U W : Finset V) (u : ↥U → Bool) (w : ↥W → Bool)

theorem terminalMap_inner (x : ↥U) :
    terminalMap U W u w x.val = .inr (true, u x) := by
  simp [terminalMap, x.property]

theorem terminalMap_outer (hd : Disjoint U W) (x : ↥W) :
    terminalMap U W u w x.val = .inr (false, w x) := by
  simp [terminalMap, x.property, Finset.disjoint_left.mp hd.symm x.property]

theorem terminalMap_free {x : V} (hx : x ∉ U) (hy : x ∉ W) :
    terminalMap U W u w x = .inl x := by simp [terminalMap, hx, hy]

variable [Fintype V] [Fintype E]

theorem mass_wire (g : Graph V E) (U W : Finset V) (u : ↥U → Bool) (w : ↥W → Bool)
    (τ : V ⊕ Terminal → Bool) :
    DSS.mass (coupling (wire g U W u w)) 0 τ =
      DSS.mass (coupling g) 0 (τ ∘ terminalMap U W u w) := by
  rw [mass_coupling, mass_coupling]
  simp only [FiniteSpin.boltzmann, FiniteSpin.edgeExponents, FiniteSpin.monomial_add,
    RandomCurrent.monomial_single, Function.comp_apply]
  rfl

end UniqueCFT.Fusion

end
