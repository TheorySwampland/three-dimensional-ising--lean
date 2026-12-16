module

public import UniqueCFT.Lattice.ExternalField.Contract
public import UniqueCFT.Lattice.Contact.Grid
public import UniqueCFT.Lattice.Mirror.Cover.Surface

/-!
# Contracting a remote block preserves lattice windows

A contracted set may have arbitrary shape and many connected components.
Every complete ordinary window disjoint from that set remains intact
and the new terminal lies outside it.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid RandomCurrent
open IsingI.Harnack
open Mixing

namespace Mixing

variable {V E : Type} [DecidableEq V] [Fintype E] {S : Finset V}

theorem contractVertex_eq_iff {i : V} (hi : i ∉ S) (j : V) :
    contractVertex S i = contractVertex S j ↔ i = j := by
  by_cases hj : j ∈ S
  · have hn : i ≠ j := fun he => hi (he.symm ▸ hj)
    simp [contractVertex, hi, hj, hn]
  · simp [contractVertex, hi, hj]

theorem coupling_contract (G : RandomCurrent.Graph V E) {i j : V} (hi : i ∉ S) (hj : j ∉ S) :
    coupling (contractGraph G S) (contractVertex S i) (contractVertex S j) =
      coupling G i j := by
  simp only [coupling, contractGraph, contractVertex_eq_iff hi, contractVertex_eq_iff hj]

private theorem edge_le_coupling (G : RandomCurrent.Graph V E) (e : E) :
    G.coupling e ≤ coupling G (G.left e) (G.right e) := by
  unfold coupling
  have h := Finset.single_le_sum
    (f := fun a => if G.right e = G.right a then
      (if G.left e = G.left a then G.coupling a else 0) else 0)
    (fun a _ => by split_ifs <;> first | exact G.nonneg a | exact le_rfl)
    (Finset.mem_univ e)
  simpa only [↓reduceIte] using h

theorem coupling_contract_zero (G : RandomCurrent.Graph V E) {u v : Option V}
    (h : ∀ i j, contractVertex S i = u → contractVertex S j = v → coupling G i j = 0) :
    coupling (contractGraph G S) u v = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  by_cases hv : v = contractVertex S (G.right e)
  · by_cases hu : u = contractVertex S (G.left e)
    · have he := le_antisymm ((edge_le_coupling G e).trans_eq (h _ _ hu.symm hv.symm)) (G.nonneg e)
      simp [contractGraph, he]
    · simp [contractGraph, hv, hu]
  · simp [contractGraph, hv]

end Mixing

namespace Contact

variable {V E : Type} [DecidableEq V] [Fintype E] {S : Finset V}
  {G : RandomCurrent.Graph V E} {a : Site → V} {o : Site} {R : ℕ}

/-- Preserve the full interior neighborhood condition, including the
absence of edges to the newly created terminal. -/
theorem Intact.contract (h : Intact (coupling G) a o R)
    (hS : ∀ y, latticeRadius (y - o) ≤ R → a y ∉ S) :
    Intact (coupling (contractGraph G S)) (contractVertex S ∘ a) o R := by
  constructor
  · intro i j hi hj he
    exact h.inj i j hi hj ((contractVertex_eq_iff (hS i hi) _).mp he)
  · intro i j hi hj
    exact (coupling_contract G (hS i hi) (hS j hj)).trans (h.edge i j hi hj)
  · intro i hi v hv
    have he (j : V) (hj : contractVertex S j = v) :
        coupling G (a i) j = 0 ∧ coupling G j (a i) = 0 := by
      apply h.local_edge i hi
      intro y hy hyj
      exact hv y hy ((congrArg (contractVertex S) hyj).trans hj)
    constructor
    · apply coupling_contract_zero
      intro x y hx hy
      rw [← (contractVertex_eq_iff (hS i hi.le) x).mp hx.symm]
      exact (he y hy).1
    · apply coupling_contract_zero
      intro x y hx hy
      rw [← (contractVertex_eq_iff (hS i hi.le) y).mp hy.symm]
      exact (he x hx).2

theorem outside_contract (hS : ∀ y, latticeRadius (y - o) ≤ R → a y ∉ S) :
    Outside (contractVertex S ∘ a) o R none := by
  intro y hy
  simp [contractVertex, hS y hy]

variable {D : Finset Site} {p : ↥D} {r t : ℕ}

theorem gridSite_away_surface (hp : p ∈ surface D o t) (hr : r + R < t)
    (hD : translate p.val (box R) ⊆ D) :
    ∀ y, latticeRadius (y - p.val) ≤ R → gridSite p y ∉ surface D o r := by
  intro y hy he
  have hd := radius_triangle p.val y o
  have hz := mem_surface.mp he
  rw [gridSite_val p hD y hy] at hz
  rw [radius_symm p.val y, mem_surface.mp hp, hz] at hd
  omega

/-- Concrete chart for an intermediate surface patch after wiring the
inner surface. -/
theorem intact_surface_contract (hp : p ∈ surface D o t) (hr : r + R < t)
    (hD : translate p.val (box R) ⊆ D) :
    Intact (coupling (contractGraph (graph D) (surface D o r)))
      (contractVertex (surface D o r) ∘ gridSite p) p.val R :=
  (intact_grid p hD).contract (gridSite_away_surface hp hr hD)

end Contact
end UniqueCFT
end
