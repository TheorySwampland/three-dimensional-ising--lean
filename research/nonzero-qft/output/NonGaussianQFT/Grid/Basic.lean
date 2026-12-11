module

public import NonGaussianQFT.Current.VisitDeletion
public import NonzeroQFT.GriffithsBox

/-! The finite free-boundary Ising graph of an arbitrary finite set of lattice
sites, at the critical coupling. The two-point function is extended by zero
whenever either endpoint is missing, including for equal labels. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open RandomCurrent

/-- A single positive orientation for each nearest-neighbor edge in the domain. -/
def bonds (D : Finset Site) : Finset BoxBond :=
  (D ×ˢ (Finset.univ : Finset (Fin 3))).filter fun e => boxBondTarget e ∈ D

@[simp] theorem mem_bonds {D : Finset Site} {e : BoxBond} :
    e ∈ bonds D ↔ e.1 ∈ D ∧ boxBondTarget e ∈ D := by
  simp [bonds]

/-- The critical graph induced by a finite set of vertices. -/
def graph (D : Finset Site) : Graph ↥D ↥(bonds D) where
  left e := ⟨e.val.1, (mem_bonds.mp e.property).1⟩
  right e := ⟨boxBondTarget e.val, (mem_bonds.mp e.property).2⟩
  coupling _ := criticalBeta
  nonneg _ := criticalBeta_nonneg

@[simp] theorem left_val {D : Finset Site} (e : ↥(bonds D)) :
    ((graph D).left e).val = e.val.1 := rfl

@[simp] theorem right_val {D : Finset Site} (e : ↥(bonds D)) :
    ((graph D).right e).val = boxBondTarget e.val := rfl

@[simp] theorem coupling_eq {D : Finset Site} (e : ↥(bonds D)) :
    (graph D).coupling e = criticalBeta := rfl

/-- Regard a lattice region as vertices of the ambient graph. -/
def inside (D S : Finset Site) : Finset ↥D := Finset.univ.filter fun x => x.val ∈ S

@[simp] theorem mem_inside {D S : Finset Site} {x : ↥D} :
    x ∈ inside D S ↔ x.val ∈ S := by simp [inside]

@[simp] theorem inside_self (D : Finset Site) : inside D D = Finset.univ := by
  ext x
  simp

/-- The current partition sum has the uniform independent-spin normalization. -/
def Z (D : Finset Site) : ℝ := (graph D).Z Finset.univ 0

theorem Z_pos (D : Finset Site) : 0 < Z D := (graph D).Z_pos _

/-- Two-point function on a finite domain, zero outside that domain. -/
def G (D : Finset Site) (x y : Site) : ℝ :=
  if hx : x ∈ D then
    if hy : y ∈ D then (graph D).corr Finset.univ ⟨x, hx⟩ ⟨y, hy⟩ else 0
  else 0

theorem G_of_mem {D : Finset Site} {x y : Site} (hx : x ∈ D) (hy : y ∈ D) :
    G D x y = (graph D).corr Finset.univ ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp only [G, dite_eq_left hx, dite_eq_left hy]

theorem G_nonneg (D : Finset Site) (x y : Site) : 0 ≤ G D x y := by
  unfold G
  split_ifs
  · exact (graph D).corr_nonneg _ _ _
  · exact le_rfl
  · exact le_rfl

/-- Translate a domain, preserving the site order in expressions of the form
`x + z` used for shifts of lattice observables. -/
def translate (z : Site) (D : Finset Site) : Finset Site := D.map (Equiv.addRight z).toEmbedding

theorem mem_translate {z x : Site} {D : Finset Site} :
    x ∈ translate z D ↔ x - z ∈ D := by
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    simpa using ha
  · intro hx
    exact Finset.mem_map.mpr ⟨_, hx, sub_add_cancel _ _⟩

@[simp] theorem add_mem_translate {x z : Site} {D : Finset Site} :
    x + z ∈ translate z D ↔ x ∈ D := by
  rw [mem_translate, add_sub_cancel_right]

@[simp] theorem translate_zero (D : Finset Site) : translate 0 D = D := by
  ext x
  rw [mem_translate, sub_zero]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
