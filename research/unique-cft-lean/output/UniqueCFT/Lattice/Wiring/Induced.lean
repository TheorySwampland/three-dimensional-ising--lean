module

public import UniqueCFT.Lattice.Wiring.Connection
public import IsingI.Ordinary.Monotone
import NonzeroQFT.GriffithsRestriction
import NonGaussianQFT.Grid.Domain

/-!
# Removing isolated vertices from a wired graph

An induced subgraph still uses spin variables at all ambient vertices.
The unused variables give the same multiplicative factor for either choice
of terminal signs. After cancellation, the correlation is that on the free
lattice graph of the remaining sites, with their original coordinates.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid RandomCurrent
open UniqueCFT.Mixing IsingI
open IsingI.BoxHit (gridInclusion)
open scoped Classical

private theorem pattern_map {A B : Type*} (e : A ↪ B) (U : Finset A)
    (σ : B → Bool) (a : Bool) :
    ((fun x : ↥(U.map e) => σ x.val) = (fun _ => a)) ↔
      ((fun x : ↥U => (σ ∘ e) x.val) = (fun _ => a)) := by
  constructor
  · intro h
    funext i
    exact congrFun h ⟨e i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
  · intro h
    funext i
    obtain ⟨j, hj, he⟩ := Finset.mem_map.mp i.property
    rw [← he]
    exact congrFun h ⟨j, hj⟩

/-- An embedding through which all weights factor preserves the two
terminal correlations. In particular unused spins cancel exactly. -/
theorem wiredCorrelation_map {A B : Type*} [Fintype A] [Fintype B] (e : A ↪ B)
    {J : A → A → ℝ} {K : B → B → ℝ}
    (h : ∀ σ, DSS.mass K 0 σ = DSS.mass J 0 (σ ∘ e)) (U W : Finset A) :
    wiredCorrelation K (U.map e) (W.map e) = wiredCorrelation J U W := by
  obtain ⟨c, hc, hsum⟩ := sum_pullbackSpinConfig e
  have hs (a b : Bool) :
      signWeight K (U.map e) (W.map e) a b = c * signWeight J U W a b := by
    unfold signWeight blockWeight
    rw [← hsum]
    exact Finset.sum_congr rfl fun σ _ => by simp only [pattern_map, h]
  rw [wiredCorrelation, wiredCorrelation, hs, hs, bias, bias, ← mul_sub, ← mul_add,
    mul_div_mul_left _ _ hc.ne']

variable {T S : Finset Site}

/-- A patch as a set of vertices of the remaining lattice graph. -/
def patchSites (D U : Finset ↥T) : Finset ↥(D.image Subtype.val) :=
  inside (D.image Subtype.val) (U.image Subtype.val)

theorem mem_patchSites {D U : Finset ↥T} {i : ↥(D.image Subtype.val)} :
    i ∈ patchSites D U ↔ ∃ y ∈ U, y.val = i.val :=
  mem_inside.trans Finset.mem_image

theorem image_val_subset (D : Finset ↥T) : D.image Subtype.val ⊆ T :=
  Finset.image_subset_iff.mpr fun x _ => x.property

theorem inside_image_val (D : Finset ↥T) : inside T (D.image Subtype.val) = D := by
  ext x
  rw [mem_inside, Finset.mem_image]
  exact ⟨fun ⟨y, hy, he⟩ => (Subtype.ext he : y = x) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem patchSites_map {D U : Finset ↥T} (hU : U ⊆ D) :
    (patchSites D U).map (gridInclusion (image_val_subset D)) = U := by
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨y, hy, he⟩ := mem_patchSites.mp hi
    rwa [← show y = gridInclusion (image_val_subset D) i from Subtype.ext he]
  · intro hx
    let i : ↥(D.image Subtype.val) := ⟨x.val, Finset.mem_image.mpr ⟨x, hU hx, rfl⟩⟩
    exact ⟨i, mem_patchSites.mpr ⟨x, hx, rfl⟩, rfl⟩

private def bondInclusion (h : S ⊆ T) : ↥(bonds S) ↪ ↥(bonds T) where
  toFun e := ⟨e.val, mem_bonds.mpr ⟨h (mem_bonds.mp e.property).1,
    h (mem_bonds.mp e.property).2⟩⟩
  inj' _ _ he := Subtype.ext (congrArg (fun e : ↥(bonds T) => e.val) he)

/-- The induced domain counts precisely the directed bonds of the
smaller lattice graph, with the same spin and coupling on each label. -/
theorem mass_inside (h : S ⊆ T) (σ : ↥T → Bool) :
    DSS.mass (couplingOn (graph T) (inside T S)) 0 σ =
      DSS.mass (Harnack.coupling (graph S)) 0 (σ ∘ gridInclusion h) := by
  rw [← fieldWeight_eq_mass, ← couplingOn_univ, ← fieldWeight_eq_mass]
  simp only [Graph.fieldWeight, zero_mul, add_zero]
  apply congrArg Real.exp
  symm
  refine Finset.sum_bij (fun e _ => bondInclusion h e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e _
    exact mem_edges_inside.mpr e.property
  · exact fun _ _ _ _ he => (bondInclusion h).injective he
  · intro e he
    exact ⟨⟨e.val, mem_edges_inside.mp he⟩, by simp, rfl⟩

theorem wiredCorrelation_induced (D U W : Finset ↥T) (hU : U ⊆ D) (hW : W ⊆ D) :
    wiredCorrelation (couplingOn (graph T) D) U W =
      wiredCorrelation (Harnack.coupling (graph (D.image Subtype.val)))
        (patchSites D U) (patchSites D W) := by
  have h := wiredCorrelation_map (gridInclusion (image_val_subset D))
    (mass_inside (image_val_subset D)) (patchSites D U) (patchSites D W)
  rwa [inside_image_val, patchSites_map hU, patchSites_map hW] at h

/-- The lattice connection identity for an arbitrary residual domain,
including empty terminal sets. -/
theorem fkWiredConnection_eq_induced (D U W : Finset ↥T) (hU : U ⊆ D) (hW : W ⊆ D) :
    fkWiredConnection (graph T) D U W =
      wiredCorrelation (Harnack.coupling (graph (D.image Subtype.val)))
        (patchSites D U) (patchSites D W) :=
  (fkWiredConnection_eq (graph T) D U W).trans (wiredCorrelation_induced D U W hU hW)

end UniqueCFT.Wiring
end
