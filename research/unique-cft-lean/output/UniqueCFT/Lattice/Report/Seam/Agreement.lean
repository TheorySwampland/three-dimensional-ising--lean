module

public import UniqueCFT.Lattice.Report.Seam.Cell
public import UniqueCFT.Lattice.Report.Collar.Fill
public import UniqueCFT.Lattice.Report.PinJoin
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Inside and outside are specified by whole grid cells. Their
separation from the ring gives the pinned comparison at once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Seam

open QFTModel.Ising3D Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

variable {ν : CriticalState} {D : ℕ} {B C : Finset Site} {S : Site → Finset Site}
    {a s r ε : ℝ} {p f X Y : SpinConfiguration → ℝ}

theorem inner_bound (hB : B ⊆ (box 1).biUnion (cell D)) :
    ∀ i ∈ B, 2*latticeRadius i ≤ 3*D := by
  intro i hi
  obtain ⟨z,hz,h⟩ := Finset.mem_biUnion.mp (hB hi)
  exact cell_inner (mem_box_iff_latticeRadius_le.mp hz) h

theorem outer_bound (hD : 0 < D) (hC : ∀ i ∈ C, i ∉ (box 2).biUnion (cell D)) :
    ∀ i ∈ C, 5*D ≤ 2*latticeRadius i := by
  intro i hi
  obtain ⟨z,hz⟩ := exists_cell hD i
  apply cell_outer _ hz
  have hn : ¬latticeRadius z ≤ 2 := fun h =>
    hC i hi (Finset.mem_biUnion.mpr ⟨z, mem_box_iff_latticeRadius_le.mpr h, hz⟩)
  omega

theorem disjoint_ring (hB : B ⊆ (box 1).biUnion (cell D))
    (hC : ∀ i ∈ C, i ∉ (box 2).biUnion (cell D)) (z : Site) (hz : z ∈ ring) :
    Disjoint (B ∪ C) (cell D z) := by
  have hz' := mem_ring.mp hz
  apply Finset.disjoint_left.mpr
  intro i hi h
  rcases Finset.mem_union.mp hi with h₁ | h₂
  · obtain ⟨w,hw,hiw⟩ := Finset.mem_biUnion.mp (hB h₁)
    have hw' := mem_box_iff_latticeRadius_le.mp hw
    have he : w ≠ z := by rintro rfl; omega
    exact Finset.disjoint_left.mp (cell_disjoint D he) hiw h
  · exact hC i h₂ (Finset.mem_biUnion.mpr ⟨z,mem_box_iff_latticeRadius_le.mpr hz'.le,h⟩)

theorem pin_subset (hS : ∀ z ∈ ring, translate (D • z) (Annulus.core r a) ⊆ S z) :
    ∀ z : Site, latticeRadius z = 2 →
      translate (D • z) (Annulus.core r a) ⊆ ring.biUnion S :=
  fun z hz _ hx => Finset.mem_biUnion.mpr
    ⟨z,mem_ring.mpr hz,hS z (mem_ring.mpr hz) hx⟩

/-- After conditioning on the common hard record, the remaining open
strips can only change the inner observable by the given filling cost. -/
theorem compareOn (h : Collar.Fills ν s ε)
    (ha : 0 < a) (hd : a * (D : ℝ) = 1) (has : a ≤ s)
    (hr : 0 < r) (hr' : 1/2 - 3*s ≤ r)
    (hS : ∀ z ∈ ring, translate (D • z) (Annulus.core r a) ⊆ S z)
    (hB : B ⊆ (box 1).biUnion (cell D))
    (hC : ∀ i ∈ C, i ∉ (box 2).biUnion (cell D))
    (lp : SpinLocal B p) (lf : SpinLocal B f) (lx : SpinLocal C X) (ly : SpinLocal C Y)
    (hp : ∀ σ, 0 ≤ p σ) (hf : ∀ σ, |f σ| ≤ 1)
    (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ) :
    CompareOn ν (ring.biUnion S) (fun σ => p σ * X σ) (fun σ => p σ * Y σ) f ε := by
  have hD : 0 < D := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hd
  exact fun w => h ha hd has hr hr' w (pin_subset hS) (inner_bound hB)
    (outer_bound hD hC) lp lf lx ly hp hf hx hy

end UniqueCFT.Report.Seam
end
