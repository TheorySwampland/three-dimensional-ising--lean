module

public import UniqueCFT.Lattice.Report.Seam.Strip
import UniqueCFT.Lattice.Observation.CellSupport

/-! Uniform thin cover of the unpinned part of the separating surface.
The cover can be chosen disjoint for successive conditional estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Seam

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open scoped Classical

variable {a s r : ℝ} {D : ℕ} {A : Finset Site}

private theorem distribute (ha : 0 < a) (hs : 0 < s) (S : Finset Site) (I : Finset Label)
    (had : ∀ x ∈ S, ∃ l ∈ I, InStrip s (latticePoint a x) l)
    (hI : (I.card : ℝ)*s ≤ 11250) :
    ∃ (m : ℕ) (P : ℕ → Finset Site), (m : ℝ)*s ≤ 11250 + s ∧
      (∀ i ∈ Finset.range m, P i ⊆ S) ∧
      (∀ x ∈ S, ∃ i ∈ Finset.range m, x ∈ P i) ∧
      (∀ i ∈ Finset.range m, ∀ j ∈ P i, ∀ k ∈ P i, a*(latticeRadius (k-j) : ℝ) ≤ 3*s) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) := by
  have h (x : S) : ∃ l : I, InStrip s (latticePoint a x.val) l.val := by
    obtain ⟨l,hl,hx⟩ := had x.val x.property
    exact ⟨⟨l,hl⟩,hx⟩
  choose f hf using h
  let g (x : Site) := if hx : x ∈ S then (I.equivFin (f ⟨x,hx⟩)).val else 0
  let P (i : ℕ) := S.filter (fun x => g x = i)
  have he (x : Site) (hx : x ∈ S) : g x = (I.equivFin (f ⟨x,hx⟩)).val := dite_eq_left hx
  refine ⟨I.card, P, hI.trans (le_add_of_nonneg_right hs.le),
    fun _ _ => Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨g x, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    rw [he x hx]
    exact Fin.isLt _
  · intro i _ j hj k hk
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
    have hkj : f ⟨k,hk⟩ = f ⟨j,hj⟩ := I.equivFin.injective (Fin.ext
      ((he k hk).symm.trans (hk'.trans (hj'.symm.trans (he j hj)))))
    have hw := hf ⟨k,hk⟩
    rw [hkj] at hw
    rw [← Observation.site_distance ha, dist_eq_norm]
    exact strip_diameter hs hw (hf ⟨j,hj⟩)
  · intro i j hij
    exact Finset.disjoint_left.mpr fun _ hx hy => hij
      ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

/-- Enumerate the strips and assign each site to just one admissible strip. -/
theorem disjoint_cover (ha : 0 < a) (hd : a * (D : ℝ) = 1) (hs : 0 < s) (hs' : s ≤ 1)
    (hr : 0 < r) (hr' : 1/2 - 3*s ≤ r)
    (hp : ∀ z : Site, latticeRadius z = 2 → translate (D • z) (Annulus.core r a) ⊆ A) :
    ∃ (m : ℕ) (P : ℕ → Finset Site), (m : ℝ)*s ≤ 11250 + s ∧
      (∀ i ∈ Finset.range m, P i ⊆ Transfer.shell 0 (2*D) \ A) ∧
      (∀ x ∈ Transfer.shell 0 (2*D) \ A, ∃ i ∈ Finset.range m, x ∈ P i) ∧
      (∀ i ∈ Finset.range m, ∀ j ∈ P i, ∀ k ∈ P i, a*(latticeRadius (k-j) : ℝ) ≤ 3*s) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) := by
  exact distribute ha hs _ (labels s) (fun _ hx => in_strip ha hd hs hr hr' hp hx)
    (labels_bound hs hs')

/-- The number of patches is at most a fixed constant times the inverse
width, and each has physical diameter at most three times the width. -/
theorem cover (ha : 0 < a) (hd : a * (D : ℝ) = 1) (hs : 0 < s) (hs' : s ≤ 1)
    (hr : 0 < r) (hr' : 1/2 - 3*s ≤ r)
    (hp : ∀ z : Site, latticeRadius z = 2 → translate (D • z) (Annulus.core r a) ⊆ A) :
    ∃ (m : ℕ) (P : ℕ → Finset Site), (m : ℝ)*s ≤ 11250 + s ∧
      (∀ i ∈ Finset.range m, P i ⊆ Transfer.shell 0 (2*D) \ A) ∧
      (∀ x ∈ Transfer.shell 0 (2*D) \ A, ∃ i ∈ Finset.range m, x ∈ P i) ∧
      (∀ i ∈ Finset.range m, ∀ j ∈ P i, ∀ k ∈ P i, a*(latticeRadius (k-j) : ℝ) ≤ 3*s) := by
  obtain ⟨m,P,hm,hP,hc,hd,_⟩ := disjoint_cover ha hd hs hs' hr hr' hp
  exact ⟨m,P,hm,hP,hc,hd⟩

end UniqueCFT.Report.Seam
end
