module

public import StressTensor.Local.Embedding.Extract
public import StressTensor.Local.Grid.Along

/-! StableAlong instances for the actual domain and the masks before
and after revealing a selected cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Embedding

open Filter QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.Contact (physicalBox)
open scoped Topology

theorem visible_image (D : Finset Site) (s : ℕ) (o : Site)
    (S : Finset (Affine.Label D s o)) :
    (Affine.visible D (Affine.label D s o) S).image Subtype.val =
      marked D s o (S.image Subtype.val) := by
  rw [visible_marked]
  ext i
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact hj
  intro hi
  exact ⟨⟨i,(Finset.mem_filter.mp hi).1⟩, hi,rfl⟩

variable {s : ℕ → ℕ} {a : ℕ → ℝ} {o : ℕ → Site} {y : Point 2} {C h : ℝ}
    (ha : Tendsto a atTop (𝓝[>] 0)) (hs : Tendsto s atTop atTop)
    (hh : 0 < h) (hC : 0 ≤ C) (ht : Tendsto (fun n => a n * (s n : ℝ)) atTop (𝓝 h))
    (ho : Tendsto (fun n => latticePoint (Grid.mesh (s n)) (o n)) atTop (𝓝 y))

include ha hs hh hC ht

theorem stable_physical : Grid.StableAlong s (fun n => physicalBox C (a n)) (region C h) :=
  box_along ha hs hh hC ht

include ho

theorem stable_marked (S : Finset Site) :
    Grid.StableAlong s (fun n => marked (physicalBox C (a n)) (s n) (o n) S)
      (region C h ∩ tiles y S) := marked_along ha hs hh hC ht ho S

variable (S : ∀ n, Finset (Affine.Label (physicalBox C (a n)) (s n) (o n)))
    {T : Finset Site} (hS : ∀ n, (S n).image Subtype.val = T)

include hS

theorem stable_visible :
    Grid.StableAlong s (fun n => (Affine.visible (physicalBox C (a n))
      (Affine.label (physicalBox C (a n)) (s n) (o n)) (S n)).image Subtype.val)
      (region C h ∩ tiles y T) := by
  simp only [visible_image, hS]
  exact stable_marked ha hs hh hC ht ho T

theorem stable_insert (j : ∀ n, Affine.Label (physicalBox C (a n)) (s n) (o n))
    {J : Site} (hj : ∀ n, (j n).val = J) :
    Grid.StableAlong s (fun n => (Affine.visible (physicalBox C (a n))
      (Affine.label (physicalBox C (a n)) (s n) (o n)) (insert (j n) (S n))).image Subtype.val)
      (region C h ∩ tiles y (insert J T)) := by
  simp only [visible_image, Finset.image_insert, hj, hS]
  exact stable_marked ha hs hh hC ht ho _

end StressTensor.Local.Embedding
end
