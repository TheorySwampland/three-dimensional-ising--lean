module

public import IsingI.Harnack.Cut
public import IsingI.Harnack.Point
import NonGaussianQFT.Grid.CompareBox

/-! A nonnegative compensating charge on a lattice sphere. The zero
radius is allowed. The inner point is then itself the separator. -/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

def sphere (T : Finset Site) (z : Site) (s : ℕ) : Finset Site :=
  T.filter fun i => latticeRadius (i-z) = s

variable {T : Finset Site} {y z : Site} {s : ℕ}

theorem sphere_subset : sphere T z s ⊆ T := Finset.filter_subset _ _

theorem radius_sphere {i : Site} (hi : i ∈ sphere T z s) :
    latticeRadius (i-z) = s := (Finset.mem_filter.mp hi).2

/-- Put the separator estimate in lattice notation without changing the
charge in the linear and quadratic terms. -/
theorem sphere_response (hresp : Response ↥T) (hy : y ∈ T) (hz : z ∈ T)
    (hyz : s < latticeRadius (y-z)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ w : Site → ℝ, (∀ i ∈ sphere T z s, 0 ≤ w i) ∧
      2 * t * G T y z + (∑ i ∈ sphere T z s, ∑ j ∈ sphere T z s, w i * w j * G T i j) ≤
        2 * (∑ i ∈ sphere T z s, w i * G T y i) +
          2 * t * (∑ i ∈ sphere T z s, w i * G T z i) := by
  let F := sphere T z s
  let S : Set ↥T := {i | s < latticeRadius (i.val - z)}
  let J := coupling (graph T)
  have hcut (i j : ↥T) (hi : i ∈ S) (hj : j ∉ S) (_ : i.val ∉ F) (hj' : j.val ∉ F) :
      J i j = 0 ∧ J j i = 0 := by
    have hn : latticeRadius (j.val - z) ≠ s := fun h =>
      hj' (Finset.mem_filter.mpr ⟨j.property, h⟩)
    exact (cut z s j i (lt_of_le_of_ne (not_lt.mp hj) hn) hi).symm
  obtain ⟨b, hb, hbF, he⟩ := point_response (J := J) (F := {i : ↥T | i.val ∈ F})
    (a := ⟨y, hy⟩) (b := ⟨z, hz⟩) hresp (coupling_nonneg _)
    ⟨S, hyz, by simp [S, latticeRadius_eq_zero.mpr (rfl : (0 : Site) = 0)], hcut⟩ ht
  let w : Site → ℝ := fun i => if h : i ∈ T then b ⟨i, h⟩ else 0
  have hw (i : ↥T) : w i.val = b i := by simp [w]
  refine ⟨w, fun i hi => ?_, ?_⟩
  · have hm : i ∈ T := sphere_subset hi
    simpa only [w, dite_eq_left hm] using (show 0 ≤ b ⟨i, hm⟩ from hb _)
  have hsum (f : Site → ℝ) :
      (∑ i : ↥T, b i * f i.val) = ∑ i ∈ F, w i * f i := by
    rw [← sum_inside (show F ⊆ T from sphere_subset) (fun i => w i * f i)]
    simp only [hw]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    rw [hbF i (fun h => hi (mem_inside.mpr h)), zero_mul]
  simp only [Barrier.pair, J, grid_correlation] at he
  have hpair : (∑ i : ↥T, ∑ j : ↥T, b i * b j * G T i.val j.val) =
      ∑ i ∈ F, ∑ j ∈ F, w i * w j * G T i j := by
    simp only [mul_assoc, ← Finset.mul_sum]
    have hsumG (i : Site) := hsum (G T i)
    simp_rw [hsumG]
    exact hsum (fun i => ∑ j ∈ F, w j * G T i j)
  rw [hpair, hsum (G T y), hsum (G T z)] at he
  exact he

end IsingI.Harnack
end
