module

public import NonGaussianQFT.Grid.Domain

/-! Translation invariance of critical finite-domain partition sums and
free two-point functions on the cubic lattice. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open RandomCurrent

theorem translate_translate (z w : Site) (D : Finset Site) :
    translate z (translate w D) = translate (w + z) D := by
  ext x
  rw [mem_translate, mem_translate, mem_translate, show x - z - w = x - (w + z) by abel]

theorem translate_mono (z : Site) {S D : Finset Site} (h : S ⊆ D) :
    translate z S ⊆ translate z D :=
  fun _ hx => mem_translate.mpr (h (mem_translate.mp hx))

/-- Translating the domain preserves the current partition sum. -/
theorem Z_translate (z : Site) (D : Finset Site) : Z (translate z D) = Z D := by
  simpa only [inside_self, Z] using
    Z_inside_translate z (S := D) (D := translate z D) (Finset.Subset.refl _)

/-- Translating both sites along with the domain preserves their correlation,
even when one of the sites lies outside the domain. -/
theorem G_translate (z : Site) (D : Finset Site) (x y : Site) :
    G (translate z D) (x + z) (y + z) = G D x y := by
  by_cases hx : x ∈ D
  · by_cases hy : y ∈ D
    · have hx' : x + z ∈ translate z D := add_mem_translate.mpr hx
      have hy' : y + z ∈ translate z D := add_mem_translate.mpr hy
      rw [G_of_mem hx' hy']
      simpa only [inside_self, Graph.corrIn, Finset.mem_univ, and_self, ite_true,
        add_sub_cancel_right] using
        corrIn_inside_translate z (S := D) (D := translate z D) (Finset.Subset.refl _)
          ⟨x + z, hx'⟩ ⟨y + z, hy'⟩
    · simp [G, hy]
  · simp [G, hx]

theorem G_translate_sub (z : Site) (D : Finset Site) (x y : Site) :
    G (translate z D) x y = G D (x - z) (y - z) := by
  simpa only [sub_add_cancel] using G_translate z D (x - z) (y - z)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
