module

public import UniqueCFT.Lattice.ExternalField.PairedInput
public import UniqueCFT.Lattice.ExternalField.LocalProduct

/-!
# Input spins visible from one band

Only input sites whose reporting directions have a nonzero inner product
with some direction in the open band can influence its cost. Control of
distances in the two directions bounds the diameter of this set and its
separation from the sets read by other bands.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical RealInnerProductSpace
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack
open MeasureTheory

variable {D U : Finset Site} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Input spins read through the open band indexed by `i`. -/
def visibleBand (v : ↥D → E) (u : ↥U → E) (o : Site) (r : ℕ → ℕ) (i : ℕ) : Finset ↥U :=
  Finset.univ.filter fun y => ∃ x : ↥D, r i < latticeRadius (x.val - o) ∧
    latticeRadius (x.val - o) < r (i + 1) ∧ ⟪v x, u y⟫ ≠ 0

theorem not_visibleBand {v : ↥D → E} {u : ↥U → E} {o : Site} {r : ℕ → ℕ} {i : ℕ}
    {x : ↥D} (hx : r i < latticeRadius (x.val - o)) (hx' : latticeRadius (x.val - o) < r (i + 1))
    {y : ↥U} (hy : y ∉ visibleBand v u o r i) : ⟪v x, u y⟫ = 0 :=
  by_contra fun hn => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hx', hn⟩)

variable [MeasurableSpace E] [FiniteDimensional ℝ E]
    {v : ↥D → E} {u : ↥U → E} {M ℓ ℓ' : ℝ}

theorem PairedInput.separated (h : PairedInput v u M ℓ ℓ')
    (o : Site) (r : ℕ → ℕ) (I : Finset ℕ) {R w K H : ℕ}
    (hR : 1 ≤ R) (hH : 1 ≤ H) (hr : ∀ i ∈ I, r (i + 1) ≤ R)
    (hgap : ∀ i ∈ I, ∀ j ∈ I, i < j → r (i + 1) + 4 * w ≤ r j)
    (hwide : M * (1 + 2 * (R : ℝ) * (ℓ' / ℓ)) ≤ (K : ℝ) * H)
    (hnarrow : M * (1 + 2 * (H : ℝ) * (ℓ / ℓ')) ≤ 4 * (w : ℝ)) :
    SeparatedPatches I (visibleBand v u o r) K H := by
  constructor
  · intro i hi
    rcases (visibleBand v u o r i).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · exact ⟨0, by simp [he]⟩
    refine ⟨y.val, ?_⟩
    intro z hz
    obtain ⟨x, _, hx, hxy⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨x', _, hx', hxz⟩ := (Finset.mem_filter.mp hz).2
    have hd : latticeRadius (x'.val - x.val) ≤ 2 * R := by
      have ht := radius_triangle x'.val o x.val
      rw [radius_symm o x.val] at ht
      have := hr i hi
      omega
    have hdist := h.forward R (by exact_mod_cast hR) x x' (by exact_mod_cast hd) y z hxy hxz
    exact_mod_cast hdist.trans hwide
  · have hfar (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (hij : i < j)
        (y : ↥U) (hy : y ∈ visibleBand v u o r i) (z : ↥U) (hz : z ∈ visibleBand v u o r j) :
        H ≤ latticeRadius (z.val - y.val) := by
      by_contra! hclose
      obtain ⟨x, _, hx, hxy⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨x', hx', _, hxz⟩ := (Finset.mem_filter.mp hz).2
      have hu : latticeRadius (z.val - y.val) ≤ 2 * H := by omega
      have he := h.reverse H (by exact_mod_cast hH) y z (by exact_mod_cast hu) x x'
        (by rwa [real_inner_comm]) (by rwa [real_inner_comm])
      have hd : latticeRadius (x'.val - x.val) ≤ 4 * w := by exact_mod_cast he.trans hnarrow
      have ht := radius_triangle x'.val x.val o
      have := hgap i hi j hj hij
      omega
    intro i hi j hj hij y hy z hz
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hfar i hi j hj hlt y hy z hz
    · rw [radius_symm]
      exact hfar j hj i hi hgt z hz y hy

end UniqueCFT.Mixing
end
