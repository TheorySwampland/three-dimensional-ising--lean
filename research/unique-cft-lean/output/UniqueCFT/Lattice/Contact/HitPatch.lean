module

public import UniqueCFT.Lattice.Observation.Matched
public import UniqueCFT.Lattice.Observation.Coordinate
public import UniqueCFT.Lattice.Mirror.Cover.Surface

/-! Deterministic geometry of local reports on an intermediate surface.
The active model sites form a complete patch in the induced domain.
The actual input uses its own observation length and lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Harnack Mixing Overlap MeasureTheory

variable {ν : CriticalState} {D I : Finset Site} {o : Site} {m : ↥D}
    {s b d r t : ℕ} {τ p t' : ℝ}

theorem inside_diameter (D : Finset Site) (z : Site) (n : ℕ)
    (i j : ↥(inside D z n)) :
    (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ 2 * (n : ℝ) := by
  have ht := radius_triangle j.val.val z i.val.val
  rw [radius_symm z] at ht
  have hi := mem_inside.mp i.property
  have hj := mem_inside.mp j.property
  exact_mod_cast (show latticeRadius (j.val.val - i.val.val) ≤ 2 * n by omega)

theorem inside_separated (hd : b * s < d) (ht : r + 2 * d ≤ t)
    (hm : m ∈ surface D o t) :
    ∀ i ∈ inside D m.val (b * s), ∀ j ∈ surface D o r,
      ⌊((b * s : ℕ) : ℝ)⌋₊ < latticeRadius (j.val - i.val) := by
  intro i hi j hj
  rw [Nat.floor_natCast]
  have hu := (radius_triangle m.val i.val o).trans
    (Nat.add_le_add_left (radius_triangle i.val j.val o) _)
  rw [radius_symm m.val i.val, radius_symm i.val j.val, mem_surface.mp hm,
    mem_surface.mp hj] at hu
  have hv := mem_inside.mp hi
  omega

/-- A matched signal needs only orthogonality of the full array. -/
theorem LocalReport.of_matched_patch {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {v : ↥D → E} (hp : 1 < p) (hb : 1 ≤ b) (hs : 0 < s)
    (hd : b * s < d) (ht : r + 2 * d ≤ t) (hm : m ∈ surface D o t)
    (hv : Signal.Orthogonal v)
    (hupper : ∀ i, 2 * p * ‖v i‖ ^ 2 ≤ τ / varianceScale ν ((b * s : ℕ) : ℝ)) :
    LocalReport ν D (arrayFieldLaw v v) (surface D o r) m (b * s) 2 τ p :=
  of_matched (S := inside D m.val (b * s)) (by linarith)
    (by exact_mod_cast Nat.mul_pos hb hs) le_rfl hv
    (inside_diameter D m.val (b * s)) hupper (inside_separated hd ht hm)
    (fun _ hi => mem_inside.mpr hi)

/-- For two different arrays, the visibility diameter controls the active
input sites. The input arrays can cross the boundary of the model patch. -/
theorem LocalReport.of_coordinates_patch {ι : Type} [Fintype ι]
    {v : ↥D → EuclideanSpace ℝ ι} {a : ↥I → EuclideanSpace ℝ ι}
    (hp : 1 < p) (hb : 1 ≤ b) (hs : 0 < s)
    (hd : b * s < d) (ht : r + 2 * d ≤ t) (hm : m ∈ surface D o t)
    (ht' : 1 ≤ t') (hv : SeparateCells v) (ha : SeparateCells a)
    (hrange : CellRange v a (2 * ((b * s : ℕ) : ℝ)) (2 * t'))
    (hupper : ∀ i, 2 * p * ‖v i‖ ^ 2 ≤ τ / varianceScale ν ((b * s : ℕ) : ℝ))
    (hupper' : ∀ i, ‖a i‖ ^ 2 ≤ τ / varianceScale ν t') :
    LocalReport ν D (arrayFieldLaw v a) (surface D o r) m (b * s) 2 τ p :=
  of_coordinates (S := inside D m.val (b * s)) (by linarith)
    (by exact_mod_cast Nat.mul_pos hb hs) ht' le_rfl hv ha hrange
    (inside_diameter D m.val (b * s)) hupper hupper' (inside_separated hd ht hm)
    (fun _ hi => mem_inside.mpr hi)

end UniqueCFT.Observation.Gibbs
end
